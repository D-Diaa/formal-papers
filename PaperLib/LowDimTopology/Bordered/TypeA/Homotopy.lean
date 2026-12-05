/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.LowDimTopology.Bordered.TypeA.Basic
public import Mathlib.Algebra.DualNumber

/-!
# Functoriality, Homotopy Invariance, and Massey Witness for Type `A` Box Tensor Products

This module builds on `PaperLib.LowDimTopology.Bordered.TypeA.Basic` to establish functoriality
and homotopy invariance of restricted Type `A`–Type `D` box tensor products:

* Subcomplex preservation of `typeABoxMap` and `typeABoxCompHomotopy` on `N.boxTensor M` under
  operational boundedness (`typeABoxTensorMapOfActEqZero`,
  `typeABoxTensorCompHomotopyOfActEqZero`) and strict height functions (`typeABoxTensorMapOfLt`,
  `typeABoxTensorCompHomotopyOfLt`), together with chain-map, identity, and composition-homotopy
  identities.
* Induced `R`-linear maps on box-tensor homology (`typeABoxTensorHomologyMapOfActEqZero`,
  `typeABoxTensorHomologyMapOfLt`), chain-homotopy invariance, functoriality under composition,
  and induced `R`-linear homology equivalences for `TypeDHomotopyEquiv`
  (`TypeDHomotopyEquiv.typeABoxTensorHomologyEquivOfActEqZero`,
  `TypeDHomotopyEquiv.typeABoxTensorHomologyEquivOfLt`).
* Compatibility with ungraded differential right modules from
  `PaperLib.LowDimTopology.Bordered.TypeD` via `LinearMap.homologyCongr`.
* The non-formal strictly unital `A∞` module witness `dualNumberMasseyModule` over
  `DualNumber (ZMod 2)` with nontrivial ternary Massey product `m₃((1, 0), ε, ε) = (0, 1)` and
  positive/negative `IsIdempotentUnital` separation witnesses.

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

* `TypeDStructure.typeABoxTensorMapOfActEqZero`,
  `TypeDStructure.typeABoxTensorCompHomotopyOfActEqZero`,
  `TypeDStructure.typeABoxTensorHomologyMapOfActEqZero`:
  restricted box-tensor maps, composition homotopies, and induced homology maps under operational
  boundedness.
* `TypeDStructure.typeABoxTensorMapOfLt`, `TypeDStructure.typeABoxTensorCompHomotopyOfLt`,
  `TypeDStructure.typeABoxTensorHomologyMapOfLt`:
  restricted box-tensor maps, composition homotopies, and induced homology maps under strict
  height functions.
* `TypeDHomotopyEquiv.typeABoxTensorHomologyEquivOfActEqZero`,
  `TypeDHomotopyEquiv.typeABoxTensorHomologyEquivOfLt`:
  `R`-linear box-tensor homology equivalences induced by `TypeDHomotopyEquiv`.
* `dualNumberMasseyModule`: operationally bounded (`K = 3`) strictly unital right `A∞` module over
  `(DualNumber (ZMod 2), 0)` with nonzero ternary operation `m₃`.

## Main results

* `TypeDStructure.typeABoxMap_mem_boxTensor_of_act_eq_zero`,
  `TypeDStructure.typeABoxCompHomotopy_mem_boxTensor_of_act_eq_zero`,
  `TypeDStructure.typeABoxTensorMapOfActEqZero_comp_differential`,
  `TypeDStructure.typeABoxTensorMapOfActEqZero_comp_add_mul`,
  `TypeDStructure.typeABoxTensorHomologyMapOfActEqZero_eq_of_areHomotopic`,
  `TypeDStructure.typeABoxTensorHomologyMapOfActEqZero_idMorphism`,
  `TypeDStructure.typeABoxTensorHomologyMapOfActEqZero_mul`:
  subcomplex preservation, chain-map laws, homotopy invariance, and functoriality in the
  operationally bounded regime.
* `TypeDStructure.typeABoxMap_mem_boxTensor_of_lt`,
  `TypeDStructure.typeABoxCompHomotopy_mem_boxTensor_of_lt`,
  `TypeDStructure.typeABoxTensorMapOfLt_comp_differential`,
  `TypeDStructure.typeABoxTensorMapOfLt_comp_add_mul`,
  `TypeDStructure.typeABoxTensorHomologyMapOfLt_eq_of_areHomotopic`,
  `TypeDStructure.typeABoxTensorHomologyMapOfLt_idMorphism`,
  `TypeDStructure.typeABoxTensorHomologyMapOfLt_mul`:
  subcomplex preservation, chain-map laws, homotopy invariance, and functoriality in the
  strict-height regime.
* `TypeDStructure.typeABoxTensorDifferentialOfActEqZero_toUngradedAInfinityRightModule`,
  `TypeDStructure.typeABoxTensorMapOfActEqZero_toUngradedAInfinityRightModule`,
  `TypeDStructure.typeABoxTensorHomologyMap_toUngradedAInfinityRightModule`,
  `TypeDHomotopyEquiv.typeABoxTensorHomologyEquiv_toDGModule`:
  compatibility of restricted `A∞` box-tensor differentials, maps, and homology equivalences with
  differential right `A`-modules.
* `dualNumberMasseyModule_act_zero`, `dualNumberMasseyModule_act_two`,
  `dualNumberMasseyModule_act_eq_zero_of_three_le`, `isIdempotentUnital_dualNumberMasseyModule`,
  `dualNumberMasseyModule_act_two_eps`, `dualNumberMasseyModule_act_two_ne_zero`,
  `exists_isIdempotentUnital_and_not_isIdempotentUnital`:
  verification of operational boundedness, strict unitality, non-formality, and
  `IsIdempotentUnital` separation on `ZMod 2 × ZMod 2`.

## References

* R. Lipshitz, P. S. Ozsváth, and D. P. Thurston, *Bordered Heegaard Floer homology* (2018), Memoirs
  of the American Mathematical Society 254(1216), Chapter 2, §2.4, doi:10.1090/memo/1216.
* [H. Cartan and S. Eilenberg, *Homological algebra*][cartan-eilenberg-1956] (1956), Princeton
  University Press, Princeton, NJ, Ch. II & Ch. IV, MR77480.

## Tags

bordered Heegaard Floer homology, type A module, type D structure, box tensor product,
homotopy invariance, Massey product
-/

public section

namespace PaperLib.LowDimTopology.Bordered.TypeA

open Finset MulOpposite TauCeti

namespace TypeDStructure

open TauCeti.TypeDStructure

section HomotopyHelpers
variable {R A M : Type*} [CommRing R] [Ring A] [Algebra R A] [AddCommGroup M] [Module R M]
  {d : A →ₗ[R] A} {I : Type*} {ι : I → A} {X X' : Type*} [Fintype X] [Fintype X']
  [DecidableEq X] [DecidableEq X'] {N : TypeDStructure d ι X} {N' : TypeDStructure d ι X'}

private theorem smul_idem_typeABoxMap_apply [Module Aᵐᵒᵖ M] [CharP R 2]
    (Mm : UngradedAInfinityRightModule d M) (hι : ∀ s, d (ι s) = 0) (hM : Mm.IsIdempotentUnital ι)
    (F : Matrix X X' A) {K : ℕ}
    (hK : ∀ n, K ≤ n →
      (Mm.matrixAct (X ⊕ X') n fun _ ↦ Matrix.fromBlocks N.coeff F 0 N'.coeff) = 0)
    (φ : X → M) (z : X') (hFz : ∀ w : X, F w z * ι (N'.idem z) = F w z) :
    op (ι (N'.idem z)) • typeABoxMap N N' Mm F φ z = typeABoxMap N N' Mm F φ z := by
  -- Step 1: Expand `typeABoxMap` as a finite path sum and distribute the right idempotent action.
  rw [typeABoxMap_apply_eq_sum N N' Mm F hK φ z, Finset.smul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  cases n with
  | zero => simp
  | succ k =>
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    split_ifs with hx
    · -- Step 2: Absorb `ι (N'.idem z)` into the final algebra slot along the path ending at `z`.
      rw [Mm.smul_idem_act_succ hι hM]
      set a : Fin (k + 1) → A := fun t ↦
        Function.update (fun _ ↦ Matrix.fromBlocks N.coeff 0 0 N'.coeff) l
          (Matrix.fromBlocks 0 F 0 0) t (x t.castSucc) (x t.succ)
      have hlast : a (Fin.last k) * ι (N'.idem z) = a (Fin.last k) := by
        simp only [a, Fin.succ_last, hx]
        rcases eq_or_ne (Fin.last k) l with hkl | hkl
        · rw [hkl, Function.update_self]
          rcases x l.castSucc with w | y
          exacts [hFz w, by simp]
        · rw [Function.update_of_ne hkl]
          rcases x (Fin.last k).castSucc with w | y
          exacts [by simp, N'.coeff_mul_idem y z]
      rw [hlast, Function.update_eq_self]
    · exact smul_zero _

private theorem typeABox_homotopy_step [CharP R 2] (Mm : UngradedAInfinityRightModule d M)
    {F : Matrix X X' A} {G : Matrix X' X A} {H : Matrix X X A} {φ : X → M}
    (h_comp : typeABoxMap N' N Mm G (typeABoxMap N N' Mm F φ) + typeABoxMap N N Mm (F * G) φ =
      N.typeABoxDifferential Mm (typeABoxCompHomotopy N N' N Mm F G φ) +
        typeABoxCompHomotopy N N' N Mm F G (N.typeABoxDifferential Mm φ))
    (h_hom : typeABoxMap N N Mm (F * G) φ + typeABoxMap N N Mm N.idMorphism φ =
      N.typeABoxDifferential Mm (typeABoxMap N N Mm H φ) +
        typeABoxMap N N Mm H (N.typeABoxDifferential Mm φ))
    (h_id : typeABoxMap N N Mm N.idMorphism φ = φ) :
    typeABoxMap N' N Mm G (typeABoxMap N N' Mm F φ) + φ =
      N.typeABoxDifferential Mm (typeABoxCompHomotopy N N' N Mm F G φ + typeABoxMap N N Mm H φ) +
        (typeABoxCompHomotopy N N' N Mm F G (N.typeABoxDifferential Mm φ) +
          typeABoxMap N N Mm H (N.typeABoxDifferential Mm φ)) := by
  have hsum := congrArg₂ (· + ·) h_comp h_hom
  rw [h_id] at hsum
  rw [map_add]
  have h2 := add_self_eq_zero_of_charTwo R (typeABoxMap N N Mm (F * G) φ)
  calc
    _ = (typeABoxMap N N Mm (F * G) φ + typeABoxMap N N Mm (F * G) φ) +
          (typeABoxMap N' N Mm G (typeABoxMap N N' Mm F φ) + φ) := by rw [h2, zero_add]
    _ = (typeABoxMap N' N Mm G (typeABoxMap N N' Mm F φ) + typeABoxMap N N Mm (F * G) φ) +
          (typeABoxMap N N Mm (F * G) φ + φ) := by abel
    _ = _ := by rw [hsum]; abel

end HomotopyHelpers

section RestrictedBoxTensor
variable {R A M : Type*} [CommRing R] [Ring A] [Algebra R A] [AddCommGroup M] [Module R M]
  [Module Aᵐᵒᵖ M] [SMulCommClass R Aᵐᵒᵖ M] {d : A →ₗ[R] A} {I : Type*} {ι : I → A}
  {X X' X'' : Type*} [Fintype X] [DecidableEq X] [Fintype X'] [DecidableEq X']
  [Fintype X''] [DecidableEq X'']
  {N : TypeDStructure d ι X} {N' : TypeDStructure d ι X'} {N'' : TypeDStructure d ι X''}

/-! ### Functoriality and homotopy invariance: operationally bounded regime -/

/-- For operationally bounded `Mm`, any `F ∈ morphisms N N'` maps row vectors into `boxTensor`. -/
theorem typeABoxMap_mem_boxTensor_of_act_eq_zero [CharP R 2]
    (Mm : UngradedAInfinityRightModule d M) (hι : ∀ s, d (ι s) = 0) (hM : Mm.IsIdempotentUnital ι)
    {K : ℕ} (hK : ∀ n, K ≤ n → Mm.act n = 0) {F : Matrix X X' A} (hF : F ∈ morphisms N N')
    (φ : X → M) : typeABoxMap N N' Mm F φ ∈ N'.boxTensor M :=
  mem_boxTensor_iff.mpr fun z ↦ smul_idem_typeABoxMap_apply (K := K) Mm hι hM F
    (fun n hn ↦ by simp [Mm.matrixAct_eq_zero_of_act_eq_zero _ (hK n hn)])
    φ z fun w ↦ (mem_morphisms_iff.mp hF w z).2

/-- For bounded `Mm` and homomorphism `G`, `typeABoxCompHomotopy` lands in `N''.boxTensor M`. -/
theorem typeABoxCompHomotopy_mem_boxTensor_of_act_eq_zero [CharP R 2]
    (N : TypeDStructure d ι X) (Mm : UngradedAInfinityRightModule d M) (hι : ∀ s, d (ι s) = 0)
    (hM : Mm.IsIdempotentUnital ι) {K : ℕ} (hK : ∀ n, K ≤ n → Mm.act n = 0)
    (F : Matrix X X' A) {G : Matrix X' X'' A} (hG : IsHomomorphism N' N'' G) (φ : X → M) :
    typeABoxCompHomotopy N N' N'' Mm F G φ ∈ N''.boxTensor M := by
  rw [mem_boxTensor_iff]
  intro z
  rw [typeABoxCompHomotopy_apply_eq_typeABoxMap N Mm F hG.1 hG.2 φ z]
  simpa [cone_idem] using smul_idem_typeABoxMap_apply (N := N) (N' := cone N' N'' G hG.1 hG.2)
    (K := K) Mm hι hM (Matrix.fromCols F 0)
    (fun n hn ↦ by simp [Mm.matrixAct_eq_zero_of_act_eq_zero _ (hK n hn)]) φ (Sum.inr z) (by simp)

section ActEqZeroAPI
variable [CharP R 2] (Mm : UngradedAInfinityRightModule d M) (hι : ∀ s, d (ι s) = 0)
  (hM : Mm.IsIdempotentUnital ι) {K : ℕ} (hK : ∀ n, K ≤ n → Mm.act n = 0)

/-- Restricted `R`-linear map `N.boxTensor M →ₗ[R] N'.boxTensor M` for bounded `Mm`. -/
noncomputable def typeABoxTensorMapOfActEqZero {F : Matrix X X' A} (hF : F ∈ morphisms N N') :
    N.boxTensor M →ₗ[R] N'.boxTensor M :=
  (typeABoxMap N N' Mm F).restrict fun φ _ ↦
    typeABoxMap_mem_boxTensor_of_act_eq_zero Mm hι hM hK hF φ

/-- Coercion of `typeABoxTensorMapOfActEqZero` applied to `φ` recovers `typeABoxMap N N' Mm F φ`. -/
@[simp, grind =] theorem coe_typeABoxTensorMapOfActEqZero_apply {F : Matrix X X' A}
    (hF : F ∈ morphisms N N') (φ : N.boxTensor M) :
    (typeABoxTensorMapOfActEqZero Mm hι hM hK hF φ : X' → M) = typeABoxMap N N' Mm F φ := by rfl

/-- The zero type `D` morphism induces the zero restricted `A∞` box-tensor map. -/
@[simp] theorem typeABoxTensorMapOfActEqZero_zero :
    typeABoxTensorMapOfActEqZero Mm hι hM hK (zero_mem (morphisms N N')) = 0 :=
  LinearMap.ext fun φ ↦ Subtype.ext (by simp)

/-- Addition of morphisms induces addition of restricted box-tensor maps. -/
theorem typeABoxTensorMapOfActEqZero_add {F G : Matrix X X' A} (hF : F ∈ morphisms N N')
    (hG : G ∈ morphisms N N') :
    typeABoxTensorMapOfActEqZero Mm hι hM hK (add_mem hF hG) =
      typeABoxTensorMapOfActEqZero Mm hι hM hK hF + typeABoxTensorMapOfActEqZero Mm hι hM hK hG :=
  LinearMap.ext fun φ ↦ Subtype.ext (by simp [typeABoxMap_add_of_act_eq_zero N N' Mm hK])

/-- The diagonal identity morphism `N.idMorphism` induces the identity map on `N.boxTensor M`. -/
@[simp] theorem typeABoxTensorMapOfActEqZero_idMorphism (N : TypeDStructure d ι X)
    (hι_idem : ∀ s, IsIdempotentElem (ι s)) :
    typeABoxTensorMapOfActEqZero Mm hι hM hK (idMorphism_mem_morphisms N hι_idem) = LinearMap.id :=
  LinearMap.ext fun φ ↦
    Subtype.ext (N.typeABoxMap_idMorphism_of_mem_boxTensor_of_act_eq_zero Mm hM hK φ.2)

/-- Restricted composition homotopy `N.boxTensor M →ₗ[R] N''.boxTensor M` for bounded `Mm`. -/
noncomputable def typeABoxTensorCompHomotopyOfActEqZero (N : TypeDStructure d ι X)
    (F : Matrix X X' A) {G : Matrix X' X'' A} (hG : IsHomomorphism N' N'' G) :
    N.boxTensor M →ₗ[R] N''.boxTensor M :=
  (typeABoxCompHomotopy N N' N'' Mm F G).restrict fun φ _ ↦
    typeABoxCompHomotopy_mem_boxTensor_of_act_eq_zero N Mm hι hM hK F hG φ

/-- Coercion of `typeABoxTensorCompHomotopyOfActEqZero` applied to `φ` recovers
`typeABoxCompHomotopy N N' N'' Mm F G φ`. -/
@[simp, grind =] theorem coe_typeABoxTensorCompHomotopyOfActEqZero_apply (N : TypeDStructure d ι X)
    (F : Matrix X X' A) {G : Matrix X' X'' A} (hG : IsHomomorphism N' N'' G) (φ : N.boxTensor M) :
    (typeABoxTensorCompHomotopyOfActEqZero Mm hι hM hK N F hG φ : X'' → M) =
      typeABoxCompHomotopy N N' N'' Mm F G φ := by rfl

/-- A type `D` homomorphism induces a chain map on `N.boxTensor M` for bounded `Mm`. -/
theorem typeABoxTensorMapOfActEqZero_comp_differential {F : Matrix X X' A}
    (hF : IsHomomorphism N N' F) :
    typeABoxTensorMapOfActEqZero Mm hι hM hK hF.1 ∘ₗ
        N.typeABoxTensorDifferentialOfActEqZero Mm hι hM hK =
      N'.typeABoxTensorDifferentialOfActEqZero Mm hι hM hK ∘ₗ
        typeABoxTensorMapOfActEqZero Mm hι hM hK hF.1 :=
  LinearMap.ext fun φ ↦ Subtype.ext <| by
    simpa using (typeABoxDifferential_typeABoxMap_of_morphismDifferential_eq_zero_of_act_eq_zero
      N N' Mm hK hF.2 φ).symm

/-- Restricted composition-homotopy relation `T_G ∘ T_F + T_{F * G} = ∂'' ∘ K + K ∘ ∂`. -/
theorem typeABoxTensorMapOfActEqZero_comp_add_mul {F : Matrix X X' A} {G : Matrix X' X'' A}
    (hF : IsHomomorphism N N' F) (hG : IsHomomorphism N' N'' G) :
    typeABoxTensorMapOfActEqZero Mm hι hM hK hG.1 ∘ₗ
        typeABoxTensorMapOfActEqZero Mm hι hM hK hF.1 +
      typeABoxTensorMapOfActEqZero Mm hι hM hK (mul_mem_morphisms hF.1 hG.1) =
      N''.typeABoxTensorDifferentialOfActEqZero Mm hι hM hK ∘ₗ
          typeABoxTensorCompHomotopyOfActEqZero Mm hι hM hK N F hG +
        typeABoxTensorCompHomotopyOfActEqZero Mm hι hM hK N F hG ∘ₗ
          N.typeABoxTensorDifferentialOfActEqZero Mm hι hM hK :=
  LinearMap.ext fun φ ↦ Subtype.ext <| by
    simpa using typeABoxMap_typeABoxMap_add_typeABoxMap_mul_of_act_eq_zero N N' N'' Mm hK
      hF.2 hG.1 hG.2 φ

/-- Induced `R`-linear map on Type `A`–Type `D` box-tensor homology for bounded `Mm`. -/
noncomputable def typeABoxTensorHomologyMapOfActEqZero {F : Matrix X X' A}
    (hF : IsHomomorphism N N' F) :
    N.typeABoxTensorHomologyOfActEqZero Mm hι hM hK →ₗ[R]
      N'.typeABoxTensorHomologyOfActEqZero Mm hι hM hK :=
  LinearMap.homologyMap _ _ _ (typeABoxTensorMapOfActEqZero_comp_differential Mm hι hM hK hF)

/-- Definitional equation for `typeABoxTensorHomologyMapOfActEqZero` via `LinearMap.homologyMap`. -/
theorem typeABoxTensorHomologyMapOfActEqZero_def {F : Matrix X X' A} (hF : IsHomomorphism N N' F) :
    typeABoxTensorHomologyMapOfActEqZero Mm hι hM hK hF = LinearMap.homologyMap _ _ _
      (typeABoxTensorMapOfActEqZero_comp_differential Mm hι hM hK hF) := by rfl

/-- Action of `typeABoxTensorHomologyMapOfActEqZero` on the homology class of a cycle `z`. -/
@[simp] theorem typeABoxTensorHomologyMapOfActEqZero_mk {F : Matrix X X' A}
    (hF : IsHomomorphism N N' F)
    (z : LinearMap.ker (N.typeABoxTensorDifferentialOfActEqZero Mm hι hM hK)) :
    typeABoxTensorHomologyMapOfActEqZero Mm hι hM hK hF (Submodule.Quotient.mk z) =
      Submodule.Quotient.mk ⟨typeABoxTensorMapOfActEqZero Mm hι hM hK hF.1 z,
        LinearMap.map_mem_ker_of_comp_eq _
          (typeABoxTensorMapOfActEqZero_comp_differential Mm hι hM hK hF) z.2⟩ :=
  LinearMap.homologyMap_mk _ _ _ _ z

/-- Chain-homotopic type `D` homomorphisms induce equal maps on `A∞` box-tensor homology. -/
theorem typeABoxTensorHomologyMapOfActEqZero_eq_of_areHomotopic {F G : Matrix X X' A}
    (hF : IsHomomorphism N N' F) (hG : IsHomomorphism N N' G) (hFG : AreHomotopic N N' F G) :
    typeABoxTensorHomologyMapOfActEqZero Mm hι hM hK hF =
      typeABoxTensorHomologyMapOfActEqZero Mm hι hM hK hG := by
  obtain ⟨H, hHm, hHd⟩ := hFG
  exact LinearMap.homologyMap_eq_of_add_eq_add _ _ _ _
    (typeABoxTensorMapOfActEqZero Mm hι hM hK hHm) fun φ ↦
      Subtype.ext <| by simpa using typeABoxMap_add_typeABoxMap_of_act_eq_zero N N' Mm hK hHd φ

/-- The identity homomorphism `N.idMorphism` induces the identity map on `A∞` box-tensor
homology in the operationally bounded regime. -/
@[simp] theorem typeABoxTensorHomologyMapOfActEqZero_idMorphism (N : TypeDStructure d ι X)
    (hι_idem : ∀ s, IsIdempotentElem (ι s)) :
    typeABoxTensorHomologyMapOfActEqZero Mm hι hM hK (isHomomorphism_idMorphism N hι_idem hι) =
      LinearMap.id := by
  ext z
  simp only [LinearMap.comp_apply, Submodule.mkQ_apply, LinearMap.id_apply,
    typeABoxTensorHomologyMapOfActEqZero_mk]
  exact congrArg Submodule.Quotient.mk
    (Subtype.ext (Subtype.ext
      (N.typeABoxMap_idMorphism_of_mem_boxTensor_of_act_eq_zero Mm hM hK z.1.2)))

/-- Functoriality of `typeABoxTensorHomologyMapOfActEqZero` under matrix multiplication. -/
theorem typeABoxTensorHomologyMapOfActEqZero_mul (hd : IsUngradedDGAlgebra d)
    {F : Matrix X X' A} {G : Matrix X' X'' A} (hF : IsHomomorphism N N' F)
    (hG : IsHomomorphism N' N'' G) :
    typeABoxTensorHomologyMapOfActEqZero Mm hι hM hK (hF.mul hd hG) =
      typeABoxTensorHomologyMapOfActEqZero Mm hι hM hK hG ∘ₗ
        typeABoxTensorHomologyMapOfActEqZero Mm hι hM hK hF := by
  rw [typeABoxTensorHomologyMapOfActEqZero_def, typeABoxTensorHomologyMapOfActEqZero_def,
    typeABoxTensorHomologyMapOfActEqZero_def, LinearMap.homologyMap_comp_homologyMap]
  refine (LinearMap.homologyMap_eq_of_add_eq_add _ _ _ _
    (typeABoxTensorCompHomotopyOfActEqZero Mm hι hM hK N F hG) fun φ ↦ ?_).symm
  exact congr($(typeABoxTensorMapOfActEqZero_comp_add_mul Mm hι hM hK hF hG) φ)

end ActEqZeroAPI

/-! ### Functoriality and homotopy invariance: strict-height regime -/

/-- Under strict heights on `N` and `N'`, any `F ∈ morphisms N N'` maps into `boxTensor`. -/
theorem typeABoxMap_mem_boxTensor_of_lt [CharP R 2] (Mm : UngradedAInfinityRightModule d M)
    (hι : ∀ s, d (ι s) = 0) (hM : Mm.IsIdempotentUnital ι) {h : X → ℕ}
    (hh : ∀ x y, N.coeff x y ≠ 0 → h x < h y) {h' : X' → ℕ}
    (hh' : ∀ x y, N'.coeff x y ≠ 0 → h' x < h' y) {F : Matrix X X' A}
    (hF : F ∈ morphisms N N') (φ : X → M) : typeABoxMap N N' Mm F φ ∈ N'.boxTensor M :=
  mem_boxTensor_iff.mpr fun z ↦ smul_idem_typeABoxMap_apply Mm hι hM F
    (matrixAct_fromBlocks_eq_zero_of_lt Mm hh hh' F) φ z fun w ↦ (mem_morphisms_iff.mp hF w z).2

/-- Under strict heights on `N, N', N''` and homomorphism `G`, `K_{F,G}` lands in `boxTensor`. -/
theorem typeABoxCompHomotopy_mem_boxTensor_of_lt [CharP R 2] (N : TypeDStructure d ι X)
    (Mm : UngradedAInfinityRightModule d M) (hι : ∀ s, d (ι s) = 0) (hM : Mm.IsIdempotentUnital ι)
    {h : X → ℕ} (hh : ∀ x y, N.coeff x y ≠ 0 → h x < h y) {h' : X' → ℕ}
    (hh' : ∀ x y, N'.coeff x y ≠ 0 → h' x < h' y) {h'' : X'' → ℕ}
    (hh'' : ∀ x y, N''.coeff x y ≠ 0 → h'' x < h'' y) (F : Matrix X X' A) {G : Matrix X' X'' A}
    (hG : IsHomomorphism N' N'' G) (φ : X → M) :
    typeABoxCompHomotopy N N' N'' Mm F G φ ∈ N''.boxTensor M := by
  rw [mem_boxTensor_iff]
  intro z
  rw [typeABoxCompHomotopy_apply_eq_typeABoxMap N Mm F hG.1 hG.2 φ z]
  obtain ⟨hcone_fn, hcone_lt⟩ := exists_lt_fromBlocks hh' hh'' G
  have hcone : ∀ a b, (cone N' N'' G hG.1 hG.2).coeff a b ≠ 0 →
      hcone_fn a < hcone_fn b := fun a b hab ↦
    hcone_lt a b (by rwa [cone_coeff] at hab)
  simpa [cone_idem] using smul_idem_typeABoxMap_apply (N := N) (N' := cone N' N'' G hG.1 hG.2)
    Mm hι hM (Matrix.fromCols F 0)
    (matrixAct_fromBlocks_eq_zero_of_lt Mm hh hcone (Matrix.fromCols F 0)) φ (Sum.inr z) (by simp)

section LtAPI
variable [CharP R 2] (Mm : UngradedAInfinityRightModule d M) (hι : ∀ s, d (ι s) = 0)
  (hM : Mm.IsIdempotentUnital ι)

section LtTwo
variable {h : X → ℕ} (hh : ∀ x y, N.coeff x y ≠ 0 → h x < h y)
  {h' : X' → ℕ} (hh' : ∀ x y, N'.coeff x y ≠ 0 → h' x < h' y)

/-- Restricted `R`-linear map `N.boxTensor M →ₗ[R] N'.boxTensor M` under strict height functions. -/
noncomputable def typeABoxTensorMapOfLt {F : Matrix X X' A} (hF : F ∈ morphisms N N') :
    N.boxTensor M →ₗ[R] N'.boxTensor M :=
  (typeABoxMap N N' Mm F).restrict fun φ _ ↦ typeABoxMap_mem_boxTensor_of_lt Mm hι hM hh hh' hF φ

/-- Coercion of `typeABoxTensorMapOfLt` applied to `φ` recovers `typeABoxMap N N' Mm F φ`. -/
@[simp, grind =] theorem coe_typeABoxTensorMapOfLt_apply {F : Matrix X X' A}
    (hF : F ∈ morphisms N N') (φ : N.boxTensor M) :
    (typeABoxTensorMapOfLt Mm hι hM hh hh' hF φ : X' → M) = typeABoxMap N N' Mm F φ := by rfl

/-- The zero type `D` morphism induces the zero restricted `A∞` box-tensor map under strict
height functions. -/
@[simp] theorem typeABoxTensorMapOfLt_zero :
    typeABoxTensorMapOfLt Mm hι hM hh hh' (zero_mem (morphisms N N')) = 0 :=
  LinearMap.ext fun φ ↦ Subtype.ext (by simp)

/-- Addition of morphisms induces addition of restricted box-tensor maps under strict heights. -/
theorem typeABoxTensorMapOfLt_add {F G : Matrix X X' A} (hF : F ∈ morphisms N N')
    (hG : G ∈ morphisms N N') :
    typeABoxTensorMapOfLt Mm hι hM hh hh' (add_mem hF hG) =
      typeABoxTensorMapOfLt Mm hι hM hh hh' hF + typeABoxTensorMapOfLt Mm hι hM hh hh' hG :=
  LinearMap.ext fun φ ↦ Subtype.ext (by simp [typeABoxMap_add_of_lt N N' Mm h hh h' hh'])

/-- A type `D` homomorphism induces a chain map on `N.boxTensor M` under strict height functions. -/
theorem typeABoxTensorMapOfLt_comp_differential {F : Matrix X X' A} (hF : IsHomomorphism N N' F) :
    typeABoxTensorMapOfLt Mm hι hM hh hh' hF.1 ∘ₗ N.typeABoxTensorDifferentialOfLt Mm hι hM hh =
      N'.typeABoxTensorDifferentialOfLt Mm hι hM hh' ∘ₗ
        typeABoxTensorMapOfLt Mm hι hM hh hh' hF.1 :=
  LinearMap.ext fun φ ↦ Subtype.ext <| by
    simpa using (typeABoxDifferential_typeABoxMap_of_morphismDifferential_eq_zero_of_lt
      N N' Mm h hh h' hh' hF.2 φ).symm

/-- Induced `R`-linear map on Type `A`–Type `D` box-tensor homology under strict heights. -/
noncomputable def typeABoxTensorHomologyMapOfLt {F : Matrix X X' A} (hF : IsHomomorphism N N' F) :
    N.typeABoxTensorHomologyOfLt Mm hι hM hh →ₗ[R] N'.typeABoxTensorHomologyOfLt Mm hι hM hh' :=
  LinearMap.homologyMap _ _ _ (typeABoxTensorMapOfLt_comp_differential Mm hι hM hh hh' hF)

/-- Definitional equation for `typeABoxTensorHomologyMapOfLt` via `LinearMap.homologyMap`. -/
theorem typeABoxTensorHomologyMapOfLt_def {F : Matrix X X' A} (hF : IsHomomorphism N N' F) :
    typeABoxTensorHomologyMapOfLt Mm hι hM hh hh' hF = LinearMap.homologyMap _ _ _
      (typeABoxTensorMapOfLt_comp_differential Mm hι hM hh hh' hF) := by rfl

/-- Action of `typeABoxTensorHomologyMapOfLt` on the homology class of a cycle `z`. -/
@[simp] theorem typeABoxTensorHomologyMapOfLt_mk {F : Matrix X X' A} (hF : IsHomomorphism N N' F)
    (z : LinearMap.ker (N.typeABoxTensorDifferentialOfLt Mm hι hM hh)) :
    typeABoxTensorHomologyMapOfLt Mm hι hM hh hh' hF (Submodule.Quotient.mk z) =
      Submodule.Quotient.mk ⟨typeABoxTensorMapOfLt Mm hι hM hh hh' hF.1 z,
        LinearMap.map_mem_ker_of_comp_eq _
          (typeABoxTensorMapOfLt_comp_differential Mm hι hM hh hh' hF) z.2⟩ :=
  LinearMap.homologyMap_mk _ _ _ _ z

/-- Chain-homotopic type `D` homomorphisms induce equal maps on `A∞` box-tensor homology. -/
theorem typeABoxTensorHomologyMapOfLt_eq_of_areHomotopic {F G : Matrix X X' A}
    (hF : IsHomomorphism N N' F) (hG : IsHomomorphism N N' G) (hFG : AreHomotopic N N' F G) :
    typeABoxTensorHomologyMapOfLt Mm hι hM hh hh' hF =
      typeABoxTensorHomologyMapOfLt Mm hι hM hh hh' hG := by
  obtain ⟨H, hHm, hHd⟩ := hFG
  exact LinearMap.homologyMap_eq_of_add_eq_add _ _ _ _
    (typeABoxTensorMapOfLt Mm hι hM hh hh' hHm) fun φ ↦
      Subtype.ext <| by simpa using typeABoxMap_add_typeABoxMap_of_lt N N' Mm h hh h' hh' hHd φ
end LtTwo

/-- The diagonal identity morphism `N.idMorphism` induces the identity map on `N.boxTensor M`
under a strict height function. -/
@[simp] theorem typeABoxTensorMapOfLt_idMorphism (N : TypeDStructure d ι X)
    (hι_idem : ∀ s, IsIdempotentElem (ι s)) {h : X → ℕ} (hh : ∀ x y, N.coeff x y ≠ 0 → h x < h y) :
    typeABoxTensorMapOfLt Mm hι hM hh hh (idMorphism_mem_morphisms N hι_idem) = LinearMap.id :=
  LinearMap.ext fun φ ↦ Subtype.ext (N.typeABoxMap_idMorphism_of_mem_boxTensor_of_lt Mm hM hh φ.2)

/-- The identity homomorphism `N.idMorphism` induces the identity map on `A∞` box-tensor
homology in the strict-height regime. -/
@[simp] theorem typeABoxTensorHomologyMapOfLt_idMorphism (N : TypeDStructure d ι X)
    (hι_idem : ∀ s, IsIdempotentElem (ι s)) {h : X → ℕ} (hh : ∀ x y, N.coeff x y ≠ 0 → h x < h y) :
    typeABoxTensorHomologyMapOfLt Mm hι hM hh hh (isHomomorphism_idMorphism N hι_idem hι) =
      LinearMap.id := by
  ext z
  simp only [LinearMap.comp_apply, Submodule.mkQ_apply, LinearMap.id_apply,
    typeABoxTensorHomologyMapOfLt_mk]
  exact congrArg Submodule.Quotient.mk
    (Subtype.ext (Subtype.ext (N.typeABoxMap_idMorphism_of_mem_boxTensor_of_lt Mm hM hh z.1.2)))

section LtThree
variable {h : X → ℕ} (hh : ∀ x y, N.coeff x y ≠ 0 → h x < h y)
  {h' : X' → ℕ} (hh' : ∀ x y, N'.coeff x y ≠ 0 → h' x < h' y)
  {h'' : X'' → ℕ} (hh'' : ∀ x y, N''.coeff x y ≠ 0 → h'' x < h'' y)

/-- Restricted composition homotopy `N.boxTensor M →ₗ[R] N''.boxTensor M` under strict heights. -/
noncomputable def typeABoxTensorCompHomotopyOfLt (F : Matrix X X' A) {G : Matrix X' X'' A}
    (hG : IsHomomorphism N' N'' G) : N.boxTensor M →ₗ[R] N''.boxTensor M :=
  (typeABoxCompHomotopy N N' N'' Mm F G).restrict fun φ _ ↦
    typeABoxCompHomotopy_mem_boxTensor_of_lt N Mm hι hM hh hh' hh'' F hG φ

/-- Coercion of `typeABoxTensorCompHomotopyOfLt` applied to `φ` recovers
`typeABoxCompHomotopy N N' N'' Mm F G φ`. -/
@[simp, grind =] theorem coe_typeABoxTensorCompHomotopyOfLt_apply (F : Matrix X X' A)
    {G : Matrix X' X'' A} (hG : IsHomomorphism N' N'' G) (φ : N.boxTensor M) :
    (typeABoxTensorCompHomotopyOfLt Mm hι hM hh hh' hh'' F hG φ : X'' → M) =
      typeABoxCompHomotopy N N' N'' Mm F G φ := by rfl

/-- Restricted composition-homotopy relation `T_G ∘ T_F + T_{F * G} = ∂'' ∘ K + K ∘ ∂`. -/
theorem typeABoxTensorMapOfLt_comp_add_mul {F : Matrix X X' A} {G : Matrix X' X'' A}
    (hF : IsHomomorphism N N' F) (hG : IsHomomorphism N' N'' G) :
    typeABoxTensorMapOfLt Mm hι hM hh' hh'' hG.1 ∘ₗ typeABoxTensorMapOfLt Mm hι hM hh hh' hF.1 +
      typeABoxTensorMapOfLt Mm hι hM hh hh'' (mul_mem_morphisms hF.1 hG.1) =
      N''.typeABoxTensorDifferentialOfLt Mm hι hM hh'' ∘ₗ
          typeABoxTensorCompHomotopyOfLt Mm hι hM hh hh' hh'' F hG +
        typeABoxTensorCompHomotopyOfLt Mm hι hM hh hh' hh'' F hG ∘ₗ
          N.typeABoxTensorDifferentialOfLt Mm hι hM hh :=
  LinearMap.ext fun φ ↦ Subtype.ext <| by
    simpa using typeABoxMap_typeABoxMap_add_typeABoxMap_mul_of_lt N N' N'' Mm h hh h' hh' h'' hh''
      hF.2 hG.1 hG.2 φ

/-- Functoriality of `typeABoxTensorHomologyMapOfLt` under matrix multiplication. -/
theorem typeABoxTensorHomologyMapOfLt_mul (hd : IsUngradedDGAlgebra d) {F : Matrix X X' A}
    {G : Matrix X' X'' A} (hF : IsHomomorphism N N' F) (hG : IsHomomorphism N' N'' G) :
    typeABoxTensorHomologyMapOfLt Mm hι hM hh hh'' (hF.mul hd hG) =
      typeABoxTensorHomologyMapOfLt Mm hι hM hh' hh'' hG ∘ₗ
        typeABoxTensorHomologyMapOfLt Mm hι hM hh hh' hF := by
  rw [typeABoxTensorHomologyMapOfLt_def, typeABoxTensorHomologyMapOfLt_def,
    typeABoxTensorHomologyMapOfLt_def, LinearMap.homologyMap_comp_homologyMap]
  refine (LinearMap.homologyMap_eq_of_add_eq_add _ _ _ _
    (typeABoxTensorCompHomotopyOfLt Mm hι hM hh hh' hh'' F hG) fun φ ↦ ?_).symm
  exact congr($(typeABoxTensorMapOfLt_comp_add_mul Mm hι hM hh hh' hh'' hF hG) φ)
end LtThree

end LtAPI

/-! #### Compatibility with ungraded differential right modules -/

section DifferentialModuleComparison

variable [IsScalarTower R Aᵐᵒᵖ M] [CharP R 2] (hι : ∀ s, d (ι s) = 0) {dM : M →ₗ[R] M}
  (hM : IsUngradedDGRightModule d dM) {K : ℕ}
  (hK : ∀ n, K ≤ n → hM.toUngradedAInfinityRightModule.act n = 0)

/-- For differential right modules, `typeABoxTensorDifferentialOfActEqZero` recovers
`N.boxTensorDifferential hι hM`. -/
theorem typeABoxTensorDifferentialOfActEqZero_toUngradedAInfinityRightModule
    (N : TypeDStructure d ι X) :
    N.typeABoxTensorDifferentialOfActEqZero hM.toUngradedAInfinityRightModule hι
      (hM.isIdempotentUnital_toUngradedAInfinityRightModule ι) hK = N.boxTensorDifferential hι hM :=
  LinearMap.ext fun φ ↦
    Subtype.ext (by simp [N.typeABoxDifferential_toUngradedAInfinityRightModule hM])

/-- For differential right modules, `typeABoxTensorMapOfActEqZero` equals `boxTensorMap M hF`. -/
theorem typeABoxTensorMapOfActEqZero_toUngradedAInfinityRightModule {F : Matrix X X' A}
    (hF : F ∈ morphisms N N') :
    typeABoxTensorMapOfActEqZero hM.toUngradedAInfinityRightModule hι
      (hM.isIdempotentUnital_toUngradedAInfinityRightModule ι) hK hF = boxTensorMap M hF :=
  LinearMap.ext fun φ ↦ Subtype.ext (by simp [typeABoxMap_toUngradedAInfinityRightModule hM N N' F])

/-- Under `LinearMap.homologyCongr`, `typeABoxTensorHomologyMapOfActEqZero` agrees with
`boxTensorHomologyMap`. -/
theorem typeABoxTensorHomologyMap_toUngradedAInfinityRightModule {F : Matrix X X' A}
    (hF : IsHomomorphism N N' F) :
    (LinearMap.homologyCongr
          (typeABoxTensorDifferentialOfActEqZero_toUngradedAInfinityRightModule hι hM hK N')
          _ _).toLinearMap ∘ₗ
        typeABoxTensorHomologyMapOfActEqZero hM.toUngradedAInfinityRightModule hι
          (hM.isIdempotentUnital_toUngradedAInfinityRightModule ι) hK hF =
      boxTensorHomologyMap M hι hM hF ∘ₗ (LinearMap.homologyCongr
          (typeABoxTensorDifferentialOfActEqZero_toUngradedAInfinityRightModule hι hM hK N)
          _ _).toLinearMap := by
  ext z
  simp only [LinearMap.comp_apply, Submodule.mkQ_apply, LinearEquiv.coe_coe,
    typeABoxTensorHomologyMapOfActEqZero_mk, LinearMap.homologyCongr_mk, boxTensorHomologyMap_mk]
  exact congrArg Submodule.Quotient.mk (Subtype.ext
    (congr($(typeABoxTensorMapOfActEqZero_toUngradedAInfinityRightModule hι hM hK hF.1) z.1)))

end DifferentialModuleComparison

end RestrictedBoxTensor

end TypeDStructure

/-! ### `TypeDHomotopyEquiv` invariance of bounded Type `A`–Type `D` box-tensor homology -/

section TypeDHomotopyEquivBoxTensor

open TauCeti.TypeDStructure TypeDStructure

variable {R A M : Type*} [CommRing R] [Ring A] [Algebra R A] [AddCommGroup M] [Module R M]
  [Module Aᵐᵒᵖ M] [SMulCommClass R Aᵐᵒᵖ M] {d : A →ₗ[R] A} {I : Type*} {ι : I → A}
  {X X' : Type*} [Fintype X] [DecidableEq X] [Fintype X'] [DecidableEq X']
  {N : TypeDStructure d ι X} {N' : TypeDStructure d ι X'}

section ActEqZeroEquiv

variable [CharP R 2] (Mm : UngradedAInfinityRightModule d M) (hι : ∀ s, d (ι s) = 0)
  (hM : Mm.IsIdempotentUnital ι) {K : ℕ} (hK : ∀ n, K ≤ n → Mm.act n = 0)

/-- **Bounded Type `A`–Type `D` Box-Tensor Homology Equivalence (Operationally Bounded Module)**:
every `e : TypeDHomotopyEquiv N N'` induces an `R`-linear isomorphism on `A∞` box-tensor
homology. -/
noncomputable def TypeDHomotopyEquiv.typeABoxTensorHomologyEquivOfActEqZero
    (e : TypeDHomotopyEquiv N N') :
    N.typeABoxTensorHomologyOfActEqZero Mm hι hM hK ≃ₗ[R]
      N'.typeABoxTensorHomologyOfActEqZero Mm hι hM hK :=
  LinearMap.homologyEquivOfChainHomotopyCharTwo _ _ _ _
    (typeABoxTensorMapOfActEqZero_comp_differential Mm hι hM hK e.isHomomorphism_toMatrix)
    (typeABoxTensorMapOfActEqZero_comp_differential Mm hι hM hK e.isHomomorphism_invMatrix)
    (typeABoxTensorCompHomotopyOfActEqZero Mm hι hM hK N e.toMatrix e.isHomomorphism_invMatrix +
      typeABoxTensorMapOfActEqZero Mm hι hM hK e.homotopyLeft_mem)
    (typeABoxTensorCompHomotopyOfActEqZero Mm hι hM hK N' e.invMatrix e.isHomomorphism_toMatrix +
      typeABoxTensorMapOfActEqZero Mm hι hM hK e.homotopyRight_mem)
    (fun φ ↦ Subtype.ext <| by
      simpa using typeABox_homotopy_step Mm
        (typeABoxMap_typeABoxMap_add_typeABoxMap_mul_of_act_eq_zero N N' N Mm hK
          e.isHomomorphism_toMatrix.2 e.isHomomorphism_invMatrix.1 e.isHomomorphism_invMatrix.2 φ)
        (typeABoxMap_add_typeABoxMap_of_act_eq_zero N N Mm hK e.mul_inv_add_id.symm φ)
        (N.typeABoxMap_idMorphism_of_mem_boxTensor_of_act_eq_zero Mm hM hK φ.2))
    (fun ψ ↦ Subtype.ext <| by
      simpa using typeABox_homotopy_step Mm
        (typeABoxMap_typeABoxMap_add_typeABoxMap_mul_of_act_eq_zero N' N N' Mm hK
          e.isHomomorphism_invMatrix.2 e.isHomomorphism_toMatrix.1 e.isHomomorphism_toMatrix.2 ψ)
        (typeABoxMap_add_typeABoxMap_of_act_eq_zero N' N' Mm hK e.inv_mul_add_id.symm ψ)
        (N'.typeABoxMap_idMorphism_of_mem_boxTensor_of_act_eq_zero Mm hM hK ψ.2))

/-- The forward map of `TypeDHomotopyEquiv.typeABoxTensorHomologyEquivOfActEqZero e` coincides with
the homology map induced by `e.toMatrix`. -/
@[simp]
theorem TypeDHomotopyEquiv.typeABoxTensorHomologyEquivOfActEqZero_apply
    (e : TypeDHomotopyEquiv N N') (c : N.typeABoxTensorHomologyOfActEqZero Mm hι hM hK) :
    TypeDHomotopyEquiv.typeABoxTensorHomologyEquivOfActEqZero Mm hι hM hK e c =
      typeABoxTensorHomologyMapOfActEqZero Mm hι hM hK e.isHomomorphism_toMatrix c := by
  rw [TypeDHomotopyEquiv.typeABoxTensorHomologyEquivOfActEqZero,
    LinearMap.homologyEquivOfChainHomotopyCharTwo_apply, typeABoxTensorHomologyMapOfActEqZero_def]

/-- The inverse map of `TypeDHomotopyEquiv.typeABoxTensorHomologyEquivOfActEqZero e` coincides with
the homology map induced by `e.invMatrix`. -/
@[simp]
theorem TypeDHomotopyEquiv.typeABoxTensorHomologyEquivOfActEqZero_symm_apply
    (e : TypeDHomotopyEquiv N N') (c : N'.typeABoxTensorHomologyOfActEqZero Mm hι hM hK) :
    (TypeDHomotopyEquiv.typeABoxTensorHomologyEquivOfActEqZero Mm hι hM hK e).symm c =
      typeABoxTensorHomologyMapOfActEqZero Mm hι hM hK e.isHomomorphism_invMatrix c := by
  rw [TypeDHomotopyEquiv.typeABoxTensorHomologyEquivOfActEqZero,
    LinearMap.homologyEquivOfChainHomotopyCharTwo_symm_apply,
    typeABoxTensorHomologyMapOfActEqZero_def]

end ActEqZeroEquiv

section LtEquiv

variable [CharP R 2] (Mm : UngradedAInfinityRightModule d M) (hι : ∀ s, d (ι s) = 0)
  (hM : Mm.IsIdempotentUnital ι) {h : X → ℕ} (hh : ∀ x y, N.coeff x y ≠ 0 → h x < h y)
  {h' : X' → ℕ} (hh' : ∀ x y, N'.coeff x y ≠ 0 → h' x < h' y)

/-- **Bounded Type `A`–Type `D` Box-Tensor Homology Equivalence (Strict Height Functions)**:
every `e : TypeDHomotopyEquiv N N'` induces an `R`-linear isomorphism on `A∞` box-tensor
homology. -/
noncomputable def TypeDHomotopyEquiv.typeABoxTensorHomologyEquivOfLt
    (e : TypeDHomotopyEquiv N N') :
    N.typeABoxTensorHomologyOfLt Mm hι hM hh ≃ₗ[R] N'.typeABoxTensorHomologyOfLt Mm hι hM hh' :=
  LinearMap.homologyEquivOfChainHomotopyCharTwo _ _ _ _
    (typeABoxTensorMapOfLt_comp_differential Mm hι hM hh hh' e.isHomomorphism_toMatrix)
    (typeABoxTensorMapOfLt_comp_differential Mm hι hM hh' hh e.isHomomorphism_invMatrix)
    (typeABoxTensorCompHomotopyOfLt Mm hι hM hh hh' hh e.toMatrix e.isHomomorphism_invMatrix +
      typeABoxTensorMapOfLt Mm hι hM hh hh e.homotopyLeft_mem)
    (typeABoxTensorCompHomotopyOfLt Mm hι hM hh' hh hh' e.invMatrix e.isHomomorphism_toMatrix +
      typeABoxTensorMapOfLt Mm hι hM hh' hh' e.homotopyRight_mem)
    (fun φ ↦ Subtype.ext <| by
      simpa using typeABox_homotopy_step Mm
        (typeABoxMap_typeABoxMap_add_typeABoxMap_mul_of_lt N N' N Mm h hh h' hh' h hh
          e.isHomomorphism_toMatrix.2 e.isHomomorphism_invMatrix.1 e.isHomomorphism_invMatrix.2 φ)
        (typeABoxMap_add_typeABoxMap_of_lt N N Mm h hh h hh e.mul_inv_add_id.symm φ)
        (N.typeABoxMap_idMorphism_of_mem_boxTensor_of_lt Mm hM hh φ.2))
    (fun ψ ↦ Subtype.ext <| by
      simpa using typeABox_homotopy_step Mm
        (typeABoxMap_typeABoxMap_add_typeABoxMap_mul_of_lt N' N N' Mm h' hh' h hh h' hh'
          e.isHomomorphism_invMatrix.2 e.isHomomorphism_toMatrix.1 e.isHomomorphism_toMatrix.2 ψ)
        (typeABoxMap_add_typeABoxMap_of_lt N' N' Mm h' hh' h' hh' e.inv_mul_add_id.symm ψ)
        (N'.typeABoxMap_idMorphism_of_mem_boxTensor_of_lt Mm hM hh' ψ.2))

/-- The forward map of `TypeDHomotopyEquiv.typeABoxTensorHomologyEquivOfLt e` coincides with the
homology map induced by `e.toMatrix`. -/
@[simp]
theorem TypeDHomotopyEquiv.typeABoxTensorHomologyEquivOfLt_apply
    (e : TypeDHomotopyEquiv N N') (c : N.typeABoxTensorHomologyOfLt Mm hι hM hh) :
    TypeDHomotopyEquiv.typeABoxTensorHomologyEquivOfLt Mm hι hM hh hh' e c =
      typeABoxTensorHomologyMapOfLt Mm hι hM hh hh' e.isHomomorphism_toMatrix c := by
  rw [TypeDHomotopyEquiv.typeABoxTensorHomologyEquivOfLt,
    LinearMap.homologyEquivOfChainHomotopyCharTwo_apply, typeABoxTensorHomologyMapOfLt_def]

/-- The inverse map of `TypeDHomotopyEquiv.typeABoxTensorHomologyEquivOfLt e` coincides with the
homology map induced by `e.invMatrix`. -/
@[simp]
theorem TypeDHomotopyEquiv.typeABoxTensorHomologyEquivOfLt_symm_apply
    (e : TypeDHomotopyEquiv N N') (c : N'.typeABoxTensorHomologyOfLt Mm hι hM hh') :
    (TypeDHomotopyEquiv.typeABoxTensorHomologyEquivOfLt Mm hι hM hh hh' e).symm c =
      typeABoxTensorHomologyMapOfLt Mm hι hM hh' hh e.isHomomorphism_invMatrix c := by
  rw [TypeDHomotopyEquiv.typeABoxTensorHomologyEquivOfLt,
    LinearMap.homologyEquivOfChainHomotopyCharTwo_symm_apply, typeABoxTensorHomologyMapOfLt_def]

end LtEquiv

section DifferentialModuleComparisonEquiv

variable [IsScalarTower R Aᵐᵒᵖ M] [CharP R 2] (hι : ∀ s, d (ι s) = 0) {dM : M →ₗ[R] M}
  (hM : IsUngradedDGRightModule d dM) {K : ℕ}
  (hK : ∀ n, K ≤ n → hM.toUngradedAInfinityRightModule.act n = 0)

/-- Under `LinearMap.homologyCongr`, `typeABoxTensorHomologyEquivOfActEqZero` agrees with
`TypeDHomotopyEquiv.boxTensorHomologyEquiv`. -/
theorem TypeDHomotopyEquiv.typeABoxTensorHomologyEquiv_toDGModule (e : TypeDHomotopyEquiv N N') :
    (TypeDHomotopyEquiv.typeABoxTensorHomologyEquivOfActEqZero
        hM.toUngradedAInfinityRightModule hι
        (hM.isIdempotentUnital_toUngradedAInfinityRightModule ι) hK e).trans
      (LinearMap.homologyCongr
        (typeABoxTensorDifferentialOfActEqZero_toUngradedAInfinityRightModule hι hM hK N') _ _) =
      (LinearMap.homologyCongr
        (typeABoxTensorDifferentialOfActEqZero_toUngradedAInfinityRightModule hι hM hK N) _ _).trans
        (e.boxTensorHomologyEquiv M hι hM) := by
  refine LinearEquiv.toLinearMap_injective ?_
  ext z
  simpa using congr($(typeABoxTensorHomologyMap_toUngradedAInfinityRightModule
    hι hM hK e.isHomomorphism_toMatrix) (Submodule.Quotient.mk z))

end DifferentialModuleComparisonEquiv

end TypeDHomotopyEquivBoxTensor

/-! ### Non-formal strictly unital `A∞` module witness over `DualNumber (ZMod 2)` -/

section DualNumberMasseyWitness

private abbrev D2 := DualNumber (ZMod 2)

private abbrev M2 := ZMod 2 × ZMod 2

namespace DualNumberMassey

/-- Augmentation right `DualNumber (ZMod 2)`-module action on `ZMod 2 × ZMod 2` via `x.fst`. -/
scoped instance instModuleDualNumberOpProdZModTwo :
    Module (DualNumber (ZMod 2))ᵐᵒᵖ (ZMod 2 × ZMod 2) where
  smul q u := (unop q).fst • u
  one_smul u := one_smul (ZMod 2) u
  mul_smul q₁ q₂ u := by
    change ((unop q₂).fst * (unop q₁).fst) • u = (unop q₁).fst • (unop q₂).fst • u
    rw [mul_comm, mul_smul]
  smul_zero q := smul_zero (unop q).fst
  smul_add q u v := smul_add (unop q).fst u v
  add_smul q₁ q₂ u := add_smul (unop q₁).fst (unop q₂).fst u
  zero_smul u := zero_smul (ZMod 2) u

/-- Scalar-multiplication commutativity for the augmentation action on `ZMod 2 × ZMod 2`. -/
scoped instance instSMulCommClassDualNumberOpProdZModTwo :
    SMulCommClass (ZMod 2) (DualNumber (ZMod 2))ᵐᵒᵖ (ZMod 2 × ZMod 2) :=
  ⟨fun r q u ↦ smul_comm r (unop q).fst u⟩

/-- Scalar-tower compatibility for the augmentation action on `ZMod 2 × ZMod 2`. -/
scoped instance instIsScalarTowerDualNumberOpProdZModTwo :
    IsScalarTower (ZMod 2) (DualNumber (ZMod 2))ᵐᵒᵖ (ZMod 2 × ZMod 2) :=
  ⟨fun r q u ↦ smul_assoc r (unop q).fst u⟩

end DualNumberMassey

open scoped DualNumberMassey

private def dualNumberMasseyActOne :
    MultilinearMap (RingHom.id (ZMod 2)) (fun _ : Fin 1 ↦ D2) (M2 →ₗ[ZMod 2] M2) :=
  MultilinearMap.ofSubsingleton (RingHom.id (ZMod 2)) D2 _ 0
    { toFun := fun x ↦ x.fst • LinearMap.id
      map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp [add_smul]
      map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp [mul_smul] }

private def dualNumberMasseyActTwo :
    MultilinearMap (RingHom.id (ZMod 2)) (fun _ : Fin 2 ↦ D2) (M2 →ₗ[ZMod 2] M2) where
  toFun a :=
    { toFun := fun u ↦ (0, u.1 * (a 0).snd * (a 1).snd)
      map_add' := fun _ _ ↦ Prod.ext (by simp) (by simp; ring)
      map_smul' := fun _ _ ↦ Prod.ext (by simp) (by simp; ring) }
  map_update_add' _ i _ _ := LinearMap.ext fun _ ↦
    Prod.ext (by simp) (by fin_cases i <;> simp <;> ring)
  map_update_smul' _ i _ _ := LinearMap.ext fun _ ↦
    Prod.ext (by simp) (by fin_cases i <;> simp <;> ring)

@[simp] private theorem dualNumberMasseyActOne_apply (a : Fin 1 → D2) (u : M2) :
    dualNumberMasseyActOne a u = (a 0).fst • u := rfl

@[simp] private theorem dualNumberMasseyActTwo_apply (a : Fin 2 → D2) (u : M2) :
    dualNumberMasseyActTwo a u = (0, u.1 * (a 0).snd * (a 1).snd) := rfl

private def dualNumberMasseyAct :
    (n : ℕ) → MultilinearMap (RingHom.id (ZMod 2)) (fun _ : Fin n ↦ D2) (M2 →ₗ[ZMod 2] M2)
  | 0 => 0
  | 1 => dualNumberMasseyActOne
  | 2 => dualNumberMasseyActTwo
  | _ + 3 => 0

private theorem dualNumberMasseyAct_eq_zero_of_three_le {n : ℕ} (hn : 3 ≤ n) :
    dualNumberMasseyAct n = 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
  rfl

private theorem dualNumberMasseyAct_stasheff_two (a : Fin 2 → D2) (u : M2) :
    ungradedStasheffComp dualNumberMasseyAct 2 a u +
      ungradedStasheffMul dualNumberMasseyAct 2 a u = 0 := by
  have h2 (z : ZMod 2) : z + z = 0 := add_self_eq_zero_of_charTwo (ZMod 2) z
  rw [ungradedStasheffComp_def, Fin.sum_univ_three, ungradedStasheffMul_succ,
    LinearMap.sum_apply, Fin.sum_univ_one]
  have hc : Fin.contractNth 0 (· * ·) a 0 = a 0 * a 1 := rfl
  refine Prod.ext ?_ ?_ <;> simp [dualNumberMasseyAct, hc, ← mul_assoc, h2]

private theorem dualNumberMasseyAct_stasheff_three (a : Fin 3 → D2) (u : M2) :
    ungradedStasheffComp dualNumberMasseyAct 3 a u +
      ungradedStasheffMul dualNumberMasseyAct 3 a u = 0 := by
  have h2 (z : ZMod 2) : z + z = 0 := add_self_eq_zero_of_charTwo (ZMod 2) z
  rw [ungradedStasheffComp_def, Fin.sum_univ_four, ungradedStasheffMul_succ,
    LinearMap.sum_apply, Fin.sum_univ_two]
  have hc00 : Fin.contractNth (0 : Fin 2).castSucc (· * ·) a 0 = a 0 * a 1 := rfl
  have hc01 : Fin.contractNth (0 : Fin 2).castSucc (· * ·) a 1 = a 2 := rfl
  have hc10 : Fin.contractNth (1 : Fin 2).castSucc (· * ·) a 0 = a 0 := rfl
  have hc11 : Fin.contractNth (1 : Fin 2).castSucc (· * ·) a 1 = a 1 * a 2 := rfl
  have hmk2 (h : 2 < 3) : (⟨2, h⟩ : Fin 3) = 2 := rfl
  have hval3 : ((3 : Fin 4) : ℕ) = 3 := rfl
  refine Prod.ext (by simp [dualNumberMasseyAct]) ?_
  simp only [Prod.snd_add, dualNumberMasseyAct, dualNumberMasseyActOne_apply,
    dualNumberMasseyActTwo_apply, Fin.val_zero, Fin.val_one, Fin.val_two, hval3, Fin.zero_eta,
    Fin.mk_one, hmk2, Fin.isValue, Nat.reduceSub, zero_apply, LinearMap.zero_apply, map_zero,
    Prod.snd_zero, zero_add, add_zero, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, hc00, hc01,
    hc10, hc11, DualNumber.snd_mul]
  calc
    _ = (u.1 * (a 0).fst * (a 1).snd * (a 2).snd + u.1 * (a 0).fst * (a 1).snd * (a 2).snd) +
        (u.1 * (a 0).snd * (a 1).snd * (a 2).fst + u.1 * (a 0).snd * (a 1).snd * (a 2).fst) +
        (u.1 * (a 0).snd * (a 1).fst * (a 2).snd + u.1 * (a 0).snd * (a 1).fst * (a 2).snd) :=
      by ring
    _ = 0 := by simp [h2]

private theorem dualNumberMasseyAct_stasheff_add_five (n : ℕ) (a : Fin (n + 5) → D2) (u : M2) :
    ungradedStasheffComp dualNumberMasseyAct (n + 5) a u +
      ungradedStasheffMul dualNumberMasseyAct (n + 5) a u = 0 := by
  have hcomp : ungradedStasheffComp dualNumberMasseyAct (n + 5) a u = 0 := by
    rw [ungradedStasheffComp_def]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rcases le_or_gt 3 (k : ℕ) with hk | hk
    · simp [dualNumberMasseyAct_eq_zero_of_three_le hk]
    · simp [dualNumberMasseyAct_eq_zero_of_three_le (n := n + 5 - k) (by omega)]
  have hmul : ungradedStasheffMul dualNumberMasseyAct (n + 5) a u = 0 := by
    rw [ungradedStasheffMul_succ, LinearMap.sum_apply]
    exact Finset.sum_eq_zero fun _ _ ↦ by
      simp [dualNumberMasseyAct_eq_zero_of_three_le (n := n + 4) (by omega)]
  rw [hcomp, hmul, add_zero]

private theorem dualNumberMasseyAct_stasheff (n : ℕ) (a : Fin n → D2) (u : M2) :
    ungradedStasheffComp dualNumberMasseyAct n a u +
        ungradedStasheffDiff dualNumberMasseyAct (0 : D2 →ₗ[ZMod 2] D2) n a u +
      ungradedStasheffMul dualNumberMasseyAct n a u = 0 := by
  -- Step 1: The differential term vanishes identically since `d = 0`.
  have hdiff : ungradedStasheffDiff dualNumberMasseyAct (0 : D2 →ₗ[ZMod 2] D2) n a u = 0 := by
    rw [ungradedStasheffDiff_def, LinearMap.sum_apply]
    exact Finset.sum_eq_zero fun l _ ↦ by
      rw [LinearMap.zero_apply, (dualNumberMasseyAct n).map_coord_zero l
        (Function.update_self l 0 a), LinearMap.zero_apply]
  rw [hdiff, add_zero]
  -- Step 2: Verify the Stasheff composition-vs-multiplication identity across arities.
  match n with
  | 0 => simp [ungradedStasheffComp_def, dualNumberMasseyAct]
  | 1 => simp [ungradedStasheffComp_def, Fin.sum_univ_two, ungradedStasheffMul_succ,
      dualNumberMasseyAct]
  | 2 => exact dualNumberMasseyAct_stasheff_two a u
  | 3 => exact dualNumberMasseyAct_stasheff_three a u
  | 4 =>
    rw [ungradedStasheffComp_def, Fin.sum_univ_five, ungradedStasheffMul_succ]
    simp [dualNumberMasseyAct]
  | n + 5 => exact dualNumberMasseyAct_stasheff_add_five n a u

/-- Explicit operationally bounded (`K = 3`) ungraded right `A∞` module on `ZMod 2 × ZMod 2` over
`(DualNumber (ZMod 2), 0)` with `m₁ = 0`, `m₂(u, x) = op x • u`, ternary Massey product
`m₃(u, x₁, x₂) = (0, u.1 * x₁.snd * x₂.snd)`, and `m_{n+1} = 0` for `n ≥ 3`. -/
def dualNumberMasseyModule : UngradedAInfinityRightModule
      (0 : DualNumber (ZMod 2) →ₗ[ZMod 2] DualNumber (ZMod 2)) (ZMod 2 × ZMod 2) where
  act := dualNumberMasseyAct
  stasheff := dualNumberMasseyAct_stasheff

/-- The unary differential `m₁ = act 0` of `dualNumberMasseyModule` vanishes identically. -/
@[simp] theorem dualNumberMasseyModule_act_zero : dualNumberMasseyModule.act 0 = 0 := by rfl

/-- Explicit formula for the ternary operation `m₃ = act 2` of `dualNumberMasseyModule`. -/
theorem dualNumberMasseyModule_act_two (a : Fin 2 → DualNumber (ZMod 2)) (u : ZMod 2 × ZMod 2) :
    dualNumberMasseyModule.act 2 a u = (0, u.1 * (a 0).snd * (a 1).snd) := by rfl

/-- Operational boundedness (`K = 3`) of `dualNumberMasseyModule`. -/
theorem dualNumberMasseyModule_act_eq_zero_of_three_le (n : ℕ) (hn : 3 ≤ n) :
    dualNumberMasseyModule.act n = 0 := dualNumberMasseyAct_eq_zero_of_three_le hn

/-- `dualNumberMasseyModule` is strictly unital over `fun _ : Unit ↦ (1 : DualNumber (ZMod 2))`. -/
theorem isIdempotentUnital_dualNumberMasseyModule :
    dualNumberMasseyModule.IsIdempotentUnital (fun _ : Unit ↦ (1 : DualNumber (ZMod 2))) where
  act_one _ _ := rfl
  act_eq_zero_of_eq_idem {n} hn a r _ ha := by
    rcases eq_or_lt_of_le hn with rfl | hn3
    · refine LinearMap.ext fun u ↦ Prod.ext rfl ?_
      change u.1 * (a 0).snd * (a 1).snd = 0
      have hsnd : (1 : D2).snd = 0 := rfl
      rcases Fin.exists_fin_two.mp ⟨r, rfl⟩ with rfl | rfl <;> rw [ha, hsnd] <;> ring
    · exact DFunLike.congr_fun (dualNumberMasseyModule_act_eq_zero_of_three_le n hn3) a

/-- Nontrivial ternary Massey product witness: `m₃((1, 0), ε, ε) = (0, 1)`. -/
@[simp] theorem dualNumberMasseyModule_act_two_eps :
    dualNumberMasseyModule.act 2 ![DualNumber.eps, DualNumber.eps] (1, 0) = (0, 1) := by
  ext <;> simp [dualNumberMasseyModule_act_two]

/-- The ternary operation `m₃ = act 2` of `dualNumberMasseyModule` is nonzero. -/
theorem dualNumberMasseyModule_act_two_ne_zero : dualNumberMasseyModule.act 2 ≠ 0 := fun h0 ↦ by
  have h := congr($(DFunLike.congr_fun h0 ![DualNumber.eps, DualNumber.eps]) (1, 0))
  simp [dualNumberMasseyModule_act_two_eps] at h

/-- Positive (non-formal, `act 2 ≠ 0`) and negative `IsIdempotentUnital` witnesses on
`ZMod 2 × ZMod 2`. -/
theorem exists_isIdempotentUnital_and_not_isIdempotentUnital : (∃ Mm : UngradedAInfinityRightModule
        (0 : DualNumber (ZMod 2) →ₗ[ZMod 2] DualNumber (ZMod 2)) (ZMod 2 × ZMod 2),
      Mm.act 2 ≠ 0 ∧ Mm.IsIdempotentUnital (fun _ : Unit ↦ (1 : DualNumber (ZMod 2)))) ∧
    (∃ Mm : UngradedAInfinityRightModule
        (0 : DualNumber (ZMod 2) →ₗ[ZMod 2] DualNumber (ZMod 2)) (ZMod 2 × ZMod 2),
      ¬ Mm.IsIdempotentUnital (fun _ : Unit ↦ (1 : DualNumber (ZMod 2)))) := by
  refine ⟨⟨dualNumberMasseyModule, dualNumberMasseyModule_act_two_ne_zero,
    isIdempotentUnital_dualNumberMasseyModule⟩,
    ⟨{ act := fun _ ↦ 0
       stasheff := fun n _ _ ↦ by
         cases n <;> simp [ungradedStasheffComp_def, ungradedStasheffDiff_def,
           ungradedStasheffMul_succ] }, ?_⟩⟩
  rw [UngradedAInfinityRightModule.isIdempotentUnital_iff]
  rintro ⟨h1, _⟩
  have hfst : (op (1 : D2) • ((1 : ZMod 2), (0 : ZMod 2))).1 = 1 := rfl
  have hz : (((0 : MultilinearMap (RingHom.id (ZMod 2)) (fun _ : Fin 1 ↦ D2) (M2 →ₗ[ZMod 2] M2))
      (fun _ ↦ 1)) (1, 0)).1 = 0 := rfl
  exact one_ne_zero (hfst.symm.trans ((congrArg Prod.fst (h1 (fun _ ↦ 1) (1, 0))).symm.trans hz))

-- Sanity check: `typeABoxTensorHomologyEquivOfActEqZero` and `typeABoxTensorHomologyEquivOfLt`
-- are jointly inhabited on the non-formal module `dualNumberMasseyModule` and a nontrivial
-- `TypeDHomotopyEquiv` over `DualNumber (ZMod 2)`.
example :
    let d0 : DualNumber (ZMod 2) →ₗ[ZMod 2] DualNumber (ZMod 2) := 0
    let ι1 : Unit → DualNumber (ZMod 2) := fun _ ↦ 1
    let N0 : TauCeti.TypeDStructure d0 ι1 (Fin 0) :=
      { idem := fun _ ↦ ()
        coeff := 0
        idem_mul_coeff := fun i ↦ Fin.elim0 i
        coeff_mul_idem := fun i ↦ Fin.elim0 i
        map_coeff_add_coeff_mul_coeff := Matrix.ext fun i _ ↦ Fin.elim0 i }
    let N2 : TauCeti.TypeDStructure d0 ι1 (Fin 2) :=
      { idem := fun _ ↦ ()
        coeff := Matrix.of ![![0, 1], ![0, 0]]
        idem_mul_coeff := fun _ _ ↦ one_mul _
        coeff_mul_idem := fun _ _ ↦ mul_one _
        map_coeff_add_coeff_mul_coeff := by
          refine Matrix.ext fun i j ↦ ?_
          fin_cases i <;> fin_cases j <;> simp [d0] }
    Nonempty
      (N2.typeABoxTensorHomologyOfActEqZero dualNumberMasseyModule (fun _ ↦ rfl)
        isIdempotentUnital_dualNumberMasseyModule
        dualNumberMasseyModule_act_eq_zero_of_three_le ≃ₗ[ZMod 2]
      N0.typeABoxTensorHomologyOfActEqZero dualNumberMasseyModule (fun _ ↦ rfl)
        isIdempotentUnital_dualNumberMasseyModule
        dualNumberMasseyModule_act_eq_zero_of_three_le) ∧
    Nonempty
      (N2.typeABoxTensorHomologyOfLt dualNumberMasseyModule (fun _ ↦ rfl)
        isIdempotentUnital_dualNumberMasseyModule
        (h := Fin.val) (fun i j hij ↦ by
          fin_cases i <;> fin_cases j <;> simp_all [N2]) ≃ₗ[ZMod 2]
      N0.typeABoxTensorHomologyOfLt dualNumberMasseyModule (fun _ ↦ rfl)
        isIdempotentUnital_dualNumberMasseyModule
        (h := Fin.elim0) (fun i ↦ Fin.elim0 i)) := by
  intro d0 ι1 N0 N2
  let e : TauCeti.TypeDHomotopyEquiv N2 N0 :=
    { toMatrix := 0
      invMatrix := 0
      homotopyLeft := Matrix.of ![![0, 0], ![1, 0]]
      homotopyRight := 0
      isHomomorphism_toMatrix := TauCeti.TypeDStructure.isHomomorphism_zero N2 N0
      isHomomorphism_invMatrix := TauCeti.TypeDStructure.isHomomorphism_zero N0 N2
      homotopyLeft_mem := TauCeti.TypeDStructure.mem_morphisms_iff.mpr fun _ _ ↦
        ⟨one_mul _, mul_one _⟩
      homotopyRight_mem := zero_mem _
      mul_inv_add_id := by
        refine Matrix.ext fun i j ↦ ?_
        fin_cases i <;> fin_cases j <;>
          simp [N2, ι1, d0, TauCeti.TypeDStructure.idMorphism_apply,
            TauCeti.TypeDStructure.morphismDifferential_apply]
      inv_mul_add_id := Matrix.ext fun i _ ↦ Fin.elim0 i }
  exact
    ⟨⟨TypeDHomotopyEquiv.typeABoxTensorHomologyEquivOfActEqZero dualNumberMasseyModule
        (fun _ ↦ rfl) isIdempotentUnital_dualNumberMasseyModule
        dualNumberMasseyModule_act_eq_zero_of_three_le e⟩,
      ⟨TypeDHomotopyEquiv.typeABoxTensorHomologyEquivOfLt dualNumberMasseyModule
        (fun _ ↦ rfl) isIdempotentUnital_dualNumberMasseyModule
        (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [N2])
        (fun i ↦ Fin.elim0 i) e⟩⟩

end DualNumberMasseyWitness

end PaperLib.LowDimTopology.Bordered.TypeA
