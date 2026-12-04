/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.RingTheory.GlobalDimension

import Mathlib.Algebra.Category.ModuleCat.ProjectiveDimension
import Mathlib.RingTheory.Flat.Localization
import TauCeti.RingTheory.TensorProduct.CentralBaseChange

/-!
# Central Scalar Extension and Maximal-Spectrum Localization of Global Dimension

This module develops functorial central scalar extension of left modules over algebras along
commutative base-ring morphisms, commutation with finitely supported direct sums, preservation of
projectivity and flat projective-dimension bounds (`CategoryTheory.projectiveDimension`), central
localization of cyclic quotients, local-to-global descent of projectivity, projective dimension,
and left global dimension (`TauCeti.globalDimension`) over the maximal spectrum of a commutative
Noetherian base ring, and module compatibility witnesses for
`PaperLib.Algebra.TensorProduct.IsCompatibleBaseChangeModule`.

All results are proved unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.TensorProduct.AlgebraTensorModule.baseChangeSMul`,
  `PaperLib.TensorProduct.AlgebraTensorModule.instModuleBaseChange`: central scalar action of
  `S ⊗[C] R` on `S ⊗[C] M` along a commutative `C`-algebra `S`.
* `PaperLib.Algebra.TensorProduct.IsCompatibleBaseChangeModule`: compatibility typeclass for
  `(S ⊗[C] R)`-module structures on `S ⊗[C] M`.
* `PaperLib.LinearMap.algebraBaseChange`, `PaperLib.Finsupp.algebraBaseChangeLinearEquiv`:
  functorial central scalar extension of left `R`-linear maps and commutation with finitely
  supported direct sums.
* `PaperLib.Algebra.localizationTensorQuotientToLinearMap`,
  `PaperLib.Algebra.localizationTensorQuotientLinearEquiv`: canonical isomorphism identifying
  `Localization T ⊗[C] (R ⧸ I)` with `(Localization T ⊗[C] R) ⧸ J` for any left ideal `J` and
  its contraction `I`.

## Main results

* `PaperLib.Module.Projective.algebraBaseChange`,
  `PaperLib.ModuleCat.hasProjectiveDimensionLE_algebraBaseChange_of_flat`,
  `PaperLib.ModuleCat.projectiveDimension_algebraBaseChange_le_of_flat`: preservation of
  projectivity and flat projective-dimension upper bounds under central base change.
* `PaperLib.Localization.exists_mk'_one_tmul`,
  `PaperLib.Algebra.globalDimension_localization_tensor_le`: single-denominator representation in
  `Localization T ⊗[C] N` and non-increase of `TauCeti.globalDimension` under central
  localization.
* `PaperLib.Module.projective_iff_forall_maximalSpectrum_baseChange`,
  `PaperLib.ModuleCat.hasProjectiveDimensionLE_iff_forall_maximalSpectrum_baseChange`,
  `PaperLib.ModuleCat.projectiveDimension_eq_iSup_maximalSpectrum_baseChange`,
  `PaperLib.Algebra.globalDimension_eq_iSup_maximalSpectrum`: maximal-spectrum local-to-global
  descent of projectivity, projective dimension, and left global dimension for module-finite
  algebras over commutative Noetherian rings.
* `PaperLib.Algebra.TensorProduct.exists_nontrivial_isCompatibleBaseChangeModule`,
  `PaperLib.Algebra.TensorProduct.exists_nontrivial_not_isCompatibleBaseChangeModule`: positive and
  negative compatibility witnesses for
  `PaperLib.Algebra.TensorProduct.IsCompatibleBaseChangeModule`.

## References

* [H. Cartan and S. Eilenberg, *Homological Algebra*][cartan-eilenberg-1956] (1956), Princeton
  University Press, Princeton, NJ, Ch. VI–VII, MR77480.
* [H. Matsumura, *Commutative Ring Theory*][matsumura1987] (1987), Cambridge University Press,
  §§3–4, 7, doi:10.1017/cbo9781139171762, ISBN 9781139171762.
* [C. A. Weibel, *The K-book: an introduction to algebraic K-theory*][Weibel2013] (2013), Graduate
  Studies in Mathematics 145, Ch. I, §2 (Lemma 2.4), ISBN 978-0-8218-9132-2.

## Tags

central localization, base change, projective dimension, global dimension, maximal spectrum
-/

public section

open scoped TensorProduct

namespace PaperLib

section BaseChangeModule

variable {C S R M : Type*} [CommSemiring C] [CommSemiring S] [Algebra C S] [Semiring R]
  [Algebra C R] [AddCommMonoid M] [Module C M] [Module R M]

private lemma hsmul_mk_apply {α β : Type*} (f : α → β → β) (a : α) (b : β) :
    @HSMul.hSMul α β β (@instHSMul α β ⟨f⟩) a b = f a b := rfl

namespace TensorProduct.AlgebraTensorModule

variable (C S R M) in
/-- Bilinear scalar action map `(S ⊗[C] R) →ₗ[C] (S ⊗[C] M) →ₗ[C] (S ⊗[C] M)` sending `s₁ ⊗ₜ r` and
`s₂ ⊗ₜ m` to `(s₁ * s₂) ⊗ₜ (r • m)`. -/
def baseChangeSMul [IsScalarTower C R M] :
    (S ⊗[C] R) →ₗ[C] (S ⊗[C] M) →ₗ[C] (S ⊗[C] M) :=
  _root_.TensorProduct.map₂ (_root_.LinearMap.mul C S)
    (_root_.Algebra.lsmul C C M).toLinearMap

/-- Action of `PaperLib.TensorProduct.AlgebraTensorModule.baseChangeSMul` on pure tensors. -/
@[simp, grind =]
theorem baseChangeSMul_tmul [IsScalarTower C R M] (s₁ s₂ : S) (r : R) (m : M) :
    baseChangeSMul C S R M (s₁ ⊗ₜ[C] r) (s₂ ⊗ₜ[C] m) = (s₁ * s₂) ⊗ₜ[C] (r • m) := by
  simp [baseChangeSMul]

/-- Left `(S ⊗[C] R)`-module structure on `S ⊗[C] M` along a commutative `C`-algebra `S`. -/
@[instance_reducible]
scoped instance (priority := low) instModuleBaseChange [IsScalarTower C R M] :
    _root_.Module (S ⊗[C] R) (S ⊗[C] M) where
  smul z x := baseChangeSMul C S R M z x
  one_smul x := by
    rw [hsmul_mk_apply, _root_.Algebra.TensorProduct.one_def]
    exact _root_.TensorProduct.inductionOn x (fun _ _ ↦ by simp)
      fun _ _ hu hv ↦ by rw [map_add, hu, hv]
  mul_smul z₁ z₂ x := by
    simp only [hsmul_mk_apply]
    refine _root_.TensorProduct.inductionOn z₁ (fun _ _ ↦ _root_.TensorProduct.inductionOn z₂
      (fun _ _ ↦ _root_.TensorProduct.inductionOn x
        (fun _ _ ↦ by
          simp [_root_.Algebra.TensorProduct.tmul_mul_tmul, mul_assoc, mul_smul])
        (fun _ _ hu hv ↦ by rw [map_add, map_add, map_add, hu, hv]))
      (fun _ _ hu hv ↦ by
        rw [mul_add, map_add, _root_.LinearMap.add_apply, hu, hv, map_add,
          _root_.LinearMap.add_apply, map_add]))
      (fun _ _ hu hv ↦ by
        rw [add_mul, map_add, _root_.LinearMap.add_apply, map_add,
          _root_.LinearMap.add_apply, hu, hv])
  smul_zero z := map_zero (baseChangeSMul C S R M z)
  smul_add z := map_add (baseChangeSMul C S R M z)
  add_smul _ _ _ := by
    simp only [hsmul_mk_apply, map_add, _root_.LinearMap.add_apply]
  zero_smul _ := by
    simp only [hsmul_mk_apply, map_zero, _root_.LinearMap.zero_apply]

end TensorProduct.AlgebraTensorModule

namespace Algebra.TensorProduct

variable (C S R M) in
/-- Compatibility predicate asserting `(s₁ ⊗ₜ r) • (s₂ ⊗ₜ m) = (s₁ * s₂) ⊗ₜ (r • m)` on
`S ⊗[C] M`. -/
class IsCompatibleBaseChangeModule [_root_.Module (S ⊗[C] R) (S ⊗[C] M)] : Prop where
  /-- Pure-tensor scalar multiplication law for `S ⊗[C] R` acting on `S ⊗[C] M`. -/
  tmul_smul_tmul (s₁ s₂ : S) (r : R) (m : M) :
    (s₁ ⊗ₜ[C] r) • (s₂ ⊗ₜ[C] m) = (s₁ * s₂) ⊗ₜ[C] (r • m)

/-- Equivalence unfolding `PaperLib.Algebra.TensorProduct.IsCompatibleBaseChangeModule` into the
pure-tensor scalar multiplication law. -/
theorem isCompatibleBaseChangeModule_iff [_root_.Module (S ⊗[C] R) (S ⊗[C] M)] :
    IsCompatibleBaseChangeModule C S R M ↔
      ∀ (s₁ s₂ : S) (r : R) (m : M),
        (s₁ ⊗ₜ[C] r) • (s₂ ⊗ₜ[C] m) = (s₁ * s₂) ⊗ₜ[C] (r • m) :=
  ⟨fun h ↦ h.tmul_smul_tmul, fun h ↦ ⟨h⟩⟩

variable (C S R) in
/-- Left multiplication on `S ⊗[C] R` satisfies `IsCompatibleBaseChangeModule`. -/
instance instIsCompatibleBaseChangeModuleSelf : IsCompatibleBaseChangeModule C S R R where
  tmul_smul_tmul := _root_.Algebra.TensorProduct.tmul_mul_tmul

variable (C S R M) in
open scoped _root_.PaperLib.TensorProduct.AlgebraTensorModule in
/-- `PaperLib.TensorProduct.AlgebraTensorModule.instModuleBaseChange` satisfies
`IsCompatibleBaseChangeModule`. -/
scoped instance (priority := low) instIsCompatibleBaseChangeModuleOfBaseChange
    [IsScalarTower C R M] :
    @IsCompatibleBaseChangeModule C S R M _ _ _ _ _ _ _ _
      PaperLib.TensorProduct.AlgebraTensorModule.instModuleBaseChange where
  tmul_smul_tmul s₁ s₂ r m := by
    change PaperLib.TensorProduct.AlgebraTensorModule.baseChangeSMul C S R M
      (s₁ ⊗ₜ[C] r) (s₂ ⊗ₜ[C] m) = _
    exact PaperLib.TensorProduct.AlgebraTensorModule.baseChangeSMul_tmul s₁ s₂ r m

/-- Pure-tensor scalar multiplication law for a compatible `(S ⊗[C] R)`-module `S ⊗[C] M`. -/
@[scoped simp, scoped grind =]
theorem tmul_smul_tmul [_root_.Module (S ⊗[C] R) (S ⊗[C] M)]
    [IsCompatibleBaseChangeModule C S R M] (s₁ s₂ : S) (r : R) (m : M) :
    (s₁ ⊗ₜ[C] r) • (s₂ ⊗ₜ[C] m) = (s₁ * s₂) ⊗ₜ[C] (r • m) :=
  IsCompatibleBaseChangeModule.tmul_smul_tmul s₁ s₂ r m

/-- Any compatible `(S ⊗[C] R)`-module structure on `S ⊗[C] M` forms a scalar tower over `S`. -/
scoped instance (priority := low) instIsScalarTowerBaseChangeLeft
    [_root_.Module (S ⊗[C] R) (S ⊗[C] M)] [IsCompatibleBaseChangeModule C S R M] :
    IsScalarTower S (S ⊗[C] R) (S ⊗[C] M) where
  smul_assoc s z x := _root_.TensorProduct.inductionOn z
    (fun _ _ ↦ _root_.TensorProduct.inductionOn x
      (fun _ _ ↦ by simp [_root_.TensorProduct.smul_tmul', mul_assoc])
      (fun _ _ hu hv ↦ by simp [smul_add, hu, hv]))
    (fun _ _ hu hv ↦ by simp [smul_add, add_smul, hu, hv])

end Algebra.TensorProduct

end BaseChangeModule

section AlgebraBaseChangeMap

variable {C S R M N : Type*}
  [CommSemiring C] [CommSemiring S] [Algebra C S] [Semiring R] [Algebra C R]
  [AddCommMonoid M] [Module C M] [Module R M] [IsScalarTower C R M]
  [AddCommMonoid N] [Module C N] [Module R N] [IsScalarTower C R N]
  [Module (S ⊗[C] R) (S ⊗[C] M)] [Algebra.TensorProduct.IsCompatibleBaseChangeModule C S R M]
  [Module (S ⊗[C] R) (S ⊗[C] N)] [Algebra.TensorProduct.IsCompatibleBaseChangeModule C S R N]

namespace LinearMap

open scoped _root_.PaperLib.Algebra.TensorProduct in
variable (C S R) in
/-- Central scalar extension `S ⊗[C] f : S ⊗[C] M → S ⊗[C] N` of a left `R`-linear map `f : M → N`
as an `(S ⊗[C] R)`-linear map. -/
def algebraBaseChange (f : M →ₗ[R] N) : S ⊗[C] M →ₗ[S ⊗[C] R] S ⊗[C] N where
  toFun := (f.restrictScalars C).lTensor S
  map_add' := map_add ((f.restrictScalars C).lTensor S)
  map_smul' z x := _root_.TensorProduct.inductionOn z
    (fun _ _ ↦ _root_.TensorProduct.inductionOn x (fun _ _ ↦ by simp)
      (fun _ _ hu hv ↦ by simp [smul_add, map_add, hu, hv]))
    (fun _ _ hu hv ↦ by simp [add_smul, map_add, hu, hv])

/-- Action of `PaperLib.LinearMap.algebraBaseChange` on a pure tensor `s ⊗ₜ[C] m`. -/
@[simp, grind =]
theorem algebraBaseChange_tmul (f : M →ₗ[R] N) (s : S) (m : M) :
    algebraBaseChange C S R f (s ⊗ₜ[C] m) = s ⊗ₜ[C] f m := by
  simp [algebraBaseChange]

variable (C S R M) in
/-- `PaperLib.LinearMap.algebraBaseChange` sends `LinearMap.id` on `M` to `LinearMap.id` on
`S ⊗[C] M`. -/
@[simp, grind =]
theorem algebraBaseChange_id :
    algebraBaseChange C S R (_root_.LinearMap.id : M →ₗ[R] M) = _root_.LinearMap.id := by
  ext x
  exact _root_.TensorProduct.inductionOn x (fun _ _ ↦ by simp)
    fun _ _ hu hv ↦ by simp [map_add, hu, hv]

variable (C S R) in
/-- `PaperLib.LinearMap.algebraBaseChange` preserves composition of left `R`-linear maps. -/
@[simp, grind =]
theorem algebraBaseChange_comp {P : Type*} [AddCommMonoid P] [Module C P] [Module R P]
    [IsScalarTower C R P] [Module (S ⊗[C] R) (S ⊗[C] P)]
    [Algebra.TensorProduct.IsCompatibleBaseChangeModule C S R P]
    (g : N →ₗ[R] P) (f : M →ₗ[R] N) :
    algebraBaseChange C S R (g.comp f) =
      (algebraBaseChange C S R g).comp (algebraBaseChange C S R f) := by
  ext x
  exact _root_.TensorProduct.inductionOn x (fun _ _ ↦ by simp)
    fun _ _ hu hv ↦ by simp [map_add, hu, hv]

end LinearMap

end AlgebraBaseChangeMap

section FinsuppBaseChange

open scoped _root_.PaperLib.TensorProduct.AlgebraTensorModule _root_.PaperLib.Algebra.TensorProduct

namespace Finsupp

/-- Canonical `(S ⊗[C] R)`-linear equivalence `S ⊗[C] (ι →₀ R) ≃ₗ[S ⊗[C] R] (ι →₀ S ⊗[C] R)`
commuting central scalar extension with finitely supported direct sums. -/
noncomputable def algebraBaseChangeLinearEquiv (C S R ι : Type*) [CommSemiring C]
    [CommSemiring S] [Algebra C S] [Semiring R] [Algebra C R] :
    (S ⊗[C] (ι →₀ R)) ≃ₗ[S ⊗[C] R] (ι →₀ S ⊗[C] R) :=
  let fwd : S ⊗[C] (ι →₀ R) →ₗ[C] (ι →₀ S ⊗[C] R) :=
    _root_.TensorProduct.lift ((_root_.Finsupp.lsum C).toLinearMap.comp
      (_root_.LinearMap.pi fun i ↦
        (_root_.TensorProduct.mk C S R).compr₂ (_root_.Finsupp.lsingle i)))
  let inv : (ι →₀ S ⊗[C] R) →ₗ[C] S ⊗[C] (ι →₀ R) :=
    _root_.Finsupp.lsum C fun i ↦
      _root_.LinearMap.lTensor S (_root_.Finsupp.lsingle i : R →ₗ[C] ι →₀ R)
  { toFun := fwd, invFun := inv, map_add' := map_add fwd
    map_smul' := fun z x ↦ _root_.TensorProduct.inductionOn z
      (fun _ _ ↦ _root_.TensorProduct.inductionOn x
        (fun _ g ↦ _root_.Finsupp.induction_linear g (by simp [fwd])
          (fun _ _ hg₁ hg₂ ↦ by
            rw [_root_.TensorProduct.tmul_add, smul_add, map_add, map_add, smul_add, hg₁, hg₂])
          (fun _ _ ↦ by
            simp [fwd, _root_.Finsupp.smul_single, smul_eq_mul,
              _root_.Algebra.TensorProduct.tmul_mul_tmul]))
        (fun _ _ hu hv ↦ by simp [smul_add, map_add, hu, hv]))
      (fun _ _ hu hv ↦ by simp [add_smul, map_add, hu, hv])
    left_inv := fun x ↦ _root_.TensorProduct.inductionOn x
      (fun _ g ↦ _root_.Finsupp.induction_linear g (by simp [fwd, inv])
        (fun _ _ hg₁ hg₂ ↦ by
          simp [_root_.TensorProduct.tmul_add, map_add, hg₁, hg₂])
        (fun _ _ ↦ by simp [fwd, inv]))
      (fun _ _ hu hv ↦ by simp [map_add, hu, hv])
    right_inv := fun h ↦ _root_.Finsupp.induction_linear h (by simp [fwd, inv])
      (fun _ _ hh₁ hh₂ ↦ by simp [map_add, hh₁, hh₂])
      (fun i z ↦ _root_.TensorProduct.inductionOn z (fun _ _ ↦ by simp [fwd, inv])
        fun _ _ hu hv ↦ by
          rw [_root_.Finsupp.single_add, map_add, map_add]
          exact congrArg₂ (· + ·) hu hv) }

/-- Action of `PaperLib.Finsupp.algebraBaseChangeLinearEquiv` on
`s ⊗ₜ[C] Finsupp.single i r`. -/
@[simp, grind =]
theorem algebraBaseChangeLinearEquiv_tmul_single (C S R ι : Type*) [CommSemiring C]
    [CommSemiring S] [Algebra C S] [Semiring R] [Algebra C R] (s : S) (i : ι) (r : R) :
    algebraBaseChangeLinearEquiv C S R ι (s ⊗ₜ[C] _root_.Finsupp.single i r) =
      _root_.Finsupp.single i (s ⊗ₜ[C] r) := by
  simp [algebraBaseChangeLinearEquiv]

/-- Action of `(PaperLib.Finsupp.algebraBaseChangeLinearEquiv _ _ _ _).symm` on
`Finsupp.single i (s ⊗ₜ[C] r)`. -/
@[simp, grind =]
theorem algebraBaseChangeLinearEquiv_symm_single_tmul (C S R ι : Type*) [CommSemiring C]
    [CommSemiring S] [Algebra C S] [Semiring R] [Algebra C R] (i : ι) (s : S) (r : R) :
    (algebraBaseChangeLinearEquiv C S R ι).symm (_root_.Finsupp.single i (s ⊗ₜ[C] r)) =
      s ⊗ₜ[C] _root_.Finsupp.single i r :=
  LinearEquiv.symm_apply_eq _ |>.mpr (algebraBaseChangeLinearEquiv_tmul_single ..).symm

end Finsupp

end FinsuppBaseChange

section CentralLocalizationDescent

open CategoryTheory
open scoped _root_.PaperLib.TensorProduct.AlgebraTensorModule _root_.PaperLib.Algebra.TensorProduct

universe u

namespace Module.Projective

/-- Central scalar extension along a commutative `C`-algebra `S` sends projective left `R`-modules
`M` to projective left `(S ⊗[C] R)`-modules `S ⊗[C] M`. -/
theorem algebraBaseChange (C S R M : Type*) [CommSemiring C] [CommSemiring S]
    [Algebra C S] [Semiring R] [Algebra C R] [AddCommMonoid M] [Module C M] [Module R M]
    [IsScalarTower C R M] [Module (S ⊗[C] R) (S ⊗[C] M)]
    [Algebra.TensorProduct.IsCompatibleBaseChangeModule C S R M] [_root_.Module.Projective R M] :
    _root_.Module.Projective (S ⊗[C] R) (S ⊗[C] M) := by
  obtain ⟨s, hs⟩ := _root_.Module.projective_def'.mp ‹_root_.Module.Projective R M›
  let e := Finsupp.algebraBaseChangeLinearEquiv C S R M
  have hsplit : (LinearMap.algebraBaseChange C S R (_root_.Finsupp.linearCombination R id) ∘ₗ
      e.symm.toLinearMap) ∘ₗ (e.toLinearMap ∘ₗ LinearMap.algebraBaseChange C S R s) =
      _root_.LinearMap.id := by
    ext x
    simp only [_root_.LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
      LinearEquiv.symm_apply_apply]
    exact _root_.LinearMap.congr_fun
      ((LinearMap.algebraBaseChange_comp C S R
        (_root_.Finsupp.linearCombination R id) s).symm.trans
        (by rw [hs, LinearMap.algebraBaseChange_id])) x
  have : _root_.Module.Projective (S ⊗[C] R) (M →₀ S ⊗[C] R) := inferInstance
  exact _root_.Module.Projective.of_split (e.toLinearMap ∘ₗ LinearMap.algebraBaseChange C S R s)
    (LinearMap.algebraBaseChange C S R (_root_.Finsupp.linearCombination R id) ∘ₗ
      e.symm.toLinearMap) hsplit

end Module.Projective

private lemma hasProjectiveDimensionLE_algebraBaseChange_succ_of_ker {C S R P M : Type u}
    [CommRing C] [CommRing S] [Algebra C S] [Module.Flat C S] [Ring R] [Algebra C R]
    [AddCommGroup P] [Module C P] [Module R P] [IsScalarTower C R P] [Module.Projective R P]
    [AddCommGroup M] [Module C M] [Module R M] [IsScalarTower C R M]
    [Module (S ⊗[C] R) (S ⊗[C] M)] [Algebra.TensorProduct.IsCompatibleBaseChangeModule C S R M]
    {p : P →ₗ[R] M} (hp : Function.Surjective p) (n : ℕ) :
    HasProjectiveDimensionLE (_root_.ModuleCat.of (S ⊗[C] R) (S ⊗[C] M)) (n + 1) ↔
      HasProjectiveDimensionLE
        (_root_.ModuleCat.of (S ⊗[C] R) (S ⊗[C] _root_.LinearMap.ker p)) n := by
  let K := _root_.LinearMap.ker p
  let fS := LinearMap.algebraBaseChange C S R K.subtype
  let gS := LinearMap.algebraBaseChange C S R p
  have hf_eq : ⇑fS = ⇑((K.subtype.restrictScalars C).lTensor S) := rfl
  have hg_eq : ⇑gS = ⇑((p.restrictScalars C).lTensor S) := rfl
  have hfS : Function.Injective fS :=
    hf_eq ▸ Module.Flat.lTensor_preserves_injective_linearMap
      (K.subtype.restrictScalars C) K.subtype_injective
  have hgS : Function.Surjective gS :=
    hg_eq ▸ _root_.LinearMap.lTensor_surjective S (g := p.restrictScalars C) hp
  have hexS : Function.Exact fS gS := by
    rw [hf_eq, hg_eq]
    exact lTensor_exact S (fun y ↦ _root_.LinearMap.exact_subtype_ker_map p y) hp
  have hSS := _root_.ModuleCat.shortComplex_shortExact
    (_root_.ModuleCat.shortComplexOfCompEqZero fS gS
      (_root_.LinearMap.ext hexS.apply_apply_eq_zero))
    hexS hfS hgS
  have : Module.Projective (S ⊗[C] R) (S ⊗[C] P) := Module.Projective.algebraBaseChange C S R P
  exact hSS.hasProjectiveDimensionLT_X₃_iff n
    ((IsProjective.iff_projective (P := S ⊗[C] P)).mp this)

namespace ModuleCat

/-- Central scalar extension along a flat commutative `C`-algebra `S` preserves upper bounds
`CategoryTheory.HasProjectiveDimensionLE` on projective dimension of left `R`-modules. -/
theorem hasProjectiveDimensionLE_algebraBaseChange_of_flat (C S R : Type u)
    [CommRing C] [CommRing S] [Algebra C S] [Module.Flat C S] [Ring R] [Algebra C R]
    (M : Type u) [AddCommGroup M] [Module C M] [Module R M] [IsScalarTower C R M]
    [Module (S ⊗[C] R) (S ⊗[C] M)] [Algebra.TensorProduct.IsCompatibleBaseChangeModule C S R M]
    (n : ℕ) [HasProjectiveDimensionLE (_root_.ModuleCat.of R M) n] :
    HasProjectiveDimensionLE (_root_.ModuleCat.of (S ⊗[C] R) (S ⊗[C] M)) n := by
  induction n generalizing M with
  | zero =>
    have : _root_.Module.Projective R M :=
      (IsProjective.iff_projective (P := M)).mpr
        ((projective_iff_hasProjectiveDimensionLE_zero (_root_.ModuleCat.of R M)).mpr inferInstance)
    rw [← projective_iff_hasProjectiveDimensionLE_zero, ← IsProjective.iff_projective]
    exact Module.Projective.algebraBaseChange C S R M
  | succ n ih =>
    have : HasProjectiveDimensionLE
        (_root_.ModuleCat.of R
          (_root_.LinearMap.ker (_root_.Finsupp.linearCombination R (id : M → M)))) n :=
      ((_root_.Finsupp.linearCombination R (id : M → M)).hasProjectiveDimensionLE_succ_iff_ker
        (_root_.Finsupp.linearCombination_id_surjective R M) n).mp inferInstance
    exact (hasProjectiveDimensionLE_algebraBaseChange_succ_of_ker
      (_root_.Finsupp.linearCombination_id_surjective R M) n).mpr
      (ih (_root_.LinearMap.ker (_root_.Finsupp.linearCombination R (id : M → M))))

/-- Central scalar extension along a flat commutative `C`-algebra `S` does not increase
`CategoryTheory.projectiveDimension` of left `R`-modules (including the zero module `⊥`). -/
theorem projectiveDimension_algebraBaseChange_le_of_flat (C S R : Type u)
    [CommRing C] [CommRing S] [Algebra C S] [Module.Flat C S] [Ring R] [Algebra C R]
    (M : Type u) [AddCommGroup M] [Module C M] [Module R M] [IsScalarTower C R M]
    [Module (S ⊗[C] R) (S ⊗[C] M)] [Algebra.TensorProduct.IsCompatibleBaseChangeModule C S R M] :
    projectiveDimension (_root_.ModuleCat.of (S ⊗[C] R) (S ⊗[C] M)) ≤
      projectiveDimension (_root_.ModuleCat.of R M) :=
  projectiveDimension_le_of_hasProjectiveDimensionLT fun
    | 0, hn => by
      rw [hasProjectiveDimensionLT_zero_iff_isZero,
        _root_.ModuleCat.isZero_iff_subsingleton] at hn ⊢
      infer_instance
    | k + 1, hn => have : HasProjectiveDimensionLE (_root_.ModuleCat.of R M) k := hn
      hasProjectiveDimensionLE_algebraBaseChange_of_flat C S R M k

end ModuleCat

namespace Localization

/-- Every element of `Localization T ⊗[C] N` can be written as a single pure tensor
`IsLocalization.mk' (Localization T) 1 t ⊗ₜ[C] y` over a common denominator `t : T`. -/
theorem exists_mk'_one_tmul {C N : Type*} [CommRing C] (T : Submonoid C)
    [AddCommGroup N] [Module C N] (z : _root_.Localization T ⊗[C] N) :
    ∃ (t : T) (y : N), z = IsLocalization.mk' (_root_.Localization T) 1 t ⊗ₜ[C] y := by
  refine _root_.TensorProduct.inductionOn z (fun loc x ↦ ?_)
    (fun z₁ z₂ ⟨t₁, y₁, hz₁⟩ ⟨t₂, y₂, hz₂⟩ ↦ ?_)
  · obtain ⟨⟨c, t⟩, hloc⟩ := IsLocalization.surj T loc
    have hmk : loc = c • IsLocalization.mk' (_root_.Localization T) 1 t := by
      rw [_root_.Algebra.smul_def, ← hloc, mul_assoc, IsLocalization.mul_mk'_eq_mk'_of_mul,
        mul_one, IsLocalization.mk'_self, mul_one]
    exact ⟨t, c • x, by rw [hmk, _root_.TensorProduct.smul_tmul]⟩
  · subst hz₁ hz₂
    have hsmul (u v : T) :
        (v : C) • IsLocalization.mk' (_root_.Localization T) 1 (u * v) =
          IsLocalization.mk' (_root_.Localization T) 1 u := by
      rw [IsLocalization.eq_mk'_iff_mul_eq, _root_.Algebra.smul_def,
        mul_comm (algebraMap C (_root_.Localization T) v), mul_assoc, ← map_mul, mul_comm (v : C),
        ← Submonoid.coe_mul, IsLocalization.mk'_spec]
    refine ⟨t₁ * t₂, (t₂ : C) • y₁ + (t₁ : C) • y₂, ?_⟩
    rw [_root_.TensorProduct.tmul_add, ← _root_.TensorProduct.smul_tmul,
      ← _root_.TensorProduct.smul_tmul, hsmul t₁ t₂, mul_comm t₁ t₂, hsmul t₂ t₁]

end Localization

namespace Algebra

/-- Canonical `(Localization T ⊗[C] R)`-linear map
`Localization T ⊗[C] (R ⧸ I) → ((Localization T ⊗[C] R) ⧸ J)` for a left ideal `J` of
`Localization T ⊗[C] R` with contraction `I = {r ∈ R | 1 ⊗ₜ r ∈ J}`. -/
noncomputable def localizationTensorQuotientToLinearMap (C : Type*) [CommRing C]
    (T : Submonoid C) (R : Type*) [Ring R] [Algebra C R]
    (J : Ideal (_root_.Localization T ⊗[C] R)) :
    (_root_.Localization T ⊗[C]
      (R ⧸ J.comap (_root_.Algebra.TensorProduct.includeRight : R →ₐ[C] _))) →ₗ[
      _root_.Localization T ⊗[C] R] ((_root_.Localization T ⊗[C] R) ⧸ J) :=
  let f := _root_.TensorProduct.lift
    ((Submodule.liftQ
      ((J.comap (_root_.Algebra.TensorProduct.includeRight : R →ₐ[C] _)).restrictScalars C)
      ((_root_.TensorProduct.mk C (_root_.Localization T) R).flip.compr₂
        ((Submodule.mkQ J).restrictScalars C))
      fun _ hr ↦ _root_.LinearMap.ext fun loc ↦ by
        simpa [Submodule.Quotient.mk_eq_zero] using J.smul_mem (loc ⊗ₜ[C] (1 : R)) hr).comp
      (Submodule.Quotient.restrictScalarsEquiv C _).symm.toLinearMap).flip
  { toFun := f
    map_add' := map_add f
    map_smul' := fun z x ↦ _root_.TensorProduct.inductionOn z
      (fun _ _ ↦ _root_.TensorProduct.inductionOn x
        (fun loc₂ q ↦ by
          obtain ⟨r₂, rfl⟩ := Submodule.Quotient.mk_surjective
            (J.comap (_root_.Algebra.TensorProduct.includeRight : R →ₐ[C] _)) q
          rw [TensorProduct.tmul_smul_tmul, ← Submodule.Quotient.mk_smul, smul_eq_mul]
          change (Submodule.Quotient.mk ((_ * loc₂) ⊗ₜ[C] (_ * r₂)) : _ ⧸ J) =
            _ • (Submodule.Quotient.mk (loc₂ ⊗ₜ[C] r₂) : _ ⧸ J)
          simp [← Submodule.Quotient.mk_smul, smul_eq_mul])
        (fun _ _ hu hv ↦ by rw [smul_add, map_add, hu, hv, map_add, smul_add]))
      (fun u v hu hv ↦ by rw [add_smul, map_add, hu, hv]; exact (add_smul u v _).symm) }

/-- Action of `PaperLib.Algebra.localizationTensorQuotientToLinearMap` on
`loc ⊗ₜ[C] mk r`. -/
@[simp, grind =]
theorem localizationTensorQuotientToLinearMap_tmul_mk (C : Type*) [CommRing C]
    (T : Submonoid C) (R : Type*) [Ring R] [Algebra C R]
    (J : Ideal (_root_.Localization T ⊗[C] R)) (loc : _root_.Localization T) (r : R) :
    localizationTensorQuotientToLinearMap C T R J (loc ⊗ₜ[C] Submodule.Quotient.mk r) =
      Submodule.Quotient.mk (loc ⊗ₜ[C] r) := by
  rw [localizationTensorQuotientToLinearMap]; rfl

private lemma localizationTensorQuotientToLinearMap_bijective (C : Type*) [CommRing C]
    (T : Submonoid C) (R : Type*) [Ring R] [Algebra C R]
    (J : Ideal (_root_.Localization T ⊗[C] R)) :
    Function.Bijective (localizationTensorQuotientToLinearMap C T R J) := by
  let I : Ideal R := J.comap (_root_.Algebra.TensorProduct.includeRight : R →ₐ[C] _)
  refine ⟨?_, fun w ↦ ?_⟩
  · rw [← _root_.LinearMap.ker_eq_bot, eq_bot_iff]
    intro z hz; rw [_root_.LinearMap.mem_ker] at hz
    obtain ⟨t, q, rfl⟩ := Localization.exists_mk'_one_tmul T z
    obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective I q
    have hmem := (Submodule.Quotient.mk_eq_zero J).mp
      ((localizationTensorQuotientToLinearMap_tmul_mk C T R J _ r).symm.trans hz)
    have hmem1 : (1 : _root_.Localization T) ⊗ₜ[C] r ∈ J := by
      simpa [smul_eq_mul, _root_.Algebra.TensorProduct.tmul_mul_tmul] using
        J.smul_mem (algebraMap C (_root_.Localization T) t ⊗ₜ[C] (1 : R)) hmem
    simp [(Submodule.Quotient.mk_eq_zero I).mpr hmem1]
  · obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective J w
    exact _root_.TensorProduct.inductionOn z
      (fun loc r ↦ ⟨loc ⊗ₜ[C] Submodule.Quotient.mk r,
        localizationTensorQuotientToLinearMap_tmul_mk C T R J loc r⟩)
      fun _ _ ⟨u', hu'⟩ ⟨v', hv'⟩ ↦
        ⟨u' + v', by rw [map_add, hu', hv', Submodule.Quotient.mk_add]⟩

/-- Canonical `(Localization T ⊗[C] R)`-linear isomorphism
`Localization T ⊗[C] (R ⧸ I) ≃ₗ ((Localization T ⊗[C] R) ⧸ J)` for a left ideal `J` of
`Localization T ⊗[C] R` and its contraction `I = {r ∈ R | 1 ⊗ₜ r ∈ J}`. -/
noncomputable def localizationTensorQuotientLinearEquiv (C : Type*) [CommRing C]
    (T : Submonoid C) (R : Type*) [Ring R] [Algebra C R]
    (J : Ideal (_root_.Localization T ⊗[C] R)) :
    (_root_.Localization T ⊗[C]
      (R ⧸ J.comap (_root_.Algebra.TensorProduct.includeRight : R →ₐ[C] _))) ≃ₗ[
      _root_.Localization T ⊗[C] R] ((_root_.Localization T ⊗[C] R) ⧸ J) :=
  LinearEquiv.ofBijective (localizationTensorQuotientToLinearMap C T R J)
    (localizationTensorQuotientToLinearMap_bijective C T R J)

/-- Action of `PaperLib.Algebra.localizationTensorQuotientLinearEquiv` on
`loc ⊗ₜ[C] mk r`. -/
@[simp, grind =]
theorem localizationTensorQuotientLinearEquiv_tmul_mk (C : Type*) [CommRing C]
    (T : Submonoid C) (R : Type*) [Ring R] [Algebra C R]
    (J : Ideal (_root_.Localization T ⊗[C] R)) (loc : _root_.Localization T) (r : R) :
    localizationTensorQuotientLinearEquiv C T R J (loc ⊗ₜ[C] Submodule.Quotient.mk r) =
      Submodule.Quotient.mk (loc ⊗ₜ[C] r) :=
  localizationTensorQuotientToLinearMap_tmul_mk C T R J loc r

/-- Action of `(PaperLib.Algebra.localizationTensorQuotientLinearEquiv _ _ _ _).symm` on
`mk (loc ⊗ₜ[C] r)`. -/
@[simp, grind =]
theorem localizationTensorQuotientLinearEquiv_symm_mk_tmul (C : Type*) [CommRing C]
    (T : Submonoid C) (R : Type*) [Ring R] [Algebra C R]
    (J : Ideal (_root_.Localization T ⊗[C] R)) (loc : _root_.Localization T) (r : R) :
    (localizationTensorQuotientLinearEquiv C T R J).symm
      (Submodule.Quotient.mk (loc ⊗ₜ[C] r)) = loc ⊗ₜ[C] Submodule.Quotient.mk r :=
  LinearEquiv.symm_apply_eq _ |>.mpr
    (localizationTensorQuotientLinearEquiv_tmul_mk ..).symm

/-- For any commutative ring `C`, multiplicative submonoid `T` of `C`, and `C`-algebra `R`, central
localization `Localization T ⊗[C] R` does not increase `TauCeti.globalDimension`. -/
theorem globalDimension_localization_tensor_le (C : Type u) [CommRing C] (T : Submonoid C)
    (R : Type u) [Ring R] [Algebra C R] :
    TauCeti.globalDimension.{u} (_root_.Localization T ⊗[C] R) ≤ TauCeti.globalDimension.{u} R := by
  induction hdim : TauCeti.globalDimension.{u} R using WithBot.recBotCoe with
  | bot =>
    have : Subsingleton R := (TauCeti.globalDimension_eq_bot_iff R).mp hdim
    exact ((TauCeti.globalDimension_eq_bot_iff (_root_.Localization T ⊗[C] R)).mpr
      inferInstance).le
  | coe d =>
    induction d with
    | top => exact le_top
    | coe n =>
      refine ((TauCeti.globalDimension_le_tfae.{u}
        (_root_.Localization T ⊗[C] R) n).out 3 1).mp fun J ↦ ?_
      let I : Ideal R := J.comap (_root_.Algebra.TensorProduct.includeRight : R →ₐ[C] _)
      have : HasProjectiveDimensionLE (_root_.ModuleCat.of R (R ⧸ I)) n :=
        (TauCeti.globalDimension_le_iff_hasProjectiveDimensionLE R n).mp hdim.le
          (_root_.ModuleCat.of R (R ⧸ I))
      have : HasProjectiveDimensionLE
          (_root_.ModuleCat.of (_root_.Localization T ⊗[C] R)
            (_root_.Localization T ⊗[C] (R ⧸ I))) n :=
        ModuleCat.hasProjectiveDimensionLE_algebraBaseChange_of_flat
          C (_root_.Localization T) R (R ⧸ I) n
      exact _root_.ModuleCat.hasProjectiveDimensionLE_of_linearEquiv.{u, u}
        (M := _root_.ModuleCat.of (_root_.Localization T ⊗[C] R)
          (_root_.Localization T ⊗[C] (R ⧸ I)))
        (N := _root_.ModuleCat.of (_root_.Localization T ⊗[C] R)
          (Shrink.{u} ((_root_.Localization T ⊗[C] R) ⧸ J)))
        ((localizationTensorQuotientLinearEquiv C T R J).trans
          (Shrink.linearEquiv.{u} (_root_.Localization T ⊗[C] R)
            ((_root_.Localization T ⊗[C] R) ⧸ J)).symm) n

end Algebra

end CentralLocalizationDescent

section CentralLocalizationNoetherian

open CategoryTheory

universe u

private lemma projective_centralBaseChange_of_baseChange {C S R M : Type*}
    [CommRing C] [CommRing S] [Algebra C S] [Ring R] [Algebra C R]
    [AddCommGroup M] [Module C M] [Module R M] [IsScalarTower C R M]
    [instM : Module (S ⊗[C] R) (S ⊗[C] M)]
    [Algebra.TensorProduct.IsCompatibleBaseChangeModule C S R M]
    (h : @Module.Projective (S ⊗[C] R) _ (S ⊗[C] M) _ instM) :
    @Module.Projective (S ⊗[C] R) _ (S ⊗[C] M) _
      (TauCeti.CentralBaseChange.module C S R M) := by
  have hsmul (z : S ⊗[C] R) (x : S ⊗[C] M) :
      z • x = TauCeti.CentralBaseChange.lsmul C S R M z x := by
    induction z using _root_.TensorProduct.inductionOn with
    | tmul s₁ r =>
      induction x using _root_.TensorProduct.inductionOn with
      | tmul s₂ m =>
        have h1 :=
          @TauCeti.CentralBaseChange.tmul_smul_tmul C _ S _ _ R _ _ M _ _ _ _ s₁ s₂ r m
        rw [TauCeti.CentralBaseChange.smul_def] at h1
        rw [Algebra.TensorProduct.IsCompatibleBaseChangeModule.tmul_smul_tmul, h1]
      | add x y hx hy => rw [smul_add, map_add, hx, hy]
    | add z₁ z₂ hz₁ hz₂ =>
      rw [add_smul, map_add, _root_.LinearMap.add_apply, hz₁, hz₂]
  let f := @LinearMap.mk (S ⊗[C] R) (S ⊗[C] R) _ _ (RingHom.id _)
    (S ⊗[C] M) (S ⊗[C] M) _ _ instM (TauCeti.CentralBaseChange.module C S R M)
    ⟨id, fun _ _ ↦ rfl⟩ fun z x ↦ hsmul z x
  let e := @LinearEquiv.mk (S ⊗[C] R) (S ⊗[C] R) _ _ (RingHom.id _) (RingHom.id _) _ _
    (S ⊗[C] M) (S ⊗[C] M) _ _ instM (TauCeti.CentralBaseChange.module C S R M)
    f id (fun _ ↦ rfl) (fun _ ↦ rfl)
  exact @Module.Projective.of_equiv _ _ _ _ _ _ _ _
    instM (TauCeti.CentralBaseChange.module C S R M) _ _ _ _ e h

private lemma projective_of_forall_maximalSpectrum_baseChange_aux {C R M : Type u}
    [CommRing C] [IsNoetherianRing C] [Ring R] [Algebra C R]
    [AddCommGroup M] [Module C M] [Module R M] [IsScalarTower C R M]
    [Module.Finite C M] [Module.FinitePresentation R M]
    [∀ m : MaximalSpectrum C,
      Module (_root_.Localization.AtPrime m.asIdeal ⊗[C] R)
        (_root_.Localization.AtPrime m.asIdeal ⊗[C] M)]
    [∀ m : MaximalSpectrum C,
      Algebra.TensorProduct.IsCompatibleBaseChangeModule C
        (_root_.Localization.AtPrime m.asIdeal) R M]
    (hloc : ∀ m : MaximalSpectrum C,
      Module.Projective (_root_.Localization.AtPrime m.asIdeal ⊗[C] R)
        (_root_.Localization.AtPrime m.asIdeal ⊗[C] M)) :
    Module.Projective R M := by
  have hS : ∀ (N : Type u) [AddCommGroup N] [Module C N] [Module.Finite C N],
      (∀ m : MaximalSpectrum C,
        Subsingleton (Localization.AtPrime m.asIdeal ⊗[C] N)) → Subsingleton N :=
    fun N _ _ _ h ↦ Module.subsingleton_of_localization_maximal
      (fun P _ ↦ Localization.AtPrime P ⊗[C] N)
      (fun P _ ↦ _root_.TensorProduct.mk C (Localization.AtPrime P) N 1) fun P hP ↦ h ⟨P, hP⟩
  exact @TauCeti.CentralBaseChange.projective_of_forall_projective C _ R _ _ M _ _ _ _
    (MaximalSpectrum C) (fun m ↦ Localization.AtPrime m.asIdeal) _ _ _ hS _ _ _
    fun m ↦ projective_centralBaseChange_of_baseChange (hloc m)

variable {C R : Type u} [CommRing C] [IsNoetherianRing C] [Ring R] [Algebra C R]
  [Module.Finite C R]

namespace Module

variable (C R) in
/-- Let `C` be a commutative Noetherian ring and `R` a module-finite `C`-algebra. A finitely
generated left `R`-module `M` is projective over `R` (`Module.Projective R M`) if and only if
`Localization.AtPrime m.asIdeal ⊗[C] M` is projective over `Localization.AtPrime m.asIdeal ⊗[C] R`
(with any compatible module structure) for every maximal ideal `m : MaximalSpectrum C`. -/
theorem projective_iff_forall_maximalSpectrum_baseChange {M : Type u} [AddCommGroup M]
    [Module C M] [_root_.Module R M] [IsScalarTower C R M] [_root_.Module.Finite R M]
    [∀ m : MaximalSpectrum C,
      _root_.Module (_root_.Localization.AtPrime m.asIdeal ⊗[C] R)
        (_root_.Localization.AtPrime m.asIdeal ⊗[C] M)]
    [∀ m : MaximalSpectrum C,
      Algebra.TensorProduct.IsCompatibleBaseChangeModule C
        (_root_.Localization.AtPrime m.asIdeal) R M] :
    _root_.Module.Projective R M ↔ ∀ m : MaximalSpectrum C,
      _root_.Module.Projective (_root_.Localization.AtPrime m.asIdeal ⊗[C] R)
        (_root_.Localization.AtPrime m.asIdeal ⊗[C] M) := by
  refine ⟨fun _ m ↦ Module.Projective.algebraBaseChange C
    (_root_.Localization.AtPrime m.asIdeal) R M, fun hloc ↦ ?_⟩
  have : IsNoetherianRing R := IsNoetherianRing.of_finite C R
  have : _root_.Module.Finite C M := _root_.Module.Finite.trans R M
  have : _root_.Module.FinitePresentation R M := _root_.Module.finitePresentation_of_finite R M
  exact projective_of_forall_maximalSpectrum_baseChange_aux hloc

end Module

namespace ModuleCat

variable (C R) in
/-- Let `C` be a commutative Noetherian ring and `R` a module-finite `C`-algebra. For any finitely
generated left `R`-module `M` and `n : ℕ`, `HasProjectiveDimensionLE (ModuleCat.of R M) n` holds if
and only if `HasProjectiveDimensionLE` holds for `Localization.AtPrime m.asIdeal ⊗[C] M` over
`Localization.AtPrime m.asIdeal ⊗[C] R` (with any compatible module structure) at every
`m : MaximalSpectrum C`. -/
theorem hasProjectiveDimensionLE_iff_forall_maximalSpectrum_baseChange (M : Type u)
    [AddCommGroup M] [Module C M] [_root_.Module R M] [IsScalarTower C R M]
    [_root_.Module.Finite R M]
    [instM : ∀ m : MaximalSpectrum C,
      _root_.Module (_root_.Localization.AtPrime m.asIdeal ⊗[C] R)
        (_root_.Localization.AtPrime m.asIdeal ⊗[C] M)]
    [instCompat : ∀ m : MaximalSpectrum C,
      Algebra.TensorProduct.IsCompatibleBaseChangeModule C
        (_root_.Localization.AtPrime m.asIdeal) R M] (n : ℕ) :
    HasProjectiveDimensionLE (_root_.ModuleCat.of R M) n ↔ ∀ m : MaximalSpectrum C,
      HasProjectiveDimensionLE
        (_root_.ModuleCat.of (_root_.Localization.AtPrime m.asIdeal ⊗[C] R)
          (_root_.Localization.AtPrime m.asIdeal ⊗[C] M)) n := by
  refine ⟨fun _ m ↦ hasProjectiveDimensionLE_algebraBaseChange_of_flat
    C (_root_.Localization.AtPrime m.asIdeal) R M n, fun hloc ↦ ?_⟩
  induction n generalizing M instM instCompat with
  | zero =>
    rw [← projective_iff_hasProjectiveDimensionLE_zero, ← IsProjective.iff_projective,
      Module.projective_iff_forall_maximalSpectrum_baseChange C R]
    exact fun m ↦
      (IsProjective.iff_projective (P := _root_.Localization.AtPrime m.asIdeal ⊗[C] M)).mpr
        ((projective_iff_hasProjectiveDimensionLE_zero _).mpr (hloc m))
  | succ n ih =>
    have : IsNoetherianRing R := IsNoetherianRing.of_finite C R
    obtain ⟨k, p, hp⟩ := _root_.Module.Finite.exists_fin' R M
    have : _root_.Module.Finite R (_root_.LinearMap.ker p) :=
      _root_.Module.Finite.iff_fg.mpr ((inferInstance : IsNoetherian R (Fin k → R)).noetherian _)
    open scoped _root_.PaperLib.TensorProduct.AlgebraTensorModule
      _root_.PaperLib.Algebra.TensorProduct in
    exact (p.hasProjectiveDimensionLE_succ_iff_ker hp n).mpr
      (ih (_root_.LinearMap.ker p) fun m ↦
        (hasProjectiveDimensionLE_algebraBaseChange_succ_of_ker
          (S := _root_.Localization.AtPrime m.asIdeal) hp n).mp (hloc m))

variable (C R) in
/-- For a module-finite algebra `R` over a commutative Noetherian ring `C` and a finitely generated
left `R`-module `M`, `CategoryTheory.projectiveDimension (ModuleCat.of R M)` equals the supremum of
the localized projective dimensions over `MaximalSpectrum C` (including `⊥` when `M` is zero). -/
theorem projectiveDimension_eq_iSup_maximalSpectrum_baseChange (M : Type u)
    [AddCommGroup M] [Module C M] [_root_.Module R M] [IsScalarTower C R M]
    [_root_.Module.Finite R M]
    [∀ m : MaximalSpectrum C,
      _root_.Module (_root_.Localization.AtPrime m.asIdeal ⊗[C] R)
        (_root_.Localization.AtPrime m.asIdeal ⊗[C] M)]
    [∀ m : MaximalSpectrum C,
      Algebra.TensorProduct.IsCompatibleBaseChangeModule C
        (_root_.Localization.AtPrime m.asIdeal) R M] :
    projectiveDimension (_root_.ModuleCat.of R M) = ⨆ m : MaximalSpectrum C,
      projectiveDimension (_root_.ModuleCat.of (_root_.Localization.AtPrime m.asIdeal ⊗[C] R)
        (_root_.Localization.AtPrime m.asIdeal ⊗[C] M)) := by
  refine eq_of_forall_ge_iff fun d ↦ ?_
  induction d using WithBot.recBotCoe with
  | bot =>
    simp only [le_bot_iff, projectiveDimension_eq_bot_iff,
      _root_.ModuleCat.isZero_iff_subsingleton, iSup_eq_bot]
    exact ⟨fun _ _ ↦ inferInstance, fun h ↦ _root_.Module.subsingleton_of_localization_maximal
      (fun P _ ↦ _root_.Localization.AtPrime P ⊗[C] M)
      (fun P _ ↦ _root_.TensorProduct.mk C (_root_.Localization.AtPrime P) M 1)
      fun P hP ↦ h ⟨P, hP⟩⟩
  | coe d =>
    induction d with
    | top => simp
    | coe n =>
      norm_cast
      simp only [projectiveDimension_le_iff, iSup_le_iff]
      exact hasProjectiveDimensionLE_iff_forall_maximalSpectrum_baseChange C R M n

end ModuleCat

namespace Algebra

variable (C R) in
/-- For a module-finite algebra `R` over a commutative Noetherian ring `C`, the left global
dimension `TauCeti.globalDimension.{u} R` equals the supremum of
`TauCeti.globalDimension.{u} (Localization.AtPrime m.asIdeal ⊗[C] R)` over `m : MaximalSpectrum C`
(including `⊥` when `R` is the zero ring). -/
theorem globalDimension_eq_iSup_maximalSpectrum :
    TauCeti.globalDimension.{u} R = ⨆ m : MaximalSpectrum C,
      TauCeti.globalDimension.{u} (_root_.Localization.AtPrime m.asIdeal ⊗[C] R) := by
  refine le_antisymm ?_
    (iSup_le fun m ↦ globalDimension_localization_tensor_le C m.asIdeal.primeCompl R)
  induction hsup : (⨆ m : MaximalSpectrum C,
      TauCeti.globalDimension.{u} (_root_.Localization.AtPrime m.asIdeal ⊗[C] R))
    using WithBot.recBotCoe with
  | bot =>
    have hsub : Subsingleton R := _root_.Module.subsingleton_of_localization_maximal
      (fun P _ ↦ _root_.Localization.AtPrime P ⊗[C] R)
      (fun P _ ↦ _root_.TensorProduct.mk C (_root_.Localization.AtPrime P) R 1) fun P hP ↦
        (TauCeti.globalDimension_eq_bot_iff _).mp (iSup_eq_bot.mp hsup ⟨P, hP⟩)
    exact ((TauCeti.globalDimension_eq_bot_iff R).mpr hsub).le
  | coe d =>
    induction d with
    | top => exact le_top
    | coe n =>
      refine ((TauCeti.globalDimension_le_tfae.{u} R n).out 3 1).mp fun I ↦ ?_
      have : _root_.Module.Finite R (R ⧸ I) :=
        _root_.Module.Finite.of_surjective I.mkQ I.mkQ_surjective
      open scoped _root_.PaperLib.TensorProduct.AlgebraTensorModule
        _root_.PaperLib.Algebra.TensorProduct in
      have hRI : HasProjectiveDimensionLE (_root_.ModuleCat.of R (R ⧸ I)) n :=
        (ModuleCat.hasProjectiveDimensionLE_iff_forall_maximalSpectrum_baseChange
          C R (R ⧸ I) n).mpr fun m ↦
          (TauCeti.globalDimension_le_iff_hasProjectiveDimensionLE
            (_root_.Localization.AtPrime m.asIdeal ⊗[C] R) n).mp
            ((le_iSup (fun q : MaximalSpectrum C ↦
              TauCeti.globalDimension.{u} (_root_.Localization.AtPrime q.asIdeal ⊗[C] R)) m).trans
              hsup.le)
            (_root_.ModuleCat.of (_root_.Localization.AtPrime m.asIdeal ⊗[C] R)
              (_root_.Localization.AtPrime m.asIdeal ⊗[C] (R ⧸ I)))
      exact _root_.ModuleCat.hasProjectiveDimensionLE_of_linearEquiv.{u, u}
        (M := _root_.ModuleCat.of R (R ⧸ I))
        (N := _root_.ModuleCat.of R (Shrink.{u} (R ⧸ I)))
        (Shrink.linearEquiv.{u} R (R ⧸ I)).symm n

end Algebra

end CentralLocalizationNoetherian

section BaseChangeModuleWitnesses

namespace Algebra.TensorProduct

/-- The tensor product `ℚ ⊗[ℚ] ℚ` over `ℚ` is nontrivial. -/
theorem nontrivial_rat_tensor_rat : Nontrivial (ℚ ⊗[ℚ] ℚ) :=
  (_root_.Algebra.TensorProduct.lid ℚ ℚ).toEquiv.nontrivial

/-- Canonical `(ℚ ⊗[ℚ] ℚ)`-module structure on `ℚ ⊗[ℚ] ℚ` satisfies
`IsCompatibleBaseChangeModule`. -/
theorem isCompatibleBaseChangeModule_rat :
    IsCompatibleBaseChangeModule ℚ ℚ ℚ ℚ := inferInstance

/-- Positive non-vacuity witness: there exist a `ℚ`-algebra `R` and an `R`-module `M` such that
`ℚ ⊗[ℚ] M` is nontrivial and carries a `(ℚ ⊗[ℚ] R)`-module structure satisfying
`PaperLib.Algebra.TensorProduct.IsCompatibleBaseChangeModule`. -/
theorem exists_nontrivial_isCompatibleBaseChangeModule :
    ∃ (R M : Type) (_ : Ring R) (_ : _root_.Algebra ℚ R) (_ : AddCommGroup M) (_ : Module ℚ M)
      (_ : Module R M) (_ : Module (ℚ ⊗[ℚ] R) (ℚ ⊗[ℚ] M)) (_ : Nontrivial (ℚ ⊗[ℚ] M)),
      IsCompatibleBaseChangeModule ℚ ℚ R M :=
  ⟨ℚ, ℚ, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, nontrivial_rat_tensor_rat, isCompatibleBaseChangeModule_rat⟩

end Algebra.TensorProduct

private lemma compHom_hsmul {R S : Type*} [Semiring R] [Semiring S] (M : Type*)
    [AddCommMonoid M] [Module S M] (f : R →+* S) (r : R) (m : M) :
    @HSMul.hSMul R M M (@instHSMul R M (Module.compHom M f).toSMul) r m = f r • m := rfl

namespace Polynomial

@[instance_reducible]
private noncomputable def moduleRatEvalOne : Module (_root_.Polynomial ℚ) ℚ :=
  Module.compHom ℚ (_root_.Polynomial.evalRingHom 1)

@[instance_reducible]
private noncomputable def moduleTensorRatEvalZero :
    Module (ℚ ⊗[ℚ] _root_.Polynomial ℚ) (ℚ ⊗[ℚ] ℚ) :=
  Module.compHom (ℚ ⊗[ℚ] ℚ)
    ((_root_.Polynomial.evalRingHom 0).comp
      (_root_.Algebra.TensorProduct.lid ℚ (_root_.Polynomial ℚ)).toRingHom)

/-- With `Polynomial ℚ` acting on `ℚ` via evaluation at `1` and `ℚ ⊗[ℚ] Polynomial ℚ` acting on
`ℚ ⊗[ℚ] ℚ` via evaluation at `0`, pure-tensor scalar compatibility
`PaperLib.Algebra.TensorProduct.IsCompatibleBaseChangeModule` fails. -/
theorem not_isCompatibleBaseChangeModule_rat_eval :
    ¬ @Algebra.TensorProduct.IsCompatibleBaseChangeModule ℚ ℚ (_root_.Polynomial ℚ) ℚ
        _ _ _ _ _ _ _
        (Module.compHom ℚ (_root_.Polynomial.evalRingHom 1))
        (Module.compHom (ℚ ⊗[ℚ] ℚ)
          ((_root_.Polynomial.evalRingHom 0).comp
            (_root_.Algebra.TensorProduct.lid ℚ (_root_.Polynomial ℚ)).toRingHom)) := by
  intro h
  have h11 := @Algebra.TensorProduct.IsCompatibleBaseChangeModule.tmul_smul_tmul
    ℚ ℚ (_root_.Polynomial ℚ) ℚ _ _ _ _ _ _ _
    (Module.compHom ℚ (_root_.Polynomial.evalRingHom 1))
    (Module.compHom (ℚ ⊗[ℚ] ℚ)
      ((_root_.Polynomial.evalRingHom 0).comp
        (_root_.Algebra.TensorProduct.lid ℚ (_root_.Polynomial ℚ)).toRingHom))
    h 1 1 _root_.Polynomial.X 1
  rw [compHom_hsmul (ℚ ⊗[ℚ] ℚ), compHom_hsmul ℚ] at h11
  simpa using congrArg (_root_.TensorProduct.lid ℚ ℚ) h11

end Polynomial

namespace Algebra.TensorProduct

/-- Negative non-tautology witness: there exist a `ℚ`-algebra `R` and an `R`-module `M` such that
`ℚ ⊗[ℚ] M` is nontrivial and carries a `(ℚ ⊗[ℚ] R)`-module structure violating
`PaperLib.Algebra.TensorProduct.IsCompatibleBaseChangeModule`. -/
theorem exists_nontrivial_not_isCompatibleBaseChangeModule :
    ∃ (R M : Type) (_ : Ring R) (_ : _root_.Algebra ℚ R) (_ : AddCommGroup M) (_ : Module ℚ M)
      (_ : Module R M) (_ : Module (ℚ ⊗[ℚ] R) (ℚ ⊗[ℚ] M)) (_ : Nontrivial (ℚ ⊗[ℚ] M)),
      ¬ IsCompatibleBaseChangeModule ℚ ℚ R M :=
  ⟨_root_.Polynomial ℚ, ℚ, inferInstance, inferInstance, inferInstance, inferInstance,
    Polynomial.moduleRatEvalOne, Polynomial.moduleTensorRatEvalZero,
    nontrivial_rat_tensor_rat, Polynomial.not_isCompatibleBaseChangeModule_rat_eval⟩

end Algebra.TensorProduct

end BaseChangeModuleWitnesses

end PaperLib
