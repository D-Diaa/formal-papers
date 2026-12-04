/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Module.Injective
public import Mathlib.CategoryTheory.Generator.Preadditive
public import Mathlib.CategoryTheory.Preadditive.Injective.Basic
public import PaperLib.Algebra.Coalgebra.Takeuchi
public import TauCeti.Algebra.Coalgebra.Comodule.Cofree.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.Convolution.Module
public import TauCeti.Algebra.Coalgebra.Comodule.Regular
public import TauCeti.Algebra.Coalgebra.Comodule.Transport

import TauCeti.Algebra.Coalgebra.Comodule.Abelian

/-!
# Coalgebras as Injective Cogenerators and Endomorphism Algebras over Convolution Duals

This module develops the injective-cogenerator property of a coalgebra `C` in its category of
right `C`-comodules, together with the induced self-injectivity, self-cogeneration, and
endomorphism algebra isomorphism for `C` viewed as a left module over its convolution dual `C*`.
All definitions and theorems are proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main definitions

- `TauCeti.Comodule.Hom.cofreeLid`, `TauCeti.Comodule.Hom.cofreeLidSymm`,
  `TauCeti.ComoduleCat.cofreeUnitIsoRegular`: mutually inverse comodule morphisms and
  categorical isomorphism between the cofree right comodule `R ⊗[R] C` and the regular right
  comodule `C` via `TensorProduct.lid R C`.
- `Coalgebra.homSelfEquivDual`: `R`-linear isomorphism
  `TauCeti.Comodule.Hom R C P C ≃ₗ[R] (P →ₗ[R] R)` sending `φ ↦ ε ∘ φ` with inverse
  `g ↦ (fun p ↦ TensorProduct.lid R C (g.rTensor C (TauCeti.Comodule.coact p)))`.
- `Coalgebra.comoduleEval`: evaluation map `P →ₗ[R] (TauCeti.Comodule.Hom R C P C → C)`.
- `Coalgebra.convDualAlgEquivEndOp`: canonical `R`-algebra isomorphism
  `TauCeti.ConvolutionDual R C ≃ₐ[R] (Module.End (TauCeti.ConvolutionDual R C) C)ᵐᵒᵖ` for any
  projective `R`-coalgebra `C`.

## Main results

- `TauCeti.Comodule.transport_cofree_lid`, `Coalgebra.homSelfEquivDual_symm_ofConv`,
  `Coalgebra.homSelfEquivDual_rightComodEndOfDual`: transport identification of the regular right
  comodule with `R ⊗[R] C` and specialization of `homSelfEquivDual` to
  `Coalgebra.rightComodEndOfDual`.
- `Coalgebra.exists_comoduleHom_comp_eq`, `TauCeti.ComoduleCat.instInjectiveSelf`:
  universe-polymorphic extension property and categorical injectivity of `C` in right
  `C`-comodules over a field `K`.
- `Coalgebra.exists_comoduleHom_apply_ne_zero`, `Coalgebra.comoduleEval_injective`,
  `TauCeti.ComoduleCat.isCoseparator_self`: point-separation and categorical cogenerator
  (coseparator) property of `C` over a field `K`.
- `Coalgebra.exists_convDual_linearMap_comp_eq`,
  `Coalgebra.exists_convDual_linearMap_subtype_eq`,
  `Coalgebra.exists_convDual_linearMap_quotient_ne_zero`,
  `Coalgebra.exists_convDual_linearMap_quotient_ne_zero_of_ne_top`: self-injectivity
  (quasi-injectivity) and self-cogeneration of `C` over `C*`.
- `Coalgebra.finsupp_fin_two_rat_cogenerator_and_end_witness`,
  `Coalgebra.pointedPrimitive_fin_one_rat_cogenerator_and_end_witness`,
  `Coalgebra.not_moduleBaer_convDual_finsupp_nat_rat`,
  `Coalgebra.not_moduleInjective_convDual_finsupp_nat_rat`: concrete witnesses on
  `Fin 2 →₀ ℚ` and `PointedPrimitive ℚ (Fin 1)`, and failure of ambient `C*`-injectivity for
  `ℕ →₀ ℚ`.

## References

- S. Dăscălescu, C. Năstăsescu, and Ș. Raianu, *Hopf Algebras: An Introduction*, Marcel Dekker,
  2001.
- T. Brzeziński and R. Wisbauer, *Corings and Comodules*, Cambridge University Press, 2003,
  `doi:10.1017/cbo9780511546495`.
- B. I-P. Lin, *Semiperfect coalgebras*, J. Algebra **49** (1977), 357–373,
  `doi:10.1016/0021-8693(77)90246-0`.
- D. E. Radford, *Hopf Algebras*, Series on Knots and Everything, vol. 49, World Scientific, 2011,
  `doi:10.1142/8055`.

## Tags

coalgebra, comodule, injective cogenerator, convolution dual, quasi-injective, self-cogenerator
-/

public section

open scoped TensorProduct

universe u v w x

/-! ### 1. Regular right comodule `C` as `lid`-transport of the cofree comodule `R ⊗[R] C` -/

section CofreeLid

private lemma map_lid_assoc_symm_tmul {R : Type u} {C : Type v}
    [CommSemiring R] [AddCommMonoid C] [Module R C] [Coalgebra R C] (r : R) (c : C) :
    _root_.TensorProduct.map (_root_.TensorProduct.lid R C).toLinearMap
        (LinearMap.id : C →ₗ[R] C)
        ((_root_.TensorProduct.assoc R R C C).symm (r ⊗ₜ[R] Coalgebra.comul (R := R) c)) =
      r • Coalgebra.comul (R := R) c := by
  induction Coalgebra.comul (R := R) c using _root_.TensorProduct.inductionOn with
  | tmul c₁ c₂ => simp [_root_.TensorProduct.smul_tmul']
  | add x y hx hy => simp only [_root_.TensorProduct.tmul_add, map_add, smul_add, hx, hy]

namespace TauCeti.Comodule

attribute [local instance] cofree

section Unbundled

variable {R : Type u} {C : Type v}
variable [CommSemiring R] [AddCommMonoid C] [Module R C] [Coalgebra R C]

/-- Transporting the cofree right `C`-comodule structure on `R ⊗[R] C` along
`TensorProduct.lid R C` produces the regular right comodule `TauCeti.Comodule.instSelf R C`. -/
theorem transport_cofree_lid :
    Transport (R := R) (C := C) (_root_.TensorProduct.lid R C) = instSelf R C := by
  rw [transport_eq_iff]
  refine _root_.TensorProduct.ext' fun r c ↦ ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, cofree_coact_tmul, instSelf_coact,
    _root_.TensorProduct.lid_tmul, map_smul]
  exact map_lid_assoc_symm_tmul r c

namespace Hom

variable (R C)

/-- The canonical isomorphism `TensorProduct.lid R C : R ⊗[R] C → C` as a right `C`-comodule
morphism from the cofree comodule `R ⊗[R] C` to the regular comodule `C`. -/
@[expose] noncomputable def cofreeLid : Hom R C (R ⊗[R] C) C where
  toLinearMap := (_root_.TensorProduct.lid R C).toLinearMap
  map_coact := (transport_eq_iff _ _).mp transport_cofree_lid

/-- The inverse `(TensorProduct.lid R C).symm : C → R ⊗[R] C` as a right `C`-comodule
morphism from the regular comodule `C` to the cofree comodule `R ⊗[R] C`. -/
@[expose] noncomputable def cofreeLidSymm : Hom R C C (R ⊗[R] C) where
  toLinearMap := (_root_.TensorProduct.lid R C).symm.toLinearMap
  map_coact := map_coact_of_comp_eq_id (cofreeLid R C)
    ((_root_.TensorProduct.lid R C).symm_comp) ((_root_.TensorProduct.lid R C).comp_symm)

variable {R C}

/-- Definitional underlying linear map of `TauCeti.Comodule.Hom.cofreeLid`. -/
theorem cofreeLid_toLinearMap :
    (cofreeLid R C).toLinearMap = (_root_.TensorProduct.lid R C).toLinearMap := (rfl)

/-- `TauCeti.Comodule.Hom.cofreeLid` evaluates via `TensorProduct.lid R C`. -/
@[simp, grind =] theorem cofreeLid_apply (z : R ⊗[R] C) :
    cofreeLid R C z = _root_.TensorProduct.lid R C z := (rfl)

/-- On a pure tensor `r ⊗ₜ c`, `cofreeLid R C` acts by scalar multiplication `r • c`. -/
@[grind =] theorem cofreeLid_tmul (r : R) (c : C) :
    cofreeLid R C (r ⊗ₜ[R] c) = r • c := by
  simp only [cofreeLid_apply, _root_.TensorProduct.lid_tmul]

/-- Definitional underlying linear map of `TauCeti.Comodule.Hom.cofreeLidSymm`. -/
theorem cofreeLidSymm_toLinearMap :
    (cofreeLidSymm R C).toLinearMap = (_root_.TensorProduct.lid R C).symm.toLinearMap := (rfl)

/-- `TauCeti.Comodule.Hom.cofreeLidSymm` sends `c` to `1 ⊗ₜ c`. -/
@[simp, grind =] theorem cofreeLidSymm_apply (c : C) :
    cofreeLidSymm R C c = 1 ⊗ₜ[R] c := (rfl)

/-- `cofreeLid` and `cofreeLidSymm` compose on the left to the identity on `C`. -/
@[simp] theorem cofreeLid_comp_cofreeLidSymm :
    (cofreeLid R C).comp (cofreeLidSymm R C) = id R C C := by
  ext c
  simp only [Hom.comp_apply, cofreeLid_apply, cofreeLidSymm_apply,
    _root_.TensorProduct.lid_tmul, one_smul, Hom.id_apply]

/-- `cofreeLidSymm` and `cofreeLid` compose on the left to the identity on `R ⊗[R] C`. -/
@[simp] theorem cofreeLidSymm_comp_cofreeLid :
    (cofreeLidSymm R C).comp (cofreeLid R C) = id R C (R ⊗[R] C) := by
  ext z
  simp only [Hom.comp_apply, cofreeLidSymm_apply, cofreeLid_apply, Hom.id_apply]
  exact (_root_.TensorProduct.lid R C).symm_apply_apply z

end Hom

end Unbundled

end TauCeti.Comodule

namespace TauCeti.ComoduleCat

/-- Categorical isomorphism `cofree R C R ≅ regular R C` when `C` lives at least in the universe
of `R`. -/
@[expose] noncomputable def cofreeUnitIsoRegular (R : Type u) (C : Type (max u v))
    [CommSemiring R] [AddCommMonoid C] [Module R C] [Coalgebra R C] :
    cofree R C R ≅ regular R C where
  hom := TauCeti.Comodule.Hom.cofreeLid R C
  inv := TauCeti.Comodule.Hom.cofreeLidSymm R C
  hom_inv_id := TauCeti.Comodule.Hom.cofreeLidSymm_comp_cofreeLid
  inv_hom_id := TauCeti.Comodule.Hom.cofreeLid_comp_cofreeLidSymm

end TauCeti.ComoduleCat

end CofreeLid

namespace Coalgebra

section HomSelfEquivDual

attribute [local instance] TauCeti.Comodule.cofree

variable {R : Type u} {C : Type v} {P : Type w}
variable [CommSemiring R] [AddCommMonoid C] [Module R C] [Coalgebra R C]
variable [AddCommMonoid P] [Module R P] [TauCeti.Comodule R C P]

private lemma counit_comp_cofreeLift_lid_eq (g : P →ₗ[R] R) :
    Coalgebra.counit (R := R) (A := C) ∘ₗ
        ((TauCeti.Comodule.Hom.cofreeLid R C).comp
          (TauCeti.Comodule.Hom.cofreeLift (C := C) g)).toLinearMap =
      g := by
  ext p
  simp only [LinearMap.comp_apply, TauCeti.Comodule.Hom.comp_toLinearMap,
    TauCeti.Comodule.Hom.cofreeLift_toLinearMap, TauCeti.Comodule.Hom.cofreeLid_toLinearMap,
    LinearEquiv.coe_coe]
  have hc : Coalgebra.counit (R := R) (A := C) ∘ₗ (_root_.TensorProduct.lid R C).toLinearMap =
      (_root_.TensorProduct.rid R R).toLinearMap ∘ₗ
        (Coalgebra.counit (R := R) (A := C)).lTensor R :=
    _root_.TensorProduct.ext' fun r c ↦ by simp [mul_comm]
  have hcr := LinearMap.congr_fun hc (g.rTensor C (TauCeti.Comodule.coact (R := R) (C := C) p))
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at hcr
  rw [hcr, ← LinearMap.comp_apply (Coalgebra.counit.lTensor R), LinearMap.lTensor_comp_rTensor,
    ← LinearMap.rTensor_comp_lTensor, LinearMap.comp_apply, TauCeti.Comodule.lTensor_counit_coact]
  simp

private lemma lid_comp_cofreeLift_counit_comp (φ : TauCeti.Comodule.Hom R C P C) :
    (TauCeti.Comodule.Hom.cofreeLid R C).comp
        (TauCeti.Comodule.Hom.cofreeLift (C := C)
          (Coalgebra.counit (R := R) (A := C) ∘ₗ φ.toLinearMap)) =
      φ := by
  have hcomp :
      (_root_.TensorProduct.rid R R).toLinearMap ∘ₗ
          (Coalgebra.counit (R := R) (A := C)).lTensor R ∘ₗ
          ((TauCeti.Comodule.Hom.cofreeLidSymm R C).comp φ).toLinearMap =
        Coalgebra.counit (R := R) (A := C) ∘ₗ φ.toLinearMap := by
    ext p
    simp
  have hlift := TauCeti.Comodule.Hom.cofreeLift_rid_comp_lTensor_counit_comp
    ((TauCeti.Comodule.Hom.cofreeLidSymm R C).comp φ)
  rw [hcomp] at hlift
  rw [hlift, ← TauCeti.Comodule.Hom.comp_assoc, TauCeti.Comodule.Hom.cofreeLid_comp_cofreeLidSymm,
    TauCeti.Comodule.Hom.id_comp]

/-- Canonical `R`-linear equivalence `TauCeti.Comodule.Hom R C P C ≃ₗ[R] (P →ₗ[R] R)` identifying
right `C`-comodule morphisms from `P` into the regular comodule `C` with `R`-linear functionals
`P →ₗ[R] R` via `φ ↦ ε ∘ φ` and `g ↦ (p ↦ lid ((g ⊗ id)(ρ_P p)))`. -/
@[expose] noncomputable def homSelfEquivDual :
    TauCeti.Comodule.Hom R C P C ≃ₗ[R] (P →ₗ[R] R) where
  toFun φ := Coalgebra.counit (R := R) (A := C) ∘ₗ φ.toLinearMap
  invFun g :=
    (TauCeti.Comodule.Hom.cofreeLid R C).comp (TauCeti.Comodule.Hom.cofreeLift (C := C) g)
  map_add' _ _ := LinearMap.ext fun p ↦ map_add (Coalgebra.counit (R := R) (A := C)) _ _
  map_smul' r φ := LinearMap.ext fun p ↦ map_smul (Coalgebra.counit (R := R) (A := C)) r (φ p)
  left_inv := by exact lid_comp_cofreeLift_counit_comp
  right_inv := by exact counit_comp_cofreeLift_lid_eq

/-- Definitional formula for `Coalgebra.homSelfEquivDual` as a linear map. -/
theorem homSelfEquivDual_toLinearMap (φ : TauCeti.Comodule.Hom R C P C) :
    homSelfEquivDual φ = Coalgebra.counit (R := R) (A := C) ∘ₗ φ.toLinearMap := (rfl)

/-- Pointwise evaluation of `Coalgebra.homSelfEquivDual`. -/
@[simp, grind =] theorem homSelfEquivDual_apply (φ : TauCeti.Comodule.Hom R C P C) (p : P) :
    homSelfEquivDual φ p = Coalgebra.counit (R := R) (φ p) := (rfl)

/-- Pointwise evaluation of `(Coalgebra.homSelfEquivDual).symm`. -/
@[simp, grind =] theorem homSelfEquivDual_symm_apply (g : P →ₗ[R] R) (p : P) :
    (homSelfEquivDual (C := C)).symm g p =
      _root_.TensorProduct.lid R C (g.rTensor C (TauCeti.Comodule.coact (R := R) (C := C) p)) :=
  (rfl)

/-- Applying the counit to `(Coalgebra.homSelfEquivDual).symm g p` recovers `g p`. -/
@[grind =] theorem counit_homSelfEquivDual_symm (g : P →ₗ[R] R) (p : P) :
    Coalgebra.counit (R := R) ((homSelfEquivDual (C := C)).symm g p) = g p :=
  LinearMap.congr_fun ((homSelfEquivDual (C := C)).apply_symm_apply g) p

/-- Postcomposing `(Coalgebra.homSelfEquivDual).symm g` with `Coalgebra.counit` recovers `g`. -/
@[simp, grind =] theorem counit_comp_homSelfEquivDual_symm (g : P →ₗ[R] R) :
    Coalgebra.counit (R := R) (A := C) ∘ₗ ((homSelfEquivDual (C := C)).symm g).toLinearMap = g :=
  (homSelfEquivDual (C := C)).apply_symm_apply g

/-- Precomposing `(Coalgebra.homSelfEquivDual).symm g` with a comodule morphism `ψ` corresponds to
precomposing `g` with `ψ`. -/
@[simp, grind =] theorem homSelfEquivDual_symm_comp {Q : Type x} [AddCommMonoid Q] [Module R Q]
    [TauCeti.Comodule R C Q] (g : Q →ₗ[R] R) (ψ : TauCeti.Comodule.Hom R C P Q) :
    ((homSelfEquivDual (C := C)).symm g).comp ψ =
      (homSelfEquivDual (C := C)).symm (g ∘ₗ ψ.toLinearMap) := by
  apply (homSelfEquivDual (C := C)).injective
  ext p
  simp only [homSelfEquivDual_apply, TauCeti.Comodule.Hom.comp_apply,
    counit_homSelfEquivDual_symm, LinearMap.comp_apply, TauCeti.Comodule.Hom.coe_toLinearMap]

/-- `Coalgebra.homSelfEquivDual` sends precomposition by `ψ` to linear precomposition by `ψ`. -/
@[simp, grind =] theorem homSelfEquivDual_comp {Q : Type x} [AddCommMonoid Q] [Module R Q]
    [TauCeti.Comodule R C Q] (φ : TauCeti.Comodule.Hom R C Q C)
    (ψ : TauCeti.Comodule.Hom R C P Q) :
    homSelfEquivDual (φ.comp ψ) = homSelfEquivDual φ ∘ₗ ψ.toLinearMap := (rfl)

/-- Specializing `P = C` identifies `(homSelfEquivDual).symm f.ofConv` with
`Coalgebra.rightComodEndOfDual f`. -/
@[simp, grind =] theorem homSelfEquivDual_symm_ofConv (f : TauCeti.ConvolutionDual R C) :
    (homSelfEquivDual (R := R) (C := C) (P := C)).symm f.ofConv = rightComodEndOfDual f := by
  ext c; simp

/-- Applying `Coalgebra.homSelfEquivDual` to `rightComodEndOfDual f` recovers `f.ofConv`. -/
@[simp] theorem homSelfEquivDual_rightComodEndOfDual (f : TauCeti.ConvolutionDual R C) :
    homSelfEquivDual (rightComodEndOfDual f) = f.ofConv := by
  ext c; exact counit_rightComodEndOfDual f c

end HomSelfEquivDual

/-! ### 2. Injectivity and cogenerator property of `C` in right `C`-comodules over a field -/

section ComoduleInjectiveCogenerator

variable {K : Type u} {C : Type v} [Field K] [AddCommMonoid C] [Module K C] [Coalgebra K C]

/-- Over a field `K`, the regular right comodule `C` is injective in all right `C`-comodules
(universe-polymorphic over `P : Type w`, `Q : Type x`): any right-colinear map `f : P → C`
extends along any injective right-colinear map `i : P → Q`. -/
theorem exists_comoduleHom_comp_eq {P : Type w} {Q : Type x}
    [AddCommMonoid P] [Module K P] [TauCeti.Comodule K C P]
    [AddCommMonoid Q] [Module K Q] [TauCeti.Comodule K C Q]
    (i : TauCeti.Comodule.Hom K C P Q) (hi : Function.Injective i)
    (f : TauCeti.Comodule.Hom K C P C) :
    ∃ g : TauCeti.Comodule.Hom K C Q C, g.comp i = f := by
  let instP : AddCommGroup P := Module.addCommMonoidToAddCommGroup K
  let instQ : AddCommGroup Q := Module.addCommMonoidToAddCommGroup K
  let r : Q →ₗ[K] P := i.toLinearMap.leftInverse
  have hker : LinearMap.ker i.toLinearMap = ⊥ := LinearMap.ker_eq_bot.mpr hi
  have hr : r.comp i.toLinearMap = LinearMap.id := LinearMap.leftInverse_comp_of_inj hker
  refine ⟨(homSelfEquivDual (C := C)).symm ((homSelfEquivDual f).comp r), ?_⟩
  rw [homSelfEquivDual_symm_comp, LinearMap.comp_assoc, hr, LinearMap.comp_id,
    (homSelfEquivDual (C := C)).symm_apply_apply]

/-- Over a field `K`, for any right `C`-comodule `P` and any nonzero `p : P`, there exists a
right-colinear morphism `g : P → C` with `ε(g(p)) ≠ 0` (and in particular `g(p) ≠ 0`). -/
theorem exists_comoduleHom_apply_ne_zero {P : Type w}
    [AddCommMonoid P] [Module K P] [TauCeti.Comodule K C P] {p : P} (hp : p ≠ 0) :
    ∃ g : TauCeti.Comodule.Hom K C P C, Coalgebra.counit (R := K) (g p) ≠ 0 := by
  let instP : AddCommGroup P := Module.addCommMonoidToAddCommGroup K
  have hne : ∃ φ : Module.Dual K P, φ p ≠ 0 := by
    by_contra! hall
    exact hp ((Module.forall_dual_apply_eq_zero_iff K p).mp hall)
  obtain ⟨φ, hφ⟩ := hne
  exact ⟨(homSelfEquivDual (C := C)).symm φ, by rwa [counit_homSelfEquivDual_symm]⟩

end ComoduleInjectiveCogenerator

section ComoduleEval

variable (R : Type u) (C : Type v) (P : Type w)
variable [CommSemiring R] [AddCommMonoid C] [Module R C] [Coalgebra R C]
variable [AddCommMonoid P] [Module R P] [TauCeti.Comodule R C P]

/-- The evaluation map `P →ₗ[R] (TauCeti.Comodule.Hom R C P C → C)` sending `p` to `φ ↦ φ(p)`. -/
@[expose] def comoduleEval : P →ₗ[R] (TauCeti.Comodule.Hom R C P C → C) where
  toFun p φ := φ p
  map_add' p₁ p₂ := funext fun φ ↦ map_add φ p₁ p₂
  map_smul' r p := funext fun φ ↦ map_smul φ r p

/-- Definitional formula for `Coalgebra.comoduleEval`. -/
theorem comoduleEval_def (p : P) : comoduleEval R C P p = fun φ ↦ φ p := (rfl)

/-- Pointwise evaluation of `Coalgebra.comoduleEval`. -/
@[simp, grind =] theorem comoduleEval_apply (p : P) (φ : TauCeti.Comodule.Hom R C P C) :
    comoduleEval R C P p φ = φ p := (rfl)

end ComoduleEval

/-- Over a field `K`, the regular right comodule `C` cogenerates every right `C`-comodule `P`:
the evaluation map `Coalgebra.comoduleEval K C P` is injective. -/
theorem comoduleEval_injective {K : Type u} {C : Type v} {P : Type w}
    [Field K] [AddCommMonoid C] [Module K C] [Coalgebra K C]
    [AddCommMonoid P] [Module K P] [TauCeti.Comodule K C P] :
    Function.Injective (comoduleEval K C P) := by
  let instP : AddCommGroup P := Module.addCommMonoidToAddCommGroup K
  let instC : AddCommGroup C := Module.addCommMonoidToAddCommGroup K
  intro p₁ p₂ h
  by_contra hne
  obtain ⟨g, hg⟩ := exists_comoduleHom_apply_ne_zero (K := K) (C := C) (sub_ne_zero.mpr hne)
  have hgp : g p₁ = g p₂ := congrFun h g
  exact hg (by rw [map_sub, hgp, sub_self, map_zero])

end Coalgebra

namespace TauCeti.ComoduleCat

open CategoryTheory

variable {K : Type u} {C : Type v} [Field K] [AddCommMonoid C] [Module K C] [Coalgebra K C]

/-- Over a field `K`, the regular right comodule `TauCeti.ComoduleCat.of K C C` is an injective
object in `TauCeti.ComoduleCat.{u, v, v} K C`. -/
instance instInjectiveSelf :
    Injective (of K C C) where
  factors {X Y} g f _ := by
    let instC : AddCommGroup C := Module.addCommMonoidToAddCommGroup K
    let F := forget₂ (ComoduleCat.{u, v, v} K C) (ModuleCat.{v} K)
    have hmono : Mono (F.map f) := inferInstance
    have hinj : Function.Injective f := (ModuleCat.mono_iff_injective (F.map f)).mp hmono
    obtain ⟨h, hh⟩ := Coalgebra.exists_comoduleHom_comp_eq (hom K C f) hinj (hom K C g)
    exact ⟨ofHom K C h, hh⟩

/-- Over a field `K`, the regular right comodule `TauCeti.ComoduleCat.of K C C` is a coseparator
(cogenerator) of `TauCeti.ComoduleCat.{u, v, v} K C`. -/
theorem isCoseparator_self : IsCoseparator (of K C C) := by
  let instC : AddCommGroup C := Module.addCommMonoidToAddCommGroup K
  refine (Preadditive.isCoseparator_iff (of K C C)).mpr fun X Y f hf ↦ ?_
  ext x
  by_contra hfx
  obtain ⟨g, hg⟩ := Coalgebra.exists_comoduleHom_apply_ne_zero (K := K) (C := C) hfx
  have hzero : (f ≫ ofHom K C g) x = 0 := by rw [hf (ofHom K C g), zero_apply]
  exact hg (by rw [comp_apply, ofHom_apply] at hzero; rw [hzero, map_zero])

end TauCeti.ComoduleCat

/-! ### 3. Self-injectivity, self-cogeneration, and endomorphism algebra over `C*` -/

namespace Coalgebra

section ConvDualSelfInjectiveCogen

attribute [local instance] TauCeti.Comodule.convolutionModule

section ProjectiveEndIso

variable (R : Type u) (C : Type v) [CommSemiring R] [AddCommMonoid C] [Module R C] [Coalgebra R C]
  [Module.Projective R C]

/-- Canonical `R`-algebra isomorphism
`TauCeti.ConvolutionDual R C ≃ₐ[R] (Module.End (TauCeti.ConvolutionDual R C) C)ᵐᵒᵖ`
sending `f` to `MulOpposite.op (rightComodEndOfDual f).toConvolutionLinearMap` with inverse
`φ ↦ WithConv.toConv (Coalgebra.counit ∘ₗ φ.unop.restrictScalars R)`. -/
@[expose] noncomputable def convDualAlgEquivEndOp :
    TauCeti.ConvolutionDual R C ≃ₐ[R] (Module.End (TauCeti.ConvolutionDual R C) C)ᵐᵒᵖ where
  toFun f := MulOpposite.op (rightComodEndOfDual f).toConvolutionLinearMap
  invFun φ := WithConv.toConv
    (Coalgebra.counit (R := R) (A := C) ∘ₗ φ.unop.restrictScalars R)
  left_inv f := WithConv.ext <| LinearMap.ext fun c ↦ by
    simpa only [MulOpposite.unop_op, WithConv.ofConv_toConv, LinearMap.comp_apply,
      LinearMap.restrictScalars_apply, TauCeti.Comodule.Hom.toConvolutionLinearMap_apply] using
      counit_rightComodEndOfDual f c
  right_inv φ := MulOpposite.unop_injective <| by
    let U : TauCeti.Comodule.Hom R C C C := φ.unop.toComoduleHom
    have hU := rightComodEndOfDual_counit_comp U
    have hcomp : Coalgebra.counit (R := R) (A := C) ∘ₗ φ.unop.restrictScalars R =
        Coalgebra.counit (R := R) (A := C) ∘ₗ U.toLinearMap :=
      LinearMap.ext fun x ↦ by simp [U]
    dsimp only
    rw [MulOpposite.unop_op, hcomp, hU]
    exact LinearMap.toComoduleHom_toConvolutionLinearMap φ.unop
  map_mul' f g := MulOpposite.unop_injective <| LinearMap.ext fun c ↦ by
    simp only [MulOpposite.unop_mul, MulOpposite.unop_op, rightComodEndOfDual_mul,
      mul_apply_eq_comp, TauCeti.Comodule.Hom.toConvolutionLinearMap_apply,
      TauCeti.Comodule.Hom.comp_apply]
  map_add' f g := MulOpposite.unop_injective <| LinearMap.ext fun c ↦ by
    simp [rightComodEndOfDual_apply]
  commutes' r := MulOpposite.unop_injective <| LinearMap.ext fun c ↦ by
    have halg : (algebraMap R (TauCeti.ConvolutionDual R C) r).ofConv =
        r • Coalgebra.counit (R := R) (A := C) := by ext x; simp
    rw [MulOpposite.algebraMap_apply, MulOpposite.unop_op, MulOpposite.unop_op,
      TauCeti.Comodule.Hom.toConvolutionLinearMap_apply, rightComodEndOfDual_apply, halg,
      LinearMap.rTensor_smul, LinearMap.smul_apply, map_smul, Coalgebra.rTensor_counit_comul,
      _root_.TensorProduct.lid_tmul, one_smul, Module.algebraMap_end_apply]

/-- Evaluation formula for `Coalgebra.convDualAlgEquivEndOp`. -/
@[simp, grind =] theorem convDualAlgEquivEndOp_apply (f : TauCeti.ConvolutionDual R C) :
    convDualAlgEquivEndOp R C f =
      MulOpposite.op (rightComodEndOfDual f).toConvolutionLinearMap := (rfl)

/-- Evaluation formula for `(Coalgebra.convDualAlgEquivEndOp R C).symm`. -/
@[simp, grind =] theorem convDualAlgEquivEndOp_symm_apply
    (φ : (Module.End (TauCeti.ConvolutionDual R C) C)ᵐᵒᵖ) :
    (convDualAlgEquivEndOp R C).symm φ =
      WithConv.toConv (Coalgebra.counit (R := R) (A := C) ∘ₗ φ.unop.restrictScalars R) := (rfl)

/-- Verification of the opposite multiplication law: `(convDualAlgEquivEndOp R C (f * g)).unop`
applies `f` first and then `g`, matching `(m (f * g)) = g (f m)` via `rightComodEndOfDual_mul`. -/
theorem convDualAlgEquivEndOp_mul_unop_apply (f g : TauCeti.ConvolutionDual R C) (m : C) :
    (convDualAlgEquivEndOp R C (f * g)).unop m =
      (convDualAlgEquivEndOp R C g).unop ((convDualAlgEquivEndOp R C f).unop m) := by
  rw [convDualAlgEquivEndOp_apply, convDualAlgEquivEndOp_apply, convDualAlgEquivEndOp_apply,
    MulOpposite.unop_op, MulOpposite.unop_op, MulOpposite.unop_op,
    TauCeti.Comodule.Hom.toConvolutionLinearMap_apply,
    TauCeti.Comodule.Hom.toConvolutionLinearMap_apply,
    TauCeti.Comodule.Hom.toConvolutionLinearMap_apply,
    rightComodEndOfDual_mul, TauCeti.Comodule.Hom.comp_apply]

end ProjectiveEndIso

section FieldSelfInjectiveCogen

variable {K : Type u} {C : Type v} [Field K] [AddCommGroup C] [Module K C] [Coalgebra K C]

/-- Over a field `K`, any `C*`-linear map `f : P →ₗ[C*] C` between right `C`-comodules extends
along any injective `C*`-linear map `i : P →ₗ[C*] Q`. -/
theorem exists_convDual_linearMap_comp_eq {P : Type w} {Q : Type x}
    [AddCommMonoid P] [Module K P] [TauCeti.Comodule K C P]
    [AddCommMonoid Q] [Module K Q] [TauCeti.Comodule K C Q]
    (i : P →ₗ[TauCeti.ConvolutionDual K C] Q) (hi : Function.Injective i)
    (f : P →ₗ[TauCeti.ConvolutionDual K C] C) :
    ∃ g : Q →ₗ[TauCeti.ConvolutionDual K C] C, g.comp i = f := by
  have hi' : Function.Injective i.toComoduleHom := fun x y h ↦ hi (by simpa using h)
  obtain ⟨g, hg⟩ := exists_comoduleHom_comp_eq i.toComoduleHom hi' f.toComoduleHom
  exact ⟨g.toConvolutionLinearMap, LinearMap.ext fun p ↦ by
    simpa using DFunLike.congr_fun hg p⟩

/-- Bridge between a `C*`-submodule `N : Submodule C* C` (with `Submodule.module`) and the
induced comodule `N.toSubcomodule` (with `TauCeti.Comodule.convolutionModule`). -/
private noncomputable def submoduleEquivToSubcomodule
    (N : Submodule (TauCeti.ConvolutionDual K C) C) :
    N ≃ₗ[TauCeti.ConvolutionDual K C] N.toSubcomodule where
  toFun x := ⟨x.1, (_root_.Submodule.mem_toSubcomodule N x.1).mpr x.2⟩
  invFun y := ⟨y.1, (_root_.Submodule.mem_toSubcomodule N y.1).mp y.2⟩
  map_add' _ _ := Subtype.ext rfl
  map_smul' a x := Subtype.ext <| by
    have h := TauCeti.Comodule.Hom.map_convolutionAction
      (TauCeti.Subcomodule.subtype N.toSubcomodule)
      a ⟨x.1, (_root_.Submodule.mem_toSubcomodule N x.1).mpr x.2⟩
    rw [TauCeti.Subcomodule.subtype_apply, TauCeti.Subcomodule.subtype_apply] at h
    exact h.symm
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl

/-- Over a field `K`, `C` is **self-injective** (quasi-injective) as a left `C*`-module: every
`C*`-linear map from a `C*`-submodule `N ≤ C` into `C` extends to a `C*`-linear endomorphism of `C`.
-/
theorem exists_convDual_linearMap_subtype_eq
    (N : Submodule (TauCeti.ConvolutionDual K C) C)
    (f : N →ₗ[TauCeti.ConvolutionDual K C] C) :
    ∃ g : C →ₗ[TauCeti.ConvolutionDual K C] C, g.comp N.subtype = f := by
  let e := submoduleEquivToSubcomodule N
  let i : N.toSubcomodule →ₗ[TauCeti.ConvolutionDual K C] C :=
    (TauCeti.Subcomodule.subtype N.toSubcomodule).toConvolutionLinearMap
  have hi : Function.Injective i := fun _ _ h ↦ Subtype.ext (by simpa [i] using h)
  obtain ⟨g, hg⟩ := exists_convDual_linearMap_comp_eq i hi (f.comp e.symm.toLinearMap)
  refine ⟨g, LinearMap.ext fun x ↦ ?_⟩
  have hx := LinearMap.congr_fun hg (e x)
  simpa [i, e, submoduleEquivToSubcomodule] using hx

/-- Bridge between the `C*`-quotient `C ⧸ N` (with `Submodule.Quotient.module`) and the
subcomodule quotient `C ⧸ N.toSubcomodule.toSubmodule` (with `Comodule.convolutionModule`). -/
private noncomputable def quotientEquivToSubcomoduleQuotient
    (N : Submodule (TauCeti.ConvolutionDual K C) C) :
    (C ⧸ N) ≃ₗ[TauCeti.ConvolutionDual K C] (C ⧸ N.toSubcomodule.toSubmodule) :=
  let φ : (C ⧸ N) →ₗ[TauCeti.ConvolutionDual K C] (C ⧸ N.toSubcomodule.toSubmodule) :=
    N.liftQ N.toSubcomodule.mkQ.toConvolutionLinearMap fun c hc ↦ by
      rw [LinearMap.mem_ker, TauCeti.Comodule.Hom.toConvolutionLinearMap_apply,
        N.toSubcomodule.mkQ_eq_zero_iff]
      exact (_root_.Submodule.mem_toSubcomodule N c).mpr hc
  LinearEquiv.ofBijective φ
    ⟨fun x y hxy ↦ by
      obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective N x
      obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective N y
      have h0 : φ (N.mkQ (a - b)) = 0 := by
        rw [map_sub, map_sub, sub_eq_zero]
        exact hxy
      rw [Submodule.mkQ_apply, Submodule.liftQ_apply,
        TauCeti.Comodule.Hom.toConvolutionLinearMap_apply,
        N.toSubcomodule.mkQ_eq_zero_iff] at h0
      rw [Submodule.Quotient.eq]
      exact (_root_.Submodule.mem_toSubcomodule N (a - b)).mp h0,
    fun q ↦ by
      obtain ⟨c, rfl⟩ := N.toSubcomodule.mkQ_surjective q
      exact ⟨N.mkQ c, by
        rw [Submodule.mkQ_apply, Submodule.liftQ_apply,
          TauCeti.Comodule.Hom.toConvolutionLinearMap_apply]⟩⟩

/-- Over a field `K`, `C` is a **self-cogenerator** as a left `C*`-module: for every `C*`-submodule
`N ≤ C` and every nonzero quotient element `q : C ⧸ N`, there exists a `C*`-linear map
`g : (C ⧸ N) →ₗ[C*] C` with `g q ≠ 0`. -/
theorem exists_convDual_linearMap_quotient_ne_zero
    (N : Submodule (TauCeti.ConvolutionDual K C) C) {q : C ⧸ N} (hq : q ≠ 0) :
    ∃ g : (C ⧸ N) →ₗ[TauCeti.ConvolutionDual K C] C, g q ≠ 0 := by
  let eQ := quotientEquivToSubcomoduleQuotient N
  have hqe : eQ q ≠ 0 := fun h0 ↦ hq (eQ.injective (h0.trans (map_zero eQ).symm))
  obtain ⟨h, hh⟩ := exists_comoduleHom_apply_ne_zero (K := K) (C := C) hqe
  refine ⟨h.toConvolutionLinearMap.comp eQ.toLinearMap, fun h0 ↦ hh ?_⟩
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe,
    TauCeti.Comodule.Hom.toConvolutionLinearMap_apply] at h0
  rw [h0, map_zero]

/-- In particular, every proper `C*`-submodule `N ≠ ⊤` admits a nonzero `C*`-linear map
`(C ⧸ N) →ₗ[C*] C`. -/
theorem exists_convDual_linearMap_quotient_ne_zero_of_ne_top
    (N : Submodule (TauCeti.ConvolutionDual K C) C) (hN : N ≠ ⊤) :
    ∃ g : (C ⧸ N) →ₗ[TauCeti.ConvolutionDual K C] C, g ≠ 0 := by
  have ⟨x, hx⟩ : ∃ x : C, x ∉ N := by
    by_contra! hall
    exact hN (top_unique fun c _ ↦ hall c)
  have hq : N.mkQ x ≠ 0 := fun h0 ↦ hx ((Submodule.Quotient.mk_eq_zero N).mp h0)
  obtain ⟨g, hg⟩ := exists_convDual_linearMap_quotient_ne_zero N hq
  exact ⟨g, fun h0 ↦ hg (by rw [h0, LinearMap.zero_apply])⟩

end FieldSelfInjectiveCogen

end ConvDualSelfInjectiveCogen

/-! ### 4. Non-vacuity and sharpness witnesses -/

section Witnesses

attribute [local instance] TauCeti.Comodule.convolutionModule

/-- Positive `[Nontrivial]` witness on `Fin 2 →₀ ℚ`: exhibits a concrete proper nonzero
`C*`-submodule `N`, verifies `exists_convDual_linearMap_quotient_ne_zero` on `q = [δ₁] ≠ 0`, and
evaluates `convDualAlgEquivEndOp ℚ (Fin 2 →₀ ℚ)` on coordinate functionals. -/
theorem finsupp_fin_two_rat_cogenerator_and_end_witness :
    ∃ N : Submodule (TauCeti.ConvolutionDual ℚ (Fin 2 →₀ ℚ)) (Fin 2 →₀ ℚ),
      N ≠ ⊥ ∧ N ≠ ⊤ ∧
      (∀ q : (Fin 2 →₀ ℚ) ⧸ N, q = N.mkQ (Finsupp.single (1 : Fin 2) (1 : ℚ)) → q ≠ 0 ∧
        ∃ g : ((Fin 2 →₀ ℚ) ⧸ N) →ₗ[TauCeti.ConvolutionDual ℚ (Fin 2 →₀ ℚ)] (Fin 2 →₀ ℚ),
          g q ≠ 0) ∧
      ∀ (f : TauCeti.ConvolutionDual ℚ (Fin 2 →₀ ℚ)) (i : Fin 2),
        (convDualAlgEquivEndOp ℚ (Fin 2 →₀ ℚ) f).unop (Finsupp.single i (1 : ℚ)) =
          f.ofConv (Finsupp.single i (1 : ℚ)) • Finsupp.single i (1 : ℚ) := by
  let d₀ : Fin 2 →₀ ℚ := Finsupp.single (0 : Fin 2) (1 : ℚ)
  let d₁ : Fin 2 →₀ ℚ := Finsupp.single (1 : Fin 2) (1 : ℚ)
  let N : Submodule (TauCeti.ConvolutionDual ℚ (Fin 2 →₀ ℚ)) (Fin 2 →₀ ℚ) :=
    { carrier := (Submodule.span ℚ ({d₀} : Set (Fin 2 →₀ ℚ)) : Set (Fin 2 →₀ ℚ))
      zero_mem' := Submodule.zero_mem _
      add_mem' := fun hx hy ↦ Submodule.add_mem _ hx hy
      smul_mem' := fun f x hx ↦ by
        rw [SetLike.mem_coe, Submodule.mem_span_singleton] at hx ⊢
        obtain ⟨r, rfl⟩ := hx
        refine ⟨r * f.ofConv d₀, ?_⟩
        rw [TauCeti.Comodule.convolutionModule_smul, TauCeti.Comodule.instSelf_coact, map_smul,
          map_smul]
        dsimp only [d₀]
        simp [Finsupp.comul_single, mul_comm] }
  have hd₀_ne : d₀ ≠ 0 := fun h0 ↦ one_ne_zero (α := ℚ) (by
    simpa [d₀] using congrArg (fun f : Fin 2 →₀ ℚ ↦ f 0) h0)
  have hN_bot : N ≠ ⊥ := fun hbot ↦ hd₀_ne <| by
    have hmem : d₀ ∈ (⊥ : Submodule (TauCeti.ConvolutionDual ℚ (Fin 2 →₀ ℚ)) (Fin 2 →₀ ℚ)) :=
      hbot ▸ (Submodule.subset_span (Set.mem_singleton d₀) : d₀ ∈ N)
    exact (Submodule.mem_bot _).mp hmem
  have hd₁_notMem : d₁ ∉ N := by
    intro hmem
    change d₁ ∈ Submodule.span ℚ ({d₀} : Set (Fin 2 →₀ ℚ)) at hmem
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hmem
    have h1 := congrArg (fun f : Fin 2 →₀ ℚ ↦ f 1) hr
    dsimp only [d₀, d₁] at h1
    simp only [Finsupp.smul_single, smul_eq_mul, mul_one] at h1
    rw [Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), Finsupp.single_eq_same] at h1
    exact zero_ne_one h1
  have hN_top : N ≠ ⊤ := fun htop ↦ hd₁_notMem (htop ▸ Submodule.mem_top)
  refine ⟨N, hN_bot, hN_top, fun q hq ↦ ?_, fun f i ↦ ?_⟩
  · have hq0 : q ≠ 0 := by
      rw [hq]
      intro h0
      exact hd₁_notMem ((Submodule.Quotient.mk_eq_zero N).mp h0)
    exact ⟨hq0, exists_convDual_linearMap_quotient_ne_zero N hq0⟩
  · simp [rightComodEndOfDual_apply, Finsupp.comul_single]

/-- Positive non-cosemisimple `[Nontrivial]` witness on `PointedPrimitive ℚ (Fin 1)`: the
`1`-dimensional `C*`-submodule `N = ℚ · g` has no `C*`-complement (since `f • prim 0 =
f(g) • prim 0 + f(prim 0) • g`), yet `C` is self-injective and self-cogenerating and
`convDualAlgEquivEndOp` sends the nilpotent functional `prim 0 ↦ 1, g ↦ 0` to the opposite of the
nilpotent shift `g ↦ 0, prim 0 ↦ g`. -/
theorem pointedPrimitive_fin_one_rat_cogenerator_and_end_witness :
    let C := PointedPrimitive ℚ (Fin 1)
    let N : Submodule (TauCeti.ConvolutionDual ℚ C) C :=
      Submodule.span (TauCeti.ConvolutionDual ℚ C) ({PointedPrimitive.g ℚ (Fin 1)} : Set C)
    N ≠ ⊥ ∧ N ≠ ⊤ ∧
      (∀ P : Submodule (TauCeti.ConvolutionDual ℚ C) C, ¬ IsCompl N P) ∧
      (∀ f : N →ₗ[TauCeti.ConvolutionDual ℚ C] C,
        ∃ g : C →ₗ[TauCeti.ConvolutionDual ℚ C] C, g.comp N.subtype = f) ∧
      (∃ g : (C ⧸ N) →ₗ[TauCeti.ConvolutionDual ℚ C] C, g ≠ 0) ∧
      let φ : TauCeti.ConvolutionDual ℚ C :=
        WithConv.toConv (PointedPrimitive.coordPrim ℚ (0 : Fin 1))
      (convDualAlgEquivEndOp ℚ C φ).unop (PointedPrimitive.g ℚ (Fin 1)) = 0 ∧
      (convDualAlgEquivEndOp ℚ C φ).unop (PointedPrimitive.prim ℚ (0 : Fin 1)) =
        PointedPrimitive.g ℚ (Fin 1) := by
  intro C N
  let g₀ := PointedPrimitive.g ℚ (Fin 1)
  let x₀ := PointedPrimitive.prim ℚ (0 : Fin 1)
  -- Step 1: Compute the `C*`-action on `g₀` and `x₀` and characterize membership in `N = ℚ · g₀`.
  have hg₀_ne : g₀ ≠ 0 := fun h0 ↦ one_ne_zero (α := ℚ) (by
    simpa [g₀] using congrArg (fun v : C ↦ v.toFinsupp none) h0)
  have hsmul_g₀ : ∀ f : TauCeti.ConvolutionDual ℚ C, f • g₀ = f.ofConv g₀ • g₀ := fun f ↦ by
    rw [TauCeti.Comodule.convolutionModule_smul, TauCeti.Comodule.instSelf_coact,
      PointedPrimitive.comul_g, LinearMap.tensorComponent_tmul]
  have hsmul_x₀ : ∀ f : TauCeti.ConvolutionDual ℚ C,
      f • x₀ = f.ofConv g₀ • x₀ + f.ofConv x₀ • g₀ := fun f ↦ by
    rw [TauCeti.Comodule.convolutionModule_smul, TauCeti.Comodule.instSelf_coact,
      PointedPrimitive.comul_prim, map_add, LinearMap.tensorComponent_tmul,
      LinearMap.tensorComponent_tmul, add_comm]
  have hmemN : ∀ v : C, v ∈ N ↔ ∃ r : ℚ, v = r • g₀ := fun v ↦ by
    rw [Submodule.mem_span_singleton]
    refine ⟨?_, ?_⟩
    · rintro ⟨f, rfl⟩
      exact ⟨f.ofConv g₀, hsmul_g₀ f⟩
    · rintro ⟨r, rfl⟩
      refine ⟨algebraMap ℚ (TauCeti.ConvolutionDual ℚ C) r, ?_⟩
      rw [algebraMap_smul]
  have hN_bot : N ≠ ⊥ := fun hbot ↦ hg₀_ne <| by
    have hmem : g₀ ∈ (⊥ : Submodule (TauCeti.ConvolutionDual ℚ C) C) :=
      hbot ▸ Submodule.subset_span (Set.mem_singleton g₀)
    exact (Submodule.mem_bot _).mp hmem
  have hx₀_notMem : x₀ ∉ N := by
    rw [hmemN]
    rintro ⟨r, hr⟩
    have h0 := congrArg (fun v : C ↦ v.toFinsupp (some 0)) hr
    simp [x₀, g₀] at h0
  have hN_top : N ≠ ⊤ := fun htop ↦ hx₀_notMem (htop ▸ Submodule.mem_top)
  -- Step 2: Evaluate the nilpotent coordinate functional `φ` on `g₀` and `x₀`.
  let φ : TauCeti.ConvolutionDual ℚ C := WithConv.toConv (PointedPrimitive.coordPrim ℚ (0 : Fin 1))
  have hφg : φ.ofConv g₀ = 0 := by
    rw [WithConv.ofConv_toConv, PointedPrimitive.coordPrim_apply, PointedPrimitive.toFinsupp_g]
    exact Finsupp.single_eq_of_ne (by decide : (some (0 : Fin 1)) ≠ none)
  have hφx : φ.ofConv x₀ = 1 := by
    rw [WithConv.ofConv_toConv, PointedPrimitive.coordPrim_apply, PointedPrimitive.toFinsupp_prim]
    exact Finsupp.single_eq_same
  refine ⟨hN_bot, hN_top, ?_, exists_convDual_linearMap_subtype_eq N,
    exists_convDual_linearMap_quotient_ne_zero_of_ne_top N hN_top, ?_, ?_⟩
  · -- Step 3: Show `N` has no `C*`-submodule complement by acting with `φ` on `p = x₀ - r • g₀`.
    intro P hNP
    have htop : (N ⊔ P : Submodule (TauCeti.ConvolutionDual ℚ C) C) = ⊤ := hNP.codisjoint.eq_top
    have hx₀_sup : x₀ ∈ N ⊔ P := htop ▸ Submodule.mem_top
    obtain ⟨n, hn, p, hp, hnp⟩ := Submodule.mem_sup.mp hx₀_sup
    obtain ⟨r, rfl⟩ := (hmemN n).mp hn
    have hφp : φ • p = g₀ := by
      have hp_eq : p = x₀ - r • g₀ := eq_sub_of_add_eq' hnp
      rw [hp_eq, smul_sub, smul_comm φ r g₀, hsmul_x₀, hsmul_g₀, hφg, hφx]
      simp
    have hg₀_mem_P : g₀ ∈ P := hφp ▸ P.smul_mem φ hp
    have hg₀_disj : g₀ ∈ N ⊓ P := ⟨Submodule.subset_span (Set.mem_singleton g₀), hg₀_mem_P⟩
    rw [hNP.disjoint.eq_bot, Submodule.mem_bot] at hg₀_disj
    exact hg₀_ne hg₀_disj
  · rw [convDualAlgEquivEndOp_apply, MulOpposite.unop_op,
      TauCeti.Comodule.Hom.toConvolutionLinearMap_apply, rightComodEndOfDual_apply,
      PointedPrimitive.comul_g, LinearMap.rTensor_tmul, _root_.TensorProduct.lid_tmul, hφg,
      zero_smul]
  · rw [convDualAlgEquivEndOp_apply, MulOpposite.unop_op,
      TauCeti.Comodule.Hom.toConvolutionLinearMap_apply, rightComodEndOfDual_apply,
      PointedPrimitive.comul_prim, map_add, map_add, LinearMap.rTensor_tmul,
      LinearMap.rTensor_tmul, _root_.TensorProduct.lid_tmul, _root_.TensorProduct.lid_tmul,
      hφg, hφx, zero_smul, one_smul, add_zero]

private lemma convMul_finsupp_single_nat_rat
    (a f : TauCeti.ConvolutionDual ℚ (ℕ →₀ ℚ)) (n : ℕ) :
    (a * f).ofConv (Finsupp.single n (1 : ℚ)) =
      a.ofConv (Finsupp.single n (1 : ℚ)) * f.ofConv (Finsupp.single n (1 : ℚ)) := by
  simp only [LinearMap.convMul_apply, Finsupp.comul_single, CommSemiring.comul_apply,
    _root_.TensorProduct.map_tmul, Finsupp.lsingle_apply, LinearMap.mul'_apply]

private lemma smul_finsupp_nat_rat_apply
    (f : TauCeti.ConvolutionDual ℚ (ℕ →₀ ℚ)) (c : ℕ →₀ ℚ) (n : ℕ) :
    (f • c) n = f.ofConv (Finsupp.single n (1 : ℚ)) * c n := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
    rw [smul_add, Finsupp.coe_add, Pi.add_apply, hx, hy, Finsupp.coe_add, Pi.add_apply, mul_add]
  | single m r =>
    have hsm : f • Finsupp.single m r =
        (r * f.ofConv (Finsupp.single m (1 : ℚ))) • Finsupp.single m (1 : ℚ) := by
      have hsr : Finsupp.single m r = r • Finsupp.single m (1 : ℚ) := by
        simp [Finsupp.smul_single]
      rw [hsr, smul_comm, TauCeti.Comodule.convolutionModule_smul,
        TauCeti.Comodule.instSelf_coact]
      simp [Finsupp.comul_single, mul_comm]
    rw [hsm]
    by_cases hmn : m = n
    · subst hmn; simp [mul_comm]
    · simp [Finsupp.single_eq_of_ne (Ne.symm hmn)]

/-- Sharpness counterexample: for the infinite-dimensional set-like coalgebra `C = ℕ →₀ ℚ`, `C`
is **not** Baer (hence not injective) in the ambient category of all left `C*`-modules, showing
that self-injectivity over `C*` (`exists_convDual_linearMap_subtype_eq`) cannot be strengthened to
ambient `Module.Injective C* C`. -/
theorem not_moduleBaer_convDual_finsupp_nat_rat :
    ¬ Module.Baer (TauCeti.ConvolutionDual ℚ (ℕ →₀ ℚ)) (ℕ →₀ ℚ) := by
  -- Step 1: Build the ideal `I` of finitely supported functionals on the basis `(δₙ)`.
  let I : Ideal (TauCeti.ConvolutionDual ℚ (ℕ →₀ ℚ)) :=
    { carrier :=
        {f | Set.Finite (Function.support fun n : ℕ ↦ f.ofConv (Finsupp.single n (1 : ℚ)))}
      zero_mem' := by simp
      add_mem' := fun {a b} ha hb ↦ (ha.union hb).subset fun n hn ↦ by
        simp only [Function.mem_support, ne_eq] at hn
        by_contra hmem
        simp only [Set.mem_union, Function.mem_support, ne_eq, not_or, not_not] at hmem
        apply hn
        change (a + b).ofConv (Finsupp.single n (1 : ℚ)) = 0
        rw [WithConv.ofConv_add, LinearMap.add_apply, hmem.1, hmem.2, add_zero]
      smul_mem' := fun a {f} hf ↦ hf.subset fun n hn ↦ by
        simp only [Function.mem_support, smul_eq_mul, ne_eq] at hn ⊢
        intro hf0
        apply hn
        rw [convMul_finsupp_single_nat_rat, hf0, mul_zero] }
  -- Step 2: Define the `C*`-linear embedding `g : I →ₗ[C*] C` assembling `(f(δₙ))`.
  let g : I →ₗ[TauCeti.ConvolutionDual ℚ (ℕ →₀ ℚ)] (ℕ →₀ ℚ) :=
    { toFun := fun f ↦ Finsupp.ofSupportFinite (fun n ↦ f.1.ofConv (Finsupp.single n (1 : ℚ))) f.2
      map_add' := fun f₁ f₂ ↦ by
        ext n
        rw [Finsupp.coe_add, Pi.add_apply, Finsupp.ofSupportFinite_coe,
          Finsupp.ofSupportFinite_coe, Finsupp.ofSupportFinite_coe]
        rfl
      map_smul' := fun a f ↦ by
        ext n
        rw [RingHom.id_apply, smul_finsupp_nat_rat_apply, Finsupp.ofSupportFinite_coe,
          Finsupp.ofSupportFinite_coe, SetLike.val_smul, smul_eq_mul,
          convMul_finsupp_single_nat_rat] }
  -- Step 3: Contradict any extension `h : C* →ₗ[C*] C` outside the finite support of `h 1`.
  intro hbaer
  obtain ⟨h, hh⟩ := hbaer I g
  obtain ⟨n, hn⟩ := Infinite.exists_notMem_finset (h 1).support
  have hcn : (h 1) n = 0 := Finsupp.notMem_support_iff.mp hn
  let eₙ : TauCeti.ConvolutionDual ℚ (ℕ →₀ ℚ) := WithConv.toConv (Finsupp.lapply n)
  have heₙ : eₙ ∈ I := (Set.finite_singleton n).subset fun m hm ↦ by
    simp only [Function.mem_support, ne_eq] at hm
    simp only [Set.mem_singleton_iff]
    by_contra hmn
    exact hm (by simp [eₙ, Finsupp.single_eq_of_ne (Ne.symm hmn)])
  have h1 : (h eₙ) n = 0 := by
    have heq : h eₙ = eₙ • h 1 := by simpa only [smul_eq_mul, mul_one] using h.map_smul eₙ 1
    rw [heq, smul_finsupp_nat_rat_apply, hcn, mul_zero]
  have h2 : (h eₙ) n = 1 := by
    rw [hh eₙ heₙ]
    simp [g, eₙ]
  exact zero_ne_one (h1.symm.trans h2)

/-- Negative sharpness witness: for `C = ℕ →₀ ℚ`, `C` is **not** an injective object in the
ambient category of all left `C*`-modules (`¬ Module.Injective (TauCeti.ConvolutionDual ℚ C) C`). -/
theorem not_moduleInjective_convDual_finsupp_nat_rat :
    ¬ Module.Injective (TauCeti.ConvolutionDual ℚ (ℕ →₀ ℚ)) (ℕ →₀ ℚ) := fun hinj ↦
  not_moduleBaer_convDual_finsupp_nat_rat fun I g ↦ by
    obtain ⟨h, hh⟩ := hinj.out I.subtype Subtype.val_injective g
    exact ⟨h, fun x hx ↦ hh ⟨x, hx⟩⟩

end Witnesses

end Coalgebra
