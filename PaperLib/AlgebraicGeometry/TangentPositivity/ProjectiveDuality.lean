module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Linear
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
public import TauCeti.AlgebraicGeometry.Cohomology.LongExactSequence
public import TauCeti.AlgebraicGeometry.Cohomology.Module.Base
public import TauCeti.AlgebraicGeometry.Modules.Pushforward.Basic
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Basic
public import TauCeti.AlgebraicGeometry.Modules.Sections

import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
import TauCeti.AlgebraicGeometry.Cohomology.Flasque
import TauCeti.AlgebraicGeometry.Modules.Pullback.Monoidal.Basic

/-!
# Cohomology–Ext Identification and Natural Projection Formula

This module develops (under standard Lean axioms) homological and monoidal infrastructure for Serre
duality:

1. A base-ring `Linear R X.Modules` structure on module sheaves over a scheme `X / Spec R`
   (scoped in `SchemeModulesLinear`) and the canonical `R`-linear universal `δ`-functor
   isomorphism `Cohomology M q ≃ₗ[R] Abelian.Ext (𝟙_ X.Modules) M q`.
2. The manifestly natural projection morphism
   `M ⊗ f_* N ⟶ f_* (f^* M ⊗ N)`, proved to be an isomorphism whenever `M` is dualizable and
   quasi-coherent (in particular, finite locally free), giving `projUnitIso` natural in `M`.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory BraidedCategory Opposite TopologicalSpace
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme.Modules
  (Cohomology cohomologyFunctor cohomologyMap cohomologyδ)
open Functor.OplaxMonoidal

universe u

namespace AlgebraicGeometry

/-! ### 1. Base-Ring Linear Structure on `X.Modules` and `Cohomology ≃ Ext` -/

section CohomologyExt

/-- `R`-module structure on morphisms of `𝒪_X`-modules for a scheme `X` over `Spec R`, where
`r : R` acts by postcomposition with multiplication by `baseRingToGlobalSections R X r`. -/
@[expose, instance_reducible]
def modulesHomModule (R : Type u) [CommRing R] (X : Scheme.{u}) [X.Over (Spec (.of R))]
    (M N : X.Modules) : Module R (M ⟶ N) where
  smul r f := f ≫ N.globalSectionsSmul (Scheme.Modules.baseRingToGlobalSections R X r)
  one_smul f := by
    change f ≫ N.globalSectionsSmul (Scheme.Modules.baseRingToGlobalSections R X 1) = f
    rw [map_one, Scheme.Modules.globalSectionsSmul_one, Category.comp_id]
  mul_smul r s f := by
    change f ≫ N.globalSectionsSmul (Scheme.Modules.baseRingToGlobalSections R X (r * s)) =
      (f ≫ N.globalSectionsSmul (Scheme.Modules.baseRingToGlobalSections R X s)) ≫
        N.globalSectionsSmul (Scheme.Modules.baseRingToGlobalSections R X r)
    rw [map_mul, Scheme.Modules.globalSectionsSmul_mul, Category.assoc]
  smul_zero r := by
    change (0 : M ⟶ N) ≫ _ = 0
    exact Limits.zero_comp
  smul_add r f g := by
    change (f + g) ≫ _ = f ≫ _ + g ≫ _
    exact Preadditive.add_comp _ _ _ _ _ _
  add_smul r s f := by
    change f ≫ N.globalSectionsSmul (Scheme.Modules.baseRingToGlobalSections R X (r + s)) =
      f ≫ N.globalSectionsSmul (Scheme.Modules.baseRingToGlobalSections R X r) +
        f ≫ N.globalSectionsSmul (Scheme.Modules.baseRingToGlobalSections R X s)
    rw [map_add, Scheme.Modules.globalSectionsSmul_add, Preadditive.comp_add]
  zero_smul f := by
    change f ≫ N.globalSectionsSmul (Scheme.Modules.baseRingToGlobalSections R X 0) = 0
    rw [map_zero, Scheme.Modules.globalSectionsSmul_zero, Limits.comp_zero]

namespace SchemeModulesLinear

/-- `R`-linear category structure on `X.Modules` for a scheme `X` over `Spec R`. Scoped in
`SchemeModulesLinear` to avoid potential diamonds with `Linear ℤ` at `u = 0`. -/
scoped instance (priority := 100) modulesLinear
    (R : Type u) [CommRing R] (X : Scheme.{u}) [X.Over (Spec (.of R))] :
    Linear R X.Modules where
  homModule M N := modulesHomModule R X M N
  smul_comp M N P r f g := by
    change (f ≫ N.globalSectionsSmul (Scheme.Modules.baseRingToGlobalSections R X r)) ≫ g =
      (f ≫ g) ≫ P.globalSectionsSmul (Scheme.Modules.baseRingToGlobalSections R X r)
    rw [Category.assoc, Scheme.Modules.globalSectionsSmul_naturality, Category.assoc]
  comp_smul M N P f r g := by
    change f ≫ (g ≫ P.globalSectionsSmul (Scheme.Modules.baseRingToGlobalSections R X r)) =
      (f ≫ g) ≫ P.globalSectionsSmul (Scheme.Modules.baseRingToGlobalSections R X r)
    rw [Category.assoc]

end SchemeModulesLinear

open scoped SchemeModulesLinear

variable (R : Type u) [CommRing R] (X : Scheme.{u}) [X.Over (Spec (.of R))]

@[simp]
theorem modulesLinear_smul_eq (M N : X.Modules) (r : R) (f : M ⟶ N) :
    r • f = f ≫ N.globalSectionsSmul (Scheme.Modules.baseRingToGlobalSections R X r) := by rfl

theorem modulesLinear_smul_id (M : X.Modules) (r : R) :
    r • 𝟙 M = M.globalSectionsSmul (Scheme.Modules.baseRingToGlobalSections R X r) := by
  rw [modulesLinear_smul_eq, Category.id_comp]

private def unitHomEquiv (M : X.Modules) : (𝟙_ X.Modules ⟶ M) ≃ Γ(M, ⊤) :=
  M.unitHomEquivTop

private lemma unitHomEquiv_apply (M : X.Modules) (f : 𝟙_ X.Modules ⟶ M) :
    unitHomEquiv X M f = f.val.app (op ⊤) (1 : X.ringCatSheaf.obj.obj (op ⊤)) :=
  M.unitHomEquivTop_apply f

private lemma unitHomEquiv_comp {M N : X.Modules} (f : 𝟙_ X.Modules ⟶ M) (g : M ⟶ N) :
    unitHomEquiv X N (f ≫ g) = g.app ⊤ (unitHomEquiv X M f) :=
  Scheme.Modules.unitHomEquivTop_comp (M := M) (N := N) f g

private def unitHomBaseLinearEquiv (M : X.Modules) :
    Γ(M, ⊤) ≃ₗ[R] (𝟙_ X.Modules ⟶ M) where
  toFun := (unitHomEquiv X M).symm
  invFun := unitHomEquiv X M
  left_inv := (unitHomEquiv X M).apply_symm_apply
  right_inv := (unitHomEquiv X M).symm_apply_apply
  map_add' s t := (unitHomEquiv X M).injective <| by
    rw [Equiv.apply_symm_apply, unitHomEquiv_apply]
    change s + t =
      ((unitHomEquiv X M).symm s).val.app (op ⊤) (1 : X.ringCatSheaf.obj.obj (op ⊤)) +
      ((unitHomEquiv X M).symm t).val.app (op ⊤) (1 : X.ringCatSheaf.obj.obj (op ⊤))
    rw [← unitHomEquiv_apply, ← unitHomEquiv_apply,
      Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    rfl
  map_smul' r s := (unitHomEquiv X M).injective <| by
    rw [RingHom.id_apply, Equiv.apply_symm_apply, modulesLinear_smul_eq, unitHomEquiv_comp,
      Equiv.apply_symm_apply, Scheme.Modules.globalSectionsSmul_app,
      Scheme.Modules.base_smul_globalSections]
    change Scheme.Modules.baseRingToGlobalSections R X r • s =
      X.presheaf.map (Opens.leTop ⊤).op (Scheme.Modules.baseRingToGlobalSections R X r) • s
    have htop : (Opens.leTop (⊤ : X.Opens)).op = 𝟙 (op ⊤) := Subsingleton.elim _ _
    rw [htop, CategoryTheory.Functor.map_id]
    rfl

private abbrev injectiveShortComplex (M : X.Modules) : ShortComplex X.Modules :=
  ShortComplex.mk (Injective.ι M) (cokernel.π (Injective.ι M)) (cokernel.condition _)

private lemma injectiveShortComplex_shortExact (M : X.Modules) :
    (injectiveShortComplex X M).ShortExact :=
  ShortComplex.ShortExact.mk (ShortComplex.exact_cokernel _)

private def cohomologyIsoExtZero (M : X.Modules) :
    Cohomology M 0 ≃ₗ[R] Abelian.Ext (𝟙_ X.Modules) M 0 :=
  ((Scheme.Modules.cohomologyZeroBaseLinearEquiv R X M).trans
    (unitHomBaseLinearEquiv R X M)).trans (Abelian.Ext.linearEquiv₀ (R := R)).symm

private lemma cohomologyIsoExtZero_apply (M : X.Modules) (x : Cohomology M 0) :
    cohomologyIsoExtZero R X M x =
      Abelian.Ext.mk₀ ((unitHomEquiv X M).symm
        (Scheme.Modules.cohomologyZeroBaseLinearEquiv R X M x)) :=
  rfl

private lemma cohomologyIsoExtZero_naturality {M N : X.Modules} (f : M ⟶ N)
    (x : Cohomology M 0) :
    cohomologyIsoExtZero R X N (cohomologyMap f 0 x) =
      (cohomologyIsoExtZero R X M x).comp (Abelian.Ext.mk₀ f) (add_zero 0) := by
  rw [cohomologyIsoExtZero_apply, cohomologyIsoExtZero_apply, Abelian.Ext.mk₀_comp_mk₀]
  congr 1
  apply (unitHomEquiv X N).injective
  rw [Equiv.apply_symm_apply, unitHomEquiv_comp, Equiv.apply_symm_apply]
  have h := Scheme.Modules.cohomologyZeroBaseLinearEquiv_naturality R X f x
  rw [Scheme.Modules.cohomologyMapBaseLinear_apply,
    TauCeti.AlgebraicGeometry.Scheme.Modules.cohomologyFunctor_map] at h
  exact h

private lemma ext_postcomp_extClass_surjective_of_injective
    {S : ShortComplex X.Modules} (hS : S.ShortExact) [Injective S.X₂] (q : ℕ) :
    Function.Surjective
      (Abelian.Ext.postcompOfLinear hS.extClass R (𝟙_ X.Modules) (rfl : q + 1 = q + 1)) := by
  intro e
  exact Abelian.Ext.covariant_sequence_exact₁ (𝟙_ X.Modules) hS e
    (Abelian.Ext.eq_zero_of_injective _) rfl

private lemma ext_postcomp_extClass_bijective_of_injective
    {S : ShortComplex X.Modules} (hS : S.ShortExact) [Injective S.X₂] (q : ℕ) :
    Function.Bijective
      (Abelian.Ext.postcompOfLinear hS.extClass R (𝟙_ X.Modules)
        (rfl : (q + 1) + 1 = q + 2)) := by
  refine ⟨?_, ext_postcomp_extClass_surjective_of_injective R X hS (q + 1)⟩
  rw [injective_iff_map_eq_zero]
  intro z hz
  obtain ⟨y, hy⟩ := Abelian.Ext.covariant_sequence_exact₃ (𝟙_ X.Modules) hS z rfl hz
  rw [Abelian.Ext.eq_zero_of_injective y, Abelian.Ext.zero_comp] at hy
  exact hy.symm

private def extOneLinearEquivOfInjective {S : ShortComplex X.Modules} (hS : S.ShortExact)
    [Injective S.X₂] :
    (Abelian.Ext (𝟙_ X.Modules) S.X₃ 0 ⧸
        LinearMap.range (Abelian.Ext.postcompOfLinear (Abelian.Ext.mk₀ S.g) R (𝟙_ X.Modules)
          (add_zero 0))) ≃ₗ[R]
      Abelian.Ext (𝟙_ X.Modules) S.X₁ 1 :=
  (Submodule.quotEquivOfEq _ _ (by
    ext z
    rw [LinearMap.mem_ker, LinearMap.mem_range]
    constructor
    · rintro ⟨y, rfl⟩
      change (y.comp (Abelian.Ext.mk₀ S.g) (add_zero 0)).comp hS.extClass rfl = 0
      rw [Abelian.Ext.comp_assoc_of_second_deg_zero, hS.comp_extClass, Abelian.Ext.comp_zero]
    · intro hz
      exact Abelian.Ext.covariant_sequence_exact₃ (𝟙_ X.Modules) hS z rfl hz)).trans
    ((Abelian.Ext.postcompOfLinear hS.extClass R (𝟙_ X.Modules) rfl).quotKerEquivOfSurjective
      (ext_postcomp_extClass_surjective_of_injective R X hS 0))

private lemma extOneLinearEquivOfInjective_mk {S : ShortComplex X.Modules} (hS : S.ShortExact)
    [Injective S.X₂] (z : Abelian.Ext (𝟙_ X.Modules) S.X₃ 0) :
    extOneLinearEquivOfInjective R X hS (Submodule.Quotient.mk z) = z.comp hS.extClass rfl := rfl

private lemma cohomologyIsoExtZero_map_range (M : X.Modules) :
    Submodule.map (cohomologyIsoExtZero R X (injectiveShortComplex X M).X₃ : _ →ₗ[R] _)
        (LinearMap.range (Scheme.Modules.cohomologyMapBaseLinear R X
          (injectiveShortComplex X M).g 0)) =
      LinearMap.range (Abelian.Ext.postcompOfLinear
        (Abelian.Ext.mk₀ (injectiveShortComplex X M).g) R (𝟙_ X.Modules) (add_zero 0)) := by
  let S := injectiveShortComplex X M
  ext z
  simp only [Submodule.mem_map, LinearMap.mem_range, LinearEquiv.coe_coe]
  constructor
  · rintro ⟨_, ⟨y, rfl⟩, rfl⟩
    refine ⟨cohomologyIsoExtZero R X S.X₂ y, ?_⟩
    rw [Scheme.Modules.cohomologyMapBaseLinear_apply,
      TauCeti.AlgebraicGeometry.Scheme.Modules.cohomologyFunctor_map]
    exact (cohomologyIsoExtZero_naturality R X S.g y).symm
  · rintro ⟨y, rfl⟩
    refine ⟨Scheme.Modules.cohomologyMapBaseLinear R X S.g 0
      ((cohomologyIsoExtZero R X S.X₂).symm y), ⟨_, rfl⟩, ?_⟩
    rw [Scheme.Modules.cohomologyMapBaseLinear_apply,
      TauCeti.AlgebraicGeometry.Scheme.Modules.cohomologyFunctor_map]
    have hnat := cohomologyIsoExtZero_naturality R X S.g
      ((cohomologyIsoExtZero R X S.X₂).symm y)
    rw [LinearEquiv.apply_symm_apply] at hnat
    exact hnat

/-- Canonical `R`-linear isomorphism `H^q(X, M) ≃ₗ[R] Ext^q_{𝒪_X}(𝒪_X, M)` for `q : ℕ`
and `M : X.Modules`, built recursively via `M ↪ Injective.under M`. -/
def cohomologyIsoExt : (q : ℕ) → (M : X.Modules) →
    Cohomology M q ≃ₗ[R] Abelian.Ext (𝟙_ X.Modules) M q
  | 0, M => cohomologyIsoExtZero R X M
  | 1, M =>
    let S := injectiveShortComplex X M
    let hS := injectiveShortComplex_shortExact X M
    have _ : Injective S.X₂ := inferInstanceAs (Injective (Injective.under M))
    have _ : S.X₂.presheaf.IsFlasque := Scheme.Modules.isFlasque_of_injective S.X₂
    let eQ := Submodule.Quotient.equiv _ _ (cohomologyIsoExtZero R X S.X₃)
      (cohomologyIsoExtZero_map_range R X M)
    ((TauCeti.AlgebraicGeometry.Scheme.Modules.cohomologyOneLinearEquivOfIsFlasque R hS).symm.trans
      eQ).trans (extOneLinearEquivOfInjective R X hS)
  | q + 2, M =>
    let S := injectiveShortComplex X M
    let hS := injectiveShortComplex_shortExact X M
    have _ : Injective S.X₂ := inferInstanceAs (Injective (Injective.under M))
    have _ : S.X₂.presheaf.IsFlasque := Scheme.Modules.isFlasque_of_injective S.X₂
    let eExt : Abelian.Ext (𝟙_ X.Modules) S.X₃ (q + 1) ≃ₗ[R]
        Abelian.Ext (𝟙_ X.Modules) M (q + 2) :=
      LinearEquiv.ofBijective
        (Abelian.Ext.postcompOfLinear hS.extClass R (𝟙_ X.Modules) rfl)
        (ext_postcomp_extClass_bijective_of_injective R X hS q)
    ((TauCeti.AlgebraicGeometry.Scheme.Modules.cohomologySuccLinearEquivOfIsFlasque
      R hS q).symm.trans (cohomologyIsoExt (q + 1) S.X₃)).trans eExt

@[simp]
theorem cohomologyIsoExt_zero_apply (M : X.Modules) (x : Cohomology M 0) :
    cohomologyIsoExt R X 0 M x =
      Abelian.Ext.mk₀
        ((M.unitHomEquivTop.symm (Scheme.Modules.cohomologyZeroBaseLinearEquiv R X M x) :
          𝟙_ X.Modules ⟶ M)) := by
  rfl

private lemma cohomologyIsoExt_injective_δ (q : ℕ) (M : X.Modules)
    (z : Cohomology (injectiveShortComplex X M).X₃ q) :
    cohomologyIsoExt R X (q + 1) M
        (cohomologyδ (injectiveShortComplex_shortExact X M) q (q + 1) rfl z) =
      (cohomologyIsoExt R X q (injectiveShortComplex X M).X₃ z).comp
        (injectiveShortComplex_shortExact X M).extClass rfl := by
  let S := injectiveShortComplex X M
  let hS := injectiveShortComplex_shortExact X M
  have _ : Injective S.X₂ := inferInstanceAs (Injective (Injective.under M))
  have _ : S.X₂.presheaf.IsFlasque := Scheme.Modules.isFlasque_of_injective S.X₂
  cases q with
  | zero =>
    have hmk : (TauCeti.AlgebraicGeometry.Scheme.Modules.cohomologyOneLinearEquivOfIsFlasque
        R hS).symm (cohomologyδ hS 0 1 rfl z) = Submodule.Quotient.mk z := by
      apply (TauCeti.AlgebraicGeometry.Scheme.Modules.cohomologyOneLinearEquivOfIsFlasque
        R hS).injective
      rw [LinearEquiv.apply_symm_apply,
        TauCeti.AlgebraicGeometry.Scheme.Modules.cohomologyOneLinearEquivOfIsFlasque_mk]
    change extOneLinearEquivOfInjective R X hS
        (Submodule.Quotient.equiv _ _ (cohomologyIsoExtZero R X S.X₃)
          (cohomologyIsoExtZero_map_range R X M)
          ((TauCeti.AlgebraicGeometry.Scheme.Modules.cohomologyOneLinearEquivOfIsFlasque
            R hS).symm (cohomologyδ hS 0 1 rfl z))) = _
    rw [hmk, Submodule.Quotient.equiv_apply, Submodule.mapQ_apply, extOneLinearEquivOfInjective_mk]
    rfl
  | succ q =>
    have hinv : (TauCeti.AlgebraicGeometry.Scheme.Modules.cohomologySuccLinearEquivOfIsFlasque
        R hS q).symm (cohomologyδ hS (q + 1) (q + 2) rfl z) = z := by
      apply (TauCeti.AlgebraicGeometry.Scheme.Modules.cohomologySuccLinearEquivOfIsFlasque
        R hS q).injective
      rw [LinearEquiv.apply_symm_apply,
        TauCeti.AlgebraicGeometry.Scheme.Modules.cohomologySuccLinearEquivOfIsFlasque_apply]
    change (cohomologyIsoExt R X (q + 1) S.X₃
      ((TauCeti.AlgebraicGeometry.Scheme.Modules.cohomologySuccLinearEquivOfIsFlasque
        R hS q).symm (cohomologyδ hS (q + 1) (q + 2) rfl z))).comp hS.extClass rfl = _
    rw [hinv]

/-- Naturality of `cohomologyIsoExt` with respect to morphisms of `𝒪_X`-modules. -/
theorem cohomologyIsoExt_naturality (q : ℕ) {M N : X.Modules} (f : M ⟶ N)
    (x : Cohomology M q) :
    cohomologyIsoExt R X q N (cohomologyMap f q x) =
      (cohomologyIsoExt R X q M x).comp (Abelian.Ext.mk₀ f) (add_zero q) := by
  induction q generalizing M N with
  | zero => exact cohomologyIsoExtZero_naturality R X f x
  | succ q ih =>
    let S₁ := injectiveShortComplex X M
    let S₂ := injectiveShortComplex X N
    let hS₁ := injectiveShortComplex_shortExact X M
    let hS₂ := injectiveShortComplex_shortExact X N
    have _ : Injective S₁.X₂ := inferInstanceAs (Injective (Injective.under M))
    have _ : S₁.X₂.presheaf.IsFlasque := Scheme.Modules.isFlasque_of_injective S₁.X₂
    obtain ⟨z, rfl⟩ :=
      TauCeti.AlgebraicGeometry.Scheme.Modules.cohomologyδ_surjective_of_isFlasque
        hS₁ q (q + 1) rfl x
    let g₂ : S₁.X₂ ⟶ S₂.X₂ :=
      Injective.factorThru (f ≫ Injective.ι N) (Injective.ι M)
    have h₁₂ : S₁.f ≫ g₂ = f ≫ S₂.f := Injective.comp_factorThru _ _
    let g₃ : S₁.X₃ ⟶ S₂.X₃ :=
      cokernel.desc (Injective.ι M) (g₂ ≫ cokernel.π (Injective.ι N)) <| by
        change S₁.f ≫ g₂ ≫ S₂.g = 0
        rw [← Category.assoc, h₁₂, Category.assoc, S₂.zero, Limits.comp_zero]
    let φ : S₁ ⟶ S₂ :=
      { τ₁ := f
        τ₂ := g₂
        τ₃ := g₃
        comm₁₂ := h₁₂.symm
        comm₂₃ := (cokernel.π_desc _ _ _).symm }
    rw [TauCeti.AlgebraicGeometry.Scheme.Modules.cohomologyδ_naturality
        hS₁ hS₂ φ q (q + 1) rfl z,
      cohomologyIsoExt_injective_δ, cohomologyIsoExt_injective_δ, ih φ.τ₃ z,
      Abelian.Ext.comp_assoc_of_second_deg_zero,
      ← ShortComplex.ShortExact.extClass_naturality hS₁ hS₂ φ,
      ← Abelian.Ext.comp_assoc_of_third_deg_zero]

/-- Compatibility of `cohomologyIsoExt` with connecting homomorphisms of short exact sequences
(no sign change). -/
theorem cohomologyIsoExt_δ {S : ShortComplex X.Modules} (hS : S.ShortExact)
    {q₀ q₁ : ℕ} (hq : q₀ + 1 = q₁) (x : Cohomology S.X₃ q₀) :
    cohomologyIsoExt R X q₁ S.X₁ (cohomologyδ hS q₀ q₁ hq x) =
      (cohomologyIsoExt R X q₀ S.X₃ x).comp hS.extClass hq := by
  subst hq
  let S₂ := injectiveShortComplex X S.X₁
  let hS₂ := injectiveShortComplex_shortExact X S.X₁
  have _ : Mono S.f := hS.mono_f
  have _ : Epi S.g := hS.epi_g
  let g₂ : S.X₂ ⟶ S₂.X₂ := Injective.factorThru (Injective.ι S.X₁) S.f
  have h₁₂ : S.f ≫ g₂ = 𝟙 S.X₁ ≫ S₂.f := by
    rw [Category.id_comp]; exact Injective.comp_factorThru _ _
  let g₃ : S.X₃ ⟶ S₂.X₃ := hS.exact.desc (g₂ ≫ S₂.g) <| by
    rw [← Category.assoc, h₁₂, Category.id_comp, S₂.zero]
  let ψ : S ⟶ S₂ :=
    { τ₁ := 𝟙 S.X₁
      τ₂ := g₂
      τ₃ := g₃
      comm₁₂ := h₁₂.symm
      comm₂₃ := (hS.exact.g_desc _ _).symm }
  have hid : cohomologyMap (𝟙 S.X₁) (q₀ + 1) (cohomologyδ hS q₀ (q₀ + 1) rfl x) =
      cohomologyδ hS q₀ (q₀ + 1) rfl x := by
    have h1 := Scheme.Modules.cohomologyMapBaseLinear_apply R X (𝟙 S.X₁) (q₀ + 1)
      (cohomologyδ hS q₀ (q₀ + 1) rfl x)
    rw [Scheme.Modules.cohomologyMapBaseLinear_id, LinearMap.id_apply,
      TauCeti.AlgebraicGeometry.Scheme.Modules.cohomologyFunctor_map] at h1
    exact h1.symm
  rw [← hid,
    TauCeti.AlgebraicGeometry.Scheme.Modules.cohomologyδ_naturality
      hS hS₂ ψ q₀ (q₀ + 1) rfl x,
    cohomologyIsoExt_injective_δ, cohomologyIsoExt_naturality R X q₀ ψ.τ₃ x,
    Abelian.Ext.comp_assoc_of_second_deg_zero,
    ← ShortComplex.ShortExact.extClass_naturality hS hS₂ ψ,
    show ψ.τ₁ = 𝟙 S.X₁ from rfl, Abelian.Ext.comp_mk₀_id]

end CohomologyExt

/-! ### 2. Natural Projection Formula for Dualizable Quasi-Coherent Sheaves -/

section NaturalProjectionFormula

open AlgebraicGeometry.Scheme.Modules (pushforward pullbackPushforwardAdjunction
  isIso_pullback_δ_of_isQuasicoherent)

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

/-- Canonical projection morphism `M ⊗ f_* N ⟶ f_* (f^* M ⊗ N)`, manifestly natural in both
`M : Y.Modules` and `N : X.Modules`. -/
def projHom (M : Y.Modules) (N : X.Modules) :
    M ⊗ (pushforward f).obj N ⟶
      (pushforward f).obj ((Scheme.Modules.pullback f).obj M ⊗ N) :=
  (pullbackPushforwardAdjunction f).homEquiv _ _
    (δ (Scheme.Modules.pullback f) M ((pushforward f).obj N) ≫
      ((Scheme.Modules.pullback f).obj M ◁ (pullbackPushforwardAdjunction f).counit.app N))

@[simp]
theorem projHom_homEquiv_symm (M : Y.Modules) (N : X.Modules) :
    ((pullbackPushforwardAdjunction f).homEquiv _ _).symm (projHom f M N) =
      δ (Scheme.Modules.pullback f) M ((pushforward f).obj N) ≫
        ((Scheme.Modules.pullback f).obj M ◁ (pullbackPushforwardAdjunction f).counit.app N) :=
  Equiv.symm_apply_apply _ _

@[reassoc]
theorem projHom_natural_left {M₁ M₂ : Y.Modules} (α : M₁ ⟶ M₂) (N : X.Modules) :
    (α ▷ (pushforward f).obj N) ≫ projHom f M₂ N =
      projHom f M₁ N ≫ (pushforward f).map ((Scheme.Modules.pullback f).map α ▷ N) := by
  apply ((pullbackPushforwardAdjunction f).homEquiv _ _).symm.injective
  rw [Adjunction.homEquiv_naturality_left_symm, Adjunction.homEquiv_naturality_right_symm,
    projHom_homEquiv_symm, projHom_homEquiv_symm,
    ← Functor.OplaxMonoidal.δ_natural_left_assoc, Category.assoc, ← whisker_exchange]
  rfl

@[reassoc]
theorem projHom_natural_right (M : Y.Modules) {N₁ N₂ : X.Modules} (β : N₁ ⟶ N₂) :
    (M ◁ (pushforward f).map β) ≫ projHom f M N₂ =
      projHom f M N₁ ≫ (pushforward f).map ((Scheme.Modules.pullback f).obj M ◁ β) := by
  apply ((pullbackPushforwardAdjunction f).homEquiv _ _).symm.injective
  rw [Adjunction.homEquiv_naturality_left_symm, Adjunction.homEquiv_naturality_right_symm,
    projHom_homEquiv_symm, projHom_homEquiv_symm,
    ← Functor.OplaxMonoidal.δ_natural_right_assoc, Category.assoc, ← whiskerLeft_comp]
  have hcou : (Scheme.Modules.pullback f).map ((pushforward f).map β) ≫
      (pullbackPushforwardAdjunction f).counit.app N₂ =
      (pullbackPushforwardAdjunction f).counit.app N₁ ≫ β :=
    (pullbackPushforwardAdjunction f).counit.naturality β
  rw [hcou, whiskerLeft_comp]

private lemma projHom_unit (N : X.Modules) :
    projHom f (𝟙_ Y.Modules) N ≫
        (pushforward f).map ((η (Scheme.Modules.pullback f) ▷ N) ≫ (λ_ N).hom) =
      (λ_ ((pushforward f).obj N)).hom := by
  apply ((pullbackPushforwardAdjunction f).homEquiv _ _).symm.injective
  rw [Adjunction.homEquiv_naturality_right_symm, projHom_homEquiv_symm, Category.assoc]
  dsimp only [Functor.id_obj]
  rw [whisker_exchange_assoc, leftUnitor_naturality,
    Functor.OplaxMonoidal.left_unitality_hom_assoc, Adjunction.homEquiv_counit]

@[reassoc]
private lemma projHom_tensor (A B : Y.Modules) (N : X.Modules) :
    (α_ A B ((pushforward f).obj N)).hom ≫ (A ◁ projHom f B N) ≫
        projHom f A ((Scheme.Modules.pullback f).obj B ⊗ N) =
      projHom f (A ⊗ B) N ≫
        (pushforward f).map ((δ (Scheme.Modules.pullback f) A B ▷ N) ≫
          (α_ ((Scheme.Modules.pullback f).obj A) ((Scheme.Modules.pullback f).obj B) N).hom) := by
  apply ((pullbackPushforwardAdjunction f).homEquiv _ _).symm.injective
  rw [Adjunction.homEquiv_naturality_left_symm, Adjunction.homEquiv_naturality_left_symm,
    Adjunction.homEquiv_naturality_right_symm, projHom_homEquiv_symm, projHom_homEquiv_symm,
    ← Functor.OplaxMonoidal.δ_natural_right_assoc, Category.assoc, ← whiskerLeft_comp]
  have hc : (Scheme.Modules.pullback f).map (projHom f B N) ≫
      (pullbackPushforwardAdjunction f).counit.app ((Scheme.Modules.pullback f).obj B ⊗ N) =
      δ (Scheme.Modules.pullback f) B ((pushforward f).obj N) ≫
        ((Scheme.Modules.pullback f).obj B ◁ (pullbackPushforwardAdjunction f).counit.app N) := by
    simpa [Adjunction.homEquiv_counit] using projHom_homEquiv_symm f B N
  rw [hc, whiskerLeft_comp, ← Functor.OplaxMonoidal.associativity_assoc]
  dsimp only [Functor.id_obj]
  rw [← associator_naturality_right, ← whisker_exchange_assoc]

private lemma zigzag_tensor_right {C : Type*} [Category C] [MonoidalCategory C]
    {A B Z : C} (η₀ : 𝟙_ C ⟶ A ⊗ B) (ε₀ : B ⊗ A ⟶ 𝟙_ C)
    (hzig : (η₀ ▷ A) ≫ (α_ A B A).hom ≫ (A ◁ ε₀) = (λ_ A).hom ≫ (ρ_ A).inv) :
    (λ_ (A ⊗ Z)).inv ≫ (η₀ ▷ (A ⊗ Z)) ≫ (α_ A B (A ⊗ Z)).hom ≫
      (A ◁ ((α_ B A Z).inv ≫ (ε₀ ▷ Z) ≫ (λ_ Z).hom)) = 𝟙 (A ⊗ Z) := by
  have hpent : ∀ {W : C} (k : A ⊗ (B ⊗ A) ⊗ Z ⟶ W),
      (α_ (A ⊗ B) A Z).hom ≫ (α_ A B (A ⊗ Z)).hom ≫ (A ◁ (α_ B A Z).inv) ≫ k =
        ((α_ A B A).hom ▷ Z) ≫ (α_ A (B ⊗ A) Z).hom ≫ k := fun k ↦ by
    rw [← Category.assoc (α_ (A ⊗ B) A Z).hom, ← pentagon A B A Z, Category.assoc,
      Category.assoc, ← whiskerLeft_comp_assoc, Iso.hom_inv_id, whiskerLeft_id, Category.id_comp]
  have hmid :
      (λ_ A).inv ≫ (η₀ ▷ A) ≫ (α_ A B A).hom ≫ (A ◁ ε₀) ≫ (ρ_ A).hom =
        𝟙 A := by
    rw [← Category.assoc (α_ A B A).hom, ← Category.assoc (η₀ ▷ A), hzig, Category.assoc,
      Iso.inv_hom_id, Category.comp_id, Iso.inv_hom_id]
  simp only [whiskerLeft_comp]
  rw [leftUnitor_tensor_inv_assoc, ← associator_naturality_left_assoc, hpent,
    ← associator_naturality_middle_assoc, triangle,
    ← comp_whiskerRight, ← comp_whiskerRight, ← comp_whiskerRight, ← comp_whiskerRight,
    hmid, id_whiskerRight]

private lemma pullback_zigzag (M M' : Y.Modules) [ExactPairing M M']
    [M'.IsQuasicoherent] :
    have _ : IsIso (δ (Scheme.Modules.pullback f) M' M) :=
      isIso_pullback_δ_of_isQuasicoherent f M' M
    let ηf : 𝟙_ X.Modules ⟶
        (Scheme.Modules.pullback f).obj M ⊗ (Scheme.Modules.pullback f).obj M' :=
      inv (η (Scheme.Modules.pullback f)) ≫ (Scheme.Modules.pullback f).map (η_ M M') ≫
        δ (Scheme.Modules.pullback f) M M'
    let εf : (Scheme.Modules.pullback f).obj M' ⊗ (Scheme.Modules.pullback f).obj M ⟶
        𝟙_ X.Modules :=
      inv (δ (Scheme.Modules.pullback f) M' M) ≫ (Scheme.Modules.pullback f).map (ε_ M M') ≫
        η (Scheme.Modules.pullback f)
    (ηf ▷ (Scheme.Modules.pullback f).obj M) ≫
        (α_ ((Scheme.Modules.pullback f).obj M) ((Scheme.Modules.pullback f).obj M')
          ((Scheme.Modules.pullback f).obj M)).hom ≫
        ((Scheme.Modules.pullback f).obj M ◁ εf) =
      (λ_ ((Scheme.Modules.pullback f).obj M)).hom ≫
        (ρ_ ((Scheme.Modules.pullback f).obj M)).inv := by
  have _ : IsIso (δ (Scheme.Modules.pullback f) M' M) :=
    isIso_pullback_δ_of_isQuasicoherent f M' M
  have _ : IsIso (δ (Scheme.Modules.pullback f) (𝟙_ Y.Modules) M) :=
    isIso_pullback_δ_of_isQuasicoherent f (𝟙_ Y.Modules) M
  dsimp only
  have h1 :
      ((inv (η (Scheme.Modules.pullback f)) ≫ (Scheme.Modules.pullback f).map (η_ M M') ≫
        δ (Scheme.Modules.pullback f) M M') ▷ (Scheme.Modules.pullback f).obj M) ≫
        (α_ ((Scheme.Modules.pullback f).obj M) ((Scheme.Modules.pullback f).obj M')
          ((Scheme.Modules.pullback f).obj M)).hom ≫
        ((Scheme.Modules.pullback f).obj M ◁ (inv (δ (Scheme.Modules.pullback f) M' M) ≫
          (Scheme.Modules.pullback f).map (ε_ M M') ≫ η (Scheme.Modules.pullback f))) =
      (inv (η (Scheme.Modules.pullback f)) ▷ (Scheme.Modules.pullback f).obj M) ≫
        inv (δ (Scheme.Modules.pullback f) (𝟙_ Y.Modules) M) ≫
        (Scheme.Modules.pullback f).map
          ((η_ M M' ▷ M) ≫ (α_ M M' M).hom ≫ (M ◁ ε_ M M')) ≫
        δ (Scheme.Modules.pullback f) M (𝟙_ Y.Modules) ≫
        ((Scheme.Modules.pullback f).obj M ◁ η (Scheme.Modules.pullback f)) := by
    simp only [comp_whiskerRight, whiskerLeft_comp, Functor.map_comp, Category.assoc]
    congr 1
    rw [← cancel_epi (δ (Scheme.Modules.pullback f) (𝟙_ Y.Modules) M), IsIso.hom_inv_id_assoc,
      Functor.OplaxMonoidal.δ_natural_left_assoc,
      Functor.OplaxMonoidal.associativity_assoc,
      ← whiskerLeft_comp_assoc, IsIso.hom_inv_id, whiskerLeft_id, Category.id_comp,
      Functor.OplaxMonoidal.δ_natural_right_assoc]
  rw [h1, ExactPairing.evaluation_coevaluation, Functor.map_comp]
  have hlu_eq : (Scheme.Modules.pullback f).map (λ_ M).hom =
      δ (Scheme.Modules.pullback f) (𝟙_ Y.Modules) M ≫
        (η (Scheme.Modules.pullback f) ▷ (Scheme.Modules.pullback f).obj M) ≫
        (λ_ ((Scheme.Modules.pullback f).obj M)).hom := by
    simpa [Category.assoc] using
      (Functor.OplaxMonoidal.left_unitality_hom (Scheme.Modules.pullback f) M).symm
  have hru_eq : (Scheme.Modules.pullback f).map (ρ_ M).inv ≫
      δ (Scheme.Modules.pullback f) M (𝟙_ Y.Modules) ≫
      ((Scheme.Modules.pullback f).obj M ◁ η (Scheme.Modules.pullback f)) =
      (ρ_ ((Scheme.Modules.pullback f).obj M)).inv :=
    (Functor.OplaxMonoidal.right_unitality (Scheme.Modules.pullback f) M).symm
  rw [Category.assoc, hru_eq, hlu_eq, Category.assoc, IsIso.inv_hom_id_assoc]
  simp only [Category.assoc, ← comp_whiskerRight_assoc, IsIso.inv_hom_id, id_whiskerRight,
    Category.id_comp]

private lemma inv_leftUnitor_comp_projHom_unit (Z : X.Modules) :
    (λ_ ((pushforward f).obj Z)).inv ≫ projHom f (𝟙_ Y.Modules) Z =
      (pushforward f).map ((λ_ Z).inv ≫ (inv (η (Scheme.Modules.pullback f)) ▷ Z)) := by
  have hid : ((η (Scheme.Modules.pullback f) ▷ Z) ≫ (λ_ Z).hom) ≫
      ((λ_ Z).inv ≫ (inv (η (Scheme.Modules.pullback f)) ▷ Z)) =
      𝟙 ((Scheme.Modules.pullback f).obj (𝟙_ Y.Modules) ⊗ Z) := by
    rw [Category.assoc, Iso.hom_inv_id_assoc, ← comp_whiskerRight, IsIso.hom_inv_id,
      id_whiskerRight]
  rw [Iso.inv_comp_eq, ← projHom_unit f Z, Category.assoc, ← Functor.map_comp, hid,
    CategoryTheory.Functor.map_id, Category.comp_id]

/-- The natural projection morphism `M ⊗ f_* N ⟶ f_* (f^* M ⊗ N)` is an isomorphism whenever
`M` has a quasi-coherent right dual `M'` (in particular, for finite locally free `M`). -/
theorem isIso_projHom_of_exactPairing (M M' : Y.Modules) [ExactPairing M M']
    [M'.IsQuasicoherent] (N : X.Modules) :
    IsIso (projHom f M N) := by
  have _ : IsIso (δ (Scheme.Modules.pullback f) M' M) :=
    isIso_pullback_δ_of_isQuasicoherent f M' M
  let εf : (Scheme.Modules.pullback f).obj M' ⊗ (Scheme.Modules.pullback f).obj M ⟶
      𝟙_ X.Modules :=
    inv (δ (Scheme.Modules.pullback f) M' M) ≫
      (Scheme.Modules.pullback f).map (ε_ M M') ≫ η (Scheme.Modules.pullback f)
  let ηf : 𝟙_ X.Modules ⟶
      (Scheme.Modules.pullback f).obj M ⊗ (Scheme.Modules.pullback f).obj M' :=
    inv (η (Scheme.Modules.pullback f)) ≫
      (Scheme.Modules.pullback f).map (η_ M M') ≫ δ (Scheme.Modules.pullback f) M M'
  let invMap : (pushforward f).obj ((Scheme.Modules.pullback f).obj M ⊗ N) ⟶
      M ⊗ (pushforward f).obj N :=
    (λ_ _).inv ≫ (η_ M M' ▷ _) ≫ (α_ M M' _).hom ≫
      (M ◁ (projHom f M' ((Scheme.Modules.pullback f).obj M ⊗ N) ≫
        (pushforward f).map
          ((α_ ((Scheme.Modules.pullback f).obj M') ((Scheme.Modules.pullback f).obj M) N).inv ≫
            (εf ▷ N) ≫ (λ_ N).hom)))
  refine ⟨⟨invMap, ?_, ?_⟩⟩
  · -- `projHom f M N ≫ invMap = 𝟙`
    dsimp only [invMap]
    rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc,
      associator_naturality_right_assoc, ← whiskerLeft_comp,
      ← Category.assoc (M' ◁ projHom f M N)]
    have hinner :
        (M' ◁ projHom f M N) ≫ projHom f M' ((Scheme.Modules.pullback f).obj M ⊗ N) ≫
          (pushforward f).map
            ((α_ ((Scheme.Modules.pullback f).obj M')
                ((Scheme.Modules.pullback f).obj M) N).inv ≫
              (εf ▷ N) ≫ (λ_ N).hom) =
        (α_ M' M ((pushforward f).obj N)).inv ≫
          (ε_ M M' ▷ (pushforward f).obj N) ≫ (λ_ ((pushforward f).obj N)).hom := by
      rw [← Category.assoc, Iso.eq_inv_comp, Category.assoc, projHom_tensor_assoc,
        ← Functor.map_comp]
      have hmid :
          ((δ (Scheme.Modules.pullback f) M' M ▷ N) ≫
            (α_ ((Scheme.Modules.pullback f).obj M')
              ((Scheme.Modules.pullback f).obj M) N).hom) ≫
            (α_ ((Scheme.Modules.pullback f).obj M')
              ((Scheme.Modules.pullback f).obj M) N).inv ≫
              (εf ▷ N) ≫ (λ_ N).hom =
          ((Scheme.Modules.pullback f).map (ε_ M M') ▷ N) ≫
            (η (Scheme.Modules.pullback f) ▷ N) ≫ (λ_ N).hom := by
        dsimp only [εf]
        rw [Category.assoc, Iso.hom_inv_id_assoc, ← comp_whiskerRight_assoc,
          IsIso.hom_inv_id_assoc, comp_whiskerRight_assoc]
      rw [hmid, Functor.map_comp, ← Category.assoc, ← projHom_natural_left, Category.assoc,
        projHom_unit]
    rw [Category.assoc (M' ◁ projHom f M N), hinner]
    exact zigzag_tensor_right (η_ M M') (ε_ M M') (ExactPairing.evaluation_coevaluation M M')
  · -- `invMap ≫ projHom f M N = 𝟙`
    dsimp only [invMap]
    simp only [whiskerLeft_comp, Category.assoc]
    rw [projHom_natural_right f M]
    have hinner :
        (M ◁ projHom f M' ((Scheme.Modules.pullback f).obj M ⊗ N)) ≫
          projHom f M
            ((Scheme.Modules.pullback f).obj M' ⊗ ((Scheme.Modules.pullback f).obj M ⊗ N)) =
        (α_ M M' ((pushforward f).obj ((Scheme.Modules.pullback f).obj M ⊗ N))).inv ≫
          projHom f (M ⊗ M') ((Scheme.Modules.pullback f).obj M ⊗ N) ≫
          (pushforward f).map
            ((δ (Scheme.Modules.pullback f) M M' ▷ ((Scheme.Modules.pullback f).obj M ⊗ N)) ≫
              (α_ ((Scheme.Modules.pullback f).obj M) ((Scheme.Modules.pullback f).obj M')
                ((Scheme.Modules.pullback f).obj M ⊗ N)).hom) := by
      rw [Iso.eq_inv_comp]; exact projHom_tensor f M M' _
    rw [← Category.assoc (M ◁ projHom f M' _), hinner, Category.assoc, Category.assoc,
      Iso.hom_inv_id_assoc, projHom_natural_left_assoc]
    rw [← Category.assoc (λ_ _).inv, inv_leftUnitor_comp_projHom_unit, ← Functor.map_comp,
      ← Functor.map_comp, ← Functor.map_comp]
    have hcore :
        (λ_ ((Scheme.Modules.pullback f).obj M ⊗ N)).inv ≫
          (inv (η (Scheme.Modules.pullback f)) ▷ ((Scheme.Modules.pullback f).obj M ⊗ N)) ≫
          ((Scheme.Modules.pullback f).map (η_ M M') ▷
            ((Scheme.Modules.pullback f).obj M ⊗ N)) ≫
          (δ (Scheme.Modules.pullback f) M M' ▷ ((Scheme.Modules.pullback f).obj M ⊗ N)) ≫
          (α_ ((Scheme.Modules.pullback f).obj M) ((Scheme.Modules.pullback f).obj M')
            ((Scheme.Modules.pullback f).obj M ⊗ N)).hom ≫
          ((Scheme.Modules.pullback f).obj M ◁
            ((α_ ((Scheme.Modules.pullback f).obj M')
              ((Scheme.Modules.pullback f).obj M) N).inv ≫
              (εf ▷ N) ≫ (λ_ N).hom)) =
        𝟙 ((Scheme.Modules.pullback f).obj M ⊗ N) := by
      have hη :
          (inv (η (Scheme.Modules.pullback f)) ▷ ((Scheme.Modules.pullback f).obj M ⊗ N)) ≫
          ((Scheme.Modules.pullback f).map (η_ M M') ▷
            ((Scheme.Modules.pullback f).obj M ⊗ N)) ≫
          (δ (Scheme.Modules.pullback f) M M' ▷ ((Scheme.Modules.pullback f).obj M ⊗ N)) =
          ηf ▷ ((Scheme.Modules.pullback f).obj M ⊗ N) := by
        simp only [ηf, comp_whiskerRight]
      rw [← Category.assoc (inv _ ▷ _), ← Category.assoc (inv _ ▷ _ ≫ _),
        Category.assoc (inv _ ▷ _), hη]
      exact zigzag_tensor_right ηf εf (pullback_zigzag f M M')
    simp only [Category.assoc]
    rw [hcore, CategoryTheory.Functor.map_id]

/-- Canonical projection-formula isomorphism `M ⊗ f_* 𝒪_X ≅ f_* (f^* M)` for any `M` with a
quasi-coherent right dual `M'`, natural in `M`. -/
def projUnitIso (M M' : Y.Modules) [ExactPairing M M'] [M'.IsQuasicoherent] :
    M ⊗ (pushforward f).obj (𝟙_ X.Modules) ≅
      (pushforward f).obj ((Scheme.Modules.pullback f).obj M) :=
  have _ : IsIso (projHom f M (𝟙_ X.Modules)) :=
    isIso_projHom_of_exactPairing f M M' (𝟙_ X.Modules)
  asIso (projHom f M (𝟙_ X.Modules)) ≪≫
    (pushforward f).mapIso (ρ_ ((Scheme.Modules.pullback f).obj M))

@[simp]
theorem projUnitIso_hom (M M' : Y.Modules) [ExactPairing M M'] [M'.IsQuasicoherent] :
    (projUnitIso f M M').hom =
      projHom f M (𝟙_ X.Modules) ≫
        (pushforward f).map (ρ_ ((Scheme.Modules.pullback f).obj M)).hom := by
  rfl

theorem projUnitIso_natural {M₁ M₁' M₂ M₂' : Y.Modules} [ExactPairing M₁ M₁']
    [ExactPairing M₂ M₂'] [M₁'.IsQuasicoherent] [M₂'.IsQuasicoherent] (α : M₁ ⟶ M₂) :
    (α ▷ (pushforward f).obj (𝟙_ X.Modules)) ≫ (projUnitIso f M₂ M₂').hom =
      (projUnitIso f M₁ M₁').hom ≫
        (pushforward f).map ((Scheme.Modules.pullback f).map α) := by
  rw [projUnitIso_hom, projUnitIso_hom, projHom_natural_left_assoc, Category.assoc,
    ← Functor.map_comp, ← Functor.map_comp, rightUnitor_naturality]

end NaturalProjectionFormula

end AlgebraicGeometry

end
