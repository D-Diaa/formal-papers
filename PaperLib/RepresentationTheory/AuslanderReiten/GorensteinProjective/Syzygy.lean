/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RepresentationTheory.AuslanderReiten.GorensteinProjective.Defs
public import TauCeti.Algebra.Homology.GorensteinProjective.Frobenius
public import TauCeti.Algebra.Module.AuslanderReiten.Transpose
public import TauCeti.Algebra.Module.Projective.FinitePresentation
public import TauCeti.CategoryTheory.Exact.FullSubcategory
public import TauCeti.CategoryTheory.Exact.Stable.Loop
public import TauCeti.CategoryTheory.Preadditive.MorphismIdeal.Functor

import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
import Mathlib.RingTheory.HopkinsLevitzki
import PaperLib.RepresentationTheory.AuslanderReiten.GorensteinProjective.Duality
import TauCeti.Algebra.Category.ModuleCat.Ext.Extension
import TauCeti.Algebra.Category.ModuleCat.Indecomposable
import TauCeti.Algebra.Category.ModuleCat.Projective.Basic
import TauCeti.Algebra.Category.ModuleCat.ProjectiveStable.Reflection
import TauCeti.Algebra.Module.Projective.Schanuel
import TauCeti.Algebra.Module.ProjectiveCover.ModuleCat
import TauCeti.CategoryTheory.Exact.Stable.Autoequivalence
import TauCeti.CategoryTheory.Preadditive.MorphismIdeal.Equivalence
import TauCeti.CategoryTheory.Skeletal

/-!
# Syzygies, Stable Categories, and Self-Orthogonality for Gorenstein Projective Modules

This module develops the exact structure on `𝒞 = PaperLib.extLeftOrthogonalRegular A`, stable
homological shifting, full faithfulness and equivalence of the syzygy functor `Ω`, stability of
self-orthogonality under syzygies and the Auslander–Bridger transpose, and finiteness-to-projective
collapse for self-orthogonal indecomposable modules, proved unconditionally under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Exact structure and projective presentations on `𝒞`**:
   `PaperLib.ExtLeftOrthogonalRegularCat A` carries the inherited exact structure
   `ExtLeftOrthogonalRegularCat.exactStructure A`; over a left Noetherian ring it has enough
   projectives (`exactStructure_enoughProjectives`), relative projectives agree with ambient finite
   projectives (`exactStructure_isProjective_iff`), and its projective stable category embeds
   fully faithfully into the stable category of all `A`-modules.
2. **Stable Hom–`Ext` isomorphism (Auslander–Bridger)**:
   for `M ∈ 𝒞` and finitely generated `N`, $\mathrm{Ext}^{k+1}_A(M, N) \simeq+
   \underline{\mathrm{Hom}}_A(\Omega^{k+1} M, N)$ for every $k \ge 0$
   (`ExtLeftOrthogonalRegularCat.extAddEquivStableHom`).
3. **Full faithfulness and equivalence of `Ω`**:
   `Ω : 𝒞_underline ⥤ 𝒞_underline` is full (`ExtLeftOrthogonalRegularCat.full_stableLoop`) and
   faithful (`ExtLeftOrthogonalRegularCat.faithful_stableLoop`) over a left Noetherian ring, while
   on `𝒟 = TauCeti.GorensteinProjectiveModuleCat A` the stable loop functor is an equivalence over
   any ring (`GorensteinProjectiveModuleCat.isEquivalence_stableLoop`).
4. **Schanuel transfer and self-orthogonality of syzygies and transposes**:
   over a two-sided Noetherian ring, kernels of finite projective presentations of Gorenstein
   projective modules are Gorenstein projective
   (`IsGorensteinProjective.of_shortExact_of_projective`). Self-orthogonality passes along any
   finite projective presentation of a module in `𝒞`
   (`extLeftOrthogonalRegular.extSelfAddEquivOfPresentation`,
   `extLeftOrthogonalRegular.isSelfOrthogonal_X₁_iff`) and to the Auslander–Bridger transpose
   `TauCeti.AuslanderReitenTranspose P.p` of any finite projective presentation `P` of a
   self-orthogonal Gorenstein projective module
   (`IsGorensteinProjective.isSelfOrthogonal_auslanderReitenTranspose`).
5. **Projectivity from finitely many self-orthogonal indecomposables**:
   over a left Artinian ring (resp. two-sided Artinian ring for `𝒟`), if there are only finitely
   many isomorphism classes of self-orthogonal indecomposable modules in `𝒞` (resp. `𝒟`), then every
   self-orthogonal indecomposable module in `𝒞` (resp. `𝒟`) is projective
   (`PaperLib.projective_of_finite_selfOrthogonal_extLeftOrthogonalRegular`,
   `PaperLib.projective_of_finite_selfOrthogonal_isGorensteinProjective`).

## Main declarations

* `PaperLib.ExtLeftOrthogonalRegularCat`,
  `PaperLib.ExtLeftOrthogonalRegularCat.exactStructure`,
  `PaperLib.ExtLeftOrthogonalRegularCat.exactStructure_conflation_iff`,
  `PaperLib.ExtLeftOrthogonalRegularCat.exactStructure_enoughProjectives`,
  `PaperLib.ExtLeftOrthogonalRegularCat.exactStructure_isProjective_iff`,
  `PaperLib.ExtLeftOrthogonalRegularCat.stableIncl`,
  `PaperLib.ExtLeftOrthogonalRegularCat.stableLoop`,
  `PaperLib.ExtLeftOrthogonalRegularCat.syzygy`.
* `PaperLib.extOneAddEquivStableHomOfPresentation`,
  `PaperLib.ExtLeftOrthogonalRegularCat.extAddEquivStableHom`.
* `PaperLib.ExtLeftOrthogonalRegularCat.full_stableLoop`,
  `PaperLib.ExtLeftOrthogonalRegularCat.faithful_stableLoop`,
  `PaperLib.GorensteinProjectiveModuleCat.isEquivalence_stableLoop`.
* `PaperLib.IsGorensteinProjective.of_shortExact_of_projective`,
  `PaperLib.extLeftOrthogonalRegular.extSelfAddEquivOfPresentation`,
  `PaperLib.extLeftOrthogonalRegular.isSelfOrthogonal_X₁_iff`,
  `PaperLib.IsGorensteinProjective.isSelfOrthogonal_auslanderReitenTranspose`.
* `PaperLib.projective_of_finite_selfOrthogonal_extLeftOrthogonalRegular`,
  `PaperLib.projective_of_finite_selfOrthogonal_isGorensteinProjective`.

## References

* M. Auslander and M. Bridger, *Stable module theory*, Mem. Amer. Math. Soc. **94**,
  American Mathematical Society, 1969, `doi:10.1090/memo/0094`.
* E. E. Enochs and O. M. G. Jenda, *Gorenstein injective and projective modules*,
  Math. Z. **220** (1995), 611–633, `doi:10.1007/bf02572634`.
* E. E. Enochs and O. M. G. Jenda, *Relative Homological Algebra*, Walter de Gruyter, 2000,
  `doi:10.1515/9783110803662`.
* M. Auslander, I. Reiten, and S. O. Smalø, *Representation Theory of Artin Algebras*,
  Cambridge Studies in Advanced Mathematics **36**, Cambridge University Press, 1995,
  `doi:10.1017/cbo9780511623608`, ISBN 978-0-521-41134-9.

## Tags

Gorenstein projective module, syzygy functor, projective stable category,
Auslander–Bridger transpose, self-orthogonal module
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian TauCeti

universe u

namespace PaperLib

/-! ### 1. Exact Structure and Projective Presentations on `𝒞` -/

section ExactStructureC

variable (A : Type u) [Ring A]

/-- The full subcategory `𝒞` of finitely generated left `A`-modules `M` satisfying
$\mathrm{Ext}^i_A(M, A) = 0$ for all $i \ge 1$. -/
abbrev ExtLeftOrthogonalRegularCat : Type (u + 1) :=
  (extLeftOrthogonalRegular.{u} A).FullSubcategory

/-- The exact structure on `ExtLeftOrthogonalRegularCat A` inherited from `ModuleCat.{u} A`. -/
noncomputable def ExtLeftOrthogonalRegularCat.exactStructure :
    ExactStructure (ExtLeftOrthogonalRegularCat A) :=
  (ExactStructure.abelian (ModuleCat.{u} A)).fullSubcategory
    (extLeftOrthogonalRegular.{u} A) isExtensionClosed_extLeftOrthogonalRegular

/-- Conflations in `ExtLeftOrthogonalRegularCat A` are short exact sequences of modules. -/
@[simp]
theorem ExtLeftOrthogonalRegularCat.exactStructure_conflation_iff
    (S : ShortComplex (ExtLeftOrthogonalRegularCat A)) :
    (ExtLeftOrthogonalRegularCat.exactStructure A).Conflation S ↔
      (S.map (extLeftOrthogonalRegular.{u} A).ι).ShortExact := by
  rw [ExtLeftOrthogonalRegularCat.exactStructure, ExactStructure.fullSubcategory_conflation_iff,
    ExactStructure.abelian_conflation]

variable {A}

/-- Any morphism into a finitely generated module `N` that factors through a projective module in
`ModuleCat.{u} A` already factors through a finite free module `Fin m → A`. -/
theorem factorsThrough_fin_free_of_factorsThrough_projective {K N : ModuleCat.{u} A}
    [Module.Finite A N] {f : K ⟶ N}
    (hf : (ExactStructure.abelian (ModuleCat.{u} A)).isProjective.FactorsThrough f) :
    ∃ (m : ℕ) (i : K ⟶ ModuleCat.of A (Fin m → A)) (π : ModuleCat.of A (Fin m → A) ⟶ N),
      Epi π ∧ f = i ≫ π := by
  obtain ⟨Q, hQ, u, v, rfl⟩ := (ObjectProperty.factorsThrough_iff _ _).mp hf
  have := (ExactStructure.abelian_isProjective_iff Q).mp hQ
  obtain ⟨m, π₀, hπ₀⟩ := Module.Finite.exists_fin' A N
  let π : ModuleCat.of A (Fin m → A) ⟶ N := ModuleCat.ofHom π₀
  have : Epi π := (ModuleCat.epi_iff_surjective π).mpr hπ₀
  refine ⟨m, u ≫ Projective.factorThru v π, π, inferInstance, ?_⟩
  rw [Category.assoc, Projective.factorThru_comp]

/-- Over a left Noetherian ring, every module in `𝒞` sits at the right end of a short exact
sequence `0 → K → Aⁿ → M → 0` with `K ∈ 𝒞`. -/
theorem extLeftOrthogonalRegular_syzygyStep [IsNoetherianRing A] {M : ModuleCat.{u} A}
    (hM : extLeftOrthogonalRegular A M) :
    ∃ (n : ℕ) (S : ShortComplex (ModuleCat.{u} A)),
      S.ShortExact ∧ S.X₂ = ModuleCat.of A (Fin n → A) ∧ S.X₃ = M ∧
        extLeftOrthogonalRegular A S.X₁ := by
  have := hM.1
  obtain ⟨n, π, hπ⟩ := Module.Finite.exists_fin' A M
  let S := π.shortComplexKer
  have hS : S.ShortExact := π.shortExact_shortComplexKer hπ
  have : Module.Finite A S.X₁ := inferInstanceAs (Module.Finite A (LinearMap.ker π))
  have : Projective S.X₂ := ModuleCat.projective_of_categoryTheory_projective _
  refine ⟨n, S, hS, rfl, rfl, inferInstance, fun k e ↦ ?_⟩
  exact hS.ext_X₁_eq_zero_of_ext_X₃_eq_zero (hM.2 (k + 1)) e

variable (A)

/-- Over a left Noetherian ring, `ExtLeftOrthogonalRegularCat A` has enough relative
projectives. -/
theorem ExtLeftOrthogonalRegularCat.exactStructure_enoughProjectives [IsNoetherianRing A] :
    (ExtLeftOrthogonalRegularCat.exactStructure A).EnoughProjectives where
  presentation X := by
    obtain ⟨n, S, hS, hP, hX, hK⟩ := extLeftOrthogonalRegular_syzygyStep X.property
    have hS2C : extLeftOrthogonalRegular A S.X₂ := by
      rw [hP]
      exact extLeftOrthogonalRegular_of_projective (ModuleCat.of A (Fin n → A))
    have hS2proj : Projective S.X₂ := by
      rw [hP]
      exact ModuleCat.projective_of_categoryTheory_projective _
    let P : ExtLeftOrthogonalRegularCat A := ⟨S.X₂, hS2C⟩
    let K : ExtLeftOrthogonalRegularCat A := ⟨S.X₁, hK⟩
    let i : K ⟶ P := ObjectProperty.homMk S.f
    let p : P ⟶ X := ObjectProperty.homMk (S.g ≫ eqToHom hX)
    have hzero : i ≫ p = 0 := ObjectProperty.hom_ext _ (by simp [i, p])
    refine ⟨{ K := K
              P := P
              i := i
              p := p
              zero := hzero
              conflation := ?_
              isProjective := ?_ }⟩
    · rw [exactStructure_conflation_iff]
      exact ShortComplex.shortExact_of_iso (S₁ := S)
        (ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (eqToIso hX) (by simp [i]) (by simp [p])) hS
    · exact ExactStructure.isProjective_fullSubcategory_of_isProjective
        isExtensionClosed_extLeftOrthogonalRegular P
        ((ExactStructure.abelian_isProjective_iff P.obj).mpr hS2proj)

/-- Over a left Noetherian ring, the relative projectives of `ExtLeftOrthogonalRegularCat A` are
precisely the objects whose underlying modules are projective in `ModuleCat.{u} A`. -/
@[simp]
theorem ExtLeftOrthogonalRegularCat.exactStructure_isProjective_iff [IsNoetherianRing A]
    (X : ExtLeftOrthogonalRegularCat A) :
    (ExtLeftOrthogonalRegularCat.exactStructure A).isProjective X ↔ Projective X.obj := by
  constructor
  · intro hX
    obtain ⟨n, S, hS, hS2, hS3, hK⟩ := extLeftOrthogonalRegular_syzygyStep X.property
    have hS2C : extLeftOrthogonalRegular A S.X₂ := by
      rw [hS2]
      exact extLeftOrthogonalRegular_of_projective (ModuleCat.of A (Fin n → A))
    have hS2proj : Projective S.X₂ := by
      rw [hS2]
      exact ModuleCat.projective_of_categoryTheory_projective _
    let P' : ExtLeftOrthogonalRegularCat A := ⟨S.X₂, hS2C⟩
    let K' : ExtLeftOrthogonalRegularCat A := ⟨S.X₁, hK⟩
    let sc : ShortComplex (ExtLeftOrthogonalRegularCat A) :=
      ShortComplex.mk (ObjectProperty.homMk S.f : K' ⟶ P')
        (ObjectProperty.homMk (S.g ≫ eqToHom hS3) : P' ⟶ X)
        (ObjectProperty.hom_ext _ (by simp))
    have hsc : (exactStructure A).Conflation sc := by
      rw [exactStructure_conflation_iff]
      exact ShortComplex.shortExact_of_iso (S₁ := S)
        (ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (eqToIso hS3) (by simp [sc]) (by simp [sc]))
        hS
    let s' := (exactStructure A).splittingOfProjective hsc hX
    let r' : Retract X.obj P'.obj :=
      { i := s'.s.hom
        r := sc.g.hom
        retract := by
          rw [← ObjectProperty.FullSubcategory.comp_hom, s'.s_g,
            ObjectProperty.FullSubcategory.id_hom] }
    have : Projective P'.obj := hS2proj
    exact r'.projective
  · intro hX
    exact ExactStructure.isProjective_fullSubcategory_of_isProjective
      isExtensionClosed_extLeftOrthogonalRegular X
      ((ExactStructure.abelian_isProjective_iff X.obj).mpr hX)

/-- The projective stable ideal on `ExtLeftOrthogonalRegularCat A` agrees with the pullback of
the projective stable ideal on `ModuleCat.{u} A` along the inclusion functor. -/
theorem ExtLeftOrthogonalRegularCat.projectiveStableIdeal_eq_comap [IsNoetherianRing A] :
    (ExtLeftOrthogonalRegularCat.exactStructure A).projectiveStableIdeal =
      (ExactStructure.abelian (ModuleCat.{u} A)).projectiveStableIdeal.comap
        (extLeftOrthogonalRegular.{u} A).ι := by
  refine le_antisymm ?_ ?_
  · intro X Y f hf
    rw [ExactStructure.mem_projectiveStableIdeal_iff, ObjectProperty.factorsThrough_iff] at hf
    obtain ⟨Q, hQ, i, p, rfl⟩ := hf
    have hQproj : Projective Q.obj := (exactStructure_isProjective_iff A Q).mp hQ
    rw [MorphismIdeal.mem_comap_hom, ExactStructure.mem_projectiveStableIdeal_iff,
      ObjectProperty.factorsThrough_iff]
    exact ⟨Q.obj, (ExactStructure.abelian_isProjective_iff Q.obj).mpr hQproj, i.hom, p.hom, rfl⟩
  · intro X Y f hf
    rw [MorphismIdeal.mem_comap_hom, ExactStructure.mem_projectiveStableIdeal_iff] at hf
    have : Module.Finite A ((extLeftOrthogonalRegular.{u} A).ι.obj Y) := Y.property.1
    obtain ⟨m, i, π, -, hiπ⟩ := factorsThrough_fin_free_of_factorsThrough_projective hf
    let Q : ExtLeftOrthogonalRegularCat A :=
      ⟨ModuleCat.of A (Fin m → A), extLeftOrthogonalRegular_of_projective _⟩
    have : Projective Q.obj := ModuleCat.projective_of_categoryTheory_projective _
    rw [ExactStructure.mem_projectiveStableIdeal_iff, ObjectProperty.factorsThrough_iff]
    refine ⟨Q, (exactStructure_isProjective_iff A Q).mpr inferInstance, ObjectProperty.homMk i,
      ObjectProperty.homMk π, ObjectProperty.hom_ext _ hiπ⟩

/-- Canonical stable inclusion functor from the projective stable category of `𝒞` to the
projective stable category of `ModuleCat.{u} A`. -/
noncomputable def ExtLeftOrthogonalRegularCat.stableIncl [IsNoetherianRing A] :
    (ExtLeftOrthogonalRegularCat.exactStructure A).ProjectiveStableCategory ⥤
      (ExactStructure.abelian (ModuleCat.{u} A)).ProjectiveStableCategory :=
  (ExtLeftOrthogonalRegularCat.exactStructure A).projectiveStableIdeal.map
    (ExactStructure.abelian (ModuleCat.{u} A)).projectiveStableIdeal
    (extLeftOrthogonalRegular.{u} A).ι
    (le_of_eq (ExtLeftOrthogonalRegularCat.projectiveStableIdeal_eq_comap A))

/-- The stable inclusion `𝒞_underline ⥤ ModuleCat_underline` is faithful. -/
instance ExtLeftOrthogonalRegularCat.faithful_stableIncl [IsNoetherianRing A] :
    (ExtLeftOrthogonalRegularCat.stableIncl A).Faithful :=
  (MorphismIdeal.faithful_map_iff _ _ _ _).mpr
    (le_of_eq (ExtLeftOrthogonalRegularCat.projectiveStableIdeal_eq_comap A).symm)

/-- The stable inclusion `𝒞_underline ⥤ ModuleCat_underline` is full. -/
instance ExtLeftOrthogonalRegularCat.full_stableIncl [IsNoetherianRing A] :
    (ExtLeftOrthogonalRegularCat.stableIncl A).Full := by
  have : ((extLeftOrthogonalRegular.{u} A).ι ⋙
      (ExactStructure.abelian (ModuleCat.{u} A)).projectiveStableFunctor).Full :=
    inferInstance
  exact MorphismIdeal.full_map _ _ _ _

/-- The syzygy (loop) endofunctor `Ω : 𝒞_underline ⥤ 𝒞_underline`. -/
noncomputable abbrev ExtLeftOrthogonalRegularCat.stableLoop [IsNoetherianRing A] :
    (ExtLeftOrthogonalRegularCat.exactStructure A).ProjectiveStableCategory ⥤
      (ExtLeftOrthogonalRegularCat.exactStructure A).ProjectiveStableCategory :=
  (ExtLeftOrthogonalRegularCat.exactStructure_enoughProjectives A).stableLoop

/-- Iterated `k`-th syzygy object `Ω^k M` inside `ExtLeftOrthogonalRegularCat A`. -/
noncomputable def ExtLeftOrthogonalRegularCat.syzygy [IsNoetherianRing A] :
    ℕ → ExtLeftOrthogonalRegularCat A → ExtLeftOrthogonalRegularCat A
  | 0, M => M
  | k + 1, M =>
      (ExtLeftOrthogonalRegularCat.exactStructure_enoughProjectives A).loopObj
        (ExtLeftOrthogonalRegularCat.syzygy k M)

@[simp]
theorem ExtLeftOrthogonalRegularCat.syzygy_zero [IsNoetherianRing A]
    (M : ExtLeftOrthogonalRegularCat A) :
    ExtLeftOrthogonalRegularCat.syzygy A 0 M = M := by
  rw [ExtLeftOrthogonalRegularCat.syzygy]

@[simp]
theorem ExtLeftOrthogonalRegularCat.syzygy_succ [IsNoetherianRing A] (k : ℕ)
    (M : ExtLeftOrthogonalRegularCat A) :
    ExtLeftOrthogonalRegularCat.syzygy A (k + 1) M =
      (ExtLeftOrthogonalRegularCat.exactStructure_enoughProjectives A).loopObj
        (ExtLeftOrthogonalRegularCat.syzygy A k M) := by
  rw [ExtLeftOrthogonalRegularCat.syzygy]

end ExactStructureC

/-! ### 2. Stable `Hom` Identification of Positive `Ext` Groups -/

section Lemma33

variable {A : Type u} [Ring A]

/-- **One-step stable `Hom`–`Ext` identification**: for `M ∈ 𝒞`, a projective presentation
`0 → K → P → M → 0` with `P` finitely generated projective, and any finitely generated `N`,
$\mathrm{Ext}^1_A(M, N) \simeq+ \underline{\mathrm{Hom}}_A(K, N)$. -/
noncomputable def extOneAddEquivStableHomOfPresentation {M N : ModuleCat.{u} A}
    (hM : extLeftOrthogonalRegular A M) [Module.Finite A N]
    {S₀ : ShortComplex (ModuleCat.{u} A)} (hS₀ : S₀.ShortExact) (eM : S₀.X₃ ≅ M)
    (hPproj : Projective S₀.X₂) :
    Ext.{u} M N 1 ≃+
      ((ExactStructure.abelian (ModuleCat.{u} A)).projectiveStableFunctor.obj S₀.X₁ ⟶
        (ExactStructure.abelian (ModuleCat.{u} A)).projectiveStableFunctor.obj N) := by
  let S : ShortComplex (ModuleCat.{u} A) :=
    ShortComplex.mk S₀.f (S₀.g ≫ eM.hom) (by rw [← Category.assoc, S₀.zero, zero_comp])
  have hS : S.ShortExact :=
    ShortComplex.shortExact_of_iso (S₁ := S₀) (S₂ := S)
      (ShortComplex.isoMk (Iso.refl _) (Iso.refl _) eM (by simp [S]) (by simp [S])) hS₀
  let F := (ExactStructure.abelian (ModuleCat.{u} A)).projectiveStableFunctor
  let ψ₁ : (S.X₁ ⟶ N) →+ Ext.{u} M N 1 :=
    { toFun := fun f ↦ hS.extClass.comp (Ext.mk₀ f) (add_zero 1)
      map_zero' := by rw [Ext.mk₀_zero, Ext.comp_zero]
      map_add' := fun f g ↦ by rw [Ext.mk₀_add, Ext.comp_add] }
  have hψ₁_surj : Function.Surjective ψ₁ := fun e ↦ by
    obtain ⟨x₁, hx₁⟩ := Ext.contravariant_sequence_exact₃ hS N e (Ext.eq_zero_of_projective _)
      (n₀ := 0) (by omega)
    refine ⟨Ext.addEquiv₀ x₁, ?_⟩
    change hS.extClass.comp (Ext.mk₀ (Ext.addEquiv₀ x₁)) (add_zero 1) = e
    rw [Ext.mk₀_addEquiv₀_apply, hx₁]
  let ψ₂ : (S.X₁ ⟶ N) →+ (F.obj S.X₁ ⟶ F.obj N) :=
    { toFun := F.map
      map_zero' := by simp
      map_add' := fun f g ↦ by simp }
  have hψ₂_surj : Function.Surjective ψ₂ := F.map_surjective
  have hker_eq : ψ₁.ker = ψ₂.ker := by
    ext f
    simp only [AddMonoidHom.mem_ker]
    have h₁ : ψ₁ f = 0 ↔ ∃ g : S.X₂ ⟶ N, S.f ≫ g = f := by
      constructor
      · intro hf
        obtain ⟨x₂, hx₂⟩ := Ext.contravariant_sequence_exact₁ hS N (Ext.mk₀ f) (n₁ := 1) rfl hf
        refine ⟨Ext.addEquiv₀ x₂, (Ext.mk₀_bijective _ _).1 ?_⟩
        rw [← Ext.mk₀_comp_mk₀, Ext.mk₀_addEquiv₀_apply]
        exact hx₂
      · rintro ⟨g, rfl⟩
        change hS.extClass.comp (Ext.mk₀ (S.f ≫ g)) (add_zero 1) = 0
        rw [← Ext.mk₀_comp_mk₀]
        exact hS.extClass_comp_assoc (Ext.mk₀ g)
    have h₂ : ψ₂ f = 0 ↔ ∃ g : S.X₂ ⟶ N, S.f ≫ g = f := by
      constructor
      · intro hf
        change F.map f = 0 at hf
        rw [ExactStructure.projectiveStableFunctor_map_eq_zero_iff] at hf
        obtain ⟨m, i, π, _, hiπ⟩ := factorsThrough_fin_free_of_factorsThrough_projective hf
        have hExt : ∀ x : Ext.{u} M (ModuleCat.of A (Fin m → A)) 1, x = 0 :=
          fun x ↦ extLeftOrthogonalRegular_ext_projective_eq_zero hM _ x
        obtain ⟨h, hh⟩ := hS.exists_f_comp_eq_of_ext_eq_zero hExt i
        exact ⟨h ≫ π, by rw [← Category.assoc, hh, ← hiπ]⟩
      · rintro ⟨g, rfl⟩
        change F.map (S.f ≫ g) = 0
        rw [ExactStructure.projectiveStableFunctor_map_eq_zero_iff,
          ObjectProperty.factorsThrough_iff]
        exact ⟨S.X₂, (ExactStructure.abelian_isProjective_iff S.X₂).mpr hPproj, S.f, g, rfl⟩
    exact h₁.trans h₂.symm
  exact (QuotientAddGroup.quotientKerEquivOfSurjective ψ₁ hψ₁_surj).symm.trans
    ((QuotientAddGroup.quotientAddEquivOfEq hker_eq).trans
      (QuotientAddGroup.quotientKerEquivOfSurjective ψ₂ hψ₂_surj))

/-- Dimension-shifting along iterated syzygies in `ExtLeftOrthogonalRegularCat A`:
$\mathrm{Ext}^{k+1}_A(\Omega^j M, N) \simeq+ \mathrm{Ext}^{j+k+1}_A(M, N)$ for all `j, k : ℕ`
and any `A`-module `N`. -/
noncomputable def ExtLeftOrthogonalRegularCat.extSyzygyAddEquiv [IsNoetherianRing A]
    (M : ExtLeftOrthogonalRegularCat A) (N : ModuleCat.{u} A) (j k : ℕ) :
    Ext.{u} (ExtLeftOrthogonalRegularCat.syzygy A j M).obj N (k + 1) ≃+
      Ext.{u} M.obj N (j + k + 1) := by
  induction j generalizing k with
  | zero =>
    rw [ExtLeftOrthogonalRegularCat.syzygy_zero, zero_add]
  | succ j ih =>
    let R := (ExtLeftOrthogonalRegularCat.exactStructure_enoughProjectives A
      ).projectivePresentation (ExtLeftOrthogonalRegularCat.syzygy A j M)
    let S : ShortComplex (ModuleCat.{u} A) :=
      ShortComplex.mk R.i.hom R.p.hom (congrArg InducedCategory.Hom.hom R.zero)
    have hS : S.ShortExact :=
      (ExtLeftOrthogonalRegularCat.exactStructure_conflation_iff A _).mp R.conflation
    have hP : Projective S.X₂ :=
      (ExtLeftOrthogonalRegularCat.exactStructure_isProjective_iff A R.P).mp R.isProjective
    have hshift :
        Ext.{u} (ExtLeftOrthogonalRegularCat.syzygy A (j + 1) M).obj N (k + 1) ≃+
          Ext.{u} (ExtLeftOrthogonalRegularCat.syzygy A j M).obj N (k + 2) :=
      AddEquiv.ofBijective (Ext.precomp hS.extClass N (show 1 + (k + 1) = k + 2 by omega))
        (TauCeti.precomp_extClass_bijective hS N k)
    have h2 := ih (k + 1)
    rw [show j + (k + 1) + 1 = j + 1 + k + 1 by omega] at h2
    exact hshift.trans h2

/-- **Stable `Hom`–`Ext` isomorphism**: for `M ∈ 𝒞` (`ExtLeftOrthogonalRegularCat A`), any
finitely generated `N`, and any `k : ℕ`,
$\mathrm{Ext}^{k+1}_A(M, N) \simeq+ \underline{\mathrm{Hom}}_A(\Omega^{k+1} M, N)$. -/
noncomputable def ExtLeftOrthogonalRegularCat.extAddEquivStableHom [IsNoetherianRing A]
    (M : ExtLeftOrthogonalRegularCat A) (N : ModuleCat.{u} A) [Module.Finite A N] (k : ℕ) :
    Ext.{u} M.obj N (k + 1) ≃+
      ((ExactStructure.abelian (ModuleCat.{u} A)).projectiveStableFunctor.obj
          (ExtLeftOrthogonalRegularCat.syzygy A (k + 1) M).obj ⟶
        (ExactStructure.abelian (ModuleCat.{u} A)).projectiveStableFunctor.obj N) := by
  let Xk := ExtLeftOrthogonalRegularCat.syzygy A k M
  let R :=
    (ExtLeftOrthogonalRegularCat.exactStructure_enoughProjectives A).projectivePresentation Xk
  let S : ShortComplex (ModuleCat.{u} A) :=
    ShortComplex.mk R.i.hom R.p.hom (congrArg InducedCategory.Hom.hom R.zero)
  have hS : S.ShortExact :=
    (ExtLeftOrthogonalRegularCat.exactStructure_conflation_iff A _).mp R.conflation
  have hP : Projective S.X₂ :=
    (ExtLeftOrthogonalRegularCat.exactStructure_isProjective_iff A R.P).mp R.isProjective
  have hStep : Ext.{u} Xk.obj N 1 ≃+
      ((ExactStructure.abelian (ModuleCat.{u} A)).projectiveStableFunctor.obj
          (ExtLeftOrthogonalRegularCat.syzygy A (k + 1) M).obj ⟶
        (ExactStructure.abelian (ModuleCat.{u} A)).projectiveStableFunctor.obj N) :=
    extOneAddEquivStableHomOfPresentation Xk.property hS (Iso.refl _) hP
  have hShift := ExtLeftOrthogonalRegularCat.extSyzygyAddEquiv M N k 0
  rw [add_zero] at hShift
  exact hShift.symm.trans hStep

end Lemma33

/-! ### 3. Full Faithfulness and Equivalence of the Syzygy Functor `Ω` -/

section Proposition22

variable (A : Type u) [Ring A]

/-- Over a left Noetherian ring, the syzygy functor `Ω : 𝒞_underline ⥤ 𝒞_underline` is full. -/
theorem ExtLeftOrthogonalRegularCat.full_stableLoop [IsNoetherianRing A] :
    (ExtLeftOrthogonalRegularCat.stableLoop A).Full := by
  let E := ExtLeftOrthogonalRegularCat.exactStructure A
  let hE := ExtLeftOrthogonalRegularCat.exactStructure_enoughProjectives A
  refine Functor.full_of_comp_essSurj _ E.projectiveStableFunctor fun X Y fbar ↦ ?_
  let RX := hE.projectivePresentation X
  let RY := hE.projectivePresentation Y
  let gbar : E.projectiveStableFunctor.obj RX.K ⟶ E.projectiveStableFunctor.obj RY.K :=
    eqToHom (hE.stableLoop_obj_projectiveStableFunctor_obj X).symm ≫ fbar ≫
      eqToHom (hE.stableLoop_obj_projectiveStableFunctor_obj Y)
  obtain ⟨g, hg⟩ := E.projectiveStableFunctor.map_surjective gbar
  let SX : ShortComplex (ModuleCat.{u} A) :=
    ShortComplex.mk RX.i.hom RX.p.hom (congrArg InducedCategory.Hom.hom RX.zero)
  have hSX : SX.ShortExact := (exactStructure_conflation_iff A _).mp RX.conflation
  have hPYproj : Projective RY.P.obj := (exactStructure_isProjective_iff A RY.P).mp RY.isProjective
  have hPYfin : Module.Finite A RY.P.obj := RY.P.property.1
  have hExt : ∀ e : Ext.{u} X.obj RY.P.obj 1, e = 0 :=
    fun e ↦ extLeftOrthogonalRegular_ext_projective_eq_zero X.property RY.P.obj e
  obtain ⟨a₀, ha₀⟩ := hSX.exists_f_comp_eq_of_ext_eq_zero hExt (g.hom ≫ RY.i.hom)
  let a : RX.P ⟶ RY.P := ObjectProperty.homMk a₀
  have ha : RX.i ≫ a = g ≫ RY.i := ObjectProperty.hom_ext _ ha₀
  have hkcX := E.isKernelCokernelPair _ RX.conflation
  have hzero : RX.i ≫ a ≫ RY.p = 0 := by
    rw [← Category.assoc, ha, Category.assoc, RY.zero, comp_zero]
  let f : X ⟶ Y := hkcX.desc (a ≫ RY.p) hzero
  have hf : a ≫ RY.p = RX.p ≫ f := (hkcX.g_desc (a ≫ RY.p) hzero).symm
  refine ⟨E.projectiveStableFunctor.map f, ?_⟩
  rw [ExactStructure.EnoughProjectives.stableLoop_map_projectiveStableFunctor_map]
  have heq := hE.projectiveStableFunctor_map_loopMap_eq f a g hf ha.symm
  rw [heq, hg]
  simp [gbar]

/-- Over a left Noetherian ring, the syzygy functor `Ω : 𝒞_underline ⥤ 𝒞_underline` is
faithful. -/
theorem ExtLeftOrthogonalRegularCat.faithful_stableLoop [IsNoetherianRing A] :
    (ExtLeftOrthogonalRegularCat.stableLoop A).Faithful := by
  let E := ExtLeftOrthogonalRegularCat.exactStructure A
  let hE := ExtLeftOrthogonalRegularCat.exactStructure_enoughProjectives A
  refine Functor.faithful_of_comp_essSurj _ E.projectiveStableFunctor fun X Y f g hfg ↦ ?_
  obtain ⟨f₀, rfl⟩ := E.projectiveStableFunctor.map_surjective f
  obtain ⟨g₀, rfl⟩ := E.projectiveStableFunctor.map_surjective g
  rw [← sub_eq_zero] at hfg ⊢
  rw [← Functor.map_sub, ← Functor.map_sub] at hfg
  rw [← Functor.map_sub]
  set d := f₀ - g₀
  have hd : hE.stableLoop.map (E.projectiveStableFunctor.map d) = 0 := hfg
  rw [ExactStructure.EnoughProjectives.stableLoop_map_projectiveStableFunctor_map] at hd
  have hzeroMap : E.projectiveStableFunctor.map (hE.loopMap d) = 0 := by
    have h1 := congrArg (fun φ ↦ eqToHom (hE.stableLoop_obj_projectiveStableFunctor_obj X).symm ≫
      φ ≫ eqToHom (hE.stableLoop_obj_projectiveStableFunctor_obj Y)) hd
    simpa only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
      eqToHom_trans, Category.comp_id, comp_zero, zero_comp] using h1
  rw [ExactStructure.projectiveStableFunctor_map_eq_zero_iff,
    ObjectProperty.factorsThrough_iff] at hzeroMap
  obtain ⟨Q, hQ, u, v, huv⟩ := hzeroMap
  let RX := hE.projectivePresentation X
  let RY := hE.projectivePresentation Y
  let SX : ShortComplex (ModuleCat.{u} A) :=
    ShortComplex.mk RX.i.hom RX.p.hom (congrArg InducedCategory.Hom.hom RX.zero)
  have hSX : SX.ShortExact := (exactStructure_conflation_iff A _).mp RX.conflation
  have hQproj : Projective Q.obj := (exactStructure_isProjective_iff A Q).mp hQ
  have hQfin : Module.Finite A Q.obj := Q.property.1
  have hExt : ∀ e : Ext.{u} X.obj Q.obj 1, e = 0 :=
    fun e ↦ extLeftOrthogonalRegular_ext_projective_eq_zero X.property Q.obj e
  obtain ⟨h₀, hh₀⟩ := hSX.exists_f_comp_eq_of_ext_eq_zero hExt u.hom
  let h : RX.P ⟶ Q := ObjectProperty.homMk h₀
  have hh : RX.i ≫ h = u := ObjectProperty.hom_ext _ hh₀
  have hkcX := E.isKernelCokernelPair _ RX.conflation
  have hdiff0 : RX.i ≫ (hE.loopMiddleMap d - h ≫ v ≫ RY.i) = 0 := by
    rw [Preadditive.comp_sub, ← hE.loopMap_comp_loopInflation d, huv]
    change (u ≫ v) ≫ RY.i - RX.i ≫ h ≫ v ≫ RY.i = 0
    rw [Category.assoc, ← Category.assoc RX.i h, hh, sub_self]
  let k : X ⟶ RY.P := hkcX.desc _ hdiff0
  have hk : RX.p ≫ k = hE.loopMiddleMap d - h ≫ v ≫ RY.i := hkcX.g_desc _ hdiff0
  have hd_fact : d = k ≫ RY.p := by
    have := hkcX.epi_g
    apply (cancel_epi RX.p).mp
    rw [← Category.assoc, hk, Preadditive.sub_comp, hE.loopMiddleMap_comp_loopDeflation,
      Category.assoc, Category.assoc, RY.zero, comp_zero, comp_zero, sub_zero]
  rw [ExactStructure.projectiveStableFunctor_map_eq_zero_iff,
    ObjectProperty.factorsThrough_iff]
  exact ⟨RY.P, RY.isProjective, k, RY.p, hd_fact⟩

/-- Over any ring `A`, the syzygy functor `Ω : 𝒟_underline ⥤ 𝒟_underline` on the stable category
of finitely generated Gorenstein projective modules is an equivalence. -/
noncomputable scoped instance GorensteinProjectiveModuleCat.isEquivalence_stableLoop :
    (TauCeti.GorensteinProjectiveModuleCat.exactStructure_isFrobenius.{u} (A := A)
      ).enoughProjectives.stableLoop.IsEquivalence :=
  ExactStructure.IsFrobenius.isEquivalence_stableLoop
    (TauCeti.GorensteinProjectiveModuleCat.exactStructure_isFrobenius.{u} (A := A))

end Proposition22

/-! ### 4. Schanuel Transfer and Self-Orthogonality of Syzygies and Transposes -/

section Proposition34

variable {A : Type u} [Ring A]

private noncomputable def shortExactX₁EquivKer {T : ShortComplex (ModuleCat.{u} A)}
    (hT : T.ShortExact) : T.X₁ ≃ₗ[A] LinearMap.ker T.g.hom :=
  LinearEquiv.ofBijective
    (T.f.hom.codRestrict (LinearMap.ker T.g.hom) fun x ↦ by
      rw [LinearMap.mem_ker]
      exact T.moduleCat_zero_apply x)
    ⟨fun _ _ hxy ↦ hT.moduleCat_injective_f (congrArg Subtype.val hxy),
     fun ⟨y, hy⟩ ↦ by
       obtain ⟨x, hx⟩ :=
         (((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact T).mp hT.exact) y).mp
           (LinearMap.mem_ker.mp hy)
       exact ⟨x, Subtype.ext hx⟩⟩

/-- Over a left and right Noetherian ring, if `0 → X₁ → X₂ → X₃ → 0` is short exact with `X₂`
finitely generated projective and `X₃` Gorenstein projective, then `X₁` is Gorenstein projective. -/
theorem IsGorensteinProjective.of_shortExact_of_projective [IsNoetherianRing A]
    [IsNoetherianRing Aᵐᵒᵖ] {S : ShortComplex (ModuleCat.{u} A)} (hS : S.ShortExact)
    (hX₂fin : Module.Finite A S.X₂) (hX₂proj : Projective S.X₂)
    (hX₃ : IsGorensteinProjective A S.X₃) :
    IsGorensteinProjective A S.X₁ := by
  obtain ⟨S₀, hS₀, ⟨e⟩, _hPfin, hPproj, hK₀⟩ := hX₃.exists_projectivePresentation
  let S₀' : ShortComplex (ModuleCat.{u} A) :=
    ShortComplex.mk S₀.f (S₀.g ≫ e.hom) (by rw [← Category.assoc, S₀.zero, zero_comp])
  have hS₀' : S₀'.ShortExact :=
    ShortComplex.shortExact_of_iso (S₁ := S₀) (S₂ := S₀')
      (ShortComplex.isoMk (Iso.refl _) (Iso.refl _) e (by simp [S₀']) (by simp [S₀'])) hS₀
  let a : S₀'.X₂ →ₗ[A] S.X₃ := S₀'.g.hom
  let b : S.X₂ →ₗ[A] S.X₃ := S.g.hom
  have ha : Function.Surjective a := hS₀'.moduleCat_surjective_g
  have hb : Function.Surjective b := hS.moduleCat_surjective_g
  have : Module.Projective A S₀'.X₂ := ModuleCat.projective_of_module_projective S₀'.X₂
  have : Module.Projective A S.X₂ := ModuleCat.projective_of_module_projective S.X₂
  obtain ⟨φ, hφ⟩ := exists_linearEquiv_comp_fst_eq_comp_snd_comp
    (a := a) (b := b) (by rw [LinearMap.range_eq_top.mpr ha, LinearMap.range_eq_top.mpr hb])
  let kerAEq : LinearMap.ker (a ∘ₗ LinearMap.fst A S₀'.X₂ S.X₂) ≃ₗ[A] (S₀'.X₁ × S.X₂) :=
    { toFun := fun ⟨⟨x, y⟩, hxy⟩ ↦
        ((shortExactX₁EquivKer hS₀').symm
          ⟨x, by simpa [LinearMap.mem_ker] using hxy⟩, y)
      invFun := fun ⟨u, y⟩ ↦
        ⟨⟨((shortExactX₁EquivKer hS₀') u).1, y⟩, by
          simp [LinearMap.mem_ker]⟩
      left_inv := fun ⟨⟨x, y⟩, hxy⟩ ↦ by
        refine Subtype.ext (Prod.ext ?_ rfl)
        exact congrArg Subtype.val ((shortExactX₁EquivKer hS₀').apply_symm_apply _)
      right_inv := fun ⟨u, y⟩ ↦
        Prod.ext ((shortExactX₁EquivKer hS₀').symm_apply_apply u) rfl
      map_add' := fun ⟨⟨x₁, y₁⟩, h₁⟩ ⟨⟨x₂, y₂⟩, h₂⟩ ↦ by
        simp only [Prod.mk_add_mk, ← map_add]
        rfl
      map_smul' := fun r ⟨⟨x, y⟩, hxy⟩ ↦ by
        simp only [RingHom.id_apply, Prod.smul_mk, ← map_smul]
        rfl }
  let kerBEq : LinearMap.ker (b ∘ₗ LinearMap.snd A S₀'.X₂ S.X₂) ≃ₗ[A] (S₀'.X₂ × S.X₁) :=
    { toFun := fun ⟨⟨x, y⟩, hxy⟩ ↦
        (x, (shortExactX₁EquivKer hS).symm ⟨y, by simpa [LinearMap.mem_ker] using hxy⟩)
      invFun := fun ⟨x, v⟩ ↦
        ⟨⟨x, ((shortExactX₁EquivKer hS) v).1⟩, by
          simp [LinearMap.mem_ker]⟩
      left_inv := fun ⟨⟨x, y⟩, hxy⟩ ↦ by
        refine Subtype.ext (Prod.ext rfl ?_)
        exact congrArg Subtype.val ((shortExactX₁EquivKer hS).apply_symm_apply _)
      right_inv := fun ⟨x, v⟩ ↦
        Prod.ext rfl ((shortExactX₁EquivKer hS).symm_apply_apply v)
      map_add' := fun ⟨⟨x₁, y₁⟩, h₁⟩ ⟨⟨x₂, y₂⟩, h₂⟩ ↦ by
        simp only [Prod.mk_add_mk, ← map_add]
        rfl
      map_smul' := fun r ⟨⟨x, y⟩, hxy⟩ ↦ by
        simp only [RingHom.id_apply, Prod.smul_mk, ← map_smul]
        rfl }
  have hkerEq :
      (LinearMap.ker (a ∘ₗ LinearMap.fst A S₀'.X₂ S.X₂)).map φ.toLinearMap =
        LinearMap.ker (b ∘ₗ LinearMap.snd A S₀'.X₂ S.X₂) := by
    ext z
    simp only [Submodule.mem_map, LinearEquiv.coe_coe, LinearMap.mem_ker, LinearMap.comp_apply]
    constructor
    · rintro ⟨w, hw, rfl⟩
      have hfw := LinearMap.congr_fun hφ w
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at hfw
      exact hfw.symm.trans hw
    · intro hz
      refine ⟨φ.symm z, ?_, φ.apply_symm_apply z⟩
      have hfw := LinearMap.congr_fun hφ (φ.symm z)
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, φ.apply_symm_apply] at hfw
      exact hfw.trans hz
  let eqKer : (S₀'.X₁ × S.X₂) ≃ₗ[A] (S₀'.X₂ × S.X₁) :=
    kerAEq.symm.trans ((φ.ofSubmodules _ _ hkerEq).trans kerBEq)
  let r : Retract S.X₁ (S₀'.X₁ ⊞ S.X₂) :=
    { i := ModuleCat.ofHom (eqKer.symm.toLinearMap ∘ₗ LinearMap.inr A S₀'.X₂ S.X₁) ≫
        (ModuleCat.biprodIsoProd S₀'.X₁ S.X₂).inv
      r := (ModuleCat.biprodIsoProd S₀'.X₁ S.X₂).hom ≫
        ModuleCat.ofHom (LinearMap.snd A S₀'.X₂ S.X₁ ∘ₗ eqKer.toLinearMap)
      retract := by
        ext x
        simp }
  have hGPsum : IsGorensteinProjective A (S₀'.X₁ ⊞ S.X₂) :=
    hK₀.biprod (isGorensteinProjective_of_projective S.X₂)
  exact (IsGorensteinProjective A).prop_of_retract r hGPsum

/-- Over any ring, if `M ∈ 𝒞` and `0 → K → P → M → 0` is short exact with `P` finitely generated
projective, then $\mathrm{Ext}^{k+1}_A(K, K) \simeq+ \mathrm{Ext}^{k+1}_A(M, M)$ for every
`k : ℕ`. -/
noncomputable def extLeftOrthogonalRegular.extSelfAddEquivOfPresentation
    {M : ModuleCat.{u} A} (hM : extLeftOrthogonalRegular A M)
    {S₀ : ShortComplex (ModuleCat.{u} A)} (hS₀ : S₀.ShortExact) (eM : S₀.X₃ ≅ M)
    (hPfin : Module.Finite A S₀.X₂) (hPproj : Projective S₀.X₂) (k : ℕ) :
    Ext.{u} S₀.X₁ S₀.X₁ (k + 1) ≃+ Ext.{u} M M (k + 1) := by
  let S : ShortComplex (ModuleCat.{u} A) :=
    ShortComplex.mk S₀.f (S₀.g ≫ eM.hom) (by rw [← Category.assoc, S₀.zero, zero_comp])
  have hS : S.ShortExact :=
    ShortComplex.shortExact_of_iso (S₁ := S₀) (S₂ := S)
      (ShortComplex.isoMk (Iso.refl _) (Iso.refl _) eM (by simp [S]) (by simp [S])) hS₀
  let eLeft : Ext.{u} S.X₁ S.X₁ (k + 1) ≃+ Ext.{u} M S.X₁ (k + 2) :=
    AddEquiv.ofBijective (Ext.precomp hS.extClass S.X₁ (show 1 + (k + 1) = k + 2 by omega))
      (TauCeti.precomp_extClass_bijective hS S.X₁ k)
  have hsub1 : Subsingleton (Ext.{u} M S.X₂ (k + 1)) :=
    ⟨fun a b ↦ by
      rw [extLeftOrthogonalRegular_ext_projective_eq_zero hM S.X₂ a,
        extLeftOrthogonalRegular_ext_projective_eq_zero hM S.X₂ b]⟩
  have hsub2 : Subsingleton (Ext.{u} M S.X₂ (k + 2)) :=
    ⟨fun a b ↦ by
      rw [extLeftOrthogonalRegular_ext_projective_eq_zero hM S.X₂ a,
        extLeftOrthogonalRegular_ext_projective_eq_zero hM S.X₂ b]⟩
  let eRight : Ext.{u} M M (k + 1) ≃+ Ext.{u} M S.X₁ (k + 2) :=
    AddEquiv.ofBijective (hS.extClass.postcomp M rfl)
      (hS.extClass_postcomp_bijective M rfl hsub1 hsub2)
  exact eLeft.trans eRight.symm

/-- Over any ring, self-orthogonality passes back and forth along a finite projective presentation
of a module in `𝒞`. -/
theorem extLeftOrthogonalRegular.isSelfOrthogonal_X₁_iff
    {M : ModuleCat.{u} A} (hM : extLeftOrthogonalRegular A M)
    {S₀ : ShortComplex (ModuleCat.{u} A)} (hS₀ : S₀.ShortExact) (eM : S₀.X₃ ≅ M)
    (hPfin : Module.Finite A S₀.X₂) (hPproj : Projective S₀.X₂) :
    IsSelfOrthogonal S₀.X₁ ↔ IsSelfOrthogonal M := by
  rw [isSelfOrthogonal_iff.{u}, isSelfOrthogonal_iff.{u}]
  refine forall_congr' fun k ↦ ?_
  let e := extLeftOrthogonalRegular.extSelfAddEquivOfPresentation hM hS₀ eM hPfin hPproj k
  constructor
  · intro h y
    obtain ⟨x, rfl⟩ := e.surjective y
    rw [h x, map_zero]
  · intro h x
    exact e.injective ((h (e x)).trans (map_zero e).symm)

/-- Over a left Noetherian ring, every syzygy $\Omega^i M$ of a self-orthogonal module `M ∈ 𝒞`
is again self-orthogonal. -/
theorem ExtLeftOrthogonalRegularCat.isSelfOrthogonal_syzygy [IsNoetherianRing A]
    (M : ExtLeftOrthogonalRegularCat A) (hM : IsSelfOrthogonal M.obj) (i : ℕ) :
    IsSelfOrthogonal (ExtLeftOrthogonalRegularCat.syzygy A i M).obj := by
  induction i with
  | zero => exact hM
  | succ i ih =>
    let R := (ExtLeftOrthogonalRegularCat.exactStructure_enoughProjectives A
      ).projectivePresentation (ExtLeftOrthogonalRegularCat.syzygy A i M)
    let S : ShortComplex (ModuleCat.{u} A) :=
      ShortComplex.mk R.i.hom R.p.hom (congrArg InducedCategory.Hom.hom R.zero)
    have hS : S.ShortExact :=
      (ExtLeftOrthogonalRegularCat.exactStructure_conflation_iff A _).mp R.conflation
    have hP : Projective S.X₂ :=
      (ExtLeftOrthogonalRegularCat.exactStructure_isProjective_iff A R.P).mp R.isProjective
    exact (extLeftOrthogonalRegular.isSelfOrthogonal_X₁_iff
      (ExtLeftOrthogonalRegularCat.syzygy A i M).property hS (Iso.refl _) R.P.property.1
      hP).mpr ih

/-- Over a left and right Noetherian ring, for any finite projective presentation `P` of a
self-orthogonal finitely generated Gorenstein projective module `M`, the Auslander–Bridger transpose
`AuslanderReitenTranspose P.p` is Gorenstein projective and self-orthogonal over `Aᵐᵒᵖ`. -/
theorem IsGorensteinProjective.isSelfOrthogonal_auslanderReitenTranspose [IsNoetherianRing A]
    [IsNoetherianRing Aᵐᵒᵖ] {M : ModuleCat.{u} A} (hM : IsGorensteinProjective A M)
    (hself : IsSelfOrthogonal M) (P : FiniteProjectivePresentation M) :
    IsGorensteinProjective Aᵐᵒᵖ (ModuleCat.of Aᵐᵒᵖ (AuslanderReitenTranspose P.p)) ∧
      IsSelfOrthogonal (ModuleCat.of Aᵐᵒᵖ (AuslanderReitenTranspose P.p)) := by
  let K₁ := ModuleCat.of A (LinearMap.ker P.π)
  let S₁ := P.π.shortComplexKer
  have hS₁ : S₁.ShortExact := P.π.shortExact_shortComplexKer P.surjective
  have hP₀proj : Projective P.P₀ := ModuleCat.projective_of_categoryTheory_projective P.P₀
  have hK₁ : IsGorensteinProjective A K₁ :=
    IsGorensteinProjective.of_shortExact_of_projective hS₁ P.finite₀ hP₀proj hM
  have hK₁self : IsSelfOrthogonal K₁ :=
    (extLeftOrthogonalRegular.isSelfOrthogonal_X₁_iff
      (IsGorensteinProjective.extLeftOrthogonalRegular hM) hS₁
      (Iso.refl _) P.finite₀ hP₀proj).mpr hself
  let p' : P.P₁ →ₗ[A] K₁ :=
    P.p.codRestrict (LinearMap.ker P.π) fun x ↦
      LinearMap.mem_ker.mpr (P.exact.apply_apply_eq_zero x)
  have hp' : Function.Surjective p' := by
    rintro ⟨y, hy⟩
    obtain ⟨x, rfl⟩ := (P.exact y).mp (LinearMap.mem_ker.mp hy)
    exact ⟨x, rfl⟩
  let K₂ := ModuleCat.of A (LinearMap.ker p')
  let S₂ := p'.shortComplexKer
  have hS₂ : S₂.ShortExact := p'.shortExact_shortComplexKer hp'
  have hP₁proj : Projective P.P₁ := ModuleCat.projective_of_categoryTheory_projective P.P₁
  have hK₂ : IsGorensteinProjective A K₂ :=
    IsGorensteinProjective.of_shortExact_of_projective hS₂ P.finite₁ hP₁proj hK₁
  have hK₂self : IsSelfOrthogonal K₂ :=
    (extLeftOrthogonalRegular.isSelfOrthogonal_X₁_iff
      (IsGorensteinProjective.extLeftOrthogonalRegular hK₁) hS₂
      (Iso.refl _) P.finite₁ hP₁proj).mpr hK₁self
  have hext₁ : Function.Surjective (S₁.f.hom.lcomp Aᵐᵒᵖ A) := fun φ ↦ by
    obtain ⟨g, hg⟩ := hM.exists_extend hS₁ (ModuleCat.of A A) (ModuleCat.ofHom φ)
    exact ⟨g.hom, congrArg ModuleCat.Hom.hom hg⟩
  have hext₂ : Function.Surjective (S₂.f.hom.lcomp Aᵐᵒᵖ A) := fun φ ↦ by
    obtain ⟨g, hg⟩ := hK₁.exists_extend hS₂ (ModuleCat.of A A) (ModuleCat.ofHom φ)
    exact ⟨g.hom, congrArg ModuleCat.Hom.hom hg⟩
  have hS₂dual : S₂.moduleCatOpDual.ShortExact := hS₂.moduleCatOpDual hext₂
  have hrange : LinearMap.range (P.p.lcomp Aᵐᵒᵖ A) = LinearMap.ker (S₂.f.hom.lcomp Aᵐᵒᵖ A) := by
    have hcompL : P.p.lcomp Aᵐᵒᵖ A = p'.lcomp Aᵐᵒᵖ A ∘ₗ S₁.f.hom.lcomp Aᵐᵒᵖ A := by
      ext φ x
      rfl
    have hkerDual :=
      ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
        hS₂dual.exact).linearMap_ker_eq
    change LinearMap.ker (S₂.f.hom.lcomp Aᵐᵒᵖ A) = LinearMap.range (p'.lcomp Aᵐᵒᵖ A) at hkerDual
    rw [hkerDual, hcompL, LinearMap.range_comp, LinearMap.range_eq_top.mpr hext₁,
      Submodule.map_top]
  let eqTr : AuslanderReitenTranspose P.p ≃ₗ[Aᵐᵒᵖ] Module.Dual A K₂ :=
    (AuslanderReitenTranspose.quotientEquiv P.p (LinearMap.ker (S₂.f.hom.lcomp Aᵐᵒᵖ A))
      (LinearEquiv.refl Aᵐᵒᵖ (Module.Dual A P.P₁)) (by simpa using hrange)).trans
      (LinearMap.quotKerEquivOfSurjective (S₂.f.hom.lcomp Aᵐᵒᵖ A) hext₂)
  refine ⟨(IsGorensteinProjective Aᵐᵒᵖ).prop_of_iso eqTr.symm.toModuleIso
    (IsGorensteinProjective.opDual hK₂), ?_⟩
  exact (isSelfOrthogonal_iff_of_iso eqTr.symm.toModuleIso).mp
    ((IsGorensteinProjective.isSelfOrthogonal_opDual_iff hK₂).mp hK₂self)

end Proposition34

/-! ### 5. Projectivity From Finitely Many Self-Orthogonal Indecomposables -/

section Proposition35

private lemma isLocalRing_of_surjective_ringHom {R S : Type*} [Ring R] [Ring S] [IsLocalRing R]
    [Nontrivial S] (f : R →+* S) (hf : Function.Surjective f) : IsLocalRing S := by
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a ↦ ?_
  obtain ⟨x, rfl⟩ := hf a
  rcases IsLocalRing.isUnit_or_isUnit_one_sub_self x with hx | hx
  · exact Or.inl (hx.map f)
  · refine Or.inr ?_
    rw [← map_one f, ← map_sub]
    exact hx.map f

private lemma idempotent_eq_zero_or_id_of_isLocalRing_end {C : Type*} [Category* C]
    [Preadditive C] {X : C} [IsLocalRing (End X)] {e : X ⟶ X} (he : e ≫ e = e) :
    e = 0 ∨ e = 𝟙 X := by
  have hidem : IsIdempotentElem (End.of e) := End.ext he
  rcases IsIdempotentElem.eq_zero_or_eq_one_of_isLocalRing hidem with h0 | h1
  · exact Or.inl (congrArg End.asHom h0)
  · exact Or.inr (congrArg End.asHom h1)

private theorem isLocalRing_projectiveStable_end {A : Type u} [Ring A] [IsArtinianRing A]
    {M : ModuleCat.{u} A} [Module.Finite A M] (hMind : Indecomposable M)
    (hMnproj : ¬ Projective M) :
    IsLocalRing
      (End ((ExactStructure.abelian (ModuleCat.{u} A)).projectiveStableFunctor.obj M)) := by
  let F := (ExactStructure.abelian (ModuleCat.{u} A)).projectiveStableFunctor
  have hMfl : IsFiniteLength A M :=
    isFiniteLength_iff_isNoetherian_isArtinian.mpr ⟨inferInstance, inferInstance⟩
  have hlocM : IsLocalRing (End M) := (indecomposable_iff_isLocalRing_end M hMfl).mp hMind
  have hF0 : ¬ IsZero (F.obj M) := by
    rw [ExactStructure.isZero_projectiveStableFunctor_obj_iff,
      ExactStructure.abelian_isProjective_iff]
    exact hMnproj
  have hnt : Nontrivial (End (F.obj M)) :=
    nontrivial_of_ne 1 0 fun h ↦ hF0 ((IsZero.iff_id_eq_zero _).mpr (congrArg End.asHom h))
  let mapRing : End M →+* End (F.obj M) :=
    { __ := F.mapEnd M
      map_zero' := End.ext (by simp)
      map_add' := fun a b ↦ End.ext (by simp) }
  have hsurj : Function.Surjective mapRing := fun e ↦ by
    obtain ⟨g, hg⟩ := F.map_surjective e.asHom
    exact ⟨End.of g, End.ext hg⟩
  exact @isLocalRing_of_surjective_ringHom _ _ _ _ hlocM hnt mapRing hsurj

private theorem moduleFinite_X₁_of_shortExact {A : Type u} [Ring A] [IsNoetherianRing A]
    {S : ShortComplex (ModuleCat.{u} A)} (hS : S.ShortExact) (hX₂ : Module.Finite A S.X₂) :
    Module.Finite A S.X₁ := by
  have : IsNoetherian A S.X₂ := inferInstance
  exact Module.Finite.equiv
    (LinearEquiv.ofInjective S.f.hom hS.moduleCat_injective_f).symm

private theorem isZero_retract_projective_of_isEssentialEpi {A : Type u} [Ring A]
    [IsNoetherianRing A] {M : ModuleCat.{u} A} (hM : extLeftOrthogonalRegular A M)
    {S : ShortComplex (ModuleCat.{u} A)} (hS : S.ShortExact) (hPfin : Module.Finite A S.X₂)
    (hcov : IsEssentialEpi S.g) (eM : S.X₃ ≅ M)
    {Q : ModuleCat.{u} A} (r : Retract Q S.X₁) (hQproj : Projective Q) :
    IsZero Q := by
  have hS1fin : Module.Finite A S.X₁ := moduleFinite_X₁_of_shortExact hS hPfin
  have hQfin : Module.Finite A Q :=
    Module.Finite.of_surjective r.r.hom fun x ↦
      ⟨r.i.hom x, LinearMap.congr_fun (congrArg ModuleCat.Hom.hom r.retract) x⟩
  have hExt : ∀ e : Ext.{u} S.X₃ Q 1, e = 0 := fun e ↦
    ext_eq_zero_of_iso eM (fun e' ↦ extLeftOrthogonalRegular_ext_projective_eq_zero hM Q e') e
  obtain ⟨h, hh⟩ := hS.exists_f_comp_eq_of_ext_eq_zero hExt r.r
  let g : S.X₂ ⟶ S.X₂ := 𝟙 S.X₂ - h ≫ r.i ≫ S.f
  have hg_comp : g ≫ S.g = S.g := by
    rw [Preadditive.sub_comp, Category.id_comp, Category.assoc, Category.assoc, S.zero,
      comp_zero, comp_zero, sub_zero]
  have hEpiG : Epi g :=
    hcov.epi_of_epi_comp g (by rw [hg_comp]; exact hcov.epi)
  have hg_h : g ≫ h = 0 := by
    rw [Preadditive.sub_comp, Category.id_comp, Category.assoc, Category.assoc, hh,
      r.retract, Category.comp_id, sub_self]
  have hh0 : h = 0 := (cancel_epi g).mp (hg_h.trans (comp_zero).symm)
  have hr0 : r.r = 0 := by rw [← hh, hh0, comp_zero]
  exact (IsZero.iff_id_eq_zero Q).mpr (by rw [← r.retract, hr0, comp_zero])

private theorem indecomposable_ker_of_projectiveCover {A : Type u} [Ring A] [IsArtinianRing A]
    {M : ModuleCat.{u} A} (hM : extLeftOrthogonalRegular A M) (hMind : Indecomposable M)
    (hMnproj : ¬ Projective M) {S : ShortComplex (ModuleCat.{u} A)} (hS : S.ShortExact)
    (hPfin : Module.Finite A S.X₂) (hPproj : Projective S.X₂) (hcov : IsEssentialEpi S.g)
    (eM : S.X₃ ≅ M) :
    extLeftOrthogonalRegular A S.X₁ ∧ Indecomposable S.X₁ ∧ ¬ Projective S.X₁ := by
  have hS1fin : Module.Finite A S.X₁ := moduleFinite_X₁_of_shortExact hS hPfin
  have hK : extLeftOrthogonalRegular A S.X₁ := ⟨hS1fin, fun k e ↦
    hS.ext_X₁_eq_zero_of_ext_X₃_eq_zero (ext_eq_zero_of_iso eM (hM.2 (k + 1))) e⟩
  let E := ExtLeftOrthogonalRegularCat.exactStructure A
  let hE := ExtLeftOrthogonalRegularCat.exactStructure_enoughProjectives A
  let F := (ExactStructure.abelian (ModuleCat.{u} A)).projectiveStableFunctor
  let incl := ExtLeftOrthogonalRegularCat.stableIncl A
  have : (ExtLeftOrthogonalRegularCat.stableLoop A).Full :=
    ExtLeftOrthogonalRegularCat.full_stableLoop A
  have : (ExtLeftOrthogonalRegularCat.stableLoop A).Faithful :=
    ExtLeftOrthogonalRegularCat.faithful_stableLoop A
  let M' : ExtLeftOrthogonalRegularCat A := ⟨M, hM⟩
  let K' : ExtLeftOrthogonalRegularCat A := ⟨S.X₁, hK⟩
  let P' : ExtLeftOrthogonalRegularCat A := ⟨S.X₂, extLeftOrthogonalRegular_of_projective S.X₂⟩
  let R : E.ProjectivePresentation M' :=
    { K := K'
      P := P'
      i := ObjectProperty.homMk S.f
      p := ObjectProperty.homMk (S.g ≫ eM.hom)
      zero := ObjectProperty.hom_ext _ (by simp [S.zero_assoc])
      conflation := by
        rw [ExtLeftOrthogonalRegularCat.exactStructure_conflation_iff]
        exact ShortComplex.shortExact_of_iso (S₁ := S)
          (ShortComplex.isoMk (Iso.refl _) (Iso.refl _) eM (by simp) (by simp)) hS
      isProjective :=
        (ExtLeftOrthogonalRegularCat.exactStructure_isProjective_iff A P').mpr hPproj }
  have hcomp : E.projectiveStableFunctor ⋙ incl = (extLeftOrthogonalRegular.{u} A).ι ⋙ F :=
    MorphismIdeal.quotientFunctor_comp_map _ _ _ _
  let iso₀ : incl.obj (E.projectiveStableFunctor.obj K') ≅ F.obj S.X₁ :=
    eqToIso (Functor.congr_obj hcomp K')
  let iso₁ : incl.obj (E.projectiveStableFunctor.obj M') ≅ F.obj M :=
    eqToIso (Functor.congr_obj hcomp M')
  let iso : incl.obj ((ExtLeftOrthogonalRegularCat.stableLoop A).obj
      (E.projectiveStableFunctor.obj M')) ≅ F.obj S.X₁ :=
    incl.mapIso (hE.stableLoopObjIso R) ≪≫ iso₀
  have : Module.Finite A M := hM.1
  have : IsLocalRing (End (F.obj M)) := isLocalRing_projectiveStable_end hMind hMnproj
  have hFK0 : ¬ IsZero (F.obj S.X₁) := fun h0 ↦ by
    have h0L : IsZero (incl.obj ((ExtLeftOrthogonalRegularCat.stableLoop A).obj
        (E.projectiveStableFunctor.obj M'))) :=
      h0.of_iso iso
    have hidL : (ExtLeftOrthogonalRegularCat.stableLoop A).map
        (𝟙 (E.projectiveStableFunctor.obj M')) =
        (ExtLeftOrthogonalRegularCat.stableLoop A).map 0 := by
      rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_zero]
      exact incl.map_injective (by
        rw [incl.map_zero]
        exact h0L.eq_of_src _ _)
    have hidM' : 𝟙 (E.projectiveStableFunctor.obj M') = 0 :=
      (ExtLeftOrthogonalRegularCat.stableLoop A).map_injective hidL
    have hidM : 𝟙 (F.obj M) = 0 := by
      rw [← iso₁.inv_hom_id, ← Category.id_comp iso₁.hom, ← incl.map_id, hidM', incl.map_zero,
        zero_comp, comp_zero]
    exact hMnproj ((ExactStructure.abelian_isProjective_iff M).mp
      ((ExactStructure.isZero_projectiveStableFunctor_obj_iff _ M).mp
        ((IsZero.iff_id_eq_zero _).mpr hidM)))
  have hFKid : ∀ e : F.obj S.X₁ ⟶ F.obj S.X₁, e ≫ e = e → e = 0 ∨ e = 𝟙 (F.obj S.X₁) := by
    intro e he
    let e₁ := iso.hom ≫ e ≫ iso.inv
    have he₁ : e₁ ≫ e₁ = e₁ := by simp [e₁, reassoc_of% he]
    let e₂ := incl.preimage e₁
    have he₂ : e₂ ≫ e₂ = e₂ := incl.map_injective (by simp [e₂, he₁])
    let e₃ := (ExtLeftOrthogonalRegularCat.stableLoop A).preimage e₂
    have he₃ : e₃ ≫ e₃ = e₃ :=
      (ExtLeftOrthogonalRegularCat.stableLoop A).map_injective (by simp [e₃, he₂])
    let e₄ : F.obj M ⟶ F.obj M := iso₁.inv ≫ incl.map e₃ ≫ iso₁.hom
    have he₄ : e₄ ≫ e₄ = e₄ := by
      calc
        e₄ ≫ e₄ = iso₁.inv ≫ (incl.map e₃ ≫ (iso₁.hom ≫ iso₁.inv)) ≫ incl.map e₃ ≫ iso₁.hom := by
          simp only [e₄, Category.assoc]
        _ = iso₁.inv ≫ incl.map (e₃ ≫ e₃) ≫ iso₁.hom := by
          simp only [Iso.hom_inv_id, Category.comp_id]
          rw [← Category.assoc (incl.map e₃), ← incl.map_comp]
        _ = e₄ := by rw [he₃]
    rcases idempotent_eq_zero_or_id_of_isLocalRing_end he₄ with h0 | h1
    · have he₃0 : e₃ = 0 := by
        apply incl.map_injective
        rw [incl.map_zero]
        have := congrArg (fun φ ↦ iso₁.hom ≫ φ ≫ iso₁.inv) h0
        simpa [e₄] using this
      have he₂0 : e₂ = 0 := by
        rw [← (ExtLeftOrthogonalRegularCat.stableLoop A).map_preimage e₂]
        change (ExtLeftOrthogonalRegularCat.stableLoop A).map e₃ = 0
        rw [he₃0, CategoryTheory.Functor.map_zero]
      have he₁0 : e₁ = 0 := by
        rw [← incl.map_preimage e₁]
        change incl.map e₂ = 0
        rw [he₂0, incl.map_zero]
      exact Or.inl (by
        have := congrArg (fun φ ↦ iso.inv ≫ φ ≫ iso.hom) he₁0
        simpa [e₁] using this)
    · have he₃1 : e₃ = 𝟙 _ := by
        apply incl.map_injective
        rw [incl.map_id]
        have := congrArg (fun φ ↦ iso₁.hom ≫ φ ≫ iso₁.inv) h1
        simpa [e₄] using this
      have he₂1 : e₂ = 𝟙 _ := by
        rw [← (ExtLeftOrthogonalRegularCat.stableLoop A).map_preimage e₂]
        change (ExtLeftOrthogonalRegularCat.stableLoop A).map e₃ = 𝟙 _
        rw [he₃1, CategoryTheory.Functor.map_id]
      have he₁1 : e₁ = 𝟙 _ := by
        rw [← incl.map_preimage e₁]
        change incl.map e₂ = 𝟙 _
        rw [he₂1, incl.map_id]
      exact Or.inr (by
        have := congrArg (fun φ ↦ iso.inv ≫ φ ≫ iso.hom) he₁1
        simpa [e₁] using this)
  have hFK : Indecomposable (F.obj S.X₁) :=
    TauCeti.indecomposable_of_idempotent_eq_zero_or_id hFK0 hFKid
  have hKind : Indecomposable S.X₁ :=
    (ModuleCat.indecomposable_iff_isZero_projective_retract S.X₁ hFK).mpr fun r hQ ↦
      isZero_retract_projective_of_isEssentialEpi hM hS hPfin hcov eM r hQ
  have hKnproj : ¬ Projective S.X₁ := fun hproj ↦
    hKind.1 (isZero_retract_projective_of_isEssentialEpi hM hS hPfin hcov eM
      (Retract.refl S.X₁) hproj)
  exact ⟨hK, hKind, hKnproj⟩

private structure MinSyzygyStep {A : Type u} [Ring A] where
  M : ModuleCat.{u} A
  hC : extLeftOrthogonalRegular A M
  hself : IsSelfOrthogonal M
  hind : Indecomposable M
  hnproj : ¬ Projective M

private noncomputable def nextMinSyzygyStep {A : Type u} [Ring A] [IsArtinianRing A]
    (x : MinSyzygyStep (A := A)) :
    Σ' (y : MinSyzygyStep (A := A)) (S : ShortComplex (ModuleCat.{u} A)),
      S.ShortExact ∧ S.X₁ = y.M ∧ Module.Finite A S.X₂ ∧ Projective S.X₂ ∧ S.X₃ = x.M := by
  have hex := exists_essentialEpi_projective A x.M
  let P := hex.choose
  let π : P ⟶ x.M := hex.choose_spec.choose
  have hPproj : Projective P := hex.choose_spec.choose_spec.1
  have hcov : IsEssentialEpi π := hex.choose_spec.choose_spec.2
  have : Module.Finite A x.M := x.hC.1
  have : Module.Projective A P := ModuleCat.projective_of_module_projective P
  have hPcov : IsProjectiveCover π.hom :=
    (isProjectiveCover_iff_projective_and_isEssentialEpi (R := A)).mpr ⟨hPproj, hcov⟩
  have hPfin : Module.Finite A P := hPcov.finite
  let S := π.hom.shortComplexKer
  have hS : S.ShortExact := π.hom.shortExact_shortComplexKer hPcov.surjective
  obtain ⟨hK, hKind, hKnproj⟩ :=
    indecomposable_ker_of_projectiveCover x.hC x.hind x.hnproj hS hPfin hPproj hcov (Iso.refl _)
  have hKself : IsSelfOrthogonal S.X₁ :=
    (extLeftOrthogonalRegular.isSelfOrthogonal_X₁_iff x.hC hS (Iso.refl _) hPfin hPproj).mpr
      x.hself
  exact ⟨⟨S.X₁, hK, hKself, hKind, hKnproj⟩, S, hS, rfl, hPfin, hPproj, rfl⟩

private noncomputable def minSyzygySeq {A : Type u} [Ring A] [IsArtinianRing A]
    (x₀ : MinSyzygyStep (A := A)) : ℕ → MinSyzygyStep (A := A)
  | 0 => x₀
  | n + 1 => (nextMinSyzygyStep (minSyzygySeq x₀ n)).1

private theorem minSyzygySeq_step {A : Type u} [Ring A] [IsArtinianRing A]
    (x₀ : MinSyzygyStep (A := A)) (n : ℕ) :
    ∃ S : ShortComplex (ModuleCat.{u} A),
      S.ShortExact ∧ S.X₁ = (minSyzygySeq x₀ (n + 1)).M ∧
        Module.Finite A S.X₂ ∧ Projective S.X₂ ∧ S.X₃ = (minSyzygySeq x₀ n).M :=
  ⟨(nextMinSyzygyStep (minSyzygySeq x₀ n)).2.1,
    (nextMinSyzygyStep (minSyzygySeq x₀ n)).2.2⟩

private theorem ext_shift_minSyzygy {A : Type u} [Ring A]
    (step : ℕ → MinSyzygyStep (A := A))
    (hstep : ∀ n, ∃ S : ShortComplex (ModuleCat.{u} A),
      S.ShortExact ∧ S.X₁ = (step (n + 1)).M ∧ Module.Finite A S.X₂ ∧ Projective S.X₂ ∧
        S.X₃ = (step n).M)
    (i m r : ℕ) (X : ModuleCat.{u} A) :
    Nonempty (Ext.{u} (step (i + m)).M X (r + 1) ≃+ Ext.{u} (step i).M X (r + m + 1)) := by
  induction m generalizing r with
  | zero => exact ⟨AddEquiv.refl _⟩
  | succ m ih =>
    obtain ⟨S, hS, hX1, _, hP, hX3⟩ := hstep (i + m)
    have h1 : Ext.{u} (step (i + (m + 1))).M X (r + 1) ≃+
        Ext.{u} (step (i + m)).M X (r + 2) := by
      let S' : ShortComplex (ModuleCat.{u} A) :=
        ShortComplex.mk (eqToHom hX1.symm ≫ S.f) (S.g ≫ eqToHom hX3)
          (by rw [Category.assoc, S.zero_assoc, zero_comp, comp_zero])
      have hS' : S'.ShortExact :=
        ShortComplex.shortExact_of_iso (S₁ := S) (S₂ := S')
          (ShortComplex.isoMk (eqToIso hX1) (Iso.refl _) (eqToIso hX3)
            (by simp [S']) (by simp [S']))
          hS
      have : Projective S'.X₂ := hP
      exact AddEquiv.ofBijective (Ext.precomp hS'.extClass X (show 1 + (r + 1) = r + 2 by omega))
        (TauCeti.precomp_extClass_bijective hS' X r)
    obtain ⟨h2⟩ := ih (r + 1)
    rw [show r + 1 + m + 1 = r + (m + 1) + 1 by omega] at h2
    exact ⟨h1.trans h2⟩

private theorem split_contradiction_of_iso {A : Type u} [Ring A]
    (step : ℕ → MinSyzygyStep (A := A))
    (hstep : ∀ n, ∃ S : ShortComplex (ModuleCat.{u} A),
      S.ShortExact ∧ S.X₁ = (step (n + 1)).M ∧ Module.Finite A S.X₂ ∧ Projective S.X₂ ∧
        S.X₃ = (step n).M)
    {i j : ℕ} (hij : i < j) (e : (step j).M ≅ (step i).M) : False := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hij
  obtain ⟨S, hS, hX1, _, hP, hX3⟩ := hstep (i + m)
  obtain ⟨hshift⟩ := ext_shift_minSyzygy step hstep i m 0 (step (i + m + 1)).M
  have hExt0 : ∀ x : Ext.{u} (step (i + m)).M (step (i + m + 1)).M 1, x = 0 := fun x ↦ by
    apply hshift.injective
    rw [map_zero]
    have hx : (extAddEquivOfIso (Iso.refl (step i).M) e (0 + m + 1)) (hshift x) = 0 :=
      (isSelfOrthogonal_iff.{u}.mp (step i).hself) (0 + m) _
    exact (extAddEquivOfIso (Iso.refl (step i).M) e (0 + m + 1)).injective
      (hx.trans (map_zero _).symm)
  let S' : ShortComplex (ModuleCat.{u} A) :=
    ShortComplex.mk (eqToHom hX1.symm ≫ S.f) (S.g ≫ eqToHom hX3)
      (by rw [Category.assoc, S.zero_assoc, zero_comp, comp_zero])
  have hS' : S'.ShortExact :=
    ShortComplex.shortExact_of_iso (S₁ := S) (S₂ := S')
      (ShortComplex.isoMk (eqToIso hX1) (Iso.refl _) (eqToIso hX3) (by simp [S']) (by simp [S']))
      hS
  obtain ⟨r, hr⟩ := hS'.exists_f_comp_eq_of_ext_eq_zero hExt0 (𝟙 (step (i + m + 1)).M)
  have : Projective (step (i + m + 1)).M := by
    have : Projective S'.X₂ := hP
    exact Retract.projective { i := S'.f, r := r, retract := hr }
  exact (step (i + m + 1)).hnproj this

/-- Over a left Artinian ring with only finitely many isomorphism classes of self-orthogonal
indecomposable modules in `𝒞 = extLeftOrthogonalRegular A`, every self-orthogonal indecomposable
module in `𝒞` is projective. -/
theorem projective_of_finite_selfOrthogonal_extLeftOrthogonalRegular {A : Type u} [Ring A]
    [IsArtinianRing A]
    (hfin : Finite (Skeleton (ObjectProperty.FullSubcategory
      fun X : ModuleCat.{u} A ↦
        extLeftOrthogonalRegular A X ∧ IsSelfOrthogonal X ∧ Indecomposable X)))
    {M : ModuleCat.{u} A} (hMC : extLeftOrthogonalRegular A M)
    (hMself : IsSelfOrthogonal M) (hMind : Indecomposable M) :
    Projective M := by
  by_contra hMnproj
  let P : ObjectProperty (ModuleCat.{u} A) :=
    fun X ↦ extLeftOrthogonalRegular A X ∧ IsSelfOrthogonal X ∧ Indecomposable X
  let x₀ : MinSyzygyStep (A := A) := ⟨M, hMC, hMself, hMind, hMnproj⟩
  let step := minSyzygySeq x₀
  let f : ℕ → Skeleton P.FullSubcategory := fun n ↦
    toSkeleton ⟨(step n).M, (step n).hC, (step n).hself, (step n).hind⟩
  obtain ⟨i, j, hij_ne, hij_eq⟩ := Finite.exists_ne_map_eq_of_infinite f
  have hlt : i < j ∨ j < i := lt_or_gt_of_ne hij_ne
  rcases hlt with hij | hji
  · obtain ⟨e⟩ := (ObjectProperty.toSkeleton_eq_toSkeleton_iff_nonempty_iso P _ _).mp hij_eq
    exact split_contradiction_of_iso step (minSyzygySeq_step x₀) hij e.symm
  · obtain ⟨e⟩ := (ObjectProperty.toSkeleton_eq_toSkeleton_iff_nonempty_iso P _ _).mp hij_eq.symm
    exact split_contradiction_of_iso step (minSyzygySeq_step x₀) hji e.symm

/-- Over a two-sided Artinian ring with only finitely many isomorphism classes of self-orthogonal
indecomposable Gorenstein projective modules, every self-orthogonal indecomposable Gorenstein
projective module is projective. -/
theorem projective_of_finite_selfOrthogonal_isGorensteinProjective {A : Type u} [Ring A]
    [IsArtinianRing A] [IsArtinianRing Aᵐᵒᵖ]
    (hfin : Finite (Skeleton (ObjectProperty.FullSubcategory
      fun X : ModuleCat.{u} A ↦
        IsGorensteinProjective A X ∧ IsSelfOrthogonal X ∧ Indecomposable X)))
    {M : ModuleCat.{u} A} (hMD : IsGorensteinProjective A M)
    (hMself : IsSelfOrthogonal M) (hMind : Indecomposable M) :
    Projective M := by
  by_contra hMnproj
  let P : ObjectProperty (ModuleCat.{u} A) :=
    fun X ↦ IsGorensteinProjective A X ∧ IsSelfOrthogonal X ∧ Indecomposable X
  let x₀ : MinSyzygyStep (A := A) :=
    ⟨M, IsGorensteinProjective.extLeftOrthogonalRegular hMD, hMself, hMind, hMnproj⟩
  let step := minSyzygySeq x₀
  have hGP : ∀ n, IsGorensteinProjective A (step n).M := fun n ↦ by
    induction n with
    | zero => exact hMD
    | succ n ih =>
      obtain ⟨S, hS, hX1, hPfin, hPproj, hX3⟩ := minSyzygySeq_step x₀ n
      rw [← hX1]
      exact IsGorensteinProjective.of_shortExact_of_projective hS hPfin hPproj
        (hX3 ▸ ih)
  let f : ℕ → Skeleton P.FullSubcategory := fun n ↦
    toSkeleton ⟨(step n).M, hGP n, (step n).hself, (step n).hind⟩
  obtain ⟨i, j, hij_ne, hij_eq⟩ := Finite.exists_ne_map_eq_of_infinite f
  have hlt : i < j ∨ j < i := lt_or_gt_of_ne hij_ne
  rcases hlt with hij | hji
  · obtain ⟨e⟩ := (ObjectProperty.toSkeleton_eq_toSkeleton_iff_nonempty_iso P _ _).mp hij_eq
    exact split_contradiction_of_iso step (minSyzygySeq_step x₀) hij e.symm
  · obtain ⟨e⟩ := (ObjectProperty.toSkeleton_eq_toSkeleton_iff_nonempty_iso P _ _).mp hij_eq.symm
    exact split_contradiction_of_iso step (minSyzygySeq_step x₀) hji e.symm

end Proposition35

end PaperLib
