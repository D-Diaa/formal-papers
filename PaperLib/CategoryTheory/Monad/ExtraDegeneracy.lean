/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Adjunctions
public import Mathlib.Data.ZMod.Defs
public import PaperLib.CategoryTheory.Monad.SimplicialResolution

import Mathlib.Algebra.Homology.SingleHomology

/-!
# Godement–Barr–Beck Extra Degeneracies, Coalgebraic Contracting Homotopies, and Acyclicity

This module develops the canonical Godement–Barr–Beck extra degeneracy on the whiskered augmented
comonad simplicial resolution `U(G^{\bullet + 1}(Y)) ⟶ U(Y)` for any adjunction `F ⊣ U` with
induced comonad `G = U ⋙ F` (`F ∘ U`), together with its simplicial homotopy contractibility,
split coequalizer, chain-homotopy equivalence of the alternating face map chain complex to
`U(Y)[0]`, and homology calculations; cofree and Eilenberg–Moore coalgebraic specializations
(including orientation-reversed extra degeneracies in `D`); and a torsion separating example on
`ModuleCat ℤ` at `ℤ / 2ℤ`.

## Main definitions

* `PaperLib.CategoryTheory.Adjunction.simplicialResolutionExtraDegeneracy`: the canonical extra
  degeneracy on `U(G^{\bullet + 1}(Y)) ⟶ U(Y)` induced by the unit of `F ⊣ U`.
* `PaperLib.CategoryTheory.Adjunction.simplicialResolutionSection` and
  `PaperLib.CategoryTheory.Adjunction.simplicialResolutionHomotopy`: the induced constant
  simplicial section and contracting simplicial homotopy.
* `PaperLib.CategoryTheory.Adjunction.simplicialResolutionSplitCoequalizer` and
  `PaperLib.CategoryTheory.Adjunction.simplicialResolutionCoforkIsColimit`: the split coequalizer
  (hence colimit cofork) presentation of `U(ε_Y)` in `C`.
* `PaperLib.CategoryTheory.Adjunction.simplicialResolutionChainHomotopyEquiv` and
  `PaperLib.CategoryTheory.Adjunction.simplicialResolutionHomologyZeroIso`: chain-homotopy
  equivalence of the alternating face map complex with `U(Y)[0]` and degree-`0` homology
  identification.
* `PaperLib.CategoryTheory.Comonad.augmentedSimplicialResolutionIsoOfIso`: isomorphism invariance
  of the augmented comonad simplicial resolution.
* `PaperLib.CategoryTheory.Comonad.cofreeResolutionExtraDegeneracy` and
  `PaperLib.CategoryTheory.Comonad.forgetCofreeResolutionExtraDegeneracy`: cofree extra degeneracy
  in `G.Coalgebra` and its pushforward along `G.forget`.
* `PaperLib.CategoryTheory.Comonad.coalgebraResolutionStep`,
  `PaperLib.CategoryTheory.Comonad.coalgebraSplitCoequalizer`,
  `PaperLib.CategoryTheory.Comonad.opAugmentedSimplicialResolution`,
  `PaperLib.CategoryTheory.Comonad.coalgebraOpExtraDegeneracy`, and
  `PaperLib.CategoryTheory.Comonad.cofreeObjOpExtraDegeneracy`: coalgebraic contracting steps,
  split coequalizer, and orientation-reversed extra degeneracies in `D`.
* `PaperLib.CategoryTheory.freeForgetResolutionExtraDegeneracyZModTwo`: canonical extra degeneracy
  on the free–forgetful comonad resolution of `ℤ / 2ℤ` after applying `forget (ModuleCat ℤ)`.

## Main results

* `PaperLib.CategoryTheory.Adjunction.isZero_simplicialResolution_homology_succ`: vanishing of
  positive-degree homology of the alternating face map complex of
  `U(adj.toComonad.simplicialResolution.obj Y)`.
* `PaperLib.CategoryTheory.Comonad.coalgebraResolutionStep_comp_delta_last`,
  `PaperLib.CategoryTheory.Comonad.coalgebraResolutionStep_zero_comp_delta_zero`,
  `PaperLib.CategoryTheory.Comonad.coalgebraResolutionStep_succ_comp_delta_castSucc`, and
  `PaperLib.CategoryTheory.Comonad.coalgebraResolutionStep_comp_sigma_castSucc`: simplicial
  contracting identities for any Eilenberg–Moore `G`-coalgebra.
* `PaperLib.CategoryTheory.isEmpty_splitEpi_freeForgetCounit_zmodTwo` and
  `PaperLib.CategoryTheory.isEmpty_extraDegeneracy_freeForgetResolution_zmodTwo`: nonexistence of
  a `ℤ`-linear section of the counit and of an extra degeneracy before applying `forget` at
  `ℤ / 2ℤ`.

## References

* M. Barr and J. Beck, *Homology and standard constructions*, in *Seminar on Triples and
  Categorical Homology Theory*, Lecture Notes in Mathematics **80**, Springer-Verlag, 1969,
  pp. 245–335, `doi:10.1007/BFb0083087`.
* C. A. Weibel, *An Introduction to Homological Algebra*, Cambridge Studies in Advanced
  Mathematics **38**, Cambridge University Press, 1994, `doi:10.1017/CBO9781139644136`.
* S. Mac Lane, *Categories for the Working Mathematician*, Graduate Texts in Mathematics **5**,
  Springer-Verlag, 1971, `doi:10.1007/978-1-4612-9839-7`.

## Tags

comonad, simplicial resolution, extra degeneracy, Godement resolution, Barr–Beck, coalgebra,
split coequalizer, alternating face map complex
-/

public section

open CategoryTheory Opposite Functor Simplicial

namespace PaperLib.CategoryTheory

universe v₁ v₂ u₁ u₂

/-! ### Canonical Extra Degeneracy, Coalgebraic Specializations, and Homotopical Consequences -/

namespace Adjunction

section ExtraDegeneracy

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
variable {F : C ⥤ D} {U : D ⥤ C} (adj : F ⊣ U)

/-- For any adjunction `adj : F ⊣ U` with comonad `G = adj.toComonad`, applying `U` degreewise to
`G.augmentedSimplicialResolutionSimplicialResolution.obj Y` equips `U(G^{\bullet + 1}(Y)) ⟶ U(Y)`
with the canonical extra degeneracy (`s' = η_{U(Y)}`, `s n = η_{U(G^{(n+1)}(Y))}`). -/
@[expose] noncomputable def simplicialResolutionExtraDegeneracy (Y : D) :
    SimplicialObject.Augmented.ExtraDegeneracy
      (((SimplicialObject.Augmented.whiskering D C).obj U).obj
        (adj.toComonad.augmentedSimplicialResolutionSimplicialResolution.obj Y)) where
  s' := adj.unit.app (U.obj Y)
  s n := adj.unit.app (U.obj ((adj.toComonad.resolutionStage (n + 1)).obj Y))
  s'_comp_ε := by
    let A := adj.toComonad.augmentedSimplicialResolutionSimplicialResolution.obj Y
    let ε0 : A.left.obj (op ⦋0⦌) ⟶ Y := A.hom.app (op ⦋0⦌)
    change adj.unit.app (U.obj Y) ≫ (U.map ε0 ≫ 𝟙 (U.obj Y)) = 𝟙 (U.obj Y)
    rw [Category.comp_id, show ε0 = adj.counit.app Y from
      adj.toComonad.augmentedSimplicialResolution_obj_hom_app_zero Y]
    exact adj.right_triangle_components Y
  s₀_comp_δ₁ := by
    let X := adj.toComonad.simplicialResolution.obj Y
    let A := adj.toComonad.augmentedSimplicialResolutionSimplicialResolution.obj Y
    let ε0 : X.obj (op ⦋0⦌) ⟶ Y := A.hom.app (op ⦋0⦌)
    have hδ : X.δ (1 : Fin 2) = F.map (U.map (adj.counit.app Y)) := by
      rw [adj.toComonad.simplicialResolution_δ Y (1 : Fin 2), ← Fin.succ_zero_eq_one,
        adj.toComonad.resolutionFace_succ_app, adj.toComonad.resolutionFace_zero_app]
      rfl
    change adj.unit.app (U.obj (F.obj (U.obj Y))) ≫ U.map (X.δ (1 : Fin 2)) =
      (U.map ε0 ≫ 𝟙 (U.obj Y)) ≫ adj.unit.app (U.obj Y)
    rw [Category.comp_id, show ε0 = adj.counit.app Y from
      adj.toComonad.augmentedSimplicialResolution_obj_hom_app_zero Y, hδ]
    exact (adj.unit.naturality (U.map (adj.counit.app Y))).symm
  s_comp_δ₀ n := by
    change adj.unit.app (U.obj ((adj.toComonad.resolutionStage (n + 1)).obj Y)) ≫
        U.map ((adj.toComonad.simplicialResolution.obj Y).δ 0) =
      𝟙 (U.obj ((adj.toComonad.resolutionStage (n + 1)).obj Y))
    rw [adj.toComonad.simplicialResolution_δ Y 0, adj.toComonad.resolutionFace_zero_app]
    exact adj.right_triangle_components ((adj.toComonad.resolutionStage (n + 1)).obj Y)
  s_comp_δ n i := by
    change adj.unit.app (U.obj ((adj.toComonad.resolutionStage (n + 2)).obj Y)) ≫
        U.map ((adj.toComonad.simplicialResolution.obj Y).δ i.succ) =
      U.map ((adj.toComonad.simplicialResolution.obj Y).δ i) ≫
        adj.unit.app (U.obj ((adj.toComonad.resolutionStage (n + 1)).obj Y))
    rw [adj.toComonad.simplicialResolution_δ Y i.succ, adj.toComonad.simplicialResolution_δ Y i,
      adj.toComonad.resolutionFace_succ_app]
    exact (adj.unit.naturality (U.map ((adj.toComonad.resolutionFace (n + 1) i).app Y))).symm
  s_comp_σ n i := by
    change adj.unit.app (U.obj ((adj.toComonad.resolutionStage (n + 1)).obj Y)) ≫
        U.map ((adj.toComonad.simplicialResolution.obj Y).σ i.succ) =
      U.map ((adj.toComonad.simplicialResolution.obj Y).σ i) ≫
        adj.unit.app (U.obj ((adj.toComonad.resolutionStage (n + 2)).obj Y))
    rw [adj.toComonad.simplicialResolution_σ Y i.succ, adj.toComonad.simplicialResolution_σ Y i,
      adj.toComonad.resolutionDegeneracy_succ_app]
    exact (adj.unit.naturality (U.map ((adj.toComonad.resolutionDegeneracy n i).app Y))).symm

/-- Degree `-1` extra degeneracy morphism `s'` of `simplicialResolutionExtraDegeneracy adj Y`. -/
@[simp, grind =]
lemma simplicialResolutionExtraDegeneracy_s' (Y : D) :
    (simplicialResolutionExtraDegeneracy adj Y).s' = adj.unit.app (U.obj Y) := rfl

/-- Degree `n` extra degeneracy morphism `s n` of `simplicialResolutionExtraDegeneracy adj Y`. -/
@[simp, grind =]
lemma simplicialResolutionExtraDegeneracy_s (Y : D) (n : ℕ) :
    (simplicialResolutionExtraDegeneracy adj Y).s n =
      adj.unit.app (U.obj ((adj.toComonad.resolutionStage (n + 1)).obj Y)) := rfl

/-- Convenience wrapper for the constant simplicial section
`(simplicialResolutionExtraDegeneracy adj Y).section_`. -/
noncomputable def simplicialResolutionSection (Y : D) :
    (SimplicialObject.const C).obj (U.obj Y) ⟶
      ((SimplicialObject.whiskering D C).obj U).obj (adj.toComonad.simplicialResolution.obj Y) :=
  (simplicialResolutionExtraDegeneracy adj Y).section_

/-- Convenience wrapper for the contracting simplicial homotopy
`(simplicialResolutionExtraDegeneracy adj Y).homotopy`. -/
noncomputable def simplicialResolutionHomotopy (Y : D) :
    SimplicialObject.Homotopy
      ((((SimplicialObject.Augmented.whiskering D C).obj U).obj
          (adj.toComonad.augmentedSimplicialResolutionSimplicialResolution.obj Y)).hom ≫
        simplicialResolutionSection adj Y)
      (𝟙 (((SimplicialObject.whiskering D C).obj U).obj
        (adj.toComonad.simplicialResolution.obj Y))) :=
  (simplicialResolutionExtraDegeneracy adj Y).homotopy

/-- Under `U`, the counit `U(ε_Y)` is a split coequalizer in `C` of `(U(d^0_1(Y)), U(d^0_0(Y)))`. -/
noncomputable def simplicialResolutionSplitCoequalizer (Y : D) :
    IsSplitCoequalizer
      (U.map ((adj.toComonad.simplicialResolution.obj Y).δ (1 : Fin 2)))
      (U.map ((adj.toComonad.simplicialResolution.obj Y).δ (0 : Fin 2)))
      (U.map (adj.counit.app Y)) where
  rightSection := adj.unit.app (U.obj Y)
  leftSection := adj.unit.app (U.obj ((adj.toComonad.resolutionStage 1).obj Y))
  condition := by
    let X := adj.toComonad.simplicialResolution.obj Y
    let εY : X.obj (op ⦋0⦌) ⟶ Y := adj.counit.app Y
    change U.map (X.δ (1 : Fin 2)) ≫ U.map εY = U.map (X.δ (0 : Fin 2)) ≫ U.map εY
    rw [← U.map_comp, ← U.map_comp]
    exact congrArg U.map (adj.toComonad.simplicialResolution_δ_one_comp_ε Y)
  rightSection_π := adj.right_triangle_components Y
  leftSection_bottom := (simplicialResolutionExtraDegeneracy adj Y).s_comp_δ₀ 0
  leftSection_top := by
    have h := (simplicialResolutionExtraDegeneracy adj Y).s₀_comp_δ₁
    let A := adj.toComonad.augmentedSimplicialResolutionSimplicialResolution.obj Y
    let ε0 : A.left.obj (op ⦋0⦌) ⟶ Y := A.hom.app (op ⦋0⦌)
    change adj.unit.app (U.obj ((adj.toComonad.resolutionStage 1).obj Y)) ≫
        U.map ((adj.toComonad.simplicialResolution.obj Y).δ (1 : Fin 2)) =
      (U.map ε0 ≫ 𝟙 (U.obj Y)) ≫ adj.unit.app (U.obj Y) at h
    rwa [Category.comp_id, show ε0 = adj.counit.app Y from
      adj.toComonad.augmentedSimplicialResolution_obj_hom_app_zero Y] at h

/-- Convenience wrapper exhibiting the cofork of `(U(d^0_1(Y)), U(d^0_0(Y)))` with `U(ε_Y)` as a
colimit in `C` via `IsSplitCoequalizer.isCoequalizer`. -/
noncomputable def simplicialResolutionCoforkIsColimit (Y : D) :
    Limits.IsColimit (simplicialResolutionSplitCoequalizer adj Y).asCofork :=
  (simplicialResolutionSplitCoequalizer adj Y).isCoequalizer

end ExtraDegeneracy

section Homology

variable {C : Type u₁} [Category.{v₁} C] [Preadditive C] {D : Type u₂} [Category.{v₂} D]
variable {F : C ⥤ D} {U : D ⥤ C} (adj : F ⊣ U)

/-- When `C` is preadditive with a zero object, the alternating face map chain complex of
`U(adj.toComonad.simplicialResolution.obj Y)` is chain-homotopy equivalent to `U.obj Y[0]`. -/
noncomputable def simplicialResolutionChainHomotopyEquiv [Limits.HasZeroObject C] (Y : D) :
    _root_.HomotopyEquiv
      ((AlgebraicTopology.alternatingFaceMapComplex C).obj
        (((SimplicialObject.whiskering D C).obj U).obj (adj.toComonad.simplicialResolution.obj Y)))
      ((ChainComplex.single₀ C).obj (U.obj Y)) :=
  (simplicialResolutionExtraDegeneracy adj Y).homotopyEquiv

private lemma hasZeroObject_of_categoryWithHomology [CategoryWithHomology C] (A : C) :
    Limits.HasZeroObject C := by
  let S : ShortComplex C := ShortComplex.mk (𝟙 A) (0 : A ⟶ A) Limits.comp_zero
  have hS : S.Exact := by
    rw [S.exact_iff_iCycles_pOpcycles_zero]
    have hp : S.pOpcycles = 0 := by simpa [S] using S.f_pOpcycles
    rw [hp, Limits.comp_zero]
  exact hS.hasZeroObject

/-- Positive-degree homology of `C_•(U(adj.toComonad.simplicialResolution.obj Y))` vanishes. -/
theorem isZero_simplicialResolution_homology_succ [CategoryWithHomology C] (Y : D) (n : ℕ) :
    Limits.IsZero (((AlgebraicTopology.alternatingFaceMapComplex C).obj
      (((SimplicialObject.whiskering D C).obj U).obj
        (adj.toComonad.simplicialResolution.obj Y))).homology (n + 1)) := by
  have : Limits.HasZeroObject C := hasZeroObject_of_categoryWithHomology (U.obj Y)
  exact Limits.IsZero.of_iso
    (HomologicalComplex.isZero_single_obj_homology (ComplexShape.down ℕ) 0 (U.obj Y) (n + 1)
      (Nat.succ_ne_zero n))
    ((simplicialResolutionChainHomotopyEquiv adj Y).toHomologyIso (n + 1))

/-- Degree-`0` homology of `C_•(U(adj.toComonad.simplicialResolution.obj Y))` is `U.obj Y`. -/
noncomputable def simplicialResolutionHomologyZeroIso [CategoryWithHomology C] (Y : D) :
    (((AlgebraicTopology.alternatingFaceMapComplex C).obj
      (((SimplicialObject.whiskering D C).obj U).obj
        (adj.toComonad.simplicialResolution.obj Y))).homology 0) ≅ U.obj Y := by
  have : Limits.HasZeroObject C := hasZeroObject_of_categoryWithHomology (U.obj Y)
  exact (simplicialResolutionChainHomotopyEquiv adj Y).toHomologyIso 0 ≪≫
    HomologicalComplex.singleObjHomologySelfIso (ComplexShape.down ℕ) 0 (U.obj Y)

end Homology

end Adjunction

/-! ### Cofree and Eilenberg–Moore Coalgebraic Specializations -/

namespace Comonad

variable {D : Type u₂} [Category.{v₂} D]

/-- Convenience wrapper lifting a comonad isomorphism `G₁ ≅ G₂` to an isomorphism of augmented
simplicial resolutions via `augmentedSimplicialResolutionFunctor`. -/
noncomputable def augmentedSimplicialResolutionIsoOfIso {G₁ G₂ : _root_.CategoryTheory.Comonad D}
    (e : G₁ ≅ G₂) :
    G₁.augmentedSimplicialResolutionSimplicialResolution ≅
      G₂.augmentedSimplicialResolutionSimplicialResolution :=
  (_root_.CategoryTheory.Comonad.augmentedSimplicialResolutionFunctor D).mapIso e

/-- Canonical extra degeneracy in `G.Coalgebra` on
`G.cofree(G.augmentedSimplicialResolutionSimplicialResolution.obj Y)`
with underlying carrier morphisms `G.δ.app Y` and `G.δ.app ((G.resolutionStage (n + 1)).obj Y)`. -/
@[expose] noncomputable def cofreeResolutionExtraDegeneracy
    (G : _root_.CategoryTheory.Comonad D) (Y : D) :
    SimplicialObject.Augmented.ExtraDegeneracy
      (((SimplicialObject.Augmented.whiskering D G.Coalgebra).obj G.cofree).obj
        (G.augmentedSimplicialResolutionSimplicialResolution.obj Y)) where
  s' := { f := G.δ.app Y, h := G.coassoc Y }
  s n := { f := G.δ.app ((G.resolutionStage (n + 1)).obj Y), h := G.coassoc _ }
  s'_comp_ε := by
    ext
    let A := G.augmentedSimplicialResolutionSimplicialResolution.obj Y
    let ε0 : A.left.obj (op ⦋0⦌) ⟶ Y := A.hom.app (op ⦋0⦌)
    change G.δ.app Y ≫ (G.map ε0 ≫ 𝟙 (G.obj Y)) = 𝟙 (G.obj Y)
    rw [Category.comp_id, show ε0 = G.ε.app Y from
      G.augmentedSimplicialResolution_obj_hom_app_zero Y]
    exact G.right_counit Y
  s₀_comp_δ₁ := by
    ext
    let X := G.simplicialResolution.obj Y
    let A := G.augmentedSimplicialResolutionSimplicialResolution.obj Y
    let ε0 : X.obj (op ⦋0⦌) ⟶ Y := A.hom.app (op ⦋0⦌)
    have hδ : X.δ (1 : Fin 2) = G.map (G.ε.app Y) := by
      rw [G.simplicialResolution_δ Y (1 : Fin 2), ← Fin.succ_zero_eq_one,
        G.resolutionFace_succ_app, G.resolutionFace_zero_app]
      rfl
    change G.δ.app (G.obj Y) ≫ G.map (X.δ (1 : Fin 2)) = (G.map ε0 ≫ 𝟙 (G.obj Y)) ≫ G.δ.app Y
    rw [Category.comp_id, show ε0 = G.ε.app Y from
      G.augmentedSimplicialResolution_obj_hom_app_zero Y, hδ]
    exact (G.δ.naturality (G.ε.app Y)).symm
  s_comp_δ₀ n := by
    ext
    change G.δ.app ((G.resolutionStage (n + 1)).obj Y) ≫
      G.map ((G.simplicialResolution.obj Y).δ 0) = 𝟙 (G.obj ((G.resolutionStage (n + 1)).obj Y))
    rw [G.simplicialResolution_δ Y 0, G.resolutionFace_zero_app]
    exact G.right_counit ((G.resolutionStage (n + 1)).obj Y)
  s_comp_δ n i := by
    ext
    change G.δ.app ((G.resolutionStage (n + 2)).obj Y) ≫
      G.map ((G.simplicialResolution.obj Y).δ i.succ) =
        G.map ((G.simplicialResolution.obj Y).δ i) ≫ G.δ.app ((G.resolutionStage (n + 1)).obj Y)
    rw [G.simplicialResolution_δ Y i.succ, G.simplicialResolution_δ Y i, G.resolutionFace_succ_app]
    exact (G.δ.naturality ((G.resolutionFace (n + 1) i).app Y)).symm
  s_comp_σ n i := by
    ext
    change G.δ.app ((G.resolutionStage (n + 1)).obj Y) ≫
      G.map ((G.simplicialResolution.obj Y).σ i.succ) =
        G.map ((G.simplicialResolution.obj Y).σ i) ≫ G.δ.app ((G.resolutionStage (n + 2)).obj Y)
    rw [G.simplicialResolution_σ Y i.succ, G.simplicialResolution_σ Y i,
      G.resolutionDegeneracy_succ_app]
    exact (G.δ.naturality ((G.resolutionDegeneracy n i).app Y)).symm

/-- Underlying morphism in `D` of the degree `-1` extra degeneracy of
`cofreeResolutionExtraDegeneracy G Y`. -/
@[simp, grind =]
lemma cofreeResolutionExtraDegeneracy_s'_f (G : _root_.CategoryTheory.Comonad D) (Y : D) :
    ((cofreeResolutionExtraDegeneracy G Y).s').f = G.δ.app Y := rfl

/-- Underlying morphism in `D` of the degree `n` extra degeneracy of
`cofreeResolutionExtraDegeneracy G Y`. -/
@[simp, grind =]
lemma cofreeResolutionExtraDegeneracy_s_f (G : _root_.CategoryTheory.Comonad D) (Y : D) (n : ℕ) :
    ((cofreeResolutionExtraDegeneracy G Y).s n).f =
      G.δ.app ((G.resolutionStage (n + 1)).obj Y) := rfl

/-- Convenience wrapper pushing `cofreeResolutionExtraDegeneracy G Y` forward to `D` along
`G.forget : G.Coalgebra ⥤ D`. -/
noncomputable def forgetCofreeResolutionExtraDegeneracy
    (G : _root_.CategoryTheory.Comonad D) (Y : D) :
    SimplicialObject.Augmented.ExtraDegeneracy
      (((SimplicialObject.Augmented.whiskering G.Coalgebra D).obj G.forget).obj
        ((((SimplicialObject.Augmented.whiskering D G.Coalgebra).obj G.cofree).obj
          (G.augmentedSimplicialResolutionSimplicialResolution.obj Y)))) :=
  (cofreeResolutionExtraDegeneracy G Y).map G.forget

/-- Iterated coalgebra contracting morphisms `h_n = G^{(n+1)}(a) : G^{(n+1)}(A) ⟶ G^{(n+2)}(A)`. -/
@[expose] def coalgebraResolutionStep (G : _root_.CategoryTheory.Comonad D) (A : G.Coalgebra) :
    ∀ n : ℕ, (G.resolutionStage (n + 1)).obj A.A ⟶ (G.resolutionStage (n + 2)).obj A.A
  | 0 => G.map A.a
  | n + 1 => G.map (coalgebraResolutionStep G A n)

/-- Base step `n = 0` of `coalgebraResolutionStep G A`. -/
@[simp, grind =]
lemma coalgebraResolutionStep_zero (G : _root_.CategoryTheory.Comonad D) (A : G.Coalgebra) :
    coalgebraResolutionStep G A 0 = G.map A.a := rfl

/-- Inductive step `n + 1` of `coalgebraResolutionStep G A`. -/
@[simp, grind =]
lemma coalgebraResolutionStep_succ (G : _root_.CategoryTheory.Comonad D) (A : G.Coalgebra) (n : ℕ) :
    coalgebraResolutionStep G A (n + 1) = G.map (coalgebraResolutionStep G A n) := rfl

/-- Last-face contracting identity on stage faces for any `G`-coalgebra `A`. -/
@[reassoc]
lemma coalgebraResolutionStep_comp_resolutionFace_last (G : _root_.CategoryTheory.Comonad D)
    (A : G.Coalgebra) (n : ℕ) :
    coalgebraResolutionStep G A n ≫ (G.resolutionFace (n + 1) (Fin.last (n + 1))).app A.A =
      𝟙 ((G.resolutionStage (n + 1)).obj A.A) := by
  induction n with
  | zero =>
    rw [coalgebraResolutionStep_zero, show (Fin.last 1 : Fin 2) = Fin.succ 0 from rfl,
      G.resolutionFace_succ_app, G.resolutionFace_zero_app]
    change G.map A.a ≫ G.map (G.ε.app A.A) = 𝟙 (G.obj A.A)
    rw [← G.map_comp, A.counit, G.map_id]
  | succ n ih =>
    rw [coalgebraResolutionStep_succ, ← Fin.succ_last (n + 1), G.resolutionFace_succ_app]
    let f : (G.resolutionStage (n + 1)).obj A.A ⟶ (G.resolutionStage (n + 2)).obj A.A :=
      coalgebraResolutionStep G A n
    let g : (G.resolutionStage (n + 2)).obj A.A ⟶ (G.resolutionStage (n + 1)).obj A.A :=
      (G.resolutionFace (n + 1) (Fin.last (n + 1))).app A.A
    change G.map f ≫ G.map g = 𝟙 (G.obj ((G.resolutionStage (n + 1)).obj A.A))
    rw [← G.map_comp, ih, G.map_id]

/-- Last-face contracting identity `d^n_{n+1}(A) ∘ h_n = 𝟙` for any `G`-coalgebra `A`. -/
@[reassoc]
lemma coalgebraResolutionStep_comp_delta_last (G : _root_.CategoryTheory.Comonad D)
    (A : G.Coalgebra) (n : ℕ) :
    coalgebraResolutionStep G A n ≫ (G.simplicialResolution.obj A.A).δ (Fin.last (n + 1)) =
      𝟙 ((G.resolutionStage (n + 1)).obj A.A) :=
  (congrArg (coalgebraResolutionStep G A n ≫ ·)
    (G.simplicialResolution_δ A.A (Fin.last (n + 1)))).trans
    (coalgebraResolutionStep_comp_resolutionFace_last G A n)

/-- Degree-`0` augmentation contracting identity `h_0 ≫ δ 0 = ε_A ≫ a`. -/
@[reassoc]
lemma coalgebraResolutionStep_zero_comp_delta_zero (G : _root_.CategoryTheory.Comonad D)
    (A : G.Coalgebra) :
    coalgebraResolutionStep G A 0 ≫ (G.simplicialResolution.obj A.A).δ (0 : Fin 2) =
      G.ε.app A.A ≫ A.a := by
  rw [coalgebraResolutionStep_zero, G.simplicialResolution_δ A.A 0, G.resolutionFace_zero_app]
  exact G.ε.naturality A.a

private lemma coalgebraResolutionStep_succ_comp_resolutionFace_castSucc
    (G : _root_.CategoryTheory.Comonad D) (A : G.Coalgebra) :
    ∀ (n : ℕ) (i : Fin (n + 2)),
      coalgebraResolutionStep G A (n + 1) ≫ (G.resolutionFace (n + 2) i.castSucc).app A.A =
        (G.resolutionFace (n + 1) i).app A.A ≫ coalgebraResolutionStep G A n := by
  intro n
  induction n with
  | zero =>
    intro i
    induction i using Fin.cases with
    | zero =>
      rw [Fin.castSucc_zero, G.resolutionFace_zero_app, G.resolutionFace_zero_app,
        coalgebraResolutionStep_succ, coalgebraResolutionStep_zero]
      exact G.ε.naturality (G.map A.a)
    | succ j =>
      fin_cases j
      rw [Fin.castSucc_succ, Fin.zero_eta, Fin.castSucc_zero, coalgebraResolutionStep_succ,
        coalgebraResolutionStep_zero, G.resolutionFace_succ_app, G.resolutionFace_succ_app,
        G.resolutionFace_zero_app, G.resolutionFace_zero_app]
      change G.map (G.map A.a) ≫ G.map (G.ε.app (G.obj A.A)) = G.map (G.ε.app A.A) ≫ G.map A.a
      rw [← G.map_comp, ← G.map_comp]
      exact congrArg G.map (G.ε.naturality A.a)
  | succ n ih =>
    intro i
    induction i using Fin.cases with
    | zero =>
      rw [Fin.castSucc_zero, G.resolutionFace_zero_app, G.resolutionFace_zero_app,
        coalgebraResolutionStep_succ]
      exact G.ε.naturality (coalgebraResolutionStep G A (n + 1))
    | succ j =>
      rw [Fin.castSucc_succ, coalgebraResolutionStep_succ, G.resolutionFace_succ_app,
        G.resolutionFace_succ_app]
      let f₁ : (G.resolutionStage (n + 2)).obj A.A ⟶ (G.resolutionStage (n + 3)).obj A.A :=
        coalgebraResolutionStep G A (n + 1)
      let g₁ : (G.resolutionStage (n + 3)).obj A.A ⟶ (G.resolutionStage (n + 2)).obj A.A :=
        (G.resolutionFace (n + 2) j.castSucc).app A.A
      let g₀ : (G.resolutionStage (n + 2)).obj A.A ⟶ (G.resolutionStage (n + 1)).obj A.A :=
        (G.resolutionFace (n + 1) j).app A.A
      let f₀ : (G.resolutionStage (n + 1)).obj A.A ⟶ (G.resolutionStage (n + 2)).obj A.A :=
        coalgebraResolutionStep G A n
      change G.map f₁ ≫ G.map g₁ = G.map g₀ ≫ G.map f₀
      rw [← G.map_comp, ← G.map_comp, ih j]

/-- Non-final face compatibility `d^{n+1}_i(A) ∘ h_{n+1} = h_n ∘ d^n_i(A)` (`0 ≤ i ≤ n + 1`). -/
@[reassoc]
lemma coalgebraResolutionStep_succ_comp_delta_castSucc (G : _root_.CategoryTheory.Comonad D)
    (A : G.Coalgebra) (n : ℕ) (i : Fin (n + 2)) :
    coalgebraResolutionStep G A (n + 1) ≫ (G.simplicialResolution.obj A.A).δ i.castSucc =
      (G.simplicialResolution.obj A.A).δ i ≫ coalgebraResolutionStep G A n := by
  rw [G.simplicialResolution_δ A.A i.castSucc, G.simplicialResolution_δ A.A i]
  exact coalgebraResolutionStep_succ_comp_resolutionFace_castSucc G A n i

private lemma coalgebraResolutionStep_comp_resolutionDegeneracy_castSucc
    (G : _root_.CategoryTheory.Comonad D) (A : G.Coalgebra) :
    ∀ (n : ℕ) (i : Fin (n + 1)),
      coalgebraResolutionStep G A n ≫ (G.resolutionDegeneracy (n + 1) i.castSucc).app A.A =
        (G.resolutionDegeneracy n i).app A.A ≫ coalgebraResolutionStep G A (n + 1) := by
  intro n
  induction n with
  | zero =>
    intro i
    induction i using Fin.cases with
    | zero =>
      rw [Fin.castSucc_zero, G.resolutionDegeneracy_zero_app, G.resolutionDegeneracy_zero_app,
        coalgebraResolutionStep_succ, coalgebraResolutionStep_zero]
      exact G.δ.naturality A.a
    | succ j => exact Fin.elim0 j
  | succ n ih =>
    intro i
    induction i using Fin.cases with
    | zero =>
      rw [Fin.castSucc_zero, G.resolutionDegeneracy_zero_app, G.resolutionDegeneracy_zero_app,
        coalgebraResolutionStep_succ]
      exact G.δ.naturality (coalgebraResolutionStep G A n)
    | succ j =>
      rw [Fin.castSucc_succ, coalgebraResolutionStep_succ, G.resolutionDegeneracy_succ_app,
        G.resolutionDegeneracy_succ_app]
      let f₀ : (G.resolutionStage (n + 1)).obj A.A ⟶ (G.resolutionStage (n + 2)).obj A.A :=
        coalgebraResolutionStep G A n
      let g₁ : (G.resolutionStage (n + 2)).obj A.A ⟶ (G.resolutionStage (n + 3)).obj A.A :=
        (G.resolutionDegeneracy (n + 1) j.castSucc).app A.A
      let g₀ : (G.resolutionStage (n + 1)).obj A.A ⟶ (G.resolutionStage (n + 2)).obj A.A :=
        (G.resolutionDegeneracy n j).app A.A
      let f₁ : (G.resolutionStage (n + 2)).obj A.A ⟶ (G.resolutionStage (n + 3)).obj A.A :=
        coalgebraResolutionStep G A (n + 1)
      change G.map f₀ ≫ G.map g₁ = G.map g₀ ≫ G.map f₁
      rw [← G.map_comp, ← G.map_comp, ih j]

/-- Degeneracy compatibility `s^{n+1}_i(A) ∘ h_n = h_{n+1} ∘ s^n_i(A)` (`0 ≤ i ≤ n`). -/
@[reassoc]
lemma coalgebraResolutionStep_comp_sigma_castSucc (G : _root_.CategoryTheory.Comonad D)
    (A : G.Coalgebra) (n : ℕ) (i : Fin (n + 1)) :
    coalgebraResolutionStep G A n ≫ (G.simplicialResolution.obj A.A).σ i.castSucc =
      (G.simplicialResolution.obj A.A).σ i ≫ coalgebraResolutionStep G A (n + 1) := by
  rw [G.simplicialResolution_σ A.A i.castSucc, G.simplicialResolution_σ A.A i]
  exact coalgebraResolutionStep_comp_resolutionDegeneracy_castSucc G A n i

/-- For every Eilenberg–Moore `G`-coalgebra `A`, `ε_A : G(A) ⟶ A` is a split coequalizer in `D` of
`(d^0_0(A), d^0_1(A))` via `A.a` and `coalgebraResolutionStep G A 0`. -/
def coalgebraSplitCoequalizer (G : _root_.CategoryTheory.Comonad D) (A : G.Coalgebra) :
    IsSplitCoequalizer
      ((G.simplicialResolution.obj A.A).δ (0 : Fin 2))
      ((G.simplicialResolution.obj A.A).δ (1 : Fin 2))
      (G.ε.app A.A) where
  rightSection := A.a
  leftSection := coalgebraResolutionStep G A 0
  condition := (G.simplicialResolution_δ_one_comp_ε A.A).symm
  rightSection_π := A.counit
  leftSection_bottom := coalgebraResolutionStep_comp_delta_last G A 0
  leftSection_top := coalgebraResolutionStep_zero_comp_delta_zero G A

/-- Vertex coequalization for the orientation-reversed comonad resolution. -/
lemma opSimplicialResolution_vertex_comp_eps (G : _root_.CategoryTheory.Comonad D) (Y : D)
    (i : SimplexCategory) (g₁ g₂ : ⦋0⦌ ⟶ i) :
    (_root_.SimplicialObject.opFunctor.obj (G.simplicialResolution.obj Y)).map g₁.op ≫
        ((_root_.SimplicialObject.opObjIso
            (X := G.simplicialResolution.obj Y) (n := op ⦋0⦌)).hom ≫
          (G.ε.app Y : (G.simplicialResolution.obj Y) _⦋0⦌ ⟶ Y)) =
      (_root_.SimplicialObject.opFunctor.obj (G.simplicialResolution.obj Y)).map g₂.op ≫
        ((_root_.SimplicialObject.opObjIso
            (X := G.simplicialResolution.obj Y) (n := op ⦋0⦌)).hom ≫
          (G.ε.app Y : (G.simplicialResolution.obj Y) _⦋0⦌ ⟶ Y)) := by
  let X := G.simplicialResolution.obj Y
  let εY : X.obj (op ⦋0⦌) ⟶ Y := G.ε.app Y
  let iso0 : (_root_.SimplicialObject.opFunctor.obj X).obj (op ⦋0⦌) ≅ X.obj (op ⦋0⦌) :=
    _root_.SimplicialObject.opObjIso
  let isoi : (_root_.SimplicialObject.opFunctor.obj X).obj (op i) ≅ X.obj (op i) :=
    _root_.SimplicialObject.opObjIso
  rw [_root_.SimplicialObject.opFunctor_obj_map, _root_.SimplicialObject.opFunctor_obj_map]
  change (isoi.hom ≫ X.map (SimplexCategory.rev.map g₁).op ≫ iso0.inv) ≫ (iso0.hom ≫ εY) =
    (isoi.hom ≫ X.map (SimplexCategory.rev.map g₂).op ≫ iso0.inv) ≫ (iso0.hom ≫ εY)
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  congr 1
  exact G.simplicialResolution_vertex_comp_ε Y (SimplexCategory.rev.obj i)
    (SimplexCategory.rev.map g₁) (SimplexCategory.rev.map g₂)

/-- Orientation-reversed augmented comonad simplicial resolution `D ⥤ SimplicialObject.Augmented D`,
exchanging initial and final faces via `_root_.SimplicialObject.opFunctor`. -/
@[expose] noncomputable def opAugmentedSimplicialResolution (G : _root_.CategoryTheory.Comonad D) :
    D ⥤ SimplicialObject.Augmented D where
  obj Y :=
    (_root_.SimplicialObject.opFunctor.obj (G.simplicialResolution.obj Y)).augment Y
      ((_root_.SimplicialObject.opObjIso
          (X := G.simplicialResolution.obj Y) (n := op ⦋0⦌)).hom ≫
        (G.ε.app Y : (G.simplicialResolution.obj Y) _⦋0⦌ ⟶ Y))
      (opSimplicialResolution_vertex_comp_eps G Y)
  map {Y₁ Y₂} f :=
    { left := _root_.SimplicialObject.opFunctor.map (G.simplicialResolution.map f)
      right := f
      w := by
        ext ⟨k⟩
        let X₁ := G.simplicialResolution.obj Y₁
        let X₂ := G.simplicialResolution.obj Y₂
        let Xop₁ := _root_.SimplicialObject.opFunctor.obj X₁
        let Xop₂ := _root_.SimplicialObject.opFunctor.obj X₂
        let ε₁ : X₁.obj (op ⦋0⦌) ⟶ Y₁ := G.ε.app Y₁
        let ε₂ : X₂.obj (op ⦋0⦌) ⟶ Y₂ := G.ε.app Y₂
        let iso₁0 : Xop₁.obj (op ⦋0⦌) ≅ X₁.obj (op ⦋0⦌) := _root_.SimplicialObject.opObjIso
        let iso₂0 : Xop₂.obj (op ⦋0⦌) ≅ X₂.obj (op ⦋0⦌) := _root_.SimplicialObject.opObjIso
        let iso₁k : Xop₁.obj (op k) ≅ X₁.obj (op k) := _root_.SimplicialObject.opObjIso
        let iso₂k : Xop₂.obj (op k) ≅ X₂.obj (op k) := _root_.SimplicialObject.opObjIso
        let φ : X₁ ⟶ X₂ := G.simplicialResolution.map f
        change (_root_.SimplicialObject.opFunctor.map φ).app (op k) ≫
            (Xop₂.map (SimplexCategory.const ⦋0⦌ k 0).op ≫ (iso₂0.hom ≫ ε₂)) =
          (Xop₁.map (SimplexCategory.const ⦋0⦌ k 0).op ≫ (iso₁0.hom ≫ ε₁)) ≫ f
        rw [_root_.SimplicialObject.opFunctor_map_app, _root_.SimplicialObject.opFunctor_obj_map,
          _root_.SimplicialObject.opFunctor_obj_map]
        change (iso₁k.hom ≫ φ.app (op k) ≫ iso₂k.inv) ≫
            ((iso₂k.hom ≫ X₂.map _ ≫ iso₂0.inv) ≫ (iso₂0.hom ≫ ε₂)) =
          ((iso₁k.hom ≫ X₁.map _ ≫ iso₁0.inv) ≫ (iso₁0.hom ≫ ε₁)) ≫ f
        simp only [Category.assoc, Iso.inv_hom_id_assoc]
        rw [← Category.assoc (φ.app _), ← φ.naturality, Category.assoc]
        congr 2
        exact G.ε.naturality f }
  map_id Y := by
    apply SimplicialObject.Augmented.hom_ext
    · change _root_.SimplicialObject.opFunctor.map (G.simplicialResolution.map (𝟙 Y)) =
        𝟙 (_root_.SimplicialObject.opFunctor.obj (G.simplicialResolution.obj Y))
      rw [G.simplicialResolution.map_id, _root_.SimplicialObject.opFunctor.map_id]
    · rfl
  map_comp f g := by
    apply SimplicialObject.Augmented.hom_ext
    · change _root_.SimplicialObject.opFunctor.map (G.simplicialResolution.map (f ≫ g)) =
        _root_.SimplicialObject.opFunctor.map (G.simplicialResolution.map f) ≫
          _root_.SimplicialObject.opFunctor.map (G.simplicialResolution.map g)
      rw [G.simplicialResolution.map_comp, _root_.SimplicialObject.opFunctor.map_comp]
    · rfl

/-- Underlying simplicial object of `(opAugmentedSimplicialResolution G).obj Y`. -/
@[simp, grind =]
lemma opAugmentedSimplicialResolution_obj_left (G : _root_.CategoryTheory.Comonad D) (Y : D) :
    ((opAugmentedSimplicialResolution G).obj Y).left =
      _root_.SimplicialObject.opFunctor.obj (G.simplicialResolution.obj Y) := rfl

/-- Augmentation target object of `(opAugmentedSimplicialResolution G).obj Y`. -/
@[simp, grind =]
lemma opAugmentedSimplicialResolution_obj_right (G : _root_.CategoryTheory.Comonad D) (Y : D) :
    ((opAugmentedSimplicialResolution G).obj Y).right = Y := rfl

private lemma opAugmentedSimplicialResolution_obj_hom_app_zero
    (G : _root_.CategoryTheory.Comonad D) (Y : D) :
    ((opAugmentedSimplicialResolution G).obj Y).hom.app (op ⦋0⦌) =
      (_root_.SimplicialObject.opObjIso
          (X := G.simplicialResolution.obj Y) (n := op ⦋0⦌)).hom ≫
        (G.ε.app Y : (G.simplicialResolution.obj Y) _⦋0⦌ ⟶ Y) :=
  SimplicialObject.augment_hom_zero _ Y _ (opSimplicialResolution_vertex_comp_eps G Y)

private lemma opObjIso_conj_comp {X : SimplicialObject D} {n m k : ℕ}
    (h : X _⦋n⦌ ⟶ X _⦋m⦌) (g : X _⦋m⦌ ⟶ X _⦋k⦌) :
    ((_root_.SimplicialObject.opObjIso (X := X) (n := op ⦋n⦌)).hom ≫ h ≫
        (_root_.SimplicialObject.opObjIso (X := X) (n := op ⦋m⦌)).inv) ≫
      ((_root_.SimplicialObject.opObjIso (X := X) (n := op ⦋m⦌)).hom ≫ g ≫
        (_root_.SimplicialObject.opObjIso (X := X) (n := op ⦋k⦌)).inv) =
      (_root_.SimplicialObject.opObjIso (X := X) (n := op ⦋n⦌)).hom ≫ (h ≫ g) ≫
        (_root_.SimplicialObject.opObjIso (X := X) (n := op ⦋k⦌)).inv := by
  simp only [Category.assoc, Iso.inv_hom_id_assoc]

/-- For every Eilenberg–Moore `G`-coalgebra `A`, `A.a` and `coalgebraResolutionStep G A n` form an
`ExtraDegeneracy` on `(opAugmentedSimplicialResolution G).obj A.A` in `D`. -/
noncomputable def coalgebraOpExtraDegeneracy (G : _root_.CategoryTheory.Comonad D)
    (A : G.Coalgebra) :
    SimplicialObject.Augmented.ExtraDegeneracy
      ((opAugmentedSimplicialResolution G).obj A.A) where
  s' := (A.a : A.A ⟶ (G.simplicialResolution.obj A.A) _⦋0⦌) ≫
    (_root_.SimplicialObject.opObjIso (X := G.simplicialResolution.obj A.A) (n := op ⦋0⦌)).inv
  s n :=
    (_root_.SimplicialObject.opObjIso (X := G.simplicialResolution.obj A.A) (n := op ⦋n⦌)).hom ≫
      (coalgebraResolutionStep G A n :
        (G.simplicialResolution.obj A.A) _⦋n⦌ ⟶ (G.simplicialResolution.obj A.A) _⦋n + 1⦌) ≫
      (_root_.SimplicialObject.opObjIso
        (X := G.simplicialResolution.obj A.A) (n := op ⦋n + 1⦌)).inv
  s'_comp_ε := by
    let X := G.simplicialResolution.obj A.A
    let Xop := _root_.SimplicialObject.opFunctor.obj X
    let iso0 : Xop _⦋0⦌ ≅ X _⦋0⦌ := _root_.SimplicialObject.opObjIso
    let a0 : A.A ⟶ X _⦋0⦌ := A.a
    let εA : X _⦋0⦌ ⟶ A.A := G.ε.app A.A
    let εop : Xop _⦋0⦌ ⟶ A.A := ((opAugmentedSimplicialResolution G).obj A.A).hom.app (op ⦋0⦌)
    have hε : εop = iso0.hom ≫ εA := opAugmentedSimplicialResolution_obj_hom_app_zero G A.A
    change (a0 ≫ iso0.inv) ≫ εop = 𝟙 A.A
    rw [hε, Category.assoc, Iso.inv_hom_id_assoc]
    exact A.counit
  s₀_comp_δ₁ := by
    let X := G.simplicialResolution.obj A.A
    let Xop := _root_.SimplicialObject.opFunctor.obj X
    let iso0 : Xop _⦋0⦌ ≅ X _⦋0⦌ := _root_.SimplicialObject.opObjIso
    let iso1 : Xop _⦋1⦌ ≅ X _⦋1⦌ := _root_.SimplicialObject.opObjIso
    let a0 : A.A ⟶ X _⦋0⦌ := A.a
    let εA : X _⦋0⦌ ⟶ A.A := G.ε.app A.A
    let εop : Xop _⦋0⦌ ⟶ A.A := ((opAugmentedSimplicialResolution G).obj A.A).hom.app (op ⦋0⦌)
    have hε : εop = iso0.hom ≫ εA := opAugmentedSimplicialResolution_obj_hom_app_zero G A.A
    let h0 : X _⦋0⦌ ⟶ X _⦋1⦌ := coalgebraResolutionStep G A 0
    have hcomm : h0 ≫ X.δ 0 = εA ≫ a0 := coalgebraResolutionStep_zero_comp_delta_zero G A
    change (iso0.hom ≫ h0 ≫ iso1.inv) ≫ Xop.δ (1 : Fin 2) = εop ≫ (a0 ≫ iso0.inv)
    rw [hε, _root_.SimplicialObject.opFunctor_obj_δ, show (1 : Fin 2).rev = 0 from rfl,
      opObjIso_conj_comp h0 (X.δ 0), hcomm, Category.assoc, Category.assoc]
  s_comp_δ₀ n := by
    let X := G.simplicialResolution.obj A.A
    let Xop := _root_.SimplicialObject.opFunctor.obj X
    let ison : Xop _⦋n⦌ ≅ X _⦋n⦌ := _root_.SimplicialObject.opObjIso
    let ison1 : Xop _⦋n + 1⦌ ≅ X _⦋n + 1⦌ := _root_.SimplicialObject.opObjIso
    let hn : X _⦋n⦌ ⟶ X _⦋n + 1⦌ := coalgebraResolutionStep G A n
    have hlast : hn ≫ X.δ (Fin.last (n + 1)) = 𝟙 (X _⦋n⦌) :=
      coalgebraResolutionStep_comp_delta_last G A n
    change (ison.hom ≫ hn ≫ ison1.inv) ≫ Xop.δ (0 : Fin (n + 2)) = 𝟙 _
    rw [_root_.SimplicialObject.opFunctor_obj_δ, Fin.rev_zero,
      opObjIso_conj_comp hn (X.δ (Fin.last (n + 1))), hlast, Category.id_comp, Iso.hom_inv_id]
  s_comp_δ n i := by
    let X := G.simplicialResolution.obj A.A
    let Xop := _root_.SimplicialObject.opFunctor.obj X
    let ison : Xop _⦋n⦌ ≅ X _⦋n⦌ := _root_.SimplicialObject.opObjIso
    let ison1 : Xop _⦋n + 1⦌ ≅ X _⦋n + 1⦌ := _root_.SimplicialObject.opObjIso
    let ison2 : Xop _⦋n + 2⦌ ≅ X _⦋n + 2⦌ := _root_.SimplicialObject.opObjIso
    let hn : X _⦋n⦌ ⟶ X _⦋n + 1⦌ := coalgebraResolutionStep G A n
    let hn1 : X _⦋n + 1⦌ ⟶ X _⦋n + 2⦌ := coalgebraResolutionStep G A (n + 1)
    have hcomm : hn1 ≫ X.δ i.rev.castSucc = X.δ i.rev ≫ hn :=
      coalgebraResolutionStep_succ_comp_delta_castSucc G A n i.rev
    change (ison1.hom ≫ hn1 ≫ ison2.inv) ≫ Xop.δ i.succ = Xop.δ i ≫ (ison.hom ≫ hn ≫ ison1.inv)
    rw [_root_.SimplicialObject.opFunctor_obj_δ, _root_.SimplicialObject.opFunctor_obj_δ,
      Fin.rev_succ, opObjIso_conj_comp hn1 (X.δ i.rev.castSucc), opObjIso_conj_comp (X.δ i.rev) hn,
      hcomm]
  s_comp_σ n i := by
    let X := G.simplicialResolution.obj A.A
    let Xop := _root_.SimplicialObject.opFunctor.obj X
    let ison : Xop _⦋n⦌ ≅ X _⦋n⦌ := _root_.SimplicialObject.opObjIso
    let ison1 : Xop _⦋n + 1⦌ ≅ X _⦋n + 1⦌ := _root_.SimplicialObject.opObjIso
    let ison2 : Xop _⦋n + 2⦌ ≅ X _⦋n + 2⦌ := _root_.SimplicialObject.opObjIso
    let hn : X _⦋n⦌ ⟶ X _⦋n + 1⦌ := coalgebraResolutionStep G A n
    let hn1 : X _⦋n + 1⦌ ⟶ X _⦋n + 2⦌ := coalgebraResolutionStep G A (n + 1)
    have hcomm : hn ≫ X.σ i.rev.castSucc = X.σ i.rev ≫ hn1 :=
      coalgebraResolutionStep_comp_sigma_castSucc G A n i.rev
    change (ison.hom ≫ hn ≫ ison1.inv) ≫ Xop.σ i.succ = Xop.σ i ≫ (ison1.hom ≫ hn1 ≫ ison2.inv)
    rw [_root_.SimplicialObject.opFunctor_obj_σ, _root_.SimplicialObject.opFunctor_obj_σ,
      Fin.rev_succ, opObjIso_conj_comp hn (X.σ i.rev.castSucc), opObjIso_conj_comp (X.σ i.rev) hn1,
      hcomm]

/-- Every cofree object `G.obj Z` (`(G.cofree.obj Z).A`) carries a canonical extra degeneracy in
`D` on `(opAugmentedSimplicialResolution G).obj (G.obj Z)`. -/
noncomputable def cofreeObjOpExtraDegeneracy (G : _root_.CategoryTheory.Comonad D) (Z : D) :
    SimplicialObject.Augmented.ExtraDegeneracy
      ((opAugmentedSimplicialResolution G).obj (G.obj Z)) :=
  coalgebraOpExtraDegeneracy G (G.cofree.obj Z)

end Comonad

/-! ### Separating Example (`ModuleCat ℤ` at `ℤ / 2ℤ`) -/

section SeparatingExample

/-- The carrier `ModuleCat.of ℤ (ZMod 2)` is nontrivial (`0 ≠ 1`). -/
scoped instance instNontrivialModuleCatZModTwo : Nontrivial (ModuleCat.of ℤ (ZMod 2)) :=
  ⟨⟨(0 : ZMod 2), (1 : ZMod 2), by decide⟩⟩

/-- For `ModuleCat.free ℤ ⊣ forget (ModuleCat ℤ)` at `ℤ / 2ℤ`, the comonad counit
`ℤ^{(ℤ/2ℤ)} ⟶ ℤ / 2ℤ` has **no** `ℤ`-linear section in `ModuleCat ℤ`. -/
theorem isEmpty_splitEpi_freeForgetCounit_zmodTwo :
    IsEmpty (SplitEpi ((ModuleCat.adj ℤ).toComonad.ε.app (ModuleCat.of ℤ (ZMod 2)))) := by
  refine ⟨fun h ↦ ?_⟩
  let s : ZMod 2 →ₗ[ℤ] (ZMod 2 →₀ ℤ) := h.section_.hom
  let ε : (ZMod 2 →₀ ℤ) →ₗ[ℤ] ZMod 2 :=
    ((ModuleCat.adj ℤ).toComonad.ε.app (ModuleCat.of ℤ (ZMod 2))).hom
  have hs1 : ε (s (1 : ZMod 2)) = (1 : ZMod 2) :=
    LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h.id) (1 : ZMod 2)
  have h20 : (2 : ℤ) • (1 : ZMod 2) = 0 := by decide
  have h2 : (2 : ℤ) • s (1 : ZMod 2) = 0 := by rw [← s.map_smul, h20, s.map_zero]
  have hs0 : s (1 : ZMod 2) = 0 := by
    ext x
    have hx : ((2 : ℤ) • s (1 : ZMod 2)) x = (0 : ZMod 2 →₀ ℤ) x :=
      congrArg (fun f : ZMod 2 →₀ ℤ ↦ f x) h2
    rw [Finsupp.smul_apply, Finsupp.zero_apply, smul_eq_mul] at hx
    exact (mul_eq_zero.mp hx).resolve_left (by decide)
  rw [hs0, ε.map_zero] at hs1
  exact zero_ne_one hs1

/-- Consequently, the augmented comonad simplicial resolution of `ModuleCat.of ℤ (ZMod 2)` in
`ModuleCat ℤ` admits **no** `ExtraDegeneracy` before applying `forget`. -/
theorem isEmpty_extraDegeneracy_freeForgetResolution_zmodTwo :
    IsEmpty (SimplicialObject.Augmented.ExtraDegeneracy
      ((ModuleCat.adj ℤ).toComonad.augmentedSimplicialResolutionSimplicialResolution.obj
        (ModuleCat.of ℤ (ZMod 2)))) := by
  refine ⟨fun ed ↦ isEmpty_splitEpi_freeForgetCounit_zmodTwo.false ?_⟩
  let A := (ModuleCat.adj ℤ).toComonad.augmentedSimplicialResolutionSimplicialResolution.obj
    (ModuleCat.of ℤ (ZMod 2))
  refine { section_ := ed.s', id := ?_ }
  have h : (ed.s' : ModuleCat.of ℤ (ZMod 2) ⟶ A.left.obj (op ⦋0⦌)) ≫
      (A.hom.app (op ⦋0⦌) : A.left.obj (op ⦋0⦌) ⟶ ModuleCat.of ℤ (ZMod 2)) =
        𝟙 (ModuleCat.of ℤ (ZMod 2)) := ed.s'_comp_ε
  rwa [show (A.hom.app (op ⦋0⦌) : A.left.obj (op ⦋0⦌) ⟶ ModuleCat.of ℤ (ZMod 2)) =
      (ModuleCat.adj ℤ).toComonad.ε.app (ModuleCat.of ℤ (ZMod 2)) from
    (ModuleCat.adj ℤ).toComonad.augmentedSimplicialResolution_obj_hom_app_zero _] at h

/-- After applying `forget (ModuleCat ℤ)`, the augmented comonad simplicial resolution of
`ModuleCat.of ℤ (ZMod 2)` carries `Adjunction.simplicialResolutionExtraDegeneracy`. -/
noncomputable def freeForgetResolutionExtraDegeneracyZModTwo :
    SimplicialObject.Augmented.ExtraDegeneracy
      (((SimplicialObject.Augmented.whiskering (ModuleCat.{0} ℤ) (Type 0)).obj
          (forget (ModuleCat.{0} ℤ))).obj
        ((ModuleCat.adj ℤ).toComonad.augmentedSimplicialResolutionSimplicialResolution.obj
          (ModuleCat.of ℤ (ZMod 2)))) :=
  Adjunction.simplicialResolutionExtraDegeneracy (ModuleCat.adj ℤ) (ModuleCat.of ℤ (ZMod 2))

end SeparatingExample

end PaperLib.CategoryTheory
