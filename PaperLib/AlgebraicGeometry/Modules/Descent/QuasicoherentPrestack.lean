/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.Stack.Groupoid
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.AlgebraicGeometry.Sites.Proetale
public import TauCeti.AlgebraicGeometry.Descent.QuasicoherentSheaf.Basic

import TauCeti.AlgebraicGeometry.Descent.QuasicoherentSheaf.Prestack
import TauCeti.AlgebraicGeometry.Descent.QuasicoherentSheaf.Separated
import TauCeti.AlgebraicGeometry.Modules.Pullback.Flat

/-!
# The Fpqc Prestack of Quasi-Coherent Sheaves and Fpqc Conservativity

Let `qcohPseudofunctor : SchPseudofunctor.{u}` be the contravariant pseudofunctor sending each
scheme `S` to `QuasicoherentSheaf S` and each morphism `f : T ⟶ S` to
`QuasicoherentSheaf.pullback f` (defined as the full sub-pseudofunctor of `modulesPseudofunctor` cut
out by `isQuasicoherent`).

This module establishes the prestack and fpqc conservativity theory for `qcohPseudofunctor` and
`Scheme.Modules` across the big Grothendieck topologies on `Scheme`, unconditionally under standard
Lean axioms:
1. **Zariski and fpqc prestack theorems**: `modulesPseudofunctor` and `qcohPseudofunctor` are
   prestacks for `Scheme.zariskiTopology`; `qcohPseudofunctor` is a prestack for
   `Scheme.fpqcTopology` and every coarser topology `J ≤ Scheme.fpqcTopology` (including fppf,
   pro-étale, and étale), and its maximal-subgroupoid core `qcohPseudofunctor.corePseudofunctor` is
   a prestack in groupoids.
2. **Fpqc conservativity and exactness reflection**: along any fpqc covering family
   `{f_i : X_i ⟶ S}`, pullback of quasi-coherent modules reflects and preserves vanishing,
   epimorphisms, and isomorphisms unconditionally, reflects monomorphisms and exactness of
   `ShortComplex S.Modules` without flatness on `f_i`, and satisfies full `iff` conservativity for
   monomorphisms and short-complex exactness when every `f_i` is flat (shown sharp on `Spec ℤ`).

## Main definitions

* `PaperLib.AlgebraicGeometry.Modules.Descent.qcohPseudofunctorFullyFaithfulToDescentData`:
  full faithfulness of the comparison functor `qcohPseudofunctor.toDescentData f` along an fpqc
  covering family.

## Main results

* `PaperLib.AlgebraicGeometry.Modules.Descent.modulesPseudofunctor_isPrestackFor_ofArrows_iota`,
  `PaperLib.AlgebraicGeometry.Modules.Descent.instIsPrestackModulesPseudofunctorZariskiTopology`,
  `PaperLib.AlgebraicGeometry.Modules.Descent.instIsPrestackQcohPseudofunctorZariskiTopology`:
  Zariski prestack property of `modulesPseudofunctor` and `qcohPseudofunctor`.
* `PaperLib.AlgebraicGeometry.Modules.Descent.instIsPrestackQcohPseudofunctorFpqcTopology`,
  `PaperLib.AlgebraicGeometry.Modules.Descent.qcohPseudofunctor_isPrestack_of_le`,
  `PaperLib.AlgebraicGeometry.Modules.Descent.instIsPrestackQcohPseudofunctorFppfTopology`,
  `PaperLib.AlgebraicGeometry.Modules.Descent.instIsPrestackQcohPseudofunctorProetaleTopology`,
  `PaperLib.AlgebraicGeometry.Modules.Descent.instIsPrestackQcohPseudofunctorEtaleTopology`,
  `PaperLib.AlgebraicGeometry.Modules.Descent.qcohPseudofunctorFullyFaithfulToDescentData_def`:
  fpqc prestack property of `qcohPseudofunctor`, monotonicity to coarser topologies, and descent
  comparison.
* `PaperLib.AlgebraicGeometry.Modules.Descent.instIsPrestackInGroupoidsQcohCoreFpqcTopology`,
  `PaperLib.AlgebraicGeometry.Modules.Descent.qcohCorePseudofunctor_isPrestackInGroupoids_of_le`,
  `PaperLib.AlgebraicGeometry.Modules.Descent.instIsPrestackInGroupoidsQcohCoreFppfTopology`,
  `PaperLib.AlgebraicGeometry.Modules.Descent.instIsPrestackInGroupoidsQcohCoreProetaleTopology`,
  `PaperLib.AlgebraicGeometry.Modules.Descent.instIsPrestackInGroupoidsQcohCoreEtaleTopology`,
  `PaperLib.AlgebraicGeometry.Modules.Descent.instIsPrestackInGroupoidsQcohCoreZariskiTopology`:
  prestack-in-groupoids instances for `qcohPseudofunctor.corePseudofunctor`.
* `PaperLib.AlgebraicGeometry.Scheme.Modules.isZero_iff_of_fpqc`,
  `PaperLib.AlgebraicGeometry.Scheme.Modules.epi_iff_of_fpqc`,
  `PaperLib.AlgebraicGeometry.Scheme.Modules.isIso_iff_of_fpqc`,
  `PaperLib.AlgebraicGeometry.Scheme.Modules.mono_of_fpqc`,
  `PaperLib.AlgebraicGeometry.Scheme.Modules.mono_iff_of_fpqc`,
  `PaperLib.AlgebraicGeometry.Scheme.Modules.shortComplex_exact_of_fpqc`,
  `PaperLib.AlgebraicGeometry.Scheme.Modules.shortComplex_shortExact_of_fpqc`,
  `PaperLib.AlgebraicGeometry.Scheme.Modules.shortComplex_exact_iff_of_fpqc`,
  `PaperLib.AlgebraicGeometry.Scheme.Modules.shortComplex_shortExact_iff_of_fpqc`:
  fpqc conservativity and exactness reflection for `Scheme.Modules`.
* `PaperLib.AlgebraicGeometry.Scheme.Modules.exists_fpqc_cover_mono_not_forall_mono_pullback`:
  sharpness counterexample on `Spec ℤ` showing non-flat fpqc covers need not preserve
  monomorphisms.

## References

* [J. Giraud, *Cohomologie non abélienne*][giraud1971] (1971), Die Grundlehren der mathematischen
  Wissenschaften 179, Ch. I–II, MR344253.
* [A. Grothendieck and J. Dieudonné, *Éléments de géométrie algébrique: I. Le langage des
  schémas*][grothendieck-1971] (1971), Grundlehren der Mathematischen Wissenschaften 166, Ch. 0,
  §4–5; Ch. I, ISBN 978-3-540-05113-8.
* [B. Bhatt and P. Scholze, *The pro-étale topology for schemes*][proetale2015] (2015), Astérisque,
  99-201, Section 4.1, ISBN 978-2-85629-805-3, Zbl 1351.19001.
* [U. Görtz and T. Wedhorn, *Algebraic geometry II: cohomology of schemes*][goertz-wedhorn-2]
  (2023), Springer Studium Mathematik -- Master, Ch. 14, doi:10.1007/978-3-658-43031-3, ISBN
  978-3-658-43031-3, Zbl 7802900.

## Tags

quasi-coherent sheaf, fpqc descent, prestack, Zariski topology, conservativity
-/

public section

open CategoryTheory Bicategory Limits Opposite TopologicalSpace AlgebraicGeometry
open TauCeti.AlgebraicGeometry

universe v u

/-! ### 1. Zariski and Fpqc Prestack Theorems -/

namespace PaperLib.AlgebraicGeometry.Modules.Descent

open TauCeti.AlgebraicGeometry.Descent
open PaperLib.CategoryTheory.Pseudofunctor (corePseudofunctor IsPrestackInGroupoids)

noncomputable section

section ZariskiHomGlue

open Scheme.Modules Pseudofunctor.LocallyDiscreteOpToCat

variable {S : Scheme.{u}} {M N : S.Modules}
  {R : Sieve (Over.mk (𝟙 S))}
  {m : ∀ ⦃Z : Over S⦄ (g : Z ⟶ Over.mk (𝟙 S)), R g →
    ((Scheme.Modules.pullback Z.hom).obj M ⟶ (Scheme.Modules.pullback Z.hom).obj N)}

variable (m) in
private lemma zariski_m_congr {Z : Over S} {g g' : Z ⟶ Over.mk (𝟙 S)} (hg : R g) (hg' : R g') :
    m g hg = m g' hg' := by
  obtain rfl := Over.mkIdTerminal.hom_ext g g'
  rfl

variable (hR : R ∈ (Scheme.zariskiTopology.over S) (Over.mk (𝟙 S)))
  (hm : ∀ ⦃Z Z' : Over S⦄ (f : Z' ⟶ Z) (g : Z ⟶ Over.mk (𝟙 S)) (hg : R g),
    m (f ≫ g) (R.downward_closed hg f) = pullHom (F := modulesPseudofunctor) (M₁ := M) (M₂ := N)
      (f₁ := Z.hom) (f₂ := Z.hom) (m g hg) f.left Z'.hom Z'.hom (Over.w f) (Over.w f))

variable (m) in
private def zariskiFam (W : Over S) (z : Γ((Scheme.Modules.pullback W.hom).obj M, ⊤)) :
    Presieve.FamilyOfElements (N.bigPresheaf.presheaf ⋙ CategoryTheory.forget AddCommGrpCat)
      (R.pullback (Over.mkIdTerminal.from W)).arrows :=
  fun _ g hg ↦ (m (g ≫ Over.mkIdTerminal.from W) hg).app ⊤ (bigSectionsRestrict M g z)

include hm in
private lemma zariskiFam_compatible (W : Over S)
    (z : Γ((Scheme.Modules.pullback W.hom).obj M, ⊤)) : (zariskiFam m W z).Compatible := by
  rw [Presieve.compatible_iff_sieveCompatible]
  intro Z Z' g f hg
  have hfg : R (f ≫ g ≫ Over.mkIdTerminal.from W) := R.downward_closed hg f
  refine (congr(Hom.app $(zariski_m_congr m _ hfg) ⊤ (bigSectionsRestrict M (f ≫ g) z))).trans ?_
  refine (congr(Hom.app $(hm f _ hg) ⊤ _)).trans ?_
  rw [bigSectionsRestrict_comp]
  exact (bigSectionsRestrict_app f _ _).symm

include hR in
private lemma zariskiIsSheafFor (W : Over S) :
    Presieve.IsSheafFor (N.bigPresheaf.presheaf ⋙ CategoryTheory.forget AddCommGrpCat)
      (R.pullback (Over.mkIdTerminal.from W)).arrows := by
  have hsh : Presieve.IsSheaf (Scheme.zariskiTopology.over S)
      (N.bigPresheaf.presheaf ⋙ CategoryTheory.forget AddCommGrpCat.{u}) :=
    (isSheaf_iff_isSheaf_of_type _ _).1
      (Presheaf.isSheaf_comp_of_isSheaf _ _ _ (isSheaf_bigPresheaf_zariskiTopology N))
  exact hsh _ ((Scheme.zariskiTopology.over S).pullback_stable _ hR)

include hR hm in
private def zariskiGlue (W : Over S) (z : Γ((Scheme.Modules.pullback W.hom).obj M, ⊤)) :
    Γ((Scheme.Modules.pullback W.hom).obj N, ⊤) :=
  (zariskiIsSheafFor hR W).amalgamate (zariskiFam m W z) (zariskiFam_compatible hm W z)

private lemma bigSectionsRestrict_zariskiGlue (W : Over S)
    (z : Γ((Scheme.Modules.pullback W.hom).obj M, ⊤))
    {Z : Over S} (g : Z ⟶ W) (hg : R (g ≫ Over.mkIdTerminal.from W)) :
    bigSectionsRestrict N g (zariskiGlue hR hm W z) =
      (m (g ≫ Over.mkIdTerminal.from W) hg).app ⊤ (bigSectionsRestrict M g z) :=
  (zariskiIsSheafFor hR W).valid_glue (zariskiFam_compatible hm W z) g hg

private lemma eq_zariskiGlue (W : Over S) (z : Γ((Scheme.Modules.pullback W.hom).obj M, ⊤))
    (t : Γ((Scheme.Modules.pullback W.hom).obj N, ⊤))
    (ht : ∀ ⦃Z : Over S⦄ (g : Z ⟶ W) (hg : R (g ≫ Over.mkIdTerminal.from W)),
      bigSectionsRestrict N g t =
        (m (g ≫ Over.mkIdTerminal.from W) hg).app ⊤ (bigSectionsRestrict M g z)) :
    t = zariskiGlue hR hm W z :=
  (zariskiIsSheafFor hR W).isSeparatedFor.ext fun _ g hg ↦
    (ht g hg).trans (bigSectionsRestrict_zariskiGlue hR hm W z g hg).symm

private lemma zariskiGlue_add (W : Over S)
    (z z' : Γ((Scheme.Modules.pullback W.hom).obj M, ⊤)) :
    zariskiGlue hR hm W (z + z') = zariskiGlue hR hm W z + zariskiGlue hR hm W z' :=
  (eq_zariskiGlue hR hm W _ _ fun _ g hg ↦ by
    rw [map_add, map_add, map_add, bigSectionsRestrict_zariskiGlue,
      bigSectionsRestrict_zariskiGlue]).symm

private lemma zariskiGlue_smul (W : Over S) (r : Γ(W.left, ⊤))
    (z : Γ((Scheme.Modules.pullback W.hom).obj M, ⊤)) :
    zariskiGlue hR hm W (r • z) = r • zariskiGlue hR hm W z :=
  (eq_zariskiGlue hR hm W _ _ fun _ g hg ↦ by
    rw [map_smulₛₗ, map_smulₛₗ, Hom.app_smul, bigSectionsRestrict_zariskiGlue]).symm

private lemma bigSectionsRestrict_zariskiGlue_eq {W W' : Over S} (f : W' ⟶ W)
    (z : Γ((Scheme.Modules.pullback W.hom).obj M, ⊤)) :
    bigSectionsRestrict N f (zariskiGlue hR hm W z) =
      zariskiGlue hR hm W' (bigSectionsRestrict M f z) :=
  eq_zariskiGlue hR hm W' _ _ fun _ g hg ↦ by
    have hgf : R ((g ≫ f) ≫ Over.mkIdTerminal.from W) := by
      rwa [Over.mkIdTerminal.hom_ext ((g ≫ f) ≫ _) (g ≫ _)]
    rw [← bigSectionsRestrict_comp, bigSectionsRestrict_zariskiGlue hR hm W z (g ≫ f) hgf,
      bigSectionsRestrict_comp, zariski_m_congr m hgf hg]

private abbrev zariskiOpensOver (U : S.Opens) : Over S := Over.mk U.ι

variable (M) in
private def zariskiSectionsEquiv (U : S.Opens) :
    Γ(M, U) ≃ Γ((Scheme.Modules.pullback U.ι).obj M, ⊤) :=
  Equiv.ofBijective _ (bijective_pullbackSectionsLE_ι M U ⊤ rfl)

private lemma zariskiSectionsEquiv_apply (U : S.Opens) (s : Γ(M, U)) :
    zariskiSectionsEquiv M U s = U.ι.pullbackSectionsLE M U ⊤ (by simp) s :=
  rfl

private lemma zariskiSectionsEquiv_add (F : S.Modules) (U : S.Opens) (s s' : Γ(F, U)) :
    zariskiSectionsEquiv F U (s + s') = zariskiSectionsEquiv F U s + zariskiSectionsEquiv F U s' :=
  map_add (U.ι.pullbackSectionsLE F U ⊤ (by simp)) s s'

private lemma zariskiSectionsEquiv_smul (F : S.Modules) (U : S.Opens) (r : Γ(S, U))
    (s : Γ(F, U)) :
    zariskiSectionsEquiv F U (r • s) =
      (U.ι.appLE U ⊤ (by simp)).hom r • zariskiSectionsEquiv F U s :=
  map_smulₛₗ (U.ι.pullbackSectionsLE F U ⊤ (by simp)) r s

private def zariskiSectionsMap (U : S.Opens) (s : Γ(M, U)) : Γ(N, U) :=
  (zariskiSectionsEquiv N U).symm
    (zariskiGlue hR hm (zariskiOpensOver U) (zariskiSectionsEquiv M U s))

private lemma zariskiSectionsEquiv_sectionsMap (U : S.Opens) (s : Γ(M, U)) :
    zariskiSectionsEquiv N U (zariskiSectionsMap hR hm U s) =
      zariskiGlue hR hm (zariskiOpensOver U) (zariskiSectionsEquiv M U s) :=
  Equiv.apply_symm_apply _ _

private lemma bigSectionsRestrict_zariskiSectionsEquiv (F : S.Modules) {U U' : S.Opens}
    (i : U' ⟶ U) (s : Γ(F, U)) :
    bigSectionsRestrict F
        (Over.homMk (S.homOfLE i.le) (by simp) : zariskiOpensOver U' ⟶ zariskiOpensOver U)
        (zariskiSectionsEquiv F U s) =
      zariskiSectionsEquiv F U' (F.presheaf.map i.op s) := by
  rw [zariskiSectionsEquiv_apply, zariskiSectionsEquiv_apply, Scheme.Hom.pullbackSectionsLE_map]
  · exact bigSectionsRestrict_pullbackSectionsLE F _ U _ _ s
  · exact fun x _ ↦ i.le x.2

private lemma zariskiSectionsMap_add (U : S.Opens) (s s' : Γ(M, U)) :
    zariskiSectionsMap hR hm U (s + s') =
      zariskiSectionsMap hR hm U s + zariskiSectionsMap hR hm U s' :=
  (zariskiSectionsEquiv N U).injective (by
    rw [zariskiSectionsEquiv_add, zariskiSectionsEquiv_sectionsMap,
      zariskiSectionsEquiv_sectionsMap, zariskiSectionsEquiv_sectionsMap,
      zariskiSectionsEquiv_add, zariskiGlue_add])

private lemma zariskiSectionsMap_smul (U : S.Opens) (r : Γ(S, U)) (s : Γ(M, U)) :
    zariskiSectionsMap hR hm U (r • s) = r • zariskiSectionsMap hR hm U s :=
  (zariskiSectionsEquiv N U).injective (by
    rw [zariskiSectionsEquiv_smul, zariskiSectionsEquiv_sectionsMap,
      zariskiSectionsEquiv_sectionsMap, zariskiSectionsEquiv_smul, zariskiGlue_smul])

private lemma zariskiSectionsMap_map {U U' : S.Opens} (i : U' ⟶ U) (s : Γ(M, U)) :
    zariskiSectionsMap hR hm U' (M.presheaf.map i.op s) =
      N.presheaf.map i.op (zariskiSectionsMap hR hm U s) :=
  (zariskiSectionsEquiv N U').injective (by
    rw [zariskiSectionsEquiv_sectionsMap, ← bigSectionsRestrict_zariskiSectionsEquiv,
      ← bigSectionsRestrict_zariskiSectionsEquiv, zariskiSectionsEquiv_sectionsMap,
      bigSectionsRestrict_zariskiGlue_eq])

private def zariskiPresheafMap : M.presheaf ⟶ N.presheaf where
  app U := AddCommGrpCat.ofHom (AddMonoidHom.mk' (zariskiSectionsMap hR hm U.unop)
    (zariskiSectionsMap_add hR hm U.unop))
  naturality _ _ i := by
    ext s
    exact zariskiSectionsMap_map hR hm i.unop s

private def zariskiGlued : M ⟶ N :=
  ⟨PresheafOfModules.homMk (zariskiPresheafMap hR hm)
    fun U r s ↦ zariskiSectionsMap_smul hR hm U.unop r s⟩

private lemma zariskiGlued_app (U : S.Opens) (s : Γ(M, U)) :
    (zariskiGlued hR hm).app U s = zariskiSectionsMap hR hm U s :=
  rfl

private lemma pullback_map_zariskiGlued {Y : Over S} (g : Y ⟶ Over.mk (𝟙 S)) (hg : R g) :
    (Scheme.Modules.pullback Y.hom).map (zariskiGlued hR hm) = m g hg := by
  refine pullback_hom_ext fun U s ↦ ?_
  let V : Y.left.Opens := Y.hom ⁻¹ᵁ U
  let ιV : Over.mk (V.ι ≫ Y.hom) ⟶ Y := Over.homMk V.ι
  let c : Over.mk (V.ι ≫ Y.hom) ⟶ zariskiOpensOver U :=
    Over.homMk (Y.hom.resLE U V le_rfl) (Scheme.Hom.resLE_comp_ι _ _)
  have hc : R (c ≫ Over.mkIdTerminal.from (zariskiOpensOver U)) := by
    rw [Over.mkIdTerminal.hom_ext (c ≫ _) (ιV ≫ g)]
    exact R.downward_closed hg ιV
  have hV : ⊤ ≤ (V.ι ≫ Y.hom) ⁻¹ᵁ U := by simp [V]
  apply (bijective_bigSectionsRestrictLE_ι N Y.hom V).injective
  have h₁ : bigSectionsRestrictLE N V.ι rfl V ⊤ (by simp)
      (((Scheme.Modules.pullback Y.hom).map (zariskiGlued hR hm)).app V
        (Y.hom.pullbackSections M U s)) =
      (m _ hc).app ⊤ ((V.ι ≫ Y.hom).pullbackSectionsLE M U ⊤ hV s) := by
    rw [Scheme.Hom.pullbackSections_naturality, ← Scheme.Hom.pullbackSectionsLE_self,
      bigSectionsRestrictLE_pullbackSectionsLE N V.ι rfl U V ⊤ le_rfl _ hV]
    refine (bigSectionsRestrict_pullbackSectionsLE N c U (by simp) hV _).symm.trans ?_
    refine (congrArg (bigSectionsRestrict N c)
      (zariskiSectionsEquiv_sectionsMap hR hm U s)).trans ?_
    refine (bigSectionsRestrict_zariskiGlue hR hm _ _ c hc).trans ?_
    exact congrArg _ (bigSectionsRestrict_pullbackSectionsLE M c U _ hV s)
  have h₂ : bigSectionsRestrictLE N V.ι rfl V ⊤ (by simp)
      ((m g hg).app V (Y.hom.pullbackSections M U s)) =
      (m _ hc).app ⊤ ((V.ι ≫ Y.hom).pullbackSectionsLE M U ⊤ hV s) := by
    rw [bigSectionsRestrictLE_app, ← Scheme.Hom.pullbackSectionsLE_self,
      bigSectionsRestrictLE_pullbackSectionsLE M V.ι rfl U V ⊤ le_rfl _ hV]
    have := hm ιV g hg
    exact congr(Hom.app $((this.symm.trans (zariski_m_congr m _ hc))) ⊤ _)
  exact h₁.trans h₂.symm

private lemma zariskiSectionsEquiv_app_eq_glue (φ : M ⟶ N)
    (hφ : ∀ ⦃Z : Over S⦄ (g : Z ⟶ Over.mk (𝟙 S)) (hg : R g),
      (Scheme.Modules.pullback Z.hom).map φ = m g hg)
    (U : S.Opens) (s : Γ(M, U)) :
    zariskiSectionsEquiv N U (φ.app U s) =
      zariskiGlue hR hm (zariskiOpensOver U) (zariskiSectionsEquiv M U s) :=
  eq_zariskiGlue hR hm (zariskiOpensOver U) (zariskiSectionsEquiv M U s)
    (zariskiSectionsEquiv N U (φ.app U s)) fun Z g hg ↦ by
    have hU : ⊤ ≤ U.ι ⁻¹ᵁ U := (Scheme.Opens.ι_preimage_self U).ge
    have hZ : ⊤ ≤ Z.hom ⁻¹ᵁ U := by
      rw [← Over.w g]
      exact fun z _ ↦ (g.left z).2
    have h₁ := bigSectionsRestrict_pullbackSectionsLE N g U hU hZ (φ.app U s)
    have h₂ := bigSectionsRestrict_pullbackSectionsLE M g U hU hZ s
    have h₃ := Scheme.Hom.pullbackSectionsLE_naturality Z.hom M U ⊤ hZ φ s
    rw [hφ _ hg] at h₃
    exact h₁.trans (h₃.symm.trans (congrArg _ h₂.symm))

include hR hm in
private lemma existsUnique_pullback_map_eq_of_mem_zariskiTopology :
    ∃! φ : M ⟶ N, ∀ ⦃Z : Over S⦄ (g : Z ⟶ Over.mk (𝟙 S)) (hg : R g),
      (Scheme.Modules.pullback Z.hom).map φ = m g hg := by
  refine ⟨zariskiGlued hR hm, fun _ g hg ↦ pullback_map_zariskiGlued hR hm g hg, fun φ hφ ↦ ?_⟩
  refine Scheme.Modules.hom_ext _ _ fun U ↦ ?_
  ext s
  apply (zariskiSectionsEquiv N U).injective
  rw [zariskiSectionsEquiv_app_eq_glue hR hm φ hφ, zariskiGlued_app,
    zariskiSectionsEquiv_sectionsMap]

end ZariskiHomGlue

private lemma modulesPseudofunctor_isPrestack_zariskiTopology :
    modulesPseudofunctor.{u}.IsPrestack Scheme.zariskiTopology :=
  Pseudofunctor.IsPrestack.of_isPrestackFor fun S R hR ↦ by
    rw [Pseudofunctor.isPrestackFor_iff_isSheafFor]
    intro M N x hx
    have hR' : (Sieve.overEquiv _).symm R ∈
        (Scheme.zariskiTopology.over S) (Over.mk (𝟙 S)) := by
      rwa [GrothendieckTopology.mem_over_iff, OrderIso.apply_symm_apply]
    let e := modulesPseudofunctor.presheafHomObjHomEquiv (M := M) (N := N)
    have key (ψ : M ⟶ N) : x.IsAmalgamation (e ψ) ↔
        ∀ ⦃Z : Over S⦄ (g : Z ⟶ Over.mk (𝟙 S)) (hg : _),
          (Scheme.Modules.pullback Z.hom).map ψ = x g hg :=
      forall_congr' fun _ ↦ forall_congr' fun g ↦ forall_congr' fun _ ↦ by
        rw [Pseudofunctor.presheafHom_map_presheafHomObjHomEquiv]; rfl
    obtain ⟨φ, hφ, huniq⟩ := existsUnique_pullback_map_eq_of_mem_zariskiTopology
      (m := fun _ g hg ↦ x g hg) hR' fun _ _ f g hg ↦ hx.to_sieveCompatible g f hg
    refine ⟨e φ, (key φ).2 hφ, fun y hy ↦ ?_⟩
    obtain ⟨ψ, rfl⟩ := e.surjective y
    exact congrArg e (huniq ψ ((key ψ).1 hy))

/-- For any open cover `(U i)` of a scheme `S`, the pullback pseudofunctor `modulesPseudofunctor`
of `𝒪`-modules is a prestack for the family of open inclusions `(U i).ι : U i ⟶ S`: module
morphisms glue uniquely along open covers without any quasi-coherence assumption. -/
theorem modulesPseudofunctor_isPrestackFor_ofArrows_iota {S : Scheme.{u}} {ι : Type v}
    {U : ι → S.Opens} (hU : TopologicalSpace.IsOpenCover U) :
    modulesPseudofunctor.IsPrestackFor
      (Presieve.ofArrows (fun i ↦ (U i).toScheme) (fun i ↦ (U i).ι)) := by
  have : modulesPseudofunctor.{u}.IsPrestack Scheme.zariskiTopology :=
    modulesPseudofunctor_isPrestack_zariskiTopology
  let R₀ : Presieve S :=
    Presieve.ofArrows (fun V : Set.range U ↦ V.1.toScheme) (fun V ↦ V.1.ι)
  have hR₀ : R₀ ∈ (Scheme.precoverage @IsOpenImmersion).coverings S := by
    rw [Scheme.ofArrows_mem_precoverage_iff]
    refine ⟨fun x ↦ ?_, fun _ ↦ inferInstance⟩
    have hx : x ∈ ⨆ i, U i := hU.iSup_eq_top ▸ trivial
    obtain ⟨i, hxi⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
    exact ⟨⟨U i, i, rfl⟩, ⟨x, hxi⟩, rfl⟩
  have hsieve : Sieve.generate (Presieve.ofArrows (fun i ↦ (U i).toScheme) (fun i ↦ (U i).ι)) =
      Sieve.generate R₀ := by
    refine le_antisymm ((Sieve.generate_le_iff _ _).mpr ?_) ((Sieve.generate_le_iff _ _).mpr ?_)
    · rintro W _ ⟨i⟩
      exact ⟨(U i).toScheme, 𝟙 _, (U i).ι,
        Presieve.ofArrows.mk (⟨U i, i, rfl⟩ : Set.range U), Category.id_comp _⟩
    · rintro W _ ⟨⟨_, i, rfl⟩⟩
      exact ⟨(U i).toScheme, 𝟙 _, (U i).ι, Presieve.ofArrows.mk i, Category.id_comp _⟩
  refine modulesPseudofunctor.isPrestackFor (J := Scheme.zariskiTopology) _ ?_
  rw [hsieve]
  exact Precoverage.generate_mem_toGrothendieck hR₀

/-- **Zariski Prestack Theorem for `𝒪`-Modules.** The pullback pseudofunctor `modulesPseudofunctor`
sending a scheme `S` to `S.Modules` is a prestack for the big Zariski topology on `Scheme`. -/
scoped instance instIsPrestackModulesPseudofunctorZariskiTopology :
    modulesPseudofunctor.{u}.IsPrestack Scheme.zariskiTopology :=
  modulesPseudofunctor_isPrestack_zariskiTopology

/-- **Zariski Prestack Theorem for Quasi-Coherent Sheaves.** The full sub-pseudofunctor
`qcohPseudofunctor` of quasi-coherent `𝒪`-modules is a prestack for `Scheme.zariskiTopology`. -/
scoped instance instIsPrestackQcohPseudofunctorZariskiTopology :
    qcohPseudofunctor.{u}.IsPrestack Scheme.zariskiTopology :=
  PaperLib.CategoryTheory.Pseudofunctor.ObjectProperty.instIsPrestackFullsubcategory
    isQuasicoherent Scheme.zariskiTopology

/-- **Fpqc Prestack Theorem for Quasi-Coherent Sheaves.** The contravariant pseudofunctor
`qcohPseudofunctor` sending a scheme `S` to `QuasicoherentSheaf S` is a prestack for
`Scheme.fpqcTopology`: for every pair of quasi-coherent `𝒪_S`-modules `M` and `N`, the presheaf
`qcohPseudofunctor.presheafHom M N` on `Over S` is a sheaf for `Scheme.fpqcTopology.over S`. -/
scoped instance instIsPrestackQcohPseudofunctorFpqcTopology :
    qcohPseudofunctor.{u}.IsPrestack Scheme.fpqcTopology :=
  qcohPseudofunctor_isPrestack_fpqcTopology

/-- For every Grothendieck topology `J ≤ Scheme.fpqcTopology` on `Scheme`, the pseudofunctor
`qcohPseudofunctor` of quasi-coherent modules is a prestack for `J`. -/
theorem qcohPseudofunctor_isPrestack_of_le {J : GrothendieckTopology Scheme.{u}}
    (hJ : J ≤ Scheme.fpqcTopology) : qcohPseudofunctor.{u}.IsPrestack J :=
  PaperLib.CategoryTheory.Pseudofunctor.IsPrestack.of_le (F := qcohPseudofunctor.{u}) hJ

/-- `qcohPseudofunctor` is a prestack for the big fppf topology on `Scheme`. -/
scoped instance instIsPrestackQcohPseudofunctorFppfTopology :
    qcohPseudofunctor.{u}.IsPrestack Scheme.fppfTopology :=
  qcohPseudofunctor_isPrestack_of_le Scheme.fppfTopology_le_fpqcTopology

/-- `qcohPseudofunctor` is a prestack for the big pro-étale topology on `Scheme`. -/
scoped instance instIsPrestackQcohPseudofunctorProetaleTopology :
    qcohPseudofunctor.{u}.IsPrestack Scheme.proetaleTopology :=
  qcohPseudofunctor_isPrestack_of_le Scheme.proetaleTopology_le_fpqcTopology

/-- `qcohPseudofunctor` is a prestack for the big étale topology on `Scheme`. -/
scoped instance instIsPrestackQcohPseudofunctorEtaleTopology :
    qcohPseudofunctor.{u}.IsPrestack Scheme.etaleTopology :=
  qcohPseudofunctor_isPrestack_of_le
    (Scheme.etaleTopology_le_proetaleTopology.trans Scheme.proetaleTopology_le_fpqcTopology)

/-- For every fpqc covering family `{f_i : X_i ⟶ S}` of a scheme `S`, the comparison functor
`qcohPseudofunctor.toDescentData f` from quasi-coherent `𝒪_S`-modules to descent data along `f` is
fully faithful. -/
def qcohPseudofunctorFullyFaithfulToDescentData {S : Scheme.{u}} {ι : Type v}
    {X : ι → Scheme.{u}} (f : ∀ i, X i ⟶ S) (hf : Sieve.ofArrows X f ∈ Scheme.fpqcTopology S) :
    (qcohPseudofunctor.toDescentData f).FullyFaithful :=
  qcohPseudofunctor.fullyFaithfulToDescentData f hf

/-- Definitional unfolding of `qcohPseudofunctorFullyFaithfulToDescentData` as
`qcohPseudofunctor.fullyFaithfulToDescentData`. -/
theorem qcohPseudofunctorFullyFaithfulToDescentData_def {S : Scheme.{u}} {ι : Type v}
    {X : ι → Scheme.{u}} (f : ∀ i, X i ⟶ S) (hf : Sieve.ofArrows X f ∈ Scheme.fpqcTopology S) :
    qcohPseudofunctorFullyFaithfulToDescentData f hf =
      qcohPseudofunctor.fullyFaithfulToDescentData f hf := by
  rfl

/-- The maximal subgroupoid core `qcohPseudofunctor.corePseudofunctor` is a prestack in groupoids
for `Scheme.fpqcTopology`. -/
scoped instance instIsPrestackInGroupoidsQcohCoreFpqcTopology :
    IsPrestackInGroupoids (corePseudofunctor qcohPseudofunctor.{u}) Scheme.fpqcTopology :=
  inferInstance

/-- For every Grothendieck topology `J ≤ Scheme.fpqcTopology` on `Scheme`, the maximal subgroupoid
core `qcohPseudofunctor.corePseudofunctor` is a prestack in groupoids for `J`. -/
theorem qcohCorePseudofunctor_isPrestackInGroupoids_of_le {J : GrothendieckTopology Scheme.{u}}
    (hJ : J ≤ Scheme.fpqcTopology) :
    IsPrestackInGroupoids (corePseudofunctor qcohPseudofunctor.{u}) J :=
  PaperLib.CategoryTheory.Pseudofunctor.IsPrestackInGroupoids.of_le
    (F := corePseudofunctor qcohPseudofunctor.{u}) hJ

/-- `qcohPseudofunctor.corePseudofunctor` is a prestack in groupoids for `Scheme.fppfTopology`. -/
scoped instance instIsPrestackInGroupoidsQcohCoreFppfTopology :
    IsPrestackInGroupoids (corePseudofunctor qcohPseudofunctor.{u}) Scheme.fppfTopology :=
  inferInstance

/-- `qcohPseudofunctor.corePseudofunctor` is a prestack in groupoids for
`Scheme.proetaleTopology`. -/
scoped instance instIsPrestackInGroupoidsQcohCoreProetaleTopology :
    IsPrestackInGroupoids (corePseudofunctor qcohPseudofunctor.{u}) Scheme.proetaleTopology :=
  inferInstance

/-- `qcohPseudofunctor.corePseudofunctor` is a prestack in groupoids for `Scheme.etaleTopology`. -/
scoped instance instIsPrestackInGroupoidsQcohCoreEtaleTopology :
    IsPrestackInGroupoids (corePseudofunctor qcohPseudofunctor.{u}) Scheme.etaleTopology :=
  inferInstance

/-- `qcohPseudofunctor.corePseudofunctor` is a prestack in groupoids for
`Scheme.zariskiTopology`. -/
scoped instance instIsPrestackInGroupoidsQcohCoreZariskiTopology :
    IsPrestackInGroupoids (corePseudofunctor qcohPseudofunctor.{u}) Scheme.zariskiTopology :=
  inferInstance

end

end PaperLib.AlgebraicGeometry.Modules.Descent

/-! ### 2. Fpqc Conservativity of Vanishing, Monomorphisms, Epimorphisms, and Exactness -/

section SchemeModules

open Scheme.Modules hiding pullback

namespace PaperLib.AlgebraicGeometry.Scheme.Modules

noncomputable section

/-- **Fpqc Conservativity of Vanishing.** A quasi-coherent `𝒪_S`-module `M` is a zero object in
`S.Modules` if and only if every pullback `(Scheme.Modules.pullback (f i)).obj M` along an fpqc
covering family `f : ∀ i, X i ⟶ S` is a zero object. -/
theorem isZero_iff_of_fpqc {S : Scheme.{u}} {M : S.Modules} [M.IsQuasicoherent]
    {ι : Type v} {X : ι → Scheme.{u}} (f : ∀ i, X i ⟶ S)
    (hf : Sieve.ofArrows X f ∈ Scheme.fpqcTopology S) :
    Limits.IsZero M ↔ ∀ i, Limits.IsZero ((Scheme.Modules.pullback (f i)).obj M) := by
  refine ⟨fun hM i ↦ (Scheme.Modules.pullback (f i)).map_isZero hM, fun h ↦ ?_⟩
  rw [Limits.IsZero.iff_id_eq_zero]
  refine Hom.ext_of_fpqc (𝟙 M) 0 f hf fun i ↦ ?_
  rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_zero]
  exact (Limits.IsZero.iff_id_eq_zero _).mp (h i)

/-- **Fpqc Conservativity of Epimorphisms.** A morphism `φ : M ⟶ N` of quasi-coherent `𝒪_S`-modules
is an epimorphism in `S.Modules` if and only if every pullback
`(Scheme.Modules.pullback (f i)).map φ` along an fpqc covering family `f : ∀ i, X i ⟶ S` is an
epimorphism. -/
theorem epi_iff_of_fpqc {S : Scheme.{u}} {M N : S.Modules}
    [M.IsQuasicoherent] [N.IsQuasicoherent] (φ : M ⟶ N)
    {ι : Type v} {X : ι → Scheme.{u}} (f : ∀ i, X i ⟶ S)
    (hf : Sieve.ofArrows X f ∈ Scheme.fpqcTopology S) :
    Epi φ ↔ ∀ i, Epi ((Scheme.Modules.pullback (f i)).map φ) := by
  refine ⟨fun _ _ ↦ inferInstance, fun h ↦ ?_⟩
  have : (cokernel φ).IsQuasicoherent := isQuasicoherent_cokernel φ
  refine Abelian.epi_of_cokernel_π_eq_zero φ (Hom.ext_of_fpqc (cokernel.π φ) 0 f hf fun i ↦ ?_)
  have := h i
  rw [CategoryTheory.Functor.map_zero, ← cancel_epi ((Scheme.Modules.pullback (f i)).map φ),
    ← CategoryTheory.Functor.map_comp, cokernel.condition, CategoryTheory.Functor.map_zero,
    Limits.comp_zero]

/-- **Fpqc Conservativity of Isomorphisms.** A morphism `φ : M ⟶ N` of quasi-coherent `𝒪_S`-modules
is an isomorphism in `S.Modules` if and only if every pullback
`(Scheme.Modules.pullback (f i)).map φ` along an fpqc covering family `f : ∀ i, X i ⟶ S` is an
isomorphism. -/
theorem isIso_iff_of_fpqc {S : Scheme.{u}} {M N : S.Modules}
    [M.IsQuasicoherent] [N.IsQuasicoherent] (φ : M ⟶ N)
    {ι : Type v} {X : ι → Scheme.{u}} (f : ∀ i, X i ⟶ S)
    (hf : Sieve.ofArrows X f ∈ Scheme.fpqcTopology S) :
    IsIso φ ↔ ∀ i, IsIso ((Scheme.Modules.pullback (f i)).map φ) :=
  ⟨fun _ _ ↦ inferInstance, Hom.isIso_of_fpqc φ f hf⟩

/-- **Fpqc Reflection of Monomorphisms.** A morphism `φ : M ⟶ N` out of a quasi-coherent
`𝒪_S`-module `M` (with no quasi-coherence assumption on `N` and no flatness assumption on `f i`) is
a monomorphism in `S.Modules` whenever every pullback `(Scheme.Modules.pullback (f i)).map φ` along
an fpqc covering family `f : ∀ i, X i ⟶ S` is a monomorphism. -/
theorem mono_of_fpqc {S : Scheme.{u}} {M N : S.Modules} [M.IsQuasicoherent] (φ : M ⟶ N)
    {ι : Type v} {X : ι → Scheme.{u}} (f : ∀ i, X i ⟶ S)
    (hf : Sieve.ofArrows X f ∈ Scheme.fpqcTopology S)
    (h : ∀ i, Mono ((Scheme.Modules.pullback (f i)).map φ)) : Mono φ :=
  Abelian.mono_of_kernel_ι_eq_zero φ (Hom.ext_of_fpqc (kernel.ι φ) 0 f hf fun i ↦ by
    have := h i
    rw [CategoryTheory.Functor.map_zero, ← cancel_mono ((Scheme.Modules.pullback (f i)).map φ),
      ← CategoryTheory.Functor.map_comp, kernel.condition, CategoryTheory.Functor.map_zero,
      Limits.zero_comp])

/-- **Fpqc Conservativity of Monomorphisms.** Along an fpqc covering family `f : ∀ i, X i ⟶ S`
whose legs `f i` are flat, a morphism `φ : M ⟶ N` of quasi-coherent `𝒪_S`-modules is a monomorphism
if and only if every pullback `(Scheme.Modules.pullback (f i)).map φ` is a monomorphism. -/
theorem mono_iff_of_fpqc {S : Scheme.{u}} {M N : S.Modules}
    [M.IsQuasicoherent] [N.IsQuasicoherent] (φ : M ⟶ N)
    {ι : Type v} {X : ι → Scheme.{u}} (f : ∀ i, X i ⟶ S) [∀ i, Flat (f i)]
    (hf : Sieve.ofArrows X f ∈ Scheme.fpqcTopology S) :
    Mono φ ↔ ∀ i, Mono ((Scheme.Modules.pullback (f i)).map φ) :=
  ⟨fun _ i ↦ (f i).mono_pullback_map_of_flat φ, mono_of_fpqc φ f hf⟩

/-- **Fpqc Reflection of Exactness.** A short complex `C` in `S.Modules` with `C.X₁` and `C.X₂`
quasi-coherent (with no quasi-coherence assumption on `C.X₃` and no flatness assumption on `f i`)
is exact whenever every pullback `C.map (Scheme.Modules.pullback (f i))` along an fpqc covering
family `f : ∀ i, X i ⟶ S` is exact. -/
theorem shortComplex_exact_of_fpqc {S : Scheme.{u}} (C : ShortComplex S.Modules)
    [C.X₁.IsQuasicoherent] [C.X₂.IsQuasicoherent]
    {ι : Type v} {X : ι → Scheme.{u}} (f : ∀ i, X i ⟶ S)
    (hf : Sieve.ofArrows X f ∈ Scheme.fpqcTopology S)
    (h : ∀ i, (C.map (Scheme.Modules.pullback (f i))).Exact) : C.Exact := by
  rw [C.exact_iff_mono_cokernel_desc]
  have : (cokernel C.f).IsQuasicoherent := isQuasicoherent_cokernel C.f
  refine mono_of_fpqc (cokernel.desc C.f C.g C.zero) f hf fun i ↦ ?_
  let F := Scheme.Modules.pullback (f i)
  have hdesc : (PreservesCokernel.iso F C.f).inv ≫ F.map (cokernel.desc C.f C.g C.zero) =
      cokernel.desc (C.map F).f (C.map F).g (C.map F).zero := by
    rw [PreservesCokernel.iso_inv, ← cancel_epi (cokernel.π (F.map C.f)),
      π_comp_cokernelComparison_assoc, ← F.map_comp, cokernel.π_desc]
    exact (cokernel.π_desc (C.map F).f (C.map F).g (C.map F).zero).symm
  have : Mono (cokernel.desc (C.map F).f (C.map F).g (C.map F).zero) := (h i).mono_cokernelDesc
  have : Mono ((PreservesCokernel.iso F C.f).inv ≫ F.map (cokernel.desc C.f C.g C.zero)) := by
    rwa [hdesc]
  exact (mono_comp_iff_of_isIso (PreservesCokernel.iso F C.f).inv _).mp this

/-- **Fpqc Reflection of Short Exactness.** A short complex `C` of quasi-coherent `𝒪_S`-modules is
short exact whenever every pullback `C.map (Scheme.Modules.pullback (f i))` along an fpqc covering
family `f : ∀ i, X i ⟶ S` is short exact (with no flatness assumption on `f i`). -/
theorem shortComplex_shortExact_of_fpqc {S : Scheme.{u}} (C : ShortComplex S.Modules)
    [C.X₁.IsQuasicoherent] [C.X₂.IsQuasicoherent] [C.X₃.IsQuasicoherent]
    {ι : Type v} {X : ι → Scheme.{u}} (f : ∀ i, X i ⟶ S)
    (hf : Sieve.ofArrows X f ∈ Scheme.fpqcTopology S)
    (h : ∀ i, (C.map (Scheme.Modules.pullback (f i))).ShortExact) : C.ShortExact :=
  ShortComplex.ShortExact.mk' (shortComplex_exact_of_fpqc C f hf fun i ↦ (h i).exact)
    (mono_of_fpqc C.f f hf fun i ↦ (h i).mono_f)
    ((epi_iff_of_fpqc C.g f hf).mpr fun i ↦ (h i).epi_g)

/-- **Fpqc Conservativity of Exactness.** Along an fpqc covering family `f : ∀ i, X i ⟶ S` with
flat legs, a short complex `C` of quasi-coherent `𝒪_S`-modules is exact if and only if every
pulled-back short complex `C.map (Scheme.Modules.pullback (f i))` is exact. -/
theorem shortComplex_exact_iff_of_fpqc {S : Scheme.{u}} (C : ShortComplex S.Modules)
    [C.X₁.IsQuasicoherent] [C.X₂.IsQuasicoherent] [C.X₃.IsQuasicoherent]
    {ι : Type v} {X : ι → Scheme.{u}} (f : ∀ i, X i ⟶ S) [∀ i, Flat (f i)]
    (hf : Sieve.ofArrows X f ∈ Scheme.fpqcTopology S) :
    C.Exact ↔ ∀ i, (C.map (Scheme.Modules.pullback (f i))).Exact :=
  ⟨fun hC i ↦ (f i).exact_map_pullback_of_flat C hC, shortComplex_exact_of_fpqc C f hf⟩

/-- **Fpqc Conservativity of Short Exactness.** Along an fpqc covering family `f : ∀ i, X i ⟶ S`
with flat legs, a short complex `C` of quasi-coherent `𝒪_S`-modules is short exact if and only if
every pulled-back short complex `C.map (Scheme.Modules.pullback (f i))` is short exact. -/
theorem shortComplex_shortExact_iff_of_fpqc {S : Scheme.{u}} (C : ShortComplex S.Modules)
    [C.X₁.IsQuasicoherent] [C.X₂.IsQuasicoherent] [C.X₃.IsQuasicoherent]
    {ι : Type v} {X : ι → Scheme.{u}} (f : ∀ i, X i ⟶ S) [∀ i, Flat (f i)]
    (hf : Sieve.ofArrows X f ∈ Scheme.fpqcTopology S) :
    C.ShortExact ↔ ∀ i, (C.map (Scheme.Modules.pullback (f i))).ShortExact :=
  ⟨fun hC i ↦ (f i).shortExact_map_pullback_of_flat C hC,
    shortComplex_shortExact_of_fpqc C f hf⟩

/-- **Sharpness of Flatness in `mono_iff_of_fpqc`.** Without flatness of every leg `f i`, an fpqc
covering family `(f_i : X_i ⟶ S)` need not preserve monomorphisms of quasi-coherent sheaves: on
`S = Spec ℤ`, the two-leg family `f false = 𝟙 S`, `f true = Spec(ℤ → ℤ/2ℤ)` generates the maximal
sieve `⊤ ∈ fpqcTopology S`, while multiplication by `2` on `ℤ~` is a monomorphism between
nontrivial quasi-coherent sheaves whose pullback along `f true` vanishes and fails to be monic. -/
theorem exists_fpqc_cover_mono_not_forall_mono_pullback :
    ∃ (S : Scheme.{0}) (X : Bool → Scheme.{0}) (f : ∀ b, X b ⟶ S)
      (M : S.Modules) (φ : M ⟶ M),
      M.IsQuasicoherent ∧ ¬ Limits.IsZero M ∧
        Sieve.ofArrows X f ∈ Scheme.fpqcTopology S ∧ Mono φ ∧
        ¬ ∀ b, Mono ((Scheme.Modules.pullback (f b)).map φ) := by
  -- Step 1: Build the fpqc cover `{id, Spec(ℤ → ℤ/2ℤ)}` of `Spec ℤ` and multiplication by `2` on
  -- `ℤ~`.
  let S : Scheme.{0} := Spec (.of ℤ)
  let θ : CommRingCat.of ℤ ⟶ CommRingCat.of (ZMod 2) := CommRingCat.ofHom (Int.castRingHom (ZMod 2))
  let X : Bool → Scheme.{0} := fun b ↦ cond b (Spec (.of (ZMod 2))) S
  let f : ∀ b, X b ⟶ S := fun b ↦ match b with | false => 𝟙 S | true => Spec.map θ
  have hf : Sieve.ofArrows X f ∈ Scheme.fpqcTopology S := by
    have htop : Sieve.ofArrows X f = ⊤ :=
      top_unique fun Y g _ ↦ ⟨S, g, 𝟙 S, ⟨false⟩, Category.comp_id g⟩
    rw [htop]
    exact Scheme.fpqcTopology.top_mem S
  let M₀ : ModuleCat.{0} ℤ := ModuleCat.of ℤ ℤ
  let mulTwo : M₀ ⟶ M₀ := (2 : ℤ) • 𝟙 M₀
  have : Mono mulTwo := (ModuleCat.mono_iff_injective mulTwo).mpr fun a b
    (hab : (2 : ℤ) * a = (2 : ℤ) * b) ↦ mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0) hab
  let M : S.Modules := tilde M₀
  let φ : M ⟶ M := tilde.map mulTwo
  have : (moduleSpecΓFunctor (R := .of ℤ)).IsRightAdjoint :=
    (tilde.adjunction (R := .of ℤ)).isRightAdjoint
  have hM_not_zero : ¬ Limits.IsZero M := fun hM ↦ by
    have hM₀ : Limits.IsZero M₀ := Limits.IsZero.of_iso (moduleSpecΓFunctor.map_isZero hM)
      ((tilde.toTildeΓNatIso (R := .of ℤ)).app M₀)
    exact one_ne_zero (congr($((Limits.IsZero.iff_id_eq_zero M₀).mp hM₀) (1 : ℤ)))
  refine ⟨S, X, f, M, φ, inferInstance, hM_not_zero, hf, inferInstance, fun hall ↦ ?_⟩
  -- Step 2: Show that the pullback of `φ` along `Spec(ℤ → ℤ/2ℤ)` is zero.
  have hmono_pull : Mono ((Scheme.Modules.pullback (Spec.map θ)).map φ) := hall true
  let e := tildeFunctorCompPullbackIso θ
  have hnat := e.hom.naturality mulTwo
  dsimp only [Functor.comp_obj, Functor.comp_map] at hnat
  have hext : (ModuleCat.extendScalars θ.hom).map mulTwo = 0 := by
    rw [ModuleCat.extendScalars_map_smul_id]
    have hθ2 : θ.hom 2 = 0 := by decide
    rw [hθ2, zero_smul]
  have hzero_pull : (Scheme.Modules.pullback (Spec.map θ)).map φ = 0 := by
    let g : (Scheme.Modules.pullback (Spec.map θ)).obj M ⟶
        (tilde.functor (.of (ZMod 2))).obj ((ModuleCat.extendScalars θ.hom).obj M₀) := e.hom.app M₀
    have : IsIso g := inferInstanceAs (IsIso (e.hom.app M₀))
    refine (cancel_mono g).mp ?_
    rw [Limits.zero_comp]
    change (Scheme.Modules.pullback (Spec.map θ)).map ((tilde.functor (.of ℤ)).map mulTwo) ≫
        e.hom.app M₀ = 0
    rw [hnat, hext]
    have hmap0 : (tilde.functor (.of (ZMod 2))).map
        (0 : (ModuleCat.extendScalars θ.hom).obj M₀ ⟶
          (ModuleCat.extendScalars θ.hom).obj M₀) = 0 := tilde.map_zero
    rw [hmap0, Limits.comp_zero]
  -- Step 3: If `0` is monic on `(Spec θ)^* M`, then `ZMod 2 ⊗[ℤ] ℤ` vanishes, contradicting
  -- `1 ≠ 0` in `ZMod 2`.
  have hmono_zero : Mono (0 : (Scheme.Modules.pullback (Spec.map θ)).obj M ⟶
      (Scheme.Modules.pullback (Spec.map θ)).obj M) := by
    rwa [← hzero_pull]
  have hP_zero : Limits.IsZero ((Scheme.Modules.pullback (Spec.map θ)).obj M) :=
    (Limits.IsZero.iff_id_eq_zero _).mpr <| by
      rw [← cancel_mono (0 : (Scheme.Modules.pullback (Spec.map θ)).obj M ⟶
            (Scheme.Modules.pullback (Spec.map θ)).obj M),
        Category.id_comp, Limits.zero_comp]
  have : (moduleSpecΓFunctor (R := .of (ZMod 2))).IsRightAdjoint :=
    (tilde.adjunction (R := .of (ZMod 2))).isRightAdjoint
  let N₀ := ModuleCat.of (ZMod 2) (TensorProduct ℤ (ZMod 2) M₀)
  have hN₀_zero : Limits.IsZero N₀ :=
    Limits.IsZero.of_iso (moduleSpecΓFunctor.map_isZero hP_zero)
      (moduleSpecΓFunctor.mapIso (e.app M₀) ≪≫
        ((tilde.toTildeΓNatIso (R := .of (ZMod 2))).app
          ((ModuleCat.extendScalars θ.hom).obj M₀)).symm ≪≫
        ModuleCat.extendScalarsAlgebraMapIso (R := ℤ) (S := ZMod 2) M₀).symm
  have ht : ((1 : ZMod 2) ⊗ₜ[ℤ] (1 : ℤ) : N₀) = 0 :=
    congr($((Limits.IsZero.iff_id_eq_zero N₀).mp hN₀_zero) (1 ⊗ₜ[ℤ] 1))
  let mulBil : ZMod 2 →ₗ[ℤ] ℤ →ₗ[ℤ] ZMod 2 :=
    { toFun a :=
        { toFun b := a * (b : ZMod 2)
          map_add' b₁ b₂ := by push_cast; exact mul_add a _ _
          map_smul' n b := by
            change a * ((n * b : ℤ) : ZMod 2) = n • (a * (b : ZMod 2))
            rw [zsmul_eq_mul, Int.cast_mul, mul_left_comm] }
      map_add' a₁ a₂ := LinearMap.ext fun b ↦ add_mul a₁ a₂ _
      map_smul' n a := LinearMap.ext fun b ↦ by
        change ((n • a : ZMod 2)) * (b : ZMod 2) = n • (a * (b : ZMod 2))
        rw [zsmul_eq_mul, zsmul_eq_mul, mul_assoc] }
  have hbil := congrArg (TensorProduct.lift mulBil) ht
  rw [TensorProduct.lift.tmul, map_zero] at hbil
  change (1 : ZMod 2) * ((1 : ℤ) : ZMod 2) = 0 at hbil
  revert hbil
  decide

end

end PaperLib.AlgebraicGeometry.Scheme.Modules

end SchemeModules
