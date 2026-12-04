/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.WeilRestriction.FiniteEtale
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Mathlib.CategoryTheory.Sites.LocallyBijective
public import Mathlib.CategoryTheory.Sites.Over
public import TauCeti.AlgebraicGeometry.LineBundle.LocalRing
public import TauCeti.AlgebraicGeometry.PicardFunctor.Abel.Basic
public import TauCeti.AlgebraicGeometry.PicardFunctor.Fppf

import Mathlib.Algebra.Category.Grp.ForgetCorepresentable
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Limits
import TauCeti.AlgebraicGeometry.FiniteEtale.EtaleLocallySplit
import TauCeti.AlgebraicGeometry.Modules.Restriction.Basic
import TauCeti.RingTheory.Etale.Field

/-!
# Weil Restriction of the Relative Picard Fppf Sheaf and Abel Map

Let `π' : X ⟶ S'` be a morphism of schemes and `η : S' ⟶ S` a finite étale morphism (in particular,
the spectrum of a finite separable field extension `K / k`). This file proves that the relative
Picard fppf sheaf of `π' ≫ η : X ⟶ S` is canonically isomorphic to the Weil restriction along `η`
of the relative Picard fppf sheaf of `π' : X ⟶ S'`, and that this isomorphism intertwines the fppf
Abel maps with the divisor Weil-restriction isomorphism
`AlgebraicGeometry.relativeEffectiveCartierWeilRestrictionIso`.

## Main declarations

* `AlgebraicGeometry.relativePicardAddPresheafToWeilRestriction`: natural transformation from the
  additive relative Picard presheaf of `π' ≫ η` to the Weil restriction along `η` of that of `π'`.
* `AlgebraicGeometry.relativePicardFppfSheafToWeilRestriction`: induced morphism of fppf sheaves
  of abelian groups on `Over S`.
* `AlgebraicGeometry.isIso_relativePicardFppfSheafToWeilRestriction`: when `η : S' ⟶ S` is finite
  étale, `relativePicardFppfSheafToWeilRestriction π' η` is an isomorphism of fppf sheaves.
* `AlgebraicGeometry.relativePicardFppfSheafWeilRestrictionSheafIso` and
  `AlgebraicGeometry.relativePicardFppfSheafWeilRestrictionIso`: sheaf-level and presheaf-level
  isomorphisms `Pic_{X/S} ≅ Res_{S'/S}(Pic_{X/S'})`.
* `AlgebraicGeometry.relativePicardFppfSheafWeilRestrictionIsoOfField`: specialization to a finite
  separable field extension `K / k`.
* `AlgebraicGeometry.abelMapFppf`: the fppf Abel map `Div_{X/S} ⟶ Pic_{X/S}` for any morphism of
  schemes.
* `AlgebraicGeometry.abelMapFppf_weilRestriction_comm`: compatibility of the fppf Abel map with
  Weil restriction of relative effective Cartier divisors and the relative Picard fppf sheaf.
-/

public section

open CategoryTheory Limits Opposite

universe u

namespace AlgebraicGeometry

noncomputable section

/-! ### Split-pullback fppf refinement and disjoint-cover line-bundle gluing -/

/-- Finite intersection of covering sieves indexed by `Fin n` is a covering sieve. -/
private lemma iInf_mem_grothendieckTopology {C : Type*} [Category* C] (J : GrothendieckTopology C)
    {X : C} : ∀ (n : ℕ) (R : Fin n → Sieve X), (∀ i, R i ∈ J X) → (⨅ i, R i) ∈ J X
  | 0, R, _ => by
    have htop : (⨅ i : Fin 0, (R i : Sieve X)) = ⊤ := by simp
    rw [htop]
    exact J.top_mem X
  | n + 1, R, hR => by
    have hEq : (⨅ i : Fin (n + 1), R i) = (⨅ i : Fin n, R i.castSucc) ⊓ R (Fin.last n) :=
      le_antisymm
        (le_inf (le_iInf fun i ↦ iInf_le R i.castSucc) (iInf_le R (Fin.last n)))
        (le_iInf fun i ↦ Fin.lastCases inf_le_right (fun j ↦ inf_le_left.trans (iInf_le _ j)) i)
    rw [hEq]
    exact J.intersection_covering
      (iInf_mem_grothendieckTopology J n (fun i ↦ R i.castSucc) fun i ↦ hR i.castSucc)
      (hR (Fin.last n))

/-- **Split-pullback refinement for the fppf topology.** Let `η : S' ⟶ S` be finite étale,
`T : Over S`, `R` an fppf covering sieve of `T ×_S S'` over `S'`, and `Q : Sieve T`. Suppose that
whenever `u : W ⟶ T` admits a finite pairwise disjoint Zariski open cover
`p : Fin n → (W.left ⟶ pullback W.hom η)` of sections of `pullback.fst W.hom η` whose composites
with `((Over.pullback η).map u).left` lie in `R`, the pullback `Q.pullback u` is an fppf covering
sieve of `W`. Then `Q` is an fppf covering sieve of `T`. -/
private lemma mem_fppfTopology_over_of_split_pullback {S S' : Scheme.{u}} (η : S' ⟶ S)
    [IsFinite η] [Etale η] {T : Over S} {R : Sieve ((Over.pullback η).obj T)}
    (hR : R ∈ (Scheme.fppfTopology.over S') ((Over.pullback η).obj T)) (Q : Sieve T)
    (hQ : ∀ (W : Over S) (u : W ⟶ T) (n : ℕ) (p : Fin n → (W.left ⟶ pullback W.hom η)),
      (∀ i, IsOpenImmersion (p i)) →
      (∀ z : (pullback W.hom η : Scheme.{u}), ∃ i w, p i w = z) →
      (∀ {i j : Fin n}, i ≠ j → ∀ w₁ w₂, p i w₁ ≠ p j w₂) →
      (∀ i, p i ≫ pullback.fst W.hom η = 𝟙 W.left) →
      (∀ i, R (Over.homMk (p i ≫ ((Over.pullback η).map u).left) (by
        simp [Category.assoc]) : Over.mk (p i ≫ pullback.snd W.hom η) ⟶ (Over.pullback η).obj T)) →
      Q.pullback u ∈ (Scheme.fppfTopology.over S) W) :
    Q ∈ (Scheme.fppfTopology.over S) T := by
  rw [GrothendieckTopology.mem_over_iff]
  have hsplit (t : T.left) := Scheme.Hom.exists_split_etaleLocally (pullback.fst T.hom η) t
  choose A g hg a ha n he using hsplit
  have hcovG : Sieve.ofArrows (fun t : T.left ↦ Spec (A t)) g ∈ Scheme.fppfTopology T.left := by
    rw [Sieve.ofArrows]
    refine Precoverage.generate_mem_toGrothendieck
      ((Scheme.ofArrows_mem_precoverage_iff _).mpr ⟨fun t ↦ ⟨t, a t, ha t⟩, fun t ↦ ?_⟩)
    have : Etale (g t) := hg t
    exact ⟨inferInstance, inferInstance⟩
  refine Scheme.fppfTopology.transitive hcovG _ ?_
  rintro U f ⟨Z, v, g', ⟨t⟩, rfl⟩
  rw [Sieve.pullback_comp]
  refine Scheme.fppfTopology.pullback_stable v ?_
  obtain ⟨et⟩ := he t
  let Tt : Over S := Over.mk (g t ≫ T.hom)
  let gt : Tt ⟶ T := Over.homMk (g t) rfl
  let eBase : pullback (g t ≫ T.hom) η ≅ Spec (.of (Fin (n t) → A t)) :=
    (pullbackRightPullbackFstIso T.hom η (g t)).symm ≪≫
      pullbackSymmetry (g t) (pullback.fst T.hom η) ≪≫ (Over.forget _).mapIso et
  have heBase_fst : eBase.hom ≫ Spec.algebraMap (A t) (Fin (n t) → A t) =
      pullback.fst (g t ≫ T.hom) η := by
    have hw : et.hom.left ≫ Spec.algebraMap (A t) (Fin (n t) → A t) =
        pullback.snd (pullback.fst T.hom η) (g t) := Over.w et.hom
    simp only [eBase, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Over.forget_map,
      Category.assoc, hw, pullbackSymmetry_hom_comp_snd, pullbackRightPullbackFstIso_inv_fst]
  let sec (i : Fin (n t)) : Spec (A t) ⟶ pullback T.hom η :=
    specPiEval (A t) (n t) i ≫ eBase.inv ≫ ((Over.pullback η).map gt).left
  let R_left : Sieve (pullback T.hom η) := Sieve.overEquiv ((Over.pullback η).obj T) R
  have hSinter : (⨅ i : Fin (n t), R_left.pullback (sec i)) ∈ Scheme.fppfTopology (Spec (A t)) :=
    iInf_mem_grothendieckTopology Scheme.fppfTopology (n t)
      (fun i ↦ R_left.pullback (sec i))
      (fun i ↦ Scheme.fppfTopology.pullback_stable (sec i) hR)
  refine Scheme.fppfTopology.transitive hSinter _ ?_
  intro W_left q hq
  rw [← Sieve.pullback_comp]
  let W : Over S := Over.mk ((q ≫ g t) ≫ T.hom)
  let u : W ⟶ T := Over.homMk (q ≫ g t) rfl
  let eWMap : pullback q (pullback.fst (g t ≫ T.hom) η) ≅
      pullback q (Spec.algebraMap (A t) (Fin (n t) → A t)) :=
    asIso (pullback.map _ _ _ _ (𝟙 W_left) eBase.hom (𝟙 (Spec (A t))) (by simp)
      (by simp [heBase_fst]))
  let eW : pullback W.hom η ≅ pullback q (Spec.algebraMap (A t) (Fin (n t) → A t)) :=
    pullback.congrHom (Category.assoc q (g t) T.hom) rfl ≪≫
      (pullbackRightPullbackFstIso (g t ≫ T.hom) η q).symm ≪≫ eWMap
  let p (i : Fin (n t)) : W.left ⟶ pullback W.hom η :=
    pullbackSpecPiIncl q (n t) i ≫ eW.inv
  have hp_open (i : Fin (n t)) : IsOpenImmersion (p i) := inferInstance
  have hp_surj (z : (pullback W.hom η : Scheme.{u})) : ∃ i w, p i w = z := by
    obtain ⟨i, w, hw⟩ := pullbackSpecPiIncl_jointlySurjective q (n t) (eW.hom z)
    refine ⟨i, w, ?_⟩
    have : (pullbackSpecPiIncl q (n t) i ≫ eW.inv) w = eW.inv (pullbackSpecPiIncl q (n t) i w) :=
      Scheme.Hom.comp_apply _ _ _
    rw [this, hw, ← Scheme.Hom.comp_apply, Iso.hom_inv_id]
    rfl
  have hp_disj {i j : Fin (n t)} (hij : i ≠ j) (w₁ w₂ : W.left) : p i w₁ ≠ p j w₂ := by
    intro heq
    have h1 := congrArg (eW.hom ≫ pullback.snd q (Spec.algebraMap (A t) (Fin (n t) → A t))) heq
    simp only [p, ← Scheme.Hom.comp_apply, Category.assoc, Iso.inv_hom_id_assoc,
      pullbackSpecPiIncl_snd] at h1
    simp only [Scheme.Hom.comp_apply] at h1
    exact specPiEval_disjoint (A t) (n t) hij (q w₁) (q w₂) h1
  have hp_fst (i : Fin (n t)) : p i ≫ pullback.fst W.hom η = 𝟙 W.left := by
    have hfst : eW.inv ≫ pullback.fst W.hom η =
        pullback.fst q (Spec.algebraMap (A t) (Fin (n t) → A t)) := by
      rw [Iso.inv_comp_eq]
      simp [eW, eWMap, W]
    rw [Category.assoc, hfst, pullbackSpecPiIncl_fst]
  have hp_mem (i : Fin (n t)) :
      R (Over.homMk (p i ≫ ((Over.pullback η).map u).left) (by simp [Category.assoc]) :
        Over.mk (p i ≫ pullback.snd W.hom η) ⟶ (Over.pullback η).obj T) := by
    have hfac : p i ≫ ((Over.pullback η).map u).left = q ≫ sec i := by
      apply pullback.hom_ext
      · have hfst : eW.inv ≫ ((Over.pullback η).map u).left ≫ pullback.fst T.hom η =
            pullback.fst q (Spec.algebraMap (A t) (Fin (n t) → A t)) ≫ q ≫ g t := by
          rw [Iso.inv_comp_eq]
          simp [eW, eWMap, u, W]
        rw [Category.assoc, Category.assoc, hfst, ← Category.assoc, pullbackSpecPiIncl_fst,
          Category.id_comp]
        have hsec_fst : sec i ≫ pullback.fst T.hom η = g t := by
          simp only [sec, Category.assoc, Over.pullback_map_left, pullback.lift_fst, gt, Tt,
            Over.homMk_left, Over.mk_hom]
          have hinv : eBase.inv ≫ pullback.fst (g t ≫ T.hom) η =
              Spec.algebraMap (A t) (Fin (n t) → A t) := by
            rw [Iso.inv_comp_eq, heBase_fst]
          rw [← Category.assoc eBase.inv, hinv, ← Category.assoc, specPiEval_comp_algebraMap,
            Category.id_comp]
        simp [Category.assoc, hsec_fst]
      · have hsnd : eW.inv ≫ ((Over.pullback η).map u).left ≫ pullback.snd T.hom η =
            pullback.snd q (Spec.algebraMap (A t) (Fin (n t) → A t)) ≫
              eBase.inv ≫ pullback.snd (g t ≫ T.hom) η := by
          rw [Iso.inv_comp_eq]
          simp [eW, eWMap, u, W]
        rw [Category.assoc, Category.assoc, hsnd, ← Category.assoc, pullbackSpecPiIncl_snd]
        simp [sec, Category.assoc, gt, Tt]
    have hq_i : R_left (p i ≫ ((Over.pullback η).map u).left) := by
      rw [hfac]
      exact (iInf_le (fun k : Fin (n t) ↦ R_left.pullback (sec k)) i) _ hq
    have hR0 : R (Over.homMk (p i ≫ ((Over.pullback η).map u).left) rfl :
        Over.mk ((p i ≫ ((Over.pullback η).map u).left) ≫ ((Over.pullback η).obj T).hom) ⟶
          (Over.pullback η).obj T) :=
      (Sieve.overEquiv_iff R _).mp hq_i
    have hcomp : (Over.homMk (p i ≫ ((Over.pullback η).map u).left) (by simp [Category.assoc]) :
          Over.mk (p i ≫ pullback.snd W.hom η) ⟶ (Over.pullback η).obj T) =
        (Over.homMk (𝟙 W.left) (by simp [Category.assoc]) :
          Over.mk (p i ≫ pullback.snd W.hom η) ⟶
            Over.mk ((p i ≫ ((Over.pullback η).map u).left) ≫ ((Over.pullback η).obj T).hom)) ≫
          (Over.homMk (p i ≫ ((Over.pullback η).map u).left) rfl) := by
      ext
      simp
    rw [hcomp]
    exact R.downward_closed hR0 _
  have hQW := hQ W u (n t) p hp_open hp_surj hp_disj hp_fst hp_mem
  rw [GrothendieckTopology.mem_over_iff, Sieve.overEquiv_pullback] at hQW
  exact hQW

/-- On a scheme `Y` covered by finitely many pairwise disjoint open immersions `j i : Z i ⟶ Y`,
a line bundle class is trivial if its pullback along every `j i` is trivial. -/
private lemma lineBundleClass_eq_one_of_disjoint_openCover {Y : Scheme.{u}} {n : ℕ}
    {Z : Fin n → Scheme.{u}} (j : ∀ i : Fin n, Z i ⟶ Y) [∀ i, IsOpenImmersion (j i)]
    (hsurj : ∀ y : Y, ∃ i z, j i z = y)
    (hdisj : ∀ {i k : Fin n}, i ≠ k → ∀ z₁ z₂, j i z₁ ≠ j k z₂)
    (a : TauCeti.AlgebraicGeometry.LineBundleClass Y)
    (ha : ∀ i, TauCeti.AlgebraicGeometry.LineBundleClass.pullback (j i) a = 1) :
    a = 1 := by
  obtain ⟨L, rfl⟩ := TauCeti.AlgebraicGeometry.LineBundleClass.mk_surjective a
  let Ui (i : Fin n) : (Z i).Modules := SheafOfModules.unit (Z i).ringCatSheaf
  have hex (i : Fin n) : ∃ e : Ui i ≅ L.obj.restrict (j i), True := by
    have hi := ha i
    rw [TauCeti.AlgebraicGeometry.LineBundleClass.pullback_mk,
      TauCeti.AlgebraicGeometry.LineBundleClass.mk_eq_one_iff] at hi
    obtain ⟨e⟩ := hi
    exact ⟨e.symm ≪≫ ((Scheme.Modules.restrictFunctorIsoPullback (j i)).app L.obj).symm, trivial⟩
  choose e _ using hex
  let O (i : Fin n) : Y.Opens := (j i).opensRange
  have heqO (i : Fin n) : j i ''ᵁ (⊤ : (Z i).Opens) = O i := by
    ext y
    simp [O, Scheme.Hom.opensRange]
  let sec (i : Fin n) : Γ(L.obj, O i) :=
    L.obj.presheaf.map (eqToHom (heqO i).symm).op
      ((Scheme.Modules.Hom.app (e i).hom ⊤) (1 : Γ(Z i, ⊤)))
  let F : TopCat.Sheaf AddCommGrpCat Y := ⟨L.obj.presheaf, L.obj.isSheaf⟩
  have hcompat : TopCat.Presheaf.IsCompatible L.obj.presheaf O sec := by
    intro i k
    by_cases hik : i = k
    · subst hik; rfl
    · exact TopCat.Presheaf.section_ext F _ _ _ fun y hy ↦ by
        obtain ⟨z₁, hz₁⟩ := hy.1
        obtain ⟨z₂, hz₂⟩ := hy.2
        exact (hdisj hik z₁ z₂ (hz₁.trans hz₂.symm)).elim
  have hcov : (⊤ : Y.Opens) ≤ iSup O := fun y _ ↦ by
    obtain ⟨i, z, rfl⟩ := hsurj y
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨i, z, rfl⟩
  obtain ⟨s, hs, -⟩ := F.existsUnique_gluing' O ⊤ (fun _ ↦ homOfLE le_top) hcov sec hcompat
  let U₀ : Y.Modules := SheafOfModules.unit Y.ringCatSheaf
  let φ : U₀ ⟶ L.obj := L.obj.unitHomEquivTop.symm s
  have hφ_iso : IsIso φ := by
    rw [Scheme.Modules.isIso_iff_of_isOpenCover
      (TopologicalSpace.IsOpenCover.mk (top_unique fun y _ ↦ hcov (Set.mem_univ y)))]
    intro i
    let ψ : Ui i ⟶ L.obj.restrict (j i) :=
      (Scheme.Modules.restrictUnitIso (j i)).inv ≫ (Scheme.Modules.restrictFunctor (j i)).map φ
    have hψ_eq : ψ = (e i).hom := by
      apply (L.obj.restrict (j i)).unitHomEquivTop.injective
      have h1 := Scheme.Modules.unitHomEquivTop_apply (L.obj.restrict (j i)) ψ
      have h2 := Scheme.Modules.unitHomEquivTop_apply (L.obj.restrict (j i)) (e i).hom
      rw [h1, h2]
      have hsi := hs i
      have hψ1 : ψ.val.app (op ⊤) (1 : (Z i).ringCatSheaf.obj.obj (op ⊤)) =
          L.obj.presheaf.map (homOfLE (by rw [heqO i]; exact le_top : j i ''ᵁ ⊤ ≤ ⊤)).op s := by
        change ((Scheme.Modules.restrictFunctor (j i)).map φ).val.app (op ⊤)
          ((Scheme.Modules.restrictUnitIso (j i)).inv.val.app (op ⊤) (1 : Γ(Z i, ⊤))) = _
        have hunit : (Scheme.Modules.restrictUnitIso (j i)).inv.val.app (op ⊤) (1 : Γ(Z i, ⊤)) =
            (1 : Γ(Y, j i ''ᵁ ⊤)) := map_one ((j i).appIso ⊤).inv.hom
        rw [hunit]
        change φ.val.app (op (j i ''ᵁ ⊤)) (1 : Γ(Y, j i ''ᵁ ⊤)) = _
        rw [Scheme.Modules.unitHomEquivTop_symm_val_app, one_smul]
        rfl
      rw [hψ1]
      have hfactor : homOfLE (by rw [heqO i]; exact le_top : j i ''ᵁ ⊤ ≤ ⊤) =
          eqToHom (heqO i) ≫ homOfLE le_top := Subsingleton.elim _ _
      rw [hfactor, op_comp, Functor.map_comp, ConcreteCategory.comp_apply, hsi]
      let x : Γ(L.obj, j i ''ᵁ ⊤) :=
        (e i).hom.val.app (op ⊤) (1 : (Z i).ringCatSheaf.obj.obj (op ⊤))
      have heqId : L.obj.presheaf.map (eqToHom (heqO i).symm).op ≫
          L.obj.presheaf.map (eqToHom (heqO i)).op = 𝟙 _ := by
        rw [← CategoryTheory.Functor.map_comp, ← op_comp, eqToHom_trans, eqToHom_refl, op_id,
          CategoryTheory.Functor.map_id]
      exact (ConcreteCategory.comp_apply _ _ x).symm.trans
        ((ConcreteCategory.congr_hom heqId x).trans (ConcreteCategory.id_apply x))
    have : IsIso ((Scheme.Modules.restrictFunctor (j i)).map φ) := by
      have : IsIso ψ := hψ_eq ▸ inferInstance
      have hIsoUnit : IsIso ((Scheme.Modules.restrictUnitIso (j i)).hom :
          (Scheme.Modules.restrictFunctor (j i)).obj U₀ ⟶ Ui i) :=
        Iso.isIso_hom (Scheme.Modules.restrictUnitIso (j i))
      have hcomp : (Scheme.Modules.restrictFunctor (j i)).map φ =
          (Scheme.Modules.restrictUnitIso (j i)).hom ≫ ψ :=
        (Iso.hom_inv_id_assoc (Scheme.Modules.restrictUnitIso (j i))
          ((Scheme.Modules.restrictFunctor (j i)).map φ)).symm
      rw [hcomp]
      exact IsIso.comp_isIso
    let eIso : Z i ≅ (O i : Scheme.{u}) := (j i).isoOpensRange
    have hj_eq : eIso.hom ≫ (O i).ι = j i := Scheme.Hom.isoOpensRange_hom_ι (j i)
    have hcompIso : Scheme.Modules.restrictFunctor (j i) ≅
        Scheme.Modules.restrictFunctor (O i).ι ⋙ Scheme.Modules.restrictFunctor eIso.hom :=
      (Scheme.Modules.restrictFunctorCongr hj_eq.symm) ≪≫
        Scheme.Modules.restrictFunctorComp eIso.hom (O i).ι
    have : IsIso ((Scheme.Modules.restrictFunctor eIso.hom).map
        ((Scheme.Modules.restrictFunctor (O i).ι).map φ)) :=
      (NatIso.isIso_map_iff hcompIso φ).mp inferInstance
    have heqR : Scheme.Modules.restrictFunctor eIso.hom ⋙
        Scheme.Modules.restrictFunctor eIso.inv ≅ 𝟭 _ :=
      (Scheme.Modules.restrictFunctorComp eIso.inv eIso.hom).symm ≪≫
        Scheme.Modules.restrictFunctorCongr eIso.inv_hom_id ≪≫
        Scheme.Modules.restrictFunctorId
    have h1 : IsIso ((Scheme.Modules.restrictFunctor eIso.inv).map
        ((Scheme.Modules.restrictFunctor eIso.hom).map
          ((Scheme.Modules.restrictFunctor (O i).ι).map φ))) := inferInstance
    have h2 : IsIso ((Scheme.Modules.restrictFunctor (O i).ι).map φ) :=
      (NatIso.isIso_map_iff heqR ((Scheme.Modules.restrictFunctor (O i).ι).map φ)).mp h1
    exact (NatIso.isIso_map_iff (Scheme.Modules.restrictFunctorIsoPullback (O i).ι) φ).mp h2
  exact TauCeti.AlgebraicGeometry.LineBundleClass.mk_eq_one_iff.mpr ⟨(asIso φ).symm⟩

/-- On a scheme `Y` covered by finitely many pairwise disjoint open immersions `j i : Z i ⟶ Y`,
any family of line-bundle classes `a i` on `Z i` glues to a line-bundle class on `Y`. -/
private lemma exists_lineBundleClass_pullback_eq_of_disjoint_openCover {Y : Scheme.{u}} {n : ℕ}
    {Z : Fin n → Scheme.{u}} (j : ∀ i : Fin n, Z i ⟶ Y) [∀ i, IsOpenImmersion (j i)]
    (hsurj : ∀ y : Y, ∃ i z, j i z = y)
    (hdisj : ∀ {i k : Fin n}, i ≠ k → ∀ z₁ z₂, j i z₁ ≠ j k z₂)
    (a : ∀ i : Fin n, TauCeti.AlgebraicGeometry.LineBundleClass (Z i)) :
    ∃ b : TauCeti.AlgebraicGeometry.LineBundleClass Y,
      ∀ i, TauCeti.AlgebraicGeometry.LineBundleClass.pullback (j i) b = a i := by
  choose L hL using fun i ↦ TauCeti.AlgebraicGeometry.LineBundleClass.mk_surjective (a i)
  let F : ULift.{u} (Fin n) → Y.Modules := fun i ↦
    (Scheme.Modules.pushforward (j i.down)).obj (L i.down).obj
  let M : Y.Modules := ∏ᶜ F
  -- For each `k : Fin n`, `M.restrict (j k) ≅ (L k).obj`.
  have hrest (k : Fin n) : Nonempty (M.restrict (j k) ≅ (L k).obj) := by
    let Rk : Y.Modules ⥤ (Z k).Modules := Scheme.Modules.restrictFunctor (j k)
    have : PreservesLimits Rk :=
      preservesLimits_of_natIso (Scheme.Modules.restrictFunctorIsoPullback (j k)).symm
    let G : ULift.{u} (Fin n) → (Z k).Modules := fun i ↦ Rk.obj (F i)
    let eProd : M.restrict (j k) ≅ ∏ᶜ G := PreservesProduct.iso Rk F
    have hzero (i : ULift.{u} (Fin n)) (hik : i.down ≠ k) : IsZero (G i) := by
      rw [Limits.IsZero.iff_id_eq_zero]
      apply SheafOfModules.hom_ext
      ext W x
      have hempty : j i.down ⁻¹ᵁ (j k ''ᵁ W.unop) = ⊥ := by
        ext z
        simp only [TopologicalSpace.Opens.coe_bot, Set.mem_empty_iff_false, iff_false]
        rintro ⟨z', _, hz'⟩
        exact hdisj hik z z' hz'.symm
      have hring : Subsingleton Γ(Z i.down, j i.down ⁻¹ᵁ (j k ''ᵁ W.unop)) := by
        rw [hempty]
        infer_instance
      have : Subsingleton Γ((L i.down).obj, j i.down ⁻¹ᵁ (j k ''ᵁ W.unop)) :=
        Module.subsingleton Γ(Z i.down, j i.down ⁻¹ᵁ (j k ''ᵁ W.unop)) _
      exact Subsingleton.elim (α := Γ((L i.down).obj, j i.down ⁻¹ᵁ (j k ''ᵁ W.unop))) _ _
    have hpi_iso : IsIso (Pi.π G ⟨k⟩) := by
      let invMap : G ⟨k⟩ ⟶ ∏ᶜ G :=
        Pi.lift fun i ↦ if h : i = ⟨k⟩ then eqToHom (by subst h; rfl) else 0
      refine ⟨invMap, ?_, by simp [invMap]⟩
      apply Limits.Pi.hom_ext
      intro i
      by_cases hik : i = ⟨k⟩
      · subst hik; simp [invMap]
      · exact (hzero i (fun h ↦ hik (congrArg ULift.up h))).eq_of_tgt _ _
    have := hpi_iso
    exact ⟨eProd ≪≫ asIso (Pi.π G ⟨k⟩) ≪≫
      asIso ((Scheme.Modules.restrictAdjunction (j k)).counit.app (L k).obj)⟩
  let 𝒰 : Y.OpenCover :=
    { I₀ := ULift.{u} (Fin n)
      X := fun i ↦ Z i.down
      f := fun i ↦ j i.down
      mem₀ := by
        rw [Scheme.ofArrows_mem_precoverage_iff]
        exact ⟨fun y ↦ by
          obtain ⟨i, z, hz⟩ := hsurj y
          exact ⟨⟨i⟩, z, hz⟩, fun _ ↦ inferInstance⟩ }
  have hinv : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible Y M := by
    rw [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible_iff_forall_restrict 𝒰 M]
    intro ⟨k⟩
    obtain ⟨ek⟩ := hrest k
    exact (TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible (Z k)).prop_of_iso ek.symm
      (L k).property
  refine ⟨TauCeti.AlgebraicGeometry.LineBundleClass.mk ⟨M, hinv⟩, fun k ↦ ?_⟩
  rw [← hL k, TauCeti.AlgebraicGeometry.LineBundleClass.pullback_mk,
    TauCeti.AlgebraicGeometry.LineBundleClass.mk_eq_mk_iff]
  obtain ⟨ek⟩ := hrest k
  exact ⟨((Scheme.Modules.restrictFunctorIsoPullback (j k)).app M).symm ≪≫ ek⟩

/-! ### Weil restriction of the relative Picard fppf sheaf -/

private lemma relativePicardPresheafToWeilRestriction_le {S S' X : Scheme.{u}} (π' : X ⟶ S')
    (η : S' ⟶ S) (T : (Over S)ᵒᵖ) :
    (TauCeti.AlgebraicGeometry.LineBundleClass.pullbackHom
      (pullback.fst T.unop.hom (π' ≫ η))).range ≤
    (TauCeti.AlgebraicGeometry.LineBundleClass.pullbackHom
      (pullback.fst ((Over.pullback η).op.obj T).unop.hom π')).range.comap
      (TauCeti.AlgebraicGeometry.LineBundleClass.pullbackHom
        (baseChangeCompIso π' η T.unop).inv) := by
  rintro _ ⟨c, rfl⟩
  refine ⟨TauCeti.AlgebraicGeometry.LineBundleClass.pullbackHom (pullback.fst T.unop.hom η) c, ?_⟩
  simp only [← MonoidHom.comp_apply,
    TauCeti.AlgebraicGeometry.LineBundleClass.pullbackHom_comp,
    baseChangeCompIso_inv_fst]
  rfl

/-- Component homomorphism of `relativePicardPresheafToWeilRestriction` at `T`. -/
private def relativePicardPresheafToWeilRestrictionApp {S S' X : Scheme.{u}} (π' : X ⟶ S')
    (η : S' ⟶ S) (T : (Over S)ᵒᵖ) :
    (TauCeti.AlgebraicGeometry.relativePicardPresheaf (π' ≫ η)).obj T ⟶
      (presheafWeilRestriction η (TauCeti.AlgebraicGeometry.relativePicardPresheaf π')).obj T :=
  CommGrpCat.ofHom <| QuotientGroup.map _ _
    (TauCeti.AlgebraicGeometry.LineBundleClass.pullbackHom (baseChangeCompIso π' η T.unop).inv)
    (relativePicardPresheafToWeilRestriction_le π' η T)

private lemma relativePicardPresheafToWeilRestrictionApp_mk {S S' X : Scheme.{u}} (π' : X ⟶ S')
    (η : S' ⟶ S) (T : (Over S)ᵒᵖ)
    (a : TauCeti.AlgebraicGeometry.LineBundleClass (pullback T.unop.hom (π' ≫ η))) :
    relativePicardPresheafToWeilRestrictionApp π' η T (QuotientGroup.mk a) =
      QuotientGroup.mk (TauCeti.AlgebraicGeometry.LineBundleClass.pullback
        (baseChangeCompIso π' η T.unop).inv a) :=
  (QuotientGroup.map_mk _ _ _ (relativePicardPresheafToWeilRestriction_le π' η T) a).trans
    (by simp [TauCeti.AlgebraicGeometry.LineBundleClass.pullbackHom_apply])

/-- Multiplicative-group natural transformation from `relativePicardPresheaf (π' ≫ η)` to the
Weil restriction of `relativePicardPresheaf π'` along `η`. -/
private def relativePicardPresheafToWeilRestriction {S S' X : Scheme.{u}} (π' : X ⟶ S')
    (η : S' ⟶ S) :
    TauCeti.AlgebraicGeometry.relativePicardPresheaf (π' ≫ η) ⟶
      presheafWeilRestriction η (TauCeti.AlgebraicGeometry.relativePicardPresheaf π') where
  app T := relativePicardPresheafToWeilRestrictionApp π' η T
  naturality {T₁ T₂} φ := by
    apply CommGrpCat.hom_ext
    apply MonoidHom.ext
    intro a
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective a
    change relativePicardPresheafToWeilRestrictionApp π' η T₂
        ((TauCeti.AlgebraicGeometry.relativePicardPresheaf (π' ≫ η)).map φ (QuotientGroup.mk a)) =
      (TauCeti.AlgebraicGeometry.relativePicardPresheaf π').map ((Over.pullback η).map φ.unop).op
        (relativePicardPresheafToWeilRestrictionApp π' η T₁ (QuotientGroup.mk a))
    rw [TauCeti.AlgebraicGeometry.relativePicardPresheaf_map_mk,
      relativePicardPresheafToWeilRestrictionApp_mk,
      relativePicardPresheafToWeilRestrictionApp_mk,
      TauCeti.AlgebraicGeometry.relativePicardPresheaf_map_mk]
    simp only [TauCeti.AlgebraicGeometry.LineBundleClass.pullback_comp]
    congr 2
    exact baseChangeCompIso_inv_naturality π' η φ.unop

/-- Canonical additive equivalence transporting sections of the multiplicative relative Picard
presheaf to sections of the additive relative Picard presheaf. -/
def relativePicardAddEquiv {S X : Scheme.{u}} (f : X ⟶ S) (T : (Over S)ᵒᵖ) :
    Additive ((TauCeti.AlgebraicGeometry.relativePicardPresheaf f).obj T) ≃+
      (TauCeti.AlgebraicGeometry.relativePicardAddPresheaf f).obj T :=
  ((eqToIso (TauCeti.AlgebraicGeometry.relativePicardAddPresheaf_eq f).symm).app
    T).addCommGroupIsoToAddEquiv

private def picAddMk {S X : Scheme.{u}} (f : X ⟶ S) (T : (Over S)ᵒᵖ)
    (a : TauCeti.AlgebraicGeometry.LineBundleClass (pullback T.unop.hom f)) :
    (TauCeti.AlgebraicGeometry.relativePicardAddPresheaf f).obj T :=
  relativePicardAddEquiv f T (Additive.ofMul (QuotientGroup.mk a))

private lemma picAddMk_surjective {S X : Scheme.{u}} (f : X ⟶ S) (T : (Over S)ᵒᵖ) :
    Function.Surjective (picAddMk f T) := by
  intro x
  obtain ⟨y, rfl⟩ := (relativePicardAddEquiv f T).surjective x
  obtain ⟨a, ha⟩ := QuotientGroup.mk_surjective y.toMul
  exact ⟨a, by simp [picAddMk, ha]⟩

private lemma picAddMk_eq_iff {S X : Scheme.{u}} (f : X ⟶ S) (T : (Over S)ᵒᵖ)
    (a₁ a₂ : TauCeti.AlgebraicGeometry.LineBundleClass (pullback T.unop.hom f)) :
    picAddMk f T a₁ = picAddMk f T a₂ ↔
      (QuotientGroup.mk a₁ : (TauCeti.AlgebraicGeometry.relativePicardPresheaf f).obj T) =
        QuotientGroup.mk a₂ := by
  simp only [picAddMk, EmbeddingLike.apply_eq_iff_eq]
  exact Additive.ofMul.injective.eq_iff

private lemma relativePicardAddPresheaf_map_picAddMk {S X : Scheme.{u}} (f : X ⟶ S)
    {T₁ T₂ : (Over S)ᵒᵖ} (φ : T₁ ⟶ T₂)
    (a : TauCeti.AlgebraicGeometry.LineBundleClass (pullback T₁.unop.hom f)) :
    (TauCeti.AlgebraicGeometry.relativePicardAddPresheaf f).map φ (picAddMk f T₁ a) =
      picAddMk f T₂ (TauCeti.AlgebraicGeometry.LineBundleClass.pullback
        ((Over.pullback f).map φ.unop).left a) := by
  let q : (TauCeti.AlgebraicGeometry.relativePicardPresheaf f ⋙ CommGrpCat.toAddCommGrp).obj T₁ :=
    Additive.ofMul (QuotientGroup.mk a)
  have hnat := ConcreteCategory.congr_hom
    ((eqToHom (TauCeti.AlgebraicGeometry.relativePicardAddPresheaf_eq f).symm).naturality φ) q
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at hnat
  change (TauCeti.AlgebraicGeometry.relativePicardAddPresheaf f).map φ
      ((eqToHom (TauCeti.AlgebraicGeometry.relativePicardAddPresheaf_eq f).symm).app T₁ q) = _
  rw [← hnat]
  change (eqToHom (TauCeti.AlgebraicGeometry.relativePicardAddPresheaf_eq f).symm).app T₂
      (Additive.ofMul ((TauCeti.AlgebraicGeometry.relativePicardPresheaf f).map φ
        (QuotientGroup.mk a))) = _
  rw [TauCeti.AlgebraicGeometry.relativePicardPresheaf_map_mk]
  rfl

/-- Canonical natural transformation from the additive relative Picard presheaf of `π' ≫ η` to the
Weil restriction along `η` of the additive relative Picard presheaf of `π'`. -/
def relativePicardAddPresheafToWeilRestriction {S S' X : Scheme.{u}} (π' : X ⟶ S') (η : S' ⟶ S) :
    TauCeti.AlgebraicGeometry.relativePicardAddPresheaf (π' ≫ η) ⟶
      presheafWeilRestriction η (TauCeti.AlgebraicGeometry.relativePicardAddPresheaf π') :=
  eqToHom (TauCeti.AlgebraicGeometry.relativePicardAddPresheaf_eq (π' ≫ η)) ≫
    Functor.whiskerRight (relativePicardPresheafToWeilRestriction π' η) CommGrpCat.toAddCommGrp ≫
    Functor.whiskerLeft (Over.pullback η).op
      (eqToHom (TauCeti.AlgebraicGeometry.relativePicardAddPresheaf_eq π').symm)

private lemma relativePicardAddPresheafToWeilRestriction_app_picAddMk {S S' X : Scheme.{u}}
    (π' : X ⟶ S') (η : S' ⟶ S) (T : (Over S)ᵒᵖ)
    (a : TauCeti.AlgebraicGeometry.LineBundleClass (pullback T.unop.hom (π' ≫ η))) :
    (relativePicardAddPresheafToWeilRestriction π' η).app T (picAddMk (π' ≫ η) T a) =
      picAddMk π' (op ((Over.pullback η).obj T.unop))
        (TauCeti.AlgebraicGeometry.LineBundleClass.pullback
          (baseChangeCompIso π' η T.unop).inv a) := by
  let q : (TauCeti.AlgebraicGeometry.relativePicardPresheaf (π' ≫ η) ⋙
      CommGrpCat.toAddCommGrp).obj T := Additive.ofMul (QuotientGroup.mk a)
  have hcancel : (eqToHom (TauCeti.AlgebraicGeometry.relativePicardAddPresheaf_eq (π' ≫ η))).app T
      (picAddMk (π' ≫ η) T a) = q := by
    change ((eqToHom (TauCeti.AlgebraicGeometry.relativePicardAddPresheaf_eq (π' ≫ η)).symm ≫
      eqToHom (TauCeti.AlgebraicGeometry.relativePicardAddPresheaf_eq (π' ≫ η))).app T) q = q
    simp
  simp only [relativePicardAddPresheafToWeilRestriction, NatTrans.comp_app,
    ConcreteCategory.comp_apply, Functor.whiskerRight_app, Functor.whiskerLeft_app, hcancel]
  change (eqToHom (TauCeti.AlgebraicGeometry.relativePicardAddPresheaf_eq π').symm).app
      ((Over.pullback η).op.obj T)
      (Additive.ofMul (relativePicardPresheafToWeilRestrictionApp π' η T (QuotientGroup.mk a))) = _
  rw [relativePicardPresheafToWeilRestrictionApp_mk]
  rfl

/-- Canonical morphism of fppf sheaves of abelian groups on `Over S` from the relative Picard fppf
sheaf of `π' ≫ η` to the Weil restriction along `η` of the relative Picard fppf sheaf of `π'`. -/
def relativePicardFppfSheafToWeilRestriction {S S' X : Scheme.{u}} (π' : X ⟶ S') (η : S' ⟶ S) :
    TauCeti.AlgebraicGeometry.relativePicardFppfSheaf (π' ≫ η) ⟶
      ((Over.pullback η).sheafPushforwardContinuous AddCommGrpCat.{u + 1}
        (Scheme.fppfTopology.over S) (Scheme.fppfTopology.over S')).obj
        (TauCeti.AlgebraicGeometry.relativePicardFppfSheaf π') :=
  (TauCeti.AlgebraicGeometry.relativePicardFppfSheafHomEquiv (π' ≫ η) _).symm
    (relativePicardAddPresheafToWeilRestriction π' η ≫
      presheafWeilRestrictionMap η (TauCeti.AlgebraicGeometry.relativePicardToFppfSheaf π'))

lemma relativePicardToFppfSheaf_comp_toWeilRestriction {S S' X : Scheme.{u}}
    (π' : X ⟶ S') (η : S' ⟶ S) :
    TauCeti.AlgebraicGeometry.relativePicardToFppfSheaf (π' ≫ η) ≫
        (relativePicardFppfSheafToWeilRestriction π' η).hom =
      relativePicardAddPresheafToWeilRestriction π' η ≫
        presheafWeilRestrictionMap η (TauCeti.AlgebraicGeometry.relativePicardToFppfSheaf π') := by
  rw [← TauCeti.AlgebraicGeometry.relativePicardFppfSheafHomEquiv_apply,
    relativePicardFppfSheafToWeilRestriction, Equiv.apply_symm_apply]
  rfl

/-- Helper: pulling back a finite pairwise disjoint open cover `p : Fin n → (W.left ⟶ W ×_S S')`
along `X_{W_{S'}} ⟶ W ×_S S'` yields a finite pairwise disjoint open cover of `X_{W_{S'}}`. -/
private lemma pullback_disjoint_openCover {S S' X : Scheme.{u}} (π' : X ⟶ S') (η : S' ⟶ S)
    {W : Over S} {n : ℕ} (p : Fin n → (W.left ⟶ pullback W.hom η))
    (hp_open : ∀ i, IsOpenImmersion (p i))
    (hp_surj : ∀ z : (pullback W.hom η : Scheme.{u}), ∃ i w, p i w = z)
    (hp_disj : ∀ {i k : Fin n}, i ≠ k → ∀ w₁ w₂, p i w₁ ≠ p k w₂) :
    let q (i : Fin n) : Over.mk (p i ≫ pullback.snd W.hom η) ⟶ (Over.pullback η).obj W :=
      Over.homMk (p i) rfl
    let j (i : Fin n) : pullback (p i ≫ pullback.snd W.hom η) π' ⟶
        pullback ((Over.pullback η).obj W).hom π' := ((Over.pullback π').map (q i)).left
    (∀ i, IsOpenImmersion (j i)) ∧
    (∀ y : (pullback ((Over.pullback η).obj W).hom π' : Scheme.{u}), ∃ i x, j i x = y) ∧
    (∀ {i k : Fin n}, i ≠ k → ∀ x₁ x₂, j i x₁ ≠ j k x₂) := by
  intro q j
  have hpb (i : Fin n) : IsPullback (pullback.fst (p i ≫ pullback.snd W.hom η) π') (j i)
      (p i) (pullback.fst ((Over.pullback η).obj W).hom π') := by
    have hsq : pullback.fst (p i ≫ pullback.snd W.hom η) π' ≫ p i =
        j i ≫ pullback.fst ((Over.pullback η).obj W).hom π' := by
      simp [j, q]
    refine IsPullback.of_isLimit (PullbackCone.isLimitAux' (PullbackCone.mk _ _ hsq) fun s ↦ ?_)
    refine ⟨pullback.lift s.fst (s.snd ≫ pullback.snd _ _) (by
      rw [← Category.assoc, s.condition, Category.assoc, Category.assoc]
      exact congrArg (s.snd ≫ ·)
        (pullback.condition (f := ((Over.pullback η).obj W).hom) (g := π'))), ?_, ?_, ?_⟩
    · simp
    · apply pullback.hom_ext
      · simp [j, q, s.condition]
      · simp [j, q]
    · intro l hl1 hl2
      dsimp only [PullbackCone.mk_pt] at l ⊢
      apply pullback.hom_ext
      · simpa using hl1
      · simpa [j, q] using congrArg (· ≫ pullback.snd ((Over.pullback η).obj W).hom π') hl2
  refine ⟨fun i ↦ MorphismProperty.of_isPullback (P := @IsOpenImmersion) (hpb i) (hp_open i),
    fun y ↦ ?_, fun hik x₁ x₂ heq ↦ ?_⟩
  · obtain ⟨i, w, hw⟩ := hp_surj (pullback.fst ((Over.pullback η).obj W).hom π' y)
    let P : Scheme.{u} := pullback (p i) (pullback.fst ((Over.pullback η).obj W).hom π')
    let Q : Scheme.{u} := pullback ((Over.pullback η).obj W).hom π'
    let e : pullback (p i ≫ pullback.snd W.hom η) π' ≅ P := (hpb i).isoPullback
    obtain ⟨u, _, hu2⟩ := Scheme.Pullback.exists_preimage_pullback w y hw
    refine ⟨i, e.inv u, ?_⟩
    have hcomp : e.inv ≫ j i = pullback.snd _ _ := by
      rw [Iso.inv_comp_eq]; exact (hpb i).isoPullback_hom_snd.symm
    have hpt := congrArg (fun (f : P ⟶ Q) ↦ f u) hcomp
    rw [Scheme.Hom.comp_apply] at hpt
    exact hpt.trans hu2
  · have h1 := congrArg (pullback.fst ((Over.pullback η).obj W).hom π') heq
    simp only [← Scheme.Hom.comp_apply, j, q, Over.pullback_map_left, pullback.lift_fst,
      Over.homMk_left] at h1
    simp only [Scheme.Hom.comp_apply] at h1
    exact hp_disj hik _ _ h1

/-- Helper for local injectivity: if a line bundle class on `X_W` pulls back on each split summand
`p i` of `W ×_S S'` to a line bundle `M i` from `W` that trivializes on an open `V ⊆ W`, then the
line bundle class becomes trivial over `V`. -/
private lemma lineBundleClass_eq_one_on_open_of_split {S S' X : Scheme.{u}} (π' : X ⟶ S')
    (η : S' ⟶ S) {T W : Over S} (u : W ⟶ T) {n : ℕ} (p : Fin n → (W.left ⟶ pullback W.hom η))
    (hp_open : ∀ i, IsOpenImmersion (p i))
    (hp_surj : ∀ z : (pullback W.hom η : Scheme.{u}), ∃ i w, p i w = z)
    (hp_disj : ∀ {i k : Fin n}, i ≠ k → ∀ w₁ w₂, p i w₁ ≠ p k w₂)
    (hp_fst : ∀ i, p i ≫ pullback.fst W.hom η = 𝟙 W.left)
    (a : TauCeti.AlgebraicGeometry.LineBundleClass (pullback T.hom (π' ≫ η)))
    (M : Fin n → TauCeti.AlgebraicGeometry.LineBundleClass W.left)
    (hM : ∀ i : Fin n,
      TauCeti.AlgebraicGeometry.LineBundleClass.pullback
        (((Over.pullback π').map (Over.homMk (p i) rfl :
          Over.mk (p i ≫ pullback.snd W.hom η) ⟶ (Over.pullback η).obj W)).left)
        (TauCeti.AlgebraicGeometry.LineBundleClass.pullback
          ((baseChangeCompIso π' η W).inv ≫ ((Over.pullback (π' ≫ η)).map u).left) a) =
      TauCeti.AlgebraicGeometry.LineBundleClass.pullback
        (pullback.fst (p i ≫ pullback.snd W.hom η) π') (M i))
    (V : W.left.Opens)
    (hV : ∀ i : Fin n, TauCeti.AlgebraicGeometry.LineBundleClass.pullback V.ι (M i) = 1) :
    TauCeti.AlgebraicGeometry.LineBundleClass.pullback
      ((Over.pullback (π' ≫ η)).map
        ((Over.homMk V.ι rfl : Over.mk (V.ι ≫ W.hom) ⟶ W) ≫ u)).left a = 1 := by
  let Vw : Over S := Over.mk (V.ι ≫ W.hom)
  let ιw : Vw ⟶ W := Over.homMk V.ι rfl
  let q (i : Fin n) : Over.mk (p i ≫ pullback.snd W.hom η) ⟶ (Over.pullback η).obj W :=
    Over.homMk (p i) rfl
  let j (i : Fin n) : pullback (p i ≫ pullback.snd W.hom η) π' ⟶
      pullback ((Over.pullback η).obj W).hom π' := ((Over.pullback π').map (q i)).left
  suffices heqL' : TauCeti.AlgebraicGeometry.LineBundleClass.pullback
      (baseChangeCompIso π' η Vw).inv
      (TauCeti.AlgebraicGeometry.LineBundleClass.pullback
        ((Over.pullback (π' ≫ η)).map (ιw ≫ u)).left a) = 1 by
    have := congrArg (TauCeti.AlgebraicGeometry.LineBundleClass.pullback
      (baseChangeCompIso π' η Vw).hom) heqL'
    rwa [TauCeti.AlgebraicGeometry.LineBundleClass.pullback_comp, Iso.hom_inv_id,
      TauCeti.AlgebraicGeometry.LineBundleClass.pullback_id,
      TauCeti.AlgebraicGeometry.LineBundleClass.pullback_one] at this
  let pV (i : Fin n) : Vw.left ⟶ pullback Vw.hom η :=
    pullback.lift (𝟙 Vw.left) (V.ι ≫ p i ≫ pullback.snd W.hom η) (by
      simp only [Vw, Over.mk_left, Over.mk_hom, Category.id_comp, Category.assoc,
        ← pullback.condition]
      rw [← Category.assoc (p i), hp_fst i, Category.id_comp])
  have hpV_pb (i : Fin n) : IsPullback V.ι (pV i) (p i)
      ((Over.pullback η).map ιw).left := by
    have hsq : V.ι ≫ p i = pV i ≫ ((Over.pullback η).map ιw).left := by
      apply pullback.hom_ext
      · simp [pV, ιw, hp_fst i]
      · simp [pV, ιw]
    refine IsPullback.of_isLimit (PullbackCone.isLimitAux' (PullbackCone.mk _ _ hsq) fun s ↦ ?_)
    refine ⟨s.snd ≫ pullback.fst Vw.hom η, ?_, ?_, ?_⟩
    · have h := congrArg (· ≫ pullback.fst W.hom η) s.condition
      simpa [Category.assoc, hp_fst i, ιw] using h.symm
    · dsimp only [PullbackCone.mk_snd]
      apply pullback.hom_ext
      · simp [pV, Vw]
      · have h1 := congrArg (· ≫ pullback.fst W.hom η) s.condition
        have h2 := congrArg (· ≫ pullback.snd W.hom η) s.condition
        simp only [Category.assoc, hp_fst i, Category.comp_id, Over.pullback_map_left,
          pullback.lift_fst, pullback.lift_snd, ιw, Over.homMk_left] at h1 h2
        simp only [Category.assoc, pV, pullback.lift_snd]
        rw [← Category.assoc (pullback.fst Vw.hom η), ← Category.assoc s.snd, ← h1, h2]
    · intro l _ hl
      dsimp only [PullbackCone.mk_pt, PullbackCone.mk_snd] at l hl
      have h := congrArg (· ≫ pullback.fst Vw.hom η) hl
      simpa [pV, Vw] using h
  have hpV_open (i : Fin n) : IsOpenImmersion (pV i) :=
    MorphismProperty.of_isPullback (P := @IsOpenImmersion) (hpV_pb i) (hp_open i)
  have hpV_surj (z : (pullback Vw.hom η : Scheme.{u})) : ∃ i x, pV i x = z := by
    obtain ⟨i, x, hx⟩ := hp_surj (((Over.pullback η).map ιw).left z)
    let P : Scheme.{u} := pullback (p i) ((Over.pullback η).map ιw).left
    let Q : Scheme.{u} := pullback Vw.hom η
    let e : Vw.left ≅ P := (hpV_pb i).isoPullback
    obtain ⟨t, _, ht2⟩ := Scheme.Pullback.exists_preimage_pullback x z hx
    refine ⟨i, e.inv t, ?_⟩
    have hcomp : e.inv ≫ pV i = pullback.snd _ _ := by
      rw [Iso.inv_comp_eq]; exact (hpV_pb i).isoPullback_hom_snd.symm
    simpa [Scheme.Hom.comp_apply, ht2] using congrArg (fun (f : P ⟶ Q) ↦ f t) hcomp
  have hpV_disj {i k : Fin n} (hik : i ≠ k) (x₁ x₂ : Vw.left) : pV i x₁ ≠ pV k x₂ := by
    intro heq
    have h1 := congrArg (((Over.pullback η).map ιw).left) heq
    have hsq (m : Fin n) : pV m ≫ ((Over.pullback η).map ιw).left = V.ι ≫ p m :=
      (hpV_pb m).w.symm
    simp only [← Scheme.Hom.comp_apply, hsq] at h1
    simp only [Scheme.Hom.comp_apply] at h1
    exact hp_disj hik _ _ h1
  obtain ⟨hjV_open, hjV_surj, hjV_disj⟩ :=
    pullback_disjoint_openCover π' η pV hpV_open hpV_surj hpV_disj
  have := hjV_open
  refine lineBundleClass_eq_one_of_disjoint_openCover _ hjV_surj hjV_disj _ fun i ↦ ?_
  let qV (i : Fin n) : Over.mk (pV i ≫ pullback.snd Vw.hom η) ⟶ (Over.pullback η).obj Vw :=
    Over.homMk (pV i) rfl
  let ιw_i : Over.mk (pV i ≫ pullback.snd Vw.hom η) ⟶ Over.mk (p i ≫ pullback.snd W.hom η) :=
    Over.homMk V.ι (by simp [pV])
  have hfac : ((Over.pullback π').map (qV i)).left ≫ (baseChangeCompIso π' η Vw).inv ≫
        ((Over.pullback (π' ≫ η)).map (ιw ≫ u)).left =
      ((Over.pullback π').map ιw_i).left ≫ j i ≫ (baseChangeCompIso π' η W).inv ≫
        ((Over.pullback (π' ≫ η)).map u).left := by
    rw [Functor.map_comp, Over.comp_left, ← Category.assoc (baseChangeCompIso π' η Vw).inv,
      baseChangeCompIso_inv_naturality, ← Category.assoc, ← Category.assoc]
    have hqcomm : qV i ≫ (Over.pullback η).map ιw = ιw_i ≫ q i := by
      ext
      exact (hpV_pb i).w.symm
    have hqmap : ((Over.pullback π').map (qV i)).left ≫
        ((Over.pullback π').map ((Over.pullback η).map ιw)).left =
        ((Over.pullback π').map ιw_i).left ≫ j i := by
      simpa [j, Functor.map_comp] using congrArg (fun g ↦ ((Over.pullback π').map g).left) hqcomm
    rw [hqmap, Category.assoc, Category.assoc]
  simp only [TauCeti.AlgebraicGeometry.LineBundleClass.pullback_comp]
  rw [hfac, ← TauCeti.AlgebraicGeometry.LineBundleClass.pullback_comp,
    ← TauCeti.AlgebraicGeometry.LineBundleClass.pullback_comp, hM i,
    TauCeti.AlgebraicGeometry.LineBundleClass.pullback_comp]
  have hfst_i : ((Over.pullback π').map ιw_i).left ≫
        pullback.fst (p i ≫ pullback.snd W.hom η) π' =
      pullback.fst (pV i ≫ pullback.snd Vw.hom η) π' ≫ V.ι := by
    simp [ιw_i]
  rw [hfst_i, ← TauCeti.AlgebraicGeometry.LineBundleClass.pullback_comp, hV i,
    TauCeti.AlgebraicGeometry.LineBundleClass.pullback_one]

/-- Local injectivity of the composite `relativePicardAddPresheaf (π' ≫ η) ⟶ Res_{S'/S}(Pic_{X/S'})`
for a finite étale morphism `η : S' ⟶ S`. -/
private lemma isLocallyInjective_relativePicardAddPresheafToWeilRestriction_comp
    {S S' X : Scheme.{u}} (π' : X ⟶ S') (η : S' ⟶ S) [IsFinite η] [Etale η] :
    Presheaf.IsLocallyInjective (Scheme.fppfTopology.over S)
      (relativePicardAddPresheafToWeilRestriction π' η ≫
        presheafWeilRestrictionMap η (TauCeti.AlgebraicGeometry.relativePicardToFppfSheaf π')) := by
  have htoS'_inj : Presheaf.IsLocallyInjective (Scheme.fppfTopology.over S')
      (TauCeti.AlgebraicGeometry.relativePicardToFppfSheaf π') := by
    rw [TauCeti.AlgebraicGeometry.relativePicardToFppfSheaf_eq]
    infer_instance
  refine ⟨fun {T} x y hxy ↦ ?_⟩
  obtain ⟨a₁, rfl⟩ := picAddMk_surjective (π' ≫ η) T x
  obtain ⟨a₂, rfl⟩ := picAddMk_surjective (π' ≫ η) T y
  have hE : Presheaf.equalizerSieve
      (F := TauCeti.AlgebraicGeometry.relativePicardAddPresheaf π')
      (X := op ((Over.pullback η).obj T.unop))
      ((relativePicardAddPresheafToWeilRestriction π' η).app T (picAddMk (π' ≫ η) T a₁))
      ((relativePicardAddPresheafToWeilRestriction π' η).app T (picAddMk (π' ≫ η) T a₂)) ∈
      (Scheme.fppfTopology.over S') ((Over.pullback η).obj T.unop) :=
    Presheaf.equalizerSieve_mem (Scheme.fppfTopology.over S')
      (TauCeti.AlgebraicGeometry.relativePicardToFppfSheaf π') _ _ hxy
  refine mem_fppfTopology_over_of_split_pullback η hE _ fun W u n p hp_open hp_surj hp_disj
      hp_fst hp_mem ↦ ?_
  let q (i : Fin n) : Over.mk (p i ≫ pullback.snd W.hom η) ⟶ (Over.pullback η).obj W :=
    Over.homMk (p i) rfl
  let j (i : Fin n) : pullback (p i ≫ pullback.snd W.hom η) π' ⟶
      pullback ((Over.pullback η).obj W).hom π' := ((Over.pullback π').map (q i)).left
  have hM (i : Fin n) : ∃ M : TauCeti.AlgebraicGeometry.LineBundleClass W.left,
      TauCeti.AlgebraicGeometry.LineBundleClass.pullback (j i)
        (TauCeti.AlgebraicGeometry.LineBundleClass.pullback
          ((baseChangeCompIso π' η W).inv ≫ ((Over.pullback (π' ≫ η)).map u).left)
          (a₁ * a₂⁻¹)) =
      TauCeti.AlgebraicGeometry.LineBundleClass.pullback
        (pullback.fst (p i ≫ pullback.snd W.hom η) π') M := by
    have hi := hp_mem i
    change (TauCeti.AlgebraicGeometry.relativePicardAddPresheaf π').map
        (Over.homMk (p i ≫ ((Over.pullback η).map u).left) (by simp [Category.assoc]) :
          Over.mk (p i ≫ pullback.snd W.hom η) ⟶ (Over.pullback η).obj T.unop).op
        ((relativePicardAddPresheafToWeilRestriction π' η).app T (picAddMk (π' ≫ η) T a₁)) =
      (TauCeti.AlgebraicGeometry.relativePicardAddPresheaf π').map
        (Over.homMk (p i ≫ ((Over.pullback η).map u).left) (by simp [Category.assoc]) :
          Over.mk (p i ≫ pullback.snd W.hom η) ⟶ (Over.pullback η).obj T.unop).op
        ((relativePicardAddPresheafToWeilRestriction π' η).app T (picAddMk (π' ≫ η) T a₂)) at hi
    have hfac : (Over.homMk (p i ≫ ((Over.pullback η).map u).left) (by simp [Category.assoc]) :
          Over.mk (p i ≫ pullback.snd W.hom η) ⟶ (Over.pullback η).obj T.unop) =
        q i ≫ (Over.pullback η).map u := by ext; rfl
    rw [hfac, relativePicardAddPresheafToWeilRestriction_app_picAddMk,
      relativePicardAddPresheafToWeilRestriction_app_picAddMk,
      relativePicardAddPresheaf_map_picAddMk,
      relativePicardAddPresheaf_map_picAddMk, picAddMk_eq_iff] at hi
    rw [QuotientGroup.eq] at hi
    obtain ⟨M, hM⟩ := hi
    refine ⟨M⁻¹, ?_⟩
    have hnat : j i ≫ (baseChangeCompIso π' η W).inv ≫ ((Over.pullback (π' ≫ η)).map u).left =
        ((Over.pullback π').map (q i ≫ (Over.pullback η).map u)).left ≫
          (baseChangeCompIso π' η T.unop).inv := by
      rw [baseChangeCompIso_inv_naturality, ← Category.assoc]
      simp [j, Functor.map_comp]
    rw [TauCeti.AlgebraicGeometry.LineBundleClass.pullback_comp, hnat,
      ← TauCeti.AlgebraicGeometry.LineBundleClass.pullback_comp,
      TauCeti.AlgebraicGeometry.LineBundleClass.pullback_mul,
      TauCeti.AlgebraicGeometry.LineBundleClass.pullback_inv,
      TauCeti.AlgebraicGeometry.LineBundleClass.pullback_mul,
      TauCeti.AlgebraicGeometry.LineBundleClass.pullback_inv,
      TauCeti.AlgebraicGeometry.LineBundleClass.pullback_inv]
    have hinv := congrArg (·⁻¹) hM
    simp only [mul_inv_rev, inv_inv,
      TauCeti.AlgebraicGeometry.LineBundleClass.pullbackHom_apply] at hinv
    rw [mul_comm]
    exact hinv.symm
  choose M hM using hM
  have htriv (w : W.left) : ∃ V : W.left.Opens, w ∈ V ∧
      ∀ i : Fin n, TauCeti.AlgebraicGeometry.LineBundleClass.pullback V.ι (M i) = 1 := by
    have hex (i : Fin n) : ∃ V : W.left.Opens, w ∈ V ∧
        TauCeti.AlgebraicGeometry.LineBundleClass.pullback V.ι (M i) = 1 := by
      obtain ⟨L, hL⟩ := TauCeti.AlgebraicGeometry.LineBundleClass.mk_surjective (M i)
      obtain ⟨V, t, hwV⟩ := Scheme.Modules.exists_mem_trivialization L.obj w
      refine ⟨V, hwV, ?_⟩
      rw [← hL, TauCeti.AlgebraicGeometry.LineBundleClass.pullback_mk,
        TauCeti.AlgebraicGeometry.LineBundleClass.mk_eq_one_iff]
      exact ⟨((Scheme.Modules.restrictFunctorIsoPullback V.ι).app L.obj).symm ≪≫
        (TauCeti.SheafOfModules.LocalTrivializations.unitIsoRestrict t).symm⟩
    choose V hwV hV using hex
    let V₀ : W.left.Opens :=
      ⟨⋂ i : Fin n, (V i : Set W.left), isOpen_iInter_of_finite fun i ↦ (V i).isOpen⟩
    refine ⟨V₀, Set.mem_iInter.mpr hwV, fun i ↦ ?_⟩
    let inc : (V₀ : Scheme.{u}) ⟶ V i := W.left.homOfLE (Set.iInter_subset _ i)
    have hcomp : inc ≫ (V i).ι = V₀.ι := W.left.homOfLE_ι _
    rw [← hcomp, ← TauCeti.AlgebraicGeometry.LineBundleClass.pullback_comp, hV i,
      TauCeti.AlgebraicGeometry.LineBundleClass.pullback_one]
  choose V hwV hV using htriv
  rw [GrothendieckTopology.mem_over_iff]
  have hcovV : Sieve.ofArrows (fun w : W.left ↦ (V w : Scheme.{u})) (fun w ↦ (V w).ι) ∈
      Scheme.fppfTopology W.left := by
    rw [Sieve.ofArrows]
    refine Precoverage.generate_mem_toGrothendieck
      ((Scheme.ofArrows_mem_precoverage_iff _).mpr ⟨fun w ↦ ⟨w, ⟨w, hwV w⟩, rfl⟩,
        fun _ ↦ ⟨inferInstance, inferInstance⟩⟩)
  refine Scheme.fppfTopology.superset_covering ?_ hcovV
  rintro U f ⟨Z, r, ι', ⟨w⟩, rfl⟩
  rw [Sieve.overEquiv_pullback, Sieve.pullback_apply, Sieve.overEquiv_iff]
  let Vw : Over S := Over.mk ((V w).ι ≫ W.hom)
  let ιw : Vw ⟶ W := Over.homMk (V w).ι rfl
  have hVw : (Presheaf.equalizerSieve (picAddMk (π' ≫ η) T a₁)
      (picAddMk (π' ≫ η) T a₂)).arrows (ιw ≫ u) := by
    change (TauCeti.AlgebraicGeometry.relativePicardAddPresheaf (π' ≫ η)).map
          (ιw ≫ u).op (picAddMk (π' ≫ η) T a₁) =
        (TauCeti.AlgebraicGeometry.relativePicardAddPresheaf (π' ≫ η)).map
          (ιw ≫ u).op (picAddMk (π' ≫ η) T a₂)
    rw [relativePicardAddPresheaf_map_picAddMk, relativePicardAddPresheaf_map_picAddMk]
    have heqL := lineBundleClass_eq_one_on_open_of_split π' η u p hp_open hp_surj hp_disj hp_fst
      (a₁ * a₂⁻¹) M hM (V w) (hV w)
    rw [TauCeti.AlgebraicGeometry.LineBundleClass.pullback_mul,
      TauCeti.AlgebraicGeometry.LineBundleClass.pullback_inv, mul_inv_eq_one] at heqL
    exact congrArg (picAddMk (π' ≫ η) (op Vw)) heqL
  let hrw : Over.mk (((r ≫ (V w).ι) ≫ u.left) ≫ T.unop.hom) ⟶ Vw :=
    Over.homMk r (by simp [Vw, Category.assoc])
  have hfac : (Over.homMk ((r ≫ (V w).ι) ≫ u.left) rfl :
        Over.mk (((r ≫ (V w).ι) ≫ u.left) ≫ T.unop.hom) ⟶ T.unop) =
      hrw ≫ (ιw ≫ u) := by
    ext
    simp [hrw, ιw]
  rw [hfac]
  exact (Presheaf.equalizerSieve _ _).downward_closed hVw hrw

/-- Local surjectivity of the composite
`relativePicardAddPresheaf (π' ≫ η) ⟶ Res_{S'/S}(Pic_{X/S'})` for finite étale `η : S' ⟶ S`. -/
private lemma isLocallySurjective_relativePicardAddPresheafToWeilRestriction_comp
    {S S' X : Scheme.{u}} (π' : X ⟶ S') (η : S' ⟶ S) [IsFinite η] [Etale η] :
    Presheaf.IsLocallySurjective (Scheme.fppfTopology.over S)
      (relativePicardAddPresheafToWeilRestriction π' η ≫
        presheafWeilRestrictionMap η (TauCeti.AlgebraicGeometry.relativePicardToFppfSheaf π')) := by
  have hSC_S' : (Scheme.fppfTopology.over S').HasSheafCompose (forget AddCommGrpCat.{u + 1}) :=
    ⟨fun P hP ↦ (isSheaf_iff_isSheaf_of_type _ _).mpr
      (Presieve.isSheaf_iso _ (Functor.isoWhiskerLeft P AddCommGrpCat.coyonedaObjIsoForget)
        (hP (AddCommGrpCat.of (ULift.{u + 1} ℤ))))⟩
  have htoS'_surj : Presheaf.IsLocallySurjective (Scheme.fppfTopology.over S')
      (TauCeti.AlgebraicGeometry.relativePicardToFppfSheaf π') := by
    rw [TauCeti.AlgebraicGeometry.relativePicardToFppfSheaf_eq]
    infer_instance
  let ψ := relativePicardAddPresheafToWeilRestriction π' η ≫
    presheafWeilRestrictionMap η (TauCeti.AlgebraicGeometry.relativePicardToFppfSheaf π')
  refine ⟨fun {T} s ↦ ?_⟩
  have hI : Presheaf.imageSieve
      (TauCeti.AlgebraicGeometry.relativePicardToFppfSheaf π') s ∈
      (Scheme.fppfTopology.over S') ((Over.pullback η).obj T) :=
    Presheaf.imageSieve_mem (Scheme.fppfTopology.over S')
      (TauCeti.AlgebraicGeometry.relativePicardToFppfSheaf π') s
  refine mem_fppfTopology_over_of_split_pullback η hI _ fun W u n p hp_open hp_surj hp_disj
      _ hp_mem ↦ ?_
  let q (i : Fin n) : Over.mk (p i ≫ pullback.snd W.hom η) ⟶ (Over.pullback η).obj W :=
    Over.homMk (p i) rfl
  let j (i : Fin n) : pullback (p i ≫ pullback.snd W.hom η) π' ⟶
      pullback ((Over.pullback η).obj W).hom π' := ((Over.pullback π').map (q i)).left
  have hL (i : Fin n) : ∃ a : TauCeti.AlgebraicGeometry.LineBundleClass
      (pullback (p i ≫ pullback.snd W.hom η) π'),
      (TauCeti.AlgebraicGeometry.relativePicardToFppfSheaf π').app
        (op (Over.mk (p i ≫ pullback.snd W.hom η))) (picAddMk π' _ a) =
      (TauCeti.AlgebraicGeometry.relativePicardFppfSheaf π').obj.map (q i).op
        ((TauCeti.AlgebraicGeometry.relativePicardFppfSheaf π').obj.map
          ((Over.pullback η).map u).op s) := by
    obtain ⟨y, hy⟩ := hp_mem i
    obtain ⟨a, rfl⟩ := picAddMk_surjective π' _ y
    refine ⟨a, hy.trans ?_⟩
    have hfac : (Over.homMk (p i ≫ ((Over.pullback η).map u).left) (by simp [Category.assoc]) :
          Over.mk (p i ≫ pullback.snd W.hom η) ⟶ (Over.pullback η).obj T) =
        q i ≫ (Over.pullback η).map u := by ext; rfl
    rw [hfac, op_comp, Functor.map_comp, ConcreteCategory.comp_apply]
  choose a ha using hL
  obtain ⟨hj_open, hj_surj, hj_disj⟩ :=
    pullback_disjoint_openCover π' η p hp_open hp_surj hp_disj
  have := hj_open
  obtain ⟨b, hb⟩ := exists_lineBundleClass_pullback_eq_of_disjoint_openCover j hj_surj hj_disj a
  let x := picAddMk (π' ≫ η) (op W)
    (TauCeti.AlgebraicGeometry.LineBundleClass.pullback (baseChangeCompIso π' η W).hom b)
  have hψx : ψ.app (op W) x =
      (TauCeti.AlgebraicGeometry.relativePicardFppfSheaf π').obj.map
        ((Over.pullback η).map u).op s := by
    let F_type : (Over S')ᵒᵖ ⥤ Type (u + 1) :=
      (TauCeti.AlgebraicGeometry.relativePicardFppfSheaf π').obj ⋙ forget AddCommGrpCat
    have hSheaf : Presieve.IsSheaf (Scheme.fppfTopology.over S') F_type :=
      (isSheaf_iff_isSheaf_of_type _ _).mp
        (hSC_S'.isSheaf (TauCeti.AlgebraicGeometry.relativePicardFppfSheaf π').obj
          (TauCeti.AlgebraicGeometry.relativePicardFppfSheaf π').property)
    have hcovP : Sieve.ofArrows (fun i : Fin n ↦ Over.mk (p i ≫ pullback.snd W.hom η)) q ∈
        (Scheme.fppfTopology.over S') ((Over.pullback η).obj W) := by
      rw [GrothendieckTopology.mem_over_iff, Sieve.overEquiv_ofArrows, Sieve.ofArrows]
      refine Precoverage.generate_mem_toGrothendieck
        ((Scheme.ofArrows_mem_precoverage_iff _).mpr ⟨hp_surj, fun i ↦ ?_⟩)
      have : IsOpenImmersion (q i).left := hp_open i
      exact ⟨inferInstance, inferInstance⟩
    apply (hSheaf.isSeparated _ hcovP).ext
    rintro Z f ⟨W', r, q', ⟨i⟩, rfl⟩
    suffices hq_eq : (TauCeti.AlgebraicGeometry.relativePicardFppfSheaf π').obj.map (q i).op
          (ψ.app (op W) x) =
        (TauCeti.AlgebraicGeometry.relativePicardFppfSheaf π').obj.map (q i).op
          ((TauCeti.AlgebraicGeometry.relativePicardFppfSheaf π').obj.map
            ((Over.pullback η).map u).op s) by
      change (TauCeti.AlgebraicGeometry.relativePicardFppfSheaf π').obj.map (r ≫ q i).op _ =
        (TauCeti.AlgebraicGeometry.relativePicardFppfSheaf π').obj.map (r ≫ q i).op _
      rw [op_comp, Functor.map_comp, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply,
        hq_eq]
    dsimp only [ψ, NatTrans.comp_app, ConcreteCategory.comp_apply,
      presheafWeilRestrictionMap_app, x]
    rw [ConcreteCategory.comp_apply, relativePicardAddPresheafToWeilRestriction_app_picAddMk]
    dsimp only [unop_op]
    rw [TauCeti.AlgebraicGeometry.LineBundleClass.pullback_comp, Iso.inv_hom_id,
      TauCeti.AlgebraicGeometry.LineBundleClass.pullback_id]
    have hnat := ConcreteCategory.congr_hom
      ((TauCeti.AlgebraicGeometry.relativePicardToFppfSheaf π').naturality (q i).op)
      (picAddMk π' (op ((Over.pullback η).obj W)) b)
    rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at hnat
    rw [← hnat, relativePicardAddPresheaf_map_picAddMk]
    exact (congrArg _ (congrArg _ (hb i))).trans (ha i)
  have hmemW : Presheaf.imageSieve ψ s u := ⟨x, hψx⟩
  have htop : (Presheaf.imageSieve ψ s).pullback u = ⊤ := by
    ext Z v
    simp [Sieve.pullback_apply, (Presheaf.imageSieve ψ s).downward_closed hmemW v]
  rw [htop]
  exact (Scheme.fppfTopology.over S).top_mem W

/-- Weil restriction of the relative Picard fppf sheaf: if `η : S' ⟶ S` is finite étale and
`π' : X ⟶ S'` is any morphism of schemes, the canonical morphism
`relativePicardFppfSheafToWeilRestriction π' η` is an isomorphism of fppf sheaves on `Over S`. -/
theorem isIso_relativePicardFppfSheafToWeilRestriction {S S' X : Scheme.{u}} (π' : X ⟶ S')
    (η : S' ⟶ S) [IsFinite η] [Etale η] :
    IsIso (relativePicardFppfSheafToWeilRestriction π' η) := by
  have hSC_S : (Scheme.fppfTopology.over S).HasSheafCompose (forget AddCommGrpCat.{u + 1}) :=
    ⟨fun P hP ↦ (isSheaf_iff_isSheaf_of_type _ _).mpr
      (Presieve.isSheaf_iso _ (Functor.isoWhiskerLeft P AddCommGrpCat.coyonedaObjIsoForget)
        (hP (AddCommGrpCat.of (ULift.{u + 1} ℤ))))⟩
  rw [← @Sheaf.isLocallyBijective_iff_isIso _ _ (Scheme.fppfTopology.over S) AddCommGrpCat.{u + 1}
    _ _ _ _ _ _ _ _ _ hSC_S]
  have htoS_inj : Presheaf.IsLocallyInjective (Scheme.fppfTopology.over S)
      (TauCeti.AlgebraicGeometry.relativePicardToFppfSheaf (π' ≫ η)) := by
    rw [TauCeti.AlgebraicGeometry.relativePicardToFppfSheaf_eq]
    infer_instance
  have htoS_surj : Presheaf.IsLocallySurjective (Scheme.fppfTopology.over S)
      (TauCeti.AlgebraicGeometry.relativePicardToFppfSheaf (π' ≫ η)) := by
    rw [TauCeti.AlgebraicGeometry.relativePicardToFppfSheaf_eq]
    infer_instance
  have hcomp_eq := relativePicardToFppfSheaf_comp_toWeilRestriction π' η
  have hφ_inj : Presheaf.IsLocallyInjective (Scheme.fppfTopology.over S)
      (relativePicardFppfSheafToWeilRestriction π' η).hom := by
    rw [← Presheaf.comp_isLocallyInjective_iff (Scheme.fppfTopology.over S)
      (TauCeti.AlgebraicGeometry.relativePicardToFppfSheaf (π' ≫ η)), hcomp_eq]
    exact isLocallyInjective_relativePicardAddPresheafToWeilRestriction_comp π' η
  have hφ_surj : Presheaf.IsLocallySurjective (Scheme.fppfTopology.over S)
      (relativePicardFppfSheafToWeilRestriction π' η).hom := by
    rw [← Presheaf.comp_isLocallySurjective_iff (Scheme.fppfTopology.over S)
      (TauCeti.AlgebraicGeometry.relativePicardToFppfSheaf (π' ≫ η)), hcomp_eq]
    exact isLocallySurjective_relativePicardAddPresheafToWeilRestriction_comp π' η
  exact ⟨hφ_inj, hφ_surj⟩

/-- Sheaf-level Weil-restriction isomorphism for the relative Picard fppf sheaf: for any finite
étale morphism `η : S' ⟶ S` and any `π' : X ⟶ S'`, the relative Picard fppf sheaf of `π' ≫ η` is
canonically isomorphic to the pushforward along `Over.pullback η` (i.e., Weil restriction) of the
relative Picard fppf sheaf of `π'`. -/
def relativePicardFppfSheafWeilRestrictionSheafIso {S S' X : Scheme.{u}} (π' : X ⟶ S')
    (η : S' ⟶ S) [IsFinite η] [Etale η] :
    TauCeti.AlgebraicGeometry.relativePicardFppfSheaf (π' ≫ η) ≅
      ((Over.pullback η).sheafPushforwardContinuous AddCommGrpCat.{u + 1}
        (Scheme.fppfTopology.over S) (Scheme.fppfTopology.over S')).obj
        (TauCeti.AlgebraicGeometry.relativePicardFppfSheaf π') :=
  have := isIso_relativePicardFppfSheafToWeilRestriction π' η
  asIso (relativePicardFppfSheafToWeilRestriction π' η)

/-- Presheaf-level natural isomorphism of relative Picard fppf sheaves under Weil restriction:
for any finite étale morphism `η : S' ⟶ S` and any `π' : X ⟶ S'`, the underlying presheaf of the
relative Picard fppf sheaf of `π' ≫ η` is naturally isomorphic to `presheafWeilRestriction η`
applied to the relative Picard fppf sheaf of `π'`. -/
def relativePicardFppfSheafWeilRestrictionIso {S S' X : Scheme.{u}} (π' : X ⟶ S')
    (η : S' ⟶ S) [IsFinite η] [Etale η] :
    (TauCeti.AlgebraicGeometry.relativePicardFppfSheaf (π' ≫ η)).obj ≅
      presheafWeilRestriction η (TauCeti.AlgebraicGeometry.relativePicardFppfSheaf π').obj :=
  (sheafToPresheaf (Scheme.fppfTopology.over S) AddCommGrpCat.{u + 1}).mapIso
    (relativePicardFppfSheafWeilRestrictionSheafIso π' η)

lemma relativePicardFppfSheafWeilRestrictionIso_hom_def {S S' X : Scheme.{u}} (π' : X ⟶ S')
    (η : S' ⟶ S) [IsFinite η] [Etale η] :
    (relativePicardFppfSheafWeilRestrictionIso π' η).hom =
      (relativePicardFppfSheafToWeilRestriction π' η).hom := by
  rfl

/-- Specialization of the relative Picard fppf-sheaf Weil-restriction isomorphism to a finite
separable field extension `K / k`. -/
def relativePicardFppfSheafWeilRestrictionIsoOfField {k K : Type u} [Field k] [Field K]
    [Algebra k K] [Module.Finite k K] [Algebra.IsSeparable k K] {X : Scheme.{u}}
    (π' : X ⟶ Spec (.of K)) :
    (TauCeti.AlgebraicGeometry.relativePicardFppfSheaf (π' ≫ Spec.algebraMap k K)).obj ≅
      presheafWeilRestriction (Spec.algebraMap k K)
        (TauCeti.AlgebraicGeometry.relativePicardFppfSheaf π').obj := by
  have : IsFinite (Spec.algebraMap k K) :=
    (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr inferInstance)
  have : Algebra.Etale k K := Algebra.Etale.of_isSeparable k K
  have : Etale (Spec.algebraMap k K) :=
    (HasRingHomProperty.Spec_iff (P := @Etale)).mpr (RingHom.etale_algebraMap.mpr inferInstance)
  exact relativePicardFppfSheafWeilRestrictionIso π' (Spec.algebraMap k K)

/-! ### Compatibility with the fppf Abel map -/

/-- **The fppf Abel map** `Div_{X/S} ⟶ Pic_{X/S}` sending a relative effective Cartier divisor `D`
on `X_T` to the fppf-sheafified class of `𝒪(D)` in the relative Picard fppf sheaf. -/
def abelMapFppf {S X : Scheme.{u}} (f : X ⟶ S) :
    (TauCeti.AlgebraicGeometry.relativeEffectiveCartierSubfunctor f).toFunctor ⋙
        uliftFunctor.{u + 1} ⟶
      (TauCeti.AlgebraicGeometry.relativePicardFppfSheaf f).obj ⋙ forget AddCommGrpCat :=
  let toAdd : TauCeti.AlgebraicGeometry.relativePicardPresheaf f ⋙ forget CommGrpCat ⟶
      TauCeti.AlgebraicGeometry.relativePicardAddPresheaf f ⋙ forget AddCommGrpCat :=
    ({ app := fun _ ↦ TypeCat.ofHom fun x ↦ Additive.ofMul x
       naturality := fun {_ _} _ ↦ by ext x; rfl } :
        TauCeti.AlgebraicGeometry.relativePicardPresheaf f ⋙ forget CommGrpCat ⟶
          (TauCeti.AlgebraicGeometry.relativePicardPresheaf f ⋙ CommGrpCat.toAddCommGrp) ⋙
            forget AddCommGrpCat) ≫
      Functor.whiskerRight (eqToHom (TauCeti.AlgebraicGeometry.relativePicardAddPresheaf_eq f).symm)
        (forget AddCommGrpCat)
  TauCeti.AlgebraicGeometry.abelMap f ≫
    toAdd ≫
    Functor.whiskerRight (TauCeti.AlgebraicGeometry.relativePicardToFppfSheaf f)
      (forget AddCommGrpCat)

@[simp]
lemma abelMapFppf_app_apply {S X : Scheme.{u}} (f : X ⟶ S) {T : (Over S)ᵒᵖ}
    (D : (TauCeti.AlgebraicGeometry.relativeEffectiveCartierSubfunctor f).toFunctor.obj T) :
    ConcreteCategory.hom (C := Type (u + 1))
      (X := ULift.{u + 1} ((TauCeti.AlgebraicGeometry.relativeEffectiveCartierSubfunctor f).obj T))
      (Y := ToType ((TauCeti.AlgebraicGeometry.relativePicardFppfSheaf f).obj.obj T))
      ((abelMapFppf f).app T) (ULift.up D) =
      (TauCeti.AlgebraicGeometry.relativePicardToFppfSheaf f).app T
        (relativePicardAddEquiv f T (Additive.ofMul (QuotientGroup.mk
          (TauCeti.AlgebraicGeometry.LineBundleClass.mk
            ((TauCeti.AlgebraicGeometry.mem_relativeEffectiveCartierSubfunctor_obj_iff f).mp
              D.2).isEffectiveCartier.toInvertibleSheaf)⁻¹))) := by
  simp only [abelMapFppf, NatTrans.comp_app, ConcreteCategory.comp_apply,
    Functor.whiskerRight_app, TypeCat.ofHom_apply]
  change ((TauCeti.AlgebraicGeometry.relativePicardToFppfSheaf f).app T)
      (relativePicardAddEquiv f T (Additive.ofMul
        (ConcreteCategory.hom (C := Type (u + 1)) ((TauCeti.AlgebraicGeometry.abelMap f).app T)
          (ULift.up D)))) = _
  rw [TauCeti.AlgebraicGeometry.abelMap_app_apply]

/-- Compatibility of Weil restriction with the fppf Abel map:
for any finite étale morphism `η : S' ⟶ S` and any `π' : X ⟶ S'`, the Weil-restriction
isomorphisms for `Div_{X/S}` and `Pic_{X/S}` intertwine the fppf Abel maps. -/
theorem abelMapFppf_weilRestriction_comm {S S' X : Scheme.{u}} (π' : X ⟶ S') (η : S' ⟶ S)
    [IsFinite η] [Etale η] :
    abelMapFppf (π' ≫ η) ≫
        Functor.whiskerRight (relativePicardFppfSheafWeilRestrictionIso π' η).hom
          (forget AddCommGrpCat) =
      Functor.whiskerRight (relativeEffectiveCartierWeilRestrictionIso π' η).hom
          uliftFunctor.{u + 1} ≫
        presheafWeilRestrictionMap η (abelMapFppf π') := by
  ext T ⟨D⟩
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, presheafWeilRestrictionMap_app]
  change ((relativePicardFppfSheafWeilRestrictionIso π' η).hom.app T)
      ((abelMapFppf (π' ≫ η)).app T (ULift.up D)) =
    (abelMapFppf π').app (op ((Over.pullback η).obj T.unop))
      (ULift.up ((relativeEffectiveCartierWeilRestrictionIso π' η).hom.app T D))
  rw [abelMapFppf_app_apply, abelMapFppf_app_apply,
    relativePicardFppfSheafWeilRestrictionIso_hom_def]
  let a := (TauCeti.AlgebraicGeometry.LineBundleClass.mk
    ((TauCeti.AlgebraicGeometry.mem_relativeEffectiveCartierSubfunctor_obj_iff (π' ≫ η)).mp
      D.2).isEffectiveCartier.toInvertibleSheaf)⁻¹
  have hcomp := ConcreteCategory.congr_hom
    (NatTrans.congr_app (relativePicardToFppfSheaf_comp_toWeilRestriction π' η) T)
    (picAddMk (π' ≫ η) T a)
  change ((relativePicardFppfSheafToWeilRestriction π' η).hom.app T)
      ((TauCeti.AlgebraicGeometry.relativePicardToFppfSheaf (π' ≫ η)).app T
        (picAddMk (π' ≫ η) T a)) = _
  rw [show ((relativePicardFppfSheafToWeilRestriction π' η).hom.app T)
        ((TauCeti.AlgebraicGeometry.relativePicardToFppfSheaf (π' ≫ η)).app T
          (picAddMk (π' ≫ η) T a)) =
      (TauCeti.AlgebraicGeometry.relativePicardToFppfSheaf π').app
        (op ((Over.pullback η).obj T.unop))
        ((relativePicardAddPresheafToWeilRestriction π' η).app T (picAddMk (π' ≫ η) T a))
      from hcomp]
  rw [relativePicardAddPresheafToWeilRestriction_app_picAddMk]
  change (TauCeti.AlgebraicGeometry.relativePicardToFppfSheaf π').app _
      (picAddMk π' _ _) =
    (TauCeti.AlgebraicGeometry.relativePicardToFppfSheaf π').app _
      (picAddMk π' _ _)
  congr 2
  rw [TauCeti.AlgebraicGeometry.LineBundleClass.pullback_inv]
  congr 1
  have hD := ((TauCeti.AlgebraicGeometry.mem_relativeEffectiveCartierSubfunctor_obj_iff
    (π' ≫ η)).mp D.2).isEffectiveCartier
  have hD' := ((TauCeti.AlgebraicGeometry.mem_relativeEffectiveCartierSubfunctor_obj_iff π').mp
    ((relativeEffectiveCartierWeilRestrictionIso π' η).hom.app T D).2).isEffectiveCartier
  have hEq : ((relativeEffectiveCartierWeilRestrictionIso π' η).hom.app T D).1 =
      D.1.comap (baseChangeCompIso π' η T.unop).inv :=
    relativeEffectiveCartierWeilRestrictionIso_hom_app_val π' η T D
  have hD'' : (D.1.comap (baseChangeCompIso π' η T.unop).inv).IsEffectiveCartier := hEq ▸ hD'
  have hpb := Scheme.IdealSheafData.IsEffectiveCartier.pullback_mk_toInvertibleSheaf hD hD''
  have hEqMk : ∀ {I J : Scheme.IdealSheafData (pullback ((Over.pullback η).obj T.unop).hom π')}
      (_ : I = J) (hI : I.IsEffectiveCartier) (hJ : J.IsEffectiveCartier),
      TauCeti.AlgebraicGeometry.LineBundleClass.mk hI.toInvertibleSheaf =
        TauCeti.AlgebraicGeometry.LineBundleClass.mk hJ.toInvertibleSheaf := by
    rintro I _ rfl hI hJ
    rfl
  exact hpb.trans (hEqMk hEq.symm hD'' hD')

end

end AlgebraicGeometry
