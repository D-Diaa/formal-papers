/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/
module

public import PaperLib.AlgebraicGeometry.EtaleCohomology.ArtinSchreierSequence.LocallyConstant
public import PaperLib.AlgebraicGeometry.Sites.SmallFunctoriality
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Terminal

import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Category.Grp.FilteredColimits
import Mathlib.Algebra.Category.Grp.Ulift
import Mathlib.AlgebraicGeometry.Cover.Sigma
import Mathlib.AlgebraicGeometry.Morphisms.RingHomProperties
import Mathlib.RingTheory.Etale.StandardEtale
import Mathlib.RingTheory.Unramified.LocalStructure
import PaperLib.NumberTheory.EulerSystems.Kato.ModularCurveComparisonBridge.TestRingKummerCore
import TauCeti.CategoryTheory.Sites.ConstantSheaf

/-!
# Small Étale Acyclicity of Test Rings and Exact Test-Ring Evaluation

This module establishes small étale acyclicity of affine schemes `Spec A` for test rings
`A : TestRing` (clopen-partition refinement of étale covers, exact global sections, projectivity of
the constant sheaf `ℤ`, higher small étale vanishing `smallEtaleH_spec_testRing_subsingleton`, and
`smallEtaleConstSheafIsoLocallyConstant`), together with the functor of points `pointsOf`, geometric
base change `baseChangeScheme` / `baseChangeGaloisAut`, and the exact filtered-colimit evaluation
functor `testEval X` identifying `(testEval X).obj (smallEtaleConstSheaf X Λ)` with
`elementsProj _ ⋙ locConstCoeff Λ`.

## References

* M. Artin, A. Grothendieck, and J.-L. Verdier (eds.), *Théorie des topos et cohomologie étale des
  schémas (SGA 4), Tome 1–2*, LNM 269–270, Springer (1972), doi:10.1007/BFb0081551,
  doi:10.1007/BFb0061319.
* B. Bhatt and A. Mathew, *The arc-topology*, Duke Math. J. 170 (2021), no. 9, 1899–1988,
  doi:10.1215/00127094-2020-0088.
* B. Bhatt and P. Scholze, *The pro-étale topology for schemes*, Astérisque 369 (2015), 99–201,
  ISBN 978-2-85629-805-3.
* J. S. Milne, *Étale Cohomology*, Princeton Math. Ser. 33, Princeton Univ. Press (1980),
  ISBN 978-0-691-08238-7.

All results use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) only.
-/

public section

noncomputable section

open CategoryTheory Limits Opposite Abelian AlgebraicGeometry
open PaperLib.NumberTheory.EulerSystems.Kato.ModularCurveComparisonBridge
open scoped _root_.AlgebraicGeometry.Scheme

universe u w

namespace PaperLib.AlgebraicGeometry.Cohomology.Etale

private local instance (priority := high) instHasSheafifySmallEtaleAb (X : Scheme.{u}) :
    HasSheafify X.smallEtaleTopology AddCommGrpCat.{u} := inferInstance
private local instance (priority := high) instHasExtSmallEtaleAb (X : Scheme.{u}) :
    @HasExt.{u} (Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) _ CategoryTheory.sheafIsAbelian :=
  (inferInstance : HasExt.{u} (Sheaf X.smallEtaleTopology AddCommGrpCat.{u}))
private local instance (priority := high) instEnoughInjectivesSmallEtaleAb (X : Scheme.{u}) :
    EnoughInjectives (Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) := inferInstance
instance instIsRightAdjointSmallEtaleBaseChangePush
    {X' X : Scheme.{0}} (f : X' ⟶ X) :
    (f.smallEtaleBaseChange.sheafPushforwardContinuous AddCommGrpCat.{0}
      X.smallEtaleTopology X'.smallEtaleTopology).IsRightAdjoint :=
  f.instIsRightAdjointSmallEtalePushforward AddCommGrpCat.{0}

/-! ### 1. Small Étale Acyclicity of Test Rings -/

section TestRingSmallEtaleAcyclicity

/-- The constant abelian sheaf on `X.smallEtaleTopology` with stalk `Λ`. -/
abbrev smallEtaleConstSheaf (X : Scheme.{u}) (Λ : AddCommGrpCat.{u}) :
    Sheaf X.smallEtaleTopology AddCommGrpCat.{u} :=
  (constantSheaf X.smallEtaleTopology AddCommGrpCat.{u}).obj Λ

/-- Every principal localization `Spec (Localization.Away a) ⟶ Spec R` is étale. -/
lemma etale_specAwayMap (R : CommRingCat.{0}) (a : R) :
    Etale (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away a)))) :=
  (HasRingHomProperty.Spec_iff (P := @Etale)).mpr
    ((RingHom.etale_algebraMap (R := R) (S := Localization.Away a)).mpr inferInstance)

/-- Principal open `Spec (Localization.Away a) ⟶ Spec R` as an object of `(Spec R).Etale`. -/
@[expose] def specAwayEtale (R : CommRingCat.{0}) (a : R) : (Spec R).Etale :=
  @Scheme.Etale.mk _ _ (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away a))))
    (etale_specAwayMap R a)

/-- Canonical structure morphism `specAwayEtale R a ⟶ Scheme.Etale.mk (𝟙 (Spec R))`. -/
@[expose] def specAwayEtaleHom (R : CommRingCat.{0}) (a : R) :
    specAwayEtale R a ⟶ Scheme.Etale.mk (𝟙 (Spec R)) :=
  MorphismProperty.Over.homMk (specAwayEtale R a).hom (Category.comp_id _)

private lemma mem_smallEtaleTopology_iff {X : Scheme.{0}} {W : X.Etale} (S : Sieve W) :
    S ∈ X.smallEtaleTopology W ↔
      ∀ w : W.left, ∃ (U : X.Etale) (g : U ⟶ W) (u : U.left), S g ∧ g.left u = w := by
  obtain ⟨ι, Z, f, rfl⟩ := S.exists_eq_ofArrows
  rw [Scheme.ofArrows_mem_smallEtaleTopology_iff]
  refine ⟨fun h w ↦ ?_, fun h ↦ Set.eq_univ_iff_forall.mpr fun w ↦ ?_⟩
  · obtain ⟨_, ⟨i, rfl⟩, u, hu⟩ := (Set.eq_univ_iff_forall.mp h) w
    exact ⟨Z i, f i, u, ⟨Z i, 𝟙 _, f i, ⟨i⟩, Category.id_comp _⟩, hu⟩
  · obtain ⟨U, g, u, ⟨_, k, _, ⟨i⟩, rfl⟩, hu⟩ := h w
    exact Set.mem_iUnion.mpr ⟨i, k.left u,
      (Scheme.Hom.comp_apply k.left (f i).left u).symm.trans hu⟩


private lemma specAwayEtale_comp_of_dvd (R : CommRingCat.{0}) {a b : R} (hdiv : a ∣ b) :
    ∃ k : specAwayEtale R b ⟶ specAwayEtale R a,
      k ≫ specAwayEtaleHom R a = specAwayEtaleHom R b := by
  have hunit : IsUnit ((Algebra.ofId R (Localization.Away b)) a) :=
    isUnit_of_dvd_unit (map_dvd _ hdiv) (IsLocalization.Away.algebraMap_isUnit b)
  let ψ : Localization.Away a →ₐ[R] Localization.Away b :=
    IsLocalization.liftAlgHom (M := Submonoid.powers a) (f := Algebra.ofId R (Localization.Away b))
      fun y ↦ by obtain ⟨n, hn⟩ := y.2; rw [← hn]; simpa only [map_pow] using hunit.pow n
  have hfac : Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ (specAwayEtale R a).hom =
      (specAwayEtale R b).hom := by
    change Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun x ↦ ψ.commutes x))
  exact ⟨MorphismProperty.Over.homMk (Spec.map (CommRingCat.ofHom ψ.toRingHom)) hfac,
    MorphismProperty.Over.Hom.ext hfac⟩


private lemma specAway_clopen_cover {R : CommRingCat.{0}} {m : ℕ} (e : Fin m → R)
    (hsum : ∑ i, e i = 1) (horth : ∀ i j, i ≠ j → e i * e j = 0) :
    (∀ 𝔭 : Spec R, ∃ i u, (specAwayEtale R (e i)).hom u = 𝔭) ∧
      (∀ i j, i ≠ j → Disjoint (Set.range (specAwayEtale R (e i)).hom)
        (Set.range (specAwayEtale R (e j)).hom)) := by
  have hr (i : Fin m) : Set.range (specAwayEtale R (e i)).hom.base =
      (PrimeSpectrum.basicOpen (e i) : Set (PrimeSpectrum R)) :=
    PrimeSpectrum.localization_away_comap_range (Localization.Away (e i)) (e i)
  refine ⟨fun 𝔭 ↦ ?_, fun i j hij ↦ Set.disjoint_left.mpr fun 𝔭 hi hj ↦ ?_⟩
  · have hex : ∃ i, e i ∉ 𝔭.asIdeal := by
      by_contra! hall; exact 𝔭.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr
        (hsum ▸ Ideal.sum_mem _ fun i _ ↦ hall i))
    obtain ⟨i, hi⟩ := hex
    have hmem : 𝔭 ∈ Set.range (specAwayEtale R (e i)).hom.base := by rw [hr i]; exact hi
    obtain ⟨u, hu⟩ := hmem; exact ⟨i, u, hu⟩
  · rw [show Set.range (specAwayEtale R (e i)).hom = _ from hr i] at hi
    rw [show Set.range (specAwayEtale R (e j)).hom = _ from hr j] at hj
    exact 𝔭.isPrime.mul_notMem hi hj (by rw [horth i j hij]; exact 𝔭.asIdeal.zero_mem)

private lemma exists_unique_glue_disjoint_etale {X : Scheme.{0}} {W : X.Etale} {m : ℕ}
    (U : Fin m → X.Etale) (g : ∀ i, U i ⟶ W) [∀ i, Mono (g i).left]
    (hcov : ⋃ i, Set.range (g i).left = Set.univ)
    (hdisj : ∀ i j, i ≠ j → Disjoint (Set.range (g i).left) (Set.range (g j).left))
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{w}) (s : ∀ i, F.obj.obj (op (U i))) :
    ∃! t : F.obj.obj (op W), ∀ i, F.obj.map (g i).op t = s i := by
  have hS := (Scheme.ofArrows_mem_smallEtaleTopology_iff g).mpr hcov
  have hft := (X.hasSheafCompose_smallEtaleTopology (forget AddCommGrpCat.{w})).isSheaf F.obj F.2
  have hsh := hft.isSheafFor (Sieve.ofArrows U g) hS
  have hSub {Z : X.Etale} (hZ : IsEmpty Z.left) : Subsingleton (F.obj.obj (op Z)) :=
    ⟨fun _ _ ↦ (hft.isSheafFor (⊥ : Sieve Z) ((mem_smallEtaleTopology_iff _).mpr fun x ↦
      (hZ.false x).elim)).isSeparatedFor.ext fun _ _ h ↦ False.elim h⟩
  have hEmpty {i j : Fin m} (hij : i ≠ j) {Z : X.Etale} (k₁ : Z ⟶ U i) (k₂ : Z ⟶ U j)
      (hc : k₁ ≫ g i = k₂ ≫ g j) : IsEmpty Z.left := ⟨fun z ↦ Set.disjoint_left.mp (hdisj i j hij)
    ⟨k₁.left z, rfl⟩ ⟨k₂.left z, (Scheme.Hom.comp_apply k₂.left (g j).left z).symm.trans
      ((congrArg (fun (q : Z ⟶ W) ↦ q.left z) hc).symm.trans (Scheme.Hom.comp_apply ..))⟩⟩
  let pick (Z : X.Etale) (h : Z ⟶ W) (hh : Sieve.ofArrows U g h) : Σ j : Fin m, Z ⟶ U j :=
    Classical.choose (show ∃ p : Σ j : Fin m, Z ⟶ U j, p.2 ≫ g p.1 = h from by
      rcases hh with ⟨_, k, _, ⟨i⟩, rfl⟩; exact ⟨⟨i, k⟩, rfl⟩)
  have hpick (Z : X.Etale) (h : Z ⟶ W) (hh : Sieve.ofArrows U g h) :
      (pick Z h hh).2 ≫ g (pick Z h hh).1 = h :=
    Classical.choose_spec (show ∃ p : Σ j : Fin m, Z ⟶ U j, p.2 ≫ g p.1 = h from by
      rcases hh with ⟨_, k, _, ⟨i⟩, rfl⟩; exact ⟨⟨i, k⟩, rfl⟩)
  let fam : Presieve.FamilyOfElements (F.obj ⋙ forget AddCommGrpCat.{w}) (Sieve.ofArrows U g) :=
    fun Z h hh ↦ F.obj.map (pick Z h hh).2.op (s (pick Z h hh).1)
  have hfam (i : Fin m) {Z : X.Etale} (k : Z ⟶ U i) {h : Z ⟶ W} (hh : Sieve.ofArrows U g h)
      (hk : k ≫ g i = h) : fam h hh = F.obj.map k.op (s i) := by
    dsimp only [fam]; have hs := (hpick Z h hh).trans hk.symm
    rcases hp : pick Z h hh with ⟨j, k'⟩; rw [hp] at hs
    by_cases hij : j = i
    · subst hij
      rw [show k' = k from MorphismProperty.Over.Hom.ext
        ((cancel_mono (g j).left).mp (congrArg (fun m ↦ m.left) hs))]
    · exact (hSub (hEmpty hij k' k hs)).elim _ _
  have hcompat : fam.Compatible := by
    intro _ _ Z a₁ a₂ _ _ hh₁ hh₂ heq
    rcases hh₁ with ⟨_, k₁, _, ⟨i₁⟩, rfl⟩; rcases hh₂ with ⟨_, k₂, _, ⟨i₂⟩, rfl⟩
    rw [hfam i₁ k₁ ⟨_, k₁, g i₁, ⟨i₁⟩, rfl⟩ rfl, hfam i₂ k₂ ⟨_, k₂, g i₂, ⟨i₂⟩, rfl⟩ rfl]
    change F.obj.map a₁.op (F.obj.map k₁.op (s i₁)) = F.obj.map a₂.op (F.obj.map k₂.op (s i₂))
    rw [← ConcreteCategory.comp_apply, ← F.obj.map_comp, ← op_comp,
      ← ConcreteCategory.comp_apply, ← F.obj.map_comp, ← op_comp]
    have hc : (a₁ ≫ k₁) ≫ g i₁ = (a₂ ≫ k₂) ≫ g i₂ := by rw [Category.assoc, Category.assoc, heq]
    by_cases hij : i₁ = i₂
    · subst hij
      rw [show a₁ ≫ k₁ = a₂ ≫ k₂ from MorphismProperty.Over.Hom.ext
        ((cancel_mono (g i₁).left).mp (congrArg (fun m ↦ m.left) hc))]
    · exact (hSub (hEmpty hij (a₁ ≫ k₁) (a₂ ≫ k₂) hc)).elim _ _
  obtain ⟨t, ht, huniq⟩ := hsh fam hcompat
  refine ⟨t, fun i ↦ ?_, fun t' ht' ↦ huniq t' fun _ _ hh ↦ ?_⟩
  · have hfe := hfam i (𝟙 (U i)) ⟨U i, 𝟙 (U i), g i, ⟨i⟩, Category.id_comp _⟩ (Category.id_comp _)
    rw [op_id, F.obj.map_id, ConcreteCategory.id_apply] at hfe
    exact (ht (g i) ⟨U i, 𝟙 (U i), g i, ⟨i⟩, Category.id_comp _⟩).trans hfe
  · rcases hh with ⟨_, k, _, ⟨i⟩, rfl⟩; rw [hfam i k ⟨_, k, g i, ⟨i⟩, rfl⟩ rfl]
    change F.obj.map (k ≫ g i).op t' = F.obj.map k.op (s i)
    rw [op_comp, F.obj.map_comp, ConcreteCategory.comp_apply, ht' i]

private lemma imageSieve_mem_of_epi {X : Scheme.{0}}
    {F G : Sheaf X.smallEtaleTopology AddCommGrpCat.{w}} (π : F ⟶ G) [Epi π]
    (U : X.Etale) (g : G.obj.obj (op U)) :
    Presheaf.imageSieve π.hom g ∈ X.smallEtaleTopology U := by
  rw [mem_smallEtaleTopology_iff]; intro x
  let pt : Spec (.of (SeparableClosure (U.left.residueField x))) := default
  let q : Spec (.of (SeparableClosure (U.left.residueField x))) ⟶ U.left :=
    (Scheme.SpecToEquivOfField _ _).symm ⟨x, CommRingCat.ofHom
      (algebraMap (U.left.residueField x) _)⟩
  let Φ := Scheme.pointSmallEtale (q ≫ U.hom)
  have _ : Φ.sheafFiber.IsLeftAdjoint := ⟨_, ⟨Φ.skyscraperSheafAdjunction (A := AddCommGrpCat.{w})⟩⟩
  have hSurj := (AddCommGrpCat.epi_iff_surjective _).mp (Φ.sheafFiber.map_epi π)
  have _ : PreservesFilteredColimitsOfSize.{0, 0} (forget AddCommGrpCat.{w}) :=
    preservesSmallestFilteredColimits_of_preservesFilteredColimits (forget AddCommGrpCat.{w})
  let u : Φ.fiber.obj U := CategoryTheory.Over.homMk q rfl
  obtain ⟨y, hy⟩ := hSurj (Φ.toPresheafFiber U u G.obj g)
  obtain ⟨V, v, s, hs⟩ := Φ.toPresheafFiber_jointly_surjective y
  obtain ⟨P, pU, pV, -⟩ := IsCofilteredOrEmpty.cone_objs
    (Functor.elementsMk Φ.fiber U u) (Functor.elementsMk Φ.fiber V v)
  have hfib : Φ.toPresheafFiber P.1 P.2 G.obj (π.hom.app (op P.1) (F.obj.map pV.1.op s)) =
      Φ.toPresheafFiber P.1 P.2 G.obj (G.obj.map pU.1.op g) := by
    have hnat : π.hom.app (op P.1) (F.obj.map pV.1.op s) = G.obj.map pV.1.op (π.hom.app (op V) s) :=
      (ConcreteCategory.comp_apply ..).symm.trans <|
        (ConcreteCategory.congr_hom (π.hom.naturality pV.1.op) s).trans
          (ConcreteCategory.comp_apply ..)
    rw [hnat, Φ.toPresheafFiber_w_apply pV.1 P.2 G.obj, Φ.toPresheafFiber_w_apply pU.1 P.2 G.obj,
      pV.2, pU.2]
    exact (Φ.toPresheafFiber_naturality_apply π.hom V v s).symm.trans
      ((congrArg (Φ.sheafFiber.map π) hs).trans hy)
  obtain ⟨W, hW, w, hw, hEq⟩ := (Φ.toPresheafFiber_eq_iff' P.1 P.2 _ _).mp hfib
  refine ⟨W, hW ≫ pU.1, w.left pt, ⟨F.obj.map (hW ≫ pV.1).op s, ?_⟩, ?_⟩
  · have h1 : π.hom.app (op W) (F.obj.map (hW ≫ pV.1).op s) =
        G.obj.map hW.op (π.hom.app (op P.1) (F.obj.map pV.1.op s)) := by
      rw [op_comp, F.obj.map_comp, ConcreteCategory.comp_apply,
        ← ConcreteCategory.comp_apply, π.hom.naturality hW.op, ConcreteCategory.comp_apply]
    rw [h1, hEq, ← ConcreteCategory.comp_apply, ← G.obj.map_comp, ← op_comp]
  · have hpt : ((hW ≫ pU.1).left) (w.left pt) = q pt :=
      congrArg (fun α : CategoryTheory.Over.mk (q ≫ U.hom) ⟶ _ ↦ α.left pt)
        (show Φ.fiber.map pU.1 (Φ.fiber.map hW w) = u from hw.symm ▸ pU.2)
    rw [hpt]; change (Scheme.SpecToEquivOfField _ _).symm ⟨x, _⟩ pt = x; simp


/-- Canonical isomorphism `smallEtaleConstSheaf X Λ ≅ X.smallEtaleLocallyConstantAb Λ`. -/
@[expose] def smallEtaleConstSheafIsoLocallyConstant (X : Scheme.{0}) (Λ : AddCommGrpCat.{0}) :
    smallEtaleConstSheaf X Λ ≅ X.smallEtaleLocallyConstantAb Λ := by
  let α : (Functor.const X.Etaleᵒᵖ).obj Λ ⟶ (X.smallEtaleLocallyConstantAb Λ).obj :=
    { app U := AddCommGrpCat.ofHom (AddMonoidHom.mk' (fun a ↦ LocallyConstant.const U.unop.left a)
        fun _ _ ↦ LocallyConstant.ext fun _ ↦ rfl)
      naturality _ _ _ := AddCommGrpCat.hom_ext
        (AddMonoidHom.ext fun _ ↦ LocallyConstant.ext fun _ ↦ rfl) }
  have _ : Presheaf.IsLocallyInjective X.smallEtaleTopology α := ⟨fun {U} a b hab ↦ by
    by_cases hne : Nonempty U.unop.left
    · obtain ⟨u⟩ := hne
      rw [show a = b from congrArg (fun (q : LocallyConstant U.unop.left Λ) ↦ q u) hab,
        Presheaf.equalizerSieve_self_eq_top]; exact X.smallEtaleTopology.top_mem _
    · rw [mem_smallEtaleTopology_iff]; intro u; exact (hne ⟨u⟩).elim⟩
  have _ : Presheaf.IsLocallySurjective X.smallEtaleTopology α := ⟨fun {U} s ↦ by
    rw [mem_smallEtaleTopology_iff]; intro u; let s' : LocallyConstant U.left Λ := s
    let W : U.left.Opens := ⟨s' ⁻¹' {s' u}, s'.isLocallyConstant {s' u}⟩
    refine ⟨Scheme.Etale.mk (W.ι ≫ U.hom), MorphismProperty.Over.homMk W.ι rfl, ⟨u, rfl⟩,
      ⟨s' u, LocallyConstant.ext fun ⟨_, hx⟩ ↦ hx.symm⟩, rfl⟩⟩
  let φ : smallEtaleConstSheaf X Λ ⟶ X.smallEtaleLocallyConstantAb Λ :=
    ((sheafificationAdjunction X.smallEtaleTopology AddCommGrpCat.{0}).homEquiv _ _).symm α
  have _ : IsIso ((presheafToSheaf X.smallEtaleTopology AddCommGrpCat.{0}).map α) := by
    have _ := X.hasSheafCompose_smallEtaleTopology (forget AddCommGrpCat.{0})
    rw [← GrothendieckTopology.W_iff,
      (Scheme.isConservativeFamilyOfPoints_pointSmallEtale' X).W_iff (A := AddCommGrpCat.{0})]
    intro Φ; rw [← isIso_iff_of_reflects_iso _ (forget AddCommGrpCat.{0}), isIso_iff_bijective]
    exact Φ.obj.toPresheafFiber_map_bijective α
  have _ : IsIso ((sheafificationAdjunction X.smallEtaleTopology AddCommGrpCat.{0}).counit.app
      (X.smallEtaleLocallyConstantAb Λ)) :=
    isIso_sheafificationAdjunction_counit (X.smallEtaleLocallyConstantAb Λ)
  have _ : IsIso φ := inferInstanceAs (IsIso ((presheafToSheaf _ _).map α ≫
    (sheafificationAdjunction _ _).counit.app (X.smallEtaleLocallyConstantAb Λ)))
  exact asIso φ

/-- Evaluation of `smallEtaleConstSheafIsoLocallyConstant` on constant presheaf sections. -/
theorem homEquiv_smallEtaleConstSheafIsoLocallyConstant_hom (X : Scheme.{0})
    (Λ : AddCommGrpCat.{0}) (U : X.Etaleᵒᵖ) (a : Λ) :
    (((sheafificationAdjunction X.smallEtaleTopology AddCommGrpCat.{0}).homEquiv _ _
      (smallEtaleConstSheafIsoLocallyConstant X Λ).hom).app U a : LocallyConstant U.unop.left Λ) =
      LocallyConstant.const U.unop.left a := by
  dsimp only [smallEtaleConstSheafIsoLocallyConstant, asIso_hom]
  rw [Equiv.apply_symm_apply]; rfl

/-- Degree-zero small étale cohomology of the constant sheaf `Λ` on `X` is `LocallyConstant X Λ`. -/
@[expose] def smallEtaleConstSheafH0Equiv (X : Scheme.{0}) (Λ : AddCommGrpCat.{0}) :
    (smallEtaleConstSheaf X Λ).H 0 ≃+ LocallyConstant X Λ :=
  (Sheaf.H.equiv₀ (smallEtaleConstSheaf X Λ) (Scheme.Etale.mkIdTerminal X)).trans
    ((((sheafToPresheaf X.smallEtaleTopology AddCommGrpCat.{0}).mapIso
      (smallEtaleConstSheafIsoLocallyConstant X Λ)).app
        (op (Scheme.Etale.mk (𝟙 X)))).addCommGroupIsoToAddEquiv)


end TestRingSmallEtaleAcyclicity

/-! ### 2. Points Functor, Base Change, and Exact Test-Ring Evaluation -/

section TestRingSiteComparison


/-- Geometric base change `Y_Ω = Y ×_{Spec R} Spec Ω` of an `R`-scheme `Y : Over (Spec R)`. -/
abbrev baseChangeScheme (R : CommRingCat.{0}) (Ω : Type) [CommRing Ω] [Algebra R Ω]
    (Y : Over (Spec R)) : Scheme.{0} :=
  pullback Y.hom (Spec.map (CommRingCat.ofHom (algebraMap R Ω)))

/-- Morphism `X_Ω ⟶ Y_Ω` induced by `f : X ⟶ Y` in `Over (Spec R)`. -/
@[expose] def baseChangeSchemeMap {R : CommRingCat.{0}} {Ω : Type} [CommRing Ω] [Algebra R Ω]
    {X Y : Over (Spec R)} (f : X ⟶ Y) : baseChangeScheme R Ω X ⟶ baseChangeScheme R Ω Y :=
  pullback.lift (pullback.fst _ _ ≫ f.left) (pullback.snd _ _)
    (by rw [Category.assoc, Over.w f, pullback.condition])

@[simp] lemma baseChangeSchemeMap_fst {R : CommRingCat.{0}} {Ω : Type} [CommRing Ω] [Algebra R Ω]
    {X Y : Over (Spec R)} (f : X ⟶ Y) :
    baseChangeSchemeMap (R := R) (Ω := Ω) f ≫
        pullback.fst Y.hom (Spec.map (CommRingCat.ofHom (algebraMap R Ω))) =
      pullback.fst X.hom (Spec.map (CommRingCat.ofHom (algebraMap R Ω))) ≫ f.left :=
  pullback.lift_fst _ _ _

@[simp] lemma baseChangeSchemeMap_snd {R : CommRingCat.{0}} {Ω : Type} [CommRing Ω] [Algebra R Ω]
    {X Y : Over (Spec R)} (f : X ⟶ Y) :
    baseChangeSchemeMap (R := R) (Ω := Ω) f ≫
        pullback.snd Y.hom (Spec.map (CommRingCat.ofHom (algebraMap R Ω))) =
      pullback.snd X.hom (Spec.map (CommRingCat.ofHom (algebraMap R Ω))) :=
  pullback.lift_snd _ _ _

/-- Galois automorphism of `Y_Ω` induced by `g : Γ` acting on `Ω` over `R`. -/
@[expose] def baseChangeGaloisAut (R : CommRingCat.{0}) (Ω : Type) [CommRing Ω] [Algebra R Ω]
    (Γ : Type*) [Group Γ] [MulSemiringAction Γ Ω] [SMulCommClass Γ R Ω]
    (Y : Over (Spec R)) (g : Γ) : baseChangeScheme R Ω Y ≅ baseChangeScheme R Ω Y :=
  let φ (γ : Γ) : CommRingCat.of Ω ⟶ CommRingCat.of Ω :=
    CommRingCat.ofHom (MulSemiringAction.toAlgAut Γ R Ω γ).toRingHom
  have hφ (γ : Γ) : Spec.map (φ γ) ≫ Spec.map (CommRingCat.ofHom (algebraMap R Ω)) =
      Spec.map (CommRingCat.ofHom (algebraMap R Ω)) := by
    rw [← Spec.map_comp]; exact congrArg Spec.map <|
      CommRingCat.hom_ext (RingHom.ext fun r ↦ (MulSemiringAction.toAlgAut Γ R Ω γ).commutes r)
  have hcomp (γ₁ γ₂ : Γ) : Spec.map (φ γ₁) ≫ Spec.map (φ γ₂) = Spec.map (φ (γ₁ * γ₂)) := by
    rw [← Spec.map_comp]; exact congrArg Spec.map <|
      CommRingCat.hom_ext (RingHom.ext fun x ↦ (mul_smul γ₁ γ₂ x).symm)
  { hom := pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ Spec.map (φ g))
      (by rw [Category.assoc, hφ, pullback.condition])
    inv := pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ Spec.map (φ g⁻¹))
      (by rw [Category.assoc, hφ, pullback.condition])
    hom_inv_id := by
      apply pullback.hom_ext <;> simp only [Category.assoc, pullback.lift_fst, pullback.lift_snd,
        Category.id_comp, pullback.lift_snd_assoc]
      rw [hcomp, mul_inv_cancel, show φ 1 = 𝟙 _ from CommRingCat.hom_ext (RingHom.ext fun _ ↦
        one_smul Γ _), Spec.map_id, Category.comp_id]
    inv_hom_id := by
      apply pullback.hom_ext <;> simp only [Category.assoc, pullback.lift_fst, pullback.lift_snd,
        Category.id_comp, pullback.lift_snd_assoc]
      rw [hcomp, inv_mul_cancel, show φ 1 = 𝟙 _ from CommRingCat.hom_ext (RingHom.ext fun _ ↦
        one_smul Γ _), Spec.map_id, Category.comp_id] }

@[simp] lemma baseChangeGaloisAut_hom_fst (R : CommRingCat.{0}) (Ω : Type) [CommRing Ω]
    [Algebra R Ω] (Γ : Type*) [Group Γ] [MulSemiringAction Γ Ω] [SMulCommClass Γ R Ω]
    (Y : Over (Spec R)) (g : Γ) :
    (baseChangeGaloisAut R Ω Γ Y g).hom ≫
        pullback.fst Y.hom (Spec.map (CommRingCat.ofHom (algebraMap R Ω))) =
      pullback.fst Y.hom (Spec.map (CommRingCat.ofHom (algebraMap R Ω))) :=
  pullback.lift_fst _ _ _

@[simp] lemma baseChangeGaloisAut_hom_snd (R : CommRingCat.{0}) (Ω : Type) [CommRing Ω]
    [Algebra R Ω] (Γ : Type*) [Group Γ] [MulSemiringAction Γ Ω] [SMulCommClass Γ R Ω]
    (Y : Over (Spec R)) (g : Γ) :
    (baseChangeGaloisAut R Ω Γ Y g).hom ≫
        pullback.snd Y.hom (Spec.map (CommRingCat.ofHom (algebraMap R Ω))) =
      pullback.snd Y.hom (Spec.map (CommRingCat.ofHom (algebraMap R Ω))) ≫
        Spec.map (CommRingCat.ofHom (MulSemiringAction.toAlgAut Γ R Ω g).toRingHom) :=
  pullback.lift_snd _ _ _


private lemma colimit_ι_eq_of_obj_eq {J C : Type*} [Category* J] [Category* C] (D : J ⥤ C)
    [HasColimit D] {a b : J} (h : a = b) (hD : D.obj a = D.obj b) :
    colimit.ι D a = eqToHom hD ≫ colimit.ι D b := by subst h; simp

private lemma glueMorphisms_of_disjoint {S Y : Scheme.{0}} {m : ℕ} (U : Fin m → Scheme.{0})
    (ι : ∀ i, U i ⟶ S) [∀ i, IsOpenImmersion (ι i)]
    (hcov : ∀ s : S, ∃ i u, ι i u = s)
    (hdisj : ∀ i j, i ≠ j → Disjoint (Set.range (ι i)) (Set.range (ι j)))
    (f : ∀ i, U i ⟶ Y) : ∃ g : S ⟶ Y, ∀ i, ι i ≫ g = f i := by
  let 𝒰 : S.OpenCover := Scheme.Cover.mkOfCovers (Fin m) U ι hcov
  have hf : ∀ i j : Fin m, pullback.fst (𝒰.f i) (𝒰.f j) ≫ f i =
      pullback.snd (𝒰.f i) (𝒰.f j) ≫ f j := fun i j ↦ by
    by_cases hij : i = j
    · subst hij
      have _ : Mono (𝒰.f i) := inferInstanceAs (Mono (ι i))
      exact congrArg (· ≫ f i) ((cancel_mono (𝒰.f i)).mp pullback.condition)
    · have _ : IsEmpty (pullback (𝒰.f i) (𝒰.f j) : Scheme.{0}) := ⟨fun w ↦
        Set.disjoint_left.mp (hdisj i j hij) ⟨pullback.fst (𝒰.f i) (𝒰.f j) w, rfl⟩
          ⟨pullback.snd (𝒰.f i) (𝒰.f j) w, (Scheme.Hom.comp_apply _ _ w).symm.trans
            ((congrArg (fun (q : pullback (𝒰.f i) (𝒰.f j) ⟶ S) ↦ q w)
              pullback.condition).symm.trans (Scheme.Hom.comp_apply _ _ w))⟩⟩
      exact (isInitialOfIsEmpty (X := pullback (𝒰.f i) (𝒰.f j))).hom_ext _ _
  exact ⟨𝒰.glueMorphisms f hf, fun i ↦ 𝒰.ι_glueMorphisms f hf i⟩

private lemma etale_sigmaDesc {X : Scheme.{0}} {m : ℕ} (Y : Fin m → Scheme.{0})
    (f : ∀ i, Y i ⟶ X) [∀ i, Etale (f i)] : Etale (Sigma.desc f) :=
  have _ : IsZariskiLocalAtSource (@Etale.{0}) :=
    @HasRingHomProperty.instIsZariskiLocalAtSource (@Etale.{0}) RingHom.Etale inferInstance
  IsZariskiLocalAtSource.sigmaDesc (P := @Etale.{0}) fun _ ↦ inferInstance

private lemma sigma_etale_cover {X : Scheme.{0}} {m : ℕ} (V : Fin m → X.Etale) :
    let hEt : Etale (Sigma.desc fun i ↦ (V i).hom) :=
      etale_sigmaDesc (fun i ↦ (V i).left) (fun i ↦ (V i).hom)
    let W : X.Etale := @Scheme.Etale.mk _ _ (Sigma.desc fun i ↦ (V i).hom) hEt
    let ιV (i : Fin m) : V i ⟶ W :=
      MorphismProperty.Over.homMk (Sigma.ι (fun j ↦ (V j).left) i) (Sigma.ι_comp_desc _ i)
    (∀ i, Mono (ιV i).left) ∧ (⋃ i, Set.range (ιV i).left = Set.univ) ∧
      (∀ i j, i ≠ j → Disjoint (Set.range (ιV i).left) (Set.range (ιV j).left)) := by
  refine ⟨fun i ↦ inferInstanceAs (Mono (Sigma.ι (fun j ↦ (V j).left) i)), ?_,
    fun i j hij ↦ Set.disjoint_left.mpr fun x ⟨u₁, h₁⟩ ⟨u₂, h₂⟩ ↦
      hij (congrArg Sigma.fst ((sigmaι_eq_iff (fun j ↦ (V j).left) i j u₁ u₂).mp
        (h₁.trans h₂.symm)))⟩
  ext x; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  obtain ⟨⟨i⟩, u, hu⟩ := Types.jointly_surjective_of_isColimit
    (isColimitOfPreserves (Scheme.forgetToTop ⋙ forget TopCat)
      (colimit.isColimit (Discrete.functor fun j ↦ (V j).left))) x
  exact ⟨i, u, hu⟩


end TestRingSiteComparison

end PaperLib.AlgebraicGeometry.Cohomology.Etale
