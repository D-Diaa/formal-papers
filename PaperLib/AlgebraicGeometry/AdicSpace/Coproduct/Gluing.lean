module

public import TauCeti.AlgebraicGeometry.AdicSpace.PreAdicSpace.Adic

import TauCeti.AlgebraicGeometry.AdicSpace.PreAdicSpace.Gluing

/-!
# Disjoint Empty-Overlap Gluing and Categorical Coproducts of Adic Spaces

This module constructs the empty pre-adic space and small and binary categorical coproducts by
disjoint empty-overlap gluing in `PreAdicSpace.{u}`, `SheafyPreAdicSpace.{u}`, and `AdicSpace.{u}`,
showing that coprojections are open immersions with clopen ranges and proving the canonical
disjoint-union homeomorphism `(Σ i, U i) ≃ₜ ∐ i, U i`.

## Main declarations

* `TauCeti.PreAdicSpace.zeroSectionRing`, `TauCeti.PreAdicSpace.empty`,
  `TauCeti.PreAdicSpace.emptyTo`, `TauCeti.PreAdicSpace.emptyIsInitial`,
  `TauCeti.PreAdicSpace.instHasInitial`, `TauCeti.PreAdicSpace.isOpenImmersion_emptyTo`,
  `TauCeti.PreAdicSpace.isSheafy.subsingleton_presheaf_bot`: the empty pre-adic space and its
  initiality and empty-open subsingleton properties.
* `TauCeti.PreAdicSpace.coproduct`, `TauCeti.PreAdicSpace.coproductι`,
  `TauCeti.PreAdicSpace.isColimitCofanCoproduct`, `TauCeti.PreAdicSpace.coproductSigmaHomeomorph`,
  `TauCeti.PreAdicSpace.isSheafy_coproduct_iff`,
  `TauCeti.PreAdicSpace.isLocallyAffinoid_coproduct_iff`,
  `TauCeti.PreAdicSpace.isAdic_coproduct_iff`,
  `TauCeti.PreAdicSpace.hasCoproduct_of_subsingleton_presheaf_bot`: disjoint gluing coproducts in
  `PreAdicSpace.{u}`.
* `TauCeti.SheafyPreAdicSpace.instHasCoproducts`,
  `TauCeti.SheafyPreAdicSpace.instHasFiniteCoproducts`,
  `TauCeti.SheafyPreAdicSpace.instHasBinaryCoproducts`: small, finite, and binary coproducts in
  `SheafyPreAdicSpace.{u}`.
* `TauCeti.AdicSpace.coproductCofan`, `TauCeti.AdicSpace.isColimitCoproductCofan`,
  `TauCeti.AdicSpace.coproductSigmaHomeomorph`, `TauCeti.AdicSpace.instHasCoproducts`,
  `TauCeti.AdicSpace.instHasFiniteCoproducts`, `TauCeti.AdicSpace.instHasBinaryCoproducts`:
  explicit colimit coproduct cofans and small, finite, and binary coproducts in `AdicSpace.{u}`.
-/

public section

open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace Topology

namespace TauCeti
universe u v

private noncomputable def isTerminalCompleteSeparatedOfSubsingleton
    (R : CompleteSeparatedTopCommRingCat.{u}) (hR : Subsingleton R.obj.α) : IsTerminal R :=
  IsTerminal.ofUniqueHom
    (fun _ ↦ ObjectProperty.homMk
      ⟨{ toFun := fun _ ↦ 0, map_one' := hR.elim _ _, map_mul' := fun _ _ ↦ hR.elim _ _,
         map_zero' := rfl, map_add' := fun _ _ ↦ hR.elim _ _ }, continuous_const⟩)
    (fun _ _ ↦ ObjectProperty.hom_ext _ <| Subtype.ext <| RingHom.ext fun _ ↦ hR.elim _ _)

namespace PreAdicSpace

/-- The terminal zero complete separated topological commutative ring `PUnit`. -/
@[expose] noncomputable def zeroSectionRing : CompleteSeparatedTopCommRingCat.{u} :=
  ⟨TopCommRingCat.of PUnit.{u + 1}, (TopCommRingCat.isCompleteSeparated_iff _).mpr
    (TopCommRingCat.isCompleteSeparated_of_completeSpace_of_t0Space PUnit.{u + 1})⟩

private noncomputable def zeroSectionRingIsTerminal : IsTerminal zeroSectionRing.{u} :=
  isTerminalCompleteSeparatedOfSubsingleton _ (inferInstanceAs (Subsingleton PUnit.{u + 1}))

/-- The empty pre-adic space with empty underlying carrier and terminal zero section rings. -/
@[expose] noncomputable def empty : PreAdicSpace.{u} where
  toPresheafedSpace := { carrier := TopCat.of PEmpty.{u + 1}
                         presheaf := (Functor.const _).obj zeroSectionRing.{u} }
  isLocalRing x := PEmpty.elim x
  valuation x := PEmpty.elim x

theorem empty_def : empty.{u} =
    { toPresheafedSpace := { carrier := TopCat.of PEmpty.{u + 1}
                             presheaf := (Functor.const _).obj zeroSectionRing.{u} }
      isLocalRing := fun x ↦ PEmpty.elim x, valuation := fun x ↦ PEmpty.elim x } := (rfl)

/-- The empty pre-adic space has empty underlying carrier. -/
instance instIsEmptyEmpty : IsEmpty empty.{u} := PEmpty.instIsEmpty

private noncomputable def emptyPresheafedIsInitial : IsInitial empty.{u}.toPresheafedSpace :=
  IsInitial.ofUniqueHom (fun _ ↦
    { base := TopCat.ofHom ⟨fun x ↦ PEmpty.elim x, continuous_of_discreteTopology⟩
      c := { app := fun _ ↦ zeroSectionRingIsTerminal.from _
             naturality := fun _ _ _ ↦ zeroSectionRingIsTerminal.hom_ext _ _ } })
    fun _ f ↦ PresheafedSpace.Hom.ext f _ (TopCat.ext fun x ↦ PEmpty.elim x)
      (NatTrans.ext <| funext fun _ ↦ zeroSectionRingIsTerminal.hom_ext _ _)

/-- The canonical morphism from `PreAdicSpace.empty` into any `X : PreAdicSpace.{u}`. -/
noncomputable def emptyTo (X : PreAdicSpace.{u}) : empty.{u} ⟶ X where
  toHom := emptyPresheafedIsInitial.to X.toPresheafedSpace
  stalkValuation_eq x := PEmpty.elim x

/-- `PreAdicSpace.empty` is an initial object in `PreAdicSpace.{u}`. -/
noncomputable def emptyIsInitial : IsInitial empty.{u} :=
  IsInitial.ofUniqueHom emptyTo fun _ _ ↦ Hom.ext' (emptyPresheafedIsInitial.hom_ext _ _)

/-- The category `PreAdicSpace.{u}` admits an initial object (namely `PreAdicSpace.empty`). -/
instance instHasInitial : HasInitial PreAdicSpace.{u} := emptyIsInitial.hasInitial

private theorem isOpenImmersion_emptyPresheafed_to {X : PreAdicSpace.{u}}
    (hX : Subsingleton (X.toPresheafedSpace.presheaf.obj (op ⊥)).obj.α) :
    PresheafedSpace.IsOpenImmersion (emptyPresheafedIsInitial.to X.toPresheafedSpace) where
  base_open := .of_isEmpty (X := PEmpty.{u + 1}) _
  c_iso U := by
    have hbot : ((IsOpenEmbedding.of_isEmpty (X := PEmpty.{u + 1})
        (emptyPresheafedIsInitial.to X.toPresheafedSpace).base).functor.obj U) = ⊥ :=
      Opens.ext <| Set.ext fun _ ↦ ⟨fun ⟨x, _, _⟩ ↦ PEmpty.elim x, False.elim⟩
    let hterm := isTerminalCompleteSeparatedOfSubsingleton _ (hbot ▸ hX)
    exact ⟨⟨hterm.from _, hterm.hom_ext _ _, zeroSectionRingIsTerminal.hom_ext _ _⟩⟩

private theorem isIso_to_emptyPresheafed {Z : PresheafedSpace CompleteSeparatedTopCommRingCat.{u}}
    (φ : Z ⟶ empty.{u}.toPresheafedSpace) : IsIso φ := by
  have hemp : IsEmpty Z := ⟨fun z ↦ PEmpty.elim (φ.base z)⟩
  have hsub (U : Opens Z) : Subsingleton (Z.presheaf.obj (op U)).obj.α := by
    rw [show U = (Opens.map φ.base).obj ⊤ from Opens.ext <|
      (Set.eq_empty_of_isEmpty _).trans (Set.eq_empty_of_isEmpty _).symm]
    let ψ : PUnit.{u + 1} →+* _ := (φ.c.app (op ⊤)).hom.val
    exact subsingleton_of_zero_eq_one ((map_zero ψ).symm.trans (map_one ψ))
  exact ⟨⟨emptyPresheafedIsInitial.to Z, PresheafedSpace.Hom.ext _ _
    (TopCat.ext fun z ↦ (hemp.false z).elim) (NatTrans.ext <| funext fun U ↦
      (isTerminalCompleteSeparatedOfSubsingleton _ (hsub U.unop)).hom_ext _ _),
    emptyPresheafedIsInitial.hom_ext _ _⟩⟩

private noncomputable def isInitialOfToEmptyPresheafed
    {Z : PresheafedSpace CompleteSeparatedTopCommRingCat.{u}}
    (φ : Z ⟶ empty.{u}.toPresheafedSpace) : IsInitial Z :=
  have := isIso_to_emptyPresheafed φ
  emptyPresheafedIsInitial.ofIso (asIso φ).symm

/-- `emptyTo X` is an open immersion whenever the empty-open section ring of `X` is subsingleton. -/
theorem isOpenImmersion_emptyTo {X : PreAdicSpace.{u}}
    (hX : Subsingleton (X.toPresheafedSpace.presheaf.obj (op ⊥)).obj.α) :
    IsOpenImmersion (emptyTo X) := isOpenImmersion_emptyPresheafed_to hX

/-- On any sheafy object `X : PreAdicSpace.{u}`, the section ring over `⊥` is subsingleton. -/
theorem isSheafy.subsingleton_presheaf_bot {X : PreAdicSpace.{u}} (hX : isSheafy X) :
    Subsingleton (X.toPresheafedSpace.presheaf.obj (op ⊥)).obj.α := by
  let F : TopCat.Sheaf CompleteSeparatedTopCommRingCat.{u} X.toPresheafedSpace.carrier :=
    ⟨X.toPresheafedSpace.presheaf, hX⟩
  exact (((TopCommRingCat.isCompleteSeparated.{u}.ι ⋙ CategoryTheory.forget TopCommRingCat.{u}
    ).mapIso (F.isTerminalOfEmpty.uniqueUpToIso zeroSectionRingIsTerminal)).toEquiv
    ).subsingleton_congr.mpr (inferInstanceAs (Subsingleton PUnit.{u + 1}))

section Coproduct
variable {ι : Type u} (U : ι → PreAdicSpace.{u})
  (hU : ∀ i, Subsingleton ((U i).toPresheafedSpace.presheaf.obj (op ⊥)).obj.α)

private noncomputable def disjointPresheafedGlueData :
    PresheafedSpace.GlueData CompleteSeparatedTopCommRingCat.{u} :=
  let dec := Classical.decEq ι
  let V : ι × ι → PresheafedSpace CompleteSeparatedTopCommRingCat.{u} := fun p ↦
    @ite _ (p.1 = p.2) (dec p.1 p.2) (U p.1).toPresheafedSpace empty.{u}.toPresheafedSpace
  let f : ∀ i j, V (i, j) ⟶ (U i).toPresheafedSpace := fun i j ↦
    @dite _ (i = j) (dec i j)
      (fun h ↦ eqToHom (@ite_eq_left_of_eq_true _ _ (dec i j) _ _ (eq_true h)))
      (fun h ↦ eqToHom (@ite_eq_right_of_eq_false _ _ (dec i j) _ _ (eq_false h)) ≫
        emptyPresheafedIsInitial.to (U i).toPresheafedSpace)
  have hf_open : ∀ i j, PresheafedSpace.IsOpenImmersion (f i j) := fun i j ↦ by
    dsimp only [f]; by_cases h : i = j
    · rw [@dite_eq_left_of_eq_true _ _ (dec i j) _ _ (eq_true h)]; infer_instance
    · rw [@dite_eq_right_of_eq_false _ _ (dec i j) _ _ (eq_false h)]
      have := isOpenImmersion_emptyPresheafed_to (hU i); infer_instance
  have hf_id : ∀ i, IsIso (f i i) := fun i ↦ by
    dsimp only [f]; rw [@dite_eq_left_of_eq_true _ _ (dec i i) _ _ (eq_true rfl)]; infer_instance
  let t : ∀ i j, V (i, j) ⟶ V (j, i) := fun i j ↦
    @dite _ (i = j) (dec i j)
      (fun h ↦ eqToHom (by dsimp only [V]; rw [@ite_eq_left_of_eq_true _ _ (dec i j) _ _
        (eq_true h), @ite_eq_left_of_eq_true _ _ (dec j i) _ _ (eq_true h.symm), h]))
      (fun h ↦ eqToHom (@ite_eq_right_of_eq_false _ _ (dec i j) _ _ (eq_false h)) ≫
        emptyPresheafedIsInitial.to (V (j, i)))
  have ht_id : ∀ i, t i i = 𝟙 (V (i, i)) := fun i ↦ by
    dsimp only [t]; rw [@dite_eq_left_of_eq_true _ _ (dec i i) _ _ (eq_true rfl), eqToHom_refl]
  let hp (i j k : ι) : HasPullback (f i j) (f i k) := (have := hf_open i j; inferInstance)
  let hpInit {i j k : ι} (h : ¬ (i = j ∧ i = k)) :
      IsInitial (@pullback _ _ _ _ _ (f i j) (f i k) (hp i j k)) :=
    @dite _ (i = j) (dec i j)
      (fun hij ↦ isInitialOfToEmptyPresheafed (@pullback.snd _ _ _ _ _ (f i j) (f i k) (hp i j k) ≫
        eqToHom (@ite_eq_right_of_eq_false _ _ (dec i k) _ _ (eq_false fun hik ↦ h ⟨hij, hik⟩))))
      (fun hij ↦ isInitialOfToEmptyPresheafed (@pullback.fst _ _ _ _ _ (f i j) (f i k) (hp i j k) ≫
        eqToHom (@ite_eq_right_of_eq_false _ _ (dec i j) _ _ (eq_false hij))))
  have dec2 (i j k : ι) : Decidable (i = j ∧ i = k) := @instDecidableAnd _ _ (dec i j) (dec i k)
  let t' (i j k : ι) : @pullback _ _ _ _ _ (f i j) (f i k) (hp i j k) ⟶
      @pullback _ _ _ _ _ (f j k) (f j i) (hp j k i) :=
    @dite _ (i = j ∧ i = k) (dec2 i j k)
      (fun ⟨hij, hik⟩ ↦ eqToHom (by subst hij hik; rfl)) (fun h ↦ (hpInit h).to _)
  { J := ι, U := fun i ↦ (U i).toPresheafedSpace, V := V, f := f, f_open := hf_open
    f_mono := fun i j ↦ @PresheafedSpace.IsOpenImmersion.mono _ _ _ _ (f i j) (hf_open i j)
    f_hasPullback := hp, f_id := hf_id, t := t, t_id := ht_id, t' := t'
    t_fac := fun i j k ↦ by
      by_cases h : i = j ∧ i = k
      · rcases h with ⟨rfl, rfl⟩; dsimp only [t']
        rw [@dite_eq_left_of_eq_true _ _ (dec2 i i i) _ _ (eq_true ⟨rfl, rfl⟩),
          eqToHom_refl, ht_id, Category.id_comp, Category.comp_id]
        have := @PresheafedSpace.IsOpenImmersion.mono _ _ _ _ (f i i) (hf_open i i)
        exact (cancel_mono (f i i)).mp
          (@pullback.condition _ _ _ _ _ (f i i) (f i i) (hp i i i)).symm
      · exact (hpInit h).hom_ext _ _
    cocycle := fun i j k ↦ by
      by_cases h : i = j ∧ i = k
      · rcases h with ⟨rfl, rfl⟩; dsimp only [t']
        rw [@dite_eq_left_of_eq_true _ _ (dec2 i i i) _ _ (eq_true ⟨rfl, rfl⟩),
          eqToHom_refl, Category.id_comp, Category.id_comp]
      · exact (hpInit h).hom_ext _ _ }

private theorem isEmpty_disjointPresheafed_V {i j : ι} (hij : i ≠ j) :
    IsEmpty ((disjointPresheafedGlueData U hU).V (i, j)) := by
  dsimp only [disjointPresheafedGlueData]
  rw [@ite_eq_right_of_eq_false _ _ (Classical.decEq ι i j) _ _ (eq_false hij)]
  exact PEmpty.instIsEmpty

private noncomputable def isInitialDisjointPresheafedV {i j : ι} (hij : i ≠ j) :
    IsInitial ((disjointPresheafedGlueData U hU).V (i, j)) :=
  emptyPresheafedIsInitial.ofIso <| eqToIso <| by
    dsimp only [disjointPresheafedGlueData]
    exact (@ite_eq_right_of_eq_false _ _ (Classical.decEq ι i j) _ _ (eq_false hij)).symm

private noncomputable def isColimitCofanDisjointPresheafed :
    IsColimit (Cofan.mk (disjointPresheafedGlueData U hU).toGlueData.glued
      (disjointPresheafedGlueData U hU).toGlueData.ι) :=
  let D := disjointPresheafedGlueData U hU
  Cofan.IsColimit.mk (Cofan.mk D.toGlueData.glued D.toGlueData.ι)
    (fun s ↦ Multicoequalizer.desc D.toGlueData.diagram s.pt (fun i ↦ s.inj i) fun ⟨i, j⟩ ↦ by
      by_cases hij : i = j
      · subst hij; dsimp only [CategoryTheory.GlueData.diagram_fst,
          CategoryTheory.GlueData.diagram_snd, MultispanShape.prod]
        rw [D.t_id, Category.id_comp]
      · exact (isInitialDisjointPresheafedV U hU hij).hom_ext _ _)
    (fun s i ↦ Multicoequalizer.π_desc D.toGlueData.diagram s.pt (fun k ↦ s.inj k) _ i)
    fun s m hm ↦ Multicoequalizer.hom_ext D.toGlueData.diagram m _ fun i ↦
      (hm i).trans (Multicoequalizer.π_desc D.toGlueData.diagram s.pt (fun k ↦ s.inj k) _ i).symm

private theorem comap_stalkMap_disjointPresheafed_ι_eq (i j : ι) (x : U i) (x' : U j)
    (h : ((disjointPresheafedGlueData U hU).toGlueData.ι i).base x =
      ((disjointPresheafedGlueData U hU).toGlueData.ι j).base x') :
    ValuationSpectrum.comap ((toRingPresheafedSpaceHom
        ((disjointPresheafedGlueData U hU).toGlueData.ι j)).stalkMap x').hom
      ((U j).stalkValuation x') = ValuationSpectrum.comap (eqToHom (congrArg
        ((TopCommRingCat.isCompleteSeparated.ι ⋙ forget₂ TopCommRingCat CommRingCat).mapPresheaf.obj
          (disjointPresheafedGlueData U hU).toGlueData.glued).presheaf.stalk h.symm)).hom
      (ValuationSpectrum.comap ((toRingPresheafedSpaceHom
          ((disjointPresheafedGlueData U hU).toGlueData.ι i)).stalkMap x).hom
        ((U i).stalkValuation x)) := by
  by_cases hij : i = j
  · subst hij; cases ((disjointPresheafedGlueData U hU).ι_isOpenEmbedding i).injective h
    rw [eqToHom_refl]; exact (congrFun ValuationSpectrum.comap_id _).symm
  · obtain ⟨z, -, -⟩ := ((disjointPresheafedGlueData U hU).ι_eq_iff_rel i j x x').mp h
    exact ((isEmpty_disjointPresheafed_V U hU hij).false z).elim

/-- Disjoint-union pre-adic space `∐ i, U i` obtained by gluing `U` along empty overlaps. -/
noncomputable def coproduct : PreAdicSpace.{u} :=
  descend U (fun i ↦ (disjointPresheafedGlueData U hU).toGlueData.ι i)
    (disjointPresheafedGlueData U hU).ι_jointly_surjective fun i x ↦
      have := PresheafedSpace.IsOpenImmersion.mapPresheaf_map
        (H := (disjointPresheafedGlueData U hU).ιIsOpenImmersion i)
        (TopCommRingCat.isCompleteSeparated.ι ⋙ forget₂ TopCommRingCat CommRingCat)
        ((disjointPresheafedGlueData U hU).toGlueData.ι i)
      PresheafedSpace.IsOpenImmersion.stalk_iso (H := this)
        (toRingPresheafedSpaceHom ((disjointPresheafedGlueData U hU).toGlueData.ι i)) x

/-- The `i`-th open-immersion coprojection `U i ⟶ coproduct U hU` in `PreAdicSpace.{u}`. -/
noncomputable def coproductι (i : ι) : U i ⟶ coproduct U hU :=
  toDescend _ _ (comap_stalkMap_disjointPresheafed_ι_eq U hU) i

/-- Each coprojection `coproductι U hU i` is an open immersion of pre-adic spaces. -/
instance isOpenImmersion_coproductι (i : ι) : IsOpenImmersion (coproductι U hU i) :=
  (disjointPresheafedGlueData U hU).ιIsOpenImmersion i

/-- `coproduct U hU` with `coproductι U hU` is a colimit cofan in `PreAdicSpace.{u}`. -/
noncomputable def isColimitCofanCoproduct :
    IsColimit (Cofan.mk (coproduct U hU) (coproductι U hU)) :=
  isColimitOfIsColimitForgetToPresheafedSpace (Cofan.mk (coproduct U hU) (coproductι U hU))
    (fun x ↦
      let ⟨i, y, hy⟩ := (disjointPresheafedGlueData U hU).ι_jointly_surjective x; ⟨⟨i⟩, y, hy⟩)
    ((IsColimit.precomposeInvEquiv (Discrete.compNatIsoDiscrete U forgetToPresheafedSpace) _)
      (IsColimit.ofIsoColimit (isColimitCofanDisjointPresheafed U hU)
        (Cocone.ext (Iso.refl _) fun ⟨_⟩ ↦ (Category.comp_id _).trans (Category.id_comp _).symm)))

/-- Distinct coprojections into `coproduct U hU` have disjoint ranges. -/
theorem disjoint_range_coproductι {i j : ι} (hij : i ≠ j) :
    Disjoint (Set.range (coproductι U hU i).base) (Set.range (coproductι U hU j).base) :=
  Set.disjoint_left.mpr fun _ ⟨x, hx⟩ ⟨y, hy⟩ ↦ by
    change ((disjointPresheafedGlueData U hU).toGlueData.ι i).base x = _ at hx
    change ((disjointPresheafedGlueData U hU).toGlueData.ι j).base y = _ at hy
    obtain ⟨z, -, -⟩ :=
      ((disjointPresheafedGlueData U hU).ι_eq_iff_rel i j x y).mp (hx.trans hy.symm)
    exact (isEmpty_disjointPresheafed_V U hU hij).false z

/-- The ranges of `coproductι U hU` cover `coproduct U hU`. -/
theorem iUnion_range_coproductι : ⋃ i : ι, Set.range (coproductι U hU i).base = Set.univ :=
  Set.eq_univ_of_forall fun z ↦
    let ⟨i, y, hy⟩ := (disjointPresheafedGlueData U hU).ι_jointly_surjective z
    Set.mem_iUnion.mpr ⟨i, y, hy⟩

/-- Every coprojection `coproductι U hU i` has clopen range in `coproduct U hU`. -/
theorem isClopen_range_coproductι (i : ι) : IsClopen (Set.range (coproductι U hU i).base) := by
  refine ⟨isOpen_compl_iff.mp ?_, (coproductι U hU i).isOpenEmbedding.isOpen_range⟩
  have hcompl : (Set.range (coproductι U hU i).base)ᶜ =
      ⋃ (j : {j : ι // j ≠ i}), Set.range (coproductι U hU j.1).base := by
    ext z; simp only [Set.mem_compl_iff, Set.mem_iUnion, Subtype.exists]
    exact ⟨fun hz ↦ let ⟨j, y, hy⟩ := (disjointPresheafedGlueData U hU).ι_jointly_surjective z
      ⟨j, fun hji ↦ hz (hji ▸ ⟨y, hy⟩), y, hy⟩,
      fun ⟨j, hji, y, hy⟩ ⟨x, hx⟩ ↦
        Set.disjoint_left.mp (disjoint_range_coproductι U hU hji) ⟨y, hy⟩ ⟨x, hx⟩⟩
  exact hcompl ▸ isOpen_iUnion fun j ↦ (coproductι U hU j.1).isOpenEmbedding.isOpen_range

/-- Canonical homeomorphism `(Σ i : ι, U i) ≃ₜ coproduct U hU`. -/
noncomputable def coproductSigmaHomeomorph : (Σ i : ι, U i) ≃ₜ coproduct U hU :=
  (IsOpenEmbedding.of_continuous_injective_isOpenMap
    (f := fun p : Σ i : ι, U i ↦ (coproductι U hU p.1).base p.2)
    (continuous_sigma fun i ↦ ((coproductι U hU i).base).hom.continuous)
    (fun ⟨i, x⟩ ⟨j, y⟩ hxy ↦ by
      by_cases hij : i = j
      · subst hij; exact congrArg (Sigma.mk i) ((coproductι U hU i).isOpenEmbedding.injective hxy)
      · exact (Set.disjoint_left.mp (disjoint_range_coproductι U hU hij) ⟨x, rfl⟩
          ⟨y, hxy.symm⟩).elim)
    (isOpenMap_sigma.mpr fun i ↦ (coproductι U hU i).isOpenEmbedding.isOpenMap)
  ).toHomeomorphOfSurjective fun z ↦
    let ⟨i, y, hy⟩ := (disjointPresheafedGlueData U hU).ι_jointly_surjective z; ⟨⟨i, y⟩, hy⟩

@[simp, grind =] theorem coproductSigmaHomeomorph_apply (i : ι) (x : U i) :
    coproductSigmaHomeomorph U hU ⟨i, x⟩ = (coproductι U hU i).base x := (rfl)

@[simp] theorem isSheafy_coproduct_iff : isSheafy (coproduct U hU) ↔ ∀ i, isSheafy (U i) :=
  ⟨fun h i ↦ isSheafy_of_isOpenImmersion h (coproductι U hU i), fun hs ↦
    PresheafedSpace.isSheaf_of_isColimit (Discrete.functor fun i ↦ (U i).toPresheafedSpace)
      (fun ⟨i⟩ ↦ hs i) (isColimitCofanDisjointPresheafed U hU)⟩

@[simp] theorem isLocallyAffinoid_coproduct_iff :
    isLocallyAffinoid (coproduct U hU) ↔ ∀ i, isLocallyAffinoid (U i) :=
  ⟨fun h i ↦ isLocallyAffinoid_of_isOpenImmersion h (coproductι U hU i), fun hl ↦
    isLocallyAffinoid_of_jointly_surjective (coproductι U hU) hl
      (disjointPresheafedGlueData U hU).ι_jointly_surjective⟩

@[simp] theorem isAdic_coproduct_iff : isAdic (coproduct U hU) ↔ ∀ i, isAdic (U i) := by
  simp only [isAdic_iff, isSheafy_coproduct_iff, isLocallyAffinoid_coproduct_iff, forall_and]
end Coproduct

/-- Any small family `U : ι → PreAdicSpace.{u}` with subsingleton `𝒪(⊥)` has a coproduct. -/
theorem hasCoproduct_of_subsingleton_presheaf_bot {ι : Type v} [Small.{u} ι]
    (U : ι → PreAdicSpace.{u})
    (hU : ∀ i, Subsingleton ((U i).toPresheafedSpace.presheaf.obj (op ⊥)).obj.α) :
    HasCoproduct U := by
  obtain ⟨ι', ⟨e⟩⟩ := Small.equiv_small (α := ι)
  have : HasColimit (Discrete.functor fun k : ι' ↦ U (e.symm k)) :=
    HasColimit.mk ⟨_, isColimitCofanCoproduct _ fun k ↦ hU (e.symm k)⟩
  have : HasColimit ((Discrete.equivalence e.symm).functor ⋙ Discrete.functor U) :=
    hasColimit_of_iso (F := Discrete.functor fun k : ι' ↦ U (e.symm k))
      (Discrete.natIso fun _ ↦ Iso.refl _)
  exact hasColimit_of_equivalence_comp (Discrete.equivalence e.symm)
end PreAdicSpace

private noncomputable def isColimitFullSubcategoryCofan {P : ObjectProperty PreAdicSpace.{u}}
    {ι : Type u} (U : ι → P.FullSubcategory)
    (hsub : ∀ i, Subsingleton ((U i).obj.toPresheafedSpace.presheaf.obj (op ⊥)).obj.α)
    (hP : P (PreAdicSpace.coproduct (fun i ↦ (U i).obj) hsub)) :
    IsColimit (Cofan.mk (⟨_, hP⟩ : P.FullSubcategory) fun i ↦
      ObjectProperty.homMk (PreAdicSpace.coproductι (fun k ↦ (U k).obj) hsub i)) :=
  let hc := PreAdicSpace.isColimitCofanCoproduct (fun i ↦ (U i).obj) hsub
  Cofan.IsColimit.mk _ (fun s ↦ ObjectProperty.homMk (hc.desc (Cofan.mk s.pt.obj fun i ↦
    (s.inj i).hom))) (fun s i ↦ ObjectProperty.hom_ext _ (hc.fac (Cofan.mk s.pt.obj fun k ↦
      (s.inj k).hom) ⟨i⟩)) fun s m hm ↦ ObjectProperty.hom_ext _ <|
        hc.uniq (Cofan.mk s.pt.obj fun k ↦ (s.inj k).hom) m.hom fun ⟨i⟩ ↦ congrArg (·.hom) (hm i)

private theorem hasColimitsOfShape_discrete_fullSubcategory {P : ObjectProperty PreAdicSpace.{u}}
    (hsub : ∀ X : P.FullSubcategory,
      Subsingleton (X.obj.toPresheafedSpace.presheaf.obj (op ⊥)).obj.α)
    (hcoprod : ∀ {ι' : Type u} (U : ι' → P.FullSubcategory),
      P (PreAdicSpace.coproduct (fun i ↦ (U i).obj) fun i ↦ hsub (U i)))
    {ι : Type v} [Small.{u} ι] : HasColimitsOfShape (Discrete ι) P.FullSubcategory :=
  let ⟨ι', ⟨e⟩⟩ := Small.equiv_small (α := ι)
  have : HasColimitsOfShape (Discrete ι') P.FullSubcategory := ⟨fun F ↦
    have : HasColimit (Discrete.functor (F.obj ∘ Discrete.mk)) :=
      HasColimit.mk ⟨_, isColimitFullSubcategoryCofan _ _ (hcoprod _)⟩
    hasColimit_of_iso Discrete.natIsoFunctor⟩
  hasColimitsOfShape_of_equivalence (Discrete.equivalence e.symm)

namespace SheafyPreAdicSpace
/-- `SheafyPreAdicSpace.{u}` admits all `u`-small discrete colimits. -/
instance instHasColimitsOfShapeDiscrete {ι : Type v} [Small.{u} ι] :
    HasColimitsOfShape (Discrete ι) SheafyPreAdicSpace.{u} :=
  hasColimitsOfShape_discrete_fullSubcategory (fun X ↦ X.property.subsingleton_presheaf_bot)
    fun U ↦ (PreAdicSpace.isSheafy_coproduct_iff _ _).mpr fun i ↦ (U i).property

/-- `SheafyPreAdicSpace.{u}` admits arbitrary `u`-small categorical coproducts. -/
instance instHasCoproducts : HasCoproducts.{u} SheafyPreAdicSpace.{u} := fun _ ↦ inferInstance

/-- `SheafyPreAdicSpace.{u}` admits all finite categorical coproducts. -/
instance instHasFiniteCoproducts : HasFiniteCoproducts SheafyPreAdicSpace.{u} :=
  hasFiniteCoproducts_of_hasCoproducts.{u} SheafyPreAdicSpace.{u}

/-- `SheafyPreAdicSpace.{u}` admits binary categorical coproducts. -/
instance instHasBinaryCoproducts : HasBinaryCoproducts SheafyPreAdicSpace.{u} := inferInstance
end SheafyPreAdicSpace

namespace AdicSpace
section CoproductCofan
variable {ι : Type u} (U : ι → AdicSpace.{u})

/-- Explicit coproduct cofan for `U : ι → AdicSpace.{u}` with open-immersion clopen legs. -/
@[expose] noncomputable def coproductCofan : Cofan U :=
  let hsub := fun i ↦ (U i).property.isSheafy.subsingleton_presheaf_bot
  Cofan.mk ⟨PreAdicSpace.coproduct (fun i ↦ (U i).obj) hsub,
      (PreAdicSpace.isAdic_coproduct_iff _ hsub).mpr fun i ↦ (U i).property⟩
    fun i ↦ ObjectProperty.homMk (PreAdicSpace.coproductι (fun k ↦ (U k).obj) hsub i)

/-- `coproductCofan U` is a colimit cofan in `AdicSpace.{u}`. -/
noncomputable def isColimitCoproductCofan : IsColimit (coproductCofan U) :=
  isColimitFullSubcategoryCofan U _ _

/-- Each coprojection leg of `coproductCofan U` is an open immersion of underlying pre-adic
spaces. -/
instance isOpenImmersion_coproductCofan_inj (i : ι) :
    PreAdicSpace.IsOpenImmersion ((coproductCofan U).inj i).hom :=
  PreAdicSpace.isOpenImmersion_coproductι _ _ i

/-- Distinct coprojection legs of `coproductCofan U` have disjoint ranges. -/
theorem disjoint_range_coproductCofan_inj {i j : ι} (hij : i ≠ j) :
    Disjoint (Set.range ((coproductCofan U).inj i).hom.base)
      (Set.range ((coproductCofan U).inj j).hom.base) :=
  PreAdicSpace.disjoint_range_coproductι _ _ hij

/-- Every coprojection leg of `coproductCofan U` has clopen range. -/
theorem isClopen_range_coproductCofan_inj (i : ι) :
    IsClopen (Set.range ((coproductCofan U).inj i).hom.base) :=
  PreAdicSpace.isClopen_range_coproductι _ _ i

/-- The ranges of the coprojection legs of `coproductCofan U` cover the coproduct space. -/
theorem iUnion_range_coproductCofan_inj :
    ⋃ i : ι, Set.range ((coproductCofan U).inj i).hom.base = Set.univ :=
  PreAdicSpace.iUnion_range_coproductι _ _

/-- Canonical homeomorphism `(Σ i : ι, (U i).obj) ≃ₜ (coproductCofan U).pt.obj`. -/
noncomputable def coproductSigmaHomeomorph : (Σ i : ι, (U i).obj) ≃ₜ (coproductCofan U).pt.obj :=
  PreAdicSpace.coproductSigmaHomeomorph _ _

@[simp, grind =] theorem coproductSigmaHomeomorph_apply (i : ι) (x : (U i).obj) :
    coproductSigmaHomeomorph U ⟨i, x⟩ = ((coproductCofan U).inj i).hom.base x := (rfl)
end CoproductCofan

/-- `AdicSpace.{u}` admits all `u`-small discrete colimits. -/
instance instHasColimitsOfShapeDiscrete {ι : Type v} [Small.{u} ι] :
    HasColimitsOfShape (Discrete ι) AdicSpace.{u} :=
  hasColimitsOfShape_discrete_fullSubcategory
    (fun X ↦ X.property.isSheafy.subsingleton_presheaf_bot)
    fun U ↦ (PreAdicSpace.isAdic_coproduct_iff _ _).mpr fun i ↦ (U i).property

/-- `AdicSpace.{u}` admits arbitrary `u`-small categorical coproducts. -/
instance instHasCoproducts : HasCoproducts.{u} AdicSpace.{u} := fun _ ↦ inferInstance

/-- `AdicSpace.{u}` admits all finite categorical coproducts. -/
instance instHasFiniteCoproducts : HasFiniteCoproducts AdicSpace.{u} :=
  hasFiniteCoproducts_of_hasCoproducts.{u} AdicSpace.{u}

/-- `AdicSpace.{u}` admits binary categorical coproducts. -/
instance instHasBinaryCoproducts : HasBinaryCoproducts AdicSpace.{u} := inferInstance
end AdicSpace
end TauCeti
end
