module

public import PaperLib.AlgebraicTopology.SimplicialCategory.SimplicialNerve
public import PaperLib.CategoryTheory.HigherToposAlgebra.ModelEquivalence.BergnerPushout
public import Mathlib.AlgebraicTopology.SimplicialSet.Presentable

/-!
# The Fixed-Object Model Structure on Simplicial Categories

This module constructs the Dwyer–Kan / Bergner combinatorial, left proper model category structure
`fixedObjModelCategory O` on `FixedObjCat O` for every object type `O : Type u`, building on the
alternating-word pushout analysis of `BergnerPushout.lean`:

* `fixedObjI O`: generating cofibrations `freeArrowCat O x y (∂Δ[n] ↪ Δ[n])`.
* `fixedObjJ O`: generating trivial cofibrations `freeArrowCat O x y (Λ[n + 1, k] ↪ Δ[n + 1])`.
* `fixedObjW O`: local Kan–Quillen weak equivalences (`∀ x y : O, WeakEquivalence (F.map x y)`).
* `fixedObjModelCategory O`: the model structure on `FixedObjCat O`.
* `isLeftProper_fixedObjModelCategory O`: left properness of `fixedObjModelCategory O`.
* `exists_fixedObj_cofibrantReplacement` and `exists_fixedObj_fibrantReplacement`: cofibrant and
  locally Kan fibrant replacements fixing the object type `O`.
* `changeObjLeft_cofibration` and `changeObjLeft_trivialCofibration`: `changeObjLeft g` preserves
  cofibrations and trivial cofibrations for every `g : O₁ → O₂`.
-/

public section

open CategoryTheory Limits Opposite HomotopicalAlgebra
open scoped Simplicial SSet.modelCategoryQuillen
open PaperLib.CategoryTheory.MorphismProperty
  (isWeakFactorizationSystem_llp_rlp_of_hasSmallObjectArgument)

universe u

namespace CategoryTheory.EnrichedCat.FixedObjCat

/-! ### 1. Generating Sets and Small Object Argument -/

section Generators

variable (O : Type u)

/-- Generating cofibrations of `FixedObjCat O`: free-arrow boundary inclusions
`freeArrowCat O x y (∂Δ[n]) ⟶ freeArrowCat O x y (Δ[n])`. -/
@[expose] def fixedObjI : MorphismProperty (FixedObjCat O) :=
  MorphismProperty.ofHoms fun p : O × O × ℕ ↦
    (freeArrowCatFunctor O p.1 p.2.1).map (∂Δ[p.2.2] : (Δ[p.2.2] : SSet.{u}).Subcomplex).ι

/-- Generating trivial cofibrations of `FixedObjCat O`: free-arrow horn inclusions
`freeArrowCat O x y (Λ[n + 1, k]) ⟶ freeArrowCat O x y (Δ[n + 1])`. -/
@[expose] def fixedObjJ : MorphismProperty (FixedObjCat O) :=
  MorphismProperty.ofHoms fun p : O × O × Σ n : ℕ, Fin (n + 2) ↦
    (freeArrowCatFunctor O p.1 p.2.1).map
      (Λ[p.2.2.1 + 1, p.2.2.2] : (Δ[p.2.2.1 + 1] : SSet.{u}).Subcomplex).ι

/-- Local Kan–Quillen weak equivalences in `FixedObjCat O`. -/
@[expose] def fixedObjW : MorphismProperty (FixedObjCat O) :=
  fun _ _ F ↦ ∀ x y : O, WeakEquivalence (F.map x y)

instance instIsSmallFixedObjI : (fixedObjI O).IsSmall.{u} :=
  MorphismProperty.isSmall_ofHoms _

instance instIsSmallFixedObjJ : (fixedObjJ O).IsSmall.{u} :=
  MorphismProperty.isSmall_ofHoms _

instance instHasTwoOutOfThreeFixedObjW : (fixedObjW O).HasTwoOutOfThreeProperty where
  comp_mem F G hF hG x y := by
    have := hF x y; have := hG x y
    change WeakEquivalence (F.map x y ≫ G.map x y); infer_instance
  of_postcomp F G hG hFG x y := by
    have := hG x y; have := hFG x y
    exact weakEquivalence_of_postcomp (F.map x y) (G.map x y)
  of_precomp F G hF hFG x y := by
    have := hF x y; have := hFG x y
    exact weakEquivalence_of_precomp (F.map x y) (G.map x y)

instance instIsStableUnderRetractsFixedObjW : (fixedObjW O).IsStableUnderRetracts where
  of_retract h hG x y :=
    (weakEquivalence_iff _).2
      ((weakEquivalences SSet.{u}).of_retract (h.map (evalHom O x y))
        ((weakEquivalence_iff _).1 (hG x y)))

/-- Exact characterization of `(fixedObjI O).rlp`: local Kan trivial fibrations. -/
theorem mem_rlp_fixedObjI_iff {C D : FixedObjCat O} (p : C ⟶ D) :
    (fixedObjI O).rlp p ↔ ∀ x y : O, SSet.modelCategoryQuillen.I.rlp (p.map x y) := by
  constructor
  · intro hp x y
    rintro _ _ _ ⟨n⟩
    exact (hasLiftingProperty_freeArrow_iff x y ∂Δ[n].ι p).1
      (hp _ (MorphismProperty.ofHoms.mk (⟨x, y, n⟩ : O × O × ℕ)))
  · intro hp
    rintro _ _ _ ⟨⟨x, y, n⟩⟩
    exact (hasLiftingProperty_freeArrow_iff x y ∂Δ[n].ι p).2
      (hp x y _ (SSet.modelCategoryQuillen.boundary_ι_mem_I n))

/-- Exact characterization of `(fixedObjJ O).rlp`: local Kan fibrations. -/
theorem mem_rlp_fixedObjJ_iff {C D : FixedObjCat O} (p : C ⟶ D) :
    (fixedObjJ O).rlp p ↔ ∀ x y : O, SSet.modelCategoryQuillen.J.rlp (p.map x y) := by
  constructor
  · intro hp x y _ _ _ h
    simp only [SSet.modelCategoryQuillen.J, MorphismProperty.iSup_iff] at h
    rcases h with ⟨n, ⟨k⟩⟩
    exact (hasLiftingProperty_freeArrow_iff x y Λ[n + 1, k].ι p).1
      (hp _ (MorphismProperty.ofHoms.mk (⟨x, y, ⟨n, k⟩⟩ : O × O × Σ m : ℕ, Fin (m + 2))))
  · intro hp
    rintro _ _ _ ⟨⟨x, y, ⟨n, k⟩⟩⟩
    exact (hasLiftingProperty_freeArrow_iff x y Λ[n + 1, k].ι p).2
      (hp x y _ (SSet.modelCategoryQuillen.horn_ι_mem_J (n + 1) k))

private lemma isCardinalPresentable_freeArrowCat_of_le (x y : O) (K : SSet.{u})
    (κ : Cardinal.{u}) [Fact κ.IsRegular] [IsCardinalPresentable K κ] :
    IsCardinalPresentable (freeArrowCat O x y K) κ := by
  change IsCardinalPresentable ((freeArrowCatFunctor O x y).obj K) κ
  refine IsCardinalPresentable.mk fun J _ _ F c hc ↦ ?_
  have _ : IsFiltered J := isFiltered_of_isCardinalFiltered J κ
  have hc' : IsColimit ((evalHom O x y).mapCocone c) := isColimitOfPreserves (evalHom O x y) hc
  constructor
  · intro g
    obtain ⟨j, f, hf⟩ := IsCardinalPresentable.exists_hom_of_isColimit κ hc'
      ((freeArrowAdj O x y).homEquiv K c.pt g)
    refine ⟨j, ((freeArrowAdj O x y).homEquiv K (F.obj j)).symm f, ?_⟩
    apply ((freeArrowAdj O x y).homEquiv K c.pt).injective
    rw [Adjunction.homEquiv_naturality_right, Equiv.apply_symm_apply]
    exact hf
  · intro j f₁ f₂ hf
    have hf' : (freeArrowAdj O x y).homEquiv K (F.obj j) f₁ ≫
        ((evalHom O x y).mapCocone c).ι.app j =
      (freeArrowAdj O x y).homEquiv K (F.obj j) f₂ ≫
        ((evalHom O x y).mapCocone c).ι.app j := by
      rw [Functor.mapCocone_ι_app, ← Adjunction.homEquiv_naturality_right,
        ← Adjunction.homEquiv_naturality_right, hf]
    obtain ⟨j', a, ha⟩ := IsCardinalPresentable.exists_eq_of_isColimit' κ hc'
      ((freeArrowAdj O x y).homEquiv K (F.obj j) f₁)
      ((freeArrowAdj O x y).homEquiv K (F.obj j) f₂) hf'
    refine ⟨j', a, ((freeArrowAdj O x y).homEquiv K (F.obj j')).injective ?_⟩
    rw [Adjunction.homEquiv_naturality_right, Adjunction.homEquiv_naturality_right]
    exact ha

lemma hasSmallObjectArgument_ofHoms_freeArrow {ι : Type u}
    (x y : ι → O) (A B : ι → SSet.{u}) (g : ∀ i, A i ⟶ B i)
    (hfin : ∀ i, IsFinitelyPresentable.{u} (A i)) :
    MorphismProperty.HasSmallObjectArgument.{u}
      (MorphismProperty.ofHoms fun i ↦ (freeArrowCatFunctor O (x i) (y i)).map (g i)) := by
  let P := MorphismProperty.ofHoms fun i ↦ (freeArrowCatFunctor O (x i) (y i)).map (g i)
  have : Fact Cardinal.aleph0.{u}.IsRegular := Cardinal.fact_isRegular_aleph0
  let _ : OrderBot Cardinal.aleph0.{u}.ord.ToType := Cardinal.orderBotAleph0OrdToType
  have : MorphismProperty.IsSmall.{u} P := MorphismProperty.isSmall_ofHoms ..
  have : MorphismProperty.IsCardinalForSmallObjectArgument P Cardinal.aleph0.{u} :=
    { preservesColimit := fun {X₁ Y₁ X₂ Y₂} i hi f hf ↦ by
        rcases hi with ⟨k⟩
        have : IsFinitelyPresentable.{u} (A k) := hfin k
        have : IsCardinalPresentable ((freeArrowCatFunctor O (x k) (y k)).obj (A k))
            Cardinal.aleph0.{u} :=
          isCardinalPresentable_freeArrowCat_of_le O (x k) (y k) (A k) Cardinal.aleph0.{u}
        infer_instance }
  exact ⟨.aleph0, inferInstance, inferInstance, inferInstance⟩

instance instHasSmallObjectArgumentFixedObjI :
    MorphismProperty.HasSmallObjectArgument.{u} (fixedObjI O) :=
  hasSmallObjectArgument_ofHoms_freeArrow O
    (fun p : O × O × ℕ ↦ p.1) (fun p ↦ p.2.1)
    (fun p ↦ (∂Δ[p.2.2] : SSet.{u})) (fun p ↦ Δ[p.2.2])
    (fun p ↦ (∂Δ[p.2.2] : (Δ[p.2.2] : SSet.{u}).Subcomplex).ι)
    (fun _ ↦ inferInstance)

instance instHasSmallObjectArgumentFixedObjJ :
    MorphismProperty.HasSmallObjectArgument.{u} (fixedObjJ O) :=
  hasSmallObjectArgument_ofHoms_freeArrow O
    (fun p : O × O × Σ n : ℕ, Fin (n + 2) ↦ p.1) (fun p ↦ p.2.1)
    (fun p ↦ (Λ[p.2.2.1 + 1, p.2.2.2] : SSet.{u})) (fun p ↦ Δ[p.2.2.1 + 1])
    (fun p ↦ (Λ[p.2.2.1 + 1, p.2.2.2] : (Δ[p.2.2.1 + 1] : SSet.{u}).Subcomplex).ι)
    (fun _ ↦ inferInstance)

end Generators

/-! ### 2. The Fixed-Object Model Category Structure -/

section FixedObjModel

variable (O : Type u)

private lemma preservesWellOrderContinuous_evalHom (x y : O) (J : Type u)
    [LinearOrder J] [OrderBot J] :
    PreservesWellOrderContinuousOfShape J (evalHom O x y) where
  preservesColimitsOfShape m hm := by
    have : Nonempty (Set.Iio m) := ⟨⟨⊥, bot_lt_iff_ne_bot.2 hm.ne_bot⟩⟩
    have : IsFiltered (Set.Iio m) := inferInstance
    infer_instance

private lemma isStableUnderTransfiniteComposition_componentwise
    (Q : MorphismProperty SSet.{u}) [Q.IsStableUnderTransfiniteComposition.{u}] :
    MorphismProperty.IsStableUnderTransfiniteComposition.{u}
      (fun (C D : FixedObjCat O) (f : C ⟶ D) ↦ ∀ x y : O, Q (f.map x y)) := by
  refine ⟨fun J _ _ _ _ ↦ ⟨fun {X Y} g hg x y ↦ ?_⟩⟩
  rcases hg with ⟨c⟩
  have : Nonempty J := ⟨⊥⟩
  have : IsFiltered J := inferInstance
  have : PreservesWellOrderContinuousOfShape J (evalHom O x y) :=
    preservesWellOrderContinuous_evalHom O x y J
  have : PreservesColimitsOfShape J (evalHom O x y) := inferInstance
  let c' : (Q.inverseImage (evalHom O x y)).TransfiniteCompositionOfShape J g :=
    { toTransfiniteCompositionOfShape := c.toTransfiniteCompositionOfShape
      map_mem := fun j hj ↦ c.map_mem j hj x y }
  exact Q.transfiniteCompositionsOfShape_le J _ ⟨c'.map⟩

/-- Every morphism in `(fixedObjI O).rlp.llp` is a local monomorphism. -/
theorem mono_map_of_mem_llp_rlp_fixedObjI {C D : FixedObjCat O} {f : C ⟶ D}
    (hf : (fixedObjI O).rlp.llp f) (a b : O) : Mono (f.map a b) := by
  let P : MorphismProperty (FixedObjCat O) := fun _ _ g ↦ ∀ x y : O, Mono (g.map x y)
  have : P.IsStableUnderRetracts :=
    ⟨fun h hG x y ↦
      (MorphismProperty.monomorphisms SSet.{u}).of_retract (h.map (evalHom O x y)) (hG x y)⟩
  have : P.IsStableUnderTransfiniteComposition.{u} :=
    isStableUnderTransfiniteComposition_componentwise O (MorphismProperty.monomorphisms SSet.{u})
  have hPush : (fixedObjI O).pushouts ≤ P := by
    rintro X Y g ⟨_, _, _, _, _, ⟨⟨x, y, n⟩⟩, hpo⟩ p q
    exact mono_map_of_isPushout_freeArrow ∂Δ[n].ι hpo.flip p q
  have hCopPush : (fixedObjI O).coproducts.pushouts ≤ P :=
    (MorphismProperty.pushouts_coproducts_le_transfiniteCompositions_pushouts
      (fixedObjI O)).trans ((MorphismProperty.transfiniteCompositions_monotone hPush).trans
        P.transfiniteCompositions_le)
  have hTC : (fixedObjI O).coproducts.pushouts.transfiniteCompositions ≤ P :=
    (MorphismProperty.transfiniteCompositions_monotone hCopPush).trans P.transfiniteCompositions_le
  rw [MorphismProperty.llp_rlp_of_hasSmallObjectArgument.{u} (fixedObjI O)] at hf
  exact ((MorphismProperty.retracts_monotone hTC).trans P.retracts_le) _ hf a b

/-- Every morphism in `(fixedObjJ O).rlp.llp` is a local anodyne extension. -/
theorem anodyneExtensions_map_of_mem_llp_rlp_fixedObjJ {C D : FixedObjCat O} {f : C ⟶ D}
    (hf : (fixedObjJ O).rlp.llp f) (a b : O) : SSet.anodyneExtensions (f.map a b) := by
  let Q : MorphismProperty (FixedObjCat O) :=
    fun _ _ g ↦ ∀ x y : O, SSet.anodyneExtensions (g.map x y)
  have : Q.IsStableUnderRetracts :=
    ⟨fun h hG x y ↦ SSet.anodyneExtensions.of_retract (h.map (evalHom O x y)) (hG x y)⟩
  have : Q.IsStableUnderTransfiniteComposition.{u} :=
    isStableUnderTransfiniteComposition_componentwise O SSet.anodyneExtensions.{u}
  have hPush : (fixedObjJ O).pushouts ≤ Q := by
    rintro X Y g ⟨_, _, _, _, _, ⟨⟨x, y, ⟨n, k⟩⟩⟩, hpo⟩ p q
    exact anodyneExtensions_map_of_isPushout_freeArrow Λ[n + 1, k].ι
      (SSet.anodyneExtensions.horn_ι k) hpo.flip p q
  have hCopPush : (fixedObjJ O).coproducts.pushouts ≤ Q :=
    (MorphismProperty.pushouts_coproducts_le_transfiniteCompositions_pushouts
      (fixedObjJ O)).trans ((MorphismProperty.transfiniteCompositions_monotone hPush).trans
        Q.transfiniteCompositions_le)
  have hTC : (fixedObjJ O).coproducts.pushouts.transfiniteCompositions ≤ Q :=
    (MorphismProperty.transfiniteCompositions_monotone hCopPush).trans Q.transfiniteCompositions_le
  rw [MorphismProperty.llp_rlp_of_hasSmallObjectArgument.{u} (fixedObjJ O)] at hf
  exact ((MorphismProperty.retracts_monotone hTC).trans Q.retracts_le) _ hf a b

lemma llp_rlp_fixedObjJ_le_fixedObjW : (fixedObjJ O).rlp.llp ≤ fixedObjW O := fun _ _ _ hf x y ↦
  (weakEquivalence_iff _).2
    (SSet.weakEquivalence_of_anodyneExtensions _
      (anodyneExtensions_map_of_mem_llp_rlp_fixedObjJ O hf x y))

lemma rlp_fixedObjI_le_fixedObjW : (fixedObjI O).rlp ≤ fixedObjW O := by
  intro C D p hp x y
  have hmono : (MorphismProperty.monomorphisms SSet.{u}).rlp (p.map x y) := by
    rw [SSet.rlp_monomorphisms]
    exact (mem_rlp_fixedObjI_iff O p).1 hp x y
  exact SSet.modelCategoryQuillen.weakEquivalence_of_rlp_monomorphisms hmono

lemma rlp_fixedObjI_le_rlp_fixedObjJ : (fixedObjI O).rlp ≤ (fixedObjJ O).rlp := by
  intro C D p hp
  rw [mem_rlp_fixedObjJ_iff]
  intro x y
  have hmono : (MorphismProperty.monomorphisms SSet.{u}).rlp (p.map x y) := by
    rw [SSet.rlp_monomorphisms]
    exact (mem_rlp_fixedObjI_iff O p).1 hp x y
  rintro _ _ _ h
  simp only [SSet.modelCategoryQuillen.J, MorphismProperty.iSup_iff] at h
  rcases h with ⟨n, ⟨k⟩⟩
  exact hmono _ (MorphismProperty.monomorphisms.infer_property _)

lemma rlp_fixedObjJ_inf_fixedObjW_le_rlp_fixedObjI :
    (fixedObjJ O).rlp ⊓ fixedObjW O ≤ (fixedObjI O).rlp := by
  intro C D p ⟨hpJ, hpW⟩
  rw [mem_rlp_fixedObjI_iff]
  intro x y
  have : Fibration (p.map x y) := (fibration_iff _).2 ((mem_rlp_fixedObjJ_iff O p).1 hpJ x y)
  have : WeakEquivalence (p.map x y) := hpW x y
  rw [← SSet.rlp_monomorphisms]
  exact SSet.modelCategoryQuillen.rlp_monomorphisms_of_fibration_weakEquivalence (p.map x y)

/-- The **fixed-object model category structure** on `FixedObjCat O` (Dwyer–Kan / Bergner), with
cofibrations `(fixedObjI O).rlp.llp`, fibrations `(fixedObjJ O).rlp` (local Kan fibrations), and
weak equivalences `fixedObjW O` (local Kan weak equivalences). -/
@[implicit_reducible, expose] noncomputable def fixedObjModelCategory :
    ModelCategory (FixedObjCat O) :=
  let hWFS_I : (fixedObjI O).rlp.llp.IsWeakFactorizationSystem (fixedObjI O).rlp :=
    isWeakFactorizationSystem_llp_rlp_of_hasSmallObjectArgument.{u} (fixedObjI O)
  let hWFS_J : (fixedObjJ O).rlp.llp.IsWeakFactorizationSystem (fixedObjJ O).rlp :=
    isWeakFactorizationSystem_llp_rlp_of_hasSmallObjectArgument.{u} (fixedObjJ O)
  let hTrivFib : (fixedObjJ O).rlp ⊓ fixedObjW O = (fixedObjI O).rlp :=
    le_antisymm (rlp_fixedObjJ_inf_fixedObjW_le_rlp_fixedObjI O) fun _ _ _ hf ↦
      ⟨rlp_fixedObjI_le_rlp_fixedObjJ O _ hf, rlp_fixedObjI_le_fixedObjW O _ hf⟩
  let hJ_le_I : (fixedObjJ O).rlp.llp ≤ (fixedObjI O).rlp.llp :=
    fun _ _ _ hf _ _ g hp ↦ hf g (rlp_fixedObjI_le_rlp_fixedObjJ O g hp)
  let hTrivCof : (fixedObjI O).rlp.llp ⊓ fixedObjW O = (fixedObjJ O).rlp.llp := by
    refine le_antisymm (fun {A B} f hf ↦ ?_)
      (fun {A B} f hf ↦ ⟨hJ_le_I _ hf, llp_rlp_fixedObjJ_le_fixedObjW O _ hf⟩)
    have fac := MorphismProperty.factorizationData (fixedObjJ O).rlp.llp (fixedObjJ O).rlp f
    have hfac_i_W : fixedObjW O fac.i := llp_rlp_fixedObjJ_le_fixedObjW O _ fac.hi
    have hfac_p_W : fixedObjW O fac.p :=
      (fixedObjW O).of_precomp fac.i fac.p hfac_i_W (by rw [fac.fac]; exact hf.2)
    have hfac_p_I : (fixedObjI O).rlp fac.p :=
      rlp_fixedObjJ_inf_fixedObjW_le_rlp_fixedObjI O _ ⟨fac.hp, hfac_p_W⟩
    have : HasLiftingProperty f fac.p :=
      MorphismProperty.hasLiftingProperty_of_wfs f fac.p hf.1 hfac_p_I
    have sq : CommSq fac.i f fac.p (𝟙 B) := ⟨by rw [fac.fac, Category.comp_id]⟩
    have hret : RetractArrow f fac.i :=
      { i := { left := 𝟙 A, right := sq.lift, w := by dsimp; rw [Category.id_comp, sq.fac_left] }
        r := { left := 𝟙 A, right := fac.p, w := by dsimp; rw [Category.id_comp, fac.fac] }
        retract := CommaMorphism.ext (Category.id_comp (𝟙 A)) sq.fac_right }
    exact MorphismProperty.of_retract hret fac.hi
  @ModelCategory.mk' (FixedObjCat O) _ ⟨(fixedObjJ O).rlp⟩ ⟨(fixedObjI O).rlp.llp⟩ ⟨fixedObjW O⟩
    (hasFiniteLimits_of_hasLimitsOfSize _) (hasFiniteColimits_of_hasColimitsOfSize _)
    (instHasTwoOutOfThreeFixedObjW O)
    (by change (fixedObjI O).rlp.llp.IsWeakFactorizationSystem ((fixedObjJ O).rlp ⊓ fixedObjW O)
        rwa [hTrivFib])
    (by change ((fixedObjI O).rlp.llp ⊓ fixedObjW O).IsWeakFactorizationSystem (fixedObjJ O).rlp
        rwa [hTrivCof])

@[simp] lemma fixedObjModelCategory_cofibrations :
    @cofibrations (FixedObjCat O) _ (fixedObjModelCategory O).categoryWithCofibrations =
      (fixedObjI O).rlp.llp := rfl

@[simp] lemma fixedObjModelCategory_fibrations :
    @fibrations (FixedObjCat O) _ (fixedObjModelCategory O).categoryWithFibrations =
      (fixedObjJ O).rlp := rfl

@[simp] lemma fixedObjModelCategory_weakEquivalences :
    @weakEquivalences (FixedObjCat O) _ (fixedObjModelCategory O).categoryWithWeakEquivalences =
      fixedObjW O := rfl

end FixedObjModel

/-! ### 3. Left Properness of `FixedObjCat O` -/

section LeftProper

variable (O : Type u)

/-- Pushout gluing property used to establish left properness of `FixedObjCat O`. -/
private def FixedObjGluingProp : MorphismProperty (FixedObjCat O) :=
  fun A B i ↦
    (∀ {C D : FixedObjCat O} {f : A ⟶ C} {f' : B ⟶ D} {i' : C ⟶ D},
      IsPushout i f f' i' → ∀ a b : O, Mono (i'.map a b)) ∧
    (∀ {C D C' D' : FixedObjCat O}
      {f : A ⟶ C} {f' : B ⟶ D} {i' : C ⟶ D}
      {g : C ⟶ C'} {f'' : B ⟶ D'} {i'' : C' ⟶ D'} {g' : D ⟶ D'},
      IsPushout i f f' i' → IsPushout i (f ≫ g) f'' i'' →
      f' ≫ g' = f'' → i' ≫ g' = g ≫ i'' →
      fixedObjW O g → fixedObjW O g')

private lemma fixedObjI_le_gluingProp : fixedObjI O ≤ FixedObjGluingProp O := by
  rintro _ _ _ ⟨⟨x, y, n⟩⟩
  refine ⟨fun hpo a b ↦ mono_map_of_isPushout_freeArrow ∂Δ[n].ι hpo a b,
    fun hpo₁ hpo₂ hg₁ hg₂ hg a b ↦
      weakEquivalence_of_isPushout_freeArrow_gluing ∂Δ[n].ι hpo₁ hpo₂ hg₁ hg₂ hg a b⟩

private lemma isStableUnderCobaseChange_gluingProp :
    (FixedObjGluingProp O).IsStableUnderCobaseChange where
  of_isPushout {A A' B B' f g f' g'} sq hf := by
    refine ⟨fun {C D h h' i'} hpo a b ↦ hf.1 (sq.flip.paste_vert hpo) a b,
      fun {C D C' D' h h' i' k h'' i'' k'} hpo₁ hpo₂ hk₁ hk₂ hk ↦ ?_⟩
    have h1 : IsPushout f (g ≫ h) (g' ≫ h') i' := sq.flip.paste_vert hpo₁
    have h2 : IsPushout f ((g ≫ h) ≫ k) (g' ≫ h'') i'' := by
      rw [Category.assoc]; exact sq.flip.paste_vert hpo₂
    exact hf.2 h1 h2 (by rw [Category.assoc, hk₁]) hk₂ hk

private lemma isStableUnderRetracts_gluingProp :
    (FixedObjGluingProp O).IsStableUnderRetracts where
  of_retract {A B A₁ B₁ i j} hret hj := by
    have hiw : i ≫ hret.i.right = hret.i.left ≫ j := hret.i.w.symm
    have hrw : j ≫ hret.r.right = hret.r.left ≫ i := hret.r.w.symm
    refine ⟨fun {C D f f' i'} hpo a b ↦ ?_,
      fun {C D C' D' f f' i' g f'' i'' g'} hpo₁ hpo₂ hg₁ hg₂ hg ↦ ?_⟩
    · let f₁ : A₁ ⟶ C := hret.r.left ≫ f
      have hpoJ : IsPushout j f₁ (pushout.inl j f₁) (pushout.inr j f₁) :=
        IsPushout.of_hasPushout _ _
      let eIn : D ⟶ pushout j f₁ :=
        hpo.desc (hret.i.right ≫ pushout.inl j f₁) (pushout.inr j f₁) (by
          rw [← Category.assoc, hiw, Category.assoc hret.i.left,
            pushout.condition, ← Category.assoc]
          have h1 : hret.i.left ≫ f₁ = f := by
            dsimp only [f₁]
            rw [← Category.assoc, hret.retract_left]
            exact Category.id_comp f
          rw [h1])
      let eOut : pushout j f₁ ⟶ D :=
        pushout.desc (hret.r.right ≫ f') i' (by
          rw [← Category.assoc, hrw, Category.assoc, hpo.w, Category.assoc])
      have hret' : RetractArrow i' (pushout.inr j f₁) :=
        { i := { left := 𝟙 C, right := eIn, w := by simp [eIn] }
          r := { left := 𝟙 C, right := eOut, w := by simp [eOut] }
          retract := CommaMorphism.ext (Category.id_comp (𝟙 C)) (hpo.hom_ext
            (by
              change f' ≫ eIn ≫ eOut = f' ≫ 𝟙 D
              rw [Category.comp_id, ← Category.assoc, hpo.inl_desc, Category.assoc,
                pushout.inl_desc, ← Category.assoc, hret.retract_right]
              exact Category.id_comp f')
            (by
              change i' ≫ eIn ≫ eOut = i' ≫ 𝟙 D
              rw [Category.comp_id, ← Category.assoc, hpo.inr_desc, pushout.inr_desc])) }
      exact (MorphismProperty.monomorphisms SSet.{u}).of_retract
        (hret'.map (evalHom O a b)) (hj.1 hpoJ a b)
    · let f₁ : A₁ ⟶ C := hret.r.left ≫ f
      have hpoJ₁ : IsPushout j f₁ (pushout.inl j f₁) (pushout.inr j f₁) :=
        IsPushout.of_hasPushout _ _
      have hpoJ₂ : IsPushout j (f₁ ≫ g) (pushout.inl j (f₁ ≫ g)) (pushout.inr j (f₁ ≫ g)) :=
        IsPushout.of_hasPushout _ _
      let gJ' : pushout j f₁ ⟶ pushout j (f₁ ≫ g) :=
        pushout.desc (pushout.inl j (f₁ ≫ g)) (g ≫ pushout.inr j (f₁ ≫ g)) (by
          rw [← Category.assoc, pushout.condition])
      have hgJ' : fixedObjW O gJ' :=
        hj.2 hpoJ₁ hpoJ₂ (pushout.inl_desc _ _ _) (pushout.inr_desc _ _ _) hg
      let eIn₁ : D ⟶ pushout j f₁ :=
        hpo₁.desc (hret.i.right ≫ pushout.inl j f₁) (pushout.inr j f₁) (by
          rw [← Category.assoc, hiw, Category.assoc hret.i.left,
            pushout.condition, ← Category.assoc]
          have h1 : hret.i.left ≫ f₁ = f := by
            dsimp only [f₁]
            rw [← Category.assoc, hret.retract_left]
            exact Category.id_comp f
          rw [h1])
      let eOut₁ : pushout j f₁ ⟶ D :=
        pushout.desc (hret.r.right ≫ f') i' (by
          rw [← Category.assoc, hrw, Category.assoc, hpo₁.w, Category.assoc])
      let eIn₂ : D' ⟶ pushout j (f₁ ≫ g) :=
        hpo₂.desc (hret.i.right ≫ pushout.inl j (f₁ ≫ g)) (pushout.inr j (f₁ ≫ g)) (by
          rw [← Category.assoc, hiw, Category.assoc hret.i.left,
            pushout.condition, ← Category.assoc]
          have h1 : hret.i.left ≫ (f₁ ≫ g) = f ≫ g := by
            dsimp only [f₁]
            rw [← Category.assoc, ← Category.assoc, hret.retract_left]
            exact congrArg (· ≫ g) (Category.id_comp f)
          rw [h1])
      let eOut₂ : pushout j (f₁ ≫ g) ⟶ D' :=
        pushout.desc (hret.r.right ≫ f'') i'' (by
          rw [← Category.assoc, hrw, Category.assoc hret.r.left, hpo₂.w,
            Category.assoc, Category.assoc]
          dsimp only [f₁]; rw [Category.assoc])
      have hretD : RetractArrow g' gJ' :=
        { i :=
            { left := eIn₁
              right := eIn₂
              w := hpo₁.hom_ext
                (by
                  change f' ≫ eIn₁ ≫ gJ' = f' ≫ g' ≫ eIn₂
                  dsimp only [eIn₁, eIn₂, gJ']
                  rw [← Category.assoc, hpo₁.inl_desc, Category.assoc hret.i.right,
                    pushout.inl_desc, ← Category.assoc f', hg₁, hpo₂.inl_desc])
                (by
                  change i' ≫ eIn₁ ≫ gJ' = i' ≫ g' ≫ eIn₂
                  dsimp only [eIn₁, eIn₂, gJ']
                  rw [← Category.assoc, hpo₁.inr_desc, pushout.inr_desc,
                    ← Category.assoc i', hg₂, Category.assoc g, hpo₂.inr_desc]) }
          r :=
            { left := eOut₁
              right := eOut₂
              w := pushout.hom_ext
                (by
                  change pushout.inl j f₁ ≫ eOut₁ ≫ g' = pushout.inl j f₁ ≫ gJ' ≫ eOut₂
                  dsimp only [eOut₁, eOut₂, gJ']
                  rw [← Category.assoc, pushout.inl_desc, ← Category.assoc, pushout.inl_desc,
                    pushout.inl_desc, Category.assoc, hg₁])
                (by
                  change pushout.inr j f₁ ≫ eOut₁ ≫ g' = pushout.inr j f₁ ≫ gJ' ≫ eOut₂
                  dsimp only [eOut₁, eOut₂, gJ']
                  rw [← Category.assoc, pushout.inr_desc, ← Category.assoc, pushout.inr_desc,
                    Category.assoc, pushout.inr_desc, hg₂]) }
          retract := CommaMorphism.ext
            (hpo₁.hom_ext
              (by
                change f' ≫ eIn₁ ≫ eOut₁ = f' ≫ 𝟙 D
                rw [Category.comp_id, ← Category.assoc, hpo₁.inl_desc, Category.assoc,
                  pushout.inl_desc, ← Category.assoc, hret.retract_right]
                exact Category.id_comp f')
              (by
                change i' ≫ eIn₁ ≫ eOut₁ = i' ≫ 𝟙 D
                rw [Category.comp_id, ← Category.assoc, hpo₁.inr_desc, pushout.inr_desc]))
            (hpo₂.hom_ext
              (by
                change f'' ≫ eIn₂ ≫ eOut₂ = f'' ≫ 𝟙 D'
                rw [Category.comp_id, ← Category.assoc, hpo₂.inl_desc, Category.assoc,
                  pushout.inl_desc, ← Category.assoc, hret.retract_right]
                exact Category.id_comp f'')
              (by
                change i'' ≫ eIn₂ ≫ eOut₂ = i'' ≫ 𝟙 D'
                rw [Category.comp_id, ← Category.assoc, hpo₂.inr_desc, pushout.inr_desc])) }
      exact (fixedObjW O).of_retract hretD hgJ'

/-- Filtered colimits commute with pushouts along a fixed morphism `h : A ⟶ C`. -/
private noncomputable abbrev pushoutDiag {K : Type u} [SmallCategory K]
    {A C : FixedObjCat O} (D : K ⥤ FixedObjCat O)
    (α : ∀ k : K, A ⟶ D.obj k) (hα : ∀ {k₁ k₂ : K} (u : k₁ ⟶ k₂), α k₁ ≫ D.map u = α k₂)
    (h : A ⟶ C) : K ⥤ FixedObjCat O where
  obj k := pushout (α k) h
  map {k₁ k₂} u := pushout.desc (D.map u ≫ pushout.inl _ _) (pushout.inr _ _)
    (by rw [← Category.assoc, hα u, pushout.condition])
  map_id _ := pushout.hom_ext (by simp) (by simp)
  map_comp _ _ := pushout.hom_ext (by simp [Category.assoc]) (by simp)

private noncomputable abbrev pushoutDiagCocone {K : Type u} [SmallCategory K]
    {A B C : FixedObjCat O} {D : K ⥤ FixedObjCat O} (cD : Cocone D)
    (α : ∀ k : K, A ⟶ D.obj k) (hα : ∀ {k₁ k₂ : K} (u : k₁ ⟶ k₂), α k₁ ≫ D.map u = α k₂)
    (αB : A ⟶ B) (hB : cD.pt = B) (hαB : ∀ k : K, α k ≫ cD.ι.app k ≫ eqToHom hB = αB)
    (h : A ⟶ C) : Cocone (pushoutDiag O D α hα h) where
  pt := pushout αB h
  ι :=
    { app k := pushout.desc (cD.ι.app k ≫ eqToHom hB ≫ pushout.inl αB h) (pushout.inr αB h)
        (by
          have h1 : α k ≫ cD.ι.app k ≫ eqToHom hB ≫ pushout.inl αB h =
              (α k ≫ cD.ι.app k ≫ eqToHom hB) ≫ pushout.inl αB h := by
            simp only [Category.assoc]
          rw [h1, hαB k, pushout.condition])
      naturality k₁ k₂ u := pushout.hom_ext
        (by
          dsimp only [pushoutDiag, Functor.const_obj_obj, Functor.const_obj_map]
          rw [Category.comp_id, pushout.inl_desc_assoc, Category.assoc, pushout.inl_desc,
            pushout.inl_desc, cD.w_assoc u])
        (by
          dsimp only [pushoutDiag, Functor.const_obj_obj, Functor.const_obj_map]
          rw [Category.comp_id, pushout.inr_desc_assoc, pushout.inr_desc, pushout.inr_desc]) }

private noncomputable def isColimit_pushoutDiag {K : Type u} [SmallCategory K] [IsFiltered K]
    {A B C : FixedObjCat O} {D : K ⥤ FixedObjCat O}
    {cD : Cocone D} (hcD : IsColimit cD)
    (α : ∀ k : K, A ⟶ D.obj k) (hα : ∀ {k₁ k₂ : K} (u : k₁ ⟶ k₂), α k₁ ≫ D.map u = α k₂)
    (αB : A ⟶ B) (hB : cD.pt = B) (hαB : ∀ k : K, α k ≫ cD.ι.app k ≫ eqToHom hB = αB)
    (h : A ⟶ C) :
    IsColimit (pushoutDiagCocone O cD α hα αB hB hαB h) := by
  let P := pushoutDiag O D α hα h
  let k₀ : K := IsFiltered.nonempty.some
  have hinr_eq (s : Cocone P) (k₁ k₂ : K) :
      pushout.inr (α k₁) h ≫ s.ι.app k₁ = pushout.inr (α k₂) h ≫ s.ι.app k₂ := by
    let k₃ : K := IsFiltered.max k₁ k₂
    let u₁ : k₁ ⟶ k₃ := IsFiltered.leftToMax k₁ k₂
    let u₂ : k₂ ⟶ k₃ := IsFiltered.rightToMax k₁ k₂
    have h1 : pushout.inr (α k₁) h ≫ s.ι.app k₁ = pushout.inr (α k₃) h ≫ s.ι.app k₃ := by
      have hw : P.map u₁ ≫ s.ι.app k₃ = s.ι.app k₁ := s.w u₁
      dsimp only [P, pushoutDiag] at hw
      rw [← hw, pushout.inr_desc_assoc]
    have h2 : pushout.inr (α k₂) h ≫ s.ι.app k₂ = pushout.inr (α k₃) h ≫ s.ι.app k₃ := by
      have hw : P.map u₂ ≫ s.ι.app k₃ = s.ι.app k₂ := s.w u₂
      dsimp only [P, pushoutDiag] at hw
      rw [← hw, pushout.inr_desc_assoc]
    exact h1.trans h2.symm
  refine IsColimit.mk
    (fun s ↦
      let cS : Cocone D :=
        { pt := s.pt
          ι :=
            { app k := pushout.inl (α k) h ≫ s.ι.app k
              naturality k₁ k₂ u := by
                have hw : P.map u ≫ s.ι.app k₂ = s.ι.app k₁ := s.w u
                dsimp only [P, pushoutDiag] at hw
                change D.map u ≫ pushout.inl (α k₂) h ≫ s.ι.app k₂ =
                  (pushout.inl (α k₁) h ≫ s.ι.app k₁) ≫ 𝟙 s.pt
                rw [← hw, pushout.inl_desc_assoc, Category.assoc]
                exact (Category.comp_id _).symm } }
      pushout.desc (eqToHom hB.symm ≫ hcD.desc cS) (pushout.inr (α k₀) h ≫ s.ι.app k₀) (by
        have h1 : αB ≫ eqToHom hB.symm ≫ hcD.desc cS =
            α k₀ ≫ pushout.inl (α k₀) h ≫ s.ι.app k₀ := by
          rw [← hαB k₀, Category.assoc, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
            Category.id_comp, hcD.fac cS k₀]
        rw [h1, pushout.condition_assoc]))
    (fun s k ↦ pushout.hom_ext
      (by
        dsimp only [pushoutDiagCocone]
        rw [pushout.inl_desc_assoc, Category.assoc, Category.assoc, pushout.inl_desc,
          eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
        exact hcD.fac _ k)
      (by
        dsimp only [pushoutDiagCocone]
        rw [pushout.inr_desc_assoc, pushout.inr_desc]
        exact hinr_eq s k₀ k))
    (fun s m hm ↦ pushout.hom_ext
      (by
        rw [pushout.inl_desc]
        change _ = (eqToIso hB).inv ≫ _
        rw [Iso.eq_inv_comp (eqToIso hB)]
        apply hcD.hom_ext
        intro k
        rw [hcD.fac]
        dsimp only [eqToIso, Iso.hom]
        have hk := congrArg (pushout.inl (α k) h ≫ ·) (hm k)
        dsimp only [pushoutDiagCocone] at hk
        rw [pushout.inl_desc_assoc] at hk
        simpa only [Category.assoc] using hk)
      (by
        rw [pushout.inr_desc]
        have hk := congrArg (pushout.inr (α k₀) h ≫ ·) (hm k₀)
        dsimp only [pushoutDiagCocone] at hk
        rwa [pushout.inr_desc_assoc] at hk))

private lemma isPushout_pushoutDiag_step {J : Type u} [LinearOrder J] [OrderBot J]
    {F : J ⥤ FixedObjCat O} {C : FixedObjCat O} (h : F.obj ⊥ ⟶ C) {j₁ j₂ : J} (φ : j₁ ⟶ j₂) :
    let α (j : J) : F.obj ⊥ ⟶ F.obj j := F.map (homOfLE bot_le : ⊥ ⟶ j)
    let hα {k₁ k₂ : J} (u : k₁ ⟶ k₂) : α k₁ ≫ F.map u = α k₂ := by
      dsimp only [α]; rw [← F.map_comp]; rfl
    IsPushout (F.map φ) (pushout.inl (α j₁) h)
      (pushout.inl (α j₂) h) ((pushoutDiag O F α hα h).map φ) := by
  intro α hα
  have hpo₁ : IsPushout (α j₁) h (pushout.inl (α j₁) h) (pushout.inr (α j₁) h) :=
    IsPushout.of_hasPushout _ _
  have hpo₂ : IsPushout (α j₁ ≫ F.map φ) h (pushout.inl (α j₂) h)
      (pushout.inr (α j₁) h ≫ (pushoutDiag O F α hα h).map φ) := by
    have hEq : α j₁ ≫ F.map φ = α j₂ := hα φ
    have hinr : pushout.inr (α j₁) h ≫ (pushoutDiag O F α hα h).map φ = pushout.inr (α j₂) h :=
      pushout.inr_desc _ _ _
    dsimp only [pushoutDiag] at hinr ⊢
    rw [hEq, hinr]; exact IsPushout.of_hasPushout _ _
  have hcomm : F.map φ ≫ pushout.inl (α j₂) h =
      pushout.inl (α j₁) h ≫ (pushoutDiag O F α hα h).map φ :=
    (pushout.inl_desc _ _ _).symm
  exact IsPushout.of_left hpo₂ hcomm hpo₁

private lemma isStableUnderTransfiniteComposition_gluingProp :
    (FixedObjGluingProp O).IsStableUnderTransfiniteComposition.{u} := by
  refine ⟨fun J _ _ _ _ ↦ ⟨fun {A B} i hi ↦ ?_⟩⟩
  rcases hi with ⟨c⟩
  have : Nonempty J := ⟨⊥⟩
  have : IsFiltered J := inferInstance
  let α (j : J) : c.F.obj ⊥ ⟶ c.F.obj j := c.F.map (homOfLE bot_le : ⊥ ⟶ j)
  have hα {k₁ k₂ : J} (u : k₁ ⟶ k₂) : α k₁ ≫ c.F.map u = α k₂ := by
    dsimp only [α]; rw [← c.F.map_comp]; rfl
  have hpush_chain (C : FixedObjCat O) (f : A ⟶ C) :
      let h : c.F.obj ⊥ ⟶ C := c.isoBot.hom ≫ f
      let Y := pushoutDiag O c.F α hα h
      ∀ ⦃j₁ j₂ : J⦄ (φ : j₁ ⟶ j₂), ∀ a b : O, Mono ((Y.map φ).map a b) := by
    intro h Y
    have hstep (j : J) (hj : ¬ IsMax j) : ∀ a b : O,
        Mono ((Y.map (homOfLE (Order.le_succ j))).map a b) :=
      (c.map_mem j hj).1 (isPushout_pushoutDiag_step O h (homOfLE (Order.le_succ j)))
    have hmono_le : ∀ j₂ : J, ∀ ⦃j₁ : J⦄ (φ : j₁ ⟶ j₂), ∀ a b : O, Mono ((Y.map φ).map a b) := by
      intro j₂
      induction j₂ using WellFoundedLT.induction with
      | ind j₂ ih =>
      intro j₁ φ a b
      by_cases heq : j₁ = j₂
      · subst heq
        have : φ = 𝟙 j₁ := Subsingleton.elim _ _
        rw [this, Y.map_id]
        exact inferInstanceAs (Mono (𝟙 ((Y.obj j₁).Hom a b)))
      · have hlt_12 : j₁ < j₂ := lt_of_le_of_ne (leOfHom φ) heq
        have hbot : j₂ ≠ ⊥ := fun h0 ↦ not_lt_bot (h0 ▸ hlt_12)
        by_cases hlim : Order.IsSuccLimit j₂
        · have : Nonempty (Set.Iio j₂) := ⟨⟨⊥, bot_lt_iff_ne_bot.2 hbot⟩⟩
          have : IsFiltered (Set.Iio j₂) := inferInstance
          let hcF := (c.isWellOrderContinuous.nonempty_isColimit j₂ hlim).some
          let hαIio : ∀ k : Set.Iio j₂, α k.1 ≫
              ((Set.principalSegIio j₂).cocone c.F).ι.app k ≫ eqToHom rfl = α j₂ :=
            fun k ↦ by dsimp [α]; rw [Category.comp_id, ← c.F.map_comp]; rfl
          have hcY := isColimit_pushoutDiag O hcF (fun k : Set.Iio j₂ ↦ α k.1)
            (fun u ↦ hα ((Set.principalSegIio j₂).monotone.functor.map u)) (α j₂) rfl hαIio h
          have hcYp := isColimitOfPreserves (evalHom O a b) hcY
          have hmono_sub : ∀ ⦃k₁ k₂ : Set.Iio j₂⦄ (u : k₁ ⟶ k₂),
              Mono ((((Set.principalSegIio j₂).monotone.functor ⋙ Y) ⋙ evalHom O a b).map u) :=
            fun k₁ k₂ u ↦ ih k₂.1 k₂.2 ((Set.principalSegIio j₂).monotone.functor.map u) a b
          have hι_mono := SSet.modelCategoryQuillen.mono_ι_of_filtered_mono hcYp hmono_sub
            ⟨j₁, hlt_12⟩
          have hι_eq : (((evalHom O a b).mapCocone
              (pushoutDiagCocone O ((Set.principalSegIio j₂).cocone c.F)
                (fun k : Set.Iio j₂ ↦ α k.1)
                (fun u ↦ hα ((Set.principalSegIio j₂).monotone.functor.map u))
                (α j₂) rfl hαIio h)).ι.app ⟨j₁, hlt_12⟩) = (Y.map φ).map a b := by
            have h1 : (pushoutDiagCocone O ((Set.principalSegIio j₂).cocone c.F)
                (fun k : Set.Iio j₂ ↦ α k.1)
                (fun u ↦ hα ((Set.principalSegIio j₂).monotone.functor.map u))
                (α j₂) rfl hαIio h).ι.app ⟨j₁, hlt_12⟩ = Y.map φ :=
              pushout.hom_ext
                (by
                  dsimp only [pushoutDiagCocone, Y, pushoutDiag]
                  rw [pushout.inl_desc, pushout.inl_desc, eqToHom_refl, Category.id_comp]; rfl)
                (by
                  dsimp only [pushoutDiagCocone, Y, pushoutDiag]
                  rw [pushout.inr_desc, pushout.inr_desc])
            exact congrArg (fun ψ : Y.obj j₁ ⟶ Y.obj j₂ ↦ ψ.map a b) h1
          exact hι_eq ▸ hι_mono
        · have hpre : ¬ Order.IsSuccPrelimit j₂ := fun hp ↦
            hlim ⟨fun hmin ↦ hbot (le_antisymm (hmin bot_le) bot_le), hp⟩
          rw [Order.not_isSuccPrelimit_iff] at hpre
          obtain ⟨k, hkj⟩ := hpre
          have hlt : k < j₂ := hkj.lt
          have hk_eq : Order.succ k = j₂ := hkj.succ_eq
          have hk_nmax : ¬ IsMax k := not_isMax_of_lt hlt
          have h1k : j₁ ≤ k := Order.le_of_lt_succ (hk_eq.symm ▸ hlt_12)
          have hfac : Y.map φ = Y.map (homOfLE h1k) ≫ Y.map (homOfLE (le_of_lt hlt)) := by
            rw [← Y.map_comp]; rfl
          have hstep_eq : Y.map (homOfLE (le_of_lt hlt)) =
              Y.map (homOfLE (Order.le_succ k)) ≫ eqToHom (congrArg Y.obj hk_eq) := by
            subst hk_eq; simp
          have : Mono ((Y.map (homOfLE h1k)).map a b) := ih k hlt (homOfLE h1k) a b
          have : Mono ((Y.map (homOfLE (Order.le_succ k))).map a b) := hstep k hk_nmax a b
          have : IsIso ((eqToHom (congrArg Y.obj hk_eq)).map a b) :=
            ((evalHom O a b).mapIso (eqToIso (congrArg Y.obj hk_eq))).isIso_hom
          have hmap : (Y.map φ).map a b = (Y.map (homOfLE h1k)).map a b ≫
              (Y.map (homOfLE (Order.le_succ k))).map a b ≫
              (eqToHom (congrArg Y.obj hk_eq)).map a b := by
            rw [hfac, hstep_eq]; rfl
          rw [hmap]
          infer_instance
    intro j₁ j₂ φ a b
    exact hmono_le j₂ φ a b
  have hiso_inr_bot : ∀ {C : FixedObjCat O} (h : c.F.obj ⊥ ⟶ C),
      IsIso (pushout.inr (α ⊥) h) := fun {C} h ↦ by
    have hα0 : α ⊥ = 𝟙 (c.F.obj ⊥) := c.F.map_id ⊥
    refine ⟨pushout.desc h (𝟙 C) (by rw [hα0, Category.id_comp, Category.comp_id]),
      pushout.inr_desc _ _ _, pushout.hom_ext ?_ ?_⟩
    · rw [pushout.inl_desc_assoc, Category.comp_id, ← pushout.condition, hα0, Category.id_comp]
    · rw [pushout.inr_desc_assoc, Category.id_comp, Category.comp_id]
  have hα_top : ∀ k : J, α k ≫ c.incl.app k ≫ eqToHom rfl = c.incl.app ⊥ := fun k ↦ by
    dsimp only [α]
    have hnat := c.incl.naturality (homOfLE bot_le : ⊥ ⟶ k)
    dsimp only [Functor.const_obj_obj, Functor.const_obj_map] at hnat
    rw [Category.comp_id] at hnat
    rw [eqToHom_refl, Category.comp_id]
    exact hnat
  refine ⟨fun {C D f f' i'} hpo a b ↦ ?_,
    fun {C D C' D' f f' i' g f'' i'' g'} hpo₁ hpo₂ hg₁ hg₂ hg a b ↦ ?_⟩
  · let h : c.F.obj ⊥ ⟶ C := c.isoBot.hom ≫ f
    let Y := pushoutDiag O c.F α hα h
    let cTop : Cocone Y := pushoutDiagCocone O (Cocone.mk B c.incl) α hα (c.incl.app ⊥) rfl
      hα_top h
    have hcTop : IsColimit cTop := isColimit_pushoutDiag O c.isColimit α hα (c.incl.app ⊥) rfl
      hα_top h
    have hcTop' : IsColimit ((evalHom O a b).mapCocone cTop) :=
      isColimitOfPreserves (evalHom O a b) hcTop
    have hmono0 : Mono (((evalHom O a b).mapCocone cTop).ι.app ⊥) :=
      SSet.modelCategoryQuillen.mono_ι_of_filtered_mono hcTop'
        (fun _ _ u ↦ hpush_chain C f u a b) ⊥
    have hpoBot : IsPushout i f (pushout.inl (c.incl.app ⊥) h) (pushout.inr (c.incl.app ⊥) h) := by
      have hpo0 : IsPushout (c.incl.app ⊥) h (pushout.inl (c.incl.app ⊥) h)
          (pushout.inr (c.incl.app ⊥) h) := IsPushout.of_hasPushout _ _
      exact IsPushout.of_iso hpo0 c.isoBot (Iso.refl B) (Iso.refl C) (Iso.refl _)
        ((Category.comp_id (c.incl.app ⊥)).trans ((Iso.inv_comp_eq c.isoBot).1 c.fac))
        (by simp [h]) (by simp) (by simp)
    let e : pushout (c.incl.app ⊥) h ≅ D := hpoBot.isoIsPushout _ _ hpo
    have : IsIso (pushout.inr (α ⊥) h) := hiso_inr_bot h
    have : IsIso ((pushout.inr (α ⊥) h).map a b) :=
      ((evalHom O a b).mapIso (asIso (pushout.inr (α ⊥) h))).isIso_hom
    have : IsIso (e.hom.map a b) := ((evalHom O a b).mapIso e).isIso_hom
    have hfac : (pushout.inr (α ⊥) h).map a b ≫
        (((evalHom O a b).mapCocone cTop).ι.app ⊥) ≫ e.hom.map a b = i'.map a b := by
      have h1 : pushout.inr (α ⊥) h ≫ cTop.ι.app ⊥ ≫ e.hom = i' := by
        dsimp only [cTop, pushoutDiagCocone]
        rw [pushout.inr_desc_assoc]
        exact hpoBot.inr_isoIsPushout_hom _ _ hpo
      exact congrArg (fun φ : C ⟶ D ↦ φ.map a b) h1
    rw [← hfac]
    infer_instance
  · let h : c.F.obj ⊥ ⟶ C := c.isoBot.hom ≫ f
    let h' : c.F.obj ⊥ ⟶ C' := c.isoBot.hom ≫ (f ≫ g)
    have hh' : h ≫ g = h' := by simp [h, h', Category.assoc]
    let Y := pushoutDiag O c.F α hα h
    let Y' := pushoutDiag O c.F α hα h'
    let γ : Y ⟶ Y' :=
      { app j := pushout.desc (pushout.inl (α j) h') (g ≫ pushout.inr (α j) h') (by
          rw [pushout.condition, ← Category.assoc, hh'])
        naturality j₁ j₂ φ := pushout.hom_ext
          (by simp [Y, Y', pushoutDiag])
          (by simp [Y, Y', pushoutDiag]) }
    have hγ_weq : ∀ j : J, fixedObjW O (γ.app j) := by
      intro j
      induction j using WellFoundedLT.induction with
      | ind j ih =>
      by_cases hbot : j = ⊥
      · subst hbot
        have : IsIso (pushout.inr (α ⊥) h) := hiso_inr_bot h
        have : IsIso (pushout.inr (α ⊥) h') := hiso_inr_bot h'
        intro p q
        have hsq : (pushout.inr (α ⊥) h).map p q ≫ (γ.app ⊥).map p q =
            g.map p q ≫ (pushout.inr (α ⊥) h').map p q :=
          congrArg (fun φ : C ⟶ Y'.obj ⊥ ↦ φ.map p q) (pushout.inr_desc _ _ _)
        have : IsIso ((pushout.inr (α ⊥) h).map p q) :=
          ((evalHom O p q).mapIso (asIso (pushout.inr (α ⊥) h))).isIso_hom
        have : IsIso ((pushout.inr (α ⊥) h').map p q) :=
          ((evalHom O p q).mapIso (asIso (pushout.inr (α ⊥) h'))).isIso_hom
        have : WeakEquivalence (g.map p q) := hg p q
        have hfac : (γ.app ⊥).map p q = inv ((pushout.inr (α ⊥) h).map p q) ≫
            g.map p q ≫ (pushout.inr (α ⊥) h').map p q := by
          rw [← hsq, IsIso.inv_hom_id_assoc]
        rw [hfac]
        infer_instance
      · by_cases hlim : Order.IsSuccLimit j
        · have : Nonempty (Set.Iio j) := ⟨⟨⊥, bot_lt_iff_ne_bot.2 hbot⟩⟩
          have : IsFiltered (Set.Iio j) := inferInstance
          let hcF := (c.isWellOrderContinuous.nonempty_isColimit j hlim).some
          let hαIio : ∀ k : Set.Iio j, α k.1 ≫
              ((Set.principalSegIio j).cocone c.F).ι.app k ≫ eqToHom rfl = α j :=
            fun k ↦ by dsimp [α]; rw [Category.comp_id, ← c.F.map_comp]; rfl
          let cY := pushoutDiagCocone O ((Set.principalSegIio j).cocone c.F)
            (fun k : Set.Iio j ↦ α k.1)
            (fun u ↦ hα ((Set.principalSegIio j).monotone.functor.map u)) (α j) rfl hαIio h
          let cY' := pushoutDiagCocone O ((Set.principalSegIio j).cocone c.F)
            (fun k : Set.Iio j ↦ α k.1)
            (fun u ↦ hα ((Set.principalSegIio j).monotone.functor.map u)) (α j) rfl hαIio h'
          have hcY : IsColimit cY := isColimit_pushoutDiag O hcF (fun k : Set.Iio j ↦ α k.1)
            (fun u ↦ hα ((Set.principalSegIio j).monotone.functor.map u)) (α j) rfl hαIio h
          have hcY' : IsColimit cY' := isColimit_pushoutDiag O hcF (fun k : Set.Iio j ↦ α k.1)
            (fun u ↦ hα ((Set.principalSegIio j).monotone.functor.map u)) (α j) rfl hαIio h'
          intro p q
          have hcYp := isColimitOfPreserves (evalHom O p q) hcY
          have hcY'p := isColimitOfPreserves (evalHom O p q) hcY'
          let γIio : ((Set.principalSegIio j).monotone.functor ⋙ Y) ⋙ evalHom O p q ⟶
              ((Set.principalSegIio j).monotone.functor ⋙ Y') ⋙ evalHom O p q :=
            Functor.whiskerRight (Functor.whiskerLeft (Set.principalSegIio j).monotone.functor γ)
              (evalHom O p q)
          exact SSet.modelCategoryQuillen.weakEquivalence_colimit_map_of_mono hcYp hcY'p
            (fun _ _ u ↦ hpush_chain C f ((Set.principalSegIio j).monotone.functor.map u) p q)
            (fun _ _ u ↦ hpush_chain C' (f ≫ g)
              ((Set.principalSegIio j).monotone.functor.map u) p q)
            γIio (fun k ↦ ih k.1 k.2 p q) ((γ.app j).map p q)
            (fun k ↦ by
              have hcomm : cY.ι.app k ≫ γ.app j = γ.app k.1 ≫ cY'.ι.app k :=
                pushout.hom_ext
                  (by
                    dsimp only [cY, cY', pushoutDiagCocone, γ]
                    rw [pushout.inl_desc_assoc, Category.assoc, Category.assoc,
                      pushout.inl_desc, pushout.inl_desc_assoc, pushout.inl_desc])
                  (by
                    dsimp only [cY, cY', pushoutDiagCocone, γ]
                    rw [pushout.inr_desc_assoc, pushout.inr_desc,
                      pushout.inr_desc_assoc, Category.assoc, pushout.inr_desc])
              exact congrArg (fun φ : Y.obj k.1 ⟶ Y'.obj j ↦ φ.map p q) hcomm)
        · have hpre : ¬ Order.IsSuccPrelimit j := fun hp ↦
            hlim ⟨fun hmin ↦ hbot (le_antisymm (hmin bot_le) bot_le), hp⟩
          rw [Order.not_isSuccPrelimit_iff] at hpre
          obtain ⟨k, hkj⟩ := hpre
          have hlt : k < j := hkj.lt
          have hk_eq : Order.succ k = j := hkj.succ_eq
          subst hk_eq
          have hk_nmax : ¬ IsMax k := not_isMax_of_lt hlt
          have hstep1 := isPushout_pushoutDiag_step O h (homOfLE (Order.le_succ k))
          have hstep2 := isPushout_pushoutDiag_step O h' (homOfLE (Order.le_succ k))
          have hsq_inl : pushout.inl (α k) h ≫ γ.app k = pushout.inl (α k) h' :=
            pushout.inl_desc _ _ _
          have hstep2' : IsPushout (c.F.map (homOfLE (Order.le_succ k)))
              (pushout.inl (α k) h ≫ γ.app k) (pushout.inl (α (Order.succ k)) h')
              (Y'.map (homOfLE (Order.le_succ k))) :=
            hsq_inl.symm ▸ hstep2
          exact (c.map_mem k hk_nmax).2 hstep1 hstep2' (pushout.inl_desc _ _ _)
            (γ.naturality (homOfLE (Order.le_succ k))) (ih k hlt)
    let cTop : Cocone Y := pushoutDiagCocone O (Cocone.mk B c.incl) α hα (c.incl.app ⊥) rfl
      hα_top h
    let cTop' : Cocone Y' := pushoutDiagCocone O (Cocone.mk B c.incl) α hα (c.incl.app ⊥) rfl
      hα_top h'
    have hcTop : IsColimit cTop := isColimit_pushoutDiag O c.isColimit α hα (c.incl.app ⊥) rfl
      hα_top h
    have hcTop' : IsColimit cTop' := isColimit_pushoutDiag O c.isColimit α hα (c.incl.app ⊥) rfl
      hα_top h'
    let gTop : pushout (c.incl.app ⊥) h ⟶ pushout (c.incl.app ⊥) h' :=
      pushout.desc (pushout.inl _ _) (g ≫ pushout.inr _ _) (by
        rw [pushout.condition, ← Category.assoc, hh'])
    have hgTop : WeakEquivalence (gTop.map a b) :=
      SSet.modelCategoryQuillen.weakEquivalence_colimit_map_of_mono
        (isColimitOfPreserves (evalHom O a b) hcTop)
        (isColimitOfPreserves (evalHom O a b) hcTop')
        (fun _ _ u ↦ hpush_chain C f u a b) (fun _ _ u ↦ hpush_chain C' (f ≫ g) u a b)
        (Functor.whiskerRight γ (evalHom O a b)) (fun j ↦ hγ_weq j a b) (gTop.map a b)
        (fun j ↦ by
          have hcomm : cTop.ι.app j ≫ gTop = γ.app j ≫ cTop'.ι.app j :=
            pushout.hom_ext
              (by
                dsimp only [cTop, cTop', pushoutDiagCocone, γ, gTop]
                rw [pushout.inl_desc_assoc, Category.assoc, Category.assoc,
                  pushout.inl_desc, pushout.inl_desc_assoc, pushout.inl_desc])
              (by
                dsimp only [cTop, cTop', pushoutDiagCocone, γ, gTop]
                rw [pushout.inr_desc_assoc, pushout.inr_desc,
                  pushout.inr_desc_assoc, Category.assoc, pushout.inr_desc])
          exact congrArg (fun φ : Y.obj j ⟶ pushout (c.incl.app ⊥) h' ↦ φ.map a b) hcomm)
    have hpoBot₁ : IsPushout i f (pushout.inl (c.incl.app ⊥) h)
        (pushout.inr (c.incl.app ⊥) h) :=
      IsPushout.of_iso (IsPushout.of_hasPushout _ _) c.isoBot (Iso.refl B) (Iso.refl C)
        (Iso.refl _)
        ((Category.comp_id (c.incl.app ⊥)).trans ((Iso.inv_comp_eq c.isoBot).1 c.fac))
        (by simp [h]) (by simp) (by simp)
    have hpoBot₂ : IsPushout i (f ≫ g) (pushout.inl (c.incl.app ⊥) h')
        (pushout.inr (c.incl.app ⊥) h') :=
      IsPushout.of_iso (IsPushout.of_hasPushout _ _) c.isoBot (Iso.refl B) (Iso.refl C')
        (Iso.refl _)
        ((Category.comp_id (c.incl.app ⊥)).trans ((Iso.inv_comp_eq c.isoBot).1 c.fac))
        (by simp [h']) (by simp) (by simp)
    let e₁ : pushout (c.incl.app ⊥) h ≅ D := hpoBot₁.isoIsPushout _ _ hpo₁
    let e₂ : pushout (c.incl.app ⊥) h' ≅ D' := hpoBot₂.isoIsPushout _ _ hpo₂
    have hsq : e₁.hom ≫ g' = gTop ≫ e₂.hom :=
      hpoBot₁.hom_ext
        (by
          rw [← Category.assoc, hpoBot₁.inl_isoIsPushout_hom, hg₁, ← Category.assoc]
          dsimp only [gTop]; rw [pushout.inl_desc, hpoBot₂.inl_isoIsPushout_hom])
        (by
          rw [← Category.assoc, hpoBot₁.inr_isoIsPushout_hom, hg₂, ← Category.assoc]
          dsimp only [gTop]; rw [pushout.inr_desc, Category.assoc, hpoBot₂.inr_isoIsPushout_hom])
    have : IsIso (e₁.inv.map a b) := ((evalHom O a b).mapIso e₁).isIso_inv
    have : IsIso (e₂.hom.map a b) := ((evalHom O a b).mapIso e₂).isIso_hom
    have hfac : g'.map a b = e₁.inv.map a b ≫ gTop.map a b ≫ e₂.hom.map a b := by
      have : g' = e₁.inv ≫ gTop ≫ e₂.hom := by rw [← hsq, Iso.inv_hom_id_assoc]
      exact congrArg (fun φ : D ⟶ D' ↦ φ.map a b) this
    rw [hfac]
    infer_instance

/-- Every cofibration in `FixedObjCat O` satisfies the pushout gluing property. -/
theorem llp_rlp_fixedObjI_le_gluingProp {A B : FixedObjCat O} {i : A ⟶ B}
    (hi : (fixedObjI O).rlp.llp i) :
    ∀ {C D C' D' : FixedObjCat O}
      {f : A ⟶ C} {f' : B ⟶ D} {i' : C ⟶ D}
      {g : C ⟶ C'} {f'' : B ⟶ D'} {i'' : C' ⟶ D'} {g' : D ⟶ D'},
      IsPushout i f f' i' → IsPushout i (f ≫ g) f'' i'' →
      f' ≫ g' = f'' → i' ≫ g' = g ≫ i'' →
      fixedObjW O g → fixedObjW O g' := by
  have : (FixedObjGluingProp O).IsStableUnderCobaseChange :=
    isStableUnderCobaseChange_gluingProp O
  have : (FixedObjGluingProp O).IsStableUnderRetracts :=
    isStableUnderRetracts_gluingProp O
  have : (FixedObjGluingProp O).IsStableUnderTransfiniteComposition.{u} :=
    isStableUnderTransfiniteComposition_gluingProp O
  have hPush : (fixedObjI O).pushouts ≤ FixedObjGluingProp O :=
    (MorphismProperty.pushouts_monotone (fixedObjI_le_gluingProp O)).trans
      (FixedObjGluingProp O).pushouts_le
  have hCopPush : (fixedObjI O).coproducts.pushouts ≤ FixedObjGluingProp O :=
    (MorphismProperty.pushouts_coproducts_le_transfiniteCompositions_pushouts
      (fixedObjI O)).trans ((MorphismProperty.transfiniteCompositions_monotone hPush).trans
        (FixedObjGluingProp O).transfiniteCompositions_le)
  have hTC : (fixedObjI O).coproducts.pushouts.transfiniteCompositions ≤ FixedObjGluingProp O :=
    (MorphismProperty.transfiniteCompositions_monotone hCopPush).trans
      (FixedObjGluingProp O).transfiniteCompositions_le
  rw [MorphismProperty.llp_rlp_of_hasSmallObjectArgument.{u} (fixedObjI O)] at hi
  intro C D C' D' f f' i' g f'' i'' g' hpo₁ hpo₂ hg₁ hg₂ hg
  exact (((MorphismProperty.retracts_monotone hTC).trans
    (FixedObjGluingProp O).retracts_le) _ hi).2 hpo₁ hpo₂ hg₁ hg₂ hg

/-- The fixed-object model structure `fixedObjModelCategory O` on `FixedObjCat O` is **left
proper**: pushouts of local Kan weak equivalences along fixed-object cofibrations are local Kan
weak equivalences. -/
theorem isLeftProper_fixedObjModelCategory :
    @IsLeftProper (FixedObjCat O) _ (fixedObjModelCategory O) := by
  let _ : ModelCategory (FixedObjCat O) := fixedObjModelCategory O
  refine { weakEquivalence_of_isPushout := fun {A B C D} i f f' i' hi hf hpo ↦ ?_ }
  rw [weakEquivalence_iff, fixedObjModelCategory_weakEquivalences] at hf ⊢
  rw [cofibration_iff, fixedObjModelCategory_cofibrations] at hi
  have hpo₁ : IsPushout i (𝟙 A) (𝟙 B) i := IsPushout.of_id_snd
  have hpo₂ : IsPushout i (𝟙 A ≫ f) f' i' := by simpa only [Category.id_comp] using hpo
  exact llp_rlp_fixedObjI_le_gluingProp O hi hpo₁ hpo₂ (Category.id_comp f') hpo.w hf

end LeftProper

/-! ### 4. Cofibrant/Fibrant Replacements and Change-of-Objects Quillen Adjunction -/

section ReplacementsAndChangeObj

/-- Every object `C : FixedObjCat O` admits a fixed-object cofibrant replacement `Q ⟶ C` in
`(fixedObjI O).rlp` with `discrete O ⟶ Q` in `(fixedObjI O).rlp.llp`. -/
theorem exists_fixedObj_cofibrantReplacement {O : Type u} (C : FixedObjCat O) :
    ∃ (Q : FixedObjCat O) (i : discrete O ⟶ Q) (q : Q ⟶ C),
      (fixedObjI O).rlp.llp i ∧ (fixedObjI O).rlp q ∧ fixedObjW O q := by
  have hWFS : (fixedObjI O).rlp.llp.IsWeakFactorizationSystem (fixedObjI O).rlp :=
    isWeakFactorizationSystem_llp_rlp_of_hasSmallObjectArgument.{u} (fixedObjI O)
  have fac := MorphismProperty.factorizationData (fixedObjI O).rlp.llp (fixedObjI O).rlp
    ((isInitialDiscrete O).to C)
  exact ⟨fac.Z, fac.i, fac.p, fac.hi, fac.hp, rlp_fixedObjI_le_fixedObjW O _ fac.hp⟩

/-- Every object `C : FixedObjCat O` admits a fixed-object fibrant replacement `η : C ⟶ R` in
`(fixedObjJ O).rlp.llp` (hence in `fixedObjW O` and local monomorphism) such that `R` is locally
Kan (`SimplicialCategory.IsLocallyKan ((toEnrichedCat O).obj R)`). -/
theorem exists_fixedObj_fibrantReplacement {O : Type u} (C : FixedObjCat O) :
    ∃ (R : FixedObjCat O) (η : C ⟶ R),
      (fixedObjJ O).rlp.llp η ∧ fixedObjW O η ∧
      SimplicialCategory.IsLocallyKan ((toEnrichedCat O).obj R) := by
  let _ : ModelCategory (FixedObjCat O) := fixedObjModelCategory O
  let T : FixedObjCat O :=
    ofDegCat (fun _ _ _ ↦ PUnit.{u + 1}) (fun _ _ ↦ PUnit.unit)
      (fun _ _ _ _ _ _ ↦ PUnit.unit) (fun _ _ _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl)
      (fun _ _ _ _ _ _ _ _ ↦ rfl) (fun _ _ _ _ ↦ PUnit.unit) (fun _ _ _ _ ↦ rfl)
      (fun _ _ _ _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ _ _ _ _ ↦ rfl)
  let toT : C ⟶ T :=
    { map _ _ := { app _ := ↾fun _ ↦ PUnit.unit, naturality _ _ _ := by ext _; rfl }
      map_id _ := by ext _ _; rfl
      map_comp _ _ _ := by ext _ _; rfl }
  have hWFS : (fixedObjJ O).rlp.llp.IsWeakFactorizationSystem (fixedObjJ O).rlp :=
    isWeakFactorizationSystem_llp_rlp_of_hasSmallObjectArgument.{u} (fixedObjJ O)
  have fac := MorphismProperty.factorizationData (fixedObjJ O).rlp.llp (fixedObjJ O).rlp toT
  refine ⟨fac.Z, fac.i, fac.hi, llp_rlp_fixedObjJ_le_fixedObjW O _ fac.hi, ⟨fun x y ↦ ?_⟩⟩
  have hkan : SSet.modelCategoryQuillen.J.rlp (fac.p.map x y) :=
    (mem_rlp_fixedObjJ_iff O fac.p).1 fac.hp x y
  change SSet.KanComplex (fac.Z.Hom x y)
  have hterm : IsFibrant (fac.Z.Hom x y) := by
    rw [isFibrant_iff, fibration_iff]
    let eT0 : T.Hom x y ≅ Δ[0] :=
      { hom := SSet.stdSimplex.isTerminalObj₀.from _
        inv := { app _ := ↾fun _ ↦ PUnit.unit, naturality _ _ _ := by ext _; rfl }
        hom_inv_id := by ext _ _; rfl
        inv_hom_id := SSet.stdSimplex.isTerminalObj₀.hom_ext _ _ }
    let eT : ⊤_ SSet.{u} ≅ T.Hom x y :=
      (terminalIsTerminal.uniqueUpToIso SSet.stdSimplex.isTerminalObj₀) ≪≫ eT0.symm
    have hArr : Arrow.mk (terminal.from (fac.Z.Hom x y)) ≅ Arrow.mk (fac.p.map x y) :=
      Arrow.isoMk (Iso.refl _) eT (by ext _ _; rfl)
    exact ((fibrations SSet.{u}).arrow_mk_iso_iff hArr).2 hkan
  exact hterm

/-- `changeObjRight g` preserves `(fixedObjI _).rlp` (local Kan trivial fibrations). -/
lemma changeObjRight_rlp_fixedObjI {O₁ O₂ : Type u} (g : O₁ → O₂)
    {C D : FixedObjCat O₂} {p : C ⟶ D} (hp : (fixedObjI O₂).rlp p) :
    (fixedObjI O₁).rlp ((changeObjRight g).map p) := by
  rw [mem_rlp_fixedObjI_iff] at hp ⊢
  intro x y
  exact hp (g x) (g y)

/-- `changeObjRight g` preserves `(fixedObjJ _).rlp` (local Kan fibrations). -/
lemma changeObjRight_rlp_fixedObjJ {O₁ O₂ : Type u} (g : O₁ → O₂)
    {C D : FixedObjCat O₂} {p : C ⟶ D} (hp : (fixedObjJ O₂).rlp p) :
    (fixedObjJ O₁).rlp ((changeObjRight g).map p) := by
  rw [mem_rlp_fixedObjJ_iff] at hp ⊢
  intro x y
  exact hp (g x) (g y)

/-- `changeObjLeft g` preserves fixed-object cofibrations `(fixedObjI _).rlp.llp`. -/
theorem changeObjLeft_cofibration {O₁ O₂ : Type u} (g : O₁ → O₂)
    {A B : FixedObjCat O₁} {i : A ⟶ B} (hi : (fixedObjI O₁).rlp.llp i) :
    (fixedObjI O₂).rlp.llp ((changeObjLeft g).map i) := by
  intro C D p hp
  exact ((changeObjAdj g).hasLiftingProperty_iff i p).2 (hi _ (changeObjRight_rlp_fixedObjI g hp))

/-- `changeObjLeft g` preserves fixed-object trivial cofibrations `(fixedObjJ _).rlp.llp`. -/
theorem changeObjLeft_trivialCofibration {O₁ O₂ : Type u} (g : O₁ → O₂)
    {A B : FixedObjCat O₁} {i : A ⟶ B} (hi : (fixedObjJ O₁).rlp.llp i) :
    (fixedObjJ O₂).rlp.llp ((changeObjLeft g).map i) := by
  intro C D p hp
  exact ((changeObjAdj g).hasLiftingProperty_iff i p).2 (hi _ (changeObjRight_rlp_fixedObjJ g hp))

end ReplacementsAndChangeObj

end CategoryTheory.EnrichedCat.FixedObjCat
