module

public import PaperLib.CategoryTheory.Triangulated.DerivedCategory.HyperLeftDerived
public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.Algebra.Homology.Embedding.RestrictionHomology
public import Mathlib.AlgebraicTopology.ModelCategory.Transport
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
public import TauCeti.Algebra.Homology.ModelCategory.MonoQuasiIso

import Mathlib.Algebra.Category.Grp.EpiMono
import Mathlib.Algebra.Category.Grp.Zero
import Mathlib.CategoryTheory.Abelian.CommSq
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.ColimCoyoneda
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.Monomorphisms
import TauCeti.Algebra.Homology.Embedding.ExtendSubobject
import TauCeti.Algebra.Homology.HomologicalComplex.QuasiIso
import TauCeti.Algebra.Homology.HomotopyCofiber
import TauCeti.CategoryTheory.Generator.Abelian
import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Kernel

/-!
# The Unbounded Injective Model Structure on Cochain and Chain Complexes

Let `C` be a Grothendieck abelian category (`IsGrothendieckAbelian.{w} C`). This module constructs
the cofibrantly generated unbounded injective Quillen model category structure on both
`CochainComplex C ℤ` and `ChainComplex C ℤ`, identifies generating cofibrations and generating
trivial cofibrations with `HasSmallObjectArgument.{w}`, connects the localization of
`ChainComplex C ℤ` at quasi-isomorphisms to `DerivedCategory C`, and establishes compatibility
of the non-negative embedding `ChainComplex C ℕ ⥤ ChainComplex C ℤ` with colimits,
cofibrations, weak equivalences, and homology.

## Main definitions

- `PaperLib.CochainComplex.modelCategoryInjective`: scoped `ModelCategory (CochainComplex C ℤ)`
  with `generatingCofibrations`, `generatingTrivialCofibrations`, `smallCardinal`, and
  `universalGen`.
- `PaperLib.ChainComplex.modelCategoryInjective`: transported `ModelCategory (ChainComplex C ℤ)`
  via `ChainComplex.cochainComplexEquivalence C`, with `generatingCofibrations`,
  `generatingTrivialCofibrations`, `addCommGrpModelCategory`, and
  `addCommGrpCochainModelCategory`.
- `PaperLib.ChainComplex.toDerivedCategory`, `PaperLib.DerivedCategory.chainHomologyFunctor`,
  and `PaperLib.DerivedCategory.toDerivedCategoryCompChainHomologyFunctorIso`: localization of
  `ChainComplex C ℤ` at quasi-isomorphisms onto `DerivedCategory C`, identifying chain homology
  in degree $n$ with derived cohomology in degree $-n$.
- `PaperLib.ChainComplex.extendDownNatToDownIntHomologyIso`: canonical identification of
  degree-$n$ homology for the non-negative extension `ChainComplex C ℕ ⥤ ChainComplex C ℤ`.

## Main results

- `PaperLib.CategoryTheory.IsGrothendieckAbelian.hasSmallObjectArgument_ofHoms_of_mono`: any
  `Type w`-indexed family of monomorphisms in a Grothendieck abelian category satisfies
  `HasSmallObjectArgument.{w}`.
- `PaperLib.CochainComplex.exists_eq_δ_of_homotopy_id_zero`,
  `PaperLib.CochainComplex.hasLiftingProperty_of_quasiIso_right`, and
  `PaperLib.CochainComplex.rlp_monomorphisms_eq`: acyclic $K$-injective complexes are
  contractible, so every $1$-cocycle into them is a coboundary, and right lifting against
  monomorphisms characterizes trivial fibrations.
- `PaperLib.CochainComplex.modelCategoryInjective.generatingCofibrations_rlp`,
  `PaperLib.CochainComplex.modelCategoryInjective.generatingTrivialCofibrations_rlp`,
  `PaperLib.ChainComplex.modelCategoryInjective.fibration_iff`,
  `PaperLib.ChainComplex.modelCategoryInjective.isFibrant_iff`,
  `PaperLib.ChainComplex.modelCategoryInjective.generatingCofibrations_rlp`, and
  `PaperLib.ChainComplex.modelCategoryInjective.generatingTrivialCofibrations_rlp`: lifting
  characterizations and small-object generation for both unbounded injective model structures.
- `PaperLib.ChainComplex.isLocalization_toDerivedCategory_weakEquivalences`: localization of
  `ChainComplex C ℤ` at weak equivalences onto `DerivedCategory C`.
- `PaperLib.ComplexShape.Embedding.preservesColimitsOfShape_extendFunctor`,
  `PaperLib.ComplexShape.Embedding.preservesColimitsOfSize_extendFunctor`,
  `PaperLib.ChainComplex.cofibration_extendDownNatToDownInt_map`,
  `PaperLib.ChainComplex.weakEquivalence_extendDownNatToDownInt_map_iff`,
  `PaperLib.ChainComplex.isZero_extendDownNatToDownInt_X_of_neg`, and
  `PaperLib.ChainComplex.isZero_extendDownNatToDownInt_homology_of_neg`: colimit, cofibration,
  weak-equivalence, and homology properties of `ChainComplex C ℕ ⥤ ChainComplex C ℤ`.
- `PaperLib.ChainComplex.exists_fibrant_replacement_intSingleZero_not_nonneg`: existence of
  fibrant replacements and impossibility of non-negative fibrant replacements for
  $\mathbb{Z}[0]$ in `AddCommGrpCat.{0}`.

## References

- M. Hovey, *Model Categories*, Mathematical Surveys and Monographs **63**, American
  Mathematical Society, 1999, `doi:10.1090/surv/063`.
- D. G. Quillen, *Homotopical Algebra*, Lecture Notes in Mathematics **43**, Springer-Verlag,
  1967, `doi:10.1007/bfb0097438`.
- M. Hovey, *Model category structures on chain complexes of sheaves*, Transactions of the
  American Mathematical Society **353** (2001), no. 6, 2441–2457,
  `doi:10.1090/s0002-9947-01-02721-0`.
- T. Beke, *Sheafifiable homotopy model categories*, Mathematical Proceedings of the Cambridge
  Philosophical Society **129** (2000), no. 3, 447–475, `doi:10.1017/s0305004100004722`.
-/

public section

universe w w' w'' v u

open CategoryTheory Category Limits ZeroObject MorphismProperty HomotopicalAlgebra

namespace PaperLib

private lemma hasLiftingProperty_of_arrowIso_left {D : Type*} [Category* D]
    {A B A' B' X Y : D} {i : A ⟶ B} {i' : A' ⟶ B'} {p : X ⟶ Y}
    (e : Arrow.mk i ≅ Arrow.mk i') (h : HasLiftingProperty i p) : HasLiftingProperty i' p where
  sq_hasLift {t b} sq := by
    have hw : i ≫ e.hom.right = e.hom.left ≫ i' := (Arrow.Hom.w e.hom).symm
    have hwinv : i' ≫ e.inv.right = e.inv.left ≫ i := (Arrow.Hom.w e.inv).symm
    have hl : e.inv.left ≫ e.hom.left = 𝟙 A' := congrArg Arrow.Hom.left e.inv_hom_id
    have hr : e.inv.right ≫ e.hom.right = 𝟙 B' := congrArg Arrow.Hom.right e.inv_hom_id
    have sq' : CommSq (e.hom.left ≫ t) i p (e.hom.right ≫ b) :=
      ⟨by rw [Category.assoc, sq.w, ← Category.assoc, ← hw, Category.assoc]⟩
    refine ⟨⟨{ l := e.inv.right ≫ sq'.lift, fac_left := ?_, fac_right := ?_ }⟩⟩
    · rw [← Category.assoc, hwinv, Category.assoc, sq'.fac_left, ← Category.assoc, hl,
        Category.id_comp]
    · rw [Category.assoc, sq'.fac_right, ← Category.assoc, hr, Category.id_comp]

/-! ### Small object argument for small families of monomorphisms -/

namespace CategoryTheory.IsGrothendieckAbelian

open _root_.CategoryTheory

variable {D : Type u} [Category.{v} D] [Abelian D] [IsGrothendieckAbelian.{w} D]

/-- Any `w`-small family of monomorphisms in a Grothendieck abelian category permits the small
object argument at universe `w`. -/
theorem hasSmallObjectArgument_ofHoms_of_mono {ι : Type w} {A B : ι → D}
    (f : ∀ i, A i ⟶ B i) [∀ i, Mono (f i)] :
    HasSmallObjectArgument.{w} (MorphismProperty.ofHoms f) := by
  let T : Type w := Σ i : ι, Shrink.{w} (Subobject (A i))
  obtain ⟨κ, hκ', hκ⟩ := HasCardinalLT.exists_regular_cardinal.{w} T
  have : Fact κ.IsRegular := ⟨hκ'⟩
  have : Nonempty κ.ord.ToType := by simpa using hκ'.ne_zero
  have := WellFoundedLT.toOrderBot κ.ord.ToType
  have hf_le : MorphismProperty.ofHoms f ≤ monomorphisms D := by
    rintro X Y g ⟨i⟩; exact inferInstanceAs (Mono (f i))
  refine ⟨κ, inferInstance, inferInstance, { preservesColimit {X Y U V} u hu g hg := ?_ }⟩
  let hg' : (monomorphisms D).TransfiniteCompositionOfShape κ.ord.ToType g :=
    { toTransfiniteCompositionOfShape := hg.toTransfiniteCompositionOfShape
      map_mem j hj := by
        have hcell := (hg.attachCells j hj).pushouts_coproducts
        rw [ofHoms_homFamily] at hcell
        exact (pushouts_le_iff.2 (coproducts_le_iff.2 hf_le)) _ hcell }
  have hmono (j j' : κ.ord.ToType) (φ : j ⟶ j') : Mono (hg'.F.map φ) := hg'.mem_map φ
  apply _root_.CategoryTheory.IsGrothendieckAbelian.preservesColimit_coyoneda_obj_of_mono
    (Y := hg'.F) (κ := κ)
  obtain ⟨i⟩ := hu
  exact hκ.of_injective (fun S : Subobject (A i) ↦ (⟨i, equivShrink.{w} _ S⟩ : T))
    (fun S₁ S₂ h ↦ (equivShrink.{w} _).injective (eq_of_heq (Sigma.mk.inj_iff.1 h).2))

end CategoryTheory.IsGrothendieckAbelian

/-! ### Contractibility and trivial fibrations of unbounded cochain complexes -/

namespace CochainComplex

open _root_.CochainComplex HomComplex Abelian

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- If a cochain complex `K` is contractible (`Homotopy (𝟙 K) 0`), every `1`-cocycle from any
cochain complex `M` to `K` is a coboundary. -/
theorem exists_eq_δ_of_homotopy_id_zero {M K : CochainComplex C ℤ} (h : Homotopy (𝟙 K) 0)
    (z : Cocycle M K 1) : ∃ α : Cochain M K 0, δ 0 1 α = z.1 := by
  refine ⟨z.1.comp (Cochain.ofHomotopy h) (add_neg_cancel 1), ?_⟩
  have hδ := δ_comp z.1 (Cochain.ofHomotopy h) (add_neg_cancel 1) 2 0 1
    (by omega) (by omega) (by omega)
  rw [hδ, z.δ_eq_zero 2, Cochain.zero_comp, smul_zero, add_zero, δ_ofHomotopy,
    Cochain.ofHom_zero, sub_zero]
  ext p q hpq; simp

/-- A morphism of unbounded cochain complexes that is degreewise an epimorphism with injective
kernel, has a $K$-injective kernel, and is a quasi-isomorphism has the right lifting property with
respect to every monomorphism. -/
theorem hasLiftingProperty_of_quasiIso_right {A B X Y : CochainComplex C ℤ} (i : A ⟶ B)
    (p : X ⟶ Y) [Mono i] (hp : degreewiseEpiWithInjectiveKernel p) [(kernel p).IsKInjective]
    [QuasiIso p] : HasLiftingProperty i p := by
  have : Epi p := hp.epi
  have hS : (ShortComplex.mk (kernel.ι p) p (kernel.condition p)).ShortExact :=
    { exact := ShortComplex.exact_kernel p }
  obtain ⟨hK⟩ := IsKInjective.nonempty_homotopy_zero (𝟙 (kernel p))
    (hS.acyclic_X₁ (by dsimp; infer_instance))
  exact hasLiftingProperty_of_forall_eq_δ i p hp (hι := kernel.condition p) (kernelIsKernel p)
    (exists_eq_δ_of_homotopy_id_zero hK)

/-- A morphism of unbounded cochain complexes has the right lifting property with respect to all
monomorphisms if and only if it is both a fibration and a quasi-isomorphism. -/
theorem rlp_monomorphisms_eq :
    (monomorphisms (CochainComplex C ℤ)).rlp =
      (monomorphisms (CochainComplex C ℤ) ⊓ HomologicalComplex.quasiIso C (.up ℤ)).rlp ⊓
        HomologicalComplex.quasiIso C (.up ℤ) := by
  refine le_antisymm ?_ ?_
  · intro X Y p hp
    have hfib :
        (monomorphisms (CochainComplex C ℤ) ⊓ HomologicalComplex.quasiIso C (.up ℤ)).rlp p :=
      antitone_rlp inf_le_left _ hp
    refine ⟨hfib, ?_⟩
    obtain ⟨hp_deg, _⟩ := (rlp_monomorphisms_inf_quasiIso_iff p).1 hfib
    have : Epi p := hp_deg.epi
    have hker : (monomorphisms (CochainComplex C ℤ)).rlp (0 : kernel p ⟶ 0) :=
      IsStableUnderBaseChange.of_isPullback (IsPullback.kernel_ι p) hp
    let ι := HomologicalComplex.homotopyCofiber.inr (𝟙 (kernel p))
    have hlp : HasLiftingProperty ι (0 : kernel p ⟶ 0) := hker ι
      (HomologicalComplex.mono_of_mono_f _ fun k ↦
        mono_of_mono_fac (HomologicalComplex.homotopyCofiber.inrX_sndX (𝟙 (kernel p)) k))
    have sq : CommSq (𝟙 (kernel p)) ι (0 : kernel p ⟶ 0) 0 := ⟨by simp⟩
    have hcone := HomologicalComplex.homotopyCofiber.homotopyToZeroOfId (kernel p)
      (fun j ↦ ⟨j - 1, by simp⟩)
    have hcontr : Homotopy (𝟙 (kernel p)) 0 :=
      (Homotopy.ofEq (by simp [sq.fac_left])).trans
        (((hcone.compLeft ι).compRight sq.lift).trans (Homotopy.ofEq (by simp)))
    exact ({ exact := ShortComplex.exact_kernel p } :
      (ShortComplex.mk (kernel.ι p) p (kernel.condition p)).ShortExact).quasiIso_g_iff.2
        hcontr.acyclic
  · rintro X Y p ⟨hfib, hqis⟩ A B i hi
    have : Mono i := hi; have : QuasiIso p := hqis
    obtain ⟨hp_deg, _⟩ := (rlp_monomorphisms_inf_quasiIso_iff p).1 hfib
    exact hasLiftingProperty_of_quasiIso_right i p hp_deg

end CochainComplex

/-! ### Unbounded injective model structure on `CochainComplex C ℤ` -/

namespace CochainComplex.modelCategoryInjective

open _root_.CochainComplex

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- Weak equivalences in the unbounded injective model structure on `CochainComplex C ℤ` are the
quasi-isomorphisms. -/
scoped instance categoryWithWeakEquivalences :
    CategoryWithWeakEquivalences (CochainComplex C ℤ) where
  weakEquivalences := HomologicalComplex.quasiIso C (.up ℤ)

/-- Cofibrations in the unbounded injective model structure on `CochainComplex C ℤ` are the
monomorphisms. -/
scoped instance categoryWithCofibrations :
    CategoryWithCofibrations (CochainComplex C ℤ) where
  cofibrations := monomorphisms (CochainComplex C ℤ)

/-- Fibrations in the unbounded injective model structure on `CochainComplex C ℤ` are the
morphisms with the right lifting property against monomorphic quasi-isomorphisms. -/
scoped instance categoryWithFibrations :
    CategoryWithFibrations (CochainComplex C ℤ) where
  fibrations :=
    (monomorphisms (CochainComplex C ℤ) ⊓ HomologicalComplex.quasiIso C (.up ℤ)).rlp

scoped instance : (weakEquivalences (CochainComplex C ℤ)).HasTwoOutOfThreeProperty :=
  inferInstanceAs (HomologicalComplex.quasiIso C (.up ℤ)).HasTwoOutOfThreeProperty

scoped instance : (weakEquivalences (CochainComplex C ℤ)).IsStableUnderRetracts :=
  inferInstanceAs (HomologicalComplex.quasiIso C (.up ℤ)).IsStableUnderRetracts

scoped instance : (cofibrations (CochainComplex C ℤ)).IsStableUnderRetracts :=
  inferInstanceAs (monomorphisms (CochainComplex C ℤ)).IsStableUnderRetracts

scoped instance : (fibrations (CochainComplex C ℤ)).IsStableUnderRetracts :=
  inferInstanceAs
    ((monomorphisms (CochainComplex C ℤ) ⊓
      HomologicalComplex.quasiIso C (.up ℤ)).rlp).IsStableUnderRetracts

lemma cofibration_iff {X Y : CochainComplex C ℤ} (f : X ⟶ Y) : Cofibration f ↔ Mono f :=
  HomotopicalAlgebra.cofibration_iff _

lemma weakEquivalence_iff {X Y : CochainComplex C ℤ} (f : X ⟶ Y) :
    WeakEquivalence f ↔ QuasiIso f :=
  HomotopicalAlgebra.weakEquivalence_iff _

lemma fibration_iff {X Y : CochainComplex C ℤ} (f : X ⟶ Y) :
    Fibration f ↔ degreewiseEpiWithInjectiveKernel f ∧ (kernel f).IsKInjective :=
  (HomotopicalAlgebra.fibration_iff f).trans (rlp_monomorphisms_inf_quasiIso_iff f)

lemma isFibrant_iff (I : CochainComplex C ℤ) :
    IsFibrant I ↔ (∀ n : ℤ, Injective (I.X n)) ∧ I.IsKInjective :=
  (HomotopicalAlgebra.isFibrant_iff I).trans <| (HomotopicalAlgebra.fibration_iff _).trans
    (rlp_monomorphisms_inf_quasiIso_iff_of_isZero (terminal.from I)
      (IsZero.of_iso (isZero_zero _) HasZeroObject.zeroIsoTerminal.symm))

/-- Every unbounded cochain complex is cofibrant in the injective model structure. -/
scoped instance isCofibrant (X : CochainComplex C ℤ) : IsCofibrant X := by
  rw [HomotopicalAlgebra.isCofibrant_iff, cofibration_iff]; infer_instance

scoped instance {A B : CochainComplex C ℤ} (i : A ⟶ B) [Cofibration i] : Mono i :=
  (cofibration_iff i).1 inferInstance

scoped instance {A B : CochainComplex C ℤ} (f : A ⟶ B) [WeakEquivalence f] : QuasiIso f :=
  (weakEquivalence_iff f).1 inferInstance

section Grothendieck

variable (C) [IsGrothendieckAbelian.{w} C]

/-- A cardinal strictly exceeding the threshold of `exists_rlp_monoQuasiIsoOfCardinalLT_eq`. -/
@[expose] noncomputable def smallCardinal : Cardinal.{w} :=
  Order.succ (exists_rlp_monoQuasiIsoOfCardinalLT_eq.{w} (C := C)).choose

private lemma smallCardinal_rlp :
    (monoQuasiIsoOfCardinalLT.{w} (C := C) (smallCardinal.{w} C)).rlp =
      (monomorphisms (CochainComplex C ℤ) ⊓ HomologicalComplex.quasiIso C (.up ℤ)).rlp :=
  (exists_rlp_monoQuasiIsoOfCardinalLT_eq.{w} (C := C)).choose_spec _ (Order.lt_succ _)

/-- A single coproduct of copies of a separator of `CochainComplex C ℤ` that surjects onto every
cochain complex having fewer than `smallCardinal C` subobjects. -/
noncomputable abbrev universalGen : CochainComplex C ℤ :=
  ∐ fun _ : (smallCardinal.{w} C).ord.ToType ↦ separator (CochainComplex C ℤ)

private lemma exists_epi_from_universalGen {L : CochainComplex C ℤ}
    (hL : HasCardinalLT (Subobject L) (smallCardinal.{w} C)) :
    ∃ q : universalGen.{w} C ⟶ L, Epi q := by
  have hL' : HasCardinalLT (Shrink.{w} (Subobject L)) (smallCardinal.{w} C) :=
    hL.of_injective _ (equivShrink.{w} (Subobject L)).symm.injective
  have hle : Cardinal.mk (Shrink.{w} (Subobject L)) ≤
      Cardinal.mk (smallCardinal.{w} C).ord.ToType := by
    rw [Cardinal.mk_toType, Cardinal.card_ord]
    exact ((hasCardinalLT_iff_cardinal_mk_lt _ _).1 hL').le
  have : Nonempty (Shrink.{w} (Subobject L)) := ⟨equivShrink.{w} _ (⊥ : Subobject L)⟩
  obtain ⟨emb⟩ := (Cardinal.le_def _ _).1 hle
  let e : (smallCardinal.{w} C).ord.ToType → Subobject L :=
    fun a ↦ (equivShrink.{w} (Subobject L)).symm (Function.invFun emb a)
  have he : Function.Surjective e :=
    (equivShrink.{w} (Subobject L)).symm.surjective.comp
      (Function.invFun_surjective emb.injective)
  obtain ⟨φ, hφ⟩ := (isSeparator_separator (CochainComplex C ℤ)).exists_epi_sigmaDesc_comp
    (𝟙 L) e he
  exact ⟨Sigma.desc φ, by simpa using hφ⟩

/-- The `Type w`-small index type for the generating trivial cofibrations of `CochainComplex C ℤ`:
quasi-isomorphic subcomplex inclusions into quotients of `universalGen C`. -/
abbrev GenTrivCofIndex : Type w :=
  Shrink.{w} (Σ K : Subobject (universalGen.{w} C),
    {S : Subobject (cokernel K.arrow) // QuasiIso S.arrow})

variable {C}

/-- The domain of the `i`-th generating trivial cofibration. -/
noncomputable abbrev genTrivCofDom (i : GenTrivCofIndex.{w} C) : CochainComplex C ℤ :=
  ((equivShrink.{w} _).symm i).2.1

/-- The codomain of the `i`-th generating trivial cofibration. -/
noncomputable abbrev genTrivCofCod (i : GenTrivCofIndex.{w} C) : CochainComplex C ℤ :=
  cokernel ((equivShrink.{w} _).symm i).1.arrow

/-- The `Type w`-indexed family of generating trivial cofibrations for `CochainComplex C ℤ`. -/
noncomputable abbrev generatingTrivialCofibrationsHom (i : GenTrivCofIndex.{w} C) :
    genTrivCofDom i ⟶ genTrivCofCod i :=
  ((equivShrink.{w} _).symm i).2.1.arrow

instance (i : GenTrivCofIndex.{w} C) : Mono (generatingTrivialCofibrationsHom.{w} (C := C) i) := by
  dsimp [generatingTrivialCofibrationsHom]; infer_instance

instance (i : GenTrivCofIndex.{w} C) :
    QuasiIso (generatingTrivialCofibrationsHom.{w} (C := C) i) :=
  ((equivShrink.{w} _).symm i).2.2

variable (C) in
/-- The generating cofibrations of the unbounded injective model structure on
`CochainComplex C ℤ`, given by subobject inclusions into `separator (CochainComplex C ℤ)`. -/
noncomputable abbrev generatingCofibrations : MorphismProperty (CochainComplex C ℤ) :=
  _root_.CategoryTheory.IsGrothendieckAbelian.generatingMonomorphisms
    (separator (CochainComplex C ℤ))

variable (C) in
/-- The generating trivial cofibrations of the unbounded injective model structure on
`CochainComplex C ℤ`. -/
@[expose] noncomputable def generatingTrivialCofibrations :
    MorphismProperty (CochainComplex C ℤ) :=
  MorphismProperty.ofHoms (generatingTrivialCofibrationsHom.{w} (C := C))

/-- The generating cofibrations of `CochainComplex C ℤ` permit the small object argument. -/
instance hasSmallObjectArgument_generatingCofibrations :
    HasSmallObjectArgument.{w} (generatingCofibrations.{w} C) := inferInstance

/-- The generating trivial cofibrations of `CochainComplex C ℤ` permit the small object
argument. -/
instance hasSmallObjectArgument_generatingTrivialCofibrations :
    HasSmallObjectArgument.{w} (generatingTrivialCofibrations.{w} C) :=
  PaperLib.CategoryTheory.IsGrothendieckAbelian.hasSmallObjectArgument_ofHoms_of_mono
    (generatingTrivialCofibrationsHom.{w} (C := C))

lemma generatingTrivialCofibrations_le :
    generatingTrivialCofibrations.{w} C ≤ trivialCofibrations (CochainComplex C ℤ) := by
  rintro X Y f ⟨i⟩; exact ⟨(inferInstance : Mono _), (inferInstance : QuasiIso _)⟩

/-- A morphism of unbounded cochain complexes has the right lifting property against the generating
cofibrations if and only if it is a trivial fibration. -/
theorem generatingCofibrations_rlp :
    (generatingCofibrations.{w} C).rlp = trivialFibrations (CochainComplex C ℤ) := by
  rw [_root_.CategoryTheory.IsGrothendieckAbelian.generatingMonomorphisms_rlp
    (isSeparator_separator _), rlp_monomorphisms_eq]; rfl

private lemma mem_generatingTrivialCofibrations_arrow
    (K : Subobject (universalGen.{w} C)) (S : Subobject (cokernel K.arrow)) [QuasiIso S.arrow] :
    generatingTrivialCofibrations.{w} C S.arrow := by
  let α := Σ K' : Subobject (universalGen.{w} C),
    {S' : Subobject (cokernel K'.arrow) // QuasiIso S'.arrow}
  let x : α := ⟨K, ⟨S, inferInstance⟩⟩
  let i : GenTrivCofIndex.{w} C := equivShrink.{w} α x
  have heq : ∀ a b : α, a = b → generatingTrivialCofibrations.{w} C a.2.1.arrow →
      generatingTrivialCofibrations.{w} C b.2.1.arrow := by rintro a _ rfl h; exact h
  exact heq ((equivShrink.{w} α).symm i) x ((equivShrink.{w} α).symm_apply_apply x) ⟨i⟩

/-- A morphism of unbounded cochain complexes has the right lifting property against the generating
trivial cofibrations if and only if it is a fibration. -/
theorem generatingTrivialCofibrations_rlp :
    (generatingTrivialCofibrations.{w} C).rlp = fibrations (CochainComplex C ℤ) := by
  refine le_antisymm ?_ (antitone_rlp generatingTrivialCofibrations_le)
  rw [show fibrations (CochainComplex C ℤ) =
    (monoQuasiIsoOfCardinalLT.{w} (C := C) (smallCardinal.{w} C)).rlp from
      (smallCardinal_rlp.{w} C).symm]
  intro X Y p hp A L f hf
  obtain ⟨hmono, hqis, hL⟩ := (monoQuasiIsoOfCardinalLT_iff f).1 hf
  have : Mono f := hmono; have : QuasiIso f := hqis
  obtain ⟨q, hq⟩ := exists_epi_from_universalGen C hL
  let K : Subobject (universalGen.{w} C) := kernelSubobject q
  let hK_lim : IsLimit (KernelFork.ofι K.arrow (kernelSubobject_arrow_comp q)) :=
    IsLimit.ofIsoLimit (kernelIsKernel q) (Fork.ext (kernelSubobjectIso q).symm (by simp [K]))
  let hq_colim : IsColimit (CokernelCofork.ofπ q (kernelSubobject_arrow_comp q)) :=
    Abelian.epiIsCokernelOfKernel _ hK_lim
  let eL : L ≅ cokernel K.arrow := hq_colim.coconePointUniqueUpToIso (colimit.isColimit _)
  let S : Subobject (cokernel K.arrow) := Subobject.mk (f ≫ eL.hom)
  have : QuasiIso S.arrow := (Subobject.quasiIso_mk_arrow_iff (f ≫ eL.hom)).2 inferInstance
  let eArr : Arrow.mk S.arrow ≅ Arrow.mk f :=
    Arrow.isoMk (Subobject.underlyingIso (f ≫ eL.hom)) eL.symm (by
      simp only [Arrow.mk_left, Arrow.mk_right, Arrow.mk_hom, Iso.symm_hom,
        ← cancel_mono eL.hom, Category.assoc, Iso.inv_hom_id, Category.comp_id]
      exact Subobject.underlyingIso_hom_comp_eq_mk (f ≫ eL.hom))
  exact hasLiftingProperty_of_arrowIso_left eArr
    (hp S.arrow (mem_generatingTrivialCofibrations_arrow K S))

private lemma llp_fibrations_eq :
    (generatingTrivialCofibrations.{w} C).rlp.llp = trivialCofibrations (CochainComplex C ℤ) := by
  refine le_antisymm ?_ (by rw [generatingTrivialCofibrations_rlp]; exact le_llp_rlp _)
  rw [llp_rlp_of_hasSmallObjectArgument]
  let W := monomorphisms (CochainComplex C ℤ) ⊓ HomologicalComplex.quasiIso C (.up ℤ)
  change (transfiniteCompositions.{w}
      (coproducts.{w} (generatingTrivialCofibrations.{w} C)).pushouts).retracts ≤ W
  have : W.IsStableUnderCoproducts.{w} :=
    ⟨fun α ↦ ⟨fun F G s t hs ht φ hφ f hf ↦
      ⟨IsStableUnderColimitsOfShape.condition F G s t hs ht φ (fun j ↦ (hφ j).1) f hf,
       IsStableUnderColimitsOfShape.condition F G s t hs ht φ (fun j ↦ (hφ j).2) f hf⟩⟩⟩
  have : W.IsStableUnderTransfiniteComposition.{w} :=
    ⟨fun J _ _ _ _ ↦ ⟨fun _ _ _ ⟨hf⟩ ↦
      ⟨transfiniteCompositionsOfShape_le _ _ _ ⟨hf.ofLE inf_le_left⟩,
       transfiniteCompositionsOfShape_le _ _ _ ⟨hf.ofLE inf_le_right⟩⟩⟩⟩
  have hpush : (coproducts.{w} (generatingTrivialCofibrations.{w} C)).pushouts ≤ W :=
    pushouts_le_iff.2 (coproducts_le_iff.2 generatingTrivialCofibrations_le)
  exact (retracts_monotone
    ((transfiniteCompositions_monotone hpush).trans (transfiniteCompositions_le W))).trans
    (retracts_le W)

/-- Functorial factorization of every morphism in `CochainComplex C ℤ` into a trivial cofibration
followed by a fibration (CM5a). -/
scoped instance hasFunctorialFactorization_trivialCofibrations_fibrations :
    HasFunctorialFactorization (trivialCofibrations (CochainComplex C ℤ))
      (fibrations (CochainComplex C ℤ)) := by
  rw [← llp_fibrations_eq.{w}, ← generatingTrivialCofibrations_rlp.{w}]; infer_instance

/-- Functorial factorization of every morphism in `CochainComplex C ℤ` into a cofibration followed
by a trivial fibration (CM5b). -/
scoped instance hasFunctorialFactorization_cofibrations_trivialFibrations :
    HasFunctorialFactorization (cofibrations (CochainComplex C ℤ))
      (trivialFibrations (CochainComplex C ℤ)) := by
  change HasFunctorialFactorization (monomorphisms (CochainComplex C ℤ))
    ((monomorphisms (CochainComplex C ℤ) ⊓ HomologicalComplex.quasiIso C (.up ℤ)).rlp ⊓
      HomologicalComplex.quasiIso C (.up ℤ))
  rw [← rlp_monomorphisms_eq]; infer_instance

/-- **The unbounded injective model category structure on `CochainComplex C ℤ`** for any
Grothendieck abelian category `C`. -/
scoped instance modelCategory : ModelCategory (CochainComplex C ℤ) where
  cm4a i p _ _ hp := (HomotopicalAlgebra.fibration_iff p).1 hp i
    ⟨(inferInstance : Mono i), (inferInstance : QuasiIso i)⟩
  cm4b i p _ hp _ := by
    obtain ⟨hp_deg, _⟩ := (fibration_iff p).1 hp
    exact hasLiftingProperty_of_quasiIso_right i p hp_deg

end Grothendieck

end CochainComplex.modelCategoryInjective

/-! ### Unbounded injective model structure on `ChainComplex C ℤ` -/

namespace ChainComplex.modelCategoryInjective

open _root_.ChainComplex

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- Weak equivalences in the unbounded injective model structure on `ChainComplex C ℤ` are the
quasi-isomorphisms. -/
scoped instance categoryWithWeakEquivalences :
    CategoryWithWeakEquivalences (ChainComplex C ℤ) where
  weakEquivalences := HomologicalComplex.quasiIso C (.down ℤ)

/-- Cofibrations in the unbounded injective model structure on `ChainComplex C ℤ` are the
monomorphisms. -/
scoped instance categoryWithCofibrations :
    CategoryWithCofibrations (ChainComplex C ℤ) where
  cofibrations := monomorphisms (ChainComplex C ℤ)

/-- Fibrations in the unbounded injective model structure on `ChainComplex C ℤ` are the morphisms
with the right lifting property against monomorphic quasi-isomorphisms. -/
scoped instance categoryWithFibrations :
    CategoryWithFibrations (ChainComplex C ℤ) where
  fibrations :=
    (monomorphisms (ChainComplex C ℤ) ⊓ HomologicalComplex.quasiIso C (.down ℤ)).rlp

lemma cofibration_iff {X Y : ChainComplex C ℤ} (f : X ⟶ Y) : Cofibration f ↔ Mono f :=
  HomotopicalAlgebra.cofibration_iff _

lemma weakEquivalence_iff {X Y : ChainComplex C ℤ} (f : X ⟶ Y) :
    WeakEquivalence f ↔ QuasiIso f :=
  HomotopicalAlgebra.weakEquivalence_iff _

/-- Every unbounded chain complex is cofibrant in the injective model structure. -/
scoped instance isCofibrant (X : ChainComplex C ℤ) : IsCofibrant X := by
  rw [HomotopicalAlgebra.isCofibrant_iff, cofibration_iff]; infer_instance

scoped instance {A B : ChainComplex C ℤ} (i : A ⟶ B) [Cofibration i] : Mono i :=
  (cofibration_iff i).1 inferInstance

scoped instance {A B : ChainComplex C ℤ} (f : A ⟶ B) [WeakEquivalence f] : QuasiIso f :=
  (weakEquivalence_iff f).1 inferInstance

section TransportBridge

open scoped PaperLib.CochainComplex.modelCategoryInjective

lemma cofibrations_eq_inverseImage :
    cofibrations (ChainComplex C ℤ) =
      (cofibrations (CochainComplex C ℤ)).inverseImage
        (_root_.ChainComplex.cochainComplexEquivalence C).functor := by
  ext X Y f
  change Mono f ↔ Mono ((_root_.ChainComplex.cochainComplexEquivalence C).functor.map f)
  exact ⟨fun _ ↦ inferInstance,
    fun h ↦ Functor.mono_of_mono_map (_root_.ChainComplex.cochainComplexEquivalence C).functor h⟩

lemma weakEquivalences_eq_inverseImage :
    weakEquivalences (ChainComplex C ℤ) =
      (weakEquivalences (CochainComplex C ℤ)).inverseImage
        (_root_.ChainComplex.cochainComplexEquivalence C).functor := by
  ext X Y f
  exact (PaperLib.ChainComplex.quasiIso_cochainComplexEquivalence_map_iff f).symm

lemma fibrations_eq_inverseImage :
    fibrations (ChainComplex C ℤ) =
      (fibrations (CochainComplex C ℤ)).inverseImage
        (_root_.ChainComplex.cochainComplexEquivalence C).functor := by
  let e := _root_.ChainComplex.cochainComplexEquivalence C
  ext X Y p
  constructor
  · intro hp A B i ⟨hi_mono, hi_qis⟩
    have : Mono i := hi_mono
    let eArr : Arrow.mk (e.functor.map (e.inverse.map i)) ≅ Arrow.mk i :=
      Arrow.isoMk (e.counitIso.app A) (e.counitIso.app B) (e.counitIso.hom.naturality i).symm
    have hinv_qis : QuasiIso (e.inverse.map i) :=
      (PaperLib.ChainComplex.quasiIso_cochainComplexEquivalence_map_iff _).1
        (((HomologicalComplex.quasiIso C (.up ℤ)).arrow_mk_iso_iff eArr).2 hi_qis)
    exact hasLiftingProperty_of_arrowIso_left eArr
      ((e.functor.hasLiftingProperty_iff_of_isEquivalence _ _).2
        (hp _ ⟨inferInstance, hinv_qis⟩))
  · intro hp A B i ⟨hi_mono, hi_qis⟩
    have : Mono i := hi_mono; have : QuasiIso i := hi_qis
    have hq : QuasiIso (e.functor.map i) :=
      (PaperLib.ChainComplex.quasiIso_cochainComplexEquivalence_map_iff i).2 hi_qis
    exact (e.functor.hasLiftingProperty_iff_of_isEquivalence i p).1 (hp _ ⟨inferInstance, hq⟩)

/-- A morphism of unbounded chain complexes is a fibration in the injective model structure if and
only if its corresponding cochain map is degreewise an epimorphism with injective kernel and has a
$K$-injective kernel. -/
theorem fibration_iff {X Y : ChainComplex C ℤ} (f : X ⟶ Y) :
    Fibration f ↔
      _root_.CochainComplex.degreewiseEpiWithInjectiveKernel
          ((_root_.ChainComplex.cochainComplexEquivalence C).functor.map f) ∧
        (kernel
          ((_root_.ChainComplex.cochainComplexEquivalence C).functor.map f)).IsKInjective := by
  rw [HomotopicalAlgebra.fibration_iff, fibrations_eq_inverseImage]
  exact _root_.CochainComplex.rlp_monomorphisms_inf_quasiIso_iff _

/-- An unbounded chain complex `I` is fibrant in the injective model structure if and only if each
term `I.X n` is injective and its corresponding cochain complex is $K$-injective. -/
theorem isFibrant_iff (I : ChainComplex C ℤ) :
    IsFibrant I ↔
      (∀ n : ℤ, Injective (I.X n)) ∧
        ((_root_.ChainComplex.cochainComplexEquivalence C).functor.obj I).IsKInjective := by
  let e := _root_.ChainComplex.cochainComplexEquivalence C
  rw [HomotopicalAlgebra.isFibrant_iff, HomotopicalAlgebra.fibration_iff,
    fibrations_eq_inverseImage]
  change (monomorphisms _ ⊓ HomologicalComplex.quasiIso C (.up ℤ)).rlp
      (e.functor.map (terminal.from I)) ↔ _
  rw [_root_.CochainComplex.rlp_monomorphisms_inf_quasiIso_iff_of_isZero _
    (e.functor.map_isZero (IsZero.of_iso (isZero_zero _) HasZeroObject.zeroIsoTerminal.symm))]
  refine and_congr_left' ⟨fun h n ↦ ?_, fun h n ↦ ?_⟩
  · exact Injective.of_iso
      (I.restrictionXIso _root_.ComplexShape.embeddingUpIntDownInt (i := -n) (i' := n) (by simp))
      (h (-n))
  · exact Injective.of_iso
      (I.restrictionXIso _root_.ComplexShape.embeddingUpIntDownInt (i := n) (i' := -n)
        (by simp)).symm
      (h (-n))

section Grothendieck

variable [IsGrothendieckAbelian.{w} C]

variable (C) in
/-- The generating cofibrations of the unbounded injective model structure on
`ChainComplex C ℤ`. -/
noncomputable abbrev generatingCofibrations : MorphismProperty (ChainComplex C ℤ) :=
  _root_.CategoryTheory.IsGrothendieckAbelian.generatingMonomorphisms
    (separator (ChainComplex C ℤ))

/-- The `Type w`-indexed family of generating trivial cofibrations of `ChainComplex C ℤ`, obtained
by transporting those of `CochainComplex C ℤ` along `ChainComplex.cochainComplexEquivalence`. -/
noncomputable abbrev generatingTrivialCofibrationsHom
    (i : CochainComplex.modelCategoryInjective.GenTrivCofIndex.{w} C) :
    (_root_.ChainComplex.cochainComplexEquivalence C).inverse.obj
        (CochainComplex.modelCategoryInjective.genTrivCofDom i) ⟶
      (_root_.ChainComplex.cochainComplexEquivalence C).inverse.obj
        (CochainComplex.modelCategoryInjective.genTrivCofCod i) :=
  (_root_.ChainComplex.cochainComplexEquivalence C).inverse.map
    (CochainComplex.modelCategoryInjective.generatingTrivialCofibrationsHom.{w} (C := C) i)

instance (i : CochainComplex.modelCategoryInjective.GenTrivCofIndex.{w} C) :
    Mono (generatingTrivialCofibrationsHom.{w} (C := C) i) := by
  dsimp [generatingTrivialCofibrationsHom]; infer_instance

variable (C) in
/-- The generating trivial cofibrations of the unbounded injective model structure on
`ChainComplex C ℤ`. -/
@[expose] noncomputable def generatingTrivialCofibrations : MorphismProperty (ChainComplex C ℤ) :=
  MorphismProperty.ofHoms (generatingTrivialCofibrationsHom.{w} (C := C))

/-- The generating cofibrations of `ChainComplex C ℤ` permit the small object argument. -/
instance hasSmallObjectArgument_generatingCofibrations :
    HasSmallObjectArgument.{w} (generatingCofibrations.{w} C) := inferInstance

/-- The generating trivial cofibrations of `ChainComplex C ℤ` permit the small object argument. -/
instance hasSmallObjectArgument_generatingTrivialCofibrations :
    HasSmallObjectArgument.{w} (generatingTrivialCofibrations.{w} C) :=
  PaperLib.CategoryTheory.IsGrothendieckAbelian.hasSmallObjectArgument_ofHoms_of_mono
    (generatingTrivialCofibrationsHom.{w} (C := C))

/-- **The unbounded injective model category structure on `ChainComplex C ℤ`** for a Grothendieck
abelian category `C`, transported from `CochainComplex C ℤ` along
`ChainComplex.cochainComplexEquivalence C`. -/
scoped instance modelCategory : ModelCategory (ChainComplex C ℤ) :=
  ModelCategory.transport (_root_.ChainComplex.cochainComplexEquivalence C)
    cofibrations_eq_inverseImage fibrations_eq_inverseImage weakEquivalences_eq_inverseImage

/-- A morphism of unbounded chain complexes has the right lifting property against the generating
cofibrations if and only if it is a trivial fibration. -/
theorem generatingCofibrations_rlp :
    (generatingCofibrations.{w} C).rlp = trivialFibrations (ChainComplex C ℤ) := by
  rw [_root_.CategoryTheory.IsGrothendieckAbelian.generatingMonomorphisms_rlp
    (isSeparator_separator _)]
  exact HomotopicalAlgebra.cofibrations_rlp (ChainComplex C ℤ)

/-- A morphism of unbounded chain complexes has the right lifting property against the generating
trivial cofibrations if and only if it is a fibration. -/
theorem generatingTrivialCofibrations_rlp :
    (generatingTrivialCofibrations.{w} C).rlp = fibrations (ChainComplex C ℤ) := by
  let e := _root_.ChainComplex.cochainComplexEquivalence C
  ext X Y p
  rw [fibrations_eq_inverseImage]
  change (generatingTrivialCofibrations.{w} C).rlp p ↔
    (fibrations (CochainComplex C ℤ)) (e.functor.map p)
  rw [← CochainComplex.modelCategoryInjective.generatingTrivialCofibrations_rlp.{w}]
  constructor
  · intro hp A B i ⟨idx⟩
    let j := CochainComplex.modelCategoryInjective.generatingTrivialCofibrationsHom.{w} (C := C) idx
    exact hasLiftingProperty_of_arrowIso_left
      (Arrow.isoMk (e.counitIso.app _) (e.counitIso.app _) (e.counitIso.hom.naturality j).symm)
      ((e.functor.hasLiftingProperty_iff_of_isEquivalence _ _).2 (hp _ ⟨idx⟩))
  · intro hp A B i ⟨idx⟩
    let j := CochainComplex.modelCategoryInjective.generatingTrivialCofibrationsHom.{w} (C := C) idx
    exact (e.functor.hasLiftingProperty_iff_of_isEquivalence _ _).1
      (hasLiftingProperty_of_arrowIso_left
        (Arrow.isoMk (e.counitIso.app _) (e.counitIso.app _)
          (e.counitIso.hom.naturality j).symm).symm (hp _ ⟨idx⟩))

/-- Explicit specialization of the unbounded injective model structure to
`ChainComplex AddCommGrpCat.{u} ℤ`. -/
@[expose, instance_reducible]
noncomputable def addCommGrpModelCategory : ModelCategory (ChainComplex AddCommGrpCat.{u} ℤ) :=
  modelCategory (C := AddCommGrpCat.{u})

/-- Explicit specialization of the unbounded injective model structure to
`CochainComplex AddCommGrpCat.{u} ℤ`. -/
@[expose, instance_reducible]
noncomputable def addCommGrpCochainModelCategory :
    ModelCategory (CochainComplex AddCommGrpCat.{u} ℤ) :=
  CochainComplex.modelCategoryInjective.modelCategory (C := AddCommGrpCat.{u})

end Grothendieck

end TransportBridge

end ChainComplex.modelCategoryInjective

/-! ### Localization of `ChainComplex C ℤ` to `DerivedCategory C` -/

section DerivedLocalization

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w'} C]

/-- The canonical localization functor from unbounded chain complexes to the derived category,
obtained by negating degrees via `ChainComplex.cochainComplexEquivalence` followed by
`DerivedCategory.Q`. -/
@[expose] noncomputable def ChainComplex.toDerivedCategory :
    ChainComplex C ℤ ⥤ DerivedCategory C :=
  (_root_.ChainComplex.cochainComplexEquivalence C).functor ⋙ _root_.DerivedCategory.Q

/-- `ChainComplex.toDerivedCategory` is a localization functor for quasi-isomorphisms of unbounded
chain complexes. -/
instance ChainComplex.isLocalization_toDerivedCategory :
    (ChainComplex.toDerivedCategory (C := C)).IsLocalization
      (HomologicalComplex.quasiIso C (.down ℤ)) := by
  let e := _root_.ChainComplex.cochainComplexEquivalence C
  refine Functor.IsLocalization.of_equivalence_source
    (_root_.DerivedCategory.Q (C := C)) (HomologicalComplex.quasiIso C (.up ℤ))
    (ChainComplex.toDerivedCategory (C := C)) (HomologicalComplex.quasiIso C (.down ℤ))
    e.symm ?_ ?_ ?_
  · intro X Y f hf
    let eArr : Arrow.mk (e.functor.map (e.inverse.map f)) ≅ Arrow.mk f :=
      Arrow.isoMk (e.counitIso.app X) (e.counitIso.app Y) (e.counitIso.hom.naturality f).symm
    exact MorphismProperty.le_isoClosure _ _
      ((PaperLib.ChainComplex.quasiIso_cochainComplexEquivalence_map_iff _).1
        (((HomologicalComplex.quasiIso C (.up ℤ)).arrow_mk_iso_iff eArr).2 hf))
  · intro X Y f hf
    have : QuasiIso (e.functor.map f) :=
      (PaperLib.ChainComplex.quasiIso_cochainComplexEquivalence_map_iff f).2 hf
    change IsIso (_root_.DerivedCategory.Q.map (e.functor.map f)); infer_instance
  · exact (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight e.counitIso _ ≪≫
      Functor.leftUnitor _

open scoped PaperLib.ChainComplex.modelCategoryInjective in
/-- With the unbounded injective model structure on `ChainComplex C ℤ`,
`ChainComplex.toDerivedCategory` is a localization functor at the weak equivalences. -/
theorem ChainComplex.isLocalization_toDerivedCategory_weakEquivalences :
    (ChainComplex.toDerivedCategory (C := C)).IsLocalization
      (weakEquivalences (ChainComplex C ℤ)) :=
  ChainComplex.isLocalization_toDerivedCategory

variable (C) in
/-- The homological degree-`n` homology functor on `DerivedCategory C`, defined as cohomological
degree-`(-n)` homology. -/
@[expose] noncomputable def DerivedCategory.chainHomologyFunctor (n : ℤ) :
    DerivedCategory C ⥤ C :=
  _root_.DerivedCategory.homologyFunctor C (-n)

@[simp]
lemma DerivedCategory.chainHomologyFunctor_obj (n : ℤ) (X : DerivedCategory C) :
    (DerivedCategory.chainHomologyFunctor C n).obj X =
      (_root_.DerivedCategory.homologyFunctor C (-n)).obj X := rfl

@[simp]
lemma ChainComplex.toDerivedCategory_obj (K : ChainComplex C ℤ) :
    (ChainComplex.toDerivedCategory (C := C)).obj K =
      _root_.DerivedCategory.Q.obj
        ((_root_.ChainComplex.cochainComplexEquivalence C).functor.obj K) := rfl

@[simp]
lemma ChainComplex.toDerivedCategory_map {K L : ChainComplex C ℤ} (f : K ⟶ L) :
    (ChainComplex.toDerivedCategory (C := C)).map f =
      _root_.DerivedCategory.Q.map
        ((_root_.ChainComplex.cochainComplexEquivalence C).functor.map f) := rfl

variable (C) in
/-- The canonical natural isomorphism identifying
`ChainComplex.toDerivedCategory ⋙ chainHomologyFunctor C n` with degree-`n` chain homology
`HomologicalComplex.homologyFunctor C (.down ℤ) n`. -/
@[expose] noncomputable def DerivedCategory.toDerivedCategoryCompChainHomologyFunctorIso (n : ℤ) :
    ChainComplex.toDerivedCategory ⋙ DerivedCategory.chainHomologyFunctor C n ≅
      HomologicalComplex.homologyFunctor C (.down ℤ) n := by
  let e := _root_.ComplexShape.embeddingUpIntDownInt
  have hprev : (_root_.ComplexShape.down ℤ).prev n = n + 1 :=
    _root_.ComplexShape.prev_eq' (_root_.ComplexShape.down ℤ) (by simp)
  have hnext : (_root_.ComplexShape.down ℤ).next n = n - 1 :=
    _root_.ComplexShape.next_eq' (_root_.ComplexShape.down ℤ) (by simp)
  have hf_prev : e.f (-n - 1) = n + 1 := by simp [e]; omega
  have hf_self : e.f (-n) = n := by simp [e]
  have hf_next : e.f (-n + 1) = n - 1 := by simp [e]; omega
  refine Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (_root_.ChainComplex.cochainComplexEquivalence C).functor
      (_root_.DerivedCategory.homologyFunctorFactors C (-n)) ≪≫
    NatIso.ofComponents
      (fun K ↦ K.restrictionHomologyIso e (-n - 1) (-n) (-n + 1)
        (by simp) (by simp) hf_prev hf_self hf_next hprev hnext)
      (fun {K L} f ↦ ?_)
  dsimp only [Functor.comp_obj, Functor.comp_map, HomologicalComplex.homologyFunctor_obj,
    HomologicalComplex.homologyFunctor_map]
  change HomologicalComplex.homologyMap (HomologicalComplex.restrictionMap f e) (-n) ≫ _ =
    _ ≫ HomologicalComplex.homologyMap f n
  rw [← cancel_epi ((K.restriction e).homologyπ (-n)),
    HomologicalComplex.homologyπ_naturality_assoc,
    HomologicalComplex.homologyπ_restrictionHomologyIso_hom,
    HomologicalComplex.homologyπ_restrictionHomologyIso_hom_assoc,
    HomologicalComplex.homologyπ_naturality, ← Category.assoc, ← Category.assoc]
  congr 1
  rw [← cancel_mono (L.iCycles n), Category.assoc, Category.assoc,
    HomologicalComplex.restrictionCyclesIso_hom_iCycles, HomologicalComplex.cyclesMap_i_assoc,
    HomologicalComplex.cyclesMap_i, HomologicalComplex.restrictionCyclesIso_hom_iCycles_assoc,
    HomologicalComplex.restrictionMap_f]
  congr 1
  have hf_eq : ∀ {a b : ℤ} (h : a = b),
      f.f a ≫ (L.XIsoOfEq h).hom = (K.XIsoOfEq h).hom ≫ f.f b := by rintro a _ rfl; simp
  exact hf_eq hf_self

end DerivedLocalization

/-! ### Colimit, cofibration, weak-equivalence, and homology properties of non-negative extension -/

namespace ComplexShape.Embedding

open _root_.ComplexShape

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] [HasZeroObject C]
  {ι ι' : Type*} {c : ComplexShape ι} {c' : ComplexShape ι'} (e : c.Embedding c')

/-- Extension along any embedding of complex shapes preserves colimits of any shape `J` for which
`C` has `J`-shaped colimits. -/
noncomputable scoped instance preservesColimitsOfShape_extendFunctor
    (J : Type w') [Category.{w''} J] [HasColimitsOfShape J C] :
    PreservesColimitsOfShape J (e.extendFunctor C) :=
  HomologicalComplex.preservesColimitsOfShape_of_eval (e.extendFunctor C) fun i' ↦ by
    by_cases hi' : ∃ i, e.f i = i'
    · obtain ⟨i, hi⟩ := hi'
      exact preservesColimitsOfShape_of_natIso (e.extendFunctorCompEvalIso C hi).symm
    · exact Functor.preservesColimitsOfShape_of_isZero _
        (Functor.isZero _ fun K ↦ K.isZero_extend_X e i' (fun i hi ↦ hi' ⟨i, hi⟩)) _

/-- Extension along any embedding of complex shapes preserves colimits of any size supported by
`C`. -/
noncomputable scoped instance preservesColimitsOfSize_extendFunctor
    [HasColimitsOfSize.{w'', w'} C] :
    PreservesColimitsOfSize.{w'', w'} (e.extendFunctor C) where
  preservesColimitsOfShape := preservesColimitsOfShape_extendFunctor e _

end ComplexShape.Embedding

namespace ChainComplex

open _root_.ChainComplex

variable {C : Type u} [Category.{v} C]

section EmbeddingNonneg

variable [Abelian C]

open scoped PaperLib.ChainComplex.modelCategoryInjective in
/-- Extension of `ℕ`-indexed chain complexes to `ℤ`-indexed chain complexes sends monomorphisms
to cofibrations in the unbounded injective model structure. -/
theorem cofibration_extendDownNatToDownInt_map {K L : ChainComplex C ℕ} (f : K ⟶ L) [Mono f] :
    Cofibration ((PaperLib.ComplexShape.embeddingDownNatToDownInt.extendFunctor C).map f) :=
  (ChainComplex.modelCategoryInjective.cofibration_iff _).2
    (HomologicalComplex.mono_extendMap PaperLib.ComplexShape.embeddingDownNatToDownInt f)

open scoped PaperLib.ChainComplex.modelCategoryInjective in
/-- Extension of `ℕ`-indexed chain complexes to `ℤ`-indexed chain complexes preserves and
reflects weak equivalences (quasi-isomorphisms). -/
theorem weakEquivalence_extendDownNatToDownInt_map_iff {K L : ChainComplex C ℕ} (f : K ⟶ L) :
    WeakEquivalence ((PaperLib.ComplexShape.embeddingDownNatToDownInt.extendFunctor C).map f) ↔
      QuasiIso f :=
  (ChainComplex.modelCategoryInjective.weakEquivalence_iff _).trans
    (HomologicalComplex.quasiIso_extendMap_iff f PaperLib.ComplexShape.embeddingDownNatToDownInt)

/-- The extension of a non-negative chain complex to `ℤ` vanishes in every negative degree. -/
theorem isZero_extendDownNatToDownInt_X_of_neg (K : ChainComplex C ℕ) {n : ℤ} (hn : n < 0) :
    IsZero (((PaperLib.ComplexShape.embeddingDownNatToDownInt.extendFunctor C).obj K).X n) :=
  K.isZero_extend_X PaperLib.ComplexShape.embeddingDownNatToDownInt n
    (fun k hk ↦ by simp only [PaperLib.ComplexShape.embeddingDownNatToDownInt_f] at hk; omega)

/-- The extension of a non-negative chain complex to `ℤ` has zero homology in every negative
degree. -/
theorem isZero_extendDownNatToDownInt_homology_of_neg (K : ChainComplex C ℕ) {n : ℤ}
    (hn : n < 0) :
    IsZero (((PaperLib.ComplexShape.embeddingDownNatToDownInt.extendFunctor C).obj K).homology n) :=
  (HomologicalComplex.exactAt_iff_isZero_homology _ _).1
    (K.extend_exactAt PaperLib.ComplexShape.embeddingDownNatToDownInt n
      (fun k hk ↦ by simp only [PaperLib.ComplexShape.embeddingDownNatToDownInt_f] at hk; omega))

/-- For any non-negative chain complex `K` and `n : ℕ`, the degree-`n` homology of its extension
to `ℤ` is canonically isomorphic to `K.homology n`. -/
@[expose] noncomputable def extendDownNatToDownIntHomologyIso (K : ChainComplex C ℕ) (n : ℕ) :
    ((PaperLib.ComplexShape.embeddingDownNatToDownInt.extendFunctor C).obj K).homology (n : ℤ) ≅
      K.homology n :=
  K.extendHomologyIso PaperLib.ComplexShape.embeddingDownNatToDownInt (j := n) (j' := (n : ℤ)) rfl

end EmbeddingNonneg

/-! ### Concrete witnesses on `AddCommGrpCat.{0}` -/

section Witnesses

/-- Positive and vanishing homology witnesses for the extension of `ℤ[0]` along
`ChainComplex AddCommGrpCat.{0} ℕ ⥤ ChainComplex AddCommGrpCat.{0} ℤ`. -/
private theorem intSingleZero_extend_witness :
    let K := (PaperLib.ComplexShape.embeddingDownNatToDownInt.extendFunctor AddCommGrpCat.{0}).obj
      ((HomologicalComplex.single AddCommGrpCat.{0} (.down ℕ) 0).obj (AddCommGrpCat.of ℤ))
    ¬ IsZero (K.homology 0) ∧ IsZero (K.homology (-1)) := by
  intro K
  refine ⟨fun h0 ↦ ?_, isZero_extendDownNatToDownInt_homology_of_neg _ (by omega)⟩
  have : Subsingleton (AddCommGrpCat.of ℤ) := AddCommGrpCat.isZero_iff_subsingleton.1 <|
    h0.of_iso ((extendDownNatToDownIntHomologyIso _ 0 ≪≫
      HomologicalComplex.singleObjHomologySelfIso (.down ℕ) 0 (AddCommGrpCat.of ℤ)).symm)
  exact one_ne_zero (Subsingleton.elim (1 : ℤ) 0)

open scoped PaperLib.ChainComplex.modelCategoryInjective in
/-- In `AddCommGrpCat.{0}`, the extension of `ℤ[0]` admits a fibrant replacement `ι : K ⟶ I`
in `ChainComplex AddCommGrpCat.{0} ℤ` (a monomorphic quasi-isomorphism into a $K$-injective
complex of injective abelian groups), and **no** such fibrant replacement `I` can vanish in all
negative chain degrees — witnessing that unbounded `ℤ`-indexing is essential for fibrant
replacements in the injective model structure on chain complexes. -/
theorem exists_fibrant_replacement_intSingleZero_not_nonneg :
    let K := (PaperLib.ComplexShape.embeddingDownNatToDownInt.extendFunctor AddCommGrpCat.{0}).obj
      ((HomologicalComplex.single AddCommGrpCat.{0} (.down ℕ) 0).obj (AddCommGrpCat.of ℤ))
    (∃ (I : ChainComplex AddCommGrpCat.{0} ℤ) (ι : K ⟶ I),
      Cofibration ι ∧ WeakEquivalence ι ∧ IsFibrant I ∧ ¬ IsZero (I.X 0)) ∧
    ∀ (I : ChainComplex AddCommGrpCat.{0} ℤ) (ι : K ⟶ I),
      WeakEquivalence ι → IsFibrant I → ¬ ∀ n : ℤ, n < 0 → IsZero (I.X n) := by
  intro K
  have hK0 : K.homology 0 ≅ AddCommGrpCat.of ℤ :=
    extendDownNatToDownIntHomologyIso _ 0 ≪≫
      HomologicalComplex.singleObjHomologySelfIso (.down ℕ) 0 (AddCommGrpCat.of ℤ)
  constructor
  · let fac := MorphismProperty.factorizationData
      (trivialCofibrations (ChainComplex AddCommGrpCat.{0} ℤ))
      (fibrations (ChainComplex AddCommGrpCat.{0} ℤ)) (terminal.from K)
    have hι_cof : Cofibration fac.i := (HomotopicalAlgebra.cofibration_iff _).2 fac.hi.1
    have hι_we : WeakEquivalence fac.i := (HomotopicalAlgebra.weakEquivalence_iff _).2 fac.hi.2
    have hI_fib : IsFibrant fac.Z := by
      rw [HomotopicalAlgebra.isFibrant_iff, HomotopicalAlgebra.fibration_iff]
      simpa [terminal.hom_ext fac.p (terminal.from fac.Z)] using fac.hp
    refine ⟨fac.Z, fac.i, hι_cof, hι_we, hI_fib, fun hX0 ↦ ?_⟩
    have : QuasiIso fac.i := (ChainComplex.modelCategoryInjective.weakEquivalence_iff _).1 hι_we
    have hH0_zero : IsZero (fac.Z.homology 0) :=
      (HomologicalComplex.exactAt_iff_isZero_homology fac.Z 0).1
        (ShortComplex.exact_of_isZero_X₂ (fac.Z.sc 0) hX0)
    have : Subsingleton (AddCommGrpCat.of ℤ) := AddCommGrpCat.isZero_iff_subsingleton.1 <|
      hH0_zero.of_iso ((asIso (HomologicalComplex.homologyMap fac.i 0)).symm ≪≫ hK0).symm
    exact one_ne_zero (Subsingleton.elim (1 : ℤ) 0)
  · intro I ι hwe hfib hneg
    have : QuasiIso ι := (ChainComplex.modelCategoryInjective.weakEquivalence_iff _).1 hwe
    have hI0_inj : Injective (I.X 0) :=
      ((ChainComplex.modelCategoryInjective.isFibrant_iff I).1 hfib).1 0
    have hnext : (_root_.ComplexShape.down ℤ).next 0 = -1 :=
      _root_.ComplexShape.next_eq' (_root_.ComplexShape.down ℤ) (by simp)
    have hiCyc_iso : IsIso (I.iCycles 0) := ShortComplex.isIso_iCycles (I.sc 0) <| by
      change I.d 0 ((_root_.ComplexShape.down ℤ).next 0) = 0
      rw [hnext]
      exact (hneg (-1) (by omega)).eq_of_tgt _ _
    let p : I.X 0 ⟶ I.homology 0 := (asIso (I.iCycles 0)).inv ≫ I.homologyπ 0
    have hp_surj : Function.Surjective p := (AddCommGrpCat.epi_iff_surjective p).1 (epi_comp _ _)
    let isoZ : AddCommGrpCat.of ℤ ≅ I.homology 0 :=
      hK0.symm ≪≫ asIso (HomologicalComplex.homologyMap ι 0)
    obtain ⟨y, hy⟩ := hp_surj (isoZ.hom (1 : ℤ))
    let mul2 : AddCommGrpCat.of ℤ ⟶ AddCommGrpCat.of ℤ :=
      AddCommGrpCat.ofHom (AddMonoidHom.mk' (fun n : ℤ ↦ n + n) fun a b ↦ by omega)
    have : Mono mul2 := (AddCommGrpCat.mono_iff_injective mul2).2 fun a b hab ↦ by
      have hab' : (a : ℤ) + (a : ℤ) = (b : ℤ) + (b : ℤ) := hab
      exact mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0) (by simpa [two_mul] using hab')
    let fy : AddCommGrpCat.of ℤ ⟶ I.X 0 :=
      AddCommGrpCat.ofHom (AddMonoidHom.mk' (fun n : ℤ ↦ n • y) fun a b ↦ add_zsmul y a b)
    let g : AddCommGrpCat.of ℤ ⟶ I.X 0 := Injective.factorThru fy mul2
    have hy_eq : g (1 : ℤ) + g (1 : ℤ) = y := by
      have h1 := ConcreteCategory.congr_hom (Injective.comp_factorThru fy mul2) (1 : ℤ)
      change g ((1 : ℤ) + 1) = (1 : ℤ) • y at h1
      rwa [map_add, one_zsmul] at h1
    let k : ℤ := isoZ.inv (p (g (1 : ℤ)))
    have hk : k + k = 1 := by
      change isoZ.inv (p (g (1 : ℤ))) + isoZ.inv (p (g (1 : ℤ))) = (1 : ℤ)
      rw [← map_add, ← map_add, hy_eq, hy]
      exact ConcreteCategory.congr_hom isoZ.hom_inv_id (1 : ℤ)
    omega

end Witnesses

end ChainComplex

end PaperLib
