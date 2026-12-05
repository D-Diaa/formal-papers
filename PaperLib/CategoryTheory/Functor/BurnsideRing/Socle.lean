module

public import PaperLib.CategoryTheory.Functor.BurnsideRing.Basic
public import Mathlib.CategoryTheory.ConcreteCategory.EpiMono
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.CategoryTheory.Limits.FintypeCat
import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono

/-!
# Socle and Semisimplicity of Finite Category Sets

This module develops the socle `csetSocle Ω` of a finite category set (`CSet C`), semisimple
`CSet`s (`IsSemisimpleCSet Ω`), unique factorization of morphisms from simple `CSet`s through the
socle, internal disjoint decomposition into simple sub-`C`-sets, additivity under coproducts, and
the product socle identity `soc(Ω × Λ) ≅ soc(soc(Ω) × soc(Λ))`.

## Main declarations

* `PaperLib.CategoryTheory.SimpleSubCSet`, `PaperLib.CategoryTheory.csetSocle`,
  `PaperLib.CategoryTheory.mem_csetSocle`,
  `PaperLib.CategoryTheory.le_csetSocle_of_isSimpleCSet`.
* `PaperLib.CategoryTheory.IsSemisimpleCSet`, `PaperLib.CategoryTheory.isSemisimpleCSet_iff`,
  `PaperLib.CategoryTheory.IsSimpleCSet.to_isSemisimpleCSet`,
  `PaperLib.CategoryTheory.isSemisimpleCSet_emptyCSet`,
  `PaperLib.CategoryTheory.isSemisimpleCSet_sigmaCSet`,
  `PaperLib.CategoryTheory.isSemisimpleCSet_sumCSet`.
* `PaperLib.CategoryTheory.csetSocle.lift`, `PaperLib.CategoryTheory.csetSocle.lift_incl`,
  `PaperLib.CategoryTheory.csetSocle.lift_unique`, `PaperLib.CategoryTheory.csetSocle.homEquiv`.
* `PaperLib.CategoryTheory.csetSocle.congr`, `PaperLib.CategoryTheory.IsSemisimpleCSet.of_iso`,
  `PaperLib.CategoryTheory.simpleSubCSet_eq_of_mem`, `PaperLib.CategoryTheory.finite_simpleSubCSet`,
  `PaperLib.CategoryTheory.csetSocle.sigmaIso`,
  `PaperLib.CategoryTheory.isSemisimpleCSet_csetSocle`,
  `PaperLib.CategoryTheory.isSemisimpleCSet_iff_exists_sigma_simple`.
* `PaperLib.CategoryTheory.csetSocle.sumIso`, `PaperLib.CategoryTheory.csetSocle.prodIso`,
  `PaperLib.CategoryTheory.csetSocle.prodLeftIsoOfSemisimple`,
  `PaperLib.CategoryTheory.csetSocle.prodRightIsoOfSemisimple`,
  `PaperLib.CategoryTheory.isSemisimpleCSet_of_isGroupoid`.
-/

open CategoryTheory

public section

namespace PaperLib.CategoryTheory

universe u

section SocleAndSemisimplicity

variable {C : Type u} [SmallCategory C]

/-- The subtype of simple sub-`C`-sets of `Ω : CSet C`. -/
abbrev SimpleSubCSet (Ω : CSet C) := { U : SubCSet Ω // IsSimpleCSet U.toCSet }

/-- Pullback of a sub-`C`-set along an isomorphism `e : Ω ≅ Λ`. -/
@[expose] def SubCSet.comapIso {Ω Λ : CSet C} (e : Ω ≅ Λ) (U : SubCSet Ω) : SubCSet Λ where
  obj x := Set.ofPred (fun b => e.inv.app x b ∈ U.obj x)
  map {x y} f b (hb : e.inv.app x b ∈ U.obj x) := by
    change e.inv.app y (Λ.map f b) ∈ U.obj y
    rw [NatTrans.naturality_apply e.inv f b]; exact U.map f hb

/-- Canonical isomorphism `(SubCSet.comapIso e U).toCSet ≅ U.toCSet`. -/
def SubCSet.comapIsoEquiv {Ω Λ : CSet C} (e : Ω ≅ Λ) (U : SubCSet Ω) :
    (SubCSet.comapIso e U).toCSet ≅ U.toCSet where
  hom := { app := fun _ => FintypeCat.homMk (fun b => ⟨e.inv.app _ b.1, b.2⟩)
           naturality := fun _ _ f => by
             ext b; exact Subtype.ext (NatTrans.naturality_apply e.inv f b.1) }
  inv := { app := fun x => FintypeCat.homMk (fun a => ⟨e.hom.app x a.1, by
             change e.inv.app x (e.hom.app x a.1) ∈ U.obj x
             have hinv : e.inv.app x (e.hom.app x a.1) = a.1 :=
               ConcreteCategory.congr_hom (NatTrans.congr_app e.hom_inv_id x) a.1
             rw [hinv]; exact a.2⟩)
           naturality := fun _ _ f => by
             ext a; exact Subtype.ext (NatTrans.naturality_apply e.hom f a.1) }
  hom_inv_id := by
    ext x b; apply Subtype.ext
    exact ConcreteCategory.congr_hom (NatTrans.congr_app e.inv_hom_id x) b.1
  inv_hom_id := by
    ext x a; apply Subtype.ext
    exact ConcreteCategory.congr_hom (NatTrans.congr_app e.hom_inv_id x) a.1

/-- Forward image of a sub-`C`-set along a morphism `ι : Ω ⟶ Λ`. -/
@[expose] def SubCSet.mapMono {Ω Λ : CSet C} (ι : Ω ⟶ Λ) (U : SubCSet Ω) : SubCSet Λ where
  obj x := Set.ofPred (fun b => ∃ a : U.obj x, ι.app x a.1 = b)
  map {x y} f _ := by
    rintro ⟨a, rfl⟩
    exact ⟨⟨Ω.map f a.1, U.map f a.2⟩, NatTrans.naturality_apply ι f a.1⟩

/-- Canonical isomorphism `(SubCSet.mapMono ι U).toCSet ≅ U.toCSet`. -/
noncomputable def SubCSet.mapMonoIso {Ω Λ : CSet C} (ι : Ω ⟶ Λ) [Mono ι] (U : SubCSet Ω) :
    (SubCSet.mapMono ι U).toCSet ≅ U.toCSet := by
  classical
  have hinj : ∀ x : C, Function.Injective (ι.app x) := fun x a₁ a₂ ha => by
    have monoApp : Mono (ι.app x) := inferInstance
    let pt : FintypeCat := FintypeCat.of PUnit
    have h : FintypeCat.homMk (fun _ : pt => a₁) = FintypeCat.homMk (fun _ : pt => a₂) :=
      monoApp.right_cancellation _ _ (FintypeCat.hom_ext _ _ fun _ => ha)
    exact ConcreteCategory.congr_hom h PUnit.unit
  refine
    { hom :=
        { app := fun _ => FintypeCat.homMk (fun b => Classical.choose b.2)
          naturality := fun x y f => by
            refine FintypeCat.hom_ext _ _ fun b => Subtype.ext (hinj y ?_)
            have h1 := Classical.choose_spec b.2
            have h2 := Classical.choose_spec ((SubCSet.mapMono ι U).map f b.2)
            change ι.app y (Classical.choose ((SubCSet.mapMono ι U).map f b.2)).1 =
              ι.app y (Ω.map f (Classical.choose b.2).1)
            rw [h2, NatTrans.naturality_apply ι f (Classical.choose b.2).1]
            exact congrArg (Λ.map f) h1.symm }
      inv :=
        { app := fun _ => FintypeCat.homMk (fun a => ⟨ι.app _ a.1, ⟨a, rfl⟩⟩)
          naturality := fun _ _ f => by
            ext a; exact Subtype.ext (NatTrans.naturality_apply ι f a.1) }
      hom_inv_id := by
        refine NatTrans.ext (funext fun x => FintypeCat.hom_ext _ _ fun b => Subtype.ext ?_)
        exact Classical.choose_spec b.2
      inv_hom_id := by
        refine NatTrans.ext (funext fun x => FintypeCat.hom_ext _ _ fun a => Subtype.ext ?_)
        have hex : ∃ a' : U.obj x, ι.app x a'.1 = ι.app x a.1 := ⟨a, rfl⟩
        exact hinj x (Classical.choose_spec hex) }

/-- The image of a simple `C`-set under any morphism is simple. -/
instance isSimpleCSet_range {S Ω : CSet C} [IsSimpleCSet S] (η : S ⟶ Ω) :
    IsSimpleCSet (SubCSet.range η).toCSet where
  nonempty := nonempty_of_hom (SubCSet.toRange η) IsSimpleCSet.nonempty
  eq_bot_or_eq_top V := by
    let W : SubCSet S :=
      { obj := fun x => Set.ofPred (fun a => (SubCSet.toRange η).app x a ∈ V.obj x)
        map := fun {x y} f a ha => by
          change (SubCSet.toRange η).app y (S.map f a) ∈ V.obj y
          rw [NatTrans.naturality_apply (SubCSet.toRange η) f a]; exact V.map f ha }
    rcases IsSimpleCSet.eq_bot_or_eq_top W with hW | hW
    · left; ext x ⟨b, a, rfl⟩
      refine ⟨fun hb => ?_, fun h => False.elim h⟩
      have ha : a ∈ W.obj x := hb; rw [hW] at ha; exact ha
    · right; ext x ⟨b, a, rfl⟩
      refine ⟨fun _ => trivial, fun _ => ?_⟩
      have ha : a ∈ W.obj x := by rw [hW]; trivial
      exact ha

/-- The socle `csetSocle Ω : SubCSet Ω` of a `C`-set `Ω`, defined componentwise as the union of
all simple sub-`C`-sets of `Ω`. -/
@[expose] def csetSocle (Ω : CSet C) : SubCSet Ω where
  obj x := Set.ofPred (fun a => ∃ U : SimpleSubCSet Ω, a ∈ U.1.obj x)
  map {x y} f a := by rintro ⟨U, ha⟩; exact ⟨U, U.1.map f ha⟩

/-- Membership characterization for `csetSocle Ω`. -/
@[simp] lemma mem_csetSocle (Ω : CSet C) (x : C) (a : Ω.obj x) :
    a ∈ (csetSocle Ω).obj x ↔ ∃ U : SimpleSubCSet Ω, a ∈ U.1.obj x := Iff.rfl

/-- Every simple sub-`C`-set of `Ω` is contained in `csetSocle Ω`. -/
theorem le_csetSocle_of_isSimpleCSet {Ω : CSet C} (U : SubCSet Ω) [IsSimpleCSet U.toCSet] :
    U ≤ csetSocle Ω := fun _ _ ha => ⟨⟨U, inferInstance⟩, ha⟩

/-- A `C`-set `Ω` is semisimple if its socle equals `⊤`. -/
@[mk_iff] class IsSemisimpleCSet (Ω : CSet C) : Prop where
  /-- The socle of a semisimple `C`-set is `⊤`. -/
  socle_eq_top : csetSocle Ω = ⊤

/-- For any semisimple `C`-set `Ω`, `csetSocle Ω = ⊤`. -/
@[simp] theorem csetSocle_eq_top (Ω : CSet C) [IsSemisimpleCSet Ω] : csetSocle Ω = ⊤ :=
  IsSemisimpleCSet.socle_eq_top

/-- Any morphism from a simple `C`-set `S` into `Ω` factors uniquely through `(csetSocle Ω).incl`.
-/
@[expose] def csetSocle.lift {S Ω :
    CSet C} [IsSimpleCSet S] (η : S ⟶ Ω) : S ⟶ (csetSocle Ω).toCSet where
  app x := FintypeCat.homMk (fun a =>
    ⟨η.app x a, ⟨⟨SubCSet.range η, isSimpleCSet_range η⟩, ⟨a, rfl⟩⟩⟩)
  naturality x y f := by ext a; exact Subtype.ext (NatTrans.naturality_apply η f a)

/-- Factoring through `csetSocle Ω` recovers the original morphism upon composing with
`(csetSocle Ω).incl`. -/
@[reassoc (attr := simp)] theorem csetSocle.lift_incl {S Ω : CSet C} [IsSimpleCSet S]
    (η : S ⟶ Ω) : csetSocle.lift η ≫ (csetSocle Ω).incl = η := by rfl

/-- Uniqueness of the factorization of a morphism `S ⟶ Ω` through `(csetSocle Ω).incl`. -/
theorem csetSocle.lift_unique {S Ω : CSet C} [IsSimpleCSet S] (η : S ⟶ Ω)
    (ψ : S ⟶ (csetSocle Ω).toCSet) (h : ψ ≫ (csetSocle Ω).incl = η) :
    ψ = csetSocle.lift η :=
  (cancel_mono (csetSocle Ω).incl).mp (h.trans (csetSocle.lift_incl η).symm)

/-- Canonical bijection `(S ⟶ (csetSocle Ω).toCSet) ≃ (S ⟶ Ω)` for any simple `C`-set `S`. -/
def csetSocle.homEquiv (S Ω : CSet C) [IsSimpleCSet S] :
    (S ⟶ (csetSocle Ω).toCSet) ≃ (S ⟶ Ω) where
  toFun ψ := ψ ≫ (csetSocle Ω).incl
  invFun η := csetSocle.lift η
  left_inv ψ := (csetSocle.lift_unique (ψ ≫ (csetSocle Ω).incl) ψ rfl).symm
  right_inv _ := rfl

@[simp] lemma csetSocle.homEquiv_apply (S Ω : CSet C) [IsSimpleCSet S]
    (ψ : S ⟶ (csetSocle Ω).toCSet) :
    csetSocle.homEquiv S Ω ψ = ψ ≫ (csetSocle Ω).incl := by rfl

@[simp] lemma csetSocle.homEquiv_symm_apply (S Ω : CSet C) [IsSimpleCSet S] (η : S ⟶ Ω) :
    (csetSocle.homEquiv S Ω).symm η = csetSocle.lift η := by rfl

/-- An isomorphism `Ω ≅ Λ` induces an isomorphism `(csetSocle Ω).toCSet ≅ (csetSocle Λ).toCSet`.
-/
def csetSocle.congr {Ω Λ : CSet C} (e : Ω ≅ Λ) :
    (csetSocle Ω).toCSet ≅ (csetSocle Λ).toCSet where
  hom :=
    { app := fun x => FintypeCat.homMk (fun a =>
        ⟨e.hom.app x a.1,
          let ⟨U, ha⟩ := a.2
          ⟨⟨SubCSet.comapIso e U.1,
            @IsSimpleCSet.of_iso _ _ _ _ (SubCSet.comapIsoEquiv e U.1).symm U.2⟩, by
            change e.inv.app x (e.hom.app x a.1) ∈ U.1.obj x
            have hinv : e.inv.app x (e.hom.app x a.1) = a.1 :=
              ConcreteCategory.congr_hom (NatTrans.congr_app e.hom_inv_id x) a.1
            rw [hinv]; exact ha⟩⟩)
      naturality := fun _ _ f => by
        ext a; exact Subtype.ext (NatTrans.naturality_apply e.hom f a.1) }
  inv :=
    { app := fun x => FintypeCat.homMk (fun b =>
        ⟨e.inv.app x b.1,
          let ⟨V, hb⟩ := b.2
          ⟨⟨SubCSet.comapIso e.symm V.1,
            @IsSimpleCSet.of_iso _ _ _ _ (SubCSet.comapIsoEquiv e.symm V.1).symm V.2⟩, by
            change e.hom.app x (e.inv.app x b.1) ∈ V.1.obj x
            have hinv : e.hom.app x (e.inv.app x b.1) = b.1 :=
              ConcreteCategory.congr_hom (NatTrans.congr_app e.inv_hom_id x) b.1
            rw [hinv]; exact hb⟩⟩)
      naturality := fun _ _ f => by
        ext b; exact Subtype.ext (NatTrans.naturality_apply e.inv f b.1) }
  hom_inv_id := by
    ext x a; apply Subtype.ext
    exact ConcreteCategory.congr_hom (NatTrans.congr_app e.hom_inv_id x) a.1
  inv_hom_id := by
    ext x b; apply Subtype.ext
    exact ConcreteCategory.congr_hom (NatTrans.congr_app e.inv_hom_id x) b.1

/-- Semisimplicity is invariant under isomorphism of `C`-sets. -/
theorem IsSemisimpleCSet.of_iso {Ω Λ : CSet C} (e : Ω ≅ Λ) [IsSemisimpleCSet Ω] :
    IsSemisimpleCSet Λ where
  socle_eq_top := by
    ext x b; refine ⟨fun _ => trivial, fun _ => ?_⟩
    have ha : e.inv.app x b ∈ (csetSocle Ω).obj x := by rw [csetSocle_eq_top]; trivial
    have hinv : e.hom.app x (e.inv.app x b) = b :=
      ConcreteCategory.congr_hom (NatTrans.congr_app e.inv_hom_id x) b
    exact hinv ▸ ((csetSocle.congr e).hom.app x ⟨e.inv.app x b, ha⟩).2

/-- Every simple `C`-set is semisimple. -/
instance IsSimpleCSet.to_isSemisimpleCSet (S : CSet C) [IsSimpleCSet S] :
    IsSemisimpleCSet S where
  socle_eq_top :=
    have : IsSimpleCSet (⊤ : SubCSet S).toCSet := IsSimpleCSet.of_iso (SubCSet.topIso S).symm
    top_unique (le_csetSocle_of_isSimpleCSet (⊤ : SubCSet S))

/-- The empty `C`-set is semisimple. -/
instance isSemisimpleCSet_emptyCSet :
    IsSemisimpleCSet (emptyCSet C) where
  socle_eq_top := by ext x a; exact PEmpty.elim a

/-- A finite coproduct of semisimple `C`-sets is semisimple. -/
instance isSemisimpleCSet_sigmaCSet {ι : Type u} [Finite ι] (F : ι → CSet C)
    [∀ i, IsSemisimpleCSet (F i)] : IsSemisimpleCSet (sigmaCSet F) where
  socle_eq_top := by
    ext x ⟨i, a⟩; refine ⟨fun _ => trivial, fun _ => ?_⟩
    have ha : a ∈ (csetSocle (F i)).obj x := by rw [csetSocle_eq_top]; trivial
    obtain ⟨U, haU⟩ := ha
    exact ⟨⟨SubCSet.mapMono (sigmaCSet.iota F i) U.1,
      @IsSimpleCSet.of_iso _ _ _ _ (SubCSet.mapMonoIso (sigmaCSet.iota F i) U.1).symm U.2⟩,
      ⟨⟨a, haU⟩, rfl⟩⟩

/-- A binary coproduct of semisimple `C`-sets is semisimple. -/
instance isSemisimpleCSet_sumCSet (Ω Λ : CSet C) [IsSemisimpleCSet Ω] [IsSemisimpleCSet Λ] :
    IsSemisimpleCSet (sumCSet Ω Λ) where
  socle_eq_top := by
    ext x (a | b) <;> refine ⟨fun _ => trivial, fun _ => ?_⟩
    · have ha : a ∈ (csetSocle Ω).obj x := by rw [csetSocle_eq_top]; trivial
      obtain ⟨U, haU⟩ := ha
      exact ⟨⟨SubCSet.mapMono (sumCSet.inl Ω Λ) U.1,
        @IsSimpleCSet.of_iso _ _ _ _ (SubCSet.mapMonoIso (sumCSet.inl Ω Λ) U.1).symm U.2⟩,
        ⟨⟨a, haU⟩, rfl⟩⟩
    · have hb : b ∈ (csetSocle Λ).obj x := by rw [csetSocle_eq_top]; trivial
      obtain ⟨V, hbV⟩ := hb
      exact ⟨⟨SubCSet.mapMono (sumCSet.inr Ω Λ) V.1,
        @IsSimpleCSet.of_iso _ _ _ _ (SubCSet.mapMonoIso (sumCSet.inr Ω Λ) V.1).symm V.2⟩,
        ⟨⟨b, hbV⟩, rfl⟩⟩

/-- Two simple sub-`C`-sets sharing an element must be equal. -/
theorem simpleSubCSet_eq_of_mem {Ω : CSet C} (U V : SimpleSubCSet Ω) {x : C} {a : Ω.obj x}
    (haU : a ∈ U.1.obj x) (haV : a ∈ V.1.obj x) : U = V := by
  by_contra hne
  have hdisj : U.1 ⊓ V.1 = ⊥ := @disjoint_of_ne_of_isSimpleCSet C _ Ω U.1 V.1 U.2 V.2
    (fun h => hne (Subtype.ext h))
  have hin : a ∈ (⊥ : SubCSet Ω).obj x := hdisj ▸ ⟨haU, haV⟩
  exact hin

private lemma sigma_simpleSubCSet_ext {Ω : CSet C} {U₁ U₂ : SimpleSubCSet Ω} (h : U₁ = U₂)
    {x : C} {a : Ω.obj x} (ha₁ : a ∈ U₁.1.obj x) (ha₂ : a ∈ U₂.1.obj x) :
    (⟨⟨U₁⟩, ⟨a, ha₁⟩⟩ : Σ V : ULift.{u} (SimpleSubCSet Ω), V.down.1.obj x) = ⟨⟨U₂⟩, ⟨a, ha₂⟩⟩ := by
  subst h; rfl

/-- Over a finite category `C`, every `Ω : CSet C` has finitely many simple sub-`C`-sets. -/
instance finite_simpleSubCSet [FinCategory C] (Ω : CSet C) : Finite (SimpleSubCSet Ω) :=
  let _ : Finite (SubCSet Ω) := finite_subCSet Ω
  inferInstance

/-- Internal disjoint decomposition of `csetSocle Ω` into the coproduct of all simple
sub-`C`-sets of `Ω`. -/
noncomputable def csetSocle.sigmaIso [FinCategory C] (Ω : CSet C) :
    sigmaCSet (fun U : ULift.{u} (SimpleSubCSet Ω) => U.down.1.toCSet) ≅
      (csetSocle Ω).toCSet := by
  classical
  refine
    { hom := sigmaCSet.desc (fun U =>
        { app := fun _ => FintypeCat.homMk (fun a => ⟨a.1, ⟨U.down, a.2⟩⟩)
          naturality := fun _ _ _ => rfl })
      inv :=
        { app := fun _ => FintypeCat.homMk (fun a =>
            ⟨⟨Classical.choose a.2⟩, ⟨a.1, Classical.choose_spec a.2⟩⟩)
          naturality := fun x y f => by
            ext a
            have h1 := Classical.choose_spec a.2
            have h2 := Classical.choose_spec ((csetSocle Ω).map f a.2)
            exact sigma_simpleSubCSet_ext
              (simpleSubCSet_eq_of_mem _ _ h2 ((Classical.choose a.2).1.map f h1))
              h2 ((Classical.choose a.2).1.map f h1) }
      hom_inv_id := by
        refine NatTrans.ext (funext fun x => FintypeCat.hom_ext _ _ ?_)
        rintro ⟨⟨U⟩, ⟨a, ha⟩⟩
        have hspec := Classical.choose_spec (⟨U, ha⟩ : a ∈ (csetSocle Ω).obj x)
        exact sigma_simpleSubCSet_ext (simpleSubCSet_eq_of_mem _ _ hspec ha) hspec ha
      inv_hom_id := rfl }

/-- For any finite `C`-set `Ω`, `(csetSocle Ω).toCSet` is semisimple. -/
instance isSemisimpleCSet_csetSocle [FinCategory C] (Ω : CSet C) :
    IsSemisimpleCSet (csetSocle Ω).toCSet :=
  have : ∀ U : ULift.{u} (SimpleSubCSet Ω), IsSimpleCSet U.down.1.toCSet := fun U => U.down.2
  IsSemisimpleCSet.of_iso (csetSocle.sigmaIso Ω)

private def sigmaCSetCongr {ι : Type u} [Finite ι] {F G : ι → CSet C} (e : ∀ i, F i ≅ G i) :
    sigmaCSet F ≅ sigmaCSet G where
  hom := sigmaCSet.desc (fun i => (e i).hom ≫ sigmaCSet.iota G i)
  inv := sigmaCSet.desc (fun i => (e i).inv ≫ sigmaCSet.iota F i)
  hom_inv_id := by
    refine NatTrans.ext (funext fun x => FintypeCat.hom_ext _ _ ?_); rintro ⟨i, a⟩
    exact congrArg (Sigma.mk i)
      (ConcreteCategory.congr_hom (NatTrans.congr_app (e i).hom_inv_id x) a)
  inv_hom_id := by
    refine NatTrans.ext (funext fun x => FintypeCat.hom_ext _ _ ?_); rintro ⟨i, a⟩
    exact congrArg (Sigma.mk i)
      (ConcreteCategory.congr_hom (NatTrans.congr_app (e i).inv_hom_id x) a)

private lemma eqToHom_cset_heq {Ω Λ : CSet C} (h : Ω = Λ) (x : C) (a : Ω.obj x) :
    HEq ((eqToHom h).app x a) a := by
  subst h; rfl

private def sigmaCSetReindex {ι κ : Type u} [Finite ι] [Finite κ] (F : κ → CSet C) (e : ι ≃ κ) :
    sigmaCSet (fun i => F (e i)) ≅ sigmaCSet F where
  hom := sigmaCSet.desc (fun i => sigmaCSet.iota F (e i))
  inv := sigmaCSet.desc (fun k =>
    eqToHom (congrArg F (e.apply_symm_apply k).symm) ≫
      sigmaCSet.iota (fun i => F (e i)) (e.symm k))
  hom_inv_id := by
    refine NatTrans.ext (funext fun x => FintypeCat.hom_ext _ _ ?_); rintro ⟨i, a⟩
    exact Sigma.ext (e.symm_apply_apply i) (eqToHom_cset_heq _ x a)
  inv_hom_id := by
    refine NatTrans.ext (funext fun x => FintypeCat.hom_ext _ _ ?_); rintro ⟨k, a⟩
    exact Sigma.ext (e.apply_symm_apply k) (eqToHom_cset_heq _ x a)

/-- Characterization of semisimplicity: over a finite category, `Ω` is semisimple if and only if
it is isomorphic to a finite coproduct of simple `C`-sets. -/
theorem isSemisimpleCSet_iff_exists_sigma_simple [FinCategory C] (Ω : CSet C) :
    IsSemisimpleCSet Ω ↔
      ∃ (n : ℕ) (F : Fin n → CSet C),
        (∀ i, IsSimpleCSet (F i)) ∧
          _root_.Nonempty (Ω ≅ sigmaCSet (fun i : ULift.{u} (Fin n) => F i.down)) := by
  constructor
  · intro _
    obtain ⟨n, ⟨eFin⟩⟩ := Finite.exists_equiv_fin (SimpleSubCSet Ω)
    let G₁ : ULift.{u} (SimpleSubCSet Ω) → CSet C := fun U => U.down.1.toCSet
    let G₂ : ULift.{u} (Fin n) → CSet C := fun i => (eFin.symm i.down).1.toCSet
    let eUL : ULift.{u} (SimpleSubCSet Ω) ≃ ULift.{u} (Fin n) :=
      { toFun := fun U => ⟨eFin U.down⟩
        invFun := fun i => ⟨eFin.symm i.down⟩
        left_inv := fun ⟨U⟩ => congrArg ULift.up (eFin.symm_apply_apply U)
        right_inv := fun ⟨i⟩ => congrArg ULift.up (eFin.apply_symm_apply i) }
    have eCongr : sigmaCSet G₁ ≅ sigmaCSet (fun U => G₂ (eUL U)) :=
      sigmaCSetCongr fun U => eqToIso
        (congrArg (fun V : SimpleSubCSet Ω => V.1.toCSet) (eFin.symm_apply_apply U.down).symm)
    have eIdx : sigmaCSet G₁ ≅ sigmaCSet G₂ := eCongr.trans (sigmaCSetReindex G₂ eUL)
    have eTop : (csetSocle Ω).toCSet ≅ Ω :=
      (eqToIso (congrArg SubCSet.toCSet (csetSocle_eq_top Ω))).trans (SubCSet.topIso Ω)
    exact ⟨n, fun i => (eFin.symm i).1.toCSet, fun i => (eFin.symm i).2,
      ⟨eTop.symm.trans ((csetSocle.sigmaIso Ω).symm.trans eIdx)⟩⟩
  · rintro ⟨n, F, hF, ⟨e⟩⟩
    exact @IsSemisimpleCSet.of_iso _ _ _ _ e.symm
      (@isSemisimpleCSet_sigmaCSet _ _ _ _ _
        fun i => @IsSimpleCSet.to_isSemisimpleCSet _ _ _ (hF i.down))

/-- Canonical additivity isomorphism
`(csetSocle (sumCSet Ω Λ)).toCSet ≅ sumCSet (csetSocle Ω).toCSet (csetSocle Λ).toCSet`. -/
noncomputable def csetSocle.sumIso (Ω Λ : CSet C) :
    (csetSocle (sumCSet Ω Λ)).toCSet ≅ sumCSet (csetSocle Ω).toCSet (csetSocle Λ).toCSet := by
  classical
  have hsplit : ∀ U : SimpleSubCSet (sumCSet Ω Λ),
      (∃ U₁ : SimpleSubCSet Ω,
        ∀ x (s : Ω.obj x ⊕ Λ.obj x), s ∈ U.1.obj x → ∃ a ∈ U₁.1.obj x, s = Sum.inl a) ∨
      (∃ U₂ : SimpleSubCSet Λ,
        ∀ x (s : Ω.obj x ⊕ Λ.obj x), s ∈ U.1.obj x → ∃ b ∈ U₂.1.obj x, s = Sum.inr b) := by
    intro U
    let W₁ : SubCSet U.1.toCSet :=
      { obj := fun x => Set.ofPred (fun s => ∃ a : Ω.obj x, (s.1 : Ω.obj x ⊕ Λ.obj x) = Sum.inl a)
        map := fun {x y} f s ⟨a, ha⟩ =>
          ⟨Ω.map f a, show (sumCSet Ω Λ).map f s.1 = Sum.inl (Ω.map f a) from ha ▸ rfl⟩ }
    let W₂ : SubCSet U.1.toCSet :=
      { obj := fun x => Set.ofPred (fun s => ∃ b : Λ.obj x, (s.1 : Ω.obj x ⊕ Λ.obj x) = Sum.inr b)
        map := fun {x y} f s ⟨b, hb⟩ =>
          ⟨Λ.map f b, show (sumCSet Ω Λ).map f s.1 = Sum.inr (Λ.map f b) from hb ▸ rfl⟩ }
    let ψ : sumCSet W₁.toCSet W₂.toCSet ⟶ U.1.toCSet := sumCSet.desc W₁.incl W₂.incl
    have hIsoψ : IsIso ψ := by
      rw [NatTrans.isIso_iff_isIso_app]; intro x; rw [ConcreteCategory.isIso_iff_bijective]
      refine ⟨?_, fun s => ?_⟩
      · rintro (⟨s₁, a₁, h₁⟩ | ⟨s₁, b₁, h₁⟩) (⟨s₂, a₂, h₂⟩ | ⟨s₂, b₂, h₂⟩) hs
        · have hs' : s₁ = s₂ := hs; exact congrArg Sum.inl (Subtype.ext hs')
        · exfalso; have hs' : s₁ = s₂ := hs
          cases h₁.symm.trans ((congrArg Subtype.val hs').trans h₂)
        · exfalso; have hs' : s₁ = s₂ := hs
          cases h₁.symm.trans ((congrArg Subtype.val hs').trans h₂)
        · have hs' : s₁ = s₂ := hs; exact congrArg Sum.inr (Subtype.ext hs')
      · rcases h : (s.1 : Ω.obj x ⊕ Λ.obj x) with a | b
        · exact ⟨Sum.inl ⟨s, ⟨a, h⟩⟩, rfl⟩
        · exact ⟨Sum.inr ⟨s, ⟨b, h⟩⟩, rfl⟩
    let eW : U.1.toCSet ≅ sumCSet W₁.toCSet W₂.toCSet := (@asIso _ _ _ _ ψ hIsoψ).symm
    have hind : IsIndecomposableCSet U.1.toCSet :=
      @IsSimpleCSet.to_isIndecomposableCSet _ _ U.1.toCSet U.2
    rcases hind.eq_empty_or_eq_empty W₁.toCSet W₂.toCSet ⟨eW⟩ with h₁ | h₂
    · right
      let V₂ : SubCSet Λ :=
        { obj := fun x => Set.ofPred (fun b => (Sum.inr b : Ω.obj x ⊕ Λ.obj x) ∈ U.1.obj x)
          map := fun f _ hb => U.1.map f hb }
      let ιV₂ : V₂.toCSet ⟶ U.1.toCSet :=
        { app := fun _ => FintypeCat.homMk (fun b => ⟨Sum.inr b.1, b.2⟩)
          naturality := fun _ _ _ => rfl }
      have hIsoV₂ : IsIso ιV₂ := by
        rw [NatTrans.isIso_iff_isIso_app]; intro x; rw [ConcreteCategory.isIso_iff_bijective]
        refine ⟨fun b₁ b₂ hb => Subtype.ext (Sum.inr.inj (Subtype.ext_iff.mp hb)), fun s => ?_⟩
        rcases h : (s.1 : Ω.obj x ⊕ Λ.obj x) with a | b
        · exact False.elim ((h₁ x).false ⟨s, ⟨a, h⟩⟩)
        · exact ⟨⟨b, show (Sum.inr b : Ω.obj x ⊕ Λ.obj x) ∈ U.1.obj x from h ▸ s.2⟩,
            Subtype.ext h.symm⟩
      refine ⟨⟨V₂, @IsSimpleCSet.of_iso _ _ _ _ (@asIso _ _ _ _ ιV₂ hIsoV₂).symm U.2⟩,
        fun x s hs => ?_⟩
      rcases h : s with a | b
      · exact False.elim ((h₁ x).false ⟨⟨s, hs⟩, ⟨a, h⟩⟩)
      · exact ⟨b, show (Sum.inr b : Ω.obj x ⊕ Λ.obj x) ∈ U.1.obj x from h ▸ hs, rfl⟩
    · left
      let V₁ : SubCSet Ω :=
        { obj := fun x => Set.ofPred (fun a => (Sum.inl a : Ω.obj x ⊕ Λ.obj x) ∈ U.1.obj x)
          map := fun f _ ha => U.1.map f ha }
      let ιV₁ : V₁.toCSet ⟶ U.1.toCSet :=
        { app := fun _ => FintypeCat.homMk (fun a => ⟨Sum.inl a.1, a.2⟩)
          naturality := fun _ _ _ => rfl }
      have hIsoV₁ : IsIso ιV₁ := by
        rw [NatTrans.isIso_iff_isIso_app]; intro x; rw [ConcreteCategory.isIso_iff_bijective]
        refine ⟨fun a₁ a₂ ha => Subtype.ext (Sum.inl.inj (Subtype.ext_iff.mp ha)), fun s => ?_⟩
        rcases h : (s.1 : Ω.obj x ⊕ Λ.obj x) with a | b
        · exact ⟨⟨a, show (Sum.inl a : Ω.obj x ⊕ Λ.obj x) ∈ U.1.obj x from h ▸ s.2⟩,
            Subtype.ext h.symm⟩
        · exact False.elim ((h₂ x).false ⟨s, ⟨b, h⟩⟩)
      refine ⟨⟨V₁, @IsSimpleCSet.of_iso _ _ _ _ (@asIso _ _ _ _ ιV₁ hIsoV₁).symm U.2⟩,
        fun x s hs => ?_⟩
      rcases h : s with a | b
      · exact ⟨a, show (Sum.inl a : Ω.obj x ⊕ Λ.obj x) ∈ U.1.obj x from h ▸ hs, rfl⟩
      · exact False.elim ((h₂ x).false ⟨⟨s, hs⟩, ⟨b, h⟩⟩)
  let ι₁ : (csetSocle Ω).toCSet ⟶ (csetSocle (sumCSet Ω Λ)).toCSet :=
    { app := fun _ => FintypeCat.homMk (fun a => ⟨Sum.inl a.1,
        let ⟨U, haU⟩ := a.2
        ⟨⟨SubCSet.mapMono (sumCSet.inl Ω Λ) U.1,
          @IsSimpleCSet.of_iso _ _ _ _ (SubCSet.mapMonoIso (sumCSet.inl Ω Λ) U.1).symm U.2⟩,
          ⟨⟨a.1, haU⟩, rfl⟩⟩⟩)
      naturality := fun _ _ _ => rfl }
  let ι₂ : (csetSocle Λ).toCSet ⟶ (csetSocle (sumCSet Ω Λ)).toCSet :=
    { app := fun _ => FintypeCat.homMk (fun b => ⟨Sum.inr b.1,
        let ⟨V, hbV⟩ := b.2
        ⟨⟨SubCSet.mapMono (sumCSet.inr Ω Λ) V.1,
          @IsSimpleCSet.of_iso _ _ _ _ (SubCSet.mapMonoIso (sumCSet.inr Ω Λ) V.1).symm V.2⟩,
          ⟨⟨b.1, hbV⟩, rfl⟩⟩⟩)
      naturality := fun _ _ _ => rfl }
  let φ : sumCSet (csetSocle Ω).toCSet (csetSocle Λ).toCSet ⟶ (csetSocle (sumCSet Ω Λ)).toCSet :=
    sumCSet.desc ι₁ ι₂
  have hIso : IsIso φ := by
    rw [NatTrans.isIso_iff_isIso_app]; intro x; rw [ConcreteCategory.isIso_iff_bijective]
    refine ⟨?_, ?_⟩
    · rintro (a₁ | b₁) (a₂ | b₂) h
      · exact congrArg Sum.inl (Subtype.ext (Sum.inl.inj (Subtype.ext_iff.mp h)))
      · exfalso; have h' := Subtype.ext_iff.mp h; cases h'
      · exfalso; have h' := Subtype.ext_iff.mp h; cases h'
      · exact congrArg Sum.inr (Subtype.ext (Sum.inr.inj (Subtype.ext_iff.mp h)))
    · rintro ⟨s, U, hs⟩
      rcases hsplit U with ⟨U₁, hU₁⟩ | ⟨U₂, hU₂⟩
      · obtain ⟨a, ha, rfl⟩ := hU₁ x s hs
        exact ⟨Sum.inl ⟨a, ⟨U₁, ha⟩⟩, rfl⟩
      · obtain ⟨b, hb, rfl⟩ := hU₂ x s hs
        exact ⟨Sum.inr ⟨b, ⟨U₂, hb⟩⟩, rfl⟩
  exact (@asIso _ _ _ _ φ hIso).symm

/-- Canonical product socle isomorphism:
`(csetSocle (prodCSet (csetSocle Ω).toCSet (csetSocle Λ).toCSet)).toCSet ≅
(csetSocle (prodCSet Ω Λ)).toCSet`. -/
noncomputable def csetSocle.prodIso (Ω Λ : CSet C) :
    (csetSocle (prodCSet (csetSocle Ω).toCSet (csetSocle Λ).toCSet)).toCSet ≅
      (csetSocle (prodCSet Ω Λ)).toCSet := by
  classical
  let ι : prodCSet (csetSocle Ω).toCSet (csetSocle Λ).toCSet ⟶ prodCSet Ω Λ :=
    prodCSet.lift (prodCSet.fst _ _ ≫ (csetSocle Ω).incl)
      (prodCSet.snd _ _ ≫ (csetSocle Λ).incl)
  have hmono : Mono ι :=
    ⟨fun {Γ} f g h => prodCSet.hom_ext
      ((cancel_mono (csetSocle Ω).incl).mp
        (by simpa [ι] using congrArg (· ≫ prodCSet.fst Ω Λ) h))
      ((cancel_mono (csetSocle Λ).incl).mp
        (by simpa [ι] using congrArg (· ≫ prodCSet.snd Ω Λ) h))⟩
  have hmem : ∀ U : SimpleSubCSet (prodCSet Ω Λ),
      ∀ x (p : (prodCSet Ω Λ).obj x), p ∈ U.1.obj x →
        p.1 ∈ (csetSocle Ω).obj x ∧ p.2 ∈ (csetSocle Λ).obj x := by
    intro U x p hp
    have h₁ : p.1 ∈ (csetSocle Ω).obj x :=
      ⟨⟨SubCSet.range (U.1.incl ≫ prodCSet.fst Ω Λ),
        @isSimpleCSet_range _ _ U.1.toCSet Ω U.2 (U.1.incl ≫ prodCSet.fst Ω Λ)⟩,
        ⟨⟨p, hp⟩, rfl⟩⟩
    have h₂ : p.2 ∈ (csetSocle Λ).obj x :=
      ⟨⟨SubCSet.range (U.1.incl ≫ prodCSet.snd Ω Λ),
        @isSimpleCSet_range _ _ U.1.toCSet Λ U.2 (U.1.incl ≫ prodCSet.snd Ω Λ)⟩,
        ⟨⟨p, hp⟩, rfl⟩⟩
    exact ⟨h₁, h₂⟩
  exact
    { hom :=
        { app := fun _ => FintypeCat.homMk (fun q =>
            ⟨ι.app _ q.1,
              let ⟨V, hq⟩ := q.2
              ⟨⟨SubCSet.mapMono ι V.1,
                @IsSimpleCSet.of_iso _ _ _ _ (SubCSet.mapMonoIso ι V.1).symm V.2⟩,
                ⟨⟨q.1, hq⟩, rfl⟩⟩⟩)
          naturality := fun _ _ f => by
            ext q; exact Subtype.ext (NatTrans.naturality_apply ι f q.1) }
      inv :=
        { app := fun x => FintypeCat.homMk (fun p =>
            let U := Classical.choose p.2
            have hp := Classical.choose_spec p.2
            have hp' := hmem U x p.1 hp
            ⟨(⟨p.1.1, hp'.1⟩, ⟨p.1.2, hp'.2⟩),
              let W : SubCSet (prodCSet (csetSocle Ω).toCSet (csetSocle Λ).toCSet) :=
                { obj := fun y => Set.ofPred (fun q => (q.1.1, q.2.1) ∈ U.1.obj y)
                  map := fun f _ hq => U.1.map f hq }
              have eW : W.toCSet ≅ U.1.toCSet :=
                { hom := { app := fun _ => FintypeCat.homMk (fun q => ⟨(q.1.1.1, q.1.2.1), q.2⟩)
                           naturality := fun _ _ _ => rfl }
                  inv := { app := fun y => FintypeCat.homMk (fun r =>
                             let hr := hmem U y r.1 r.2
                             ⟨(⟨r.1.1, hr.1⟩, ⟨r.1.2, hr.2⟩), r.2⟩)
                           naturality := fun _ _ _ => rfl } }
              ⟨⟨W, @IsSimpleCSet.of_iso _ _ _ _ eW.symm U.2⟩, hp⟩⟩)
          naturality := fun _ _ _ => rfl }
      hom_inv_id := rfl
      inv_hom_id := rfl }

/-- Product socle isomorphism when the right factor is semisimple:
`(csetSocle (prodCSet (csetSocle Ω).toCSet Λ)).toCSet ≅ (csetSocle (prodCSet Ω Λ)).toCSet`. -/
noncomputable def csetSocle.prodLeftIsoOfSemisimple (Ω Λ : CSet C) [IsSemisimpleCSet Λ] :
    (csetSocle (prodCSet (csetSocle Ω).toCSet Λ)).toCSet ≅
      (csetSocle (prodCSet Ω Λ)).toCSet :=
  let eΛ : (csetSocle Λ).toCSet ≅ Λ :=
    (eqToIso (congrArg SubCSet.toCSet (csetSocle_eq_top Λ))).trans (SubCSet.topIso Λ)
  let eProd : prodCSet (csetSocle Ω).toCSet (csetSocle Λ).toCSet ≅
      prodCSet (csetSocle Ω).toCSet Λ :=
    { hom := prodCSet.lift (prodCSet.fst _ _) (prodCSet.snd _ _ ≫ eΛ.hom)
      inv := prodCSet.lift (prodCSet.fst _ _) (prodCSet.snd _ _ ≫ eΛ.inv)
      hom_inv_id := prodCSet.hom_ext rfl (by simp)
      inv_hom_id := prodCSet.hom_ext rfl (by simp) }
  (csetSocle.congr eProd).symm.trans (csetSocle.prodIso Ω Λ)

/-- Product socle isomorphism when the left factor is semisimple:
`(csetSocle (prodCSet Ω (csetSocle Λ).toCSet)).toCSet ≅ (csetSocle (prodCSet Ω Λ)).toCSet`. -/
noncomputable def csetSocle.prodRightIsoOfSemisimple (Ω Λ : CSet C) [IsSemisimpleCSet Ω] :
    (csetSocle (prodCSet Ω (csetSocle Λ).toCSet)).toCSet ≅
      (csetSocle (prodCSet Ω Λ)).toCSet :=
  let eΩ : (csetSocle Ω).toCSet ≅ Ω :=
    (eqToIso (congrArg SubCSet.toCSet (csetSocle_eq_top Ω))).trans (SubCSet.topIso Ω)
  let eProd : prodCSet (csetSocle Ω).toCSet (csetSocle Λ).toCSet ≅
      prodCSet Ω (csetSocle Λ).toCSet :=
    { hom := prodCSet.lift (prodCSet.fst _ _ ≫ eΩ.hom) (prodCSet.snd _ _)
      inv := prodCSet.lift (prodCSet.fst _ _ ≫ eΩ.inv) (prodCSet.snd _ _)
      hom_inv_id := prodCSet.hom_ext (by simp) rfl
      inv_hom_id := prodCSet.hom_ext (by simp) rfl }
  (csetSocle.congr eProd).symm.trans (csetSocle.prodIso Ω Λ)

private theorem generatedSubCSet_isSimpleCSet_of_isGroupoid [IsGroupoid C]
    (Ω : CSet C) (x : C) (a : Ω.obj x) :
    IsSimpleCSet (generatedSubCSet Ω x a).toCSet where
  nonempty := ⟨x, ⟨⟨a, mem_generatedSubCSet_self Ω x a⟩⟩⟩
  eq_bot_or_eq_top V := by
    by_cases hV : V = ⊥
    · exact Or.inl hV
    · right
      obtain ⟨y, ⟨b, α, rfl⟩, hbV⟩ :
          ∃ y : C, ∃ b : (generatedSubCSet Ω x a).obj y, b ∈ V.obj y := by
        by_contra h; push Not at h; apply hV; ext y b
        refine ⟨fun hb => False.elim (h y b hb), fun hbot => False.elim hbot⟩
      have haV : (⟨a, mem_generatedSubCSet_self Ω x a⟩ : (generatedSubCSet Ω x a).obj x) ∈
          V.obj x := by
        have hmap : (generatedSubCSet Ω x a).toCSet.map (inv α)
            ⟨Ω.map α a, ⟨α, rfl⟩⟩ = ⟨a, mem_generatedSubCSet_self Ω x a⟩ := by
          apply Subtype.ext
          change Ω.map (inv α) (Ω.map α a) = a
          rw [← Functor.map_comp_apply, IsIso.hom_inv_id, Functor.map_id_apply]
        exact hmap ▸ V.map (inv α) hbV
      ext z ⟨c, β, rfl⟩
      refine ⟨fun _ => trivial, fun _ => ?_⟩
      exact V.map β haV

/-- Over a groupoid, every finite `C`-set is semisimple. -/
instance isSemisimpleCSet_of_isGroupoid [IsGroupoid C] (Ω : CSet C) :
    IsSemisimpleCSet Ω where
  socle_eq_top := by
    ext x a; refine ⟨fun _ => trivial, fun _ => ?_⟩
    exact ⟨⟨generatedSubCSet Ω x a, generatedSubCSet_isSimpleCSet_of_isGroupoid Ω x a⟩,
      mem_generatedSubCSet_self Ω x a⟩

end SocleAndSemisimplicity

section Witnesses

/-- Non-vacuity witness: over `SingleObj (Equiv.Perm (Fin 3))`, the terminal `CSet` is
semisimple and its socle equals `⊤`. -/
theorem unitCSet_isSemisimpleCSet_singleObj_perm :
    IsSemisimpleCSet (unitCSet (SingleObj (Equiv.Perm (Fin 3)))) :=
  @IsSimpleCSet.to_isSemisimpleCSet _ _ (unitCSet (SingleObj (Equiv.Perm (Fin 3))))
    unitCSet_isSimpleCSet_singleObj_perm.1

end Witnesses

end PaperLib.CategoryTheory
