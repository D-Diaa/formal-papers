module

public import PaperLib.CategoryTheory.Semisimple.Permanence.Serre
public import TauCeti.CategoryTheory.GradedObject
public import TauCeti.CategoryTheory.GradedObject.FiniteSupport

import PaperLib.CategoryTheory.Functor.GradedObject.Single
import PaperLib.CategoryTheory.Linear.GradedObject.SupportHom
import PaperLib.CategoryTheory.Semisimple.Functor
import PaperLib.CategoryTheory.Semisimple.Homological

/-!
# Graded Object Semisimplicity and Infinite-Support Separation

Simple objects and finite semisimplicity in `CategoryTheory.GradedObject β C`: finite-support
graded objects form a finite semisimple Serre subcategory for any grading type `β`, finite grading
types yield finite semisimple `GradedObject β C`, whereas infinite grading types over any finite
semisimple category with a simple object (witnessed concretely by
`GradedObject ℕ (FGModuleCat.{0} ℚ)`) satisfy `SplitMonoCategory` and `SplitEpiCategory` while
failing `TauCeti.IsFiniteSemisimpleCategory`.

## Main declarations

* `CategoryTheory.GradedObject.simple_single_iff`, `CategoryTheory.GradedObject.instSimpleSingle`,
  `CategoryTheory.GradedObject.simple_iff`,
  `CategoryTheory.GradedObject.simple_iff_exists_single_iso`,
  `CategoryTheory.GradedObject.Simple.hasFiniteSupport`,
  `CategoryTheory.GradedObject.hasFiniteSupport_of_iso_biproduct_simples`: simple graded objects
  are supported in a single degree.
* `CategoryTheory.GradedObject.support_X₂_of_shortExact`,
  `CategoryTheory.GradedObject.instIsSerreClassHasFiniteSupport`,
  `Semisimple.Permanence.instIsFiniteSemisimpleCategoryHasFiniteSupport`,
  `Semisimple.Permanence.instIsFiniteSemisimpleCategoryGradedObject`: Serre structure and finite
  semisimplicity for finitely supported and finitely graded objects.
* `CategoryTheory.GradedObject.instSplitMonoCategory`,
  `CategoryTheory.GradedObject.instSplitEpiCategory`,
  `Semisimple.Permanence.instSplitEpiCategoryGradedObject`,
  `Semisimple.Permanence.not_isFiniteSemisimpleCategory_gradedObject`,
  `Semisimple.Permanence.gradedObject_split_and_not_isFiniteSemisimpleCategory`,
  `Semisimple.Permanence.exists_simple_gradedObject_nat_fgModuleCat_rat`,
  `Semisimple.Permanence.not_isFiniteSemisimpleCategory_gradedObject_nat_fgModuleCat_rat`,
  `Semisimple.Permanence.gradedObject_nat_fgModuleCat_rat_separation`: infinite-support separation
  between split-exactness and finite semisimplicity.
-/

public section
open CategoryTheory CategoryTheory.Limits
open scoped ZeroObject

namespace CategoryTheory.GradedObject
open PaperLib.CategoryTheory.GradedObject
universe w v u

private lemma mono_apply_of_mono {β : Type w} {C : Type u} [Category.{v} C] [HasInitial C]
    {X Y : GradedObject β C} (f : X ⟶ Y) (hf : Mono f) (j : β) : Mono (f j) := by
  classical
  refine ⟨fun {Z} g₁ g₂ hg ↦ (singleHomEquiv j Z X).symm.injective <| (cancel_mono f).mp ?_⟩
  rw [← singleHomEquiv_naturality_right_symm, ← singleHomEquiv_naturality_right_symm]
  exact congrArg (singleHomEquiv j Z Y).symm hg

private lemma epi_apply_of_epi {β : Type w} {C : Type u} [Category.{v} C] [HasTerminal C]
    {X Y : GradedObject β C} (f : X ⟶ Y) (hf : Epi f) (j : β) : Epi (f j) := by
  classical
  refine ⟨fun {Z} g₁ g₂ hg ↦ (homCosingleEquiv j Y Z).symm.injective <| (cancel_epi f).mp ?_⟩
  rw [← homCosingleEquiv_naturality_left_symm, ← homCosingleEquiv_naturality_left_symm]
  exact congrArg (homCosingleEquiv j X Z).symm hg

/-- `(single b).obj A` is simple in `GradedObject β C` iff `A` is simple in `C`. -/
@[scoped simp, scoped grind =] theorem simple_single_iff {β : Type w} {C : Type u} [Category.{v} C]
    [HasZeroMorphisms C] [HasZeroObject C] [DecidableEq β] (b : β) (A : C) :
    Simple ((single b).obj A) ↔ Simple A where
  mp _ := by
    have : (single (C := C) b).PreservesMonomorphisms :=
      ⟨fun g _ ↦ ⟨fun {W} _ _ h ↦
        (homSingleEquiv b W _).injective <| (cancel_mono g).mp <| by
          rw [← homSingleEquiv_naturality_right, ← homSingleEquiv_naturality_right, h]⟩⟩
    have : (single (C := C) b).PreservesZeroMorphisms :=
      ⟨fun X Y ↦ (singleHomEquiv b X ((single b).obj Y)).injective (by simp)⟩
    exact (single b).simple_of_simple_obj A
  mpr _ := ⟨fun f hf ↦ by
    have hmono := mono_apply_of_mono f hf
    have : Simple ((single b).obj A b) := Simple.of_iso (singleObjApplyIso b A)
    have hzero_ne : ∀ b', b' ≠ b → IsIso (f b') ∧ f b' = 0 := fun b' hne ↦ by
      have hzb' := isZero_single_obj_apply_of_ne b A hne; have := hmono b'
      exact ⟨(IsZero.of_mono (f b') hzb').isIso hzb' (f b'), hzb'.eq_of_tgt (f b') 0⟩
    refine ⟨fun _ h0 ↦ ?_, fun hne ↦ ?_⟩
    · have := hmono b
      exact (Simple.mono_isIso_iff_nonzero (f b)).mp (isIso_apply_of_isIso f b) (congr_fun h0 b)
    · have : ∀ b', IsIso (f b') := fun b' ↦ by
        by_cases hb' : b' = b
        · subst hb'; have := hmono b'
          refine (Simple.mono_isIso_iff_nonzero (f b')).mpr fun h0 ↦
            hne (hom_ext _ _ fun i ↦ ?_)
          by_cases hi : i = b'
          · subst hi; exact h0
          · exact (hzero_ne i hi).2
        · exact (hzero_ne b' hb').1
      exact isIso_of_isIso_apply f⟩

/-- Placing a simple object in degree `b` yields a simple graded object. -/
scoped instance instSimpleSingle {β : Type w} {C : Type u} [Category.{v} C] [HasZeroMorphisms C]
    [HasZeroObject C] [DecidableEq β] (b : β) (A : C) [Simple A] :
    Simple ((single b).obj A) := (simple_single_iff b A).mpr ‹_›

/-- A graded object `X : GradedObject β C` is simple iff it is simple in a single degree `b : β`
and zero in all degrees `b' ≠ b`. -/
theorem simple_iff {β : Type w} {C : Type u} [Category.{v} C] [HasZeroMorphisms C]
    [HasZeroObject C] (X : GradedObject β C) :
    Simple X ↔ ∃ b : β, Simple (X b) ∧ ∀ b' ≠ b, IsZero (X b') := by
  classical
  refine ⟨fun _ ↦ ?_, fun ⟨b, hSb, hout⟩ ↦ by
    have := hSb; exact Simple.of_iso (singleEvalIsoOfIsZeroOutside b hout).symm⟩
  have ⟨b, hb⟩ : ∃ b : β, ¬ IsZero (X b) := by
    by_contra! hall
    exact Simple.not_isZero X ((IsZero.iff_id_eq_zero X).mpr
      (hom_ext _ _ fun b ↦ (hall b).eq_of_src _ _))
  let u : (single b).obj (X b) ⟶ X := (retractSingleEval b X).i
  have : IsSplitMono u :=
    IsSplitMono.mk' ⟨(retractSingleEval b X).r, (retractSingleEval b X).retract⟩
  have hu : u ≠ 0 := fun h0 ↦ hb <| (IsZero.iff_id_eq_zero (X b)).mpr <| by
    have hub : (retractSingleEval b X).i b = 0 := congr_fun h0 b
    rw [retractSingleEval_i, singleEvalAdjunction_counit_app_eq] at hub
    simpa [hub] using (singleObjApplyIso b (X b)).inv_hom_id.symm
  have : IsIso u := isIso_of_mono_of_ne_zero hu; let e : (single b).obj (X b) ≅ X := asIso u
  exact ⟨b, (simple_single_iff b (X b)).mp (Simple.of_iso e),
    fun b' hne ↦ (isZero_single_obj_apply_of_ne b (X b) hne).of_iso ((eval b').mapIso e).symm⟩

/-- Single-degree essential-image characterization of simple objects in `GradedObject β C`. -/
theorem simple_iff_exists_single_iso {β : Type w} {C : Type u} [Category.{v} C]
    [HasZeroMorphisms C] [HasZeroObject C] [DecidableEq β] (X : GradedObject β C) :
    Simple X ↔ ∃ (b : β) (S : C), Simple S ∧ Nonempty (X ≅ (single b).obj S) := by
  rw [simple_iff]
  refine ⟨fun ⟨b, hSb, hout⟩ ↦
      ⟨b, X b, hSb, ⟨(singleEvalIsoOfIsZeroOutside b hout).symm⟩⟩, ?_⟩
  rintro ⟨b, S, hS, ⟨e⟩⟩
  have := hS; have := Simple.of_iso e; exact (simple_iff X).mp ‹_›

/-- Every simple graded object has finite categorical support. -/
theorem Simple.hasFiniteSupport {β : Type w} {C : Type u} [Category.{v} C] [HasZeroMorphisms C]
    [HasZeroObject C] {X : GradedObject β C} [Simple X] : X.HasFiniteSupport := by
  obtain ⟨b, _, hout⟩ := (simple_iff X).mp ‹_›
  exact (hasFiniteSupport_iff_finite X).mpr <| (Set.finite_singleton b).subset fun b' hb' ↦
    by_contra fun hne ↦ (mem_support X b').mp hb' (hout b' hne)

/-- Any graded object isomorphic to a finite biproduct of simple graded objects has finite
categorical support. -/
theorem hasFiniteSupport_of_iso_biproduct_simples {β : Type w} {C : Type u} [Category.{v} C]
    [Preadditive C] [HasZeroObject C] {ι : Type*} [Finite ι] (f : ι → GradedObject β C)
    [∀ i, Simple (f i)] [HasBiproduct f] {X : GradedObject β C} (e : X ≅ ⨁ f) :
    X.HasFiniteSupport :=
  (hasFiniteSupport_iff_of_iso e).mpr (HasFiniteSupport.biproduct fun _ ↦ Simple.hasFiniteSupport)

/-- The categorical support of the middle term of a short exact sequence of graded objects is the
union of the supports of its outer terms. -/
@[scoped simp] theorem support_X₂_of_shortExact {β : Type w} {C : Type u} [Category.{v} C]
    [Abelian C] {S : ShortComplex (GradedObject β C)} (hS : S.ShortExact) :
    S.X₂.support = S.X₁.support ∪ S.X₃.support := by
  ext b; simp only [Set.mem_union, mem_support]
  have hSb : (S.map (eval b)).ShortExact := hS.map_of_exact (eval b)
  have : Mono (S.f b) := hSb.mono_f; have : Epi (S.g b) := hSb.epi_g
  exact ⟨fun h₂ ↦ by_contra fun h ↦ by
    push Not at h; exact h₂ (hSb.exact.isZero_of_both_isZero h.1 h.2),
    fun | .inl h₁ => fun h₂ ↦ h₁ (IsZero.of_mono (S.f b) h₂)
        | .inr h₃ => fun h₂ ↦ h₃ (IsZero.of_epi (S.g b) h₂)⟩

/-- `GradedObject.HasFiniteSupport` is a Serre class in `GradedObject β C`; hence its full
subcategory is abelian. -/
scoped instance instIsSerreClassHasFiniteSupport {β : Type w} {C : Type u} [Category.{v} C]
    [Abelian C] : ObjectProperty.IsSerreClass (HasFiniteSupport (I := β) (C := C)) where
  exists_zero :=
    ⟨0, isZero_zero _, (hasFiniteSupport_iff_finite _).mpr <| Set.finite_empty.subset fun b hb ↦
      ((mem_support _ b).mp hb ((eval b).map_isZero (isZero_zero _))).elim⟩
  prop_of_mono f hf hY := by
    rw [hasFiniteSupport_iff_finite] at hY ⊢; have hmono := mono_apply_of_mono f hf
    refine hY.subset fun b hb ↦ (mem_support _ b).mpr fun hYb ↦ ?_
    have := hmono b; exact (mem_support _ b).mp hb (IsZero.of_mono (f b) hYb)
  prop_of_epi f hf hX := by
    rw [hasFiniteSupport_iff_finite] at hX ⊢; have hepi := epi_apply_of_epi f hf
    refine hX.subset fun b hb ↦ (mem_support _ b).mpr fun hXb ↦ ?_
    have := hepi b; exact (mem_support _ b).mp hb (IsZero.of_epi (f b) hXb)
  prop_X₂_of_shortExact hS h₁ h₃ := by
    rw [hasFiniteSupport_iff_finite] at h₁ h₃ ⊢
    exact support_X₂_of_shortExact hS ▸ h₁.union h₃

/-- Pointwise split monomorphisms in `GradedObject β C`. -/
scoped instance instSplitMonoCategory {β : Type w} {C : Type u} [Category.{v} C] [HasInitial C]
    [SplitMonoCategory C] : SplitMonoCategory (GradedObject β C) := ⟨fun f hf ↦ by
  have : ∀ b : β, Mono (f b) := mono_apply_of_mono f hf
  have : ∀ b : β, IsSplitMono (f b) := fun b ↦ isSplitMono_of_mono (f b)
  exact IsSplitMono.mk'
    ⟨fun b ↦ retraction (f b), hom_ext _ _ fun b ↦ IsSplitMono.id (f b)⟩⟩

/-- Pointwise split epimorphisms in `GradedObject β C`. -/
scoped instance instSplitEpiCategory {β : Type w} {C : Type u} [Category.{v} C] [HasTerminal C]
    [SplitEpiCategory C] : SplitEpiCategory (GradedObject β C) := ⟨fun f hf ↦ by
  have : ∀ b : β, Epi (f b) := epi_apply_of_epi f hf
  have : ∀ b : β, IsSplitEpi (f b) := fun b ↦ isSplitEpi_of_epi (f b)
  exact IsSplitEpi.mk' ⟨fun b ↦ section_ (f b), hom_ext _ _ fun b ↦ IsSplitEpi.id (f b)⟩⟩

private noncomputable def biproductSingleIso {β : Type w} {C : Type u} [Category.{v} C]
    [Preadditive C] [HasZeroObject C] [HasFiniteBiproducts (GradedObject β C)] [DecidableEq β]
    (X : GradedObject β C) (s : Finset β) (hs : ∀ j ∉ s, IsZero (X j)) :
    (⨁ fun i : s ↦ (single (i : β)).obj (X i)) ≅ X where
  hom := biproduct.desc fun i : s ↦ (singleEvalAdjunction C (i : β)).counit.app X
  inv := biproduct.lift fun i : s ↦ (evalSingleAdjunction C (i : β)).unit.app X
  hom_inv_id := by
    refine biproduct.hom_ext' _ _ fun i ↦ biproduct.hom_ext _ _ fun i' ↦ ?_
    simp only [Category.assoc, biproduct.ι_desc_assoc, biproduct.lift_π, Category.id_comp]
    by_cases h : i = i'
    · subst h; rw [biproduct.ι_π_self]; exact (retractSingleEval (i : β) X).retract
    · rw [biproduct.ι_π_ne _ h]; exact hom_single_eq_zero_of_ne (Subtype.coe_ne_coe.mpr h) _
  inv_hom_id := by
    rw [biproduct.lift_desc]
    apply hom_ext; intro j
    change (eval j).map (∑ i : s,
      (evalSingleAdjunction C (i : β)).unit.app X ≫
        (singleEvalAdjunction C (i : β)).counit.app X) = 𝟙 (X j)
    rw [Functor.map_sum]
    by_cases hj : j ∈ s
    · rw [Fintype.sum_eq_single (⟨j, hj⟩ : s)]
      · simp
      · intro i hi
        have hne : j ≠ (i : β) := fun heq ↦ hi (Subtype.ext heq.symm)
        dsimp
        rw [(isZero_single_obj_apply_of_ne (i : β) (X i) hne).eq_zero_of_tgt
          (((evalSingleAdjunction C (i : β)).unit.app X) j), zero_comp]
    · exact (hs j hj).eq_of_src _ _

private lemma exists_biproduct_single_iso {β : Type w} {C : Type u} [Category.{v} C]
    [Preadditive C] [HasZeroObject C] [HasFiniteBiproducts (GradedObject β C)] [DecidableEq β]
    {X : GradedObject β C} (hX : X.HasFiniteSupport) :
    ∃ (n : ℕ) (idx : Fin n → β) (obj : Fin n → C),
      Nonempty ((⨁ fun k : Fin n ↦ (single (idx k)).obj (obj k)) ≅ X) := by
  obtain ⟨s, hs⟩ := (hasFiniteSupport_iff X).mp hX
  let e : Fin s.card ≃ s := s.equivFin.symm
  let g : s → GradedObject β C := fun i ↦ (single (i : β)).obj (X i)
  exact ⟨s.card, fun k ↦ e k, fun k ↦ X (e k),
    ⟨biproduct.whiskerEquiv (f := fun k ↦ g (e k)) (g := g) e (fun _ ↦ Iso.refl _) ≪≫
      biproductSingleIso X s hs⟩⟩

end CategoryTheory.GradedObject

namespace Semisimple.Permanence
open TauCeti
open scoped CategoryTheory.GradedObject PaperLib.CategoryTheory.GradedObject
section GradedSemisimple
universe w v u

/-- For any grading type `β` and finite semisimple abelian category `C`, the abelian full
subcategory of finitely supported `β`-graded objects in `C` is finite semisimple. -/
noncomputable scoped instance instIsFiniteSemisimpleCategoryHasFiniteSupport
    {β : Type w} {C : Type u} [Category.{v} C] [Abelian C] [IsFiniteSemisimpleCategory C] :
    IsFiniteSemisimpleCategory
      (ObjectProperty.FullSubcategory (GradedObject.HasFiniteSupport (I := β) (C := C))) := by
  classical
  let P : ObjectProperty (GradedObject β C) := GradedObject.HasFiniteSupport
  let _ := Abelian.hasFiniteBiproducts (C := C)
  let _ := Abelian.hasFiniteBiproducts (C := P.FullSubcategory)
  let _ := Abelian.hasFiniteBiproducts (C := GradedObject β C)
  exact ⟨fun X ↦ by
    obtain ⟨n, idx, obj, ⟨e₀⟩⟩ := GradedObject.exists_biproduct_single_iso X.property
    let g : Fin n → P.FullSubcategory := fun k ↦
      ⟨(GradedObject.single (idx k)).obj (obj k), GradedObject.hasFiniteSupport_single _ _⟩
    have hk := fun k ↦ IsFiniteSemisimpleCategory.exists_biproduct_simples (obj k)
    let ι : Fin n → Type := fun k ↦ (hk k).choose
    let _ : ∀ k, Fintype (ι k) := fun k ↦ (hk k).choose_spec.choose
    let f : ∀ k, ι k → C := fun k ↦ (hk k).choose_spec.choose_spec.choose
    have hf : ∀ k i, Simple (f k i) := fun k ↦ (hk k).choose_spec.choose_spec.choose_spec.choose
    let _ : ∀ k, HasBiproduct (f k) :=
      fun k ↦ (hk k).choose_spec.choose_spec.choose_spec.choose_spec.choose
    let ek : ∀ k, obj k ≅ ⨁ f k :=
      fun k ↦ (hk k).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.some
    let fk : ∀ k, ι k → P.FullSubcategory := fun k i ↦
      ⟨(GradedObject.single (idx k)).obj (f k i), GradedObject.hasFiniteSupport_single _ _⟩
    let eg : ∀ k, g k ≅ ⨁ fk k := fun k ↦
      P.isoMk ((GradedObject.single (idx k)).mapIso (ek k) ≪≫
        (GradedObject.single (idx k)).mapBiproduct (f k) ≪≫ (P.ι.mapBiproduct (fk k)).symm)
    exact ⟨Σ k, ι k, inferInstance, fun p ↦ fk p.1 p.2,
      fun p ↦ (P.simple_fullSubcategory_iff _).mpr (by have := hf p.1 p.2; infer_instance),
      inferInstance, ⟨P.isoMk (e₀.symm ≪≫ (P.ι.mapBiproduct g).symm) ≪≫
        biproduct.mapIso eg ≪≫ biproductBiproductIso ι fk⟩⟩⟩

/-- For finite `β` and finite semisimple `C`, `GradedObject β C` is finite semisimple. -/
noncomputable scoped instance instIsFiniteSemisimpleCategoryGradedObject {β : Type w} {C : Type u}
    [Category.{v} C] [Abelian C] [IsFiniteSemisimpleCategory C] [Finite β] :
    IsFiniteSemisimpleCategory (GradedObject β C) := by
  let P : ObjectProperty (GradedObject β C) := GradedObject.HasFiniteSupport
  let _ := Abelian.hasFiniteBiproducts (C := P.FullSubcategory)
  let _ := Abelian.hasFiniteBiproducts (C := GradedObject β C)
  exact ⟨fun X ↦ by
    obtain ⟨ι, hι, f, hf, hbf, ⟨e⟩⟩ := IsFiniteSemisimpleCategory.exists_biproduct_simples
      (⟨X, (GradedObject.hasFiniteSupport_iff_finite X).mpr (Set.toFinite X.support)⟩ :
        P.FullSubcategory)
    let _ := hι; let _ := hf; let _ := hbf
    exact ⟨ι, hι, fun i ↦ (f i).obj, fun i ↦ (P.simple_fullSubcategory_iff (f i)).mp (hf i),
      inferInstance, ⟨P.ι.mapIso e ≪≫ P.ι.mapBiproduct f⟩⟩⟩

/-- Over any finite semisimple abelian category `C` and arbitrary grading type `β`, every
epimorphism in `GradedObject β C` splits. -/
scoped instance instSplitEpiCategoryGradedObject {β : Type w} {C : Type u} [Category.{v} C]
    [Abelian C] [IsFiniteSemisimpleCategory C] : SplitEpiCategory (GradedObject β C) :=
  inferInstance

/-- Over any abelian category `C` possessing at least one simple object and any infinite grading
type `β`, `GradedObject β C` is not finite semisimple. -/
theorem not_isFiniteSemisimpleCategory_gradedObject {β : Type w} {C : Type u} [Category.{v} C]
    [Abelian C] [Infinite β] (hS : ∃ S : C, Simple S) :
    ¬ IsFiniteSemisimpleCategory (GradedObject β C) := by
  intro hss; obtain ⟨S₀, hS₀⟩ := hS; let _ := hS₀
  let Xconst : GradedObject β C := fun _ ↦ S₀
  obtain ⟨ι, hι, f, hf, hbf, ⟨e⟩⟩ :=
    @IsFiniteSemisimpleCategory.exists_biproduct_simples _ _ _ hss Xconst
  let _ := hι; let _ := hf; let _ := hbf
  have hfin : Xconst.support.Finite := (GradedObject.hasFiniteSupport_iff_finite Xconst).mp
    (GradedObject.hasFiniteSupport_of_iso_biproduct_simples f e)
  have huniv : Xconst.support = Set.univ :=
    Set.eq_univ_of_forall fun b ↦ (GradedObject.mem_support Xconst b).mpr (Simple.not_isZero S₀)
  exact Set.infinite_univ (huniv ▸ hfin)

/-- **Infinite-support separation**: for infinite `β` and finite semisimple `C` with a simple
object, all monomorphisms and epimorphisms in `GradedObject β C` split, yet it is not
semisimple. -/
theorem gradedObject_split_and_not_isFiniteSemisimpleCategory {β : Type w} {C : Type u}
    [Category.{v} C] [Abelian C] [IsFiniteSemisimpleCategory C] [Infinite β]
    (hS : ∃ S : C, Simple S) :
    SplitMonoCategory (GradedObject β C) ∧ SplitEpiCategory (GradedObject β C) ∧
      ¬ IsFiniteSemisimpleCategory (GradedObject β C) :=
  ⟨inferInstance, inferInstance, not_isFiniteSemisimpleCategory_gradedObject hS⟩

/-- `GradedObject ℕ (FGModuleCat.{0} ℚ)` contains simple objects. -/
theorem exists_simple_gradedObject_nat_fgModuleCat_rat :
    ∃ X : GradedObject ℕ (FGModuleCat.{0} ℚ), Simple X :=
  ⟨(GradedObject.single 0).obj (FGModuleCat.of ℚ ℚ), inferInstance⟩

/-- `GradedObject ℕ (FGModuleCat.{0} ℚ)` is not finite semisimple. -/
theorem not_isFiniteSemisimpleCategory_gradedObject_nat_fgModuleCat_rat :
    ¬ IsFiniteSemisimpleCategory (GradedObject ℕ (FGModuleCat.{0} ℚ)) :=
  not_isFiniteSemisimpleCategory_gradedObject ⟨_, FGModuleCat.instSimpleSelf ℚ⟩

/-- Concrete counterexample: `GradedObject ℕ (FGModuleCat.{0} ℚ)` has simple objects and split
monomorphisms and epimorphisms, yet fails to be finite semisimple. -/
theorem gradedObject_nat_fgModuleCat_rat_separation :
    (∃ X : GradedObject ℕ (FGModuleCat.{0} ℚ), Simple X) ∧
      SplitMonoCategory (GradedObject ℕ (FGModuleCat.{0} ℚ)) ∧
      SplitEpiCategory (GradedObject ℕ (FGModuleCat.{0} ℚ)) ∧
      ¬ IsFiniteSemisimpleCategory (GradedObject ℕ (FGModuleCat.{0} ℚ)) :=
  ⟨exists_simple_gradedObject_nat_fgModuleCat_rat, inferInstance, inferInstance,
    not_isFiniteSemisimpleCategory_gradedObject_nat_fgModuleCat_rat⟩

end GradedSemisimple
end Semisimple.Permanence
