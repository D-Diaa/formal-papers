module

public import Mathlib.Algebra.Category.FGModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import TauCeti.CategoryTheory.Exact.YonedaExt.TrivialIdeal
public import TauCeti.CategoryTheory.GrothendieckGroup.Abelian
public import TauCeti.CategoryTheory.Preadditive.KrullSchmidt.Basic
public import TauCeti.CategoryTheory.Preadditive.Radical.Basic
public import TauCeti.CategoryTheory.Semisimple.GrothendieckRing

import TauCeti.Algebra.Category.FGModuleCat.Semisimple
import TauCeti.CategoryTheory.Preadditive.KrullSchmidt.Semiperfect

/-!
# Homological Splitting, Krull–Schmidt Radical Vanishing, and Abelian $K_0$ of Semisimple Categories

This module establishes the homological, ring-ideal, Krull–Schmidt, and Grothendieck-group profile
of finite semisimple abelian categories (`TauCeti.IsFiniteSemisimpleCategory`):

1. **Split epimorphisms, projectivity, and split Quillen exact structure**: in a finite semisimple
   abelian category `C`, every epimorphism splits, every object is projective (alongside the
   injectivity instance from `TauCeti.CategoryTheory.Semisimple.Basic`), `C` has enough injectives
   and enough projectives, every short exact sequence splits, the canonical abelian Quillen exact
   structure `TauCeti.ExactStructure.abelian C` coincides with `TauCeti.ExactStructure.split C`,
   and both extension-trivial morphism ideals `projectivelyTrivialIdeal` and
   `injectivelyTrivialIdeal` equal `⊤`.
2. **Krull–Schmidt structure and categorical Jacobson radical criterion**: every finite semisimple
   abelian category is Krull–Schmidt (`TauCeti.IsKrullSchmidt`), simplicity, indecomposability, and
   having a local endomorphism ring are equivalent on all objects, and the categorical Jacobson
   radical (`TauCeti.jacobsonRadical`, `TauCeti.jacobsonRadicalIdeal`) vanishes identically;
   conversely, an arbitrary abelian category is finite semisimple if and only if it is
   Krull–Schmidt and its categorical Jacobson radical vanishes. Concrete `[Nontrivial]` positive and
   negative abelian category witnesses (`FGModuleCat.{0} ℚ`, `FGModuleCat.{0} (ZMod 4)`, and
   `ModuleCat.{0} ℤ`) separate all hypotheses.
3. **Comparison of split and abelian Grothendieck groups**: for an essentially small finite
   semisimple abelian category `C`, the comparison `TauCeti.AbelianK0.fromSplit C` upgrades to an
   additive equivalence `TauCeti.AbelianK0.fromSplitEquiv C` and a `ℤ`-linear equivalence
   `TauCeti.AbelianK0.fromSplitLinearEquiv C`, pushing forward `TauCeti.SplitK0.simpleBasis C` to a
   canonical `ℤ`-basis `TauCeti.AbelianK0.simpleBasis C` indexed by `TauCeti.SimpleClasses C` whose
   coordinates record `TauCeti.simpleMultiplicities` and whose classes classify objects up to
   isomorphism.

## Main declarations

- `TauCeti.IsFiniteSemisimpleCategory.isSplitEpi_of_epi`,
  `TauCeti.IsFiniteSemisimpleCategory.splitEpiCategory`,
  `TauCeti.IsFiniteSemisimpleCategory.projective`,
  `TauCeti.IsFiniteSemisimpleCategory.enoughInjectives`,
  `TauCeti.IsFiniteSemisimpleCategory.enoughProjectives`: split epimorphisms, projectivity, and
  enough injectives/projectives in finite semisimple abelian categories.
- `TauCeti.IsFiniteSemisimpleCategory.nonempty_splitting_of_shortExact`,
  `TauCeti.ExactStructure.abelian_eq_split`,
  `TauCeti.ExactStructure.abelian_projectivelyTrivialIdeal`,
  `TauCeti.ExactStructure.abelian_injectivelyTrivialIdeal`: splitting of short exact sequences,
  coincidence of abelian and split Quillen exact structures, and triviality of `Ext¹`-trivial
  ideals.
- `TauCeti.IsFiniteSemisimpleCategory.isKrullSchmidt`,
  `TauCeti.simple_indecomposable_isLocalRing_end_tfae`,
  `TauCeti.simple_iff_indecomposable`, `TauCeti.simple_iff_isLocalRing_end`: Krull–Schmidt
  instance and equivalence of simple, indecomposable, and local-endomorphism objects.
- `TauCeti.mem_jacobsonRadical_iff_eq_zero`, `TauCeti.jacobsonRadical_eq_bot`,
  `TauCeti.jacobsonRadicalIdeal_eq_bot`,
  `TauCeti.isFiniteSemisimpleCategory_iff_isKrullSchmidt_and_jacobsonRadical_eq_bot`,
  `TauCeti.isFiniteSemisimpleCategory_iff_isKrullSchmidt_and_jacobsonRadicalIdeal_eq_bot`:
  vanishing of the categorical Jacobson radical and characterization of finite semisimplicity.
- `TauCeti.AbelianK0.fromSplitEquiv`, `TauCeti.AbelianK0.fromSplitLinearEquiv`,
  `TauCeti.AbelianK0.bijective_fromSplit`, `TauCeti.AbelianK0.simpleBasis`,
  `TauCeti.AbelianK0.finrank_eq_card`, `TauCeti.AbelianK0.lift_rank_eq_card`,
  `TauCeti.AbelianK0.rank_eq_card`, `TauCeti.AbelianK0.of_eq_of_iff_nonempty_iso`,
  `TauCeti.AbelianK0.of_eq_zero_iff`: comparison isomorphisms, simple basis, rank formulas, and
  isomorphism classification in `AbelianK0 C`.
-/

public section

namespace TauCeti

open CategoryTheory CategoryTheory.Limits

universe w v u

/-! ### Split epimorphisms, projectivity, and split Quillen exact structure -/

section SplitExact

variable {C : Type u} [Category.{v} C] [Abelian C] [IsFiniteSemisimpleCategory C]

namespace IsFiniteSemisimpleCategory

/-- In a finite semisimple abelian category, every short exact sequence admits a splitting because
its left term is injective. -/
theorem nonempty_splitting_of_shortExact {S : ShortComplex C}
    (hS : S.ShortExact) : Nonempty S.Splitting :=
  ⟨hS.splittingOfInjective⟩

/-- In a finite semisimple abelian category, every epimorphism is a split epimorphism. -/
theorem isSplitEpi_of_epi {X Y : C} (p : X ⟶ Y) [Epi p] :
    IsSplitEpi p := by
  have hS : (ShortComplex.mk (kernel.ι p) p (kernel.condition p)).ShortExact :=
    (ExactStructure.abelian_conflation _).mp (ExactStructure.abelian_conflation_of_epi p)
  obtain ⟨s⟩ := nonempty_splitting_of_shortExact hS
  exact IsSplitEpi.mk' ⟨s.s, s.s_g⟩

/-- Every epimorphism of a finite semisimple abelian category splits. -/
instance splitEpiCategory : SplitEpiCategory C :=
  ⟨fun p _ ↦ IsFiniteSemisimpleCategory.isSplitEpi_of_epi p⟩

/-- Every object of a finite semisimple abelian category is projective. -/
instance projective (X : C) : Projective X where
  factors f e _ := by
    have := CategoryTheory.isSplitEpi_of_epi e
    exact ⟨f ≫ section_ e, by simp⟩

/-- Every finite semisimple abelian category has enough injectives, witnessed on each object by its
identity morphism. -/
instance enoughInjectives : EnoughInjectives C where
  presentation X := ⟨{ J := X, f := 𝟙 X }⟩

/-- Every finite semisimple abelian category has enough projectives, witnessed on each object by its
identity morphism. -/
instance enoughProjectives : EnoughProjectives C where
  presentation X := ⟨{ p := X, f := 𝟙 X }⟩

end IsFiniteSemisimpleCategory

variable (C) in
/-- For a finite semisimple abelian category `C`, the canonical abelian Quillen exact structure
coincides with the split Quillen exact structure. -/
theorem ExactStructure.abelian_eq_split :
    ExactStructure.abelian C = ExactStructure.split C := by
  ext S
  simp only [ExactStructure.abelian_conflation, ExactStructure.split_conflation]
  exact ⟨IsFiniteSemisimpleCategory.nonempty_splitting_of_shortExact, fun ⟨s⟩ ↦ s.shortExact⟩

variable (C) in
/-- For a finite semisimple abelian category `C`, the projectively trivial morphism ideal of the
canonical abelian exact structure is the top ideal of all morphisms. -/
@[simp]
theorem ExactStructure.abelian_projectivelyTrivialIdeal :
    (ExactStructure.abelian C).projectivelyTrivialIdeal = ⊤ := by
  rw [ExactStructure.abelian_eq_split, ExactStructure.split_projectivelyTrivialIdeal]

variable (C) in
/-- For a finite semisimple abelian category `C`, the injectively trivial morphism ideal of the
canonical abelian exact structure is the top ideal of all morphisms. -/
@[simp]
theorem ExactStructure.abelian_injectivelyTrivialIdeal :
    (ExactStructure.abelian C).injectivelyTrivialIdeal = ⊤ := by
  rw [ExactStructure.abelian_eq_split, ExactStructure.split_injectivelyTrivialIdeal]

end SplitExact

/-! ### Krull–Schmidt structure, indecomposable objects, and radical semisimplicity criterion -/

private lemma isLocalRing_of_divisionRing {D : Type*} [DivisionRing D] : IsLocalRing D := by
  classical
  exact IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a ↦
    if h : a = 0 then Or.inr (by rw [h, sub_zero]; exact isUnit_one)
    else Or.inl (IsUnit.mk0 a h)

section KrullSchmidtAndRadicalSemisimple

variable {C : Type u} [Category.{v} C] [Abelian C] [IsFiniteSemisimpleCategory C]

namespace IsFiniteSemisimpleCategory

/-- Every finite semisimple abelian category is a Krull–Schmidt category: each object decomposes as
a finite biproduct of simple objects, whose endomorphism rings are division rings by Schur's lemma
and hence local rings. -/
instance isKrullSchmidt [HasFiniteBiproducts C] :
    IsKrullSchmidt C where
  exists_iso_biproduct X := by
    classical
    obtain ⟨ι, hι, f, hf, hbf, ⟨e⟩⟩ := IsFiniteSemisimpleCategory.exists_biproduct_simples X
    let _ := hι
    let _ := hf
    let _ := hbf
    let σ := Fintype.equivFin ι
    let P : Fin (Fintype.card ι) → C := fun i ↦ f (σ.symm i)
    refine ⟨Fintype.card ι, P, fun _ ↦ isLocalRing_of_divisionRing,
      ⟨e ≪≫ (biproduct.mapIso fun j ↦ eqToIso (by simp [P])) ≪≫ biproduct.reindex σ P⟩⟩

end IsFiniteSemisimpleCategory

/-- In a finite semisimple abelian category, an object is simple if and only if it is
indecomposable, if and only if its endomorphism ring is local. -/
theorem simple_indecomposable_isLocalRing_end_tfae (X : C) :
    List.TFAE [Simple X, Indecomposable X, IsLocalRing (End X)] := by
  let _ : HasFiniteBiproducts C := Abelian.hasFiniteBiproducts
  tfae_have 1 → 2 := fun _ ↦ indecomposable_of_simple X
  tfae_have 2 → 3 := (IsKrullSchmidt.indecomposable_iff_isLocalRing_end X).mp
  tfae_have 3 → 2 := (IsKrullSchmidt.indecomposable_iff_isLocalRing_end X).mpr
  tfae_have 2 → 1 := fun hX ↦ by
    obtain ⟨ι, hι, f, hf, hbf, ⟨e⟩⟩ := IsFiniteSemisimpleCategory.exists_biproduct_simples X
    let _ := hι
    let _ := hf
    let _ := hbf
    obtain ⟨i₀⟩ : Nonempty ι := by
      by_contra h
      have : IsEmpty ι := not_nonempty_iff.mp h
      exact hX.1 ((isZero_biproduct_of_isEmpty f).of_iso e)
    classical
    let d : X ≅ f i₀ ⊞ ⨁ fun j : {j : ι // j ≠ i₀} ↦ f j.1 :=
      e ≪≫ biproductSubtypeNeIso f i₀
    rcases hX.2 _ _ d with h0 | h0
    · exact absurd h0 (Simple.not_isZero (f i₀))
    · let ψ : X ≅ f i₀ :=
        { hom := d.hom ≫ biprod.fst
          inv := biprod.inl ≫ d.inv
          hom_inv_id := by
            have htot : (biprod.fst : f i₀ ⊞ ⨁ (fun j : {j : ι // j ≠ i₀} ↦ f j.1) ⟶ f i₀) ≫
                biprod.inl = 𝟙 _ := by
              simpa [h0.eq_of_tgt biprod.snd 0] using biprod.total (X := f i₀)
                (Y := ⨁ fun j : {j : ι // j ≠ i₀} ↦ f j.1)
            rw [Category.assoc, ← Category.assoc biprod.fst, htot, Category.id_comp, d.hom_inv_id]
          inv_hom_id := by simp }
      exact Simple.of_iso ψ
  tfae_finish

/-- In a finite semisimple abelian category, an object is simple if and only if it is
indecomposable. -/
theorem simple_iff_indecomposable (X : C) : Simple X ↔ Indecomposable X :=
  (simple_indecomposable_isLocalRing_end_tfae X).out 1 2

/-- In a finite semisimple abelian category, an object is simple if and only if its endomorphism
ring is a local ring. -/
theorem simple_iff_isLocalRing_end (X : C) : Simple X ↔ IsLocalRing (End X) :=
  (simple_indecomposable_isLocalRing_end_tfae X).out 1 3

/-- In a finite semisimple abelian category, a morphism belongs to the categorical Jacobson radical
if and only if it is zero. -/
@[grind =]
theorem mem_jacobsonRadical_iff_eq_zero {X Y : C} {f : X ⟶ Y} :
    f ∈ jacobsonRadical X Y ↔ f = 0 := by
  refine ⟨fun hf ↦ ?_, fun hf ↦ hf ▸ zero_mem _⟩
  let π := Abelian.factorThruImage f
  let ι := Abelian.image.ι f
  have hfac : π ≫ ι = f := Abelian.image.fac f
  have := CategoryTheory.isSplitEpi_of_epi π
  have := isSplitMono_of_mono ι
  let g : Y ⟶ X := retraction ι ≫ section_ π
  have hfgf : f ≫ g ≫ f = f := by
    calc f ≫ g ≫ f = (π ≫ ι) ≫ (retraction ι ≫ section_ π) ≫ (π ≫ ι) := by rw [hfac]
      _ = π ≫ (ι ≫ retraction ι) ≫ (section_ π ≫ π) ≫ ι := by simp only [Category.assoc]
      _ = f := by rw [IsSplitMono.id, Category.id_comp, IsSplitEpi.id, Category.id_comp, hfac]
  have hu : IsIso (𝟙 X - f ≫ g) := mem_jacobsonRadical_iff_isIso_id_sub_comp_right.mp hf g
  have hzero : (𝟙 X - f ≫ g) ≫ f = 0 := by
    rw [Preadditive.sub_comp, Category.id_comp, Category.assoc, hfgf, sub_self]
  exact (cancel_epi (𝟙 X - f ≫ g)).mp (by simpa using hzero)

/-- In a finite semisimple abelian category, the categorical Jacobson radical between any two
objects vanishes. -/
@[simp]
theorem jacobsonRadical_eq_bot (X Y : C) : jacobsonRadical X Y = ⊥ :=
  AddSubgroup.ext fun _ ↦ mem_jacobsonRadical_iff_eq_zero.trans AddSubgroup.mem_bot.symm

variable (C) in
/-- In a finite semisimple abelian category, the categorical Jacobson radical ideal is `⊥`. -/
@[simp]
theorem jacobsonRadicalIdeal_eq_bot : jacobsonRadicalIdeal C = ⊥ :=
  MorphismIdeal.ext fun X Y f ↦ by
    rw [jacobsonRadicalIdeal_hom, mem_jacobsonRadical_iff_eq_zero, MorphismIdeal.mem_bot]

end KrullSchmidtAndRadicalSemisimple

section RadicalSemisimplicityCriterion

variable {C : Type u} [Category.{v} C] [Abelian C] [HasFiniteBiproducts C]

private lemma simple_of_isLocalRing_end_of_jacobsonRadical_eq_bot [IsKrullSchmidt C]
    (hrad : ∀ X Y : C, jacobsonRadical X Y = ⊥) (P : C) [IsLocalRing (End P)] :
    Simple P := by
  have hP0 : ¬ IsZero P := fun h0 ↦
    one_ne_zero (α := End P) (End.ext ((IsZero.iff_id_eq_zero P).mp h0))
  refine ⟨fun {Y} m _ ↦ ⟨fun hm h0 ↦ ?_, fun hm ↦ ?_⟩⟩
  · have : IsIso m := hm
    exact hP0 (IsZero.of_epi_eq_zero m h0)
  · obtain ⟨n, Q, hQ, ⟨e⟩⟩ := IsKrullSchmidt.exists_iso_biproduct Y
    have hme : e.inv ≫ m ≠ 0 := fun h ↦ hm ((cancel_epi e.inv).mp (by simpa using h))
    obtain ⟨j, hj⟩ : ∃ j, biproduct.ι Q j ≫ e.inv ≫ m ≠ 0 := by
      by_contra! hall
      exact hme (biproduct.hom_ext' _ _ fun j ↦ by simpa using hall j)
    let _ := hQ j
    let h := biproduct.ι Q j ≫ e.inv ≫ m
    have hnotrad : h ∉ jacobsonRadical (Q j) P := by
      rw [hrad, AddSubgroup.mem_bot]
      exact hj
    have hiso : IsIso h := by
      simpa only [mem_jacobsonRadical_iff_not_isIso, not_not] using hnotrad
    have hsec : (inv h ≫ biproduct.ι Q j ≫ e.inv) ≫ m = 𝟙 P := by
      simp [h, Category.assoc]
    have : IsSplitEpi m := IsSplitEpi.mk' ⟨inv h ≫ biproduct.ι Q j ≫ e.inv, hsec⟩
    exact isIso_of_mono_of_isSplitEpi m

variable (C) in
/-- **Krull–Schmidt radical characterization of finite semisimplicity**: an abelian category `C` is
finite semisimple if and only if `C` is Krull–Schmidt and its categorical Jacobson radical vanishes
on all pairs of objects. -/
theorem isFiniteSemisimpleCategory_iff_isKrullSchmidt_and_jacobsonRadical_eq_bot :
    IsFiniteSemisimpleCategory C ↔
      IsKrullSchmidt C ∧ ∀ X Y : C, jacobsonRadical X Y = ⊥ := by
  refine ⟨fun _ ↦ ⟨inferInstance, jacobsonRadical_eq_bot⟩, fun ⟨hKS, hrad⟩ ↦ ⟨fun X ↦ ?_⟩⟩
  obtain ⟨n, P, hP, ⟨e⟩⟩ := hKS.exists_iso_biproduct X
  refine ⟨Fin n, inferInstance, P, fun i ↦ ?_, inferInstance, ⟨e⟩⟩
  let _ := hP i
  exact simple_of_isLocalRing_end_of_jacobsonRadical_eq_bot hrad (P i)

variable (C) in
/-- Ideal-level formulation of
`TauCeti.isFiniteSemisimpleCategory_iff_isKrullSchmidt_and_jacobsonRadical_eq_bot`: an abelian
category `C` is finite semisimple if and only if `C` is Krull–Schmidt and
`jacobsonRadicalIdeal C = ⊥`. -/
theorem isFiniteSemisimpleCategory_iff_isKrullSchmidt_and_jacobsonRadicalIdeal_eq_bot :
    IsFiniteSemisimpleCategory C ↔
      IsKrullSchmidt C ∧ jacobsonRadicalIdeal C = ⊥ := by
  rw [isFiniteSemisimpleCategory_iff_isKrullSchmidt_and_jacobsonRadical_eq_bot]
  refine and_congr_right' ⟨fun h ↦ MorphismIdeal.ext fun X Y f ↦ ?_, fun h X Y ↦ ?_⟩
  · rw [jacobsonRadicalIdeal_hom, h X Y, AddSubgroup.mem_bot, MorphismIdeal.mem_bot]
  · exact AddSubgroup.ext fun f ↦ by
      rw [← jacobsonRadicalIdeal_hom, h, MorphismIdeal.mem_bot, AddSubgroup.mem_bot]

end RadicalSemisimplicityCriterion

/-! ### Concrete `[Nontrivial]` abelian category witnesses -/

section Witnesses

private lemma nontrivial_fgModuleCat (R : Type) [CommRing R] [Nontrivial R] :
    Nontrivial (FGModuleCat.{0} R) :=
  ⟨FGModuleCat.of R PUnit.{1}, FGModuleCat.of R R, fun h ↦ by
    have hzero : IsZero (FGModuleCat.of R PUnit.{1}) :=
      ⟨fun Y ↦ ⟨⟨⟨0⟩, fun f ↦ FGModuleCat.hom_ext
        (LinearMap.ext fun x ↦ Subsingleton.elim x 0 ▸ map_zero f.hom.hom)⟩⟩,
       fun Y ↦ ⟨⟨⟨0⟩, fun f ↦ FGModuleCat.hom_ext
        (LinearMap.ext fun _ ↦ Subsingleton.elim _ _)⟩⟩⟩
    rw [h] at hzero
    have hid : (𝟙 (FGModuleCat.of R R) : FGModuleCat.of R R ⟶ _) = 0 := hzero.eq_of_src _ _
    exact one_ne_zero (congrArg (fun f : FGModuleCat.of R R ⟶ _ ↦ f.hom.hom (1 : R)) hid)⟩

/-- Positive `[Nontrivial]` witness: `FGModuleCat.{0} ℚ` is a nontrivial finite semisimple abelian
category, hence Krull–Schmidt with vanishing categorical Jacobson radical. -/
theorem fgModuleCat_rat_semisimple_krullSchmidt_radical_witness :
    Nontrivial (FGModuleCat.{0} ℚ) ∧ IsFiniteSemisimpleCategory (FGModuleCat.{0} ℚ) ∧
      @IsKrullSchmidt (FGModuleCat.{0} ℚ) _ _ Abelian.hasFiniteBiproducts ∧
      jacobsonRadicalIdeal (FGModuleCat.{0} ℚ) = ⊥ := by
  let _ : HasFiniteBiproducts (FGModuleCat.{0} ℚ) := Abelian.hasFiniteBiproducts
  exact ⟨nontrivial_fgModuleCat ℚ, inferInstance, inferInstance, jacobsonRadicalIdeal_eq_bot _⟩

/-- Negative `[Nontrivial]` witness (Krull–Schmidt with nonzero radical): `FGModuleCat.{0} (ZMod 4)`
is a nontrivial Krull–Schmidt abelian category whose categorical Jacobson radical is nonzero
(witnessed by multiplication by `2` on `ZMod 4`) and which is therefore not finite semisimple. -/
theorem fgModuleCat_zmod_four_krullSchmidt_not_semisimple_witness :
    Nontrivial (FGModuleCat.{0} (ZMod 4)) ∧
      @IsKrullSchmidt (FGModuleCat.{0} (ZMod 4)) _ _ Abelian.hasFiniteBiproducts ∧
      jacobsonRadical (FGModuleCat.of (ZMod 4) (ZMod 4)) (FGModuleCat.of (ZMod 4) (ZMod 4)) ≠ ⊥ ∧
      ¬ IsFiniteSemisimpleCategory (FGModuleCat.{0} (ZMod 4)) := by
  let _ : HasFiniteBiproducts (FGModuleCat.{0} (ZMod 4)) := Abelian.hasFiniteBiproducts
  have _ : Nontrivial (ZMod 4) := ⟨0, 1, by decide⟩
  have hKS : IsKrullSchmidt (FGModuleCat.{0} (ZMod 4)) := by
    have _ : ∀ X : FGModuleCat.{0} (ZMod 4), Module.Finite (ZMod 4) (X ⟶ X) := fun X ↦ by
      have : Module.Finite (ZMod 4) X.obj := (ModuleCat.isFG_iff X.obj).mp X.property
      have : Finite X.obj := Module.finite_of_finite (ZMod 4)
      have : Finite (X ⟶ X) :=
        Finite.of_injective (fun f : X ⟶ X ↦ (f.hom.hom : X.obj → X.obj)) fun _ _ h ↦
          FGModuleCat.hom_ext (LinearMap.ext (congrFun h))
      exact Module.Finite.of_finite
    exact isKrullSchmidt_of_module_finite (ZMod 4)
  let M := FGModuleCat.of (ZMod 4) (ZMod 4)
  have hrad : jacobsonRadical M M ≠ ⊥ := by
    let f : M ⟶ M := FGModuleCat.ofHom (LinearMap.lsmul (ZMod 4) (ZMod 4) (2 : ZMod 4))
    have hf_mem : f ∈ jacobsonRadical M M := by
      refine mem_jacobsonRadical_iff_isIso_id_sub_comp_right.mpr fun g ↦ ?_
      let u : M ⟶ M := 𝟙 M - f ≫ g
      have hux : ∀ y : ZMod 4, u.hom.hom y = (1 - 2 * g.hom.hom 1) * y := fun y ↦ by
        have hgy : g.hom.hom (2 * y) = (2 * y) * g.hom.hom 1 := by
          simpa [smul_eq_mul] using g.hom.hom.map_smul (2 * y) (1 : ZMod 4)
        change y - g.hom.hom (2 * y) = (1 - 2 * g.hom.hom 1) * y
        rw [hgy]
        ring
      have hu2 : u ≫ u = 𝟙 M :=
        FGModuleCat.hom_ext (LinearMap.ext fun x ↦ by
          change u.hom.hom (u.hom.hom x) = x
          rw [hux, hux, ← mul_assoc]
          have hsq : (1 - 2 * g.hom.hom 1) * (1 - 2 * g.hom.hom 1) = 1 := by
            have h4 : (4 : ZMod 4) = 0 := rfl
            calc (1 - 2 * g.hom.hom 1) * (1 - 2 * g.hom.hom 1)
                = 1 - (4 : ZMod 4) * g.hom.hom 1 +
                    (4 : ZMod 4) * (g.hom.hom 1 * g.hom.hom 1) := by ring
              _ = 1 := by rw [h4]; ring
          rw [hsq, one_mul])
      exact ⟨⟨u, hu2, hu2⟩⟩
    have hf_ne : f ≠ 0 := fun h0 ↦ by
      have h2 : (2 : ZMod 4) = 0 :=
        congrArg (fun k : M ⟶ M ↦ k.hom.hom (1 : ZMod 4)) h0
      exact absurd h2 (by decide)
    intro hbot
    rw [hbot, AddSubgroup.mem_bot] at hf_mem
    exact hf_ne hf_mem
  have hnotSS : ¬ IsFiniteSemisimpleCategory (FGModuleCat.{0} (ZMod 4)) := fun hSS ↦
    hrad (@jacobsonRadical_eq_bot _ _ _ hSS M M)
  exact ⟨nontrivial_fgModuleCat (ZMod 4), hKS, hrad, hnotSS⟩

private def endRingEquivInt : End (ModuleCat.of ℤ ℤ) ≃+* ℤ :=
  (ModuleCat.endRingEquiv (ModuleCat.of ℤ ℤ)).trans
    { toFun := fun f ↦ f 1
      invFun := fun c ↦ LinearMap.lsmul ℤ ℤ c
      left_inv := fun f ↦ LinearMap.ext fun x ↦ by
        simpa [smul_eq_mul, mul_comm] using (f.map_smul x (1 : ℤ)).symm
      right_inv := fun c ↦ by simp
      map_mul' := fun f g ↦ by
        have hfg := f.map_smul (g 1) (1 : ℤ)
        simp only [smul_eq_mul, mul_one] at hfg
        change f (g 1) = f 1 * g 1
        rw [hfg, mul_comm]
      map_add' := fun _ _ ↦ rfl }

/-- Negative `[Nontrivial]` witness (failing Krull–Schmidt): `ModuleCat.{0} ℤ` is a nontrivial
abelian category that is neither Krull–Schmidt nor finite semisimple, since `ℤ` is indecomposable
with non-local endomorphism ring `ℤ`. -/
theorem moduleCat_int_not_krullSchmidt_not_semisimple_witness :
    Nontrivial (ModuleCat.{0} ℤ) ∧ ¬ IsKrullSchmidt (ModuleCat.{0} ℤ) ∧
      ¬ IsFiniteSemisimpleCategory (ModuleCat.{0} ℤ) := by
  have hnt : Nontrivial (ModuleCat.{0} ℤ) :=
    ⟨ModuleCat.of ℤ PUnit.{1}, ModuleCat.of ℤ ℤ, fun h ↦ by
      have hzero : IsZero (ModuleCat.of ℤ PUnit.{1}) :=
        ⟨fun Y ↦ ⟨⟨⟨0⟩, fun f ↦ ModuleCat.hom_ext
          (LinearMap.ext fun x ↦ Subsingleton.elim x 0 ▸ map_zero f.hom)⟩⟩,
         fun Y ↦ ⟨⟨⟨0⟩, fun f ↦ ModuleCat.hom_ext
          (LinearMap.ext fun _ ↦ Subsingleton.elim _ _)⟩⟩⟩
      rw [h] at hzero
      have hid : (𝟙 (ModuleCat.of ℤ ℤ) : ModuleCat.of ℤ ℤ ⟶ _) = 0 := hzero.eq_of_src _ _
      exact one_ne_zero (congrArg (fun f : ModuleCat.of ℤ ℤ ⟶ _ ↦ f.hom (1 : ℤ)) hid)⟩
  have hnotKS : ¬ IsKrullSchmidt (ModuleCat.{0} ℤ) := fun hKS ↦ by
    let _ := hKS
    let Z := ModuleCat.of ℤ ℤ
    have hZ_indec : Indecomposable Z := by
      refine indecomposable_of_idempotent_eq_zero_or_id ?_ fun e he ↦ ?_
      · intro h0
        exact one_ne_zero (congrArg (fun f : Z ⟶ Z ↦ f.hom (1 : ℤ)) (h0.eq_of_src (𝟙 Z) 0))
      · have hidem : IsIdempotentElem (endRingEquivInt (End.of e)) := by
          rw [IsIdempotentElem, ← map_mul]
          exact congrArg endRingEquivInt (End.ext he)
        rcases IsIdempotentElem.iff_eq_zero_or_one.mp hidem with h0 | h1
        · exact Or.inl (congrArg End.asHom
            (endRingEquivInt.injective (h0.trans (map_zero _).symm)))
        · exact Or.inr (congrArg End.asHom
            (endRingEquivInt.injective (h1.trans (map_one _).symm)))
    have _ : IsLocalRing (End Z) :=
      (IsKrullSchmidt.indecomposable_iff_isLocalRing_end Z).mp hZ_indec
    have hZloc : IsLocalRing ℤ := endRingEquivInt.isLocalRing
    rcases @IsLocalRing.isUnit_or_isUnit_of_add_one ℤ _ hZloc 3 (-2) (by norm_num) with h3 | h2
    · obtain ⟨u, hu⟩ := h3
      have hinv := u.val_inv
      rw [hu] at hinv
      omega
    · obtain ⟨u, hu⟩ := h2
      have hinv := u.val_inv
      rw [hu] at hinv
      omega
  have hnotSS : ¬ IsFiniteSemisimpleCategory (ModuleCat.{0} ℤ) := fun hSS ↦
    hnotKS ((isFiniteSemisimpleCategory_iff_isKrullSchmidt_and_jacobsonRadical_eq_bot
      (ModuleCat.{0} ℤ)).mp hSS).1
  exact ⟨hnt, hnotKS, hnotSS⟩

end Witnesses

/-! ### Comparison of split and abelian Grothendieck groups -/

namespace AbelianK0

section Semisimple

variable {C : Type u} [Category.{v} C] [Abelian C] [IsFiniteSemisimpleCategory C]

private lemma nonempty_splitting_of_abelian_conflation {S : ShortComplex C}
    (hS : (ExactStructure.abelian C).Conflation S) : Nonempty S.Splitting :=
  IsFiniteSemisimpleCategory.nonempty_splitting_of_shortExact
    ((ExactStructure.abelian_conflation S).mp hS)

variable [EssentiallySmall.{w} C]

variable (C) in
/-- For an essentially small finite semisimple abelian category `C`, the canonical comparison from
split `K₀` to abelian `K₀` as an additive equivalence. -/
noncomputable def fromSplitEquiv : SplitK0 C ≃+ AbelianK0 C :=
  (ExactK0.fromSplitEquiv nonempty_splitting_of_abelian_conflation).trans (toExactK0 C).symm

variable (C) in
/-- Defining formula for `TauCeti.AbelianK0.fromSplitEquiv` through `ExactK0.fromSplitEquiv` and
`AbelianK0.toExactK0`. -/
theorem fromSplitEquiv_def :
    fromSplitEquiv C =
      (ExactK0.fromSplitEquiv fun {S} hS ↦
        IsFiniteSemisimpleCategory.nonempty_splitting_of_shortExact
          ((ExactStructure.abelian_conflation S).mp hS)).trans
        (toExactK0 C).symm :=
  (rfl)

/-- `TauCeti.AbelianK0.fromSplitEquiv` acts by the canonical comparison homomorphism
`TauCeti.AbelianK0.fromSplit`. -/
@[simp]
theorem fromSplitEquiv_apply (x : SplitK0 C) :
    fromSplitEquiv C x = fromSplit C x := by
  induction x using SplitK0.induction_on with
  | zero => simp
  | of X =>
    simp only [fromSplitEquiv, AddEquiv.trans_apply, ExactK0.fromSplitEquiv_apply,
      ExactK0.fromSplit_of, toExactK0_symm_of, fromSplit_of]
  | add a b ha hb => simp [map_add, ha, hb]
  | neg a ha => simp [map_neg, ha]

/-- `TauCeti.AbelianK0.fromSplitEquiv` sends the split class of an object to its abelian class. -/
theorem fromSplitEquiv_of (X : C) :
    fromSplitEquiv C (SplitK0.of X) = of X := by
  simp

/-- The inverse of `TauCeti.AbelianK0.fromSplitEquiv` sends the abelian class of an object to its
split class. -/
@[simp]
theorem fromSplitEquiv_symm_of (X : C) :
    (fromSplitEquiv C).symm (of X) = SplitK0.of X := by
  apply (fromSplitEquiv C).injective
  simp

variable (C) in
/-- For an essentially small finite semisimple abelian category `C`, the canonical comparison
`TauCeti.AbelianK0.fromSplit C : SplitK0 C →+ AbelianK0 C` is bijective. -/
theorem bijective_fromSplit : Function.Bijective (fromSplit C) := by
  have h : (fromSplit C : SplitK0 C → AbelianK0 C) = fromSplitEquiv C :=
    funext fun x ↦ (fromSplitEquiv_apply x).symm
  rw [h]
  exact (fromSplitEquiv C).bijective

variable (C) in
/-- For an essentially small finite semisimple abelian category `C`, the canonical comparison from
split `K₀` to abelian `K₀` as a `ℤ`-linear equivalence. -/
noncomputable def fromSplitLinearEquiv : SplitK0 C ≃ₗ[ℤ] AbelianK0 C :=
  (fromSplitEquiv C).toIntLinearEquiv

variable (C) in
/-- Defining formula for `TauCeti.AbelianK0.fromSplitLinearEquiv`. -/
theorem fromSplitLinearEquiv_def :
    fromSplitLinearEquiv C = (fromSplitEquiv C).toIntLinearEquiv :=
  (rfl)

/-- `TauCeti.AbelianK0.fromSplitLinearEquiv` acts by `TauCeti.AbelianK0.fromSplit`. -/
@[simp]
theorem fromSplitLinearEquiv_apply (x : SplitK0 C) :
    fromSplitLinearEquiv C x = fromSplit C x :=
  fromSplitEquiv_apply x

/-- `TauCeti.AbelianK0.fromSplitLinearEquiv` sends the split class of an object to its abelian
class. -/
theorem fromSplitLinearEquiv_of (X : C) :
    fromSplitLinearEquiv C (SplitK0.of X) = of X := by
  simp

/-- The inverse of `TauCeti.AbelianK0.fromSplitLinearEquiv` sends the abelian class of an object to
its split class. -/
@[simp]
theorem fromSplitLinearEquiv_symm_of (X : C) :
    (fromSplitLinearEquiv C).symm (of X) = SplitK0.of X :=
  fromSplitEquiv_symm_of X

variable (C) in
/-- The classes of the chosen simple representatives form a canonical `ℤ`-basis of `AbelianK0 C`. -/
noncomputable def simpleBasis : Module.Basis (SimpleClasses C) ℤ (AbelianK0 C) :=
  (SplitK0.simpleBasis C).map (fromSplitLinearEquiv C)

variable (C) in
/-- Defining formula for `TauCeti.AbelianK0.simpleBasis` as the pushforward of
`TauCeti.SplitK0.simpleBasis C` along `TauCeti.AbelianK0.fromSplitLinearEquiv C`. -/
theorem simpleBasis_def :
    simpleBasis C = (SplitK0.simpleBasis C).map (fromSplitLinearEquiv C) :=
  (rfl)

/-- Each basis element of `TauCeti.AbelianK0.simpleBasis` is the abelian class of the chosen
representative of its simple class. -/
@[simp]
theorem simpleBasis_apply (S : SimpleClasses C) :
    simpleBasis C S = of S.repr := by
  simp [simpleBasis]

/-- The coordinates of `[X]` in `TauCeti.AbelianK0.simpleBasis` are the simple decomposition
multiplicities of `X`. -/
@[simp]
theorem simpleBasis_repr_of (X : C) :
    (simpleBasis C).repr (of X) = (simpleMultiplicities X).mapRange (↑) Nat.cast_zero := by
  simp [simpleBasis]

/-- In `AbelianK0 C`, the class of a simple object equals the basis vector of its simple class. -/
theorem of_eq_simpleBasis (X : C) [Simple X] :
    (of X : AbelianK0 C) = simpleBasis C (SimpleClasses.classOf X) := by
  rw [simpleBasis_apply, of_congr (SimpleClasses.classOfReprIso X)]

/-- Every object class in `AbelianK0 C` expands as the multiplicity-weighted sum of the classes of
simple representatives. -/
theorem of_eq_sum (X : C) :
    (of X : AbelianK0 C) = (simpleMultiplicities X).sum fun S n ↦ n • of S.repr := by
  rw [← fromSplit_of, SplitK0.of_eq_sum]
  simp [Finsupp.sum, map_sum, map_nsmul]

/-- `AbelianK0 C` of an essentially small finite semisimple abelian category is a free `ℤ`-module.
-/
noncomputable instance instModuleFree : Module.Free ℤ (AbelianK0 C) :=
  .of_basis (simpleBasis C)

/-- When `SimpleClasses C` is finite, `AbelianK0 C` is a finitely generated `ℤ`-module. -/
instance instModuleFinite [Finite (SimpleClasses C)] : Module.Finite ℤ (AbelianK0 C) :=
  .of_basis (simpleBasis C)

variable (C) in
/-- `AbelianK0 C` has finite `ℤ`-rank equal to `Nat.card (SimpleClasses C)` (both sides being `0`
when `SimpleClasses C` is infinite). -/
theorem finrank_eq_card : Module.finrank ℤ (AbelianK0 C) = Nat.card (SimpleClasses C) :=
  Module.finrank_eq_nat_card_basis (simpleBasis C)

variable (C) in
/-- When `SimpleClasses C` is finite, `AbelianK0 C` is a finite free `ℤ`-module of rank
`Fintype.card (SimpleClasses C)`. -/
theorem finrank_eq_fintype_card [Fintype (SimpleClasses C)] :
    Module.finrank ℤ (AbelianK0 C) = Fintype.card (SimpleClasses C) :=
  Module.finrank_eq_card_basis (simpleBasis C)

variable (C) in
/-- Universe-polymorphic cardinal `ℤ`-rank of `AbelianK0 C`, matching the cardinality of
`SimpleClasses C` after lifting universes. -/
theorem lift_rank_eq_card :
    Cardinal.lift.{u} (Module.rank ℤ (AbelianK0 C)) =
      Cardinal.lift.{w} (Cardinal.mk (SimpleClasses C)) :=
  (simpleBasis C).mk_eq_rank.symm

/-- Two objects of an essentially small finite semisimple abelian category have equal classes in
`AbelianK0 C` if and only if they are isomorphic. -/
theorem of_eq_of_iff_nonempty_iso (X Y : C) :
    (of X : AbelianK0 C) = of Y ↔ Nonempty (X ≅ Y) := by
  rw [← fromSplitLinearEquiv_of X, ← fromSplitLinearEquiv_of Y,
    (fromSplitLinearEquiv C).injective.eq_iff, SplitK0.of_eq_of_iff_nonempty_iso]

/-- The class of an object in `AbelianK0 C` vanishes if and only if the object is a zero object. -/
@[simp]
theorem of_eq_zero_iff (X : C) : (of X : AbelianK0 C) = 0 ↔ IsZero X := by
  rw [← fromSplitLinearEquiv_of X,
    map_eq_zero_iff (fromSplitLinearEquiv C) (fromSplitLinearEquiv C).injective,
    SplitK0.of_eq_zero_iff]

end Semisimple

section SameUniverseRank

variable (C : Type u) [Category.{v} C] [Abelian C] [IsFiniteSemisimpleCategory C]
  [EssentiallySmall.{u} C]

/-- Unlifted cardinal `ℤ`-rank formula for `AbelianK0 C` when `C` is essentially `u`-small (in
particular for any small category `C`): `Module.rank ℤ (AbelianK0 C) = #(SimpleClasses C)`. -/
theorem rank_eq_card : Module.rank ℤ (AbelianK0 C) = Cardinal.mk (SimpleClasses C) :=
  (simpleBasis C).mk_eq_rank''.symm

end SameUniverseRank

end AbelianK0

end TauCeti
