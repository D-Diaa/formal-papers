module

public import PaperLib.AlgebraicTopology.Reedy.WeakFactorization.Basic
public import Mathlib.AlgebraicTopology.ModelCategory.Basic

import PaperLib.AlgebraicTopology.Reedy.Orthogonal
import PaperLib.AlgebraicTopology.Reedy.WeakFactorization.Factorization
import PaperLib.AlgebraicTopology.Reedy.WeakFactorization.Lifting
import Mathlib.CategoryTheory.Limits.FunctorCategory.Finite

/-!
# The Reedy Closed Model Structure and Degree-Independence

This module defines the degree-independent Reedy cofibration, fibration, and levelwise
weak-equivalence structures on functor categories `C ⥤ D`, proves direct colimit and inverse limit
weak-factorization-system transport, establishes exact characterizations of Reedy acyclic
cofibrations and Reedy acyclic fibrations, and constructs the Reedy closed model category structure
on `C ⥤ D` (with its direct and inverse specializations and complete degree-independence).

## Main declarations
- `HomotopicalAlgebra.levelwiseCategoryWithWeakEquivalences`,
  `HomotopicalAlgebra.reedyCategoryWithCofibrations`,
  `HomotopicalAlgebra.reedyCategoryWithFibrations`: degree-independent homotopical morphism-class
  structures on `C ⥤ D`.
- `HomotopicalAlgebra.const_map_mem_reedyRight_of_eq_identities`,
  `HomotopicalAlgebra.const_map_mem_reedyLeft_of_eq_identities`,
  `HomotopicalAlgebra.ReedyStructure.reedyLeft_eq_of_prop₁_eq`,
  `HomotopicalAlgebra.ReedyStructure.reedyRight_eq_of_prop₂_eq`: constant-diagram transport and
  one-sided determination of Reedy classes.
- `HomotopicalAlgebra.ReedyStructure.colimMap_mem_of_reedyLeft`,
  `HomotopicalAlgebra.ReedyStructure.limMap_mem_of_reedyRight`,
  `HomotopicalAlgebra.ReedyStructure.reedyLeft_trivialCofibrations_eq`,
  `HomotopicalAlgebra.ReedyStructure.mem_reedyLeft_trivialCofibrations_iff`,
  `HomotopicalAlgebra.ReedyStructure.reedyRight_trivialFibrations_eq`,
  `HomotopicalAlgebra.ReedyStructure.mem_reedyRight_trivialFibrations_iff`: direct colimit and
  inverse limit lifting transport and exact characterizations of Reedy acyclic morphisms.
- `HomotopicalAlgebra.ReedyStructure.modelCategory`,
  `HomotopicalAlgebra.ReedyStructure.modelCategory_eq`,
  `HomotopicalAlgebra.DirectStructure.modelCategory`,
  `HomotopicalAlgebra.InverseStructure.modelCategory`: the Reedy closed model structure on `C ⥤ D`
  and its complete independence from the degree scale and degree function.
-/

open CategoryTheory Limits

@[expose] public section

namespace HomotopicalAlgebra

universe v₁ u₁ v₂ u₂

/-! ### Degree-independent Reedy morphism-class structures on `C ⥤ D` -/

section DegreeIndependentStructures

variable {C : Type u₁} [Category.{v₁} C]

/-- The levelwise weak-equivalence structure on `C ⥤ D`, where `f` is a weak equivalence iff
`f.app x` is a weak equivalence in `D` for every `x : C`. -/
@[instance_reducible]
def levelwiseCategoryWithWeakEquivalences (C : Type u₁) [Category.{v₁} C]
    (D : Type u₂) [Category.{v₂} D] [CategoryWithWeakEquivalences D] :
    CategoryWithWeakEquivalences (C ⥤ D) where
  weakEquivalences := (weakEquivalences D).functorCategory C

/-- Unfolding equation for `levelwiseCategoryWithWeakEquivalences`. -/
lemma levelwiseCategoryWithWeakEquivalences_def (C : Type u₁) [Category.{v₁} C]
    (D : Type u₂) [Category.{v₂} D] [CategoryWithWeakEquivalences D] :
    levelwiseCategoryWithWeakEquivalences C D =
      { weakEquivalences := (weakEquivalences D).functorCategory C } := rfl

/-- The weak equivalences of `levelwiseCategoryWithWeakEquivalences C D` are levelwise weak
equivalences. -/
@[simp] lemma levelwiseCategoryWithWeakEquivalences_weakEquivalences (C : Type u₁)
    [Category.{v₁} C] (D : Type u₂) [Category.{v₂} D] [CategoryWithWeakEquivalences D] :
    (levelwiseCategoryWithWeakEquivalences C D).weakEquivalences =
      (weakEquivalences D).functorCategory C := rfl

/-- The Reedy cofibration structure on `C ⥤ D` associated solely with `W₂ : MorphismProperty C`
(independent of any degree scale or degree function), with `reedyLeft W₂ (cofibrations D)`. -/
@[instance_reducible]
def reedyCategoryWithCofibrations (W₂ : MorphismProperty C) (D : Type u₂) [Category.{v₂} D]
    [CategoryWithCofibrations D] [∀ x : C, HasColimitsOfShape (LatchingCategory W₂ x) D]
    [HasPushouts D] : CategoryWithCofibrations (C ⥤ D) where
  cofibrations := reedyLeft W₂ (cofibrations D)

/-- Unfolding equation for `reedyCategoryWithCofibrations`. -/
lemma reedyCategoryWithCofibrations_def (W₂ : MorphismProperty C) (D : Type u₂) [Category.{v₂} D]
    [CategoryWithCofibrations D] [∀ x : C, HasColimitsOfShape (LatchingCategory W₂ x) D]
    [HasPushouts D] :
    reedyCategoryWithCofibrations W₂ D = { cofibrations := reedyLeft W₂ (cofibrations D) } := rfl

/-- The cofibrations of `reedyCategoryWithCofibrations W₂ D` are `reedyLeft W₂ (cofibrations D)`.
-/
@[simp] lemma reedyCategoryWithCofibrations_cofibrations (W₂ : MorphismProperty C) (D : Type u₂)
    [Category.{v₂} D] [CategoryWithCofibrations D]
    [∀ x : C, HasColimitsOfShape (LatchingCategory W₂ x) D] [HasPushouts D] :
    (reedyCategoryWithCofibrations W₂ D).cofibrations = reedyLeft W₂ (cofibrations D) := rfl

/-- The Reedy fibration structure on `C ⥤ D` associated solely with `W₁ : MorphismProperty C`
(independent of any degree scale or degree function), with `reedyRight W₁ (fibrations D)`. -/
@[instance_reducible]
def reedyCategoryWithFibrations (W₁ : MorphismProperty C) (D : Type u₂) [Category.{v₂} D]
    [CategoryWithFibrations D] [∀ x : C, HasLimitsOfShape (MatchingCategory W₁ x) D]
    [HasPullbacks D] : CategoryWithFibrations (C ⥤ D) where
  fibrations := reedyRight W₁ (fibrations D)

/-- Unfolding equation for `reedyCategoryWithFibrations`. -/
lemma reedyCategoryWithFibrations_def (W₁ : MorphismProperty C) (D : Type u₂) [Category.{v₂} D]
    [CategoryWithFibrations D] [∀ x : C, HasLimitsOfShape (MatchingCategory W₁ x) D]
    [HasPullbacks D] :
    reedyCategoryWithFibrations W₁ D = { fibrations := reedyRight W₁ (fibrations D) } := rfl

/-- The fibrations of `reedyCategoryWithFibrations W₁ D` are `reedyRight W₁ (fibrations D)`. -/
@[simp] lemma reedyCategoryWithFibrations_fibrations (W₁ : MorphismProperty C) (D : Type u₂)
    [Category.{v₂} D] [CategoryWithFibrations D]
    [∀ x : C, HasLimitsOfShape (MatchingCategory W₁ x) D] [HasPullbacks D] :
    (reedyCategoryWithFibrations W₁ D).fibrations = reedyRight W₁ (fibrations D) := rfl

/-- When `W₁ = MorphismProperty.identities C` and `R` respects arrow isomorphisms,
`Functor.const C` sends every morphism in `R` into `reedyRight W₁ R`. -/
theorem const_map_mem_reedyRight_of_eq_identities {D : Type u₂} [Category.{v₂} D]
    {W₁ : MorphismProperty C} (hW₁ : W₁ = MorphismProperty.identities C)
    [∀ x : C, HasLimitsOfShape (MatchingCategory W₁ x) D] [HasPullbacks D]
    {R : MorphismProperty D} [R.RespectsIso] {U V : D} {q : U ⟶ V} (hq : R q) :
    reedyRight W₁ R ((Functor.const C).map q) := by
  subst hW₁; rw [reedyRight_identities_eq]; exact fun _ ↦ hq

/-- When `W₂ = MorphismProperty.identities C` and `L` respects arrow isomorphisms,
`Functor.const C` sends every morphism in `L` into `reedyLeft W₂ L`. -/
theorem const_map_mem_reedyLeft_of_eq_identities {D : Type u₂} [Category.{v₂} D]
    {W₂ : MorphismProperty C} (hW₂ : W₂ = MorphismProperty.identities C)
    [∀ x : C, HasColimitsOfShape (LatchingCategory W₂ x) D] [HasPushouts D]
    {L : MorphismProperty D} [L.RespectsIso] {U V : D} {j : U ⟶ V} (hj : L j) :
    reedyLeft W₂ L ((Functor.const C).map j) := by
  subst hW₂; rw [reedyLeft_identities_eq]; exact fun _ ↦ hj

namespace ReedyStructure

/-- One-sided determination of `reedyLeft`: any two Reedy structures on `C` (possibly over distinct
degree scales `α` and `α'`) sharing `W₁ = W₁'` satisfy `W₂ = W₂'` and give equal `reedyLeft`
classes. -/
theorem reedyLeft_eq_of_prop₁_eq {D : Type u₂} [Category.{v₂} D] [HasPushouts D]
    {W₁ W₂ W₁' W₂' : MorphismProperty C}
    [W₁.IsMultiplicative] [W₂.IsMultiplicative] [W₁'.IsMultiplicative] [W₂'.IsMultiplicative]
    {α : Type*} [LinearOrder α] [OrderBot α] [SuccOrder α] [WellFoundedLT α]
    {α' : Type*} [LinearOrder α'] [OrderBot α'] [SuccOrder α'] [WellFoundedLT α']
    (r : ReedyStructure W₁ W₂ α) (r' : ReedyStructure W₁' W₂' α') (h₁ : W₁ = W₁')
    [∀ x : C, HasColimitsOfShape (LatchingCategory W₂ x) D]
    [∀ x : C, HasColimitsOfShape (LatchingCategory W₂' x) D] (L : MorphismProperty D) :
    reedyLeft W₂ L = reedyLeft W₂' L := by
  have h₂ : W₂ = W₂' := (r.prop₁_eq_iff_prop₂_eq r').mp h₁; subst h₂; rfl

/-- One-sided determination of `reedyRight`: any two Reedy structures on `C` (possibly over distinct
degree scales `α` and `α'`) sharing `W₂ = W₂'` satisfy `W₁ = W₁'` and give equal `reedyRight`
classes. -/
theorem reedyRight_eq_of_prop₂_eq {D : Type u₂} [Category.{v₂} D] [HasPullbacks D]
    {W₁ W₂ W₁' W₂' : MorphismProperty C}
    [W₁.IsMultiplicative] [W₂.IsMultiplicative] [W₁'.IsMultiplicative] [W₂'.IsMultiplicative]
    {α : Type*} [LinearOrder α] [OrderBot α] [SuccOrder α] [WellFoundedLT α]
    {α' : Type*} [LinearOrder α'] [OrderBot α'] [SuccOrder α'] [WellFoundedLT α']
    (r : ReedyStructure W₁ W₂ α) (r' : ReedyStructure W₁' W₂' α') (h₂ : W₂ = W₂')
    [∀ x : C, HasLimitsOfShape (MatchingCategory W₁ x) D]
    [∀ x : C, HasLimitsOfShape (MatchingCategory W₁' x) D] (R : MorphismProperty D) :
    reedyRight W₁ R = reedyRight W₁' R := by
  have h₁ : W₁ = W₁' := (r.prop₁_eq_iff_prop₂_eq r').mpr h₂; subst h₁; rfl

end ReedyStructure

end DegreeIndependentStructures

/-! ### Direct colimit / inverse limit WFS transport and Reedy acyclic characterizations -/

namespace ReedyStructure

section AcyclicAndModelStructure

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  {W₁ W₂ : MorphismProperty C} [W₁.IsMultiplicative] [W₂.IsMultiplicative]
  {α : Type*} [LinearOrder α] [OrderBot α] [SuccOrder α] [WellFoundedLT α]

/-- Over a Reedy category with `W₁ = MorphismProperty.identities C`, for any weak factorization
system `(L, R)` on `D`, `colimMap` carries every morphism in `reedyLeft W₂ L` into `L`. -/
theorem colimMap_mem_of_reedyLeft (r : ReedyStructure W₁ W₂ α)
    (hW₁ : W₁ = MorphismProperty.identities C)
    [∀ x : C, HasColimitsOfShape (LatchingCategory W₂ x) D] [HasColimitsOfShape C D]
    [HasPushouts D] [HasPullbacks D] [HasTerminal D]
    {L R : MorphismProperty D} [L.IsWeakFactorizationSystem R]
    {A B : C ⥤ D} {i : A ⟶ B} (hi : reedyLeft W₂ L i) : L (colimMap i) := by
  subst hW₁
  have : ∀ x : C, HasLimitsOfShape (MatchingCategory (MorphismProperty.identities C) x) D :=
    hasLimitsOfShape_matchingCategory_identities
  have : R.RespectsIso := MorphismProperty.rlp_eq_of_wfs L R ▸ inferInstance
  rw [← MorphismProperty.llp_eq_of_wfs L R]; intro U V q hq
  let qC := (Functor.const C).map q
  have hqC : reedyRight (MorphismProperty.identities C) R qC :=
    const_map_mem_reedyRight_of_eq_identities rfl hq
  have := r.hasLiftingProperty_of_reedyLeft_of_reedyRight
    (fun i₀ p₀ ↦ MorphismProperty.hasLiftingProperty_of_wfs i₀ p₀) hi hqC
  refine ⟨fun {f g} sq ↦ ?_⟩
  let fC : A ⟶ (Functor.const C).obj U :=
    { app := fun x ↦ colimit.ι A x ≫ f
      naturality := fun _ _ k ↦ (colimit.w_assoc A k f).trans (Category.comp_id _).symm }
  let gC : B ⟶ (Functor.const C).obj V :=
    { app := fun x ↦ colimit.ι B x ≫ g
      naturality := fun _ _ k ↦ (colimit.w_assoc B k g).trans (Category.comp_id _).symm }
  have hsqC : CommSq fC i qC gC := ⟨by
    ext x; dsimp [fC, gC, qC]; rw [Category.assoc, sq.w, ← ι_colimMap_assoc]⟩
  exact ⟨⟨⟨colimit.desc B ⟨U, hsqC.lift⟩,
    colimit.hom_ext fun x ↦ by
      rw [ι_colimMap_assoc, colimit.ι_desc]; exact congr_app hsqC.fac_left x,
    colimit.hom_ext fun x ↦ by
      rw [colimit.ι_desc_assoc]; exact congr_app hsqC.fac_right x⟩⟩⟩

/-- Over a Reedy category with `W₂ = MorphismProperty.identities C`, for any weak factorization
system `(L, R)` on `D`, `limMap` carries every morphism in `reedyRight W₁ R` into `R`. -/
theorem limMap_mem_of_reedyRight (r : ReedyStructure W₁ W₂ α)
    (hW₂ : W₂ = MorphismProperty.identities C)
    [∀ x : C, HasLimitsOfShape (MatchingCategory W₁ x) D] [HasLimitsOfShape C D]
    [HasPushouts D] [HasPullbacks D] [HasInitial D]
    {L R : MorphismProperty D} [L.IsWeakFactorizationSystem R]
    {X Y : C ⥤ D} {p : X ⟶ Y} (hp : reedyRight W₁ R p) : R (limMap p) := by
  subst hW₂
  have : ∀ x : C, HasColimitsOfShape (LatchingCategory (MorphismProperty.identities C) x) D :=
    hasColimitsOfShape_latchingCategory_identities
  have : L.RespectsIso := MorphismProperty.llp_eq_of_wfs L R ▸ inferInstance
  rw [← MorphismProperty.rlp_eq_of_wfs L R]; intro U V j hj
  let jC := (Functor.const C).map j
  have hjC : reedyLeft (MorphismProperty.identities C) L jC :=
    const_map_mem_reedyLeft_of_eq_identities rfl hj
  have := r.hasLiftingProperty_of_reedyLeft_of_reedyRight
    (fun i₀ p₀ ↦ MorphismProperty.hasLiftingProperty_of_wfs i₀ p₀) hjC hp
  refine ⟨fun {f g} sq ↦ ?_⟩
  let fC : (Functor.const C).obj U ⟶ X :=
    { app := fun x ↦ f ≫ limit.π X x
      naturality := fun _ _ k ↦ (Category.id_comp _).trans (by rw [Category.assoc, limit.w]) }
  let gC : (Functor.const C).obj V ⟶ Y :=
    { app := fun x ↦ g ≫ limit.π Y x
      naturality := fun _ _ k ↦ (Category.id_comp _).trans (by rw [Category.assoc, limit.w]) }
  have hsqC : CommSq fC jC p gC := ⟨by
    ext x; dsimp [fC, gC, jC]
    rw [Category.assoc, ← limMap_π, ← Category.assoc, sq.w, Category.assoc]⟩
  exact ⟨⟨⟨limit.lift X ⟨V, hsqC.lift⟩,
    limit.hom_ext fun x ↦ by rw [Category.assoc, limit.lift_π]; exact congr_app hsqC.fac_left x,
    limit.hom_ext fun x ↦ by
      rw [Category.assoc, limMap_π, ← Category.assoc, limit.lift_π]
      exact congr_app hsqC.fac_right x⟩⟩⟩

/-- Exact characterization of Reedy acyclic cofibrations on `C ⥤ D`:
`reedyLeft W₂ (trivialCofibrations D) = reedyLeft W₂ (cofibrations D) ⊓ W^C`. -/
theorem reedyLeft_trivialCofibrations_eq (r : ReedyStructure W₁ W₂ α) [ModelCategory D]
    [∀ x : C, HasColimitsOfShape (LatchingCategory W₂ x) D] :
    reedyLeft W₂ (trivialCofibrations D) =
      reedyLeft W₂ (cofibrations D) ⊓ (weakEquivalences D).functorCategory C := by
  refine le_antisymm (le_inf (reedyLeft_monotone (trivialCofibrations_sub_cofibrations D))
    ((r.reedyLeft_le_functorCategory (trivialCofibrations D) (fibrations D)).trans
      fun _ _ _ h x ↦ (trivialCofibrations_sub_weakEquivalences D) _ (h x))) ?_
  intro A B i ⟨hi_cof, hi_weq⟩ x
  refine (InvImage.wf r.deg wellFounded_lt).induction
    (C := fun z ↦ trivialCofibrations D (relativeLatchingMap W₂ i z)) x fun x ih ↦ ?_
  let J := LatchingCategory W₂ x
  have : ∀ u : J, HasColimitsOfShape (LatchingCategory (⊤ : MorphismProperty J) u) D :=
    fun u ↦ r.hasColimitsOfShape_iteratedLatching u
  let iJ := Functor.whiskerLeft (latchingProj W₂ x) i
  have hiJ : reedyLeft (⊤ : MorphismProperty J) (trivialCofibrations D) iJ := fun u ↦
    ((trivialCofibrations D).arrow_mk_iso_iff (r.relativeLatchingArrowIsoIterated i u)).mpr
      (ih u.obj.left (r.latching_deg_lt u))
  have hLi : trivialCofibrations D (latchingObjMap W₂ i x) :=
    (r.latchingDirectStructure x).toReedyStructure.colimMap_mem_of_reedyLeft rfl
      (R := fibrations D) hiJ
  have : Cofibration (latchingObjMap W₂ i x) := (cofibration_iff _).mpr hLi.1
  have : WeakEquivalence (latchingObjMap W₂ i x) := (weakEquivalence_iff _).mpr hLi.2
  have : WeakEquivalence (i.app x) := (weakEquivalence_iff _).mpr (hi_weq x)
  have : WeakEquivalence (relativeLatchingMap W₂ i x) :=
    weakEquivalence_of_precomp_of_fac (inl_relativeLatchingMap W₂ i x)
  exact ⟨hi_cof x, (weakEquivalence_iff _).mp this⟩

/-- Pointwise membership equivalence for `reedyLeft W₂ (trivialCofibrations D)`. -/
theorem mem_reedyLeft_trivialCofibrations_iff (r : ReedyStructure W₁ W₂ α) [ModelCategory D]
    [∀ x : C, HasColimitsOfShape (LatchingCategory W₂ x) D] {A B : C ⥤ D} (i : A ⟶ B) :
    reedyLeft W₂ (trivialCofibrations D) i ↔
      reedyLeft W₂ (cofibrations D) i ∧ (weakEquivalences D).functorCategory C i := by
  rw [r.reedyLeft_trivialCofibrations_eq]; rfl

/-- Exact characterization of Reedy acyclic fibrations on `C ⥤ D`:
`reedyRight W₁ (trivialFibrations D) = reedyRight W₁ (fibrations D) ⊓ W^C`. -/
theorem reedyRight_trivialFibrations_eq (r : ReedyStructure W₁ W₂ α) [ModelCategory D]
    [∀ x : C, HasLimitsOfShape (MatchingCategory W₁ x) D] :
    reedyRight W₁ (trivialFibrations D) =
      reedyRight W₁ (fibrations D) ⊓ (weakEquivalences D).functorCategory C := by
  refine le_antisymm (le_inf (reedyRight_monotone (trivialFibrations_sub_fibrations D))
    ((r.reedyRight_le_functorCategory (cofibrations D) (trivialFibrations D)).trans
      fun _ _ _ h x ↦ (trivialFibrations_sub_weakEquivalences D) _ (h x))) ?_
  intro X Y p ⟨hp_fib, hp_weq⟩ x
  refine (InvImage.wf r.deg wellFounded_lt).induction
    (C := fun z ↦ trivialFibrations D (relativeMatchingMap W₁ p z)) x fun x ih ↦ ?_
  let J := MatchingCategory W₁ x
  have : ∀ v : J, HasLimitsOfShape (MatchingCategory (⊤ : MorphismProperty J) v) D :=
    fun v ↦ r.hasLimitsOfShape_iteratedMatching v
  let pJ := Functor.whiskerLeft (matchingProj W₁ x) p
  have hpJ : reedyRight (⊤ : MorphismProperty J) (trivialFibrations D) pJ := fun v ↦
    ((trivialFibrations D).arrow_mk_iso_iff (r.relativeMatchingArrowIsoIterated p v)).mpr
      (ih v.obj.right (r.matching_deg_lt v))
  have hMp : trivialFibrations D (matchingObjMap W₁ p x) :=
    (r.matchingInverseStructure x).toReedyStructure.limMap_mem_of_reedyRight rfl
      (L := cofibrations D) hpJ
  have : Fibration (matchingObjMap W₁ p x) := (fibration_iff _).mpr hMp.1
  have : WeakEquivalence (matchingObjMap W₁ p x) := (weakEquivalence_iff _).mpr hMp.2
  have : WeakEquivalence (p.app x) := (weakEquivalence_iff _).mpr (hp_weq x)
  have : WeakEquivalence (relativeMatchingMap W₁ p x) :=
    weakEquivalence_of_postcomp_of_fac (relativeMatchingMap_snd W₁ p x)
  exact ⟨hp_fib x, (weakEquivalence_iff _).mp this⟩

/-- Pointwise membership equivalence for `reedyRight W₁ (trivialFibrations D)`. -/
theorem mem_reedyRight_trivialFibrations_iff (r : ReedyStructure W₁ W₂ α) [ModelCategory D]
    [∀ x : C, HasLimitsOfShape (MatchingCategory W₁ x) D] {X Y : C ⥤ D} (p : X ⟶ Y) :
    reedyRight W₁ (trivialFibrations D) p ↔
      reedyRight W₁ (fibrations D) p ∧ (weakEquivalences D).functorCategory C p := by
  rw [r.reedyRight_trivialFibrations_eq]; rfl

/-! ### The Reedy closed model category structure on `C ⥤ D` -/

private local instance {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    (W : MorphismProperty D) [W.IsStableUnderComposition] :
    (W.functorCategory C).IsStableUnderComposition where
  comp_mem f g hf hg x := W.comp_mem (f.app x) (g.app x) (hf x) (hg x)

private local instance {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    (W W' : MorphismProperty D) [W.HasOfPostcompProperty W'] :
    (W.functorCategory C).HasOfPostcompProperty (W'.functorCategory C) where
  of_postcomp f g hg hfg x := W.of_postcomp (f.app x) (g.app x) (hg x) (hfg x)

private local instance {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    (W W' : MorphismProperty D) [W.HasOfPrecompProperty W'] :
    (W.functorCategory C).HasOfPrecompProperty (W'.functorCategory C) where
  of_precomp f g hf hfg x := W.of_precomp (f.app x) (g.app x) (hf x) (hfg x)

private local instance {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    (W : MorphismProperty D) [W.HasTwoOutOfThreeProperty] :
    (W.functorCategory C).HasTwoOutOfThreeProperty where

/-- The Reedy closed model category structure on `C ⥤ D` associated with a Reedy structure `r`
and a closed model category `D` admitting latching colimits and matching limits, having levelwise
weak equivalences, Reedy cofibrations, and Reedy fibrations. -/
@[instance_reducible]
noncomputable def modelCategory (r : ReedyStructure W₁ W₂ α) (D : Type u₂) [Category.{v₂} D]
    [ModelCategory D] [∀ x : C, HasColimitsOfShape (LatchingCategory W₂ x) D]
    [∀ x : C, HasLimitsOfShape (MatchingCategory W₁ x) D] : ModelCategory (C ⥤ D) where
  categoryWithFibrations := reedyCategoryWithFibrations W₁ D
  categoryWithCofibrations := reedyCategoryWithCofibrations W₂ D
  categoryWithWeakEquivalences := levelwiseCategoryWithWeakEquivalences C D
  cm1a := by infer_instance
  cm1b := by infer_instance
  cm2 := by exact inferInstanceAs ((weakEquivalences D).functorCategory C).HasTwoOutOfThreeProperty
  cm3a := inferInstanceAs ((weakEquivalences D).functorCategory C).IsStableUnderRetracts
  cm3b := inferInstanceAs (reedyRight W₁ (fibrations D)).IsStableUnderRetracts
  cm3c := inferInstanceAs (reedyLeft W₂ (cofibrations D)).IsStableUnderRetracts
  cm4a i p hi_cof hi_weq hp_fib := by
    exact r.hasLiftingProperty_of_reedyLeft_of_reedyRight
      (fun i₀ p₀ ↦ MorphismProperty.hasLiftingProperty_of_wfs i₀ p₀)
      ((r.mem_reedyLeft_trivialCofibrations_iff i).mpr ⟨hi_cof.mem, hi_weq.mem⟩) hp_fib.mem
  cm4b i p hi_cof hp_fib hp_weq := by
    exact r.hasLiftingProperty_of_reedyLeft_of_reedyRight
      (fun i₀ p₀ ↦ MorphismProperty.hasLiftingProperty_of_wfs i₀ p₀) hi_cof.mem
      ((r.mem_reedyRight_trivialFibrations_iff p).mpr ⟨hp_fib.mem, hp_weq.mem⟩)
  cm5a := by
    change MorphismProperty.HasFactorization
      (reedyLeft W₂ (cofibrations D) ⊓ (weakEquivalences D).functorCategory C)
      (reedyRight W₁ (fibrations D))
    rw [← r.reedyLeft_trivialCofibrations_eq]
    exact r.hasFactorization_reedyLeft_reedyRight (trivialCofibrations D) (fibrations D)
  cm5b := by
    change MorphismProperty.HasFactorization
      (reedyLeft W₂ (cofibrations D))
      (reedyRight W₁ (fibrations D) ⊓ (weakEquivalences D).functorCategory C)
    rw [← r.reedyRight_trivialFibrations_eq]
    exact r.hasFactorization_reedyLeft_reedyRight (cofibrations D) (trivialFibrations D)

/-- The fibration structure of `r.modelCategory D` is `reedyCategoryWithFibrations W₁ D`. -/
@[simp] lemma modelCategory_categoryWithFibrations (r : ReedyStructure W₁ W₂ α) (D : Type u₂)
    [Category.{v₂} D] [ModelCategory D] [∀ x : C, HasColimitsOfShape (LatchingCategory W₂ x) D]
    [∀ x : C, HasLimitsOfShape (MatchingCategory W₁ x) D] :
    (r.modelCategory D).categoryWithFibrations = reedyCategoryWithFibrations W₁ D := rfl

/-- The cofibration structure of `r.modelCategory D` is `reedyCategoryWithCofibrations W₂ D`. -/
@[simp] lemma modelCategory_categoryWithCofibrations (r : ReedyStructure W₁ W₂ α) (D : Type u₂)
    [Category.{v₂} D] [ModelCategory D] [∀ x : C, HasColimitsOfShape (LatchingCategory W₂ x) D]
    [∀ x : C, HasLimitsOfShape (MatchingCategory W₁ x) D] :
    (r.modelCategory D).categoryWithCofibrations = reedyCategoryWithCofibrations W₂ D := rfl

/-- The weak-equivalence structure of `r.modelCategory D` is
`levelwiseCategoryWithWeakEquivalences C D`. -/
@[simp] lemma modelCategory_categoryWithWeakEquivalences (r : ReedyStructure W₁ W₂ α) (D : Type u₂)
    [Category.{v₂} D] [ModelCategory D] [∀ x : C, HasColimitsOfShape (LatchingCategory W₂ x) D]
    [∀ x : C, HasLimitsOfShape (MatchingCategory W₁ x) D] :
    (r.modelCategory D).categoryWithWeakEquivalences =
      levelwiseCategoryWithWeakEquivalences C D := rfl

/-- Complete degree-independence of the Reedy model category structure: any two Reedy structures
`r : ReedyStructure W₁ W₂ α` and `r' : ReedyStructure W₁ W₂ α'` for `(W₁, W₂)` (even over distinct
well-ordered degree scales `α` and `α'`) induce the exact same `ModelCategory (C ⥤ D)` instance. -/
theorem modelCategory_eq {α' : Type*} [LinearOrder α'] [OrderBot α'] [SuccOrder α']
    [WellFoundedLT α'] (r : ReedyStructure W₁ W₂ α) (r' : ReedyStructure W₁ W₂ α') (D : Type u₂)
    [Category.{v₂} D] [ModelCategory D] [∀ x : C, HasColimitsOfShape (LatchingCategory W₂ x) D]
    [∀ x : C, HasLimitsOfShape (MatchingCategory W₁ x) D] :
    r.modelCategory D = r'.modelCategory D := rfl

end AcyclicAndModelStructure

end ReedyStructure

/-- The Reedy closed model category structure on `C ⥤ D` associated with `d : DirectStructure C α`,
requiring only latching colimits in `D`. -/
@[instance_reducible]
noncomputable def DirectStructure.modelCategory {C : Type u₁} [Category.{v₁} C]
    {α : Type*} [LinearOrder α] [OrderBot α] [SuccOrder α] [WellFoundedLT α]
    (d : DirectStructure C α) (D : Type u₂) [Category.{v₂} D] [ModelCategory D]
    [∀ x : C, HasColimitsOfShape (LatchingCategory (⊤ : MorphismProperty C) x) D] :
    ModelCategory (C ⥤ D) :=
  let _ : ∀ x : C, HasLimitsOfShape (MatchingCategory (MorphismProperty.identities C) x) D :=
    hasLimitsOfShape_matchingCategory_identities
  d.toReedyStructure.modelCategory D

/-- Unfolding equation for `DirectStructure.modelCategory`. -/
lemma DirectStructure.modelCategory_def {C : Type u₁} [Category.{v₁} C]
    {α : Type*} [LinearOrder α] [OrderBot α] [SuccOrder α] [WellFoundedLT α]
    (d : DirectStructure C α) (D : Type u₂) [Category.{v₂} D] [ModelCategory D]
    [∀ x : C, HasColimitsOfShape (LatchingCategory (⊤ : MorphismProperty C) x) D] :
    d.modelCategory D =
      (let _ : ∀ x : C, HasLimitsOfShape (MatchingCategory (MorphismProperty.identities C) x) D :=
        hasLimitsOfShape_matchingCategory_identities
      d.toReedyStructure.modelCategory D) := rfl

/-- The fibration structure of `DirectStructure.modelCategory d D`. -/
@[simp] lemma DirectStructure.modelCategory_categoryWithFibrations {C : Type u₁} [Category.{v₁} C]
    {α : Type*} [LinearOrder α] [OrderBot α] [SuccOrder α] [WellFoundedLT α]
    (d : DirectStructure C α) (D : Type u₂) [Category.{v₂} D] [ModelCategory D]
    [∀ x : C, HasColimitsOfShape (LatchingCategory (⊤ : MorphismProperty C) x) D] :
    (d.modelCategory D).categoryWithFibrations =
      @reedyCategoryWithFibrations C _ (MorphismProperty.identities C) D _ _
        hasLimitsOfShape_matchingCategory_identities _ := rfl

/-- The cofibration structure of `DirectStructure.modelCategory d D`. -/
@[simp] lemma DirectStructure.modelCategory_categoryWithCofibrations {C : Type u₁} [Category.{v₁} C]
    {α : Type*} [LinearOrder α] [OrderBot α] [SuccOrder α] [WellFoundedLT α]
    (d : DirectStructure C α) (D : Type u₂) [Category.{v₂} D] [ModelCategory D]
    [∀ x : C, HasColimitsOfShape (LatchingCategory (⊤ : MorphismProperty C) x) D] :
    (d.modelCategory D).categoryWithCofibrations =
      reedyCategoryWithCofibrations (⊤ : MorphismProperty C) D := rfl

/-- The weak-equivalence structure of `DirectStructure.modelCategory d D`. -/
@[simp] lemma DirectStructure.modelCategory_categoryWithWeakEquivalences {C : Type u₁}
    [Category.{v₁} C] {α : Type*} [LinearOrder α] [OrderBot α] [SuccOrder α] [WellFoundedLT α]
    (d : DirectStructure C α) (D : Type u₂) [Category.{v₂} D] [ModelCategory D]
    [∀ x : C, HasColimitsOfShape (LatchingCategory (⊤ : MorphismProperty C) x) D] :
    (d.modelCategory D).categoryWithWeakEquivalences =
      levelwiseCategoryWithWeakEquivalences C D := rfl

/-- The Reedy closed model category structure on `C ⥤ D` associated with `d : InverseStructure C α`,
requiring only matching limits in `D`. -/
@[instance_reducible]
noncomputable def InverseStructure.modelCategory {C : Type u₁} [Category.{v₁} C]
    {α : Type*} [LinearOrder α] [OrderBot α] [SuccOrder α] [WellFoundedLT α]
    (d : InverseStructure C α) (D : Type u₂) [Category.{v₂} D] [ModelCategory D]
    [∀ x : C, HasLimitsOfShape (MatchingCategory (⊤ : MorphismProperty C) x) D] :
    ModelCategory (C ⥤ D) :=
  let _ : ∀ x : C, HasColimitsOfShape (LatchingCategory (MorphismProperty.identities C) x) D :=
    hasColimitsOfShape_latchingCategory_identities
  d.toReedyStructure.modelCategory D

/-- Unfolding equation for `InverseStructure.modelCategory`. -/
lemma InverseStructure.modelCategory_def {C : Type u₁} [Category.{v₁} C]
    {α : Type*} [LinearOrder α] [OrderBot α] [SuccOrder α] [WellFoundedLT α]
    (d : InverseStructure C α) (D : Type u₂) [Category.{v₂} D] [ModelCategory D]
    [∀ x : C, HasLimitsOfShape (MatchingCategory (⊤ : MorphismProperty C) x) D] :
    d.modelCategory D =
      (let _ : ∀ x : C, HasColimitsOfShape (LatchingCategory (MorphismProperty.identities C) x) D :=
        hasColimitsOfShape_latchingCategory_identities
      d.toReedyStructure.modelCategory D) := rfl

/-- The fibration structure of `InverseStructure.modelCategory d D`. -/
@[simp] lemma InverseStructure.modelCategory_categoryWithFibrations {C : Type u₁} [Category.{v₁} C]
    {α : Type*} [LinearOrder α] [OrderBot α] [SuccOrder α] [WellFoundedLT α]
    (d : InverseStructure C α) (D : Type u₂) [Category.{v₂} D] [ModelCategory D]
    [∀ x : C, HasLimitsOfShape (MatchingCategory (⊤ : MorphismProperty C) x) D] :
    (d.modelCategory D).categoryWithFibrations =
      reedyCategoryWithFibrations (⊤ : MorphismProperty C) D := rfl

/-- The cofibration structure of `InverseStructure.modelCategory d D`. -/
@[simp] lemma InverseStructure.modelCategory_categoryWithCofibrations {C : Type u₁}
    [Category.{v₁} C] {α : Type*} [LinearOrder α] [OrderBot α] [SuccOrder α] [WellFoundedLT α]
    (d : InverseStructure C α) (D : Type u₂) [Category.{v₂} D] [ModelCategory D]
    [∀ x : C, HasLimitsOfShape (MatchingCategory (⊤ : MorphismProperty C) x) D] :
    (d.modelCategory D).categoryWithCofibrations =
      @reedyCategoryWithCofibrations C _ (MorphismProperty.identities C) D _ _
        hasColimitsOfShape_latchingCategory_identities _ := rfl

/-- The weak-equivalence structure of `InverseStructure.modelCategory d D`. -/
@[simp] lemma InverseStructure.modelCategory_categoryWithWeakEquivalences {C : Type u₁}
    [Category.{v₁} C] {α : Type*} [LinearOrder α] [OrderBot α] [SuccOrder α] [WellFoundedLT α]
    (d : InverseStructure C α) (D : Type u₂) [Category.{v₂} D] [ModelCategory D]
    [∀ x : C, HasLimitsOfShape (MatchingCategory (⊤ : MorphismProperty C) x) D] :
    (d.modelCategory D).categoryWithWeakEquivalences =
      levelwiseCategoryWithWeakEquivalences C D := rfl

end HomotopicalAlgebra
