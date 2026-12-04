module

public import PaperLib.CategoryTheory.Monad.Coalgebra.Basic
public import PaperLib.CategoryTheory.Monad.Coalgebra.Subobject
public import PaperLib.CategoryTheory.Monad.Endofunctor.BarrLifting
public import Mathlib.CategoryTheory.Limits.Shapes.KernelPair
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
public import Mathlib.CategoryTheory.Limits.WeakLimits.WeakPullbacks

import Mathlib.CategoryTheory.Limits.Types.Pullbacks

/-!
# Weak Kernel Pairs, Coalgebra Monomorphisms, and Well-Poweredness Transfer

This module develops weak kernel pairs (`PaperLib.CategoryTheory.Limits.IsWeakKernelPair`) and
weak-kernel-pair preservation (`PaperLib.CategoryTheory.Functor.PreservesWeakKernelPairs`),
characterizes monomorphisms in `Coalgebra F` and `PointedCoalgebra F I` when `F` preserves weak
kernel pairs, constructs order embeddings and well-poweredness / cowellpoweredness transfer along
the coalgebra forgetful functors, and gives concrete separation witnesses on `Type`.

## Main definitions

- `PaperLib.CategoryTheory.Limits.IsWeakKernelPair`,
  `PaperLib.CategoryTheory.Limits.IsWeakKernelPair.mk`,
  `PaperLib.CategoryTheory.Limits.IsWeakKernelPair.lift`,
  `PaperLib.CategoryTheory.Limits.IsWeakKernelPair.ofHasWeakPullback`,
  `PaperLib.CategoryTheory.Limits.IsWeakKernelPair.ofIsKernelPair`,
  `PaperLib.CategoryTheory.Functor.PreservesWeakKernelPairs`: weak kernel pairs and
  weak-kernel-pair preservation.
- `PaperLib.CategoryTheory.Endofunctor.Coalgebra.weakKernelPairCoalgebra`,
  `PaperLib.CategoryTheory.Endofunctor.Coalgebra.weakKernelPairFst`,
  `PaperLib.CategoryTheory.Endofunctor.Coalgebra.weakKernelPairSnd`,
  `PaperLib.CategoryTheory.Endofunctor.PointedCoalgebra.weakKernelPairPointedCoalgebra`,
  `PaperLib.CategoryTheory.Endofunctor.PointedCoalgebra.weakKernelPairFst`,
  `PaperLib.CategoryTheory.Endofunctor.PointedCoalgebra.weakKernelPairSnd`: coalgebra and pointed
  coalgebra structures lifted onto preserved weak kernel pairs.
- `PaperLib.CategoryTheory.MorphismProperty.SubobjectPoset.orderEmbeddingCoalgebraForget`,
  `PaperLib.CategoryTheory.MorphismProperty.SubobjectPoset.orderEmbeddingPointedCoalgebra`,
  `PaperLib.CategoryTheory.MorphismProperty.QuotientPoset.orderEmbeddingCoalgebraForget`,
  `PaperLib.CategoryTheory.MorphismProperty.QuotientPoset.orderIsoPointedCoalgebraForget`,
  `PaperLib.CategoryTheory.MorphismProperty.QuotientPoset.orderEmbeddingPointedCoalgebra`: order
  embeddings and order isomorphisms on subobject and quotient posets along `Coalgebra.forget F`
  and `PointedCoalgebra.forget F I`.
- `PaperLib.CategoryTheory.Endofunctor.constFalsePointedCoalgebra`,
  `PaperLib.CategoryTheory.Endofunctor.twoStateConstFalsePointedCoalgebra`,
  `PaperLib.CategoryTheory.Endofunctor.constFalseInclHom`,
  `PaperLib.CategoryTheory.Endofunctor.triadFunctor`: concrete deterministic Moore automaton and
  triad-functor witnesses on `Type`.

## Main results

- `PaperLib.CategoryTheory.Limits.IsWeakKernelPair.mono_iff`,
  `PaperLib.CategoryTheory.Functor.preservesWeakKernelPairs_iff`,
  `PaperLib.CategoryTheory.Functor.PreservesWeakKernelPairs.of_preservesWeakPullbacks`,
  `PaperLib.CategoryTheory.Functor.PreservesWeakKernelPairs.of_preservesLimitsOfShape`,
  `PaperLib.CategoryTheory.Functor.PreservesWeakKernelPairs.id`,
  `PaperLib.CategoryTheory.Functor.PreservesWeakKernelPairs.comp`: criterion for monomorphisms
  via weak kernel pairs and closure properties of weak-kernel-pair preservation.
- In `PaperLib.CategoryTheory.Endofunctor.Coalgebra` and
  `PaperLib.CategoryTheory.Endofunctor.PointedCoalgebra`: `mono_iff_mono_f_of_isWeakKernelPair`,
  `mono_iff_mono_f_of_preservesWeakKernelPairs`, and `mono_iff_mono_f`: equivalence
  `Mono m ↔ Mono m.f` in both `Coalgebra F` and `PointedCoalgebra F I`.
- `PaperLib.CategoryTheory.MorphismProperty.isSubobjectWellPowered_inverseImage_coalgebraForget`,
  `PaperLib.CategoryTheory.MorphismProperty.isSubobjectWellPowered_inverseImage_pointedCoalgebra`,
  `PaperLib.CategoryTheory.MorphismProperty.isQuotientCowellpowered_inverseImage_coalgebraForget`,
  `PaperLib.CategoryTheory.MorphismProperty.isQuotientCowellpowered_inverseImage_pointedCoalgebra`:
  well-poweredness and cowellpoweredness transfer along the coalgebra forgetful functors.
- `PaperLib.CategoryTheory.Endofunctor.mooreAutomatonFunctor_preservesWeakPullbacks`,
  `PaperLib.CategoryTheory.Endofunctor.instPreservesWeakKernelPairsMooreAutomatonFunctor`,
  `PaperLib.CategoryTheory.Endofunctor.not_mono_fourStateFstHom`,
  `PaperLib.CategoryTheory.Endofunctor.mono_constFalseInclHom`,
  `PaperLib.CategoryTheory.Endofunctor.not_isIso_constFalseInclHom`,
  `PaperLib.CategoryTheory.Endofunctor.exists_mono_coalgebra_not_mono_f`,
  `PaperLib.CategoryTheory.Endofunctor.instIsSubobjectWellPoweredMooreAutomaton`,
  `PaperLib.CategoryTheory.Endofunctor.instIsSubobjectWellPoweredPointedMooreAutomaton`,
  `PaperLib.CategoryTheory.Endofunctor.instIsQuotientCowellpoweredMooreAutomaton`, and
  `PaperLib.CategoryTheory.Endofunctor.instIsQuotientCowellpoweredPointedMooreAutomaton`:
  concrete non-vacuity and sharpness witnesses on `Type`.

## References

- H. Peter Gumm and Tobias Schröder, *Products of coalgebras*, Algebra Universalis **46** (2001),
  163–185, DOI `10.1007/pl00000334`.
- Jiří Adámek, *Introduction to coalgebra*, Theory and Applications of Categories **14** (2005),
  157–199, DOI `10.70930/tac/oj2bs96h`.
- Jiří Adámek and Hans-E. Porst, *From varieties of algebras to covarieties of coalgebras*,
  Electronic Notes in Theoretical Computer Science **44** (2001), 27–46,
  DOI `10.1016/s1571-0661(04)80901-0`.
- Jiří Adámek and Jiří Rosický, *Locally Presentable and Accessible Categories*, London
  Mathematical Society Lecture Note Series **189**, Cambridge University Press, 1994,
  ISBN `0-521-42261-2`, DOI `10.1017/cbo9780511600579`.
- Jiří Adámek, Horst Herrlich, and George E. Strecker, *Abstract and Concrete Categories: The Joy
  of Cats*, John Wiley & Sons, New York, 1990, ISBN `0-471-60922-6`.
- Francis Borceux, *Handbook of Categorical Algebra: Volume 1, Basic Category Theory*,
  Encyclopedia of Mathematics and its Applications **50**, Cambridge University Press, 1994,
  ISBN `0-521-44178-1`, DOI `10.1017/cbo9780511525858`.
-/

public section

open _root_.CategoryTheory _root_.CategoryTheory.Category _root_.CategoryTheory.Limits

namespace PaperLib.CategoryTheory

section WeakKernelPairsAndMonomorphisms

universe v u v₁ u₁ v₂ u₂ v₃ u₃

variable {C : Type u} [Category.{v} C]

namespace Limits

/-- A parallel pair `fst, snd : X ⟶ Y` with `fst ≫ f = snd ≫ f` is a weak kernel pair of
`f : Y ⟶ Z` if the pullback cone `PullbackCone.mk fst snd w` is a weak limit cone. -/
abbrev IsWeakKernelPair {X Y Z : C} (f : Y ⟶ Z) (fst snd : X ⟶ Y)
    (w : fst ≫ f = snd ≫ f) :=
  IsWeakLimit (PullbackCone.mk fst snd w)

namespace IsWeakKernelPair

/-- Construct a weak kernel pair from an explicit lift function. -/
@[expose]
def mk {X Y Z : C} {f : Y ⟶ Z} {fst snd : X ⟶ Y} (w : fst ≫ f = snd ≫ f)
    (lift : ∀ {W : C} (u v : W ⟶ Y) (_ : u ≫ f = v ≫ f), W ⟶ X)
    (fac_fst : ∀ {W : C} (u v : W ⟶ Y) (h : u ≫ f = v ≫ f), lift u v h ≫ fst = u)
    (fac_snd : ∀ {W : C} (u v : W ⟶ Y) (h : u ≫ f = v ≫ f), lift u v h ≫ snd = v) :
    IsWeakKernelPair f fst snd w :=
  PullbackCone.IsWeakLimit.mk w (fun s ↦ lift s.fst s.snd s.condition)
    (fun s ↦ fac_fst s.fst s.snd s.condition) (fun s ↦ fac_snd s.fst s.snd s.condition)

/-- Given a weak kernel pair `(fst, snd)` of `f`, any parallel pair `u, v : W ⟶ Y`
satisfying `u ≫ f = v ≫ f` factors through `X`. -/
@[expose]
def lift {X Y Z : C} {f : Y ⟶ Z} {fst snd : X ⟶ Y} {w : fst ≫ f = snd ≫ f}
    (h : IsWeakKernelPair f fst snd w) {W : C} (u v : W ⟶ Y) (huv : u ≫ f = v ≫ f) :
    W ⟶ X :=
  PullbackCone.IsWeakLimit.lift h u v huv

@[reassoc (attr := simp)]
lemma lift_fst {X Y Z : C} {f : Y ⟶ Z} {fst snd : X ⟶ Y} {w : fst ≫ f = snd ≫ f}
    (h : IsWeakKernelPair f fst snd w) {W : C} (u v : W ⟶ Y) (huv : u ≫ f = v ≫ f) :
    h.lift u v huv ≫ fst = u :=
  PullbackCone.IsWeakLimit.lift_fst h u v huv

@[reassoc (attr := simp)]
lemma lift_snd {X Y Z : C} {f : Y ⟶ Z} {fst snd : X ⟶ Y} {w : fst ≫ f = snd ≫ f}
    (h : IsWeakKernelPair f fst snd w) {W : C} (u v : W ⟶ Y) (huv : u ≫ f = v ≫ f) :
    h.lift u v huv ≫ snd = v :=
  PullbackCone.IsWeakLimit.lift_snd h u v huv

/-- The canonical weak pullback of `(f, f)` yields a weak kernel pair of `f`. -/
@[expose]
noncomputable def ofHasWeakPullback {Y Z : C} (f : Y ⟶ Z) [HasWeakPullback f f] :
    IsWeakKernelPair f (weakPullback.fst f f) (weakPullback.snd f f)
      weakPullback.condition :=
  weakPullbackIsWeakPullback f f

/-- Every strong kernel pair is a weak kernel pair. -/
@[expose]
noncomputable def ofIsKernelPair {X Y Z : C} {f : Y ⟶ Z} {fst snd : X ⟶ Y}
    (h : IsKernelPair f fst snd) : IsWeakKernelPair f fst snd h.w :=
  h.isLimit.isWeakLimit

/-- A morphism `f : Y ⟶ Z` admitting a weak kernel pair `(fst, snd)` is a monomorphism if and
only if `fst = snd`. -/
theorem mono_iff {X Y Z : C} {f : Y ⟶ Z} {fst snd : X ⟶ Y} {w : fst ≫ f = snd ≫ f}
    (h : IsWeakKernelPair f fst snd w) : Mono f ↔ fst = snd := by
  refine ⟨fun _ ↦ (cancel_mono f).mp w, fun heq ↦ ?_⟩
  subst heq
  exact ⟨fun u v huv ↦ (h.lift_fst u v huv).symm.trans (h.lift_snd u v huv)⟩

end IsWeakKernelPair

end Limits

namespace Functor

/-- A functor `F : C ⥤ D` preserves weak kernel pairs if it maps every weak kernel pair of `f`
in `C` to a weak kernel pair of `F.map f` in `D`. -/
@[pp_with_univ]
class PreservesWeakKernelPairs {C : Type u₁} [Category.{v₁} C]
    {D : Type u₂} [Category.{v₂} D] (F : C ⥤ D) : Prop where
  /-- Image of any weak kernel pair under `F` is a weak kernel pair. -/
  preservesWeakKernelPair :
    ∀ {X Y Z : C} {f : Y ⟶ Z} {fst snd : X ⟶ Y} (w : fst ≫ f = snd ≫ f),
      Limits.IsWeakKernelPair f fst snd w →
        Nonempty (Limits.IsWeakKernelPair (F.map f) (F.map fst) (F.map snd)
          (by rw [← F.map_comp, ← F.map_comp, w]))

/-- Explicit characterization of `Functor.PreservesWeakKernelPairs F`. -/
theorem preservesWeakKernelPairs_iff {C : Type u₁} [Category.{v₁} C]
    {D : Type u₂} [Category.{v₂} D] (F : C ⥤ D) :
    PreservesWeakKernelPairs F ↔
      ∀ {X Y Z : C} {f : Y ⟶ Z} {fst snd : X ⟶ Y} (w : fst ≫ f = snd ≫ f),
        Limits.IsWeakKernelPair f fst snd w →
          Nonempty (Limits.IsWeakKernelPair (F.map f) (F.map fst) (F.map snd)
            (by rw [← F.map_comp, ← F.map_comp, w])) :=
  ⟨fun h ↦ h.preservesWeakKernelPair, fun h ↦ { preservesWeakKernelPair := h }⟩

/-- Any functor preserving weak pullbacks out of a category with pullbacks preserves weak kernel
pairs. -/
theorem PreservesWeakKernelPairs.of_preservesWeakPullbacks
    {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    [HasPullbacks C] (F : C ⥤ D) [PreservesWeakPullbacks F] :
    PreservesWeakKernelPairs F where
  preservesWeakKernelPair {X Y Z f fst snd} w hK := by
    let c := pullback.cone f f
    have hc : IsLimit c := pullback.isLimit f f
    obtain ⟨hw⟩ :=
      PreservesWeakPullbacks.preservesWeakPullback (F := F) c hc
    let i : c.pt ⟶ X := hK.lift c.fst c.snd c.condition
    have hi_fst : i ≫ fst = c.fst := hK.lift_fst c.fst c.snd c.condition
    have hi_snd : i ≫ snd = c.snd := hK.lift_snd c.fst c.snd c.condition
    refine ⟨PullbackCone.IsWeakLimit.mk _ (fun s ↦ ?_) (fun s ↦ ?_) (fun s ↦ ?_)⟩
    · let s' : Cone (cospan f f ⋙ F) :=
        (Cone.postcompose (cospanCompIso F f f).inv).obj s
      exact hw.lift s' ≫ F.map i
    · let s' : Cone (cospan f f ⋙ F) :=
        (Cone.postcompose (cospanCompIso F f f).inv).obj s
      rw [Category.assoc, ← F.map_comp, hi_fst]
      simpa [s'] using hw.fac s' .left
    · let s' : Cone (cospan f f ⋙ F) :=
        (Cone.postcompose (cospanCompIso F f f).inv).obj s
      rw [Category.assoc, ← F.map_comp, hi_snd]
      simpa [s'] using hw.fac s' .right

/-- Instance transferring `Functor.PreservesWeakPullbacks` to `Functor.PreservesWeakKernelPairs`
when `C` has pullbacks. -/
instance (priority := 100) instPreservesWeakKernelPairsOfPreservesWeakPullbacks
    {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    [HasPullbacks C] (F : C ⥤ D) [PreservesWeakPullbacks F] :
    PreservesWeakKernelPairs F :=
  PreservesWeakKernelPairs.of_preservesWeakPullbacks F

/-- Any functor preserving pullbacks out of a category with pullbacks preserves weak kernel
pairs. -/
theorem PreservesWeakKernelPairs.of_preservesLimitsOfShape
    {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    [HasPullbacks C] (F : C ⥤ D)
    [PreservesLimitsOfShape WalkingCospan F] :
    PreservesWeakKernelPairs F :=
  PreservesWeakKernelPairs.of_preservesWeakPullbacks F

/-- The identity functor `𝟭 C` preserves weak kernel pairs. -/
instance PreservesWeakKernelPairs.id (C : Type u₁) [Category.{v₁} C] :
    PreservesWeakKernelPairs (𝟭 C) where
  preservesWeakKernelPair _ hK := ⟨hK⟩

/-- Composition of functors preserving weak kernel pairs preserves weak kernel pairs. -/
theorem PreservesWeakKernelPairs.comp
    {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    {E : Type u₃} [Category.{v₃} E]
    (F : C ⥤ D) (G : D ⥤ E) [PreservesWeakKernelPairs F] [PreservesWeakKernelPairs G] :
    PreservesWeakKernelPairs (F ⋙ G) where
  preservesWeakKernelPair w hK := by
    obtain ⟨hF⟩ := PreservesWeakKernelPairs.preservesWeakKernelPair (F := F) w hK
    exact PreservesWeakKernelPairs.preservesWeakKernelPair (F := G) _ hF

end Functor

namespace Endofunctor

open _root_.CategoryTheory.Endofunctor (Coalgebra)

namespace Coalgebra

open _root_.CategoryTheory.Endofunctor.Coalgebra

/-- Equip a preserved weak kernel pair `(K, k₁, k₂)` of `m.f` with a coalgebra structure. -/
@[expose]
noncomputable def weakKernelPairCoalgebra {F : C ⥤ C} [Functor.PreservesWeakKernelPairs F]
    {V₀ V₁ : Coalgebra F} (m : V₀ ⟶ V₁)
    {K : C} {k₁ k₂ : K ⟶ V₀.V} {hk : k₁ ≫ m.f = k₂ ≫ m.f}
    (hK : Limits.IsWeakKernelPair m.f k₁ k₂ hk) : Coalgebra F :=
  let hFK := (Functor.PreservesWeakKernelPairs.preservesWeakKernelPair hk hK).some
  { V := K
    str := hFK.lift (k₁ ≫ V₀.str) (k₂ ≫ V₀.str) (by
      rw [Category.assoc, m.h, ← Category.assoc, hk, Category.assoc, ← m.h, ← Category.assoc]) }

/-- First projection `weakKernelPairCoalgebra m hK ⟶ V₀` in `Coalgebra F`. -/
@[expose]
noncomputable def weakKernelPairFst {F : C ⥤ C} [Functor.PreservesWeakKernelPairs F]
    {V₀ V₁ : Coalgebra F} (m : V₀ ⟶ V₁)
    {K : C} {k₁ k₂ : K ⟶ V₀.V} {hk : k₁ ≫ m.f = k₂ ≫ m.f}
    (hK : Limits.IsWeakKernelPair m.f k₁ k₂ hk) :
    weakKernelPairCoalgebra m hK ⟶ V₀ :=
  let hFK := (Functor.PreservesWeakKernelPairs.preservesWeakKernelPair hk hK).some
  { f := k₁
    h := hFK.lift_fst (k₁ ≫ V₀.str) (k₂ ≫ V₀.str) (by
      rw [Category.assoc, m.h, ← Category.assoc, hk, Category.assoc, ← m.h, ← Category.assoc]) }

/-- Second projection `weakKernelPairCoalgebra m hK ⟶ V₀` in `Coalgebra F`. -/
@[expose]
noncomputable def weakKernelPairSnd {F : C ⥤ C} [Functor.PreservesWeakKernelPairs F]
    {V₀ V₁ : Coalgebra F} (m : V₀ ⟶ V₁)
    {K : C} {k₁ k₂ : K ⟶ V₀.V} {hk : k₁ ≫ m.f = k₂ ≫ m.f}
    (hK : Limits.IsWeakKernelPair m.f k₁ k₂ hk) :
    weakKernelPairCoalgebra m hK ⟶ V₀ :=
  let hFK := (Functor.PreservesWeakKernelPairs.preservesWeakKernelPair hk hK).some
  { f := k₂
    h := hFK.lift_snd (k₁ ≫ V₀.str) (k₂ ≫ V₀.str) (by
      rw [Category.assoc, m.h, ← Category.assoc, hk, Category.assoc, ← m.h, ← Category.assoc]) }

/-- The two projections from `weakKernelPairCoalgebra m hK` are equalized by `m`. -/
theorem weakKernelPair_condition {F : C ⥤ C} [Functor.PreservesWeakKernelPairs F]
    {V₀ V₁ : Coalgebra F} (m : V₀ ⟶ V₁)
    {K : C} {k₁ k₂ : K ⟶ V₀.V} {hk : k₁ ≫ m.f = k₂ ≫ m.f}
    (hK : Limits.IsWeakKernelPair m.f k₁ k₂ hk) :
    weakKernelPairFst m hK ≫ m = weakKernelPairSnd m hK ≫ m :=
  ext hk

/-- If `m : V₀ ⟶ V₁` admits a weak kernel pair in `C` preserved by `F`, then `m` is a
monomorphism in `Coalgebra F` if and only if `m.f` is a monomorphism in `C`. -/
theorem mono_iff_mono_f_of_isWeakKernelPair {F : C ⥤ C} [Functor.PreservesWeakKernelPairs F]
    {V₀ V₁ : Coalgebra F} (m : V₀ ⟶ V₁)
    {K : C} {k₁ k₂ : K ⟶ V₀.V} {hk : k₁ ≫ m.f = k₂ ≫ m.f}
    (hK : Limits.IsWeakKernelPair m.f k₁ k₂ hk) :
    Mono m ↔ Mono m.f := by
  refine ⟨fun _ ↦ ?_, fun _ ↦ mono_of_mono m⟩
  have hcoalg : weakKernelPairFst m hK = weakKernelPairSnd m hK :=
    (cancel_mono m).mp (weakKernelPair_condition m hK)
  exact hK.mono_iff.mpr (congrArg Hom.f hcoalg)

/-- If every morphism in `C` admits a weak kernel pair and `F` preserves weak kernel pairs, then
a coalgebra homomorphism `m : V₀ ⟶ V₁` is a monomorphism in `Coalgebra F` if and only if `m.f`
is a monomorphism in `C`. -/
theorem mono_iff_mono_f_of_preservesWeakKernelPairs {F : C ⥤ C}
    (hK : ∀ {Y Z : C} (f : Y ⟶ Z), HasWeakPullback f f)
    [Functor.PreservesWeakKernelPairs F] {V₀ V₁ : Coalgebra F} (m : V₀ ⟶ V₁) :
    Mono m ↔ Mono m.f :=
  have : HasWeakPullback m.f m.f := hK m.f
  mono_iff_mono_f_of_isWeakKernelPair m (Limits.IsWeakKernelPair.ofHasWeakPullback m.f)

/-- When `C` has weak pullbacks and `F` preserves weak kernel pairs, `Mono m ↔ Mono m.f`. -/
theorem mono_iff_mono_f {F : C ⥤ C} [HasWeakPullbacks C]
    [Functor.PreservesWeakKernelPairs F] {V₀ V₁ : Coalgebra F} (m : V₀ ⟶ V₁) :
    Mono m ↔ Mono m.f :=
  mono_iff_mono_f_of_preservesWeakKernelPairs (fun _ ↦ inferInstance) m

end Coalgebra

namespace PointedCoalgebra

/-- Equip a preserved weak kernel pair `(K, k₁, k₂)` of `m.f` with a pointed coalgebra
structure. -/
@[expose]
noncomputable def weakKernelPairPointedCoalgebra {F : C ⥤ C} {I : C}
    [Functor.PreservesWeakKernelPairs F] {V₀ V₁ : PointedCoalgebra F I} (m : V₀ ⟶ V₁)
    {K : C} {k₁ k₂ : K ⟶ V₀.V} {hk : k₁ ≫ m.f = k₂ ≫ m.f}
    (hK : Limits.IsWeakKernelPair m.f k₁ k₂ hk) : PointedCoalgebra F I where
  toCoalgebra := Coalgebra.weakKernelPairCoalgebra m.toHom hK
  point := hK.lift V₀.point V₀.point rfl

@[simp]
theorem weakKernelPairPointedCoalgebra_point_comp_fst {F : C ⥤ C} {I : C}
    [Functor.PreservesWeakKernelPairs F] {V₀ V₁ : PointedCoalgebra F I} (m : V₀ ⟶ V₁)
    {K : C} {k₁ k₂ : K ⟶ V₀.V} {hk : k₁ ≫ m.f = k₂ ≫ m.f}
    (hK : Limits.IsWeakKernelPair m.f k₁ k₂ hk) :
    (weakKernelPairPointedCoalgebra m hK).point ≫ k₁ = V₀.point :=
  hK.lift_fst V₀.point V₀.point rfl

@[simp]
theorem weakKernelPairPointedCoalgebra_point_comp_snd {F : C ⥤ C} {I : C}
    [Functor.PreservesWeakKernelPairs F] {V₀ V₁ : PointedCoalgebra F I} (m : V₀ ⟶ V₁)
    {K : C} {k₁ k₂ : K ⟶ V₀.V} {hk : k₁ ≫ m.f = k₂ ≫ m.f}
    (hK : Limits.IsWeakKernelPair m.f k₁ k₂ hk) :
    (weakKernelPairPointedCoalgebra m hK).point ≫ k₂ = V₀.point :=
  hK.lift_snd V₀.point V₀.point rfl

/-- First projection `weakKernelPairPointedCoalgebra m hK ⟶ V₀` in `PointedCoalgebra F I`. -/
@[expose]
noncomputable def weakKernelPairFst {F : C ⥤ C} {I : C}
    [Functor.PreservesWeakKernelPairs F] {V₀ V₁ : PointedCoalgebra F I} (m : V₀ ⟶ V₁)
    {K : C} {k₁ k₂ : K ⟶ V₀.V} {hk : k₁ ≫ m.f = k₂ ≫ m.f}
    (hK : Limits.IsWeakKernelPair m.f k₁ k₂ hk) :
    weakKernelPairPointedCoalgebra m hK ⟶ V₀ where
  toHom := Coalgebra.weakKernelPairFst m.toHom hK
  point_comp := weakKernelPairPointedCoalgebra_point_comp_fst m hK

/-- Second projection `weakKernelPairPointedCoalgebra m hK ⟶ V₀` in `PointedCoalgebra F I`. -/
@[expose]
noncomputable def weakKernelPairSnd {F : C ⥤ C} {I : C}
    [Functor.PreservesWeakKernelPairs F] {V₀ V₁ : PointedCoalgebra F I} (m : V₀ ⟶ V₁)
    {K : C} {k₁ k₂ : K ⟶ V₀.V} {hk : k₁ ≫ m.f = k₂ ≫ m.f}
    (hK : Limits.IsWeakKernelPair m.f k₁ k₂ hk) :
    weakKernelPairPointedCoalgebra m hK ⟶ V₀ where
  toHom := Coalgebra.weakKernelPairSnd m.toHom hK
  point_comp := weakKernelPairPointedCoalgebra_point_comp_snd m hK

/-- The two projections from `weakKernelPairPointedCoalgebra m hK` are equalized by `m`. -/
theorem weakKernelPair_condition {F : C ⥤ C} {I : C}
    [Functor.PreservesWeakKernelPairs F] {V₀ V₁ : PointedCoalgebra F I} (m : V₀ ⟶ V₁)
    {K : C} {k₁ k₂ : K ⟶ V₀.V} {hk : k₁ ≫ m.f = k₂ ≫ m.f}
    (hK : Limits.IsWeakKernelPair m.f k₁ k₂ hk) :
    weakKernelPairFst m hK ≫ m = weakKernelPairSnd m hK ≫ m :=
  hom_ext hk

/-- If `m : V₀ ⟶ V₁` admits a weak kernel pair in `C` preserved by `F`, then `m` is a
monomorphism in `PointedCoalgebra F I` if and only if `m.f` is a monomorphism in `C`. -/
theorem mono_iff_mono_f_of_isWeakKernelPair {F : C ⥤ C} {I : C}
    [Functor.PreservesWeakKernelPairs F] {V₀ V₁ : PointedCoalgebra F I} (m : V₀ ⟶ V₁)
    {K : C} {k₁ k₂ : K ⟶ V₀.V} {hk : k₁ ≫ m.f = k₂ ≫ m.f}
    (hK : Limits.IsWeakKernelPair m.f k₁ k₂ hk) :
    Mono m ↔ Mono m.f := by
  refine ⟨fun _ ↦ ?_, fun _ ↦ mono_of_mono m⟩
  have hpt : weakKernelPairFst m hK = weakKernelPairSnd m hK :=
    (cancel_mono m).mp (weakKernelPair_condition m hK)
  exact hK.mono_iff.mpr (congrArg (fun φ : _ ⟶ V₀ ↦ φ.f) hpt)

/-- If every morphism in `C` admits a weak kernel pair and `F` preserves weak kernel pairs, then
a pointed coalgebra homomorphism `m : V₀ ⟶ V₁` is a monomorphism in `PointedCoalgebra F I` if
and only if `m.f` is a monomorphism in `C`. -/
theorem mono_iff_mono_f_of_preservesWeakKernelPairs {F : C ⥤ C} {I : C}
    (hK : ∀ {Y Z : C} (f : Y ⟶ Z), HasWeakPullback f f)
    [Functor.PreservesWeakKernelPairs F] {V₀ V₁ : PointedCoalgebra F I} (m : V₀ ⟶ V₁) :
    Mono m ↔ Mono m.f :=
  have : HasWeakPullback m.f m.f := hK m.f
  mono_iff_mono_f_of_isWeakKernelPair m (Limits.IsWeakKernelPair.ofHasWeakPullback m.f)

/-- When `C` has weak pullbacks and `F` preserves weak kernel pairs, `Mono m ↔ Mono m.f`. -/
theorem mono_iff_mono_f {F : C ⥤ C} {I : C} [HasWeakPullbacks C]
    [Functor.PreservesWeakKernelPairs F] {V₀ V₁ : PointedCoalgebra F I} (m : V₀ ⟶ V₁) :
    Mono m ↔ Mono m.f :=
  mono_iff_mono_f_of_preservesWeakKernelPairs (fun _ ↦ inferInstance) m

end PointedCoalgebra

end Endofunctor

end WeakKernelPairsAndMonomorphisms

section WellPoweredAndCowellpoweredTransfer

universe w v u

namespace MorphismProperty

open _root_.CategoryTheory.MorphismProperty
open _root_.CategoryTheory.Endofunctor (Coalgebra)
open PaperLib.CategoryTheory.Endofunctor (PointedCoalgebra)

variable {C : Type u} [Category.{v} C]

private lemma coalgebra_hom_comm_of_mono {F : C ⥤ C} {V₁ V₂ V : Coalgebra F}
    {m₁ : V₁ ⟶ V} {m₂ : V₂ ⟶ V} {h : V₁.V ⟶ V₂.V} (hh : h ≫ m₂.f = m₁.f)
    [Mono (F.map m₂.f)] : V₁.str ≫ F.map h = h ≫ V₂.str := by
  rw [← cancel_mono (F.map m₂.f), Category.assoc, ← F.map_comp, hh, m₁.h,
    Category.assoc, m₂.h, ← Category.assoc, hh]

private lemma coalgebra_hom_comm_of_epi {F : C ⥤ C} {V Q₁ Q₂ : Coalgebra F}
    {q₁ : V ⟶ Q₁} {q₂ : V ⟶ Q₂} {h : Q₂.V ⟶ Q₁.V} (hh : q₂.f ≫ h = q₁.f)
    [Epi q₂.f] : Q₂.str ≫ F.map h = h ≫ Q₁.str := by
  rw [← cancel_epi q₂.f, ← Category.assoc, ← q₂.h, Category.assoc, ← F.map_comp, hh, q₁.h,
    ← Category.assoc, hh]

namespace SubobjectPoset

/-- Order embedding from `SubobjectPoset (W₂.inverseImage (Coalgebra.forget F)) V` into
`SubobjectPoset W₂ V.V` induced by `Coalgebra.forget F` whenever `W₂ ≤ monomorphisms C` and `F`
preserves `W₂`. -/
@[expose]
def orderEmbeddingCoalgebraForget (F : C ⥤ C) {W₂ : _root_.CategoryTheory.MorphismProperty C}
    (hW₂ : W₂ ≤ monomorphisms C) (hF : ∀ ⦃X Y : C⦄ {m : X ⟶ Y}, W₂ m → W₂ (F.map m))
    (V : Coalgebra F) :
    SubobjectPoset (W₂.inverseImage (Coalgebra.forget F)) V ↪o SubobjectPoset W₂ V.V where
  toFun := Quotient.lift
    (fun r : WSubobjectRep (W₂.inverseImage (Coalgebra.forget F)) V ↦ mk r.1.hom.f r.2)
    fun _ _ ⟨⟨h₁, hh₁⟩, ⟨h₂, hh₂⟩⟩ ↦ le_antisymm
      (mk_le_mk_iff.mpr ⟨h₁.f, congrArg Coalgebra.Hom.f hh₁⟩)
      (mk_le_mk_iff.mpr ⟨h₂.f, congrArg Coalgebra.Hom.f hh₂⟩)
  inj' a b heq := by
    induction a using ind with | _ m₁ hm₁ =>
    induction b using ind with | _ m₂ hm₂ =>
    have hm₁' : W₂ m₁.f := hm₁; have hm₂' : W₂ m₂.f := hm₂
    have hle₁₂ : mk m₁.f hm₁' ≤ mk m₂.f hm₂' := heq.le
    have hle₂₁ : mk m₂.f hm₂' ≤ mk m₁.f hm₁' := heq.ge
    rw [mk_le_mk_iff] at hle₁₂ hle₂₁
    obtain ⟨h₁₂, hh₁₂⟩ := hle₁₂; obtain ⟨h₂₁, hh₂₁⟩ := hle₂₁
    have : Mono (F.map m₁.f) := hW₂ _ (hF hm₁); have : Mono (F.map m₂.f) := hW₂ _ (hF hm₂)
    exact le_antisymm
      (mk_le_mk_iff.mpr ⟨⟨h₁₂, coalgebra_hom_comm_of_mono hh₁₂⟩, Coalgebra.ext hh₁₂⟩)
      (mk_le_mk_iff.mpr ⟨⟨h₂₁, coalgebra_hom_comm_of_mono hh₂₁⟩, Coalgebra.ext hh₂₁⟩)
  map_rel_iff' {a b} := by
    induction a using ind with | _ m₁ hm₁ =>
    induction b using ind with | _ m₂ hm₂ =>
    have hm₁' : W₂ m₁.f := hm₁; have hm₂' : W₂ m₂.f := hm₂
    change mk m₁.f hm₁' ≤ mk m₂.f hm₂' ↔ mk m₁ hm₁ ≤ mk m₂ hm₂
    rw [mk_le_mk_iff, mk_le_mk_iff]
    refine ⟨fun ⟨h, hh⟩ ↦ ?_, fun ⟨h, hh⟩ ↦ ⟨h.f, congrArg Coalgebra.Hom.f hh⟩⟩
    have : Mono (F.map m₂.f) := hW₂ _ (hF hm₂)
    exact ⟨⟨h, coalgebra_hom_comm_of_mono hh⟩, Coalgebra.ext hh⟩

@[simp, grind =]
theorem orderEmbeddingCoalgebraForget_mk (F : C ⥤ C)
    {W₂ : _root_.CategoryTheory.MorphismProperty C} (hW₂ : W₂ ≤ monomorphisms C)
    (hF : ∀ ⦃X Y : C⦄ {m : X ⟶ Y}, W₂ m → W₂ (F.map m))
    {V' V : Coalgebra F} (m : V' ⟶ V) (hm : (W₂.inverseImage (Coalgebra.forget F)) m) :
    orderEmbeddingCoalgebraForget F hW₂ hF V (mk m hm) = mk m.f (hm : W₂ m.f) := rfl

/-- Order embedding from
`SubobjectPoset (W₂.inverseImage (PointedCoalgebra.forget F I ⋙ Coalgebra.forget F)) V` into
`SubobjectPoset W₂ V.V` whenever `W₂ ≤ monomorphisms C` and `F` preserves `W₂`. -/
@[expose]
def orderEmbeddingPointedCoalgebra (F : C ⥤ C) (I : C)
    {W₂ : _root_.CategoryTheory.MorphismProperty C} (hW₂ : W₂ ≤ monomorphisms C)
    (hF : ∀ ⦃X Y : C⦄ {m : X ⟶ Y}, W₂ m → W₂ (F.map m)) (V : PointedCoalgebra F I) :
    SubobjectPoset (W₂.inverseImage (PointedCoalgebra.forget F I ⋙ Coalgebra.forget F)) V ↪o
      SubobjectPoset W₂ V.V where
  toFun := Quotient.lift
    (fun r : WSubobjectRep
        (W₂.inverseImage (PointedCoalgebra.forget F I ⋙ Coalgebra.forget F)) V ↦
      mk r.1.hom.f r.2)
    fun _ _ ⟨⟨h₁, hh₁⟩, ⟨h₂, hh₂⟩⟩ ↦ le_antisymm
      (mk_le_mk_iff.mpr ⟨h₁.f, congrArg (fun φ : _ ⟶ V ↦ φ.f) hh₁⟩)
      (mk_le_mk_iff.mpr ⟨h₂.f, congrArg (fun φ : _ ⟶ V ↦ φ.f) hh₂⟩)
  inj' a b heq := by
    induction a using ind with | _ m₁ hm₁ =>
    induction b using ind with | _ m₂ hm₂ =>
    have hm₁' : W₂ m₁.f := hm₁; have hm₂' : W₂ m₂.f := hm₂
    have hle₁₂ : mk m₁.f hm₁' ≤ mk m₂.f hm₂' := heq.le
    have hle₂₁ : mk m₂.f hm₂' ≤ mk m₁.f hm₁' := heq.ge
    rw [mk_le_mk_iff] at hle₁₂ hle₂₁
    obtain ⟨h₁₂, hh₁₂⟩ := hle₁₂; obtain ⟨h₂₁, hh₂₁⟩ := hle₂₁
    have : Mono m₁.f := hW₂ m₁.f hm₁; have : Mono m₂.f := hW₂ m₂.f hm₂
    have : Mono (F.map m₁.f) := hW₂ _ (hF hm₁); have : Mono (F.map m₂.f) := hW₂ _ (hF hm₂)
    exact le_antisymm
      (mk_le_mk_iff.mpr
        ⟨⟨⟨h₁₂, coalgebra_hom_comm_of_mono (m₁ := m₁.toHom) (m₂ := m₂.toHom) hh₁₂⟩,
          by rw [← cancel_mono m₂.f, Category.assoc, hh₁₂, m₁.point_comp, m₂.point_comp]⟩,
          PointedCoalgebra.hom_ext hh₁₂⟩)
      (mk_le_mk_iff.mpr
        ⟨⟨⟨h₂₁, coalgebra_hom_comm_of_mono (m₁ := m₂.toHom) (m₂ := m₁.toHom) hh₂₁⟩,
          by rw [← cancel_mono m₁.f, Category.assoc, hh₂₁, m₂.point_comp, m₁.point_comp]⟩,
          PointedCoalgebra.hom_ext hh₂₁⟩)
  map_rel_iff' {a b} := by
    induction a using ind with | _ m₁ hm₁ =>
    induction b using ind with | _ m₂ hm₂ =>
    have hm₁' : W₂ m₁.f := hm₁; have hm₂' : W₂ m₂.f := hm₂
    change mk m₁.f hm₁' ≤ mk m₂.f hm₂' ↔ mk m₁ hm₁ ≤ mk m₂ hm₂
    rw [mk_le_mk_iff, mk_le_mk_iff]
    refine ⟨fun ⟨h, hh⟩ ↦ ?_, fun ⟨h, hh⟩ ↦ ⟨h.f, congrArg (fun φ : _ ⟶ V ↦ φ.f) hh⟩⟩
    have : Mono m₂.f := hW₂ m₂.f hm₂; have : Mono (F.map m₂.f) := hW₂ _ (hF hm₂)
    exact ⟨⟨⟨h, coalgebra_hom_comm_of_mono (m₁ := m₁.toHom) (m₂ := m₂.toHom) hh⟩,
      by rw [← cancel_mono m₂.f, Category.assoc, hh, m₁.point_comp, m₂.point_comp]⟩,
      PointedCoalgebra.hom_ext hh⟩

@[simp, grind =]
theorem orderEmbeddingPointedCoalgebra_mk (F : C ⥤ C) (I : C)
    {W₂ : _root_.CategoryTheory.MorphismProperty C} (hW₂ : W₂ ≤ monomorphisms C)
    (hF : ∀ ⦃X Y : C⦄ {m : X ⟶ Y}, W₂ m → W₂ (F.map m))
    {V' V : PointedCoalgebra F I} (m : V' ⟶ V)
    (hm : (W₂.inverseImage (PointedCoalgebra.forget F I ⋙ Coalgebra.forget F)) m) :
    orderEmbeddingPointedCoalgebra F I hW₂ hF V (mk m hm) = mk m.f (hm : W₂ m.f) := rfl

end SubobjectPoset

/-- Transfer of `w`-subobject well-poweredness along `Coalgebra.forget F` whenever
`W₂ ≤ monomorphisms C` and `F` preserves `W₂`. -/
theorem isSubobjectWellPowered_inverseImage_coalgebraForget.{w', v', u'}
    {C : Type u'} [Category.{v'} C] (F : C ⥤ C)
    {W₂ : _root_.CategoryTheory.MorphismProperty C}
    (hW₂ : W₂ ≤ monomorphisms C) (hF : ∀ ⦃X Y : C⦄ {m : X ⟶ Y}, W₂ m → W₂ (F.map m))
    [IsSubobjectWellPowered.{w'} W₂] :
    IsSubobjectWellPowered.{w'} (W₂.inverseImage (Coalgebra.forget F)) where
  small_subobjectPoset V :=
    small_of_injective (SubobjectPoset.orderEmbeddingCoalgebraForget F hW₂ hF V).injective

/-- Transfer of `w`-subobject well-poweredness along
`PointedCoalgebra.forget F I ⋙ Coalgebra.forget F` whenever `W₂ ≤ monomorphisms C` and `F`
preserves `W₂`. -/
theorem isSubobjectWellPowered_inverseImage_pointedCoalgebra.{w', v', u'}
    {C : Type u'} [Category.{v'} C] (F : C ⥤ C) (I : C)
    {W₂ : _root_.CategoryTheory.MorphismProperty C}
    (hW₂ : W₂ ≤ monomorphisms C) (hF : ∀ ⦃X Y : C⦄ {m : X ⟶ Y}, W₂ m → W₂ (F.map m))
    [IsSubobjectWellPowered.{w'} W₂] :
    IsSubobjectWellPowered.{w'}
      (W₂.inverseImage (PointedCoalgebra.forget F I ⋙ Coalgebra.forget F)) where
  small_subobjectPoset V :=
    small_of_injective (SubobjectPoset.orderEmbeddingPointedCoalgebra F I hW₂ hF V).injective

namespace QuotientPoset

/-- Order embedding from `QuotientPoset (W₁.inverseImage (Coalgebra.forget F)) V` into
`QuotientPoset W₁ V.V` induced by `Coalgebra.forget F` whenever `W₁ ≤ epimorphisms C`. -/
@[expose]
def orderEmbeddingCoalgebraForget (F : C ⥤ C) {W₁ : _root_.CategoryTheory.MorphismProperty C}
    (hW₁ : W₁ ≤ epimorphisms C) (V : Coalgebra F) :
    QuotientPoset (W₁.inverseImage (Coalgebra.forget F)) V ↪o QuotientPoset W₁ V.V where
  toFun := Quotient.lift
    (fun r : WQuotientRep (W₁.inverseImage (Coalgebra.forget F)) V ↦ mk r.1.hom.f r.2)
    fun _ _ ⟨⟨h₁, hh₁⟩, ⟨h₂, hh₂⟩⟩ ↦ le_antisymm
      (mk_le_mk_iff.mpr ⟨h₁.f, congrArg Coalgebra.Hom.f hh₁⟩)
      (mk_le_mk_iff.mpr ⟨h₂.f, congrArg Coalgebra.Hom.f hh₂⟩)
  inj' a b heq := by
    induction a using ind with | _ q₁ hq₁ =>
    induction b using ind with | _ q₂ hq₂ =>
    have hq₁' : W₁ q₁.f := hq₁; have hq₂' : W₁ q₂.f := hq₂
    have hle₁₂ : mk q₁.f hq₁' ≤ mk q₂.f hq₂' := heq.le
    have hle₂₁ : mk q₂.f hq₂' ≤ mk q₁.f hq₁' := heq.ge
    rw [mk_le_mk_iff] at hle₁₂ hle₂₁
    obtain ⟨h₂₁, hh₂₁⟩ := hle₁₂; obtain ⟨h₁₂, hh₁₂⟩ := hle₂₁
    have : Epi q₁.f := hW₁ q₁.f hq₁; have : Epi q₂.f := hW₁ q₂.f hq₂
    exact le_antisymm
      (mk_le_mk_iff.mpr ⟨⟨h₂₁, coalgebra_hom_comm_of_epi hh₂₁⟩, Coalgebra.ext hh₂₁⟩)
      (mk_le_mk_iff.mpr ⟨⟨h₁₂, coalgebra_hom_comm_of_epi hh₁₂⟩, Coalgebra.ext hh₁₂⟩)
  map_rel_iff' {a b} := by
    induction a using ind with | _ q₁ hq₁ =>
    induction b using ind with | _ q₂ hq₂ =>
    have hq₁' : W₁ q₁.f := hq₁; have hq₂' : W₁ q₂.f := hq₂
    change mk q₁.f hq₁' ≤ mk q₂.f hq₂' ↔ mk q₁ hq₁ ≤ mk q₂ hq₂
    rw [mk_le_mk_iff, mk_le_mk_iff]
    refine ⟨fun ⟨h, hh⟩ ↦ ?_, fun ⟨h, hh⟩ ↦ ⟨h.f, congrArg Coalgebra.Hom.f hh⟩⟩
    have : Epi q₂.f := hW₁ q₂.f hq₂
    exact ⟨⟨h, coalgebra_hom_comm_of_epi hh⟩, Coalgebra.ext hh⟩

@[simp, grind =]
theorem orderEmbeddingCoalgebraForget_mk (F : C ⥤ C)
    {W₁ : _root_.CategoryTheory.MorphismProperty C}
    (hW₁ : W₁ ≤ epimorphisms C) {V Q : Coalgebra F} (q : V ⟶ Q)
    (hq : (W₁.inverseImage (Coalgebra.forget F)) q) :
    orderEmbeddingCoalgebraForget F hW₁ V (mk q hq) = mk q.f (hq : W₁ q.f) := rfl

/-- Canonical order isomorphism identifying
`QuotientPoset (Q₁.inverseImage (PointedCoalgebra.forget F I)) V` with
`QuotientPoset Q₁ V.toCoalgebra` for any morphism property `Q₁` on `Coalgebra F`. -/
@[expose]
def orderIsoPointedCoalgebraForget {F : C ⥤ C} {I : C}
    (Q₁ : _root_.CategoryTheory.MorphismProperty (Coalgebra F)) (V : PointedCoalgebra F I) :
    QuotientPoset (Q₁.inverseImage (PointedCoalgebra.forget F I)) V ≃o
      QuotientPoset Q₁ V.toCoalgebra where
  toFun := Quotient.lift
    (fun r : WQuotientRep (Q₁.inverseImage (PointedCoalgebra.forget F I)) V ↦
      mk r.1.hom.toHom r.2)
    fun _ _ ⟨⟨h₁, hh₁⟩, ⟨h₂, hh₂⟩⟩ ↦ le_antisymm
      (mk_le_mk_iff.mpr ⟨h₁.toHom, congrArg PointedCoalgebra.Hom.toHom hh₁⟩)
      (mk_le_mk_iff.mpr ⟨h₂.toHom, congrArg PointedCoalgebra.Hom.toHom hh₂⟩)
  invFun := Quotient.lift
    (fun r : WQuotientRep Q₁ V.toCoalgebra ↦
      let Q' : PointedCoalgebra F I :=
        { toCoalgebra := r.1.right, point := V.point ≫ r.1.hom.f }
      let q' : V ⟶ Q' := { toHom := r.1.hom, point_comp := rfl }
      have hq' : (Q₁.inverseImage (PointedCoalgebra.forget F I)) q' := r.2
      mk q' hq')
    fun _ _ ⟨⟨h₁, hh₁⟩, ⟨h₂, hh₂⟩⟩ ↦ le_antisymm
      (mk_le_mk_iff.mpr
        ⟨{ toHom := h₁
           point_comp := by
             have hf := congrArg Coalgebra.Hom.f hh₁
             dsimp at hf ⊢; rw [Category.assoc, hf] },
          PointedCoalgebra.hom_ext (congrArg Coalgebra.Hom.f hh₁)⟩)
      (mk_le_mk_iff.mpr
        ⟨{ toHom := h₂
           point_comp := by
             have hf := congrArg Coalgebra.Hom.f hh₂
             dsimp at hf ⊢; rw [Category.assoc, hf] },
          PointedCoalgebra.hom_ext (congrArg Coalgebra.Hom.f hh₂)⟩)
  left_inv x := by
    induction x using ind with
    | @h Q₀ q hq =>
      exact Quotient.sound
        ⟨⟨{ toHom := 𝟙 Q₀.toCoalgebra, point_comp := by simp [q.point_comp] },
          PointedCoalgebra.hom_ext (by simp)⟩,
         ⟨{ toHom := 𝟙 Q₀.toCoalgebra, point_comp := by simp [q.point_comp] },
          PointedCoalgebra.hom_ext (by simp)⟩⟩
  right_inv y := by induction y using ind with | _ _ _ => rfl
  map_rel_iff' {x y} := by
    induction x, y using ind₂ with
    | _ q₁ hq₁ q₂ hq₂ =>
      have hq₁' : Q₁ q₁.toHom := hq₁; have hq₂' : Q₁ q₂.toHom := hq₂
      change @LE.le (QuotientPoset Q₁ V.toCoalgebra) _
          (mk q₁.toHom hq₁') (mk q₂.toHom hq₂') ↔ mk q₁ hq₁ ≤ mk q₂ hq₂
      rw [mk_le_mk_iff, mk_le_mk_iff]
      refine ⟨fun ⟨h, hh⟩ ↦ ?_, fun ⟨h, hh⟩ ↦ ⟨h.toHom, congrArg PointedCoalgebra.Hom.toHom hh⟩⟩
      refine ⟨⟨h, ?_⟩, PointedCoalgebra.hom_ext (congrArg Coalgebra.Hom.f hh)⟩
      have hf : q₂.f ≫ h.f = q₁.f := congrArg Coalgebra.Hom.f hh
      rw [← q₂.point_comp, Category.assoc, hf, q₁.point_comp]

@[simp, grind =]
theorem orderIsoPointedCoalgebraForget_apply {F : C ⥤ C} {I : C}
    (Q₁ : _root_.CategoryTheory.MorphismProperty (Coalgebra F))
    {V Q : PointedCoalgebra F I} (q : V ⟶ Q)
    (hq : (Q₁.inverseImage (PointedCoalgebra.forget F I)) q) :
    orderIsoPointedCoalgebraForget Q₁ V (mk q hq) = mk q.toHom (hq : Q₁ q.toHom) := rfl

/-- Order embedding from
`QuotientPoset (W₁.inverseImage (PointedCoalgebra.forget F I ⋙ Coalgebra.forget F)) V` into
`QuotientPoset W₁ V.V` whenever `W₁ ≤ epimorphisms C`. -/
@[expose]
def orderEmbeddingPointedCoalgebra (F : C ⥤ C) (I : C)
    {W₁ : _root_.CategoryTheory.MorphismProperty C}
    (hW₁ : W₁ ≤ epimorphisms C) (V : PointedCoalgebra F I) :
    QuotientPoset (W₁.inverseImage (PointedCoalgebra.forget F I ⋙ Coalgebra.forget F)) V ↪o
      QuotientPoset W₁ V.V :=
  (orderIsoPointedCoalgebraForget (W₁.inverseImage (Coalgebra.forget F)) V).toOrderEmbedding.trans
    (orderEmbeddingCoalgebraForget F hW₁ V.toCoalgebra)

@[simp, grind =]
theorem orderEmbeddingPointedCoalgebra_mk (F : C ⥤ C) (I : C)
    {W₁ : _root_.CategoryTheory.MorphismProperty C}
    (hW₁ : W₁ ≤ epimorphisms C) {V Q : PointedCoalgebra F I} (q : V ⟶ Q)
    (hq : (W₁.inverseImage (PointedCoalgebra.forget F I ⋙ Coalgebra.forget F)) q) :
    orderEmbeddingPointedCoalgebra F I hW₁ V (mk q hq) = mk q.f (hq : W₁ q.f) := rfl

end QuotientPoset

/-- Transfer of `w`-quotient cowellpoweredness along `Coalgebra.forget F` whenever
`W₁ ≤ epimorphisms C`. -/
theorem isQuotientCowellpowered_inverseImage_coalgebraForget.{w', v', u'}
    {C : Type u'} [Category.{v'} C] (F : C ⥤ C)
    {W₁ : _root_.CategoryTheory.MorphismProperty C}
    (hW₁ : W₁ ≤ epimorphisms C) [IsQuotientCowellpowered.{w'} W₁] :
    IsQuotientCowellpowered.{w'} (W₁.inverseImage (Coalgebra.forget F)) where
  small_quotientPoset V :=
    small_of_injective (QuotientPoset.orderEmbeddingCoalgebraForget F hW₁ V).injective

/-- Transfer of `w`-quotient cowellpoweredness along
`PointedCoalgebra.forget F I ⋙ Coalgebra.forget F` whenever `W₁ ≤ epimorphisms C`. -/
theorem isQuotientCowellpowered_inverseImage_pointedCoalgebra.{w', v', u'}
    {C : Type u'} [Category.{v'} C] (F : C ⥤ C) (I : C)
    {W₁ : _root_.CategoryTheory.MorphismProperty C}
    (hW₁ : W₁ ≤ epimorphisms C) [IsQuotientCowellpowered.{w'} W₁] :
    IsQuotientCowellpowered.{w'}
      (W₁.inverseImage (PointedCoalgebra.forget F I ⋙ Coalgebra.forget F)) where
  small_quotientPoset V :=
    small_of_injective (QuotientPoset.orderEmbeddingPointedCoalgebra F I hW₁ V).injective

end MorphismProperty

end WellPoweredAndCowellpoweredTransfer

section ConcreteWitnesses

namespace Endofunctor

open ConcreteCategory
open _root_.CategoryTheory.MorphismProperty
open _root_.CategoryTheory.Endofunctor (Coalgebra)

/-- The deterministic Moore automaton endofunctor `X ↦ Bool × (Bool → X)` preserves weak
pullbacks on `Type`. -/
instance mooreAutomatonFunctor_preservesWeakPullbacks :
    Functor.PreservesWeakPullbacks mooreAutomatonFunctor := by
  rw [Functor.preservesWeakPullbacks_types_iff]
  intro X Y Z f g a b hab
  have h1 : a.1 = b.1 := congrArg (fun p : Bool × (Bool → Z) ↦ p.1) hab
  have h2 : ∀ i : Bool, f (a.2 i) = g (b.2 i) := fun i ↦
    congrFun (congrArg (fun p : Bool × (Bool → Z) ↦ p.2) hab) i
  exact ⟨(a.1, fun i ↦ ⟨(a.2 i, b.2 i), h2 i⟩), Prod.ext rfl rfl, Prod.ext h1 rfl⟩

/-- `mooreAutomatonFunctor` preserves weak kernel pairs. -/
instance instPreservesWeakKernelPairsMooreAutomatonFunctor :
    Functor.PreservesWeakKernelPairs mooreAutomatonFunctor :=
  Functor.PreservesWeakKernelPairs.of_preservesWeakPullbacks mooreAutomatonFunctor

/-- `Mono m ↔ Mono m.f` for morphisms of pointed deterministic Moore automata. -/
theorem PointedCoalgebra.mono_iff_mono_f_mooreAutomaton
    {V₀ V₁ : PointedCoalgebra mooreAutomatonFunctor Unit} (m : V₀ ⟶ V₁) :
    Mono m ↔ Mono m.f := PointedCoalgebra.mono_iff_mono_f m

/-- `fourStateFstHom` is not a monomorphism in `PointedCoalgebra mooreAutomatonFunctor Unit`. -/
theorem not_mono_fourStateFstHom : ¬ Mono fourStateFstHom := by
  rw [PointedCoalgebra.mono_iff_mono_f_mooreAutomaton, mono_iff_injective]
  intro hinj
  have hneq : (false, false) ≠ (false, true) := by decide
  exact hneq (hinj rfl)

/-- Single-state deterministic Moore automaton pointed at `false` with constant output `false`. -/
@[expose]
def constFalsePointedCoalgebra : PointedCoalgebra mooreAutomatonFunctor Unit where
  V := Unit
  str := TypeCat.ofHom fun _ ↦ (false, fun _ ↦ ())
  point := TypeCat.ofHom fun _ ↦ ()

/-- Two-state deterministic Moore automaton pointed at `false` with constant output `false`. -/
@[expose]
def twoStateConstFalsePointedCoalgebra : PointedCoalgebra mooreAutomatonFunctor Unit where
  V := Bool
  str := TypeCat.ofHom fun _ ↦ (false, fun _ ↦ false)
  point := TypeCat.ofHom fun _ ↦ false

/-- Injective non-isomorphism morphism `constFalsePointedCoalgebra ⟶
twoStateConstFalsePointedCoalgebra`. -/
@[expose]
def constFalseInclHom :
    constFalsePointedCoalgebra ⟶ twoStateConstFalsePointedCoalgebra where
  f := TypeCat.ofHom fun _ ↦ false
  h := rfl
  point_comp := rfl

theorem mono_constFalseInclHom : Mono constFalseInclHom :=
  (PointedCoalgebra.mono_iff_mono_f_mooreAutomaton constFalseInclHom).mpr
    ((mono_iff_injective _).mpr fun _ _ _ ↦ rfl)

theorem not_isIso_constFalseInclHom : ¬ IsIso constFalseInclHom := by
  intro hiso
  have htype : IsIso ((PointedCoalgebra.forget mooreAutomatonFunctor Unit ⋙
      _root_.CategoryTheory.Endofunctor.Coalgebra.forget mooreAutomatonFunctor).map
        constFalseInclHom) :=
    _root_.CategoryTheory.Functor.map_isIso _ constFalseInclHom
  obtain ⟨_, hu⟩ := ((isIso_iff_bijective _).mp htype).2 true
  exact Bool.noConfusion hu

/-- Endofunctor `X ↦ {(x₁, x₂, x₃) ∈ X³ | x₁ = x₂ ∨ x₂ = x₃ ∨ x₁ = x₃}` on `Type`. -/
@[expose]
def triadFunctor : Type ⥤ Type where
  obj X := { t : X × X × X // t.1 = t.2.1 ∨ t.2.1 = t.2.2 ∨ t.1 = t.2.2 }
  map f := TypeCat.ofHom fun t ↦
    ⟨(f t.1.1, f t.1.2.1, f t.1.2.2), by
      rcases t.2 with h | h | h
      · exact Or.inl (congrArg f h)
      · exact Or.inr (Or.inl (congrArg f h))
      · exact Or.inr (Or.inr (congrArg f h))⟩

/-- Sharpness witness for weak-kernel-pair preservation in
`Coalgebra.mono_iff_mono_f_of_preservesWeakKernelPairs` and
`PointedCoalgebra.mono_iff_mono_f_of_preservesWeakKernelPairs`. -/
theorem exists_mono_coalgebra_not_mono_f :
    ∃ (V₀ V₁ : PointedCoalgebra triadFunctor Unit) (m : V₀ ⟶ V₁),
      Mono m ∧ (∀ {Z : Coalgebra triadFunctor} (u v : Z ⟶ V₀.toCoalgebra),
        u ≫ m.toHom = v ≫ m.toHom → u = v) ∧
        ¬ Mono m.f ∧ ¬ Functor.PreservesWeakKernelPairs triadFunctor := by
  let V₀ : PointedCoalgebra triadFunctor Unit :=
    { V := Bool
      str := TypeCat.ofHom fun b ↦
        if b then ⟨(false, true, true), Or.inr (Or.inl rfl)⟩
        else ⟨(false, false, true), Or.inl rfl⟩
      point := TypeCat.ofHom fun _ ↦ false }
  let V₁ : PointedCoalgebra triadFunctor Unit :=
    { V := Unit
      str := TypeCat.ofHom fun _ ↦ ⟨((), (), ()), Or.inl rfl⟩
      point := TypeCat.ofHom fun _ ↦ () }
  let m : V₀ ⟶ V₁ :=
    { f := TypeCat.ofHom fun _ ↦ (), h := by ext b; cases b <;> rfl, point_comp := rfl }
  have hmono_coalg_law : ∀ {Z : Coalgebra triadFunctor} (u v : Z ⟶ V₀.toCoalgebra),
      u ≫ m.toHom = v ≫ m.toHom → u = v := by
    intro Z u v _
    ext z
    by_contra huv
    cases hstr : Z.str z with
    | mk t hz =>
      rcases t with ⟨z₁, z₂, z₃⟩
      have hzu : (u.f z₁, u.f z₂, u.f z₃) = (V₀.str (u.f z)).1 := by
        have h1 := congrArg Subtype.val (types_congr_hom u.h z)
        rw [types_comp_apply, types_comp_apply, hstr] at h1
        exact h1
      have hzv : (v.f z₁, v.f z₂, v.f z₃) = (V₀.str (v.f z)).1 := by
        have h1 := congrArg Subtype.val (types_congr_hom v.h z)
        rw [types_comp_apply, types_comp_apply, hstr] at h1
        exact h1
      cases hub : u.f z <;> cases hvb : v.f z
      · exact huv (hub.trans hvb.symm)
      · rw [hub] at hzu; rw [hvb] at hzv
        rcases hz with h12 | h23 | h13
        · have hft : false = true :=
            (congrArg (fun p : Bool × Bool × Bool ↦ p.1) hzv).symm.trans
              ((congrArg v.f h12).trans (congrArg (fun p : Bool × Bool × Bool ↦ p.2.1) hzv))
          cases hft
        · have hft : false = true :=
            (congrArg (fun p : Bool × Bool × Bool ↦ p.2.1) hzu).symm.trans
              ((congrArg u.f h23).trans (congrArg (fun p : Bool × Bool × Bool ↦ p.2.2) hzu))
          cases hft
        · have hft : false = true :=
            (congrArg (fun p : Bool × Bool × Bool ↦ p.1) hzu).symm.trans
              ((congrArg u.f h13).trans (congrArg (fun p : Bool × Bool × Bool ↦ p.2.2) hzu))
          cases hft
      · rw [hub] at hzu; rw [hvb] at hzv
        rcases hz with h12 | h23 | h13
        · have hft : false = true :=
            (congrArg (fun p : Bool × Bool × Bool ↦ p.1) hzu).symm.trans
              ((congrArg u.f h12).trans (congrArg (fun p : Bool × Bool × Bool ↦ p.2.1) hzu))
          cases hft
        · have hft : false = true :=
            (congrArg (fun p : Bool × Bool × Bool ↦ p.2.1) hzv).symm.trans
              ((congrArg v.f h23).trans (congrArg (fun p : Bool × Bool × Bool ↦ p.2.2) hzv))
          cases hft
        · have hft : false = true :=
            (congrArg (fun p : Bool × Bool × Bool ↦ p.1) hzv).symm.trans
              ((congrArg v.f h13).trans (congrArg (fun p : Bool × Bool × Bool ↦ p.2.2) hzv))
          cases hft
      · exact huv (hub.trans hvb.symm)
  have hmono_coalg : @Mono (Coalgebra triadFunctor) _ V₀.toCoalgebra V₁.toCoalgebra m.toHom :=
    ⟨fun u v h ↦ hmono_coalg_law u v h⟩
  have hmono_pt : Mono m :=
    (PointedCoalgebra.forget triadFunctor Unit).mono_of_mono_map hmono_coalg
  have hnot_mono_f : ¬ Mono m.f := by
    rw [mono_iff_injective]; intro hinj; have hft : false = true := hinj rfl; cases hft
  have hnot_pres : ¬ Functor.PreservesWeakKernelPairs triadFunctor := by
    intro hpres
    exact hnot_mono_f ((Coalgebra.mono_iff_mono_f_of_preservesWeakKernelPairs
      (F := triadFunctor) (fun _ ↦ inferInstance) m.toHom).mp hmono_coalg)
  exact ⟨V₀, V₁, m, hmono_pt, hmono_coalg_law, hnot_mono_f, hnot_pres⟩

private lemma mooreAutomatonFunctor_mono {X Y : Type} {m : X ⟶ Y}
    (hm : monomorphisms Type m) :
    monomorphisms Type (mooreAutomatonFunctor.map m) := by
  rw [monomorphisms.iff, mono_iff_injective] at hm ⊢
  intro x y hxy
  exact Prod.ext (congrArg (fun p : Bool × (Bool → Y) ↦ p.1) hxy)
    (funext fun b ↦ hm (congrFun (congrArg (fun p : Bool × (Bool → Y) ↦ p.2) hxy) b))

/-- Subobject well-poweredness of `Coalgebra mooreAutomatonFunctor` for monomorphisms. -/
instance instIsSubobjectWellPoweredMooreAutomaton :
    MorphismProperty.IsSubobjectWellPowered.{0}
      ((monomorphisms Type).inverseImage
        (_root_.CategoryTheory.Endofunctor.Coalgebra.forget mooreAutomatonFunctor)) :=
  MorphismProperty.isSubobjectWellPowered_inverseImage_coalgebraForget mooreAutomatonFunctor
    le_rfl fun _ _ _ hm ↦ mooreAutomatonFunctor_mono hm

/-- Subobject well-poweredness of `PointedCoalgebra mooreAutomatonFunctor Unit` for
monomorphisms. -/
instance instIsSubobjectWellPoweredPointedMooreAutomaton :
    MorphismProperty.IsSubobjectWellPowered.{0}
      ((monomorphisms Type).inverseImage
        (PointedCoalgebra.forget mooreAutomatonFunctor Unit ⋙
          _root_.CategoryTheory.Endofunctor.Coalgebra.forget mooreAutomatonFunctor)) :=
  MorphismProperty.isSubobjectWellPowered_inverseImage_pointedCoalgebra mooreAutomatonFunctor Unit
    le_rfl fun _ _ _ hm ↦ mooreAutomatonFunctor_mono hm

/-- Quotient cowellpoweredness of `Coalgebra mooreAutomatonFunctor` for epimorphisms. -/
instance instIsQuotientCowellpoweredMooreAutomaton :
    MorphismProperty.IsQuotientCowellpowered.{0}
      ((epimorphisms Type).inverseImage
        (_root_.CategoryTheory.Endofunctor.Coalgebra.forget mooreAutomatonFunctor)) :=
  MorphismProperty.isQuotientCowellpowered_inverseImage_coalgebraForget mooreAutomatonFunctor le_rfl

/-- Quotient cowellpoweredness of `PointedCoalgebra mooreAutomatonFunctor Unit` for
epimorphisms. -/
instance instIsQuotientCowellpoweredPointedMooreAutomaton :
    MorphismProperty.IsQuotientCowellpowered.{0}
      ((epimorphisms Type).inverseImage
        (PointedCoalgebra.forget mooreAutomatonFunctor Unit ⋙
          _root_.CategoryTheory.Endofunctor.Coalgebra.forget mooreAutomatonFunctor)) :=
  MorphismProperty.isQuotientCowellpowered_inverseImage_pointedCoalgebra
    mooreAutomatonFunctor Unit le_rfl

end Endofunctor

end ConcreteWitnesses

end PaperLib.CategoryTheory
