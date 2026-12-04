/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.CategoryTheory.Functor.TopologicalLift
public import PaperLib.Order.CompleteLattice.InflationaryFixedPoint
public import Mathlib.CategoryTheory.Adjunction.Reflective

/-!
# Deflationary Functors, Coreflective Subcategories, and Topologicity of Fixed Points

Building on `PaperLib.Order.CompleteLattice.InflationaryFixedPoint` and
`PaperLib.CategoryTheory.Functor.TopologicalLift`, this module develops the theory of
deflationary (fiberwise inflationary) operator families on complete-lattice fibers of a fibered
concrete functor over a base category `C`, proved unconditionally under standard Lean axioms:

1. **Fixed-point fibers and full inclusion**: `PaperLib.CategoryTheory.FixedFiber`
   (`{s : Fiber L // T L s = s}`), the restricted continuity predicate
   `PaperLib.CategoryTheory.FixedIsContinuousLift`, and the full and faithful inclusion functor
   `PaperLib.CategoryTheory.deflationaryInclusionFunctor` into
   `CategoryTheory.FiberedTotalCat`.
2. **Deflationary functors and fixed-point coreflection**:
   `PaperLib.CategoryTheory.IsDeflationaryFunctor` (inflationary in the fineness lattice order `≤`
   via `Order.IsInflationaryOperator`, hence deflationary in `CategoryTheory.FiberCatLe`),
   automatic monotonicity under aligned fiber orders, continuity preservation of the Knaster–Tarski
   closure `Order.closureFixedPoint`, the coreflector functor
   `PaperLib.CategoryTheory.deflationaryCoreflectorFunctor`, the coreflection adjunction
   `PaperLib.CategoryTheory.deflationaryCoreflectionAdjunction` with invertible unit, and
   `PaperLib.CategoryTheory.coreflectiveDeflationaryInclusionFunctor`.
3. **Topologicity of fixed-point subcategories**: creation of final lifts in ambient fibers
   (`PaperLib.CategoryTheory.IsDeflationaryFunctor.fixed_of_isFinalFiberLift`) and inheritance of
   both `CategoryTheory.HasFinalFiberLifts` and `CategoryTheory.HasInitialFiberLifts` on
   `PaperLib.CategoryTheory.FixedFiber`.
4. **Pointed-subset closure coreflection and counterexample**:
   `PaperLib.CategoryTheory.OptionPreimageLift` over `Type u`, the basepoint-adjoining
   deflationary functor `PaperLib.CategoryTheory.insertNoneOperator` with its concrete coreflection
   adjunction, and the basepoint-stripping operator `PaperLib.CategoryTheory.eraseNoneOperator`
   (monotone and continuity-preserving, yet not deflationary).

## Main definitions

- `PaperLib.CategoryTheory.FixedFiber`, `PaperLib.CategoryTheory.FixedIsContinuousLift`,
  `PaperLib.CategoryTheory.IsDeflationaryFunctor`: the subtype of $T_L$-fixed fiber structures,
  restricted continuity, and the predicate for a fiberwise inflationary, continuity-preserving
  family of operators.
- `PaperLib.CategoryTheory.deflationaryInclusionFunctor`,
  `PaperLib.CategoryTheory.deflationaryCoreflectorFunctor`,
  `PaperLib.CategoryTheory.deflationaryCoreflectionAdjunction`,
  `PaperLib.CategoryTheory.coreflectiveDeflationaryInclusionFunctor`: the full and faithful
  inclusion functor, fixed-point coreflector functor $S^\infty$, coreflection adjunction with
  invertible unit, and `CategoryTheory.Coreflective` witness.
- `PaperLib.CategoryTheory.OptionPreimageLift`,
  `PaperLib.CategoryTheory.optionPreimageFinalLiftSet`,
  `PaperLib.CategoryTheory.insertNoneOperator`,
  `PaperLib.CategoryTheory.insertNoneCoreflectionAdjunction`,
  `PaperLib.CategoryTheory.eraseNoneOperator`: pointed-subset preimage continuity, explicit final
  lift sets, basepoint-adjoining closure operator with coreflection adjunction, and
  basepoint-stripping operator.

## Main results

- `PaperLib.CategoryTheory.IsFiberedFunctor.fixed`,
  `PaperLib.CategoryTheory.instFaithfulDeflationaryInclusionFunctor`,
  `PaperLib.CategoryTheory.instFullDeflationaryInclusionFunctor`,
  `PaperLib.CategoryTheory.IsDeflationaryFunctor.of_aligned`: restricted fibered functor structure,
  full faithfulness of the inclusion functor, and aligned-order criterion for deflationary functors.
- `PaperLib.CategoryTheory.IsDeflationaryFunctor.isContinuousLift_closureFixedPoint`,
  `PaperLib.CategoryTheory.IsDeflationaryFunctor.isContinuousLift_closureFixedPoint_iff`,
  `PaperLib.CategoryTheory.isIso_deflationaryCoreflectionAdjunction_unit`: functoriality and
  universal property of $S^\infty$ and invertibility of the coreflection unit.
- `PaperLib.CategoryTheory.IsDeflationaryFunctor.fixed_of_isFinalFiberLift`,
  `PaperLib.CategoryTheory.IsDeflationaryFunctor.hasFinalFiberLifts_fixed`,
  `PaperLib.CategoryTheory.IsDeflationaryFunctor.hasInitialFiberLifts_fixed`: creation of final
  lifts and inheritance of final and initial lifts on `PaperLib.CategoryTheory.FixedFiber`.
- `PaperLib.CategoryTheory.isDeflationaryFunctor_insertNoneOperator`,
  `PaperLib.CategoryTheory.closureFixedPoint_insertNoneOperator`,
  `PaperLib.CategoryTheory.nontrivial_fixedFiber_insertNoneOperator`,
  `PaperLib.CategoryTheory.instCoreflectiveInsertNoneInclusionFunctor`,
  `PaperLib.CategoryTheory.monotone_eraseNoneOperator`,
  `PaperLib.CategoryTheory.optionPreimageLift_eraseNoneOperator`,
  `PaperLib.CategoryTheory.not_isDeflationaryFunctor_eraseNoneOperator`: concrete coreflection
  instance on pointed subsets and separating non-deflationary counterexample.

## References

- J. Adámek, H. Herrlich, and G. E. Strecker, *Abstract and Concrete Categories: The Joy of Cats*,
  John Wiley & Sons, New York, 1990, Ch. V–VI.
- [B. A. Davey and H. A. Priestley, *Introduction to lattices and order*][davey_priestley] (2002),
  2nd ed., Cambridge University Press, New York, Ch. 7–8, ISBN 0-521-78451-4,
  doi:10.1017/CBO9780511809088, MR1902334.
- S. Mac Lane, *Categories for the Working Mathematician*, 2nd ed., Graduate Texts in Mathematics
  **5**, Springer-Verlag, New York, 1998, Ch. IV, ISBN 978-0-387-98403-2,
  doi:10.1007/978-1-4757-4721-8, MR1712872.
- [E. Riehl, *Category theory in context*][riehl2017] (2017), Dover Publications, Ch. 4,
  ISBN 048680903X.

## Tags

category theory, fibered functor, deflationary functor, coreflective subcategory,
Knaster-Tarski fixed point, topological functor
-/

public section

open CategoryTheory Order

namespace PaperLib.CategoryTheory

section DeflationaryFunctorsAndCoreflections

/- Explicit universe variables `u`, `v`, `w`, `w'` match the base category `C : Type u` with
`Category.{v} C`, fibers `Fiber : C → Type w`, and `Sort w'`-indexed sources and sinks. -/
universe w' w v u

variable {C : Type u} {Fiber : C → Type w}

/-- Given a family of fiber operators $T_L : F(L) \to F(L)$, `PaperLib.CategoryTheory.FixedFiber`
is the subtype of $T_L$-fixed structures over $L$. -/
abbrev FixedFiber (T : ∀ L : C, Fiber L → Fiber L) (L : C) : Type w :=
  { s : Fiber L // T L s = s }

/-- Definitional unfolding of `PaperLib.CategoryTheory.FixedFiber`. -/
theorem fixedFiber_def (T : ∀ L : C, Fiber L → Fiber L) (L : C) :
    FixedFiber T L = { s : Fiber L // T L s = s } :=
  rfl

variable [Category.{v} C]
variable {IsContinuousLift : ∀ {L L' : C}, (L ⟶ L') → Fiber L → Fiber L' → Prop}

variable (IsContinuousLift) in
/-- Continuity relation restricted to the $T$-fixed fibers `PaperLib.CategoryTheory.FixedFiber`. -/
def FixedIsContinuousLift (T : ∀ L : C, Fiber L → Fiber L) {L L' : C} (φ : L ⟶ L')
    (s : FixedFiber T L) (s' : FixedFiber T L') : Prop :=
  IsContinuousLift φ s.val s'.val

variable (IsContinuousLift) in
/-- Definitional characterization of `PaperLib.CategoryTheory.FixedIsContinuousLift`. -/
theorem fixedIsContinuousLift_def (T : ∀ L : C, Fiber L → Fiber L) {L L' : C} (φ : L ⟶ L')
    (s : FixedFiber T L) (s' : FixedFiber T L') :
    FixedIsContinuousLift IsContinuousLift T φ s s' ↔ IsContinuousLift φ s.val s'.val :=
  Iff.rfl

variable (IsContinuousLift) in
/-- `PaperLib.CategoryTheory.FixedIsContinuousLift` holds if and only if the ambient continuity
relation holds on the underlying fiber structures. -/
@[grind =]
lemma fixedIsContinuousLift_iff (T : ∀ L : C, Fiber L → Fiber L) {L L' : C} (φ : L ⟶ L')
    (s : FixedFiber T L) (s' : FixedFiber T L') :
    FixedIsContinuousLift IsContinuousLift T φ s s' ↔ IsContinuousLift φ s.val s'.val :=
  Iff.rfl

/-- If a continuity relation $R$ defines a fibered concrete functor over $\mathcal{C}$, its
restriction `PaperLib.CategoryTheory.FixedIsContinuousLift` to $T$-fixed fibers also defines a
fibered concrete functor. -/
lemma IsFiberedFunctor.fixed (hF : IsFiberedFunctor IsContinuousLift)
    (T : ∀ L : C, Fiber L → Fiber L) :
    IsFiberedFunctor (FixedIsContinuousLift IsContinuousLift T) :=
  (isFiberedFunctor_iff _).mpr ⟨fun L s ↦ hF.id L s.val, fun hφ hψ ↦ hF.comp hφ hψ⟩

variable (IsContinuousLift) in
/-- The full and faithful inclusion functor from the $T$-fixed subcategory into the ambient total
category `CategoryTheory.FiberedTotalCat`. -/
@[expose, simps]
def deflationaryInclusionFunctor (T : ∀ L : C, Fiber L → Fiber L)
    [Fact (IsFiberedFunctor IsContinuousLift)]
    [Fact (IsFiberedFunctor (FixedIsContinuousLift IsContinuousLift T))] :
    FiberedTotalCat (FixedIsContinuousLift IsContinuousLift T) ⥤
      FiberedTotalCat IsContinuousLift where
  obj X := ⟨X.base, X.fiber.val⟩
  map f := ⟨f.val, (fixedIsContinuousLift_iff _ _ _ _ _).mp f.property⟩
  map_id _ := rfl
  map_comp _ _ := rfl

variable (IsContinuousLift) in
/-- Definitional characterization of `PaperLib.CategoryTheory.deflationaryInclusionFunctor`. -/
theorem deflationaryInclusionFunctor_def (T : ∀ L : C, Fiber L → Fiber L)
    [Fact (IsFiberedFunctor IsContinuousLift)]
    [Fact (IsFiberedFunctor (FixedIsContinuousLift IsContinuousLift T))] :
    deflationaryInclusionFunctor IsContinuousLift T =
      { obj := fun X ↦ ⟨X.base, X.fiber.val⟩
        map := fun f ↦ ⟨f.val, (fixedIsContinuousLift_iff _ _ _ _ _).mp f.property⟩
        map_id := fun _ ↦ rfl
        map_comp := fun _ _ ↦ rfl } :=
  rfl

/- Keyed on syntactic applications of `PaperLib.CategoryTheory.deflationaryInclusionFunctor`, so no
search loops or diamonds can arise. -/
variable (IsContinuousLift) in
/-- The inclusion functor `PaperLib.CategoryTheory.deflationaryInclusionFunctor` is faithful. -/
instance instFaithfulDeflationaryInclusionFunctor (T : ∀ L : C, Fiber L → Fiber L)
    [Fact (IsFiberedFunctor IsContinuousLift)]
    [Fact (IsFiberedFunctor (FixedIsContinuousLift IsContinuousLift T))] :
    (deflationaryInclusionFunctor IsContinuousLift T).Faithful where
  map_injective h := FiberedTotalCat.hom_ext (congrArg Subtype.val h)

/- Keyed on syntactic applications of `PaperLib.CategoryTheory.deflationaryInclusionFunctor`, so no
search loops or diamonds can arise. -/
variable (IsContinuousLift) in
/-- The inclusion functor `PaperLib.CategoryTheory.deflationaryInclusionFunctor` is full. -/
instance instFullDeflationaryInclusionFunctor (T : ∀ L : C, Fiber L → Fiber L)
    [Fact (IsFiberedFunctor IsContinuousLift)]
    [Fact (IsFiberedFunctor (FixedIsContinuousLift IsContinuousLift T))] :
    (deflationaryInclusionFunctor IsContinuousLift T).Full where
  map_surjective f := ⟨⟨f.val, (fixedIsContinuousLift_iff _ _ _ _ _).mpr f.property⟩, rfl⟩

variable [∀ L : C, CompleteLattice (Fiber L)]

variable (IsContinuousLift) in
/-- A family of fiber operators $T_L : F(L) \to F(L)$ on complete-lattice fibers is a
*deflationary functor* (inflationary in the fineness lattice order $\le$ and deflationary in the
categorical order $\sqsubseteq$) if each $T_L$ is monotone and extensive ($s \le T_L(s)$), every
identity $\mathrm{id}_L : (L, T_L(s)) \to (L, s)$ lifts continuously, and continuous morphisms
lift to continuous morphisms between $T$-images. -/
def IsDeflationaryFunctor (T : ∀ L : C, Fiber L → Fiber L) : Prop :=
  (∀ L : C, IsInflationaryOperator (T L)) ∧
    (∀ (L : C) (s : Fiber L), FiberCatLe IsContinuousLift (T L s) s) ∧
    ∀ {L L' : C} {φ : L ⟶ L'} {s : Fiber L} {s' : Fiber L'},
      IsContinuousLift φ s s' → IsContinuousLift φ (T L s) (T L' s')

variable (IsContinuousLift) in
/-- Definitional characterization of `PaperLib.CategoryTheory.IsDeflationaryFunctor`. -/
theorem isDeflationaryFunctor_def (T : ∀ L : C, Fiber L → Fiber L) :
    IsDeflationaryFunctor IsContinuousLift T ↔
      (∀ L : C, IsInflationaryOperator (T L)) ∧
        (∀ (L : C) (s : Fiber L), FiberCatLe IsContinuousLift (T L s) s) ∧
        ∀ {L L' : C} {φ : L ⟶ L'} {s : Fiber L} {s' : Fiber L'},
          IsContinuousLift φ s s' → IsContinuousLift φ (T L s) (T L' s') :=
  Iff.rfl

variable (IsContinuousLift) in
/-- Unfolding characterization of `PaperLib.CategoryTheory.IsDeflationaryFunctor` in terms of
fiberwise inflationarity, categorical deflationarity on identities, and preservation of continuous
lifts. -/
@[grind =]
lemma isDeflationaryFunctor_iff (T : ∀ L : C, Fiber L → Fiber L) :
    IsDeflationaryFunctor IsContinuousLift T ↔
      (∀ L : C, IsInflationaryOperator (T L)) ∧
        (∀ (L : C) (s : Fiber L), FiberCatLe IsContinuousLift (T L s) s) ∧
        ∀ {L L' : C} {φ : L ⟶ L'} {s : Fiber L} {s' : Fiber L'},
          IsContinuousLift φ s s' → IsContinuousLift φ (T L s) (T L' s') :=
  Iff.rfl

/-- Every fiber operator $T_L$ of a deflationary functor satisfies
`Order.IsInflationaryOperator`. -/
lemma IsDeflationaryFunctor.isInflationaryOperator {T : ∀ L : C, Fiber L → Fiber L}
    (hT : IsDeflationaryFunctor IsContinuousLift T) (L : C) :
    IsInflationaryOperator (T L) :=
  hT.1 L

/-- Every fiber operator $T_L$ of a deflationary functor is extensive ($s \le T_L(s)$). -/
lemma IsDeflationaryFunctor.le_apply {T : ∀ L : C, Fiber L → Fiber L}
    (hT : IsDeflationaryFunctor IsContinuousLift T) (L : C) (s : Fiber L) :
    s ≤ T L s :=
  (hT.1 L).le_apply s

/-- Every fiber operator $T_L$ of a deflationary functor is monotone. -/
lemma IsDeflationaryFunctor.monotone {T : ∀ L : C, Fiber L → Fiber L}
    (hT : IsDeflationaryFunctor IsContinuousLift T) (L : C) :
    Monotone (T L) :=
  (hT.1 L).monotone

/-- Every fiber operator $T_L$ of a deflationary functor satisfies $T_L(s) \sqsubseteq s$ in
`CategoryTheory.FiberCatLe`. -/
lemma IsDeflationaryFunctor.fiberCatLe_self {T : ∀ L : C, Fiber L → Fiber L}
    (hT : IsDeflationaryFunctor IsContinuousLift T) (L : C) (s : Fiber L) :
    FiberCatLe IsContinuousLift (T L s) s :=
  hT.2.1 L s

/-- A deflationary functor preserves continuous lifts along base morphisms. -/
lemma IsDeflationaryFunctor.map_continuous {T : ∀ L : C, Fiber L → Fiber L}
    (hT : IsDeflationaryFunctor IsContinuousLift T) {L L' : C} {φ : L ⟶ L'}
    {s : Fiber L} {s' : Fiber L'} (hφ : IsContinuousLift φ s s') :
    IsContinuousLift φ (T L s) (T L' s') :=
  hT.2.2 hφ

/-- Under an aligned fiber order, any extensive family of fiber operators $T_L$ that preserves
morphism continuity automatically satisfies monotonicity and categorical deflationarity, hence is a
deflationary functor. -/
lemma IsDeflationaryFunctor.of_aligned (hOrd : IsAlignedFiberOrder IsContinuousLift)
    {T : ∀ L : C, Fiber L → Fiber L} (hLe : ∀ (L : C) (s : Fiber L), s ≤ T L s)
    (hMap : ∀ {L L' : C} {φ : L ⟶ L'} {s : Fiber L} {s' : Fiber L'},
      IsContinuousLift φ s s' → IsContinuousLift φ (T L s) (T L' s')) :
    IsDeflationaryFunctor IsContinuousLift T :=
  ⟨fun L ↦ (isInflationaryOperator_iff _).mpr
      ⟨fun _ _ hst ↦ (hOrd.le_iff _ _).mpr (hMap ((hOrd.le_iff _ _).mp hst)), hLe L⟩,
    fun L s ↦ (hOrd.le_iff_fiberCatLe s (T L s)).mp (hLe L s), hMap⟩

/-- *Functoriality of the fixed-point closure*: Under a fibered concrete functor with aligned
fiber order and single-morphism final lifts, if $T$ is a deflationary functor, then the least
fixed-point closure operator $S^\infty_L$ (`Order.closureFixedPoint`) preserves continuity of all
base morphisms. -/
theorem IsDeflationaryFunctor.isContinuousLift_closureFixedPoint
    (hF : IsFiberedFunctor IsContinuousLift) (hOrd : IsAlignedFiberOrder IsContinuousLift)
    (hFinal : HasSingleFinalFiberLifts IsContinuousLift) {T : ∀ L : C, Fiber L → Fiber L}
    (hT : IsDeflationaryFunctor IsContinuousLift T)
    {L L' : C} {φ : L ⟶ L'} {s : Fiber L} {s' : Fiber L'} (hφ : IsContinuousLift φ s s') :
    IsContinuousLift φ (closureFixedPoint (T L) s) (closureFixedPoint (T L') s') := by
  let sInfL := closureFixedPoint (T L) s
  obtain ⟨tFinal, htFinal₁, htFinal₂⟩ := hFinal.exists_lift φ sInfL
  have hChar : ∀ u : Fiber L', u ≤ tFinal ↔ IsContinuousLift φ sInfL u := by
    intro u
    rw [hOrd.le_iff u tFinal]
    refine ⟨fun hu ↦ ?_, fun hu ↦ htFinal₂ L' u (𝟙 L') (by rwa [Category.comp_id])⟩
    rw [← Category.comp_id φ]
    exact hF.comp htFinal₁ hu
  have hs'le : s' ≤ tFinal :=
    (hChar s').mpr (hOrd.isContinuousLift_of_le_left hF (le_closureFixedPoint (T L) s) hφ)
  have htFixed : T L' tFinal ≤ tFinal := by
    rw [hChar (T L' tFinal)]
    have hCont := hT.map_continuous htFinal₁
    rwa [(hT.isInflationaryOperator L).closureFixedPoint_fixed s] at hCont
  exact (hChar (closureFixedPoint (T L') s')).mp
    (closureFixedPoint_le hs'le htFixed)

/-- *Coreflective universal property of the fixed-point closure*: For any $T_L$-fixed structure
$s \in F(L)$ and any $s' \in F(L')$, a morphism $\varphi : L \to L'$ lifts continuously from
$(L, s)$ to $(L', S^\infty_{L'}(s'))$ if and only if it lifts continuously from $(L, s)$ to
$(L', s')$. -/
theorem IsDeflationaryFunctor.isContinuousLift_closureFixedPoint_iff
    (hF : IsFiberedFunctor IsContinuousLift) (hOrd : IsAlignedFiberOrder IsContinuousLift)
    (hFinal : HasSingleFinalFiberLifts IsContinuousLift) {T : ∀ L : C, Fiber L → Fiber L}
    (hT : IsDeflationaryFunctor IsContinuousLift T)
    {L L' : C} {s : Fiber L} (hs : T L s = s) (s' : Fiber L') (φ : L ⟶ L') :
    IsContinuousLift φ s (closureFixedPoint (T L') s') ↔ IsContinuousLift φ s s' := by
  refine ⟨fun h ↦ hOrd.isContinuousLift_of_le_right hF h
    (le_closureFixedPoint (T L') s'), fun h ↦ ?_⟩
  have hCont := hT.isContinuousLift_closureFixedPoint hF hOrd hFinal h
  rwa [((hT.isInflationaryOperator L).closureFixedPoint_eq_self_iff s).mpr hs] at hCont

/-- The coreflector functor from `CategoryTheory.FiberedTotalCat` into the $T$-fixed subcategory,
sending $(L, s)$ to $(L, S^\infty_L(s))$. -/
@[expose, simps]
def deflationaryCoreflectorFunctor
    (hOrd : IsAlignedFiberOrder IsContinuousLift)
    (hFinal : HasSingleFinalFiberLifts IsContinuousLift) {T : ∀ L : C, Fiber L → Fiber L}
    (hT : IsDeflationaryFunctor IsContinuousLift T)
    [hF : Fact (IsFiberedFunctor IsContinuousLift)]
    [Fact (IsFiberedFunctor (FixedIsContinuousLift IsContinuousLift T))] :
    FiberedTotalCat IsContinuousLift ⥤
      FiberedTotalCat (FixedIsContinuousLift IsContinuousLift T) where
  obj X := ⟨X.base, ⟨closureFixedPoint (T X.base) X.fiber,
    (hT.isInflationaryOperator X.base).closureFixedPoint_fixed X.fiber⟩⟩
  map f := ⟨f.val, (fixedIsContinuousLift_iff _ _ _ _ _).mpr
    (hT.isContinuousLift_closureFixedPoint hF.out hOrd hFinal f.property)⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Definitional characterization of `PaperLib.CategoryTheory.deflationaryCoreflectorFunctor`. -/
theorem deflationaryCoreflectorFunctor_def
    (hOrd : IsAlignedFiberOrder IsContinuousLift)
    (hFinal : HasSingleFinalFiberLifts IsContinuousLift) {T : ∀ L : C, Fiber L → Fiber L}
    (hT : IsDeflationaryFunctor IsContinuousLift T)
    [hF : Fact (IsFiberedFunctor IsContinuousLift)]
    [Fact (IsFiberedFunctor (FixedIsContinuousLift IsContinuousLift T))] :
    deflationaryCoreflectorFunctor hOrd hFinal hT =
      { obj := fun X ↦ ⟨X.base, ⟨closureFixedPoint (T X.base) X.fiber,
          (hT.isInflationaryOperator X.base).closureFixedPoint_fixed X.fiber⟩⟩
        map := fun f ↦ ⟨f.val, (fixedIsContinuousLift_iff _ _ _ _ _).mpr
          (hT.isContinuousLift_closureFixedPoint hF.out hOrd hFinal f.property)⟩
        map_id := fun _ ↦ rfl
        map_comp := fun _ _ ↦ rfl } :=
  rfl

/-- The coreflection adjunction between `PaperLib.CategoryTheory.deflationaryInclusionFunctor` and
`PaperLib.CategoryTheory.deflationaryCoreflectorFunctor`, exhibiting the $T$-fixed subcategory as a
coreflective subcategory of `CategoryTheory.FiberedTotalCat`. -/
@[expose, simps]
def deflationaryCoreflectionAdjunction
    (hOrd : IsAlignedFiberOrder IsContinuousLift)
    (hFinal : HasSingleFinalFiberLifts IsContinuousLift) {T : ∀ L : C, Fiber L → Fiber L}
    (hT : IsDeflationaryFunctor IsContinuousLift T)
    [hF : Fact (IsFiberedFunctor IsContinuousLift)]
    [Fact (IsFiberedFunctor (FixedIsContinuousLift IsContinuousLift T))] :
    deflationaryInclusionFunctor IsContinuousLift T ⊣
      deflationaryCoreflectorFunctor hOrd hFinal hT where
  unit :=
    { app X := ⟨𝟙 X.base, (fixedIsContinuousLift_iff _ _ _ _ _).mpr <|
        (hT.isContinuousLift_closureFixedPoint_iff hF.out hOrd hFinal X.fiber.property
          X.fiber.val (𝟙 X.base)).mpr (hF.out.id X.base X.fiber.val)⟩
      naturality _ _ f :=
        FiberedTotalCat.hom_ext ((Category.comp_id f.val).trans (Category.id_comp f.val).symm) }
  counit :=
    { app Y := ⟨𝟙 Y.base, (hOrd.le_iff Y.fiber (closureFixedPoint (T Y.base) Y.fiber)).mp
        (le_closureFixedPoint (T Y.base) Y.fiber)⟩
      naturality _ _ f :=
        FiberedTotalCat.hom_ext ((Category.comp_id f.val).trans (Category.id_comp f.val).symm) }
  left_triangle_components X := FiberedTotalCat.hom_ext (Category.comp_id (𝟙 X.base))
  right_triangle_components Y := FiberedTotalCat.hom_ext (Category.id_comp (𝟙 Y.base))

/-- The unit of `PaperLib.CategoryTheory.deflationaryCoreflectionAdjunction` is a natural
isomorphism. -/
theorem isIso_deflationaryCoreflectionAdjunction_unit
    (hOrd : IsAlignedFiberOrder IsContinuousLift)
    (hFinal : HasSingleFinalFiberLifts IsContinuousLift) {T : ∀ L : C, Fiber L → Fiber L}
    (hT : IsDeflationaryFunctor IsContinuousLift T)
    [Fact (IsFiberedFunctor IsContinuousLift)]
    [Fact (IsFiberedFunctor (FixedIsContinuousLift IsContinuousLift T))] :
    IsIso (deflationaryCoreflectionAdjunction hOrd hFinal hT).unit :=
  inferInstance

/-- Under aligned fiber order and single-morphism final lifts, the full and faithful inclusion
functor `PaperLib.CategoryTheory.deflationaryInclusionFunctor` of the $T$-fixed subcategory is a
`CategoryTheory.Coreflective` inclusion into `CategoryTheory.FiberedTotalCat`. -/
@[expose, simps, instance_reducible]
def coreflectiveDeflationaryInclusionFunctor
    (hOrd : IsAlignedFiberOrder IsContinuousLift)
    (hFinal : HasSingleFinalFiberLifts IsContinuousLift) {T : ∀ L : C, Fiber L → Fiber L}
    (hT : IsDeflationaryFunctor IsContinuousLift T)
    [Fact (IsFiberedFunctor IsContinuousLift)]
    [Fact (IsFiberedFunctor (FixedIsContinuousLift IsContinuousLift T))] :
    Coreflective (deflationaryInclusionFunctor IsContinuousLift T) where
  R := deflationaryCoreflectorFunctor hOrd hFinal hT
  adj := deflationaryCoreflectionAdjunction hOrd hFinal hT

/-- Any final lift in $F(L)$ of a sink whose domain structures are $T$-fixed is itself a
$T_L$-fixed point. -/
theorem IsDeflationaryFunctor.fixed_of_isFinalFiberLift
    (hOrd : IsAlignedFiberOrder IsContinuousLift)
    {T : ∀ L : C, Fiber L → Fiber L} (hT : IsDeflationaryFunctor IsContinuousLift T)
    {I : Sort w'} {L : C} {L_i : I → C} {φ : ∀ i : I, L_i i ⟶ L}
    {s_i : ∀ i : I, FixedFiber T (L_i i)} {s : Fiber L}
    (hs : IsFinalFiberLift IsContinuousLift φ (fun i ↦ (s_i i).val) s) :
    T L s = s := by
  have hSink : IsSinkFiberLift IsContinuousLift φ (fun i ↦ (s_i i).val) (T L s) := by
    refine (isSinkFiberLift_iff _ _ _ _).mpr fun i ↦ ?_
    have hCont := hT.map_continuous (hs.isContinuousLift_leg i)
    rwa [(s_i i).property] at hCont
  exact le_antisymm (hs.le_of_isSinkLift hOrd hSink) (hT.le_apply L s)

/-- The $T$-fixed subcategory of a fibered concrete functor with aligned fiber order inherits
universal final lifts, created directly in the ambient fibers. -/
theorem IsDeflationaryFunctor.hasFinalFiberLifts_fixed
    (hOrd : IsAlignedFiberOrder IsContinuousLift)
    {T : ∀ L : C, Fiber L → Fiber L} (hT : IsDeflationaryFunctor IsContinuousLift T)
    (hFinal : HasFinalFiberLifts.{w'} IsContinuousLift) :
    HasFinalFiberLifts.{w'} (FixedIsContinuousLift IsContinuousLift T) := by
  refine (hasFinalFiberLifts_iff _).mpr fun L_i φ s_i ↦ ?_
  obtain ⟨s, hs⟩ := hFinal.exists_isFinalFiberLift L_i φ (fun i ↦ (s_i i).val)
  refine ⟨⟨s, hT.fixed_of_isFinalFiberLift hOrd hs⟩, (isFinalFiberLift_iff _ _ _ _).mpr
    ⟨fun i ↦ hs.isContinuousLift_leg i, fun L' s' ψ hψ ↦ hs.isContinuousLift_of_comp s'.val ψ hψ⟩⟩

/-- The $T$-fixed subcategory of a fibered concrete functor with aligned fiber order and
single-morphism final lifts inherits universal initial lifts, obtained by applying the fixed-point
closure $S^\infty_X$ to the ambient initial lift. -/
theorem IsDeflationaryFunctor.hasInitialFiberLifts_fixed
    (hF : IsFiberedFunctor IsContinuousLift)
    (hOrd : IsAlignedFiberOrder IsContinuousLift) {T : ∀ L : C, Fiber L → Fiber L}
    (hT : IsDeflationaryFunctor IsContinuousLift T)
    (hFinal : HasSingleFinalFiberLifts IsContinuousLift)
    (hInit : HasInitialFiberLifts.{w'} IsContinuousLift) :
    HasInitialFiberLifts.{w'} (FixedIsContinuousLift IsContinuousLift T) := by
  refine (hasInitialFiberLifts_iff _).mpr fun X_i f s_i ↦ ?_
  obtain ⟨s, hs⟩ := hInit.exists_isInitialFiberLift X_i f (fun i ↦ (s_i i).val)
  refine ⟨⟨closureFixedPoint (T _) s, (hT.isInflationaryOperator _).closureFixedPoint_fixed s⟩,
    (isInitialFiberLift_iff _ _ _ _).mpr ⟨fun i ↦ (fixedIsContinuousLift_iff _ _ _ _ _).mpr <|
      hOrd.isContinuousLift_of_le_left hF (le_closureFixedPoint (T _) s)
        (hs.isContinuousLift_leg i),
      fun Y t g hg ↦ (fixedIsContinuousLift_iff _ _ _ _ _).mpr <|
        (hT.isContinuousLift_closureFixedPoint_iff hF hOrd hFinal t.property s g).mpr
          (hs.isContinuousLift_of_comp t.val g hg)⟩⟩

end DeflationaryFunctorsAndCoreflections

section PointedSubsetCoreflectionAndCounterexample

/- Explicit universe variables `u` and `w'` match `Type u` base sets and `Sort w'`-indexed sinks.
-/
universe w' u

/-- Preimage continuity relation on $\mathcal{P}(X_+)$ over $\mathrm{Type}\ u$ (with
$X_+ = \mathrm{Option}\ X$), holding when $f_+^{-1}(t) \subseteq s$. -/
def OptionPreimageLift {X Y : Type u} (f : X ⟶ Y)
    (s : Set (Option X)) (t : Set (Option Y)) : Prop :=
  Option.map f ⁻¹' t ⊆ s

/-- Definitional characterization of `PaperLib.CategoryTheory.OptionPreimageLift`. -/
theorem optionPreimageLift_def {X Y : Type u} (f : X ⟶ Y)
    (s : Set (Option X)) (t : Set (Option Y)) :
    OptionPreimageLift f s t ↔ Option.map f ⁻¹' t ⊆ s :=
  Iff.rfl

/-- `PaperLib.CategoryTheory.OptionPreimageLift` holds if and only if the preimage of $t$ under
`Option.map f` is contained in $s$. -/
@[simp, grind =]
lemma optionPreimageLift_iff {X Y : Type u} (f : X ⟶ Y)
    (s : Set (Option X)) (t : Set (Option Y)) :
    OptionPreimageLift f s t ↔ Option.map f ⁻¹' t ⊆ s :=
  Iff.rfl

/-- `PaperLib.CategoryTheory.OptionPreimageLift` defines a fibered concrete functor over
$\mathrm{Type}\ u$. -/
theorem isFiberedFunctor_optionPreimageLift :
    IsFiberedFunctor (C := Type u) (Fiber := fun X ↦ Set (Option X)) @OptionPreimageLift := by
  refine (isFiberedFunctor_iff _).mpr
    ⟨fun X s z hz ↦ ?_, fun {X Y Z f g s₁ s₂ s₃} hf hg z hz ↦ ?_⟩
  · cases z <;> exact hz
  · refine hf ?_
    cases z <;> exact hg hz

/- Scoped `Fact` instance keyed directly on `PaperLib.CategoryTheory.OptionPreimageLift`. -/
/-- `Fact` instance witnessing that `PaperLib.CategoryTheory.OptionPreimageLift` is a fibered
concrete functor. -/
scoped instance instFactIsFiberedFunctorOptionPreimageLift :
    Fact (IsFiberedFunctor (C := Type u) (Fiber := fun X ↦ Set (Option X))
      @OptionPreimageLift) :=
  ⟨isFiberedFunctor_optionPreimageLift⟩

/-- `PaperLib.CategoryTheory.OptionPreimageLift` is aligned with subset inclusion on
$\mathcal{P}(X_+)$. -/
theorem isAlignedFiberOrder_optionPreimageLift :
    IsAlignedFiberOrder (C := Type u) (Fiber := fun X ↦ Set (Option X)) @OptionPreimageLift := by
  rw [isAlignedFiberOrder_iff]
  intro X s t
  rw [optionPreimageLift_iff]
  have hMap : Option.map (𝟙 X) = fun z ↦ z := funext fun z ↦ by cases z <;> rfl
  rw [hMap, Set.preimage_id']

/-- Explicit final lift of a sink $(\varphi_i : (X_i, b_i) \to X)_{i \in I}$ under
`PaperLib.CategoryTheory.OptionPreimageLift`. -/
@[expose]
def optionPreimageFinalLiftSet {I : Sort w'} {X : Type u} {X_i : I → Type u}
    (φ : ∀ i : I, X_i i ⟶ X) (b_i : ∀ i : I, Set (Option (X_i i))) : Set (Option X) :=
  { z : Option X | ∀ (i : I) (w : Option (X_i i)), Option.map (φ i) w = z → w ∈ b_i i }

/-- Definitional formula for `PaperLib.CategoryTheory.optionPreimageFinalLiftSet`. -/
theorem optionPreimageFinalLiftSet_def {I : Sort w'} {X : Type u} {X_i : I → Type u}
    (φ : ∀ i : I, X_i i ⟶ X) (b_i : ∀ i : I, Set (Option (X_i i))) :
    optionPreimageFinalLiftSet φ b_i =
      { z : Option X | ∀ (i : I) (w : Option (X_i i)), Option.map (φ i) w = z → w ∈ b_i i } :=
  rfl

/-- Membership in `PaperLib.CategoryTheory.optionPreimageFinalLiftSet` holds if and only if every
preimage along each sink leg `Option.map (φ i)` belongs to `b_i i`. -/
@[grind =]
theorem mem_optionPreimageFinalLiftSet {I : Sort w'} {X : Type u} {X_i : I → Type u}
    (φ : ∀ i : I, X_i i ⟶ X) (b_i : ∀ i : I, Set (Option (X_i i))) (z : Option X) :
    z ∈ optionPreimageFinalLiftSet φ b_i ↔
      ∀ (i : I) (w : Option (X_i i)), Option.map (φ i) w = z → w ∈ b_i i :=
  Iff.rfl

/-- For any sink $(\varphi_i, b_i)$, `PaperLib.CategoryTheory.optionPreimageFinalLiftSet` is the
final lift under `PaperLib.CategoryTheory.OptionPreimageLift`. -/
theorem isFinalFiberLift_optionPreimageFinalLiftSet {I : Sort w'} {X : Type u} {X_i : I → Type u}
    (φ : ∀ i : I, X_i i ⟶ X) (b_i : ∀ i : I, Set (Option (X_i i))) :
    IsFinalFiberLift (C := Type u) (Fiber := fun Y ↦ Set (Option Y)) @OptionPreimageLift φ b_i
      (optionPreimageFinalLiftSet φ b_i) := by
  refine (isFinalFiberLift_iff _ _ _ _).mpr
    ⟨fun i w hw ↦ hw i w rfl, fun X' s' ψ hψ z hz i w hw ↦ ?_⟩
  subst hw
  refine hψ i ?_
  cases w <;> exact hz

/-- `PaperLib.CategoryTheory.OptionPreimageLift` admits final lifts for all sinks. -/
theorem hasFinalFiberLifts_optionPreimageLift :
    HasFinalFiberLifts.{w'} (C := Type u) (Fiber := fun X ↦ Set (Option X))
      @OptionPreimageLift :=
  (hasFinalFiberLifts_iff _).mpr fun _ φ b_i ↦
    ⟨optionPreimageFinalLiftSet φ b_i, isFinalFiberLift_optionPreimageFinalLiftSet φ b_i⟩

/-- `PaperLib.CategoryTheory.OptionPreimageLift` admits single-morphism final lifts. -/
theorem hasSingleFinalFiberLifts_optionPreimageLift :
    HasSingleFinalFiberLifts (C := Type u) (Fiber := fun X ↦ Set (Option X))
      @OptionPreimageLift :=
  hasFinalFiberLifts_optionPreimageLift.{0, u}.hasSingleFinalFiberLifts

/-- The basepoint-adjoining operator $s \mapsto s \cup \{\infty\}$ on $\mathcal{P}(X_+)$. -/
@[expose]
def insertNoneOperator (X : Type u) (s : Set (Option X)) : Set (Option X) :=
  insert none s

/-- Definitional formula for `PaperLib.CategoryTheory.insertNoneOperator`. -/
theorem insertNoneOperator_def (X : Type u) (s : Set (Option X)) :
    insertNoneOperator X s = insert none s :=
  rfl

/-- Evaluating `PaperLib.CategoryTheory.insertNoneOperator` adjoins `none` to $s$. -/
@[grind =]
lemma insertNoneOperator_apply (X : Type u) (s : Set (Option X)) :
    insertNoneOperator X s = insert none s :=
  rfl

/-- The basepoint `none` always belongs to `insertNoneOperator X s`. -/
@[simp]
lemma none_mem_insertNoneOperator (X : Type u) (s : Set (Option X)) :
    none ∈ insertNoneOperator X s :=
  Set.mem_insert none s

/-- Membership in `s` implies membership in `insertNoneOperator X s`. -/
lemma mem_insertNoneOperator_of_mem {X : Type u} {s : Set (Option X)} {z : Option X}
    (hz : z ∈ s) : z ∈ insertNoneOperator X s :=
  Set.mem_insert_of_mem none hz

/-- An element `some x` belongs to `insertNoneOperator X s` if and only if it belongs to `s`. -/
@[simp]
lemma some_mem_insertNoneOperator_iff (X : Type u) (s : Set (Option X)) (x : X) :
    some x ∈ insertNoneOperator X s ↔ some x ∈ s := by
  simp [insertNoneOperator_apply]

/-- `PaperLib.CategoryTheory.insertNoneOperator` is idempotent. -/
@[simp]
lemma insertNoneOperator_idem (X : Type u) (s : Set (Option X)) :
    insertNoneOperator X (insertNoneOperator X s) = insertNoneOperator X s := by
  ext z
  cases z <;> simp [insertNoneOperator_apply]

/-- `PaperLib.CategoryTheory.insertNoneOperator` is a deflationary functor for
`PaperLib.CategoryTheory.OptionPreimageLift` over $\mathrm{Type}\ u$. -/
theorem isDeflationaryFunctor_insertNoneOperator :
    IsDeflationaryFunctor (C := Type u) (Fiber := fun X ↦ Set (Option X))
      @OptionPreimageLift insertNoneOperator := by
  refine IsDeflationaryFunctor.of_aligned isAlignedFiberOrder_optionPreimageLift
    (fun X s ↦ Set.subset_insert none s) (fun {X Y f s t} hst z hz ↦ ?_)
  cases z with
  | none => exact none_mem_insertNoneOperator X s
  | some x =>
    exact mem_insertNoneOperator_of_mem (hst ((some_mem_insertNoneOperator_iff Y t _).mp hz))

/-- The least fixed-point closure of `PaperLib.CategoryTheory.insertNoneOperator` equals
$s \cup \{\infty\}$ in one step. -/
@[simp, grind =]
theorem closureFixedPoint_insertNoneOperator (X : Type u) (s : Set (Option X)) :
    closureFixedPoint (insertNoneOperator X) s = insert none s := by
  refine le_antisymm
    (closureFixedPoint_le (Set.subset_insert none s) (insertNoneOperator_idem X s).le)
    (Set.insert_subset ?_ (le_closureFixedPoint (insertNoneOperator X) s))
  have hFixed :=
    ((isDeflationaryFunctor_insertNoneOperator.{u}).isInflationaryOperator
      X).closureFixedPoint_fixed s
  exact hFixed ▸ none_mem_insertNoneOperator X _

/-- For any nonempty type $X$, the fixed-point fiber `PaperLib.CategoryTheory.FixedFiber` of
`PaperLib.CategoryTheory.insertNoneOperator` over $X$ is nontrivial. -/
theorem nontrivial_fixedFiber_insertNoneOperator (X : Type u) [Nonempty X] :
    Nontrivial (FixedFiber insertNoneOperator X) := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  refine ⟨⟨{none}, by simp [insertNoneOperator_apply]⟩,
    ⟨Set.univ, by simp [insertNoneOperator_apply]⟩, fun h ↦ ?_⟩
  have hEq : ({none} : Set (Option X)) = Set.univ := congrArg Subtype.val h
  have hMem : (some x₀ : Option X) ∈ ({none} : Set (Option X)) := hEq.symm ▸ Set.mem_univ _
  simp at hMem

/- Scoped `Fact` instance keyed on `PaperLib.CategoryTheory.FixedIsContinuousLift` for
`PaperLib.CategoryTheory.OptionPreimageLift` and `PaperLib.CategoryTheory.insertNoneOperator`. -/
/-- `Fact` instance witnessing that the fixed-point restriction of
`PaperLib.CategoryTheory.OptionPreimageLift` under `PaperLib.CategoryTheory.insertNoneOperator` is a
fibered concrete functor. -/
scoped instance instFactIsFiberedFunctorFixedInsertNone :
    Fact (IsFiberedFunctor (C := Type u)
      (FixedIsContinuousLift (Fiber := fun X ↦ Set (Option X))
        @OptionPreimageLift insertNoneOperator)) :=
  ⟨IsFiberedFunctor.fixed isFiberedFunctor_optionPreimageLift insertNoneOperator⟩

/-- Concrete instantiation of `PaperLib.CategoryTheory.deflationaryCoreflectionAdjunction` on
pointed subsets under `PaperLib.CategoryTheory.OptionPreimageLift` and
`PaperLib.CategoryTheory.insertNoneOperator`. -/
@[expose]
def insertNoneCoreflectionAdjunction :
    deflationaryInclusionFunctor (C := Type u) (Fiber := fun X ↦ Set (Option X))
        @OptionPreimageLift insertNoneOperator ⊣
      deflationaryCoreflectorFunctor isAlignedFiberOrder_optionPreimageLift
        hasSingleFinalFiberLifts_optionPreimageLift isDeflationaryFunctor_insertNoneOperator :=
  deflationaryCoreflectionAdjunction isAlignedFiberOrder_optionPreimageLift
    hasSingleFinalFiberLifts_optionPreimageLift isDeflationaryFunctor_insertNoneOperator

/-- Definitional unfolding of `PaperLib.CategoryTheory.insertNoneCoreflectionAdjunction`. -/
theorem insertNoneCoreflectionAdjunction_def :
    insertNoneCoreflectionAdjunction.{u} =
      deflationaryCoreflectionAdjunction isAlignedFiberOrder_optionPreimageLift
        hasSingleFinalFiberLifts_optionPreimageLift isDeflationaryFunctor_insertNoneOperator :=
  rfl

/-- Underlying base morphism of the unit component of
`PaperLib.CategoryTheory.insertNoneCoreflectionAdjunction` at an object $X$ of the fixed-point
category, acting as the identity on the base type of $X$. -/
@[simp, grind =]
theorem insertNoneCoreflectionAdjunction_unit_app_coe
    (X : FiberedTotalCat (C := Type u)
      (FixedIsContinuousLift (Fiber := fun X ↦ Set (Option X))
        @OptionPreimageLift insertNoneOperator)) :
    (insertNoneCoreflectionAdjunction.{u}.unit.app X).val = 𝟙 X.base :=
  rfl

/-- Underlying base morphism of the counit component of
`PaperLib.CategoryTheory.insertNoneCoreflectionAdjunction` at an object $Y$ of the pointed-subset
category, acting as the identity on the base type of $Y$. -/
@[simp, grind =]
theorem insertNoneCoreflectionAdjunction_counit_app_coe
    (Y : FiberedTotalCat (C := Type u) (Fiber := fun X ↦ Set (Option X)) @OptionPreimageLift) :
    (insertNoneCoreflectionAdjunction.{u}.counit.app Y).val = 𝟙 Y.base :=
  rfl

/- Global `Coreflective` instance keyed on the concrete functor application
`deflationaryInclusionFunctor @OptionPreimageLift insertNoneOperator`. -/
/-- The inclusion functor of pointed subsets fixed by `PaperLib.CategoryTheory.insertNoneOperator`
is a coreflective subcategory inclusion. -/
instance instCoreflectiveInsertNoneInclusionFunctor :
    Coreflective (deflationaryInclusionFunctor (C := Type u) (Fiber := fun X ↦ Set (Option X))
      @OptionPreimageLift insertNoneOperator) :=
  coreflectiveDeflationaryInclusionFunctor isAlignedFiberOrder_optionPreimageLift
    hasSingleFinalFiberLifts_optionPreimageLift isDeflationaryFunctor_insertNoneOperator

/-- The basepoint-stripping operator $s \mapsto s \setminus \{\infty\}$ on $\mathcal{P}(X_+)$. -/
@[expose]
def eraseNoneOperator (X : Type u) (s : Set (Option X)) : Set (Option X) :=
  s \ {none}

/-- Definitional formula for `PaperLib.CategoryTheory.eraseNoneOperator`. -/
theorem eraseNoneOperator_def (X : Type u) (s : Set (Option X)) :
    eraseNoneOperator X s = s \ {none} :=
  rfl

/-- Evaluating `PaperLib.CategoryTheory.eraseNoneOperator` removes `none` from $s$. -/
@[grind =]
lemma eraseNoneOperator_apply (X : Type u) (s : Set (Option X)) :
    eraseNoneOperator X s = s \ {none} :=
  rfl

/-- The basepoint `none` never belongs to `eraseNoneOperator X s`. -/
@[simp]
lemma none_notMem_eraseNoneOperator (X : Type u) (s : Set (Option X)) :
    none ∉ eraseNoneOperator X s :=
  fun h ↦ h.2 rfl

/-- An element `some x` belongs to `eraseNoneOperator X s` if and only if it belongs to `s`. -/
@[simp]
lemma some_mem_eraseNoneOperator_iff (X : Type u) (s : Set (Option X)) (x : X) :
    some x ∈ eraseNoneOperator X s ↔ some x ∈ s := by
  simp [eraseNoneOperator_apply]

/-- `PaperLib.CategoryTheory.eraseNoneOperator` produces a subset of its input. -/
lemma eraseNoneOperator_subset (X : Type u) (s : Set (Option X)) :
    eraseNoneOperator X s ⊆ s :=
  Set.sdiff_subset

/-- `PaperLib.CategoryTheory.eraseNoneOperator` is idempotent. -/
@[simp]
lemma eraseNoneOperator_idem (X : Type u) (s : Set (Option X)) :
    eraseNoneOperator X (eraseNoneOperator X s) = eraseNoneOperator X s := by
  ext z
  cases z <;> simp [eraseNoneOperator_apply]

/-- `PaperLib.CategoryTheory.eraseNoneOperator` is monotone with respect to subset inclusion. -/
theorem monotone_eraseNoneOperator (X : Type u) :
    Monotone (eraseNoneOperator X) :=
  fun _ _ hst _ hz ↦ ⟨hst hz.1, hz.2⟩

/-- `PaperLib.CategoryTheory.eraseNoneOperator` preserves
`PaperLib.CategoryTheory.OptionPreimageLift` continuity on every map $f : X \to Y$. -/
theorem optionPreimageLift_eraseNoneOperator {X Y : Type u} {f : X ⟶ Y}
    {s : Set (Option X)} {t : Set (Option Y)} (hf : OptionPreimageLift f s t) :
    OptionPreimageLift f (eraseNoneOperator X s) (eraseNoneOperator Y t) := by
  rintro z ⟨hzt, hzn⟩
  exact ⟨hf hzt, by rintro rfl; exact hzn rfl⟩

/-- Although monotone and continuity-preserving, `PaperLib.CategoryTheory.eraseNoneOperator` is
not a deflationary functor for `PaperLib.CategoryTheory.OptionPreimageLift` because it fails
extensivity on $\mathbb{N}$ at $\{\infty, 0\}$. -/
theorem not_isDeflationaryFunctor_eraseNoneOperator :
    ¬ IsDeflationaryFunctor (C := Type u) (Fiber := fun X ↦ Set (Option X))
      @OptionPreimageLift eraseNoneOperator := by
  intro hDef
  have hMem := hDef.le_apply (ULift.{u} ℕ) {none, some (ULift.up 0)} (Set.mem_insert none _)
  exact none_notMem_eraseNoneOperator (ULift.{u} ℕ) _ hMem

end PointedSubsetCoreflectionAndCounterexample

end PaperLib.CategoryTheory

end
