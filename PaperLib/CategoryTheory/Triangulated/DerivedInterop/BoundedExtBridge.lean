module

public import PaperLib.AlgebraicGeometry.DerivedCategory.ExceptionalCollection
public import PaperLib.CategoryTheory.Triangulated.CompactGeneration
public import PaperLib.CategoryTheory.Triangulated.ExceptionalSequence
public import TauCeti.Algebra.Homology.DerivedCategory.Bounded.Basic
public import TauCeti.Algebra.Homology.DerivedCategory.Bounded.Functor
public import TauCeti.Algebra.Homology.DerivedCategory.Bounded.Localization
public import TauCeti.Algebra.Homology.DerivedCategory.DerivedHom
public import TauCeti.Algebra.Homology.DerivedCategory.Equivalence

import Mathlib.Algebra.Homology.DerivedCategory.Ext.Linear

/-!
# Bounded Derived Categories, Derived Hom, and Triangulated Exceptional Collections

This module bridges `TauCeti`'s bounded derived category infrastructure
(`TauCeti.DerivedCategory.Bounded.singleFunctor`, `ShortExact.boundedSingleTriangle`,
`TauCeti.DerivedCategory.Bounded.Qh`, `TauCeti.derivedHom`, `Equivalence.mapDerivedCategory`, and
`Functor.mapBoundedDerivedCategory`) with `PaperLib`'s triangulated and algebraic-geometric
exceptional-sequence APIs (`CategoryTheory.IsExceptional`, `CategoryTheory.IsExceptionalSequence`,
`CategoryTheory.IsFullExceptionalSequence`, `CategoryTheory.Triangulated.IsExceptional`,
`CategoryTheory.Triangulated.IsExceptionalCollection`, and
`CategoryTheory.Triangulated.IsStrongExceptionalCollection`):

1. **Bounded Single Functors & Short-Exact Triangles**: Full faithfulness of
   `TauCeti.DerivedCategory.Bounded.singleFunctor`, distinguished short-exact triangles
   (`boundedSingle_preserves_distinguishedTriangle`), compatibility with exact functors
   `Functor.mapBoundedDerivedCategory` (`k`-linearity and triangle preservation), and additivity in
   `TauCeti.TriangulatedK0`.
2. **Derived Hom & Negative-Degree Vanishing**: Restriction `boundedDerivedHom` of
   `TauCeti.derivedHom` to `DerivedCategory.Bounded`, its cohomology-to-shifted-Hom `R`-linear
   equivalence, `t`-structure connectivity `RHom(L, M) ∈ D^{≥ b - a}` for `L ∈ D^{≤ a}` and
   `M ∈ D^{≥ b}`, negative-degree vanishing `derivedHom_shift_zero_neg_of_single`, and exact
   characterization of total shifted-Hom vanishing via `IsZero` of `RHom`.
3. **Triangulated vs. Algebraic-Geometric Exceptionality**: Exact bidirectional equivalences over
   any division ring `k` (`triangulatedExceptional_iff_agExceptional`,
   `triangulatedExceptionalSequence_iff_agExceptionalCollection`,
   `isStrongExceptionalSequence_iff_agStrongExceptionalCollection`), bounded-to-unbounded embedding
   invariance, and `boundedDerivedHom` semiorthogonality criteria.
4. **Derived Equivalence Invariance**: Preservation and reflection of exceptional objects,
   exceptional sequences, strong exceptional collections, and full exceptional sequences under
   `Equivalence.mapBoundedDerivedCategory` and `Equivalence.mapDerivedCategory`
   (`derivedEquiv_preserves_exceptionalSequence`).
5. **Grothendieck-Group Semiorthogonal Splitting & Basis**: Orthogonal lattice decomposition
   `TriangulatedK0 C ≃+ (Fin m → ℤ) × sequenceEulerOrthogonal` for any exceptional sequence
   (`grothendieckGroupExceptionalBasisSplit`), full `ℤ`-basis isomorphism
   `(Fin m → ℤ) ≃+ TriangulatedK0 C` under triangulated generation, and concrete witnesses in
   `D^b(Mod ℚ)` and `D^b(ℙ¹_k)` (Beilinson pair and order-reversal sharpness).

## Main declarations

* `CategoryTheory.Triangulated.DerivedInterop.boundedSingle_preserves_distinguishedTriangle`
* `CategoryTheory.Triangulated.DerivedInterop.boundedDerivedHom`
* `CategoryTheory.Triangulated.DerivedInterop.boundedDerivedHomHomologyLinearEquiv`
* `CategoryTheory.Triangulated.DerivedInterop.derivedHom_isGE_of_isLE_of_isGE`
* `CategoryTheory.Triangulated.DerivedInterop.derivedHom_shift_zero_neg_of_single`
* `CategoryTheory.Triangulated.DerivedInterop.triangulatedExceptional_iff_agExceptional`
* `CategoryTheory.Triangulated.DerivedInterop.IsStrongExceptionalSequence`
* `CategoryTheory.Triangulated.DerivedInterop.derivedEquiv_preserves_exceptionalSequence`
* `CategoryTheory.Triangulated.DerivedInterop.sequenceEulerOrthogonal`
* `CategoryTheory.Triangulated.DerivedInterop.grothendieckGroupExceptionalBasisSplit`
* `CategoryTheory.Triangulated.DerivedInterop.grothendieckGroupStrictFullBasisEquiv`
-/

public section

namespace CategoryTheory.Triangulated.DerivedInterop

open CategoryTheory Category Limits Preadditive Pretriangulated Triangulated ZeroObject Opposite
open TauCeti (TriangulatedK0)

universe t w w' w₁ w₂ v v₁ v₂ u u₁ u₂

/-! ### 1. Bounded single functors, short-exact triangles, and exact-functor linearity -/

section BoundedSingleAndFunctors

variable {A : Type u} [Category.{v} A] [Abelian A] [HasDerivedCategory.{w} A]

/-- Every bounded single functor `TauCeti.DerivedCategory.Bounded.singleFunctor A n` is fully
faithful, lifting `DerivedCategory.singleFunctor A n` across `DerivedCategory.Bounded.ι`. -/
noncomputable def boundedSingleFullyFaithful (n : ℤ) :
    (TauCeti.DerivedCategory.Bounded.singleFunctor A n).FullyFaithful :=
  Functor.FullyFaithful.ofCompFaithful (G := DerivedCategory.Bounded.ι)
    (Functor.FullyFaithful.ofFullyFaithful (DerivedCategory.singleFunctor A n))

/-- `TauCeti.DerivedCategory.Bounded.singleFunctor A n` is full. -/
scoped instance instFullBoundedSingleFunctor (n : ℤ) :
    (TauCeti.DerivedCategory.Bounded.singleFunctor A n).Full :=
  (boundedSingleFullyFaithful (A := A) n).full

/-- `TauCeti.DerivedCategory.Bounded.singleFunctor A n` is faithful. -/
scoped instance instFaithfulBoundedSingleFunctor (n : ℤ) :
    (TauCeti.DerivedCategory.Bounded.singleFunctor A n).Faithful :=
  (boundedSingleFullyFaithful (A := A) n).faithful

/-- For any short exact sequence `S` in an abelian category `A`, its associated triangle
`hS.boundedSingleTriangle` of degree-`0` single objects is distinguished in
`DerivedCategory.Bounded A`. -/
theorem boundedSingle_preserves_distinguishedTriangle {S : ShortComplex A} (hS : S.ShortExact) :
    hS.boundedSingleTriangle ∈ distTriang (DerivedCategory.Bounded A) :=
  hS.boundedSingleTriangle_distinguished

/-- Under `DerivedCategory.Bounded.ι`, the connecting morphism `hS.boundedSingleTriangle.mor₃`
intertwines `(DerivedCategory.Bounded.ι.commShiftIso 1).hom` with `hS.singleδ`. -/
theorem boundedSingle_ι_commShift_mor₃ {S : ShortComplex A} (hS : S.ShortExact) :
    DerivedCategory.Bounded.ι.map hS.boundedSingleTriangle.mor₃ ≫
      (DerivedCategory.Bounded.ι.commShiftIso (1 : ℤ)).hom.app
        ((TauCeti.DerivedCategory.Bounded.singleFunctor A 0).obj S.X₁) = hS.singleδ := by
  rw [ShortComplex.ShortExact.boundedSingleTriangle_mor₃]
  change (hS.singleδ ≫ _) ≫ _ = hS.singleδ
  rw [assoc, Iso.inv_hom_id_app]
  exact comp_id _

/-- In `TauCeti.TriangulatedK0 (DerivedCategory.Bounded A)`, any short exact sequence `S` in `A`
induces the additive relation `[S.X₂[0]] = [S.X₁[0]] + [S.X₃[0]]`. -/
theorem triangulatedK0_of_boundedSingle_shortExact
    [EssentiallySmall.{w'} (DerivedCategory.Bounded A)] {S : ShortComplex A} (hS : S.ShortExact) :
    TriangulatedK0.of ((TauCeti.DerivedCategory.Bounded.singleFunctor A 0).obj S.X₂) =
      TriangulatedK0.of ((TauCeti.DerivedCategory.Bounded.singleFunctor A 0).obj S.X₁) +
        TriangulatedK0.of ((TauCeti.DerivedCategory.Bounded.singleFunctor A 0).obj S.X₃) :=
  TriangulatedK0.of_distTriang (boundedSingle_preserves_distinguishedTriangle hS)

section ExactFunctorLinearity

variable {A₁ : Type u₁} [Category.{v₁} A₁] [Abelian A₁] [HasDerivedCategory.{w₁} A₁]
  {A₂ : Type u₂} [Category.{v₂} A₂] [Abelian A₂] [HasDerivedCategory.{w₂} A₂]

private lemma mapDerivedCategory_linear (k : Type*) [Ring k] [Linear k A₁] [Linear k A₂]
    (F : A₁ ⥤ A₂) [F.Additive] [F.Linear k] [PreservesFiniteLimits F] [PreservesFiniteColimits F] :
    F.mapDerivedCategory.Linear k := by
  rw [← Localization.functor_linear_iff DerivedCategory.Qh
    (HomotopyCategory.quasiIso A₁ (ComplexShape.up ℤ)) k
    (F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh)]
  infer_instance

/-- For any `k`-linear exact functor `F : A₁ ⥤ A₂`, its bounded derived functor
`F.mapBoundedDerivedCategory` is `k`-linear. -/
noncomputable scoped instance instLinearMapBoundedDerivedCategory
    (k : Type*) [Ring k] [Linear k A₁] [Linear k A₂]
    (F : A₁ ⥤ A₂) [F.Additive] [F.Linear k] [PreservesFiniteLimits F] [PreservesFiniteColimits F] :
    F.mapBoundedDerivedCategory.Linear k where
  map_smul {X Y} f c := by
    have := mapDerivedCategory_linear k F
    apply DerivedCategory.Bounded.ι.map_injective
    rw [← cancel_mono (F.mapBoundedDerivedCategoryCompιIso.hom.app Y)]
    have h1 := F.mapBoundedDerivedCategoryCompιIso.hom.naturality (c • f)
    have h2 := F.mapBoundedDerivedCategoryCompιIso.hom.naturality f
    dsimp at h1 h2 ⊢
    rw [h1, show (c • f).hom = c • f.hom from rfl, Functor.map_smul, Linear.comp_smul, ← h2]
    exact (Linear.smul_comp _ _ _ _ _ _).symm

/-- For any `k`-linear additive equivalence `e : A₁ ≌ A₂`, the induced bounded derived equivalence
functor `e.mapBoundedDerivedCategory.functor` is `k`-linear. -/
noncomputable scoped instance instLinearEquivMapBoundedDerivedCategoryFunctor
    (k : Type*) [Ring k] [Linear k A₁] [Linear k A₂]
    (e : A₁ ≌ A₂) [e.functor.Additive] [e.functor.Linear k] :
    e.mapBoundedDerivedCategory.functor.Linear k := by
  rw [e.mapBoundedDerivedCategory_functor]
  infer_instance

/-- Any exact functor `F : A₁ ⥤ A₂` maps `hS.boundedSingleTriangle` to a distinguished triangle in
`DerivedCategory.Bounded A₂`. -/
theorem mapBoundedDerivedCategory_preserves_boundedSingleTriangle
    (F : A₁ ⥤ A₂) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    {S : ShortComplex A₁} (hS : S.ShortExact) :
    F.mapBoundedDerivedCategory.mapTriangle.obj hS.boundedSingleTriangle ∈
      distTriang (DerivedCategory.Bounded A₂) :=
  F.mapBoundedDerivedCategory.map_distinguished _ (boundedSingle_preserves_distinguishedTriangle hS)

end ExactFunctorLinearity

end BoundedSingleAndFunctors

/-! ### 2. Derived Hom on `D(A)` and `D^b(A)` and negative-degree single vanishing -/

section DerivedHomAndVanishing

section SingleHomVanishing

variable {A : Type u} [Category.{v} A] [Abelian A] [HasDerivedCategory.{w} A]

/-- Standard `t`-structure orthogonality on single objects in `DerivedCategory A`: whenever
`a < b - n`, every `(singleFunctor A a).obj X ⟶ ((singleFunctor A b).obj Y)⟦n⟧` vanishes. -/
theorem single_hom_shift_eq_zero_of_lt (X Y : A) {a b n : ℤ} (hab : a < b - n)
    (f : (DerivedCategory.singleFunctor A a).obj X ⟶
      ((DerivedCategory.singleFunctor A b).obj Y)⟦n⟧) : f = 0 := by
  let t := DerivedCategory.TStructure.t (C := A)
  have : t.IsGE (((DerivedCategory.singleFunctor A b).obj Y)⟦n⟧) (b - n) :=
    t.isGE_shift ((DerivedCategory.singleFunctor A b).obj Y) b n (b - n) (by lia)
  exact t.zero f a (b - n) hab

/-- Subsingleton form of `single_hom_shift_eq_zero_of_lt` in `DerivedCategory A`. -/
theorem subsingleton_single_hom_shift_of_lt (X Y : A) {a b n : ℤ} (hab : a < b - n) :
    Subsingleton ((DerivedCategory.singleFunctor A a).obj X ⟶
      ((DerivedCategory.singleFunctor A b).obj Y)⟦n⟧) :=
  subsingleton_of_forall_eq 0 (single_hom_shift_eq_zero_of_lt X Y hab)

/-- Standard `t`-structure orthogonality on bounded single objects in `DerivedCategory.Bounded A`:
whenever `a < b - n`, every morphism `X[a] ⟶ Y[b]⟦n⟧` vanishes. -/
theorem boundedSingle_hom_shift_eq_zero_of_lt (X Y : A) {a b n : ℤ} (hab : a < b - n)
    (f : (TauCeti.DerivedCategory.Bounded.singleFunctor A a).obj X ⟶
      ((TauCeti.DerivedCategory.Bounded.singleFunctor A b).obj Y)⟦n⟧) : f = 0 := by
  apply DerivedCategory.Bounded.ι.map_injective
  rw [Functor.map_zero, ← cancel_mono ((DerivedCategory.Bounded.ι.commShiftIso n).hom.app _),
    zero_comp]
  exact single_hom_shift_eq_zero_of_lt X Y hab _

/-- Negative-degree Hom vanishing in `DerivedCategory.Bounded A`: for `n < 0`, every morphism
`X[0] ⟶ Y[0]⟦n⟧` between degree-`0` single objects vanishes. -/
theorem boundedSingle_hom_shift_eq_zero_of_neg (X Y : A) {n : ℤ} (hn : n < 0)
    (f : (TauCeti.DerivedCategory.Bounded.singleFunctor A 0).obj X ⟶
      ((TauCeti.DerivedCategory.Bounded.singleFunctor A 0).obj Y)⟦n⟧) : f = 0 :=
  boundedSingle_hom_shift_eq_zero_of_lt X Y (by lia) f

/-- Subsingleton form of negative-degree Hom vanishing in `DerivedCategory.Bounded A`. -/
theorem subsingleton_boundedSingle_hom_shift_of_neg (X Y : A) {n : ℤ} (hn : n < 0) :
    Subsingleton ((TauCeti.DerivedCategory.Bounded.singleFunctor A 0).obj X ⟶
      ((TauCeti.DerivedCategory.Bounded.singleFunctor A 0).obj Y)⟦n⟧) :=
  subsingleton_of_forall_eq 0 (boundedSingle_hom_shift_eq_zero_of_neg X Y hn)

end SingleHomVanishing

section DerivedHomBridge

private lemma derivedCategory_isZero_iff_forall_homology {B : Type u₁} [Category.{v₁} B]
    [Abelian B] [HasDerivedCategory.{w₁} B] (Z : DerivedCategory B) :
    IsZero Z ↔ ∀ n : ℤ, IsZero ((DerivedCategory.homologyFunctor B n).obj Z) := by
  refine ⟨fun hZ n ↦ (DerivedCategory.homologyFunctor B n).map_isZero hZ, fun hH ↦ ?_⟩
  rw [IsZero.iff_id_eq_zero]
  have : IsIso (0 : Z ⟶ 0) := (DerivedCategory.isIso_iff (C := B) (0 : Z ⟶ 0)).2 fun n ↦
    ⟨0, (hH n).eq_of_src _ _,
      ((DerivedCategory.homologyFunctor B n).map_isZero (isZero_zero _)).eq_of_src _ _⟩
  rw [← cancel_mono (0 : Z ⟶ 0), id_comp, zero_comp]

variable (R : Type w) [Ring R] (A : Type u) [Category.{v} A] [Abelian A] [Linear R A]
  [TauCeti.HasKInjectiveResolutions A] [HasDerivedCategory.{t} A]
  [HasDerivedCategory.{w'} (ModuleCat.{v} R)]

/-- Restriction of `TauCeti.derivedHom R A` to the bounded derived category
`DerivedCategory.Bounded A`. -/
@[expose]
noncomputable def boundedDerivedHom :
    (DerivedCategory.Bounded A)ᵒᵖ ⥤ DerivedCategory.Bounded A ⥤ DerivedCategory (ModuleCat.{v} R) :=
  DerivedCategory.Bounded.ι.op ⋙ TauCeti.derivedHom R A ⋙
    (Functor.whiskeringLeft _ _ _).obj DerivedCategory.Bounded.ι

/-- Definitional unfolding of `boundedDerivedHom`. -/
theorem boundedDerivedHom_def :
    boundedDerivedHom R A =
      DerivedCategory.Bounded.ι.op ⋙ TauCeti.derivedHom R A ⋙
        (Functor.whiskeringLeft _ _ _).obj DerivedCategory.Bounded.ι := rfl

variable {A}

/-- Evaluation of `boundedDerivedHom R A` on `X, Y : DerivedCategory.Bounded A`. -/
@[simp, grind =]
theorem boundedDerivedHom_obj_obj (X Y : DerivedCategory.Bounded A) :
    ((boundedDerivedHom R A).obj (op X)).obj Y =
      ((TauCeti.derivedHom R A).obj (op X.obj)).obj Y.obj := rfl

/-- Canonical `R`-linear equivalence identifying the `n`-th cohomology of
`((boundedDerivedHom R A).obj (op X)).obj Y` with morphisms `X ⟶ Y⟦n⟧` in
`DerivedCategory.Bounded A`. -/
noncomputable def boundedDerivedHomHomologyLinearEquiv
    (X Y : DerivedCategory.Bounded A) (n : ℤ) :
    (DerivedCategory.homologyFunctor (ModuleCat.{v} R) n).obj
        (((boundedDerivedHom R A).obj (op X)).obj Y) ≃ₗ[R] (X ⟶ Y⟦n⟧) :=
  (TauCeti.derivedHomHomologyLinearEquiv R X.obj Y.obj n).trans
    { toFun := fun f ↦ ObjectProperty.homMk
        (f ≫ (DerivedCategory.Bounded.ι.commShiftIso n).inv.app Y)
      map_add' := fun _ _ ↦ ObjectProperty.hom_ext _ (Preadditive.add_comp _ _ _ _ _ _)
      map_smul' := fun _ _ ↦ ObjectProperty.hom_ext _ (Linear.smul_comp _ _ _ _ _ _)
      invFun := fun g ↦ DerivedCategory.Bounded.ι.map g ≫
        (DerivedCategory.Bounded.ι.commShiftIso n).hom.app Y
      left_inv := fun _ ↦ by simp
      right_inv := fun _ ↦ ObjectProperty.hom_ext _ (by simp) }

/-- Underlying morphism in `DerivedCategory A` of `boundedDerivedHomHomologyLinearEquiv`. -/
theorem boundedDerivedHomHomologyLinearEquiv_apply_hom
    (X Y : DerivedCategory.Bounded A) (n : ℤ)
    (z : (DerivedCategory.homologyFunctor (ModuleCat.{v} R) n).obj
      (((boundedDerivedHom R A).obj (op X)).obj Y)) :
    (boundedDerivedHomHomologyLinearEquiv R X Y n z).hom =
      TauCeti.derivedHomHomologyLinearEquiv R X.obj Y.obj n z ≫
        (DerivedCategory.Bounded.ι.commShiftIso n).inv.app Y := (rfl)

/-- Canonical `t`-structure connectivity of `TauCeti.derivedHom`: whenever `L ∈ D^{≤ a}(A)` and
`M ∈ D^{≥ b}(A)`, the derived Hom complex `RHom(L, M)` lies in `D^{≥ b - a}(Mod R)`. -/
theorem derivedHom_isGE_of_isLE_of_isGE (L M : DerivedCategory A) (a b : ℤ)
    [L.IsLE a] [M.IsGE b] :
    (((TauCeti.derivedHom R A).obj (op L)).obj M).IsGE (b - a) := by
  rw [DerivedCategory.isGE_iff]
  intro n hn
  let tA := DerivedCategory.TStructure.t (C := A)
  have : tA.IsGE (M⟦n⟧) (b - n) := tA.isGE_shift M b n (b - n) (by lia)
  have hSubHom : Subsingleton (L ⟶ M⟦n⟧) :=
    subsingleton_of_forall_eq 0 fun f ↦ tA.zero f a (b - n) (by lia)
  rw [ModuleCat.isZero_iff_subsingleton]
  exact (TauCeti.derivedHomHomologyLinearEquiv R L M n).toEquiv.subsingleton

/-- **Negative-degree vanishing of derived Hom on single objects**: for any `X, Y : A` and any
strictly negative degree `n < 0`, the `n`-th cohomology of `RHom(X[0], Y[0])` vanishes in
`ModuleCat.{v} R`. -/
theorem derivedHom_shift_zero_neg_of_single (X Y : A) {n : ℤ} (hn : n < 0) :
    IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{v} R) n).obj
      (((TauCeti.derivedHom R A).obj (op ((DerivedCategory.singleFunctor A 0).obj X))).obj
        ((DerivedCategory.singleFunctor A 0).obj Y))) := by
  have hGE : (((TauCeti.derivedHom R A).obj (op ((DerivedCategory.singleFunctor A 0).obj X))).obj
      ((DerivedCategory.singleFunctor A 0).obj Y)).IsGE 0 := by
    simpa using derivedHom_isGE_of_isLE_of_isGE R
      ((DerivedCategory.singleFunctor A 0).obj X) ((DerivedCategory.singleFunctor A 0).obj Y) 0 0
  exact DerivedCategory.isZero_of_isGE _ 0 n hn

/-- Bounded counterpart of `derivedHom_shift_zero_neg_of_single` via `boundedDerivedHom`. -/
theorem boundedDerivedHom_shift_zero_neg_of_single (X Y : A) {n : ℤ} (hn : n < 0) :
    IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{v} R) n).obj
      (((boundedDerivedHom R A).obj
        (op ((TauCeti.DerivedCategory.Bounded.singleFunctor A 0).obj X))).obj
          ((TauCeti.DerivedCategory.Bounded.singleFunctor A 0).obj Y))) :=
  derivedHom_shift_zero_neg_of_single R X Y hn

/-- For any `X, Y : A`, the derived Hom complex `RHom(X[0], Y[0])` is concentrated in non-negative
cohomological degrees (`IsGE _ 0`). -/
theorem derivedHom_isGE_zero_of_single (X Y : A) :
    (((TauCeti.derivedHom R A).obj (op ((DerivedCategory.singleFunctor A 0).obj X))).obj
      ((DerivedCategory.singleFunctor A 0).obj Y)).IsGE 0 := by
  simpa using derivedHom_isGE_of_isLE_of_isGE R
    ((DerivedCategory.singleFunctor A 0).obj X) ((DerivedCategory.singleFunctor A 0).obj Y) 0 0

/-- Total shifted-Hom vanishing `∀ n, Hom_{D(A)}(L, M⟦n⟧) = 0` is equivalent to `RHom(L, M)` being
a zero object in `DerivedCategory (ModuleCat.{v} R)`. -/
theorem isZero_derivedHom_iff_forall_hom_shift_eq_zero (L M : DerivedCategory A) :
    IsZero (((TauCeti.derivedHom R A).obj (op L)).obj M) ↔
      ∀ (n : ℤ) (f : L ⟶ M⟦n⟧), f = 0 := by
  rw [derivedCategory_isZero_iff_forall_homology]
  refine forall_congr' fun n ↦ ?_
  rw [ModuleCat.isZero_iff_subsingleton]
  let e := (TauCeti.derivedHomHomologyLinearEquiv R L M n).toEquiv
  exact ⟨fun h f ↦ (e.subsingleton_congr.mp h).elim f 0,
    fun h ↦ e.subsingleton_congr.mpr (subsingleton_of_forall_eq 0 h)⟩

/-- Total shifted-Hom vanishing `∀ n, Hom_{D^b(A)}(X, Y⟦n⟧) = 0` is equivalent to
`((boundedDerivedHom R A).obj (op X)).obj Y` being a zero object in
`DerivedCategory (ModuleCat.{v} R)`. -/
theorem isZero_boundedDerivedHom_iff_forall_hom_shift_eq_zero
    (X Y : DerivedCategory.Bounded A) :
    IsZero (((boundedDerivedHom R A).obj (op X)).obj Y) ↔
      ∀ (n : ℤ) (f : X ⟶ Y⟦n⟧), f = 0 := by
  rw [derivedCategory_isZero_iff_forall_homology]
  refine forall_congr' fun n ↦ ?_
  rw [ModuleCat.isZero_iff_subsingleton]
  let e := (boundedDerivedHomHomologyLinearEquiv R X Y n).toEquiv
  exact ⟨fun h f ↦ (e.subsingleton_congr.mp h).elim f 0,
    fun h ↦ e.subsingleton_congr.mpr (subsingleton_of_forall_eq 0 h)⟩

end DerivedHomBridge

end DerivedHomAndVanishing

/-! ### 3. Triangulated vs. algebraic-geometric exceptional objects and collections -/

section ExceptionalEquivalence

private lemma forall_eq_zero_iff_subsingleton {C : Type u} [Category.{v} C] [Preadditive C]
    (X Y : C) : (∀ f : X ⟶ Y, f = 0) ↔ Subsingleton (X ⟶ Y) :=
  ⟨subsingleton_of_forall_eq 0, fun h f ↦ h.elim f 0⟩

variable (k : Type w) [DivisionRing k]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [HasShift C ℤ]

/-- **Bidirectional equivalence of exceptional objects**: over any division ring `k`, the
triangulated finrank-based predicate `CategoryTheory.IsExceptional k E` coincides with the
algebraic-geometric scalar-bijection predicate `CategoryTheory.Triangulated.IsExceptional k E`. -/
@[grind =]
theorem triangulatedExceptional_iff_agExceptional (E : C) :
    CategoryTheory.IsExceptional k E ↔ CategoryTheory.Triangulated.IsExceptional k E := by
  rw [CategoryTheory.isExceptional_iff_bijective_toSpanSingleton_id,
    CategoryTheory.Triangulated.isExceptional_iff]
  exact and_congr_right fun _ ↦ forall_congr' fun ℓ ↦ imp_congr_right fun _ ↦
    forall_eq_zero_iff_subsingleton E (E⟦ℓ⟧)

/-- **Bidirectional equivalence of exceptional sequences and collections**: over any division ring
`k`, `CategoryTheory.IsExceptionalSequence k E` coincides with
`CategoryTheory.Triangulated.IsExceptionalCollection k E`. -/
@[grind =]
theorem triangulatedExceptionalSequence_iff_agExceptionalCollection {m : ℕ} (E : Fin m → C) :
    CategoryTheory.IsExceptionalSequence k E ↔
      CategoryTheory.Triangulated.IsExceptionalCollection k E := by
  rw [CategoryTheory.isExceptionalSequence_iff,
    CategoryTheory.Triangulated.isExceptionalCollection_iff]
  refine and_congr (forall_congr' fun i ↦ triangulatedExceptional_iff_agExceptional k (E i)) ?_
  exact ⟨fun h i j hij n ↦ (forall_eq_zero_iff_subsingleton _ _).mp (h j i hij n),
    fun h i j hij n ↦ (forall_eq_zero_iff_subsingleton _ _).mpr (h hij n)⟩

/-- Pair specialization identifying `CategoryTheory.IsExceptionalPair k E F` with
`CategoryTheory.Triangulated.IsExceptionalCollection k ![E, F]`. -/
theorem triangulatedExceptionalPair_iff_agExceptionalCollection_pair (E F : C) :
    CategoryTheory.IsExceptionalPair k E F ↔
      CategoryTheory.Triangulated.IsExceptionalCollection k ![E, F] := by
  rw [← CategoryTheory.isExceptionalSequence_pair_iff,
    triangulatedExceptionalSequence_iff_agExceptionalCollection]

/-- A finite sequence `E : Fin m → C` over a division ring `k` is a **strong `k`-exceptional
sequence** if it is a `k`-exceptional sequence and `E i ⟶ (E j)⟦ℓ⟧ = 0` for all `i, j` and
`ℓ ≠ 0`. -/
def IsStrongExceptionalSequence {m : ℕ} (E : Fin m → C) : Prop :=
  CategoryTheory.IsExceptionalSequence k E ∧
    ∀ (i j : Fin m) (ℓ : ℤ), ℓ ≠ 0 → ∀ f : E i ⟶ (E j)⟦ℓ⟧, f = 0

/-- Definitional equation for `IsStrongExceptionalSequence`. -/
theorem isStrongExceptionalSequence_def {m : ℕ} (E : Fin m → C) :
    IsStrongExceptionalSequence k E =
      (CategoryTheory.IsExceptionalSequence k E ∧
        ∀ (i j : Fin m) (ℓ : ℤ), ℓ ≠ 0 → ∀ f : E i ⟶ (E j)⟦ℓ⟧, f = 0) := (rfl)

/-- Unfolding equivalence for `IsStrongExceptionalSequence`. -/
@[simp, grind =]
theorem isStrongExceptionalSequence_iff {m : ℕ} (E : Fin m → C) :
    IsStrongExceptionalSequence k E ↔
      CategoryTheory.IsExceptionalSequence k E ∧
        ∀ (i j : Fin m) (ℓ : ℤ), ℓ ≠ 0 → ∀ f : E i ⟶ (E j)⟦ℓ⟧, f = 0 := (Iff.rfl)

/-- Exact equivalence between `IsStrongExceptionalSequence` and
`CategoryTheory.Triangulated.IsStrongExceptionalCollection` over a division ring `k`. -/
@[grind =]
theorem isStrongExceptionalSequence_iff_agStrongExceptionalCollection {m : ℕ} (E : Fin m → C) :
    IsStrongExceptionalSequence k E ↔
      CategoryTheory.Triangulated.IsStrongExceptionalCollection k E := by
  rw [isStrongExceptionalSequence_iff,
    CategoryTheory.Triangulated.isStrongExceptionalCollection_iff,
    triangulatedExceptionalSequence_iff_agExceptionalCollection]
  exact and_congr_right fun _ ↦ forall₂_congr fun i j ↦ forall_congr' fun ℓ ↦
    imp_congr_right fun _ ↦ forall_eq_zero_iff_subsingleton (E i) ((E j)⟦ℓ⟧)

section BoundedVsUnbounded

variable {A : Type u₁} [Category.{v₁} A] [Abelian A] [Linear k A] [HasDerivedCategory.{w₁} A]

/-- `E : DerivedCategory.Bounded A` is `k`-exceptional iff its underlying object `E.obj` is
`k`-exceptional in `DerivedCategory A`. -/
@[simp, grind =]
theorem bounded_isExceptional_iff_derived (E : DerivedCategory.Bounded A) :
    CategoryTheory.IsExceptional k E.obj ↔
      CategoryTheory.IsExceptional k E := by
  have : (DerivedCategory.Bounded.ι (C := A)).Linear k := ⟨fun _ _ ↦ rfl⟩
  exact CategoryTheory.isExceptional_obj_iff k DerivedCategory.Bounded.ι E

/-- A sequence `E : Fin m → DerivedCategory.Bounded A` is `k`-exceptional iff its image in
`DerivedCategory A` is `k`-exceptional. -/
@[simp, grind =]
theorem bounded_isExceptionalSequence_iff_derived {m : ℕ} (E : Fin m → DerivedCategory.Bounded A) :
    CategoryTheory.IsExceptionalSequence k (DerivedCategory.Bounded.ι.obj ∘ E) ↔
      CategoryTheory.IsExceptionalSequence k E := by
  have : (DerivedCategory.Bounded.ι (C := A)).Linear k := ⟨fun _ _ ↦ rfl⟩
  rw [triangulatedExceptionalSequence_iff_agExceptionalCollection,
    triangulatedExceptionalSequence_iff_agExceptionalCollection]
  exact Functor.isExceptionalCollection_comp_iff k DerivedCategory.Bounded.ι E

/-- `boundedDerivedHom` semiorthogonality characterization of `IsExceptionalSequence` in
`DerivedCategory.Bounded A`. -/
theorem bounded_isExceptionalSequence_iff_isZero_boundedDerivedHom
    [TauCeti.HasKInjectiveResolutions A] [HasDerivedCategory.{w'} (ModuleCat.{v₁} k)]
    {m : ℕ} (E : Fin m → DerivedCategory.Bounded A) :
    CategoryTheory.IsExceptionalSequence k E ↔
      (∀ i : Fin m, CategoryTheory.IsExceptional k (E i)) ∧
        ∀ i j : Fin m, j < i → IsZero (((boundedDerivedHom k A).obj (op (E i))).obj (E j)) := by
  rw [CategoryTheory.isExceptionalSequence_iff]
  refine and_congr_right fun _ ↦ forall₂_congr fun i j ↦ imp_congr_right fun _ ↦ ?_
  exact (isZero_boundedDerivedHom_iff_forall_hom_shift_eq_zero k (E i) (E j)).symm

end BoundedVsUnbounded

end ExceptionalEquivalence

/-! ### 4. Invariance of exceptional sequences under derived equivalences -/

section DerivedEquivalenceInvariance

variable (k : Type w) [DivisionRing k]
  {A : Type u₁} [Category.{v₁} A] [Abelian A] [Linear k A] [HasDerivedCategory.{w₁} A]
  {B : Type u₂} [Category.{v₂} B] [Abelian B] [Linear k B] [HasDerivedCategory.{w₂} B]
  (e : A ≌ B) [e.functor.Additive] [e.functor.Linear k]

/-- **Derived equivalence invariance on `D^b`**: any `k`-linear additive equivalence `e : A ≌ B`
induces a `k`-linear triangulated equivalence `e.mapBoundedDerivedCategory` preserving and
reflecting `CategoryTheory.IsExceptionalSequence`. -/
theorem derivedEquiv_preserves_exceptionalSequence {m : ℕ}
    (E : Fin m → DerivedCategory.Bounded A) :
    CategoryTheory.IsExceptionalSequence k (fun i ↦ e.mapBoundedDerivedCategory.functor.obj (E i)) ↔
      CategoryTheory.IsExceptionalSequence k E :=
  CategoryTheory.isExceptionalSequence_functor_obj_iff k e.mapBoundedDerivedCategory E

/-- **Derived equivalence invariance on `D`**: `e.mapDerivedCategory` preserves and reflects
`CategoryTheory.IsExceptionalSequence`. -/
theorem unboundedDerivedEquiv_preserves_exceptionalSequence {m : ℕ}
    (E : Fin m → DerivedCategory A) :
    CategoryTheory.IsExceptionalSequence k (fun i ↦ e.mapDerivedCategory.functor.obj (E i)) ↔
      CategoryTheory.IsExceptionalSequence k E := by
  have : e.mapDerivedCategory.functor.Linear k := by
    rw [e.mapDerivedCategory_functor]
    exact mapDerivedCategory_linear k e.functor
  exact CategoryTheory.isExceptionalSequence_functor_obj_iff k e.mapDerivedCategory E

/-- `e.mapBoundedDerivedCategory` preserves and reflects
`CategoryTheory.Triangulated.IsStrongExceptionalCollection`. -/
theorem derivedEquiv_preserves_strongExceptionalCollection {m : ℕ}
    (E : Fin m → DerivedCategory.Bounded A) :
    CategoryTheory.Triangulated.IsStrongExceptionalCollection k
        (e.mapBoundedDerivedCategory.functor.obj ∘ E) ↔
      CategoryTheory.Triangulated.IsStrongExceptionalCollection k E :=
  Functor.isStrongExceptionalCollection_comp_iff k e.mapBoundedDerivedCategory.functor E

/-- `e.mapBoundedDerivedCategory` preserves and reflects
`CategoryTheory.IsFullExceptionalSequence`. -/
theorem derivedEquiv_preserves_fullExceptionalSequence {m : ℕ}
    (E : Fin m → DerivedCategory.Bounded A) :
    CategoryTheory.IsFullExceptionalSequence k
        (fun i ↦ e.mapBoundedDerivedCategory.functor.obj (E i)) ↔
      CategoryTheory.IsFullExceptionalSequence k E :=
  CategoryTheory.isFullExceptionalSequence_functor_obj_iff k e.mapBoundedDerivedCategory E

end DerivedEquivalenceInvariance

/-! ### 5. Semiorthogonal Grothendieck-group splitting and strict-full basis -/

section GrothendieckGroupSplitting

section NumericalSequenceSplitting

variable {K : Type*} [AddCommGroup K] (χ : K →+ K →+ ℤ)

/-- The **joint right Euler-orthogonal subgroup**
`⟨e_0, …, e_{m-1}⟩^{⊥_χ} = {z ∈ K | ∀ i, χ(e_i, z) = 0}` of a finite family `e : Fin m → K`. -/
def sequenceEulerOrthogonal {m : ℕ} (e : Fin m → K) : AddSubgroup K where
  carrier := {z : K | ∀ i : Fin m, χ (e i) z = 0}
  zero_mem' i := map_zero (χ (e i))
  add_mem' {x y} hx hy i := by rw [map_add, hx i, hy i, add_zero]
  neg_mem' {x} hx i := by rw [map_neg, hx i, neg_zero]

/-- Definitional carrier equation for `sequenceEulerOrthogonal`. -/
theorem sequenceEulerOrthogonal_def {m : ℕ} (e : Fin m → K) :
    (sequenceEulerOrthogonal χ e : Set K) = {z : K | ∀ i : Fin m, χ (e i) z = 0} := (rfl)

/-- Membership characterization for `sequenceEulerOrthogonal`. -/
@[simp, grind =]
theorem mem_sequenceEulerOrthogonal_iff {m : ℕ} (e : Fin m → K) (z : K) :
    z ∈ sequenceEulerOrthogonal χ e ↔ ∀ i : Fin m, χ (e i) z = 0 := (Iff.rfl)

private lemma exists_unique_decomp_of_numericallyExceptional :
    ∀ {m : ℕ} {e : Fin m → K}, CategoryTheory.IsNumericallyExceptionalSequence χ e →
      ∀ x : K, ∃! p : (Fin m → ℤ) × sequenceEulerOrthogonal χ e,
        (∑ i : Fin m, p.1 i • e i) + p.2.1 = x
  | 0, e, _, x =>
      ⟨((fun i ↦ i.elim0), ⟨x, fun i ↦ i.elim0⟩), by simp,
        fun ⟨c, z, _⟩ hp ↦ Prod.ext (funext fun i ↦ i.elim0)
          (Subtype.ext (by simpa using hp))⟩
  | m + 1, e, he, x => by
      have hePrefix : CategoryTheory.IsNumericallyExceptionalSequence χ (e ∘ Fin.castSucc) :=
        ⟨fun i ↦ he.1 i.castSucc,
          fun i j hij ↦ he.2 i.castSucc j.castSucc (Fin.castSucc_lt_castSucc_iff.mpr hij)⟩
      have heLast : χ (e (Fin.last m)) (e (Fin.last m)) = 1 := he.1 (Fin.last m)
      have heLastOrth : ∀ j : Fin m, χ (e (Fin.last m)) (e j.castSucc) = 0 :=
        fun j ↦ he.2 (Fin.last m) j.castSucc (Fin.castSucc_lt_last j)
      let cLast : ℤ := χ (e (Fin.last m)) x
      let x' : K := x - cLast • e (Fin.last m)
      have hx'Last : χ (e (Fin.last m)) x' = 0 := by
        simp [x', cLast, heLast]
      obtain ⟨⟨cPre, zPre, hzPre⟩, hSumPre, hUniqPre⟩ :=
        exists_unique_decomp_of_numericallyExceptional hePrefix x'
      dsimp only [Function.comp_apply] at hSumPre
      have hzLast : χ (e (Fin.last m)) zPre = 0 := by
        have hEq : zPre = x' - ∑ j : Fin m, cPre j • e j.castSucc := eq_sub_of_add_eq' hSumPre
        rw [hEq, map_sub, hx'Last, map_sum, Finset.sum_eq_zero, sub_zero]
        intro j _
        rw [map_zsmul, heLastOrth j, smul_zero]
      let cFull : Fin (m + 1) → ℤ := Fin.snoc cPre cLast
      have hzFull : zPre ∈ sequenceEulerOrthogonal χ e :=
        Fin.lastCases hzLast (fun j ↦ hzPre j)
      refine ⟨(cFull, ⟨zPre, hzFull⟩), ?_, ?_⟩
      · dsimp only
        rw [Fin.sum_univ_castSucc]
        simp only [cFull, Fin.snoc_castSucc, Fin.snoc_last]
        calc (∑ i : Fin m, cPre i • e i.castSucc + cLast • e (Fin.last m)) + zPre
            = ((∑ i : Fin m, cPre i • e i.castSucc) + zPre) + cLast • e (Fin.last m) := by abel
          _ = x' + cLast • e (Fin.last m) := by rw [hSumPre]
          _ = x := sub_add_cancel x _
      · rintro ⟨d, w, hw⟩ hdw
        dsimp only at hdw
        have hdLast : d (Fin.last m) = cLast := by
          have hApp := congrArg (χ (e (Fin.last m))) hdw
          rw [map_add, hw (Fin.last m), add_zero, Fin.sum_univ_castSucc, map_add, map_sum,
            Finset.sum_eq_zero (fun j _ ↦ by rw [map_zsmul, heLastOrth j, smul_zero]),
            zero_add, map_zsmul, heLast, smul_eq_mul, mul_one] at hApp
          exact hApp
        have hdw' : (∑ i : Fin m, d i.castSucc • (e ∘ Fin.castSucc) i) + w = x' := by
          rw [Fin.sum_univ_castSucc, hdLast] at hdw
          dsimp only [Function.comp_apply]
          exact eq_sub_of_add_eq (by simpa [add_assoc, add_comm, add_left_comm] using hdw)
        have hEqPre := hUniqPre (fun i ↦ d i.castSucc, ⟨w, fun j ↦ hw j.castSucc⟩) hdw'
        obtain ⟨hdPre, hwSub⟩ := Prod.mk.inj hEqPre
        have hwEq : w = zPre := Subtype.mk.inj hwSub
        refine Prod.ext (funext (Fin.lastCases ?_ fun j ↦ ?_)) (Subtype.ext hwEq)
        · simpa [cFull] using hdLast
        · simpa [cFull] using congrFun hdPre j

/-- **Orthogonal lattice splitting for a numerically exceptional sequence**: any numerically
exceptional sequence `e : Fin m → K` induces a canonical additive equivalence
`K ≃+ (Fin m → ℤ) × sequenceEulerOrthogonal χ e` inverting `(c, z) ↦ ∑ i, c i • e i + z`. -/
noncomputable def numericalExceptionalBasisSplit {m : ℕ} {e : Fin m → K}
    (he : CategoryTheory.IsNumericallyExceptionalSequence χ e) :
    K ≃+ (Fin m → ℤ) × sequenceEulerOrthogonal χ e :=
  AddEquiv.symm
    { toFun := fun p ↦ (∑ i : Fin m, p.1 i • e i) + p.2.1
      invFun := fun x ↦ (exists_unique_decomp_of_numericallyExceptional χ he x).choose
      left_inv := fun p ↦
        ((exists_unique_decomp_of_numericallyExceptional χ he _).choose_spec.2 p rfl).symm
      right_inv := fun x ↦
        (exists_unique_decomp_of_numericallyExceptional χ he x).choose_spec.1
      map_add' := fun p q ↦ by
        simp only [Prod.fst_add, Pi.add_apply, add_zsmul, Finset.sum_add_distrib, Prod.snd_add,
          AddSubgroup.coe_add]
        abel }

/-- Inverse evaluation formula for `numericalExceptionalBasisSplit`. -/
@[simp, grind =]
theorem numericalExceptionalBasisSplit_symm_apply {m : ℕ} {e : Fin m → K}
    (he : CategoryTheory.IsNumericallyExceptionalSequence χ e)
    (p : (Fin m → ℤ) × sequenceEulerOrthogonal χ e) :
    (numericalExceptionalBasisSplit χ he).symm p = (∑ i : Fin m, p.1 i • e i) + p.2.1 := (rfl)

end NumericalSequenceSplitting

section CategoricalK0Splitting

variable {k : Type w} [DivisionRing k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C] [EssentiallySmall.{w'} C]

/-- Every `k`-exceptional sequence `E : Fin m → C` induces a numerically exceptional sequence
`i ↦ [E i]` in `TauCeti.TriangulatedK0 C` with respect to its Euler pairing `χ`. -/
theorem isNumericallyExceptionalSequence_triangulatedK0 {m : ℕ} {E : Fin m → C}
    (hE : CategoryTheory.IsExceptionalSequence k E)
    (χ : TriangulatedK0 C →+ TriangulatedK0 C →+ ℤ) {s : Finset ℤ} (hs0 : (0 : ℤ) ∈ s)
    (hχ : ∀ i j : Fin m, χ (TriangulatedK0.of (E i)) (TriangulatedK0.of (E j)) =
      ∑ n ∈ s, (n.negOnePow : ℤ) * (Module.finrank k (E i ⟶ (E j)⟦n⟧) : ℤ)) :
    CategoryTheory.IsNumericallyExceptionalSequence χ (fun i ↦ TriangulatedK0.of (E i)) := by
  have hCol : CategoryTheory.Triangulated.IsExceptionalCollection k E :=
    (triangulatedExceptionalSequence_iff_agExceptionalCollection k E).mp hE
  exact ⟨fun i ↦ hCol.euler_diag_eq_one χ hs0 hχ i,
    fun i j hij ↦ hCol.euler_of_lt χ s hχ hij⟩

/-- **Semiorthogonal Grothendieck-group splitting**: any `k`-exceptional sequence `E : Fin m → C`
with Euler pairing `χ` splits `TauCeti.TriangulatedK0 C` canonically into the free `ℤ`-lattice
`Fin m → ℤ` spanned by `[E 0], …, [E (m - 1)]` and the right Euler-orthogonal subgroup. -/
noncomputable def grothendieckGroupExceptionalBasisSplit {m : ℕ} {E : Fin m → C}
    (hE : CategoryTheory.IsExceptionalSequence k E)
    (χ : TriangulatedK0 C →+ TriangulatedK0 C →+ ℤ) {s : Finset ℤ} (hs0 : (0 : ℤ) ∈ s)
    (hχ : ∀ i j : Fin m, χ (TriangulatedK0.of (E i)) (TriangulatedK0.of (E j)) =
      ∑ n ∈ s, (n.negOnePow : ℤ) * (Module.finrank k (E i ⟶ (E j)⟦n⟧) : ℤ)) :
    TriangulatedK0 C ≃+
      (Fin m → ℤ) × sequenceEulerOrthogonal χ (fun i ↦ TriangulatedK0.of (E i)) :=
  numericalExceptionalBasisSplit χ (isNumericallyExceptionalSequence_triangulatedK0 hE χ hs0 hχ)

/-- Inverse formula for `grothendieckGroupExceptionalBasisSplit`. -/
@[simp, grind =]
theorem grothendieckGroupExceptionalBasisSplit_symm_apply {m : ℕ} {E : Fin m → C}
    (hE : CategoryTheory.IsExceptionalSequence k E)
    (χ : TriangulatedK0 C →+ TriangulatedK0 C →+ ℤ) {s : Finset ℤ} (hs0 : (0 : ℤ) ∈ s)
    (hχ : ∀ i j : Fin m, χ (TriangulatedK0.of (E i)) (TriangulatedK0.of (E j)) =
      ∑ n ∈ s, (n.negOnePow : ℤ) * (Module.finrank k (E i ⟶ (E j)⟦n⟧) : ℤ))
    (p : (Fin m → ℤ) × sequenceEulerOrthogonal χ (fun i ↦ TriangulatedK0.of (E i))) :
    (grothendieckGroupExceptionalBasisSplit hE χ hs0 hχ).symm p =
      (∑ i : Fin m, p.1 i • TriangulatedK0.of (E i)) + p.2.1 := (rfl)

/-- **Strictly-full exceptional sequence `K_0`-basis isomorphism**: whenever a `k`-exceptional
sequence `E : Fin m → C` generates `C` as a triangulated category (under shifts, extensions, and
isomorphisms), `(Fin m → ℤ) ≃+ TauCeti.TriangulatedK0 C` via `c ↦ ∑ i, c i • [E i]`. -/
noncomputable def grothendieckGroupStrictFullBasisEquiv {m : ℕ} {E : Fin m → C}
    (hE : CategoryTheory.IsExceptionalSequence k E)
    (hGen : ∀ P : ObjectProperty C, P.IsClosedUnderIsomorphisms → P.IsTriangulated →
      ObjectProperty.ofObj E ≤ P → P = ⊤)
    (χ : TriangulatedK0 C →+ TriangulatedK0 C →+ ℤ) {s : Finset ℤ} (hs0 : (0 : ℤ) ∈ s)
    (hχ : ∀ i j : Fin m, χ (TriangulatedK0.of (E i)) (TriangulatedK0.of (E j)) =
      ∑ n ∈ s, (n.negOnePow : ℤ) * (Module.finrank k (E i ⟶ (E j)⟦n⟧) : ℤ)) :
    (Fin m → ℤ) ≃+ TriangulatedK0 C := by
  let basisHom : (Fin m → ℤ) →+ TriangulatedK0 C :=
    { toFun := fun c ↦ ∑ i : Fin m, c i • TriangulatedK0.of (E i)
      map_zero' := by simp
      map_add' := fun c d ↦ by simp [add_zsmul, Finset.sum_add_distrib] }
  have hCol : CategoryTheory.Triangulated.IsExceptionalCollection k E :=
    (triangulatedExceptionalSequence_iff_agExceptionalCollection k E).mp hE
  have hInj : Function.Injective basisHom := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    funext i
    exact Fintype.linearIndependent_iff.mp (hCol.linearIndependent_triangulatedK0 χ hs0 hχ) c hc i
  have hSurj : Function.Surjective basisHom := by
    refine TriangulatedK0.surjective_of_forall_of_mem_range fun X ↦ ?_
    let P : ObjectProperty C := fun Y ↦ TriangulatedK0.of Y ∈ basisHom.range
    have hIsoP : P.IsClosedUnderIsomorphisms :=
      ⟨fun e hY ↦ by change TriangulatedK0.of _ ∈ _; rwa [← TriangulatedK0.of_congr e]⟩
    have hTriP : P.IsTriangulated :=
      { exists_zero := ⟨0, isZero_zero C, by
          change TriangulatedK0.of 0 ∈ _; rw [TriangulatedK0.of_zero]; exact zero_mem _⟩
        isStableUnderShiftBy := fun n ↦
          ⟨fun Y hY ↦ by
            change TriangulatedK0.of (Y⟦n⟧) ∈ _
            rw [TriangulatedK0.of_shift n Y]
            exact AddSubgroup.zsmul_mem _ hY _⟩
        toIsTriangulatedClosed₂ := .mk' fun T hT h₁ h₃ ↦ by
          change TriangulatedK0.of T.obj₂ ∈ basisHom.range
          rw [TriangulatedK0.of_distTriang hT]
          exact add_mem h₁ h₃ }
    have hLe : ObjectProperty.ofObj E ≤ P := by
      intro Y hY
      obtain ⟨i, rfl⟩ := (ObjectProperty.ofObj_iff E Y).mp hY
      classical
      exact ⟨Pi.single i 1, by simp [basisHom, Pi.single_apply]⟩
    have hTop := hGen P hIsoP hTriP hLe
    change P X
    rw [hTop]
    trivial
  exact AddEquiv.ofBijective basisHom ⟨hInj, hSurj⟩

/-- Forward evaluation formula for `grothendieckGroupStrictFullBasisEquiv`. -/
@[simp, grind =]
theorem grothendieckGroupStrictFullBasisEquiv_apply {m : ℕ} {E : Fin m → C}
    (hE : CategoryTheory.IsExceptionalSequence k E)
    (hGen : ∀ P : ObjectProperty C, P.IsClosedUnderIsomorphisms → P.IsTriangulated →
      ObjectProperty.ofObj E ≤ P → P = ⊤)
    (χ : TriangulatedK0 C →+ TriangulatedK0 C →+ ℤ) {s : Finset ℤ} (hs0 : (0 : ℤ) ∈ s)
    (hχ : ∀ i j : Fin m, χ (TriangulatedK0.of (E i)) (TriangulatedK0.of (E j)) =
      ∑ n ∈ s, (n.negOnePow : ℤ) * (Module.finrank k (E i ⟶ (E j)⟦n⟧) : ℤ))
    (c : Fin m → ℤ) :
    grothendieckGroupStrictFullBasisEquiv hE hGen χ hs0 hχ c =
      ∑ i : Fin m, c i • TriangulatedK0.of (E i) := (rfl)

end CategoricalK0Splitting

end GrothendieckGroupSplitting

/-! ### 6. Concrete non-vacuity and sharpness witnesses in `D^b(Mod ℚ)` and `D^b(ℙ¹_k)` -/

section Witnesses

/-- **Bounded derived `ℚ`-vector space witness**: in `DerivedCategory.Bounded (ModuleCat.{0} ℚ)`
(under `HasDerivedCategory.standard`), `ℚ[0]` satisfies both `CategoryTheory.IsExceptional` and
`CategoryTheory.Triangulated.IsExceptional`, every morphism `ℚ[0] ⟶ ℚ[0]⟦-1⟧` vanishes, whereas
`(ℚ ⊞ ℚ)[0]` is non-zero yet fails `CategoryTheory.IsExceptional`. -/
theorem boundedDerived_ratSingleZero_exceptional_witness :
    let _ : HasDerivedCategory.{1} (ModuleCat.{0} ℚ) :=
      HasDerivedCategory.standard (ModuleCat.{0} ℚ)
    let F₀ := TauCeti.DerivedCategory.Bounded.singleFunctor (ModuleCat.{0} ℚ) 0
    let Q := ModuleCat.of ℚ ℚ
    CategoryTheory.IsExceptional ℚ (F₀.obj Q) ∧
      CategoryTheory.Triangulated.IsExceptional ℚ (F₀.obj Q) ∧
      (∀ f : F₀.obj Q ⟶ (F₀.obj Q)⟦(-1 : ℤ)⟧, f = 0) ∧
      ¬ IsZero (F₀.obj (Q ⊞ Q)) ∧
      ¬ CategoryTheory.IsExceptional ℚ (F₀.obj (Q ⊞ Q)) := by
  let _ : HasDerivedCategory.{1} (ModuleCat.{0} ℚ) :=
    HasDerivedCategory.standard (ModuleCat.{0} ℚ)
  let F₀ := TauCeti.DerivedCategory.Bounded.singleFunctor (ModuleCat.{0} ℚ) 0
  let Q := ModuleCat.of ℚ ℚ
  have hBij : Function.Bijective (LinearMap.toSpanSingleton ℚ (F₀.obj Q ⟶ F₀.obj Q) (𝟙 _)) :=
    (F₀.bijective_toSpanSingleton_id_obj_iff ℚ Q).mpr
      (ModuleCat.bijective_toSpanSingleton_id_self ℚ)
  have hVan : ∀ ⦃n : ℤ⦄, n ≠ 0 → Subsingleton (F₀.obj Q ⟶ (F₀.obj Q)⟦n⟧) := by
    intro n hn
    rcases lt_or_gt_of_ne hn with hlt | hgt
    · exact subsingleton_boundedSingle_hom_shift_of_neg Q Q hlt
    · refine subsingleton_of_forall_eq 0 fun f ↦ ?_
      obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = ((m + 1 : ℕ) : ℤ) := ⟨(n - 1).toNat, by omega⟩
      apply DerivedCategory.Bounded.ι.map_injective
      rw [Functor.map_zero,
        ← cancel_mono ((DerivedCategory.Bounded.ι.commShiftIso ((m + 1 : ℕ) : ℤ)).hom.app _),
        zero_comp]
      let g := DerivedCategory.Bounded.ι.map f ≫
        (DerivedCategory.Bounded.ι.commShiftIso ((m + 1 : ℕ) : ℤ)).hom.app (F₀.obj Q)
      have := hasExt_of_enoughInjectives.{0} (ModuleCat.{0} ℚ)
      have : Projective Q :=
        { factors := fun {M N} φ p hp ↦ by
            have hsurj : Function.Surjective p.hom := (ModuleCat.epi_iff_surjective p).mp hp
            obtain ⟨m₀, hm₀⟩ := hsurj (φ.hom (1 : ℚ))
            exact ⟨ModuleCat.ofHom (LinearMap.toSpanSingleton ℚ M m₀), by ext; simpa using hm₀⟩ }
      let eqv := CategoryTheory.Abelian.Ext.homLinearEquiv (X := Q) (Y := Q) (R := ℚ) (n := m + 1)
      exact eqv.symm.injective
        ((CategoryTheory.Abelian.Ext.eq_zero_of_projective (eqv.symm g)).trans (map_zero _).symm)
  have hAG : CategoryTheory.Triangulated.IsExceptional ℚ (F₀.obj Q) := ⟨hBij, hVan⟩
  have hTri : CategoryTheory.IsExceptional ℚ (F₀.obj Q) :=
    (triangulatedExceptional_iff_agExceptional ℚ (F₀.obj Q)).mpr hAG
  have hQ0 : ¬ IsZero Q := not_isZero_of_injective_toSpanSingleton_id
    (ModuleCat.bijective_toSpanSingleton_id_self ℚ).injective
  have hNotZeroQQ : ¬ IsZero (F₀.obj (Q ⊞ Q)) := fun hZ ↦ hQ0 <| by
    have hid : 𝟙 (Q ⊞ Q) = 0 := F₀.map_injective (by
      rw [Functor.map_id, Functor.map_zero]; exact (IsZero.iff_id_eq_zero _).mp hZ)
    exact (IsZero.iff_id_eq_zero _).mpr
      (by simpa using congrArg (fun g ↦ biprod.inl ≫ g ≫ biprod.fst) hid)
  have hNotExcQQ : ¬ CategoryTheory.IsExceptional ℚ (F₀.obj (Q ⊞ Q)) := fun hExc ↦
    not_bijective_toSpanSingleton_id_biprod_self ℚ hQ0
      ((F₀.bijective_toSpanSingleton_id_obj_iff ℚ (Q ⊞ Q)).mp hExc.bijective_toSpanSingleton_id)
  exact ⟨hTri, hAG, boundedSingle_hom_shift_eq_zero_of_neg Q Q (by omega), hNotZeroQQ, hNotExcQQ⟩

/-- **Beilinson pair interoperability and order-sharpness witness on `ℙ¹_k`**: for every field `k`,
the bounded Beilinson pair `![𝒪(-1)[0], 𝒪(0)[0]]` in `DerivedCategory.Bounded (ℙ¹_k).Modules` forms
a strong `k`-exceptional sequence (`IsStrongExceptionalSequence`) and `k`-exceptional pair
(`CategoryTheory.IsExceptionalPair`), whereas the reversed pair `![𝒪(0)[0], 𝒪(-1)[0]]` fails
`CategoryTheory.IsExceptionalSequence`. -/
theorem beilinsonPair_projectiveLine_interop_witness (k : Type u) [Field k]
    [HasDerivedCategory.{w} (TauCeti.AlgebraicGeometry.projectiveLine k).Modules] :
    let O_neg1 := AlgebraicGeometry.projectiveLineBoundedTwistingComplex k (-1)
    let O_zero := AlgebraicGeometry.projectiveLineBoundedTwistingComplex k 0
    IsStrongExceptionalSequence k ![O_neg1, O_zero] ∧
      CategoryTheory.IsExceptionalPair k O_neg1 O_zero ∧
      ¬ CategoryTheory.IsExceptionalSequence k ![O_zero, O_neg1] := by
  intro O_neg1 O_zero
  have hStrongAG :=
    AlgebraicGeometry.isStrongExceptionalCollection_bounded_beilinsonPair_projectiveLine.{w} k
  have hStrong : IsStrongExceptionalSequence k ![O_neg1, O_zero] :=
    (isStrongExceptionalSequence_iff_agStrongExceptionalCollection k ![O_neg1, O_zero]).mpr
      hStrongAG
  have hPair : CategoryTheory.IsExceptionalPair k O_neg1 O_zero :=
    (CategoryTheory.isExceptionalSequence_pair_iff k O_neg1 O_zero).mp hStrong.1
  have hNotRev : ¬ CategoryTheory.IsExceptionalSequence k ![O_zero, O_neg1] := by
    rw [triangulatedExceptionalSequence_iff_agExceptionalCollection]
    exact
      AlgebraicGeometry.not_isExceptionalCollection_bounded_reverse_beilinsonPair_projectiveLine.{w}
        k
  exact ⟨hStrong, hPair, hNotRev⟩

end Witnesses

end CategoryTheory.Triangulated.DerivedInterop
end
