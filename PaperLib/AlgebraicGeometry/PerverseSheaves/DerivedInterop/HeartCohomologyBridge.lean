module

public import PaperLib.AlgebraicGeometry.PerverseSheaves.AbelianHeart.Basic
public import PaperLib.AlgebraicGeometry.PerverseSheaves.AbelianHeart.Cohomology
public import PaperLib.AlgebraicGeometry.PerverseSheaves.AbelianHeart.Functoriality
public import PaperLib.CategoryTheory.Triangulated.DerivedInterop.BoundedExtBridge
public import Mathlib.CategoryTheory.Triangulated.TStructure.Induced

/-!
# Bounded Derived Categories and Perverse-Sheaf `t`-Structure Heart Cohomology

This module bridges `TauCeti`'s bounded derived category infrastructure
(`TauCeti.DerivedCategory.Bounded.singleFunctor`, `ShortExact.boundedSingleTriangle`, and
`Functor.mapBoundedDerivedCategory`) with `PaperLib`'s Beilinson--Bernstein--Deligne--Gabber
(BBDG) abelian heart and `t`-cohomology suite (`TStructure.heartCohomology`, `Functor.mapHeart`,
and `TStructure.IsNonDegenerate`):

1. **Standard `t`-Structure Heart Equivalence on `D^b(A)` and `D(A)`**: Shows that for any
   `t`-structure `t` on a triangulated category `C`, the induced `t`-structure `t.onBounded` on
   `t.bounded.FullSubcategory` has `t.onBounded.bounded = ⊤`, is non-degenerate, makes `t.bounded.ι`
   `t`-exact, and has abelian heart canonically equivalent to `t.heart.FullSubcategory`
   (`onBoundedHeartEquivalence`). For any abelian category `A`, lifts
   `TauCeti.DerivedCategory.Bounded.singleFunctor A 0` to `boundedSingleToHeart A` and establishes
   the equivalence `standardTStructureSingleFunctorHeartEquiv` identifying `A` with the heart of
   the standard `t`-structure on `DerivedCategory.Bounded A` (with quasi-inverse given by degree-`0`
   homology `boundedHeartToAbelian A`).
2. **Long Exact Heart-Cohomology Sequences**: Bundles the three-term long exact sequence of
   `t.heartCohomology` for any distinguished triangle (`heartCohomology_longExact_from_triangle`),
   specializes via `ShortExact.boundedSingleTriangle` to produce the long exact perverse-cohomology
   sequence `⋯ ⟶ ^p H^n(S.X₁[0]) ⟶ ^p H^n(S.X₂[0]) ⟶ ^p H^n(S.X₃[0]) ⟶ ^p H^{n+1}(S.X₁[0]) ⟶ ⋯`
   for any short exact sequence `S` in `A` and any `t`-structure `p` on `DerivedCategory.Bounded A`
   (`perverseCohomology_longExact_of_shortExact`), and recovers short exactness in the standard
   heart in degree `0` (`standardHeart_shortExact_of_shortExact`).
3. **Exactness of Restricted `t`-Exact Functors & Derived Functoriality**: Packages exactness and
   finite-(co)limit preservation of `F.mapHeart t₁ t₂` (`tExactFunctor_induces_exactHeartFunctor`),
   proves that every exact functor `F : A₁ ⥤ A₂` induces `t`-exact functors `F.mapDerivedCategory`
   and `F.mapBoundedDerivedCategory`, and intertwines `(F.mapBoundedDerivedCategory).mapHeart` with
   `F` across `boundedSingleToHeart`.
4. **Bounded-Amplitude Conservativity of `{H^n_t}_{n ∈ ℤ}`**: Proves the sharp finite-interval
   conservativity criterion `boundedAmplitude_conservativity_bridge` (`f : X ⟶ Y` on `C^{[a, b]}` is
   an isomorphism iff `H^n_t(f)` is an isomorphism for `a ≤ n ≤ b`), deduces joint conservativity on
   `t.bounded` (`conservativity_of_bounded`), on bounded `t`-structures `t.bounded = ⊤`
   (`conservativity_of_bounded_eq_top`), and unconditionally on `t.onBounded`
   (`onBounded_heartCohomology_conservative`), together with concrete witnesses and degree-omission
   sharpness on `DerivedCategory.Bounded (ModuleCat.{0} ℚ)`.

## Main declarations

* `AlgebraicGeometry.PerverseSheaves.DerivedInterop.onBoundedHeartEquivalence`
* `AlgebraicGeometry.PerverseSheaves.DerivedInterop.boundedSingleToHeart`
* `AlgebraicGeometry.PerverseSheaves.DerivedInterop.boundedHeartToAbelian`
* `AlgebraicGeometry.PerverseSheaves.DerivedInterop.standardTStructureSingleFunctorHeartEquiv`
* `AlgebraicGeometry.PerverseSheaves.DerivedInterop.unboundedStandardTStructureHeartEquiv`
* `AlgebraicGeometry.PerverseSheaves.DerivedInterop.heartCohomology_longExact_from_triangle`
* `AlgebraicGeometry.PerverseSheaves.DerivedInterop.perverseCohomology_longExact_of_shortExact`
* `AlgebraicGeometry.PerverseSheaves.DerivedInterop.tExactFunctor_induces_exactHeartFunctor`
* `AlgebraicGeometry.PerverseSheaves.DerivedInterop.instTExactMapDerivedCategory`
* `AlgebraicGeometry.PerverseSheaves.DerivedInterop.instTExactMapBoundedDerivedCategory`
* `AlgebraicGeometry.PerverseSheaves.DerivedInterop.boundedAmplitude_conservativity_bridge`
* `AlgebraicGeometry.PerverseSheaves.DerivedInterop.conservativity_of_bounded`
* `AlgebraicGeometry.PerverseSheaves.DerivedInterop.onBounded_heartCohomology_conservative`
-/

@[expose] public section

namespace AlgebraicGeometry.PerverseSheaves.DerivedInterop

open CategoryTheory Category Limits Preadditive Pretriangulated Triangulated ZeroObject
open CategoryTheory.Triangulated.DerivedInterop

universe w w₁ w₂ v v₁ v₂ u u₁ u₂

/-! ### 1. Induced bounded `t`-structure and standard `singleFunctor 0` heart equivalence -/

section BoundedHeartAndStandardEquiv

section GeneralOnBounded

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [IsTriangulated C]
  (t : TStructure C)

/-- Every object of `t.bounded.FullSubcategory` is bounded for the induced `t`-structure
`t.onBounded` (`t.onBounded.bounded = ⊤`). -/
theorem onBounded_bounded_eq_top : t.onBounded.bounded = ⊤ := by
  rw [eq_top_iff]
  rintro ⟨X, ⟨a, ha⟩, ⟨b, hb⟩⟩ _
  exact ⟨⟨a, (t.bounded.tStructure_isGE_iff t _ a).mpr ha⟩,
    ⟨b, (t.bounded.tStructure_isLE_iff t _ b).mpr hb⟩⟩

/-- The induced `t`-structure `t.onBounded` on `t.bounded.FullSubcategory` is non-degenerate. -/
theorem onBounded_isNonDegenerate : t.onBounded.IsNonDegenerate :=
  t.onBounded.isNonDegenerate_of_bounded_eq_top (onBounded_bounded_eq_top t)

/-- The canonical inclusion `t.bounded.ι : t.bounded.FullSubcategory ⥤ C` is `t`-exact from
`t.onBounded` to `t`. -/
scoped instance instTExactBoundedι : t.bounded.ι.TExact t.onBounded t where
  rightTExact := Functor.RightTExact.mk _ _ _ fun X hX ↦
    (t.bounded.tStructure_isLE_iff t X 0).mp hX
  leftTExact := Functor.LeftTExact.mk _ _ _ fun X hX ↦
    (t.bounded.tStructure_isGE_iff t X 0).mp hX

/-- Every object in `t.heart` belongs to `t.bounded`, yielding a canonical equivalence between the
heart of `t.onBounded` on `t.bounded.FullSubcategory` and `t.heart.FullSubcategory`. -/
noncomputable def onBoundedHeartEquivalence :
    t.onBounded.heart.FullSubcategory ≌ t.heart.FullSubcategory where
  functor := t.bounded.ι.mapHeart t.onBounded t
  inverse :=
    t.onBounded.heart.lift
      (t.bounded.lift t.heart.ι fun Y ↦
        let ⟨hLE, hGE⟩ := (t.mem_heart_iff Y.obj).mp Y.2
        ⟨⟨0, hGE⟩, ⟨0, hLE⟩⟩)
      fun Y ↦ by
        obtain ⟨hLE, hGE⟩ := (t.mem_heart_iff Y.obj).mp Y.2
        exact (t.onBounded.mem_heart_iff _).mpr
          ⟨(t.bounded.tStructure_isLE_iff t _ 0).mpr hLE,
            (t.bounded.tStructure_isGE_iff t _ 0).mpr hGE⟩
  unitIso := NatIso.ofComponents
    (fun _ ↦ ObjectProperty.isoMk _ (ObjectProperty.isoMk _ (Iso.refl _)))
    fun _ ↦ ObjectProperty.hom_ext _ (ObjectProperty.hom_ext _
      ((comp_id _).trans (id_comp _).symm))
  counitIso := NatIso.ofComponents
    (fun _ ↦ ObjectProperty.isoMk _ (Iso.refl _))
    fun _ ↦ ObjectProperty.hom_ext _ ((comp_id _).trans (id_comp _).symm)
  functor_unitIso_comp _ := ObjectProperty.hom_ext _ (comp_id _)

/-- Forward functor of `onBoundedHeartEquivalence` is `t.bounded.ι.mapHeart t.onBounded t`. -/
@[simp, grind =]
theorem onBoundedHeartEquivalence_functor :
    (onBoundedHeartEquivalence t).functor = t.bounded.ι.mapHeart t.onBounded t := rfl

end GeneralOnBounded

section StandardDerivedHeart

variable (A : Type u) [Category.{v} A] [Abelian A] [HasDerivedCategory.{w} A]

variable {A} in
/-- For every `X : A`, the degree-`0` bounded single object
`(TauCeti.DerivedCategory.Bounded.singleFunctor A 0).obj X` lies in the heart of the standard
`t`-structure `(DerivedCategory.TStructure.t (C := A)).onBounded` on `DerivedCategory.Bounded A`. -/
theorem boundedSingleZero_mem_onBounded_heart (X : A) :
    (DerivedCategory.TStructure.t (C := A)).onBounded.heart
      ((TauCeti.DerivedCategory.Bounded.singleFunctor A 0).obj X) := by
  let tA := DerivedCategory.TStructure.t (C := A)
  rw [tA.onBounded.mem_heart_iff, tA.bounded.tStructure_isLE_iff, tA.bounded.tStructure_isGE_iff]
  exact ⟨show tA.IsLE ((DerivedCategory.singleFunctor A 0).obj X) 0 from inferInstance,
    show tA.IsGE ((DerivedCategory.singleFunctor A 0).obj X) 0 from inferInstance⟩

/-- Lift of `TauCeti.DerivedCategory.Bounded.singleFunctor A 0` to the abelian heart of the standard
`t`-structure on `DerivedCategory.Bounded A`. -/
noncomputable def boundedSingleToHeart :
    A ⥤ (DerivedCategory.TStructure.t (C := A)).onBounded.heart.FullSubcategory :=
  (DerivedCategory.TStructure.t (C := A)).onBounded.heart.lift
    (TauCeti.DerivedCategory.Bounded.singleFunctor A 0)
    boundedSingleZero_mem_onBounded_heart
  deriving Functor.Additive

/-- Definitional unfolding of `boundedSingleToHeart A`. -/
theorem boundedSingleToHeart_def :
    boundedSingleToHeart A =
      (DerivedCategory.TStructure.t (C := A)).onBounded.heart.lift
        (TauCeti.DerivedCategory.Bounded.singleFunctor A 0)
        boundedSingleZero_mem_onBounded_heart := (rfl)

/-- Underlying object in `DerivedCategory.Bounded A` of `(boundedSingleToHeart A).obj X`. -/
@[simp, grind =]
theorem boundedSingleToHeart_obj_obj (X : A) :
    ((boundedSingleToHeart A).obj X).obj =
      (TauCeti.DerivedCategory.Bounded.singleFunctor A 0).obj X := (rfl)

/-- Underlying morphism in `DerivedCategory.Bounded A` of `(boundedSingleToHeart A).map f`. -/
@[simp, grind =]
theorem boundedSingleToHeart_map_hom {X Y : A} (f : X ⟶ Y) :
    ((boundedSingleToHeart A).map f).hom =
      (TauCeti.DerivedCategory.Bounded.singleFunctor A 0).map f := (rfl)

/-- Degree-`0` homology functor from the heart of `(DerivedCategory.TStructure.t).onBounded` back to
`A`. -/
noncomputable def boundedHeartToAbelian :
    (DerivedCategory.TStructure.t (C := A)).onBounded.heart.FullSubcategory ⥤ A :=
  (DerivedCategory.TStructure.t (C := A)).onBounded.heart.ι ⋙
    DerivedCategory.Bounded.ι ⋙ DerivedCategory.homologyFunctor A 0
  deriving Functor.Additive

/-- Canonical natural isomorphism `boundedSingleToHeart A ⋙ boundedHeartToAbelian A ≅ 𝟭 A`. -/
noncomputable def boundedSingleToHeartCompHeartToAbelianIso :
    boundedSingleToHeart A ⋙ boundedHeartToAbelian A ≅ 𝟭 A :=
  DerivedCategory.singleFunctorCompHomologyFunctorIso A 0

/-- `boundedSingleToHeart A` is full. -/
scoped instance instFullBoundedSingleToHeart : (boundedSingleToHeart A).Full where
  map_surjective f :=
    ⟨(boundedSingleFullyFaithful (A := A) 0).preimage f.hom,
      ObjectProperty.hom_ext _ ((boundedSingleFullyFaithful (A := A) 0).map_preimage f.hom)⟩

/-- `boundedSingleToHeart A` is faithful. -/
scoped instance instFaithfulBoundedSingleToHeart : (boundedSingleToHeart A).Faithful where
  map_injective h :=
    (boundedSingleFullyFaithful (A := A) 0).map_injective
      ((DerivedCategory.TStructure.t (C := A)).onBounded.heart.ι.congr_map h)

/-- `boundedSingleToHeart A` is essentially surjective onto the heart of the standard bounded
`t`-structure. -/
scoped instance instEssSurjBoundedSingleToHeart : (boundedSingleToHeart A).EssSurj where
  mem_essImage Y := by
    let tA := DerivedCategory.TStructure.t (C := A)
    obtain ⟨hLE, hGE⟩ := (tA.onBounded.mem_heart_iff Y.obj).mp Y.2
    have : tA.IsLE Y.obj.obj 0 := (tA.bounded.tStructure_isLE_iff tA Y.obj 0).mp hLE
    have : tA.IsGE Y.obj.obj 0 := (tA.bounded.tStructure_isGE_iff tA Y.obj 0).mp hGE
    obtain ⟨X, ⟨e⟩⟩ := DerivedCategory.exists_iso_singleFunctor_obj_of_isGE_of_isLE Y.obj.obj 0
    exact ⟨X, ⟨tA.onBounded.heart.fullyFaithfulι.preimageIso
      (tA.bounded.fullyFaithfulι.preimageIso e.symm)⟩⟩

/-- `boundedSingleToHeart A` is an equivalence of categories. -/
scoped instance instIsEquivalenceBoundedSingleToHeart : (boundedSingleToHeart A).IsEquivalence := {}

/-- **Equivalence between `A` and the standard `t`-structure heart of `D^b(A)`**: for any abelian
category `A`, `singleFunctor A 0` induces an equivalence of categories
`A ≌ (DerivedCategory.TStructure.t (C := A)).onBounded.heart.FullSubcategory`. -/
noncomputable def standardTStructureSingleFunctorHeartEquiv :
    A ≌ (DerivedCategory.TStructure.t (C := A)).onBounded.heart.FullSubcategory :=
  (boundedSingleToHeart A).asEquivalence

/-- The forward functor of `standardTStructureSingleFunctorHeartEquiv A` is
`boundedSingleToHeart A`. -/
@[simp, grind =]
theorem standardTStructureSingleFunctorHeartEquiv_functor :
    (standardTStructureSingleFunctorHeartEquiv A).functor = boundedSingleToHeart A :=
  (boundedSingleToHeart A).asEquivalence_functor

/-- The quasi-inverse of `standardTStructureSingleFunctorHeartEquiv A` is naturally isomorphic to
`boundedHeartToAbelian A` (`H^0 ∘ ι`). -/
noncomputable def standardTStructureSingleFunctorHeartEquivInverseIso :
    (standardTStructureSingleFunctorHeartEquiv A).inverse ≅ boundedHeartToAbelian A :=
  (Functor.rightUnitor _).symm ≪≫
    Functor.isoWhiskerLeft _ (boundedSingleToHeartCompHeartToAbelianIso A).symm ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight
      (Functor.isoWhiskerLeft _
        (eqToIso (standardTStructureSingleFunctorHeartEquiv_functor A).symm)) _ ≪≫
    Functor.isoWhiskerRight (standardTStructureSingleFunctorHeartEquiv A).counitIso _ ≪≫
    Functor.leftUnitor _

/-- Equivalence between `A` and the standard `t`-structure heart of the unbounded derived category
`DerivedCategory A`, obtained by composing `standardTStructureSingleFunctorHeartEquiv A` with
`onBoundedHeartEquivalence`. -/
noncomputable def unboundedStandardTStructureHeartEquiv :
    A ≌ (DerivedCategory.TStructure.t (C := A)).heart.FullSubcategory :=
  (standardTStructureSingleFunctorHeartEquiv A).trans
    (onBoundedHeartEquivalence (DerivedCategory.TStructure.t (C := A)))

end StandardDerivedHeart

end BoundedHeartAndStandardEquiv

/-! ### 2. Long exact heart-cohomology sequences from triangles and short exact sequences -/

section LongExactCohomology

/-- **Three-point long exact `t`-cohomology sequence of a distinguished triangle**: for any
`t`-structure `t` on a triangulated category `C`, any distinguished triangle `T ∈ distTriang C`, and
any `n₀ + 1 = n₁`, the sequence
`H^{n₀}_t(T.obj₁) ⟶ H^{n₀}_t(T.obj₂) ⟶ H^{n₀}_t(T.obj₃) ⟶ H^{n₁}_t(T.obj₁) ⟶ H^{n₁}_t(T.obj₂)`
is exact at `H^{n₀}_t(T.obj₂)`, `H^{n₀}_t(T.obj₃)`, and `H^{n₁}_t(T.obj₁)`. -/
theorem heartCohomology_longExact_from_triangle
    {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [IsTriangulated C]
    (t : TStructure C) (T : Triangle C) (hT : T ∈ distTriang C) (n₀ n₁ : ℤ)
    (h : n₀ + 1 = n₁ := by lia) :
    (ShortComplex.mk ((t.heartCohomology n₀).map T.mor₁) ((t.heartCohomology n₀).map T.mor₂)
      (t.heartCohomology₀.homologySequence_comp T hT n₀)).Exact ∧
    (ShortComplex.mk ((t.heartCohomology n₀).map T.mor₂) (t.heartCohomologyδ T n₀ n₁ h)
      (t.heartCohomology₀.comp_homologySequenceδ T hT n₀ n₁ h)).Exact ∧
    (ShortComplex.mk (t.heartCohomologyδ T n₀ n₁ h) ((t.heartCohomology n₁).map T.mor₁)
      (t.heartCohomology₀.homologySequenceδ_comp T hT n₀ n₁ h)).Exact :=
  ⟨t.heartCohomology_exact₂ T hT n₀,
    t.heartCohomology_exact₃ T hT n₀ n₁ h,
    t.heartCohomology_exact₁ T hT n₀ n₁ h⟩

/-- **Long exact perverse-heart cohomology sequence of a short exact sequence**: for any short exact
sequence `S` in an abelian category `A` and any `t`-structure `p` on `DerivedCategory.Bounded A`
(such as a perverse `t`-structure or `t.onBounded`), `hS.boundedSingleTriangle` induces exactness at
`^p H^{n₀}(S.X₂[0])`, `^p H^{n₀}(S.X₃[0])`, and `^p H^{n₁}(S.X₁[0])` for every `n₀ + 1 = n₁`. -/
theorem perverseCohomology_longExact_of_shortExact
    {A : Type u} [Category.{v} A] [Abelian A] [HasDerivedCategory.{w} A]
    (p : TStructure (DerivedCategory.Bounded A))
    {S : ShortComplex A} (hS : S.ShortExact) (n₀ n₁ : ℤ) (h : n₀ + 1 = n₁ := by lia) :
    let T := hS.boundedSingleTriangle
    let hT := boundedSingle_preserves_distinguishedTriangle hS
    (ShortComplex.mk ((p.heartCohomology n₀).map T.mor₁) ((p.heartCohomology n₀).map T.mor₂)
      (p.heartCohomology₀.homologySequence_comp T hT n₀)).Exact ∧
    (ShortComplex.mk ((p.heartCohomology n₀).map T.mor₂) (p.heartCohomologyδ T n₀ n₁ h)
      (p.heartCohomology₀.comp_homologySequenceδ T hT n₀ n₁ h)).Exact ∧
    (ShortComplex.mk (p.heartCohomologyδ T n₀ n₁ h) ((p.heartCohomology n₁).map T.mor₁)
      (p.heartCohomology₀.homologySequenceδ_comp T hT n₀ n₁ h)).Exact :=
  heartCohomology_longExact_from_triangle p hS.boundedSingleTriangle
    (boundedSingle_preserves_distinguishedTriangle hS) n₀ n₁ h

/-- Under `boundedSingleToHeart A`, every short exact sequence `S` in `A` maps to a short exact
sequence in the standard bounded heart `(DerivedCategory.TStructure.t (C := A)).onBounded.heart`. -/
theorem standardHeart_shortExact_of_shortExact
    {A : Type u} [Category.{v} A] [Abelian A] [HasDerivedCategory.{w} A]
    {S : ShortComplex A} (hS : S.ShortExact) :
    (S.map (boundedSingleToHeart A)).ShortExact :=
  hS.map_of_exact (boundedSingleToHeart A)

end LongExactCohomology

/-! ### 3. Exactness of restricted `t`-exact functors and derived `TExact` bridges -/

section TExactFunctorBridges

/-- **Exactness of restricted `t`-exact functors**: for any `t`-exact triangulated functor
`F : C ⥤ D` between triangulated categories, the induced functor `F.mapHeart t₁ t₂` between abelian
hearts preserves short exact sequences, homology, finite limits, and finite colimits. -/
theorem tExactFunctor_induces_exactHeartFunctor
    {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]
    [Preadditive C] [Preadditive D] [HasZeroObject C] [HasZeroObject D]
    [HasShift C ℤ] [HasShift D ℤ]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [∀ n : ℤ, (shiftFunctor D n).Additive]
    [Pretriangulated C] [Pretriangulated D] [IsTriangulated C] [IsTriangulated D]
    (F : C ⥤ D) [F.CommShift ℤ] [F.IsTriangulated]
    (t₁ : TStructure C) (t₂ : TStructure D) [F.TExact t₁ t₂] :
    (∀ ⦃S : ShortComplex t₁.heart.FullSubcategory⦄,
      S.ShortExact → (S.map (F.mapHeart t₁ t₂)).ShortExact) ∧
      Nonempty (F.mapHeart t₁ t₂).PreservesHomology ∧
      Nonempty (PreservesFiniteLimits (F.mapHeart t₁ t₂)) ∧
      Nonempty (PreservesFiniteColimits (F.mapHeart t₁ t₂)) :=
  ⟨fun _ hS ↦ F.mapHeart_shortExact t₁ t₂ hS,
    ⟨inferInstance⟩, ⟨inferInstance⟩, ⟨inferInstance⟩⟩

section DerivedExactFunctorTExact

variable {A₁ : Type u₁} [Category.{v₁} A₁] [Abelian A₁] [HasDerivedCategory.{w₁} A₁]
  {A₂ : Type u₂} [Category.{v₂} A₂] [Abelian A₂] [HasDerivedCategory.{w₂} A₂]
  (F : A₁ ⥤ A₂) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

/-- Every exact functor `F : A₁ ⥤ A₂` between abelian categories induces a `t`-exact triangulated
functor `F.mapDerivedCategory` with respect to the canonical `t`-structures. -/
scoped instance instTExactMapDerivedCategory :
    F.mapDerivedCategory.TExact
      (DerivedCategory.TStructure.t (C := A₁))
      (DerivedCategory.TStructure.t (C := A₂)) where
  rightTExact := Functor.RightTExact.mk _ _ _ fun X hX ↦ by
    have : X.IsLE 0 := hX
    obtain ⟨K, _, ⟨e⟩⟩ := X.exists_iso_Q_obj_of_isLE 0
    let L : CochainComplex A₂ ℤ := (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K
    have : L.IsLE 0 := by
      rw [CochainComplex.isLE_iff]
      exact fun i hi ↦ (K.exactAt_of_isLE 0 i hi).map F
    have : (DerivedCategory.TStructure.t (C := A₂)).IsLE
        ((F.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q).obj K) 0 :=
      show (DerivedCategory.Q.obj L).IsLE 0 from inferInstance
    exact (DerivedCategory.TStructure.t (C := A₂)).isLE_of_iso
      (F.mapDerivedCategory.mapIso e ≪≫ F.mapDerivedCategoryFactors.app K).symm 0
  leftTExact := Functor.LeftTExact.mk _ _ _ fun X hX ↦ by
    have : X.IsGE 0 := hX
    obtain ⟨K, _, ⟨e⟩⟩ := X.exists_iso_Q_obj_of_isGE 0
    let L : CochainComplex A₂ ℤ := (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K
    have : L.IsGE 0 := by
      rw [CochainComplex.isGE_iff]
      exact fun i hi ↦ (K.exactAt_of_isGE 0 i hi).map F
    have : (DerivedCategory.TStructure.t (C := A₂)).IsGE
        ((F.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q).obj K) 0 :=
      show (DerivedCategory.Q.obj L).IsGE 0 from inferInstance
    exact (DerivedCategory.TStructure.t (C := A₂)).isGE_of_iso
      (F.mapDerivedCategory.mapIso e ≪≫ F.mapDerivedCategoryFactors.app K).symm 0

/-- Every exact functor `F : A₁ ⥤ A₂` induces a `t`-exact triangulated functor
`F.mapBoundedDerivedCategory` between the bounded derived categories equipped with `onBounded`. -/
scoped instance instTExactMapBoundedDerivedCategory :
    F.mapBoundedDerivedCategory.TExact
      (DerivedCategory.TStructure.t (C := A₁)).onBounded
      (DerivedCategory.TStructure.t (C := A₂)).onBounded where
  rightTExact := Functor.RightTExact.mk _ _ _ fun X hX ↦ by
    let t₁ := DerivedCategory.TStructure.t (C := A₁)
    let t₂ := DerivedCategory.TStructure.t (C := A₂)
    have : t₁.IsLE X.obj 0 := (t₁.bounded.tStructure_isLE_iff t₁ X 0).mp hX
    have : t₂.IsLE ((DerivedCategory.Bounded.ι ⋙ F.mapDerivedCategory).obj X) 0 :=
      Functor.RightTExact.isLE_obj F.mapDerivedCategory t₁ t₂ X.obj 0
    have hIso : t₂.IsLE (F.mapBoundedDerivedCategory.obj X).obj 0 :=
      t₂.isLE_of_iso (F.mapBoundedDerivedCategoryCompιIso.symm.app X) 0
    exact (t₂.bounded.tStructure_isLE_iff t₂ _ 0).mpr hIso
  leftTExact := Functor.LeftTExact.mk _ _ _ fun X hX ↦ by
    let t₁ := DerivedCategory.TStructure.t (C := A₁)
    let t₂ := DerivedCategory.TStructure.t (C := A₂)
    have : t₁.IsGE X.obj 0 := (t₁.bounded.tStructure_isGE_iff t₁ X 0).mp hX
    have : t₂.IsGE ((DerivedCategory.Bounded.ι ⋙ F.mapDerivedCategory).obj X) 0 :=
      Functor.LeftTExact.isGE_obj F.mapDerivedCategory t₁ t₂ X.obj 0
    have hIso : t₂.IsGE (F.mapBoundedDerivedCategory.obj X).obj 0 :=
      t₂.isGE_of_iso (F.mapBoundedDerivedCategoryCompιIso.symm.app X) 0
    exact (t₂.bounded.tStructure_isGE_iff t₂ _ 0).mpr hIso

/-- Natural isomorphism intertwining `(F.mapBoundedDerivedCategory).mapHeart` with `F` along
`boundedSingleToHeart`. -/
noncomputable def mapBoundedDerivedCategoryMapHeartCommIso :
    boundedSingleToHeart A₁ ⋙
        F.mapBoundedDerivedCategory.mapHeart
          (DerivedCategory.TStructure.t (C := A₁)).onBounded
          (DerivedCategory.TStructure.t (C := A₂)).onBounded ≅
      F ⋙ boundedSingleToHeart A₂ :=
  ((DerivedCategory.TStructure.t (C := A₂)).onBounded.heart.fullyFaithfulι.whiskeringRight
    A₁).preimageIso (F.mapBoundedDerivedCategorySingleFunctor 0)

end DerivedExactFunctorTExact

end TExactFunctorBridges

/-! ### 4. Bounded-amplitude conservativity of `{H^n_t}_{n ∈ ℤ}` and sharpness witnesses -/

section BoundedConservativity

section GeneralConservativity

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [IsTriangulated C]
  (t : TStructure C)

/-- **Sharp bounded-amplitude conservativity bridge**: for any two objects `X, Y ∈ C^{[a, b]}` of a
triangulated category `C` equipped with a `t`-structure `t`, a morphism `f : X ⟶ Y` is an
isomorphism in `C` if and only if `(t.heartCohomology n).map f` is an isomorphism in
`t.heart.FullSubcategory` for every integer `n` in the amplitude interval `a ≤ n ≤ b`. -/
theorem boundedAmplitude_conservativity_bridge {X Y : C} (a b : ℤ)
    [t.IsGE X a] [t.IsLE X b] [t.IsGE Y a] [t.IsLE Y b] (f : X ⟶ Y) :
    IsIso f ↔ ∀ n : ℤ, a ≤ n → n ≤ b → IsIso ((t.heartCohomology n).map f) := by
  refine ⟨fun _ n _ _ ↦ (t.heartCohomology n).map_isIso f, fun hIso ↦ ?_⟩
  by_cases hab : b < a
  · have hZX : IsZero X := t.isZero X b a hab
    have hZY : IsZero Y := t.isZero Y b a hab
    exact ⟨⟨0, hZX.eq_of_src _ _, hZY.eq_of_src _ _⟩⟩
  · push Not at hab
    obtain ⟨Z, g, h, hT⟩ := distinguished_cocone_triangle f
    suffices hZ : IsZero Z from (Triangle.distinguished_iff_of_isZero₃ _ hZ).mp hT
    have hrot := rot_of_distTriang _ hT
    have hZ_ge : t.IsGE Z (a - 1) :=
      t.isGE₂ _ hrot (a - 1) (t.isGE_of_ge Y (a - 1) a (by lia))
        (t.isGE_shift X a 1 (a - 1) (by lia))
    have hZ_le : t.IsLE Z b := by
      have : t.IsLE (X⟦(1 : ℤ)⟧) (b - 1) := t.isLE_shift X b 1 (b - 1) (by lia)
      exact t.isLE₂ _ hrot b ‹t.IsLE Y b› (t.isLE_of_le (X⟦(1 : ℤ)⟧) (b - 1) b (by lia))
    refine (t.isZero_iff_forall_isZero_heartCohomology_of_isGE_of_isLE Z (a - 1) b).mpr fun n ↦ ?_
    by_cases hna : n < a - 1
    · have : t.IsGE (Z⟦n⟧) (a - 1 - n) := t.isGE_shift Z (a - 1) n (a - 1 - n) (by lia)
      have : t.IsGE (Z⟦n⟧) 1 := t.isGE_of_ge (Z⟦n⟧) 1 (a - 1 - n) (by lia)
      exact t.isZero_heartCohomology₀_obj_of_isGE (Z⟦n⟧)
    · by_cases hnb : b < n
      · have : t.IsLE (Z⟦n⟧) (b - n) := t.isLE_shift Z b n (b - n) (by lia)
        have : t.IsLE (Z⟦n⟧) (-1) := t.isLE_of_le (Z⟦n⟧) (b - n) (-1) (by lia)
        exact t.isZero_heartCohomology₀_obj_of_isLE (Z⟦n⟧)
      · have hex3 := t.heartCohomology_exact₃ _ hT n (n + 1) rfl
        have hg0 : (t.heartCohomology n).map g = 0 := by
          by_cases hEqA : n = a - 1
          · have : t.IsGE (Y⟦n⟧) 1 := t.isGE_shift Y a n 1 (by lia)
            exact (t.isZero_heartCohomology₀_obj_of_isGE (Y⟦n⟧)).eq_of_src _ _
          · have hIso_n : IsIso ((t.heartCohomology n).map f) := hIso n (by lia) (by lia)
            rw [← cancel_epi ((t.heartCohomology n).map f), comp_zero]
            exact t.heartCohomology₀.homologySequence_comp _ hT n
        have hδ0 : t.heartCohomologyδ (Triangle.mk f g h) n (n + 1) rfl = 0 := by
          by_cases hEqB : n = b
          · have : t.IsLE (X⟦n + 1⟧) (-1) := t.isLE_shift X b (n + 1) (-1) (by lia)
            exact (t.isZero_heartCohomology₀_obj_of_isLE (X⟦n + 1⟧)).eq_of_tgt _ _
          · have hIso_n1 : IsIso ((t.heartCohomology (n + 1)).map f) :=
              hIso (n + 1) (by lia) (by lia)
            rw [← cancel_mono ((t.heartCohomology (n + 1)).map f), zero_comp]
            exact t.heartCohomology₀.homologySequenceδ_comp _ hT n (n + 1) rfl
        exact hex3.isZero_of_both_zeros hg0 hδ0

/-- **Joint conservativity of `{H^n_t}_{n ∈ ℤ}` on `t`-bounded objects**: for any `X, Y` in
`t.bounded` and `f : X ⟶ Y`, `f` is an isomorphism iff `(t.heartCohomology n).map f` is an
isomorphism for all `n : ℤ`. -/
theorem conservativity_of_bounded {X Y : C} (hX : t.bounded X) (hY : t.bounded Y) (f : X ⟶ Y) :
    IsIso f ↔ ∀ n : ℤ, IsIso ((t.heartCohomology n).map f) := by
  obtain ⟨⟨a₁, _⟩, ⟨b₁, _⟩⟩ := hX
  obtain ⟨⟨a₂, _⟩, ⟨b₂, _⟩⟩ := hY
  have : t.IsGE X (min a₁ a₂) := t.isGE_of_ge X (min a₁ a₂) a₁ (min_le_left a₁ a₂)
  have : t.IsGE Y (min a₁ a₂) := t.isGE_of_ge Y (min a₁ a₂) a₂ (min_le_right a₁ a₂)
  have : t.IsLE X (max b₁ b₂) := t.isLE_of_le X b₁ (max b₁ b₂) (le_max_left b₁ b₂)
  have : t.IsLE Y (max b₁ b₂) := t.isLE_of_le Y b₂ (max b₁ b₂) (le_max_right b₁ b₂)
  exact ⟨fun _ n ↦ (t.heartCohomology n).map_isIso f, fun h ↦
    (boundedAmplitude_conservativity_bridge t (min a₁ a₂) (max b₁ b₂) f).mpr fun n _ _ ↦ h n⟩

/-- On any bounded `t`-structure (`t.bounded = ⊤`), the family `{t.heartCohomology n}_{n ∈ ℤ}` is
jointly conservative on all morphisms of `C`. -/
theorem conservativity_of_bounded_eq_top (hb : t.bounded = ⊤) {X Y : C} (f : X ⟶ Y) :
    IsIso f ↔ ∀ n : ℤ, IsIso ((t.heartCohomology n).map f) :=
  conservativity_of_bounded t (hb.symm ▸ trivial) (hb.symm ▸ trivial) f

/-- Unconditional joint conservativity of `{t.onBounded.heartCohomology n}_{n ∈ ℤ}` on
`t.bounded.FullSubcategory`. -/
theorem onBounded_heartCohomology_conservative {X Y : t.bounded.FullSubcategory} (f : X ⟶ Y) :
    IsIso f ↔ ∀ n : ℤ, IsIso ((t.onBounded.heartCohomology n).map f) :=
  conservativity_of_bounded_eq_top t.onBounded (onBounded_bounded_eq_top t) f

end GeneralConservativity

section RatWitnessAndSharpness

/-- **Concrete `ℚ` heart-equivalence and conservativity witness (with degree-omission sharpness)**:
on `DerivedCategory.Bounded (ModuleCat.{0} ℚ)`, `boundedSingleToHeart` maps `ℚ` to a non-zero
object of the standard bounded heart, `{H^n}_{n ∈ ℤ}` is jointly conservative, and omitting `n = 0`
fails conservativity (`0 : ℚ[0] ⟶ ℚ[0]` induces isomorphisms on `H^n` for every `n ≠ 0` while not
being an isomorphism). -/
theorem standardBoundedHeart_rat_conservativity_witness :
    let _ : HasDerivedCategory.{1} (ModuleCat.{0} ℚ) :=
      HasDerivedCategory.standard (ModuleCat.{0} ℚ)
    let tB := (DerivedCategory.TStructure.t (C := ModuleCat.{0} ℚ)).onBounded
    let Q := ModuleCat.of ℚ ℚ
    let Q_heart := (boundedSingleToHeart (ModuleCat.{0} ℚ)).obj Q
    let Q_b := (TauCeti.DerivedCategory.Bounded.singleFunctor (ModuleCat.{0} ℚ) 0).obj Q
    ¬ IsZero Q_heart ∧
      (∀ f : Q_b ⟶ Q_b, IsIso f ↔ ∀ n : ℤ, IsIso ((tB.heartCohomology n).map f)) ∧
      (∀ n : ℤ, n ≠ 0 → IsIso ((tB.heartCohomology n).map (0 : Q_b ⟶ Q_b))) ∧
      ¬ IsIso (0 : Q_b ⟶ Q_b) := by
  let _ : HasDerivedCategory.{1} (ModuleCat.{0} ℚ) :=
    HasDerivedCategory.standard (ModuleCat.{0} ℚ)
  let tA := DerivedCategory.TStructure.t (C := ModuleCat.{0} ℚ)
  let tB := tA.onBounded
  let Q := ModuleCat.of ℚ ℚ
  let Q_heart := (boundedSingleToHeart (ModuleCat.{0} ℚ)).obj Q
  let Q_b := (TauCeti.DerivedCategory.Bounded.singleFunctor (ModuleCat.{0} ℚ) 0).obj Q
  have hQ0 : ¬ IsZero Q := not_isZero_of_injective_toSpanSingleton_id
    (ModuleCat.bijective_toSpanSingleton_id_self ℚ).injective
  have hNotZeroHeart : ¬ IsZero Q_heart := fun hZ ↦
    hQ0 (IsZero.of_full_of_faithful_of_isZero (boundedSingleToHeart (ModuleCat.{0} ℚ)) Q hZ)
  have hNotZeroQb : ¬ IsZero Q_b := fun hZ ↦
    hQ0 (IsZero.of_full_of_faithful_of_isZero
      (TauCeti.DerivedCategory.Bounded.singleFunctor (ModuleCat.{0} ℚ) 0) Q hZ)
  obtain ⟨hQb_le, hQb_ge⟩ := (tB.mem_heart_iff Q_b).mp (boundedSingleZero_mem_onBounded_heart Q)
  have hIsoNeZero : ∀ n : ℤ, n ≠ 0 → IsIso ((tB.heartCohomology n).map (0 : Q_b ⟶ Q_b)) := by
    intro n hn
    have hZ_Hn : IsZero ((tB.heartCohomology n).obj Q_b) := by
      rcases lt_or_gt_of_ne hn with hlt | hgt
      · have : tB.IsGE (Q_b⟦n⟧) (-n) := tB.isGE_shift Q_b 0 n (-n) (by lia)
        have : tB.IsGE (Q_b⟦n⟧) 1 := tB.isGE_of_ge (Q_b⟦n⟧) 1 (-n) (by lia)
        exact tB.isZero_heartCohomology₀_obj_of_isGE (Q_b⟦n⟧)
      · have : tB.IsLE (Q_b⟦n⟧) (-n) := tB.isLE_shift Q_b 0 n (-n) (by lia)
        have : tB.IsLE (Q_b⟦n⟧) (-1) := tB.isLE_of_le (Q_b⟦n⟧) (-n) (-1) (by lia)
        exact tB.isZero_heartCohomology₀_obj_of_isLE (Q_b⟦n⟧)
    exact ⟨⟨0, hZ_Hn.eq_of_src _ _, hZ_Hn.eq_of_src _ _⟩⟩
  have hNotIsoZero : ¬ IsIso (0 : Q_b ⟶ Q_b) := fun hIso ↦
    hNotZeroQb ((IsZero.iff_id_eq_zero Q_b).mpr
      (by rw [← @IsIso.hom_inv_id _ _ _ _ (0 : Q_b ⟶ Q_b) hIso, zero_comp]))
  exact ⟨hNotZeroHeart, fun f ↦ onBounded_heartCohomology_conservative tA f,
    hIsoNeZero, hNotIsoZero⟩

end RatWitnessAndSharpness

end BoundedConservativity

end AlgebraicGeometry.PerverseSheaves.DerivedInterop
end
