module

public import PaperLib.RingTheory.Almost.Algebra.SetupHom
public import TauCeti.Algebra.Category.ModuleCat.Monoidal.ChangeOfRings
public import TauCeti.CategoryTheory.Monoidal.Braided.Adjunction
public import TauCeti.RingTheory.Almost.Algebra

/-!
# Categorical Scalar Restriction and Base Change for Almost Modules and Algebras

Let `Φ : S.Hom S'` be a morphism of basic setups from `(V, m)` to `(V', m')`. We descend scalar
restriction along `Φ` to an exact additive functor `Module.restrictScalars Φ : Module S' ⥤ Module S`
(which is `V`-linear over a `V`-algebra base change), construct its left adjoint shriek scalar
extension `Module.extendScalars Φ : Module S ⥤ Module S'` (`M ↦ (V' ⊗[V] M_!)^a`) preserving all
colimits and binary tensor products, and equip `Module.restrictScalars Φ` with a lax braided
structure.

When `Φ` is strict, `Module.extendScalars Φ` intertwines almostification with
`ModuleCat.extendScalars Φ.ringHom`, preserves the monoidal unit, upgrades to a braided strong
monoidal functor, and induces a left-adjoint base-change functor
`Algebra.extendScalars : Algebra S ⥤ Algebra S'` (and in particular
`Algebra.baseChange S W : Algebra S ⥤ Algebra (S.baseChange W)`) on almost algebras.

## Main declarations

- `TauCeti.Almost.Module.restrictScalars`, `TauCeti.Almost.Module.toAlmostCompRestrictScalarsIso`,
  `TauCeti.Almost.Module.restrictScalars_map_smul`,
  `TauCeti.Almost.Module.restrictScalars_linear_of_algebra`: categorical scalar restriction,
  exactness, additivity, and `V`-linearity over a `V`-algebra.
- `TauCeti.Almost.Module.extendScalars`, `TauCeti.Almost.Module.extendRestrictScalarsAdj`,
  `TauCeti.Almost.Module.extendScalarsTensorIso`, `TauCeti.Almost.Module.restrictScalarsLaxBraided`:
  shriek scalar extension, adjunction `Φ^* ⊣ Φ_*`, preservation of binary tensor products, and lax
  braided structure on scalar restriction.
- `TauCeti.Almost.Module.toAlmostCompExtendScalarsIso`,
  `TauCeti.Almost.Module.extendScalarsUnitIso`, `TauCeti.Almost.Module.extendScalarsMonoidal`,
  `TauCeti.Almost.Module.extendScalarsBraided`: strict compatibility with almostification and
  braided strong monoidal upgrade of `Module.extendScalars Φ`.
- `TauCeti.Almost.Algebra.restrictScalars`, `TauCeti.Almost.Algebra.extendScalars`,
  `TauCeti.Almost.Algebra.extendRestrictScalarsAdj`, `TauCeti.Almost.Algebra.baseChange`,
  `TauCeti.Almost.Algebra.baseChangeRestrictScalarsAdj`: scalar restriction and strict base-change
  adjunction on almost algebras.
-/

public section

open CategoryTheory MonoidalCategory Limits
open scoped MonObj

namespace TauCeti.Almost

universe u

/-! ### Categorical scalar restriction and shriek scalar extension -/

namespace Module

section ScalarFunctors

variable {V V' : Type u} [CommRing V] [CommRing V'] {S : BasicSetup V} {S' : BasicSetup V'}

/-- Scalar restriction composed with `Module.toAlmost S` sends `S'`-almost-zero modules to zero
objects in `Module S`. -/
theorem isZero_restrictScalars_toAlmost (Φ : S.Hom S')
    (N' : ModuleCat.{u} V') (hN' : S'.IsAlmostZero N') :
    IsZero ((ModuleCat.restrictScalars Φ.ringHom ⋙ toAlmost S).obj N') :=
  (isZero_toAlmost_obj_iff S _).mpr (BasicSetup.isAlmostZero_restrictScalars Φ hN')

/-- Categorical scalar restriction `Φ_* : Module S' ⥤ Module S` along a morphism of basic setups
`Φ : S.Hom S'`, induced by the universal property of Serre quotient localization. -/
@[expose]
noncomputable def restrictScalars (Φ : S.Hom S') : Module S' ⥤ Module S :=
  lift S' (ModuleCat.restrictScalars Φ.ringHom ⋙ toAlmost S)
    (isZero_restrictScalars_toAlmost Φ)

/-- Definitional equality for `Module.restrictScalars Φ`. -/
theorem restrictScalars_def (Φ : S.Hom S') :
    restrictScalars Φ =
      lift S' (ModuleCat.restrictScalars Φ.ringHom ⋙ toAlmost S)
        (isZero_restrictScalars_toAlmost Φ) :=
  rfl

/-- Scalar restriction on almost modules commutes with almostification up to canonical natural
isomorphism `toAlmost S' ⋙ restrictScalars Φ ≅ ModuleCat.restrictScalars Φ.ringHom ⋙ toAlmost S`.
-/
noncomputable def toAlmostCompRestrictScalarsIso (Φ : S.Hom S') :
    toAlmost S' ⋙ restrictScalars Φ ≅ ModuleCat.restrictScalars Φ.ringHom ⋙ toAlmost S :=
  fac S' (ModuleCat.restrictScalars Φ.ringHom ⋙ toAlmost S)
    (isZero_restrictScalars_toAlmost Φ)

/-- Scalar restriction `Module.restrictScalars Φ` preserves finite limits. -/
instance instPreservesFiniteLimitsRestrictScalars (Φ : S.Hom S') :
    PreservesFiniteLimits (restrictScalars Φ) :=
  inferInstanceAs (PreservesFiniteLimits (lift S' _ _))

/-- Scalar restriction `Module.restrictScalars Φ` preserves finite colimits, hence is exact. -/
instance instPreservesFiniteColimitsRestrictScalars (Φ : S.Hom S') :
    PreservesFiniteColimits (restrictScalars Φ) :=
  inferInstanceAs (PreservesFiniteColimits (lift S' _ _))

/-- Scalar restriction `Module.restrictScalars Φ` is an additive functor. -/
instance instAdditiveRestrictScalars (Φ : S.Hom S') : (restrictScalars Φ).Additive :=
  Functor.additive_of_preserves_binary_products _

/-- Scalar action compatibility of `Module.restrictScalars Φ`: scaling a morphism in `Module S'` by
`Φ.ringHom v` restricts to scaling by `v` in `Module S`. -/
theorem restrictScalars_map_smul (Φ : S.Hom S') {X Y : Module S'} (f : X ⟶ Y) (v : V) :
    (restrictScalars Φ).map (Φ.ringHom v • f) = v • (restrictScalars Φ).map f := by
  let M' := (toAlmost S').objPreimage X
  let e := (toAlmost S').objObjPreimageIso X
  have hf : Φ.ringHom v • f =
      e.inv ≫ (toAlmost S').map (Φ.ringHom v • 𝟙 M') ≫ e.hom ≫ f := by
    rw [(toAlmost S').map_smul, (toAlmost S').map_id, Linear.smul_comp, Linear.comp_smul,
      Category.id_comp, Iso.inv_hom_id_assoc]
  have hcancel : (restrictScalars Φ).map ((toAlmost S').map (Φ.ringHom v • 𝟙 M')) =
      (toAlmostCompRestrictScalarsIso Φ).hom.app M' ≫
        (toAlmost S).map ((ModuleCat.restrictScalars Φ.ringHom).map (Φ.ringHom v • 𝟙 M')) ≫
          (toAlmostCompRestrictScalarsIso Φ).inv.app M' :=
    (NatIso.naturality_2 (toAlmostCompRestrictScalarsIso Φ) (Φ.ringHom v • 𝟙 M')).symm
  have hres : (ModuleCat.restrictScalars Φ.ringHom).map (Φ.ringHom v • 𝟙 M') =
      v • 𝟙 ((ModuleCat.restrictScalars Φ.ringHom).obj M') :=
    ModuleCat.hom_ext <| LinearMap.ext fun y ↦ (ModuleCat.restrictScalars.smul_def _ _ _).symm
  have hmid : (restrictScalars Φ).map ((toAlmost S').map (Φ.ringHom v • 𝟙 M')) =
      v • 𝟙 ((restrictScalars Φ).obj ((toAlmost S').obj M')) := by
    rw [hcancel, hres, (toAlmost S).map_smul, (toAlmost S).map_id, Linear.smul_comp,
      Linear.comp_smul]
    have h1 := Category.id_comp
      (X := (toAlmost S).obj ((ModuleCat.restrictScalars Φ.ringHom).obj M'))
      (Y := (restrictScalars Φ).obj ((toAlmost S').obj M'))
      ((toAlmostCompRestrictScalarsIso Φ).inv.app M')
    exact congrArg (v • ·)
      ((congrArg ((toAlmostCompRestrictScalarsIso Φ).hom.app M' ≫ ·) h1).trans
        ((toAlmostCompRestrictScalarsIso Φ).hom_inv_id_app M'))
  rw [hf, Functor.map_comp, Functor.map_comp, hmid, Linear.smul_comp, Linear.comp_smul,
    Category.id_comp, ← Functor.map_comp, Iso.inv_hom_id_assoc]

section BaseChangeLinear

variable [_root_.Algebra V V']

open scoped ModuleCat.Algebra

/-- When `V'` is a `V`-algebra, the category `Module S'` of almost `V'`-modules inherits a canonical
`V`-linear structure for which `toAlmost S'` is `V`-linear. -/
noncomputable scoped instance instLinearOfAlgebra : Linear V (Module S') :=
  Localization.linear V (toAlmost S') S'.almostZero.isoModSerre

/-- Almostification `toAlmost S'` is `V`-linear when `V'` is a `V`-algebra. -/
scoped instance instToAlmostLinearOfAlgebra : (toAlmost S').Linear V :=
  Localization.functor_linear V (toAlmost S') S'.almostZero.isoModSerre

/-- When `V'` is a `V`-algebra and `Φ.ringHom = algebraMap V V'`, categorical scalar restriction
`Module.restrictScalars Φ` is `V`-linear. -/
theorem restrictScalars_linear_of_algebra (Φ : S.Hom S')
    (hΦ : Φ.ringHom = algebraMap V V') :
    (restrictScalars Φ).Linear V := by
  let φₐ : V →ₐ[V] V' := _root_.Algebra.ofId V V'
  have hφ : Φ.ringHom = φₐ.toRingHom := hΦ
  have hF : (ModuleCat.restrictScalars Φ.ringHom ⋙ toAlmost S).Linear V := by
    rw [hφ]
    infer_instance
  have : Localization.Lifting (toAlmost S') S'.almostZero.isoModSerre
      (ModuleCat.restrictScalars Φ.ringHom ⋙ toAlmost S) (restrictScalars Φ) :=
    ⟨toAlmostCompRestrictScalarsIso Φ⟩
  exact (Localization.functor_linear_iff (toAlmost S') S'.almostZero.isoModSerre V
    (ModuleCat.restrictScalars Φ.ringHom ⋙ toAlmost S) (restrictScalars Φ)).mp hF

/-- Scalar restriction along `BasicSetup.ofAlgebra S W : S.Hom (S.baseChange W)` is `V`-linear. -/
scoped instance instLinearRestrictScalarsOfAlgebra (S : BasicSetup V) (W : Type u) [CommRing W]
    [_root_.Algebra V W] :
    (restrictScalars (S.ofAlgebra W)).Linear V :=
  restrictScalars_linear_of_algebra (S.ofAlgebra W) (S.ofAlgebra_ringHom W)

end BaseChangeLinear

/-- Shriek scalar extension `Φ^* : Module S ⥤ Module S'` along a morphism of basic setups
`Φ : S.Hom S'`, sending `M` to `(V' ⊗[V] M_!)^a`. -/
@[expose]
noncomputable def extendScalars (Φ : S.Hom S') : Module S ⥤ Module S' :=
  shriek S ⋙ ModuleCat.extendScalars Φ.ringHom ⋙ toAlmost S'

/-- Definitional equality for `Module.extendScalars Φ`. -/
theorem extendScalars_def (Φ : S.Hom S') :
    extendScalars Φ = shriek S ⋙ ModuleCat.extendScalars Φ.ringHom ⋙ toAlmost S' :=
  rfl

private noncomputable def elementsRestrictToAlmostIso (Φ : S.Hom S') :
    elements S' ⋙ ModuleCat.restrictScalars Φ.ringHom ⋙ toAlmost S ≅ restrictScalars Φ :=
  Functor.isoWhiskerLeft (elements S') (toAlmostCompRestrictScalarsIso Φ).symm ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (asIso (adjElements S').counit) (restrictScalars Φ) ≪≫
    Functor.leftUnitor (restrictScalars Φ)

/-- Shriek scalar extension `Module.extendScalars Φ` is left adjoint to scalar restriction
`Module.restrictScalars Φ` (`Φ^* ⊣ Φ_*`). -/
noncomputable def extendRestrictScalarsAdj (Φ : S.Hom S') :
    extendScalars Φ ⊣ restrictScalars Φ :=
  (((adjShriek S).comp (ModuleCat.extendRestrictScalarsAdj Φ.ringHom)).comp
    (adjElements S')).ofNatIsoLeft (Functor.associator _ _ _) |>.ofNatIsoRight
      (elementsRestrictToAlmostIso Φ)

/-- Shriek scalar extension `Module.extendScalars Φ` preserves all colimits. -/
instance instPreservesColimitsExtendScalars (Φ : S.Hom S') :
    PreservesColimits (extendScalars Φ) :=
  (extendRestrictScalarsAdj Φ).leftAdjoint_preservesColimits

/-- Scalar restriction `Module.restrictScalars Φ` preserves all limits. -/
instance instPreservesLimitsRestrictScalars (Φ : S.Hom S') :
    PreservesLimits (restrictScalars Φ) :=
  (extendRestrictScalarsAdj Φ).rightAdjoint_preservesLimits

/-- Object action of shriek scalar extension `Module.extendScalars Φ`. -/
@[simp]
theorem extendScalars_obj (Φ : S.Hom S') (M : Module S) :
    (extendScalars Φ).obj M =
      (toAlmost S').obj ((ModuleCat.extendScalars Φ.ringHom).obj ((shriek S).obj M)) :=
  rfl

/-! #### Monoidal and braided structures on scalar restriction and strict extension -/

/-- Extension of scalars `ModuleCat.extendScalars φ` between module categories is a braided strong
monoidal functor. -/
noncomputable scoped instance moduleCatExtendScalarsBraided (φ : V →+* V') :
    (ModuleCat.extendScalars φ).Braided :=
  (ModuleCat.extendRestrictScalarsAdj φ).leftAdjointBraided

/-- Shriek scalar extension `Module.extendScalars Φ` is oplax monoidal as the composite of the
oplax monoidal functor `Module.shriek S` with the strong monoidal functors
`ModuleCat.extendScalars Φ.ringHom` and `Module.toAlmost S'`. -/
noncomputable instance extendScalarsOplaxMonoidal (Φ : S.Hom S') :
    (extendScalars Φ).OplaxMonoidal :=
  inferInstanceAs
    ((shriek S ⋙ ModuleCat.extendScalars Φ.ringHom ⋙ toAlmost S').OplaxMonoidal)

/-- Scalar restriction `Module.restrictScalars Φ` inherits a lax monoidal structure as the right
adjoint of the oplax monoidal functor `Module.extendScalars Φ`. -/
noncomputable instance restrictScalarsLaxMonoidal (Φ : S.Hom S') :
    (restrictScalars Φ).LaxMonoidal :=
  (extendRestrictScalarsAdj Φ).rightAdjointLaxMonoidal

/-- `Module.extendRestrictScalarsAdj Φ` is a monoidal adjunction. -/
theorem extendRestrictScalarsAdj_isMonoidal (Φ : S.Hom S') :
    (extendRestrictScalarsAdj Φ).IsMonoidal :=
  inferInstance

/-- The oplax tensor comparison `δ (extendScalars Φ)` commutes with the symmetric braiding on
almost modules for every setup morphism `Φ`. -/
theorem extendScalars_map_braiding_hom_comp_δ (Φ : S.Hom S') (M N : Module S) :
    (extendScalars Φ).map (β_ M N).hom ≫ Functor.OplaxMonoidal.δ (extendScalars Φ) N M =
      Functor.OplaxMonoidal.δ (extendScalars Φ) M N ≫
        (β_ ((extendScalars Φ).obj M) ((extendScalars Φ).obj N)).hom := by
  have hshriek := (adjShriek S).map_braiding_hom_comp_δ M N
  have h1 (X Y : ModuleCat.{u} V) :=
    (ModuleCat.extendRestrictScalarsAdj Φ.ringHom).map_braiding_hom_comp_δ X Y
  have h2 (X Y : ModuleCat.{u} V') :
      (toAlmost S').map (β_ X Y).hom ≫ Functor.OplaxMonoidal.δ (toAlmost S') Y X =
        Functor.OplaxMonoidal.δ (toAlmost S') X Y ≫
          (β_ ((toAlmost S').obj X) ((toAlmost S').obj Y)).hom := by
    rw [← cancel_epi (Functor.LaxMonoidal.μ (toAlmost S') X Y),
      Functor.Monoidal.μ_δ_assoc, Functor.LaxBraided.braided_assoc, Functor.Monoidal.μ_δ,
      Category.comp_id]
  change (toAlmost S').map
      ((ModuleCat.extendScalars Φ.ringHom).map ((shriek S).map (β_ M N).hom)) ≫
      ((toAlmost S').map ((ModuleCat.extendScalars Φ.ringHom).map
        (Functor.OplaxMonoidal.δ (shriek S) N M)) ≫
      ((toAlmost S').map (Functor.OplaxMonoidal.δ (ModuleCat.extendScalars Φ.ringHom) _ _) ≫
        Functor.OplaxMonoidal.δ (toAlmost S') _ _)) =
    ((toAlmost S').map ((ModuleCat.extendScalars Φ.ringHom).map
      (Functor.OplaxMonoidal.δ (shriek S) M N)) ≫
      ((toAlmost S').map (Functor.OplaxMonoidal.δ (ModuleCat.extendScalars Φ.ringHom) _ _) ≫
        Functor.OplaxMonoidal.δ (toAlmost S') _ _)) ≫
      (β_ ((toAlmost S').obj ((ModuleCat.extendScalars Φ.ringHom).obj ((shriek S).obj M)))
        ((toAlmost S').obj ((ModuleCat.extendScalars Φ.ringHom).obj ((shriek S).obj N)))).hom
  simp only [Category.assoc]
  rw [← Functor.map_comp_assoc (toAlmost S'),
    ← Functor.map_comp (ModuleCat.extendScalars Φ.ringHom), hshriek,
    Functor.map_comp (ModuleCat.extendScalars Φ.ringHom),
    Functor.map_comp_assoc (toAlmost S')]
  congr 1
  rw [← Functor.map_comp_assoc (toAlmost S'), h1, Functor.map_comp_assoc (toAlmost S'), h2]

/-- Scalar restriction `Module.restrictScalars Φ` is a lax braided functor for every morphism of
basic setups `Φ : S.Hom S'`. -/
noncomputable instance restrictScalarsLaxBraided (Φ : S.Hom S') :
    (restrictScalars Φ).LaxBraided where
  toLaxMonoidal := restrictScalarsLaxMonoidal Φ
  braided :=
    (extendRestrictScalarsAdj Φ).μ_comp_map_braiding_hom
      (extendScalars_map_braiding_hom_comp_δ Φ)

/-- The underlying `LaxMonoidal` structure of `Module.restrictScalarsLaxBraided Φ` agrees with
`Module.restrictScalarsLaxMonoidal Φ`. -/
@[simp]
theorem restrictScalarsLaxBraided_toLaxMonoidal (Φ : S.Hom S') :
    (restrictScalarsLaxBraided Φ).toLaxMonoidal = restrictScalarsLaxMonoidal Φ :=
  rfl

/-- The oplax tensor comparison `δ (extendScalars Φ) M N` is an isomorphism for all `M, N` and
every setup morphism `Φ`. -/
instance isIso_extendScalars_δ (Φ : S.Hom S') (M N : Module S) :
    IsIso (Functor.OplaxMonoidal.δ (extendScalars Φ) M N) := by
  change IsIso (Functor.OplaxMonoidal.δ
    (shriek S ⋙ ModuleCat.extendScalars Φ.ringHom ⋙ toAlmost S') M N)
  simp only [Functor.OplaxMonoidal.comp_δ]
  infer_instance

/-- When `Φ : S.Hom S'` is strict, the counit `(M^a)_! → M` induces a canonical natural
isomorphism `toAlmost S ⋙ extendScalars Φ ≅ ModuleCat.extendScalars Φ.ringHom ⋙ toAlmost S'`. -/
@[expose]
noncomputable def toAlmostCompExtendScalarsIso {Φ : S.Hom S'} (hΦ : Φ.IsStrict) :
    toAlmost S ⋙ extendScalars Φ ≅ ModuleCat.extendScalars Φ.ringHom ⋙ toAlmost S' :=
  NatIso.ofComponents
    (fun M ↦ by
      let c : (toAlmost S ⋙ extendScalars Φ).obj M ⟶
          (ModuleCat.extendScalars Φ.ringHom ⋙ toAlmost S').obj M :=
        (toAlmost S').map ((ModuleCat.extendScalars Φ.ringHom).map ((adjShriek S).counit.app M))
      have : IsIso c := (isIso_toAlmost_map_iff S' _).mpr
        (BasicSetup.isAlmostIso_extendScalars_of_isStrict hΦ
          (isAlmostIso_adjShriek_counit_app S M))
      exact asIso c)
    (fun {M N} f ↦ by
      dsimp only [asIso_hom]
      change (toAlmost S').map ((ModuleCat.extendScalars Φ.ringHom).map
          ((shriek S).map ((toAlmost S).map f))) ≫
          (toAlmost S').map ((ModuleCat.extendScalars Φ.ringHom).map
            ((adjShriek S).counit.app N)) =
        (toAlmost S').map ((ModuleCat.extendScalars Φ.ringHom).map
          ((adjShriek S).counit.app M)) ≫
          (toAlmost S').map ((ModuleCat.extendScalars Φ.ringHom).map f)
      rw [← (toAlmost S').map_comp, ← (toAlmost S').map_comp,
        ← (ModuleCat.extendScalars Φ.ringHom).map_comp,
        ← (ModuleCat.extendScalars Φ.ringHom).map_comp]
      congr 2
      exact (adjShriek S).counit.naturality f)

/-- Explicit formula for the components of `Module.toAlmostCompExtendScalarsIso hΦ`. -/
@[simp]
theorem toAlmostCompExtendScalarsIso_hom_app {Φ : S.Hom S'} (hΦ : Φ.IsStrict)
    (M : ModuleCat.{u} V) :
    (toAlmostCompExtendScalarsIso hΦ).hom.app M =
      (toAlmost S').map ((ModuleCat.extendScalars Φ.ringHom).map
        ((adjShriek S).counit.app M)) :=
  rfl

/-- When `Φ : S.Hom S'` is strict, shriek scalar extension sends `V^a` to `(V')^a`. -/
@[expose]
noncomputable def extendScalarsUnitIso {Φ : S.Hom S'} (hΦ : Φ.IsStrict) :
    (extendScalars Φ).obj ((toAlmost S).obj (ModuleCat.of V V)) ≅
      (toAlmost S').obj (ModuleCat.of V' V') :=
  (toAlmostCompExtendScalarsIso hΦ).app (ModuleCat.of V V) ≪≫
    (toAlmost S').mapIso (Functor.Monoidal.εIso (ModuleCat.extendScalars Φ.ringHom)).symm

/-- Explicit formula for the forward morphism of `Module.extendScalarsUnitIso hΦ`. -/
@[simp]
theorem extendScalarsUnitIso_hom {Φ : S.Hom S'} (hΦ : Φ.IsStrict) :
    (extendScalarsUnitIso hΦ).hom =
      (toAlmost S').map ((ModuleCat.extendScalars Φ.ringHom).map
        ((adjShriek S).counit.app (ModuleCat.of V V))) ≫
        (toAlmost S').map (Functor.OplaxMonoidal.η (ModuleCat.extendScalars Φ.ringHom)) :=
  rfl

/-- When `Φ : S.Hom S'` is strict, the oplax unit comparison `η (extendScalars Φ)` is an
isomorphism. -/
theorem isIso_extendScalars_η_of_isStrict {Φ : S.Hom S'} (hΦ : Φ.IsStrict) :
    IsIso (Functor.OplaxMonoidal.η (extendScalars Φ)) := by
  change IsIso (Functor.OplaxMonoidal.η
    (shriek S ⋙ ModuleCat.extendScalars Φ.ringHom ⋙ toAlmost S'))
  simp only [Functor.OplaxMonoidal.comp_η, Functor.comp_map]
  have hη : Functor.OplaxMonoidal.η (shriek S) =
      (shriek S).map (Functor.LaxMonoidal.ε (toAlmost S)) ≫
        (adjShriek S).counit.app (𝟙_ (ModuleCat.{u} V)) := by
    rw [shriek_η, adjShriek_counit_app]
  rw [hη, Functor.map_comp, Functor.map_comp]
  have h_counit : IsIso ((toAlmost S').map ((ModuleCat.extendScalars Φ.ringHom).map
      ((adjShriek S).counit.app (𝟙_ (ModuleCat.{u} V))))) := by
    rw [isIso_toAlmost_map_iff]
    exact BasicSetup.isAlmostIso_extendScalars_of_isStrict hΦ
      (isAlmostIso_adjShriek_counit_app S _)
  infer_instance

/-- Along a strict morphism of basic setups `Φ : S.Hom S'`, shriek scalar extension
`Module.extendScalars Φ` upgrades to a strong monoidal functor. -/
@[expose, instance_reducible]
noncomputable def extendScalarsMonoidal {Φ : S.Hom S'} (hΦ : Φ.IsStrict) :
    (extendScalars Φ).Monoidal :=
  have := isIso_extendScalars_η_of_isStrict hΦ
  Functor.Monoidal.ofOplaxMonoidal (extendScalars Φ)

/-- The underlying `OplaxMonoidal` structure of `Module.extendScalarsMonoidal hΦ` agrees with
`Module.extendScalarsOplaxMonoidal Φ`. -/
theorem extendScalarsMonoidal_toOplaxMonoidal {Φ : S.Hom S'} (hΦ : Φ.IsStrict) :
    (extendScalarsMonoidal hΦ).toOplaxMonoidal = extendScalarsOplaxMonoidal Φ := by
  have := isIso_extendScalars_η_of_isStrict hΦ
  ext1
  · exact asIso_hom (Functor.OplaxMonoidal.η (extendScalars Φ))
  · funext M N
    exact asIso_hom (Functor.OplaxMonoidal.δ (extendScalars Φ) M N)

/-- Along a strict morphism of basic setups `Φ : S.Hom S'`, shriek scalar extension
`Module.extendScalars Φ` is a braided strong monoidal functor. -/
@[expose, instance_reducible]
noncomputable def extendScalarsBraided {Φ : S.Hom S'} (hΦ : Φ.IsStrict) :
    (extendScalars Φ).Braided :=
  let := extendScalarsMonoidal hΦ
  have : @Adjunction.IsMonoidal _ _ _ _ _ _ _ _ (extendRestrictScalarsAdj Φ)
      (extendScalarsMonoidal hΦ).toOplaxMonoidal
      (restrictScalarsLaxBraided Φ).toLaxMonoidal := by
    rw [extendScalarsMonoidal_toOplaxMonoidal, restrictScalarsLaxBraided_toLaxMonoidal]
    exact extendRestrictScalarsAdj_isMonoidal Φ
  (extendRestrictScalarsAdj Φ).leftAdjointBraided

/-- The underlying `Monoidal` structure of `Module.extendScalarsBraided hΦ` agrees with
`Module.extendScalarsMonoidal hΦ`. -/
@[simp]
theorem extendScalarsBraided_toMonoidal {Φ : S.Hom S'} (hΦ : Φ.IsStrict) :
    (extendScalarsBraided hΦ).toMonoidal = extendScalarsMonoidal hΦ := by
  let := extendScalarsMonoidal hΦ
  have : @Adjunction.IsMonoidal _ _ _ _ _ _ _ _ (extendRestrictScalarsAdj Φ)
      (extendScalarsMonoidal hΦ).toOplaxMonoidal
      (restrictScalarsLaxBraided Φ).toLaxMonoidal := by
    rw [extendScalarsMonoidal_toOplaxMonoidal, restrictScalarsLaxBraided_toLaxMonoidal]
    exact extendRestrictScalarsAdj_isMonoidal Φ
  exact Adjunction.leftAdjointBraided_toMonoidal (extendRestrictScalarsAdj Φ)

/-- Base change of almost modules along `BasicSetup.ofAlgebra S W` is strong monoidal. -/
@[expose, instance_reducible]
noncomputable def instMonoidalExtendScalarsOfAlgebra (S : BasicSetup V) (W : Type u)
    [CommRing W] [_root_.Algebra V W] :
    (extendScalars (S.ofAlgebra W)).Monoidal :=
  extendScalarsMonoidal (S.isStrict_ofAlgebra W)

/-- Shriek scalar extension `Module.extendScalars Φ` preserves binary tensor products:
`(extendScalars Φ).obj (M ⊗ N) ≅ (extendScalars Φ).obj M ⊗ (extendScalars Φ).obj N`. -/
@[expose]
noncomputable def extendScalarsTensorIso (Φ : S.Hom S') (M N : Module S) :
    (extendScalars Φ).obj (M ⊗ N) ≅ (extendScalars Φ).obj M ⊗ (extendScalars Φ).obj N :=
  asIso (Functor.OplaxMonoidal.δ (extendScalars Φ) M N)

/-- The forward morphism of `Module.extendScalarsTensorIso Φ M N` is the oplax tensor comparison
`δ (extendScalars Φ) M N`. -/
@[simp]
theorem extendScalarsTensorIso_hom (Φ : S.Hom S') (M N : Module S) :
    (extendScalarsTensorIso Φ M N).hom = Functor.OplaxMonoidal.δ (extendScalars Φ) M N :=
  rfl

/-- Base change of almost modules along `BasicSetup.ofAlgebra S W` is braided strong monoidal. -/
noncomputable scoped instance instBraidedExtendScalarsOfAlgebra (S : BasicSetup V) (W : Type u)
    [CommRing W] [_root_.Algebra V W] :
    (extendScalars (S.ofAlgebra W)).Braided :=
  extendScalarsBraided (S.isStrict_ofAlgebra W)

end ScalarFunctors

end Module

namespace Algebra

section ScalarFunctors

variable {V V' : Type u} [CommRing V] [CommRing V'] {S : BasicSetup V} {S' : BasicSetup V'}

/-- Scalar restriction `Algebra S' ⥤ Algebra S` on almost algebras along any morphism of basic
setups `Φ : S.Hom S'`, induced by the lax braided functor `Module.restrictScalars Φ`. -/
@[expose]
noncomputable def restrictScalars (Φ : S.Hom S') : Algebra S' ⥤ Algebra S :=
  (Module.restrictScalars Φ).mapCommMon

/-- Definitional equality for `Algebra.restrictScalars Φ`. -/
theorem restrictScalars_def (Φ : S.Hom S') :
    restrictScalars Φ = (Module.restrictScalars Φ).mapCommMon :=
  rfl

/-- Underlying almost module of `(Algebra.restrictScalars Φ).obj B`. -/
@[simp]
theorem restrictScalars_obj_X (Φ : S.Hom S') (B : Algebra S') :
    ((restrictScalars Φ).obj B).X = (Module.restrictScalars Φ).obj B.X :=
  rfl

/-- Base-change functor `Algebra S ⥤ Algebra S'` on almost algebras along a strict morphism of
basic setups `Φ : S.Hom S'`, induced by the braided strong monoidal functor
`Module.extendScalars Φ`. -/
@[expose]
noncomputable def extendScalars {Φ : S.Hom S'} (hΦ : Φ.IsStrict) : Algebra S ⥤ Algebra S' :=
  let := Module.extendScalarsBraided hΦ
  (Module.extendScalars Φ).mapCommMon

/-- Underlying almost module of `(Algebra.extendScalars hΦ).obj A`. -/
@[simp]
theorem extendScalars_obj_X {Φ : S.Hom S'} (hΦ : Φ.IsStrict) (A : Algebra S) :
    ((extendScalars hΦ).obj A).X = (Module.extendScalars Φ).obj A.X :=
  rfl

/-- Along a strict morphism of basic setups `Φ : S.Hom S'`, base change `Algebra.extendScalars hΦ`
is left adjoint to scalar restriction `Algebra.restrictScalars Φ`. -/
noncomputable def extendRestrictScalarsAdj {Φ : S.Hom S'} (hΦ : Φ.IsStrict) :
    extendScalars hΦ ⊣ restrictScalars Φ :=
  let := Module.extendScalarsBraided hΦ
  have : @Adjunction.IsMonoidal _ _ _ _ _ _ _ _ (Module.extendRestrictScalarsAdj Φ)
      (Module.extendScalarsBraided hΦ).toMonoidal.toOplaxMonoidal
      (Module.restrictScalarsLaxBraided Φ).toLaxMonoidal := by
    rw [Module.extendScalarsBraided_toMonoidal, Module.extendScalarsMonoidal_toOplaxMonoidal,
      Module.restrictScalarsLaxBraided_toLaxMonoidal]
    exact Module.extendRestrictScalarsAdj_isMonoidal Φ
  (Module.extendRestrictScalarsAdj Φ).mapCommMon

/-- Base change of almost algebras `Algebra.extendScalars hΦ` preserves all colimits. -/
instance instPreservesColimitsExtendScalars {Φ : S.Hom S'} (hΦ : Φ.IsStrict) :
    PreservesColimits (extendScalars hΦ) :=
  (extendRestrictScalarsAdj hΦ).leftAdjoint_preservesColimits

/-- Base-change functor `Algebra S ⥤ Algebra (S.baseChange W)` along a commutative `V`-algebra
`W`. -/
@[expose]
noncomputable def baseChange (S : BasicSetup V) (W : Type u) [CommRing W] [_root_.Algebra V W] :
    Algebra S ⥤ Algebra (S.baseChange W) :=
  extendScalars (S.isStrict_ofAlgebra W)

/-- Definitional equality for `Algebra.baseChange S W`. -/
theorem baseChange_def (S : BasicSetup V) (W : Type u) [CommRing W] [_root_.Algebra V W] :
    baseChange S W = extendScalars (S.isStrict_ofAlgebra W) :=
  rfl

/-- Base change of almost algebras along `W` is left adjoint to scalar restriction along
`BasicSetup.ofAlgebra S W`. -/
noncomputable def baseChangeRestrictScalarsAdj (S : BasicSetup V) (W : Type u) [CommRing W]
    [_root_.Algebra V W] :
    baseChange S W ⊣ restrictScalars (S.ofAlgebra W) :=
  extendRestrictScalarsAdj (S.isStrict_ofAlgebra W)

end ScalarFunctors

end Algebra

end TauCeti.Almost
