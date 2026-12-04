module

public import Mathlib.CategoryTheory.ObjectProperty.Kernels
public import TauCeti.Algebra.AlgebraicGroup.FaithfullyFlatDescent
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Equalizer
public import TauCeti.Algebra.AlgebraicGroup.RootsOfUnity.Scheme
public import TauCeti.AlgebraicGeometry.AffineGroupScheme.Points
public import TauCeti.AlgebraicGeometry.GroupScheme.Kernel

/-!
# Finite Limits, Coordinate Hopf Colimits, and Faithfully Flat Descent for Affine Group Schemes

Over any commutative ring `S`, this module establishes the finite-limit completeness of the category
`TauCeti.AffineGroupSchemeCat S` of affine group schemes over `Spec S`, the dual finite-colimit
cocompleteness of `CommHopfAlgCat R`, and scheme-side faithfully flat Amitsur descent:

1. **Creation and preservation of finite limits**: internal group objects `Grp C` in any cartesian
   monoidal category with finite limits admit all finite limits, created and preserved by
   `Grp.forget C`. Identifying `TauCeti.affineGroupSchemeProperty S` with the inverse image of
   `(algSpec S).essImage` along `Grp.forget (Over (Spec S))` shows that `affineGroupSchemeProperty`
   is closed under all finite limits, contains `Grp.trivial (Over (Spec S))`, and is closed under
   kernels, with explicit underlying-scheme isomorphisms for products, pullbacks, equalizers, and
   kernels in `AffineGroupSchemeCat S`.
2. **Finite colimits in `CommHopfAlgCat R`**: transporting `HasFiniteLimits` across
   `TauCeti.commHopfAlgCatOpEquivAffineGroupSchemeCat` equips `CommHopfAlgCat R` with all finite
   colimits, complemented by explicit colimit witnesses identifying `CommHopfAlgCat.of R R` as
   initial and `K ⧸ equalizerHopfIdeal f g` as the coequalizer of `f, g : H ⟶ K`.
3. **Scheme-side faithfully flat Amitsur descent**: for any affine group scheme `G` over `Spec R`
   and any tower `R → A → B` of commutative rings, `schemeDescentSubgroup R G A B` cuts out the
   `B`-points equalizing `includeLeft, includeRight : B →ₐ[R] B ⊗[A] B`; when `B` is faithfully flat
   over `A`, `schemeFaithfullyFlatDescentMulEquiv R G A B` identifies `A`-points naturally and
   multiplicatively with `schemeDescentSubgroup R G A B`.
4. **Torsion kernels and `[Nontrivial]` witnesses**: over any commutative ring `R`, `μ_{n, R}` is
   isomorphic to `kernel (powEndGroupSchemeMap n)`, non-zero over any `[Nontrivial R]` for `n ≥ 2`
   and zero at `n = 1`, with `Nat.card = 2` on `μ_{2, ℚ}(Spec ℚ)` and positive/negative descent
   witnesses over `ℚ → ℚ × ℚ`.

## Main declarations

* `CategoryTheory.instHasFiniteLimitsGrp`, `CategoryTheory.instCreatesFiniteLimitsGrpForget`,
  `CategoryTheory.instPreservesFiniteLimitsGrpForget`.
* `TauCeti.instIsClosedUnderFiniteLimitsAffineGroupSchemeProperty`,
  `TauCeti.instContainsZeroAffineGroupSchemeProperty`,
  `TauCeti.instIsClosedUnderKernelsAffineGroupSchemeProperty`.
* `TauCeti.AffineGroupSchemeCat.trivialObj`, `TauCeti.AffineGroupSchemeCat.isZero_trivialObj`,
  `TauCeti.AffineGroupSchemeCat.prodSchemeIso`, `TauCeti.AffineGroupSchemeCat.pullbackSchemeIso`,
  `TauCeti.AffineGroupSchemeCat.equalizerSchemeIso`, `TauCeti.AffineGroupSchemeCat.kernelObjIso`,
  `TauCeti.AffineGroupSchemeCat.kernelSchemeIso`.
* `TauCeti.CommHopfAlgCat.instHasFiniteColimits`, `TauCeti.CommHopfAlgCat.isInitialBase`,
  `TauCeti.CommHopfAlgCat.equalizerCofork`, `TauCeti.CommHopfAlgCat.isColimitEqualizerCofork`.
* `AlgebraicGeometry.instIsOverSpecMapAlgebraMap`,
  `TauCeti.AffineGroupSchemeCat.schemeDescentSubgroup`,
  `TauCeti.AffineGroupSchemeCat.schemeFaithfullyFlatDescentMulEquiv`,
  `TauCeti.AffineGroupSchemeCat.schemeFaithfullyFlatDescentMulEquiv_naturality`.
* `TauCeti.AffineGroupSchemeCat.rootsOfUnityGroupSchemeIsoKernelPowEnd`,
  `TauCeti.AffineGroupSchemeCat.not_isZero_rootsOfUnityGroupScheme`,
  `TauCeti.AffineGroupSchemeCat.not_isZero_kernel_powEndGroupSchemeMap`,
  `TauCeti.AffineGroupSchemeCat.isZero_rootsOfUnityGroupScheme_one`,
  `TauCeti.AffineGroupSchemeCat.isZero_kernel_powEndGroupSchemeMap_one`,
  `TauCeti.AffineGroupSchemeCat.natCard_ratPoints_rootsOfUnityGroupScheme_two`,
  `TauCeti.AffineGroupSchemeCat.exists_ne_one_mem_schemeDescentSubgroup_ratProd`,
  `TauCeti.AffineGroupSchemeCat.exists_notMem_schemeDescentSubgroup_ratProd`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite WithConv
open scoped CategoryTheory.MonObj TensorProduct

universe u

namespace AlgebraicGeometry

/-- For any `R`-algebra tower `R → A → B`, `Spec.map (CommRingCat.ofHom (algebraMap A B))` is a
morphism of schemes over `Spec R`. -/
instance instIsOverSpecMapAlgebraMap {R A B : Type u} [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] [Algebra A B] [IsScalarTower R A B] :
    (Spec.map (CommRingCat.ofHom (algebraMap A B))).IsOver (Spec (CommRingCat.of R)) :=
  instIsOverMapOfHomSpecOf (IsScalarTower.toAlgHom R A B)

end AlgebraicGeometry

namespace CategoryTheory

/-- Internal group objects in any cartesian monoidal category with finite limits admit all finite
limits. -/
instance instHasFiniteLimitsGrp {C : Type*} [Category* C] [CartesianMonoidalCategory C]
    [HasFiniteLimits C] : HasFiniteLimits (Grp C) where
  out _ _ _ := inferInstance

/-- The forgetful functor `Grp.forget C : Grp C ⥤ C` creates all finite limits when `C` has finite
limits. -/
noncomputable instance instCreatesFiniteLimitsGrpForget {C : Type*} [Category* C]
    [CartesianMonoidalCategory C] [HasFiniteLimits C] : CreatesFiniteLimits (Grp.forget C) where
  createsFiniteLimits _ _ _ := inferInstance

/-- The forgetful functor `Grp.forget C : Grp C ⥤ C` preserves all finite limits when `C` has
finite limits. -/
instance instPreservesFiniteLimitsGrpForget {C : Type*} [Category* C]
    [CartesianMonoidalCategory C] [HasFiniteLimits C] : PreservesFiniteLimits (Grp.forget C) where
  preservesFiniteLimits _ _ _ :=
    preservesLimitOfShape_of_createsLimitsOfShape_and_hasLimitsOfShape _

end CategoryTheory

namespace TauCeti

/-! ### Closure of `affineGroupSchemeProperty` under finite limits, zero objects, and kernels -/

/-- Over `Spec S`, a group scheme satisfies `affineGroupSchemeProperty S` if and only if its
underlying relative scheme lies in the essential image of `algSpec S`. -/
theorem affineGroupSchemeProperty_eq_inverseImage (S : CommRingCat.{u}) :
    affineGroupSchemeProperty S =
      (algSpec S).essImage.inverseImage (Grp.forget (Over (Spec S))) := by
  ext G; rw [ObjectProperty.prop_inverseImage_iff, affineGroupSchemeProperty_iff, Grp.forget_obj,
    essImage_algSpec]

/-- The object property `affineGroupSchemeProperty S` on `Grp (Over (Spec S))` is closed under all
finite limits. -/
instance instIsClosedUnderFiniteLimitsAffineGroupSchemeProperty (S : CommRingCat.{u}) :
    (affineGroupSchemeProperty S).IsClosedUnderFiniteLimits where
  isClosedUnderLimitsOfShape J _ _ := by
    have : HasColimitsOfShape Jᵒᵖ (CommAlgCat.{u} S) := inferInstance
    have : HasLimitsOfShape J (CommAlgCat.{u} S)ᵒᵖ := hasLimitsOfShape_op_of_hasColimitsOfShape
    rw [affineGroupSchemeProperty_eq_inverseImage S]
    infer_instance

/-- The trivial group object `Grp.trivial (Over (Spec S))` over `Spec S` is an affine group
scheme. -/
theorem affineGroupSchemeProperty_trivial (S : CommRingCat.{u}) :
    affineGroupSchemeProperty S (Grp.trivial (Over (Spec S))) := by
  rw [affineGroupSchemeProperty_iff]; exact isAffine_Spec S

/-- The object property `affineGroupSchemeProperty S` contains the zero object of
`Grp (Over (Spec S))`. -/
instance instContainsZeroAffineGroupSchemeProperty (S : CommRingCat.{u}) :
    (affineGroupSchemeProperty S).ContainsZero where
  exists_zero := ⟨Grp.trivial (Over (Spec S)), Grp.isZero_trivial _,
    affineGroupSchemeProperty_trivial S⟩

/-- The object property `affineGroupSchemeProperty S` is closed under kernels in
`Grp (Over (Spec S))`. -/
instance instIsClosedUnderKernelsAffineGroupSchemeProperty (S : CommRingCat.{u}) :
    (affineGroupSchemeProperty S).IsClosedUnderKernels where
  kernels_le := by
    rintro _ ⟨f, k, hk, hf⟩
    exact (affineGroupSchemeProperty S).prop_of_isLimit hk (by rintro (_ | _); exacts [hf.1, hf.2])

/-- The pullback in `Grp (Over (Spec S))` of two morphisms between affine group schemes is an
affine group scheme. -/
theorem affineGroupSchemeProperty_pullback {S : CommRingCat.{u}} {G₁ G₂ G₃ : Grp (Over (Spec S))}
    (f : G₁ ⟶ G₃) (g : G₂ ⟶ G₃) (h₁ : affineGroupSchemeProperty S G₁)
    (h₂ : affineGroupSchemeProperty S G₂) (h₃ : affineGroupSchemeProperty S G₃) :
    affineGroupSchemeProperty S (pullback f g) := by
  rw [affineGroupSchemeProperty_iff] at h₁ h₂ h₃ ⊢
  let e : (Grp.forget (Over (Spec S)) ⋙ Over.forget (Spec S)).obj (pullback f g) ≅
      pullback f.hom.hom.left g.hom.hom.left :=
    PreservesPullback.iso (Grp.forget (Over (Spec S)) ⋙ Over.forget (Spec S)) f g
  exact (IsAffine.iff_of_isIso e.hom).mpr inferInstance

/-- The binary product in `Grp (Over (Spec S))` of two affine group schemes is an affine group
scheme. -/
theorem affineGroupSchemeProperty_prod {S : CommRingCat.{u}} {G₁ G₂ : Grp (Over (Spec S))}
    (h₁ : affineGroupSchemeProperty S G₁) (h₂ : affineGroupSchemeProperty S G₂) :
    affineGroupSchemeProperty S (G₁ ⨯ G₂) :=
  (affineGroupSchemeProperty S).prop_limit (pair G₁ G₂) (by rintro ⟨_ | _⟩; exacts [h₁, h₂])

/-- The equalizer in `Grp (Over (Spec S))` of two parallel morphisms between affine group schemes
is an affine group scheme. -/
theorem affineGroupSchemeProperty_equalizer {S : CommRingCat.{u}} {G₁ G₂ : Grp (Over (Spec S))}
    (f g : G₁ ⟶ G₂) (h₁ : affineGroupSchemeProperty S G₁) (h₂ : affineGroupSchemeProperty S G₂) :
    affineGroupSchemeProperty S (equalizer f g) :=
  (affineGroupSchemeProperty S).prop_limit (parallelPair f g) (by rintro (_ | _); exacts [h₁, h₂])

/-- The kernel in `Grp (Over (Spec S))` of a morphism between affine group schemes is an affine
group scheme. -/
theorem affineGroupSchemeProperty_kernel {S : CommRingCat.{u}} {G₁ G₂ : Grp (Over (Spec S))}
    (f : G₁ ⟶ G₂) (h₁ : affineGroupSchemeProperty S G₁) (h₂ : affineGroupSchemeProperty S G₂) :
    affineGroupSchemeProperty S (kernel f) :=
  (affineGroupSchemeProperty S).prop_kernel f h₁ h₂

namespace AffineGroupSchemeCat

/-! ### Finite limits and underlying-scheme presentations in `AffineGroupSchemeCat S` -/

/-- The full-subcategory inclusion `AffineGroupSchemeCat S ⥤ Grp (Over (Spec S))` creates limits
of any finite shape `J`. -/
noncomputable instance instCreatesLimitsOfShapeInclusion (S : CommRingCat.{u})
    (J : Type) [SmallCategory J] [FinCategory J] :
    CreatesLimitsOfShape J (affineGroupSchemeProperty S).ι := inferInstance

/-- The full-subcategory inclusion `AffineGroupSchemeCat S ⥤ Grp (Over (Spec S))` creates all
finite limits. -/
noncomputable instance instCreatesFiniteLimitsInclusion (S : CommRingCat.{u}) :
    CreatesFiniteLimits (affineGroupSchemeProperty S).ι where
  createsFiniteLimits _ _ _ := inferInstance

/-- The category `AffineGroupSchemeCat S` of affine group schemes over `Spec S` has all finite
limits. -/
instance instHasFiniteLimits (S : CommRingCat.{u}) : HasFiniteLimits (AffineGroupSchemeCat S) :=
  inferInstance

/-- The full-subcategory inclusion `AffineGroupSchemeCat S ⥤ Grp (Over (Spec S))` preserves all
finite limits. -/
instance instPreservesFiniteLimitsInclusion (S : CommRingCat.{u}) :
    PreservesFiniteLimits (affineGroupSchemeProperty S).ι := inferInstance

/-- The trivial affine group scheme `Spec S` over `Spec S`, bundled as an object of
`AffineGroupSchemeCat S`. -/
noncomputable def trivialObj (S : CommRingCat.{u}) : AffineGroupSchemeCat S :=
  ⟨Grp.trivial (Over (Spec S)), affineGroupSchemeProperty_trivial S⟩

/-- The underlying group object of `trivialObj S` in `Grp (Over (Spec S))` is `Grp.trivial`. -/
theorem trivialObj_def (S : CommRingCat.{u}) : (trivialObj S).obj = Grp.trivial (Over (Spec S)) :=
  rfl

@[simp, grind =]
theorem trivialObj_X_left (S : CommRingCat.{u}) : (trivialObj S).obj.X.left = Spec S := rfl

@[simp, grind =]
theorem trivialObj_X_hom (S : CommRingCat.{u}) : (trivialObj S).obj.X.hom = 𝟙 (Spec S) := rfl

/-- The trivial affine group scheme `trivialObj S` is a zero object in `AffineGroupSchemeCat S`. -/
theorem isZero_trivialObj (S : CommRingCat.{u}) : IsZero (trivialObj S) :=
  IsZero.of_full_of_faithful_of_isZero (affineGroupSchemeProperty S).ι (trivialObj S)
    (Grp.isZero_trivial _)

/-- The canonical scheme isomorphism identifying the underlying scheme of a pullback in
`AffineGroupSchemeCat S` with the fibre product of the underlying schemes. -/
noncomputable def pullbackSchemeIso {S : CommRingCat.{u}}
    {G₁ G₂ G₃ : AffineGroupSchemeCat S} (f : G₁ ⟶ G₃) (g : G₂ ⟶ G₃) :
    (pullback f g).obj.X.left ≅ pullback f.hom.hom.hom.left g.hom.hom.hom.left :=
  PreservesPullback.iso
    ((affineGroupSchemeProperty S).ι ⋙ Grp.forget (Over (Spec S)) ⋙ Over.forget (Spec S)) f g

@[reassoc (attr := simp), grind =]
theorem pullbackSchemeIso_hom_fst {S : CommRingCat.{u}}
    {G₁ G₂ G₃ : AffineGroupSchemeCat S} (f : G₁ ⟶ G₃) (g : G₂ ⟶ G₃) :
    (pullbackSchemeIso f g).hom ≫ pullback.fst f.hom.hom.hom.left g.hom.hom.hom.left =
      (pullback.fst f g).hom.hom.hom.left :=
  PreservesPullback.iso_hom_fst
    ((affineGroupSchemeProperty S).ι ⋙ Grp.forget (Over (Spec S)) ⋙ Over.forget (Spec S)) f g

@[reassoc (attr := simp), grind =]
theorem pullbackSchemeIso_hom_snd {S : CommRingCat.{u}}
    {G₁ G₂ G₃ : AffineGroupSchemeCat S} (f : G₁ ⟶ G₃) (g : G₂ ⟶ G₃) :
    (pullbackSchemeIso f g).hom ≫ pullback.snd f.hom.hom.hom.left g.hom.hom.hom.left =
      (pullback.snd f g).hom.hom.hom.left :=
  PreservesPullback.iso_hom_snd
    ((affineGroupSchemeProperty S).ι ⋙ Grp.forget (Over (Spec S)) ⋙ Over.forget (Spec S)) f g

/-- The canonical isomorphism in `Over (Spec S)` between the underlying relative scheme of a binary
product in `AffineGroupSchemeCat S` and the product of the underlying relative schemes. -/
noncomputable def prodOverIso {S : CommRingCat.{u}} (G₁ G₂ : AffineGroupSchemeCat S) :
    (G₁ ⨯ G₂).obj.X ≅ G₁.obj.X ⨯ G₂.obj.X :=
  PreservesLimitPair.iso ((affineGroupSchemeProperty S).ι ⋙ Grp.forget (Over (Spec S))) G₁ G₂

@[reassoc (attr := simp), grind =]
theorem prodOverIso_hom_fst {S : CommRingCat.{u}} (G₁ G₂ : AffineGroupSchemeCat S) :
    (prodOverIso G₁ G₂).hom ≫ Limits.prod.fst =
      (Limits.prod.fst : G₁ ⨯ G₂ ⟶ G₁).hom.hom.hom :=
  prodComparison_fst ((affineGroupSchemeProperty S).ι ⋙ Grp.forget (Over (Spec S))) G₁ G₂

@[reassoc (attr := simp), grind =]
theorem prodOverIso_hom_snd {S : CommRingCat.{u}} (G₁ G₂ : AffineGroupSchemeCat S) :
    (prodOverIso G₁ G₂).hom ≫ Limits.prod.snd =
      (Limits.prod.snd : G₁ ⨯ G₂ ⟶ G₂).hom.hom.hom :=
  prodComparison_snd ((affineGroupSchemeProperty S).ι ⋙ Grp.forget (Over (Spec S))) G₁ G₂

/-- The canonical scheme isomorphism identifying the underlying scheme of `G₁ ⨯ G₂` in
`AffineGroupSchemeCat S` with the fibre product `G₁ ×_{Spec S} G₂` over `Spec S`. -/
noncomputable def prodSchemeIso {S : CommRingCat.{u}} (G₁ G₂ : AffineGroupSchemeCat S) :
    (G₁ ⨯ G₂).obj.X.left ≅ pullback G₁.obj.X.hom G₂.obj.X.hom :=
  (Over.forget (Spec S)).mapIso (prodOverIso G₁ G₂) ≪≫ Over.prodLeftIsoPullback G₁.obj.X G₂.obj.X

@[reassoc (attr := simp), grind =]
theorem prodSchemeIso_hom_fst {S : CommRingCat.{u}} (G₁ G₂ : AffineGroupSchemeCat S) :
    (prodSchemeIso G₁ G₂).hom ≫ pullback.fst G₁.obj.X.hom G₂.obj.X.hom =
      (Limits.prod.fst : G₁ ⨯ G₂ ⟶ G₁).hom.hom.hom.left := by
  rw [prodSchemeIso, Iso.trans_hom, Category.assoc, Over.prodLeftIsoPullback_hom_fst]
  exact congrArg Over.Hom.left (prodOverIso_hom_fst G₁ G₂)

@[reassoc (attr := simp), grind =]
theorem prodSchemeIso_hom_snd {S : CommRingCat.{u}} (G₁ G₂ : AffineGroupSchemeCat S) :
    (prodSchemeIso G₁ G₂).hom ≫ pullback.snd G₁.obj.X.hom G₂.obj.X.hom =
      (Limits.prod.snd : G₁ ⨯ G₂ ⟶ G₂).hom.hom.hom.left := by
  rw [prodSchemeIso, Iso.trans_hom, Category.assoc, Over.prodLeftIsoPullback_hom_snd]
  exact congrArg Over.Hom.left (prodOverIso_hom_snd G₁ G₂)

/-- The canonical scheme isomorphism identifying the underlying scheme of an equalizer in
`AffineGroupSchemeCat S` with the scheme-theoretic equalizer of the underlying morphisms. -/
noncomputable def equalizerSchemeIso {S : CommRingCat.{u}}
    {G₁ G₂ : AffineGroupSchemeCat S} (f g : G₁ ⟶ G₂) :
    (equalizer f g).obj.X.left ≅ equalizer f.hom.hom.hom.left g.hom.hom.hom.left :=
  PreservesEqualizer.iso
    ((affineGroupSchemeProperty S).ι ⋙ Grp.forget (Over (Spec S)) ⋙ Over.forget (Spec S)) f g

@[reassoc (attr := simp), grind =]
theorem equalizerSchemeIso_hom_ι {S : CommRingCat.{u}} {G₁ G₂ : AffineGroupSchemeCat S}
    (f g : G₁ ⟶ G₂) :
    (equalizerSchemeIso f g).hom ≫ equalizer.ι f.hom.hom.hom.left g.hom.hom.hom.left =
      (equalizer.ι f g).hom.hom.hom.left :=
  equalizerComparison_comp_π f g
    ((affineGroupSchemeProperty S).ι ⋙ Grp.forget (Over (Spec S)) ⋙ Over.forget (Spec S))

/-- The canonical isomorphism in `Grp (Over (Spec S))` comparing the categorical kernel of a
morphism `f : G₁ ⟶ G₂` in `AffineGroupSchemeCat S` with the kernel of `f.hom` in
`Grp (Over (Spec S))`. -/
noncomputable def kernelObjIso {S : CommRingCat.{u}}
    {G₁ G₂ : AffineGroupSchemeCat S} (f : G₁ ⟶ G₂) :
    (kernel f).obj ≅ kernel f.hom :=
  PreservesKernel.iso (affineGroupSchemeProperty S).ι f

@[reassoc (attr := simp), grind =]
theorem kernelObjIso_hom_ι {S : CommRingCat.{u}} {G₁ G₂ : AffineGroupSchemeCat S} (f : G₁ ⟶ G₂) :
    (kernelObjIso f).hom ≫ kernel.ι f.hom = (kernel.ι f).hom := by
  rw [kernelObjIso, PreservesKernel.iso_hom]; exact kernelComparison_comp_ι f _

@[reassoc (attr := simp), grind =]
theorem kernelObjIso_inv_ι {S : CommRingCat.{u}} {G₁ G₂ : AffineGroupSchemeCat S} (f : G₁ ⟶ G₂) :
    (kernelObjIso f).inv ≫ (kernel.ι f).hom = kernel.ι f.hom :=
  PreservesKernel.iso_inv_ι (affineGroupSchemeProperty S).ι f

/-- On underlying schemes, the categorical kernel of `f : G₁ ⟶ G₂` in `AffineGroupSchemeCat S` is
the scheme-theoretic fibre of `f` over the identity section of `G₂`. -/
theorem isPullback_kernel_left {S : CommRingCat.{u}}
    {G₁ G₂ : AffineGroupSchemeCat S} (f : G₁ ⟶ G₂) :
    IsPullback (kernel.ι f).hom.hom.hom.left (kernel f).obj.X.hom
      f.hom.hom.hom.left η[G₂.obj.X].left := by
  refine (GroupScheme.isPullback_kernel_left f.hom).of_iso
    ((Grp.forget (Over (Spec S)) ⋙ Over.forget (Spec S)).mapIso (kernelObjIso f).symm)
    (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ (by simp) (by simp)
  · rw [Iso.refl_hom, Category.comp_id]
    exact (congrArg (fun k ↦ k.hom.hom.left) (kernelObjIso_inv_ι f)).symm
  · rw [Iso.refl_hom, Category.comp_id]
    exact ((kernelObjIso f).inv.hom.hom).w.symm

/-- The canonical scheme isomorphism identifying the underlying scheme of `kernel f` in
`AffineGroupSchemeCat S` with the fibre product of `f` along the identity section `η[G₂.obj.X]`. -/
noncomputable def kernelSchemeIso {S : CommRingCat.{u}}
    {G₁ G₂ : AffineGroupSchemeCat S} (f : G₁ ⟶ G₂) :
    (kernel f).obj.X.left ≅ pullback f.hom.hom.hom.left η[G₂.obj.X].left :=
  (isPullback_kernel_left f).isoPullback

@[reassoc (attr := simp), grind =]
theorem kernelSchemeIso_hom_fst {S : CommRingCat.{u}} {G₁ G₂ : AffineGroupSchemeCat S}
    (f : G₁ ⟶ G₂) : (kernelSchemeIso f).hom ≫ pullback.fst f.hom.hom.hom.left η[G₂.obj.X].left =
      (kernel.ι f).hom.hom.hom.left := (isPullback_kernel_left f).isoPullback_hom_fst

@[reassoc (attr := simp), grind =]
theorem kernelSchemeIso_hom_snd {S : CommRingCat.{u}} {G₁ G₂ : AffineGroupSchemeCat S}
    (f : G₁ ⟶ G₂) : (kernelSchemeIso f).hom ≫ pullback.snd f.hom.hom.hom.left η[G₂.obj.X].left =
      (kernel f).obj.X.hom := (isPullback_kernel_left f).isoPullback_hom_snd

end AffineGroupSchemeCat

namespace CommHopfAlgCat

/-! ### Finite colimits in `CommHopfAlgCat R` -/

/-- For any commutative ring `R : Type u`, the category `CommHopfAlgCat.{u} R` of commutative
`R`-Hopf algebras has all finite colimits (hence an initial object, binary and finite coproducts,
pushouts, and coequalizers), transported from `HasFiniteLimits (AffineGroupSchemeCat (.of R))`
along the contravariant Hopf-spectrum equivalence. -/
instance instHasFiniteColimits (R : Type u) [CommRing R] :
    HasFiniteColimits (_root_.CommHopfAlgCat.{u} R) := by
  rw [← hasFiniteLimits_opposite_iff]
  exact ⟨fun _ _ _ ↦ Adjunction.hasLimitsOfShape_of_equivalence
    (commHopfAlgCatOpEquivAffineGroupSchemeCat (CommRingCat.of R)).functor⟩

/-- The base ring `R`, viewed as a commutative `R`-Hopf algebra `CommHopfAlgCat.of R R`, is initial
in `CommHopfAlgCat R`: the unique morphism to `H` is `Bialgebra.unitBialgHom R H`. -/
noncomputable def isInitialBase (R : Type u) [CommRing R] :
    IsInitial (_root_.CommHopfAlgCat.of R R) :=
  IsInitial.ofUniqueHom
    (fun H ↦ _root_.CommHopfAlgCat.ofHom (Bialgebra.unitBialgHom R H))
    (fun _ m ↦ _root_.CommHopfAlgCat.hom_ext <| BialgHom.ext fun r ↦ by
      have hr : (r : _root_.CommHopfAlgCat.of R R) =
          algebraMap R (_root_.CommHopfAlgCat.of R R) r := by
        change r = algebraMap R R r; rw [Algebra.algebraMap_self, RingHom.id_apply]
      rw [hr]; exact m.hom.toAlgHom.commutes r)

/-- The canonical cofork in `CommHopfAlgCat R` presenting `quotient K (equalizerHopfIdeal f g)` as
coequalizing `f, g : H ⟶ K`. -/
noncomputable def equalizerCofork {R : Type u} [CommRing R]
    {H K : _root_.CommHopfAlgCat.{u} R} (f g : H ⟶ K) : Cofork f g :=
  Cofork.ofπ (_root_.CommHopfAlgCat.mkQuotient K (equalizerHopfIdeal f g))
    (comp_mkQuotient_equalizerHopfIdeal f g)

@[simp, grind =]
theorem equalizerCofork_pt {R : Type u} [CommRing R]
    {H K : _root_.CommHopfAlgCat.{u} R} (f g : H ⟶ K) :
    (equalizerCofork f g).pt = _root_.CommHopfAlgCat.quotient K (equalizerHopfIdeal f g) := rfl

@[simp, grind =]
theorem equalizerCofork_π {R : Type u} [CommRing R]
    {H K : _root_.CommHopfAlgCat.{u} R} (f g : H ⟶ K) :
    (equalizerCofork f g).π = _root_.CommHopfAlgCat.mkQuotient K (equalizerHopfIdeal f g) := rfl

/-- The quotient `quotient K (equalizerHopfIdeal f g)` by the equalizer Hopf ideal is a colimit
coequalizer cofork of `f, g : H ⟶ K` in `CommHopfAlgCat R`. -/
noncomputable def isColimitEqualizerCofork {R : Type u} [CommRing R]
    {H K : _root_.CommHopfAlgCat.{u} R} (f g : H ⟶ K) : IsColimit (equalizerCofork f g) :=
  Cofork.IsColimit.mk (equalizerCofork f g)
    (fun s ↦ liftEqualizer s.π s.condition)
    (fun s ↦ mkQuotient_comp_liftEqualizer s.π s.condition)
    (fun s m hm ↦ liftEqualizer_unique s.π s.condition m hm)

end CommHopfAlgCat

namespace AffineGroupSchemeCat

/-! ### Scheme-side faithfully flat Amitsur descent -/

section Descent

variable (R : Type u) [CommRing R] (G : AffineGroupSchemeCat (CommRingCat.of R))
variable (A B : Type u) [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
variable [Algebra A B] [IsScalarTower R A B]

/-- Base change of algebra-valued scheme points of `G` along an `R`-algebra homomorphism
`φ : C →ₐ[R] D`, bundled as a group homomorphism via `GroupScheme.algebraPointsFunctor`. -/
noncomputable def schemeBaseChangeHom {C D : Type u} [CommRing C] [CommRing D]
    [Algebra R C] [Algebra R D] (φ : C →ₐ[R] D) :
    ((Spec (CommRingCat.of C)).asOver (Spec (CommRingCat.of R)) ⟶ G.obj.X) →*
      ((Spec (CommRingCat.of D)).asOver (Spec (CommRingCat.of R)) ⟶ G.obj.X) where
  toFun p := (GroupScheme.algebraPointsFunctor R G.obj).map (CommAlgCat.ofHom φ) p
  map_one' := by rw [GroupScheme.algebraPointsFunctor_map_apply]; exact MonObj.comp_one _
  map_mul' p₁ p₂ := by
    rw [GroupScheme.algebraPointsFunctor_map_apply, GroupScheme.algebraPointsFunctor_map_apply,
      GroupScheme.algebraPointsFunctor_map_apply]
    exact MonObj.comp_mul _ p₁ p₂

@[simp, grind =]
theorem schemeBaseChangeHom_apply {C D : Type u} [CommRing C] [CommRing D]
    [Algebra R C] [Algebra R D] (φ : C →ₐ[R] D)
    (p : (Spec (CommRingCat.of C)).asOver (Spec (CommRingCat.of R)) ⟶ G.obj.X) :
    schemeBaseChangeHom R G φ p =
      (Spec.map (CommRingCat.ofHom φ.toRingHom)).asOver (Spec (CommRingCat.of R)) ≫ p := rfl

/-- The scheme-valued Amitsur descent subgroup of `B`-points of `G` along `A → B`: the equalizer
locus of the two base-change homomorphisms to `B ⊗[A] B` induced by `includeLeft` and
`includeRight`. -/
noncomputable def schemeDescentSubgroup :
    Subgroup ((Spec (CommRingCat.of B)).asOver (Spec (CommRingCat.of R)) ⟶ G.obj.X) :=
  MonoidHom.eqLocus
    (schemeBaseChangeHom R G
      ((Algebra.TensorProduct.includeLeft : B →ₐ[A] (B ⊗[A] B)).restrictScalars R))
    (schemeBaseChangeHom R G
      ((Algebra.TensorProduct.includeRight : B →ₐ[A] (B ⊗[A] B)).restrictScalars R))

/-- Explicit definition of `schemeDescentSubgroup` as the equalizer locus of the two Amitsur
base-change homomorphisms. -/
theorem schemeDescentSubgroup_def :
    schemeDescentSubgroup R G A B =
      MonoidHom.eqLocus
        (schemeBaseChangeHom R G
          ((Algebra.TensorProduct.includeLeft : B →ₐ[A] (B ⊗[A] B)).restrictScalars R))
        (schemeBaseChangeHom R G
          ((Algebra.TensorProduct.includeRight : B →ₐ[A] (B ⊗[A] B)).restrictScalars R)) := rfl

@[simp, grind =]
theorem mem_schemeDescentSubgroup_iff
    (p : (Spec (CommRingCat.of B)).asOver (Spec (CommRingCat.of R)) ⟶ G.obj.X) :
    p ∈ schemeDescentSubgroup R G A B ↔
      (Spec.map (CommRingCat.ofHom
          ((Algebra.TensorProduct.includeLeft :
            B →ₐ[A] (B ⊗[A] B)).restrictScalars R).toRingHom)).asOver
            (Spec (CommRingCat.of R)) ≫ p =
        (Spec.map (CommRingCat.ofHom
          ((Algebra.TensorProduct.includeRight :
            B →ₐ[A] (B ⊗[A] B)).restrictScalars R).toRingHom)).asOver
            (Spec (CommRingCat.of R)) ≫ p := Iff.rfl

/-- Multiplicative equivalence between `C`-valued scheme points of `G` and convolution `C`-points
of its coordinate Hopf algebra, exhibiting the component of
`algebraPointsFunctorIsoCoordinatePointsFunctor R G` at `CommAlgCat.of R C`. -/
noncomputable def coordinatePointsMulEquiv (C : Type u) [CommRing C] [Algebra R C] :
    ((Spec (CommRingCat.of C)).asOver (Spec (CommRingCat.of R)) ⟶ G.obj.X) ≃*
      WithConv (((commHopfAlgCatOpEquivAffineGroupSchemeCat
        (CommRingCat.of R)).inverse.obj G).unop →ₐ[R] C) where
  toFun := (algebraPointsFunctorIsoCoordinatePointsFunctor R G).hom.app (CommAlgCat.of R C)
  invFun := (algebraPointsFunctorIsoCoordinatePointsFunctor R G).inv.app (CommAlgCat.of R C)
  left_inv p := GrpCat.inv_hom_apply
    ((algebraPointsFunctorIsoCoordinatePointsFunctor R G).app (CommAlgCat.of R C)) p
  right_inv q := GrpCat.hom_inv_apply
    ((algebraPointsFunctorIsoCoordinatePointsFunctor R G).app (CommAlgCat.of R C)) q
  map_mul' p₁ p₂ := map_mul
    ((algebraPointsFunctorIsoCoordinatePointsFunctor R G).hom.app (CommAlgCat.of R C)).hom p₁ p₂

@[simp, grind =]
theorem coordinatePointsMulEquiv_apply {C : Type u} [CommRing C] [Algebra R C]
    (p : (Spec (CommRingCat.of C)).asOver (Spec (CommRingCat.of R)) ⟶ G.obj.X) :
    coordinatePointsMulEquiv R G C p =
      (algebraPointsFunctorIsoCoordinatePointsFunctor R G).hom.app (CommAlgCat.of R C) p := rfl

@[simp, grind =]
theorem coordinatePointsMulEquiv_symm_apply {C : Type u} [CommRing C] [Algebra R C]
    (q : WithConv (((commHopfAlgCatOpEquivAffineGroupSchemeCat
      (CommRingCat.of R)).inverse.obj G).unop →ₐ[R] C)) :
    (coordinatePointsMulEquiv R G C).symm q =
      (algebraPointsFunctorIsoCoordinatePointsFunctor R G).inv.app (CommAlgCat.of R C) q := rfl

/-- `coordinatePointsMulEquiv` intertwines `schemeBaseChangeHom` with `AlgHom.mapValue`. -/
theorem coordinatePointsMulEquiv_mapValue {C D : Type u} [CommRing C] [CommRing D]
    [Algebra R C] [Algebra R D] (φ : C →ₐ[R] D)
    (p : (Spec (CommRingCat.of C)).asOver (Spec (CommRingCat.of R)) ⟶ G.obj.X) :
    coordinatePointsMulEquiv R G D (schemeBaseChangeHom R G φ p) =
      AlgHom.mapValue φ (coordinatePointsMulEquiv R G C p) := by
  have h := ConcreteCategory.congr_hom
    ((algebraPointsFunctorIsoCoordinatePointsFunctor R G).hom.naturality (CommAlgCat.ofHom φ)) p
  have hL := GrpCat.comp_apply
    ((GroupScheme.algebraPointsFunctor R G.obj).map (CommAlgCat.ofHom φ))
    ((algebraPointsFunctorIsoCoordinatePointsFunctor R G).hom.app (CommAlgCat.of R D)) p
  have hR := GrpCat.comp_apply
    ((algebraPointsFunctorIsoCoordinatePointsFunctor R G).hom.app (CommAlgCat.of R C))
    ((HopfAlgebra.pointsFunctor (R := R)
      (H := ((commHopfAlgCatOpEquivAffineGroupSchemeCat
        (CommRingCat.of R)).inverse.obj G).unop)).map (CommAlgCat.ofHom φ)) p
  exact hL.symm.trans (h.trans hR)

/-- A `B`-valued scheme point of `G` belongs to `schemeDescentSubgroup` if and only if its
coordinate-algebra point belongs to `AlgHom.descentSubgroup`. -/
theorem mem_schemeDescentSubgroup_iff_coordinatePoints
    (p : (Spec (CommRingCat.of B)).asOver (Spec (CommRingCat.of R)) ⟶ G.obj.X) :
    p ∈ schemeDescentSubgroup R G A B ↔
      coordinatePointsMulEquiv R G B p ∈
        AlgHom.descentSubgroup (R := R)
          (H := ((commHopfAlgCatOpEquivAffineGroupSchemeCat
            (CommRingCat.of R)).inverse.obj G).unop) A B := by
  rw [mem_schemeDescentSubgroup_iff, ← schemeBaseChangeHom_apply, ← schemeBaseChangeHom_apply,
    ← (coordinatePointsMulEquiv R G (B ⊗[A] B)).injective.eq_iff,
    coordinatePointsMulEquiv_mapValue, coordinatePointsMulEquiv_mapValue]
  simp only [AlgHom.mem_descentSubgroup_iff_apply, AlgHom.mapValue_apply,
    WithConv.toConv_injective.eq_iff, DFunLike.ext_iff, AlgHom.comp_apply,
    AlgHom.coe_restrictScalars']

/-- Multiplicative equivalence identifying the scheme-side Amitsur descent subgroup
`schemeDescentSubgroup R G A B` with the coordinate-algebra `AlgHom.descentSubgroup`. -/
noncomputable def schemeDescentSubgroupMulEquiv :
    schemeDescentSubgroup R G A B ≃*
      AlgHom.descentSubgroup (R := R)
        (H := ((commHopfAlgCatOpEquivAffineGroupSchemeCat
          (CommRingCat.of R)).inverse.obj G).unop) A B where
  toFun p := ⟨coordinatePointsMulEquiv R G B p.1,
    (mem_schemeDescentSubgroup_iff_coordinatePoints R G A B p.1).mp p.2⟩
  invFun q := ⟨(coordinatePointsMulEquiv R G B).symm q.1, by
    rw [mem_schemeDescentSubgroup_iff_coordinatePoints, MulEquiv.apply_symm_apply]; exact q.2⟩
  left_inv p := Subtype.ext ((coordinatePointsMulEquiv R G B).symm_apply_apply p.1)
  right_inv q := Subtype.ext ((coordinatePointsMulEquiv R G B).apply_symm_apply q.1)
  map_mul' p₁ p₂ := Subtype.ext (map_mul (coordinatePointsMulEquiv R G B) p₁.1 p₂.1)

@[simp, grind =]
theorem coe_schemeDescentSubgroupMulEquiv_apply (p : schemeDescentSubgroup R G A B) :
    (schemeDescentSubgroupMulEquiv R G A B p :
      WithConv (((commHopfAlgCatOpEquivAffineGroupSchemeCat
        (CommRingCat.of R)).inverse.obj G).unop →ₐ[R] B)) =
      coordinatePointsMulEquiv R G B p.1 := rfl

@[simp, grind =]
theorem coe_schemeDescentSubgroupMulEquiv_symm_apply
    (q : AlgHom.descentSubgroup (R := R)
      (H := ((commHopfAlgCatOpEquivAffineGroupSchemeCat
        (CommRingCat.of R)).inverse.obj G).unop) A B) :
    ((schemeDescentSubgroupMulEquiv R G A B).symm q :
      (Spec (CommRingCat.of B)).asOver (Spec (CommRingCat.of R)) ⟶ G.obj.X) =
      (coordinatePointsMulEquiv R G B).symm q.1 := rfl

/-- **Scheme-side faithfully flat Amitsur descent.** For any affine group scheme `G` over `Spec R`
and any faithfully flat extension `A → B` of commutative `R`-algebras, base change along
`Spec B ⟶ Spec A` identifies the group of `A`-points of `G` with the Amitsur equalizer subgroup
`schemeDescentSubgroup R G A B` of `B`-points agreeing on `Spec (B ⊗[A] B)`. -/
noncomputable def schemeFaithfullyFlatDescentMulEquiv [Module.FaithfullyFlat A B] :
    ((Spec (CommRingCat.of A)).asOver (Spec (CommRingCat.of R)) ⟶ G.obj.X) ≃*
      schemeDescentSubgroup R G A B :=
  ((coordinatePointsMulEquiv R G A).trans
    (AlgHom.faithfullyFlatDescentMulEquiv (R := R)
      (H := ((commHopfAlgCatOpEquivAffineGroupSchemeCat
        (CommRingCat.of R)).inverse.obj G).unop) A B)).trans
    (schemeDescentSubgroupMulEquiv R G A B).symm

/-- Forward characterization of `schemeFaithfullyFlatDescentMulEquiv`: an `A`-point maps to its
base change along `Spec B ⟶ Spec A`. -/
@[simp, grind =]
theorem coe_schemeFaithfullyFlatDescentMulEquiv_apply [Module.FaithfullyFlat A B]
    (p : (Spec (CommRingCat.of A)).asOver (Spec (CommRingCat.of R)) ⟶ G.obj.X) :
    (schemeFaithfullyFlatDescentMulEquiv R G A B p :
      (Spec (CommRingCat.of B)).asOver (Spec (CommRingCat.of R)) ⟶ G.obj.X) =
      (Spec.map (CommRingCat.ofHom (algebraMap A B))).asOver (Spec (CommRingCat.of R)) ≫ p := by
  apply (coordinatePointsMulEquiv R G B).injective
  rw [← coe_schemeDescentSubgroupMulEquiv_apply, schemeFaithfullyFlatDescentMulEquiv,
    MulEquiv.trans_apply, MulEquiv.trans_apply, MulEquiv.apply_symm_apply,
    AlgHom.faithfullyFlatDescentMulEquiv_apply, ← coordinatePointsMulEquiv_mapValue,
    schemeBaseChangeHom_apply]
  rfl

/-- Inverse characterization of `schemeFaithfullyFlatDescentMulEquiv`: descending a compatible
`B`-point to `Spec A` and pulling back along `Spec B ⟶ Spec A` recovers the original `B`-point. -/
@[simp, grind =]
theorem baseChange_schemeFaithfullyFlatDescentMulEquiv_symm_apply [Module.FaithfullyFlat A B]
    (p : schemeDescentSubgroup R G A B) :
    (Spec.map (CommRingCat.ofHom (algebraMap A B))).asOver (Spec (CommRingCat.of R)) ≫
      (schemeFaithfullyFlatDescentMulEquiv R G A B).symm p = p.1 := by
  rw [← coe_schemeFaithfullyFlatDescentMulEquiv_apply]
  exact congrArg Subtype.val ((schemeFaithfullyFlatDescentMulEquiv R G A B).apply_symm_apply p)

/-- Pushforward of the Amitsur descent subgroup along a morphism `f : G₁ ⟶ G₂` of affine group
schemes over `Spec R`. -/
noncomputable def mapSchemeDescentSubgroup
    {G₁ G₂ : AffineGroupSchemeCat (CommRingCat.of R)} (f : G₁ ⟶ G₂) :
    schemeDescentSubgroup R G₁ A B →* schemeDescentSubgroup R G₂ A B where
  toFun p := ⟨p.1 ≫ f.hom.hom.hom, by
    rw [mem_schemeDescentSubgroup_iff, ← Category.assoc, ← Category.assoc,
      (mem_schemeDescentSubgroup_iff R G₁ A B p.1).mp p.2]⟩
  map_one' := Subtype.ext (MonObj.one_comp f.hom.hom.hom)
  map_mul' p₁ p₂ := Subtype.ext (MonObj.mul_comp p₁.1 p₂.1 f.hom.hom.hom)

@[simp, grind =]
theorem coe_mapSchemeDescentSubgroup_apply
    {G₁ G₂ : AffineGroupSchemeCat (CommRingCat.of R)} (f : G₁ ⟶ G₂)
    (p : schemeDescentSubgroup R G₁ A B) :
    (mapSchemeDescentSubgroup R A B f p :
      (Spec (CommRingCat.of B)).asOver (Spec (CommRingCat.of R)) ⟶ G₂.obj.X) =
      p.1 ≫ f.hom.hom.hom := rfl

/-- Naturality of `schemeFaithfullyFlatDescentMulEquiv` with respect to morphisms `f : G₁ ⟶ G₂` in
`AffineGroupSchemeCat (.of R)`. -/
theorem schemeFaithfullyFlatDescentMulEquiv_naturality [Module.FaithfullyFlat A B]
    {G₁ G₂ : AffineGroupSchemeCat (CommRingCat.of R)} (f : G₁ ⟶ G₂)
    (p : (Spec (CommRingCat.of A)).asOver (Spec (CommRingCat.of R)) ⟶ G₁.obj.X) :
    schemeFaithfullyFlatDescentMulEquiv R G₂ A B (p ≫ f.hom.hom.hom) =
      mapSchemeDescentSubgroup R A B f (schemeFaithfullyFlatDescentMulEquiv R G₁ A B p) :=
  Subtype.ext <| by rw [coe_schemeFaithfullyFlatDescentMulEquiv_apply,
    coe_mapSchemeDescentSubgroup_apply, coe_schemeFaithfullyFlatDescentMulEquiv_apply,
    Category.assoc]

end Descent

/-! ### Torsion kernels `μ_{n, R}` and non-vacuity / non-tautology witnesses -/

section Witnesses

/-- Two morphisms out of an affine group scheme over `Spec R` agree whenever they agree on all
`A`-valued scheme points. -/
theorem groupScheme_hom_ext_of_isAffine {R : Type u} [CommRing R]
    {G₁ G₂ : Grp (Over (Spec (CommRingCat.of R)))} [IsAffine G₁.X.left] {f g : G₁ ⟶ G₂}
    (h : ∀ (A : Type u) [CommRing A] [Algebra R A]
      (p : (Spec (CommRingCat.of A)).asOver (Spec (CommRingCat.of R)) ⟶ G₁.X),
      p ≫ f.hom.hom = p ≫ g.hom.hom) :
    f = g := by
  have hmem : (algSpec (CommRingCat.of R)).essImage G₁.X := by rwa [essImage_algSpec]
  obtain ⟨A, ⟨e⟩⟩ := hmem
  exact Grp.hom_ext _ _ ((cancel_epi e.hom).mp (h A.unop e.hom))

/-- A morphism between affine group schemes over `Spec R` whose induced map on `A`-valued scheme
points is bijective for every commutative `R`-algebra `A` is an isomorphism in
`Grp (Over (Spec (.of R)))`. -/
theorem isIso_of_bijective_algebraPoints {R : Type u} [CommRing R]
    {G₁ G₂ : Grp (Over (Spec (CommRingCat.of R)))} [IsAffine G₁.X.left] [IsAffine G₂.X.left]
    (f : G₁ ⟶ G₂)
    (hf : ∀ (A : Type u) [CommRing A] [Algebra R A],
      Function.Bijective
        (fun p : (Spec (CommRingCat.of A)).asOver (Spec (CommRingCat.of R)) ⟶ G₁.X ↦
          p ≫ f.hom.hom)) :
    IsIso f := by
  have hmem₂ : (algSpec (CommRingCat.of R)).essImage G₂.X := by rwa [essImage_algSpec]
  obtain ⟨A₂, ⟨e₂⟩⟩ := hmem₂
  let e₂hom : (Spec (CommRingCat.of A₂.unop)).asOver (Spec (CommRingCat.of R)) ⟶ G₂.X := e₂.hom
  let e₂inv : G₂.X ⟶ (Spec (CommRingCat.of A₂.unop)).asOver (Spec (CommRingCat.of R)) := e₂.inv
  obtain ⟨q, hq⟩ := (hf A₂.unop).2 e₂hom
  have hq' : q ≫ f.hom.hom = e₂hom := hq
  let g₀ : G₂.X ⟶ G₁.X := e₂inv ≫ q
  have hg₀f : g₀ ≫ f.hom.hom = 𝟙 G₂.X := by
    change (e₂inv ≫ q) ≫ f.hom.hom = 𝟙 G₂.X; rw [Category.assoc, hq']; exact e₂.inv_hom_id
  have hfg₀ : f.hom.hom ≫ g₀ = 𝟙 G₁.X := by
    have hmem₁ : (algSpec (CommRingCat.of R)).essImage G₁.X := by rwa [essImage_algSpec]
    obtain ⟨A₁, ⟨e₁⟩⟩ := hmem₁
    let e₁hom : (Spec (CommRingCat.of A₁.unop)).asOver (Spec (CommRingCat.of R)) ⟶ G₁.X := e₁.hom
    apply (cancel_epi e₁.hom).mp
    exact (hf A₁.unop).1 (by
      change (e₁hom ≫ f.hom.hom ≫ g₀) ≫ f.hom.hom = (e₁hom ≫ 𝟙 G₁.X) ≫ f.hom.hom
      rw [Category.assoc, Category.assoc, hg₀f, Category.comp_id, Category.comp_id])
  let eG : G₁ ≅ G₂ := Grp.mkIso ⟨f.hom.hom, g₀, hfg₀, hg₀f⟩
    (IsMonHom.one_hom f.hom.hom) (IsMonHom.mul_hom f.hom.hom)
  rw [show f = eG.hom from Grp.hom_ext _ _ rfl]; infer_instance

/-- Composing the closed inclusion `μ_{n, R} ↪ 𝔾_{m, R}` with the `n`-th power endomorphism `[n]`
on `𝔾_{m, R}` gives the zero morphism in `Grp (Over (Spec (.of R)))`. -/
theorem inclusionGroupSchemeMap_comp_powEndGroupSchemeMap (R : Type u) [CommRing R] (n : ℕ) :
    RootsOfUnityGroup.inclusionGroupSchemeMap R n ≫
      DiagonalizableGroup.powEndGroupSchemeMap (R := R) (n : ℤ) = 0 := by
  apply groupScheme_hom_ext_of_isAffine
  intro A _ _ p
  change p ≫ (RootsOfUnityGroup.inclusionGroupSchemeMap R n).hom.hom ≫
      (DiagonalizableGroup.powEndGroupSchemeMap (R := R) (n : ℤ)).hom.hom =
    p ≫ (0 : RootsOfUnityGroup.groupScheme R n ⟶
      DiagonalizableGroup.multiplicativeGroupScheme R).hom.hom
  rw [← Category.assoc]
  have hzero : (0 : RootsOfUnityGroup.groupScheme R n ⟶
      DiagonalizableGroup.multiplicativeGroupScheme R).hom.hom = 1 := rfl
  rw [hzero, MonObj.comp_one]
  apply (DiagonalizableGroup.multiplicativeGroupSchemePointsMulEquiv (R := R) (A := A)).injective
  rw [DiagonalizableGroup.multiplicativeGroupSchemePointsMulEquiv_powEndGroupSchemeMap,
    RootsOfUnityGroup.multiplicativeGroupSchemePointsMulEquiv_inclusionGroupSchemeMap,
    map_one, zpow_natCast]
  exact (mem_rootsOfUnity n _).mp
    (SetLike.coe_mem (RootsOfUnityGroup.schemePointsMulEquiv (R := R) (A := A) n p))

/-- The canonical lift of `inclusionGroupSchemeMap R n` into the categorical kernel of `[n]` on
`𝔾_{m, R}` is an isomorphism of group schemes over `Spec R`. -/
theorem isIso_lift_inclusionGroupSchemeMap (R : Type u) [CommRing R] (n : ℕ) :
    IsIso (kernel.lift (DiagonalizableGroup.powEndGroupSchemeMap (R := R) (n : ℤ))
      (RootsOfUnityGroup.inclusionGroupSchemeMap R n)
      (inclusionGroupSchemeMap_comp_powEndGroupSchemeMap R n)) := by
  let powMap := DiagonalizableGroup.powEndGroupSchemeMap (R := R) (n : ℤ)
  let incMap := RootsOfUnityGroup.inclusionGroupSchemeMap R n
  let liftMap := kernel.lift powMap incMap (inclusionGroupSchemeMap_comp_powEndGroupSchemeMap R n)
  have : IsAffine (kernel powMap).X.left :=
    (IsAffine.iff_of_isIso (GroupScheme.isPullback_kernel_left powMap).isoPullback.hom).mpr
      inferInstance
  have hι : liftMap.hom.hom ≫ (kernel.ι powMap).hom.hom = incMap.hom.hom :=
    congrArg (fun k : RootsOfUnityGroup.groupScheme R n ⟶
      DiagonalizableGroup.multiplicativeGroupScheme R ↦ k.hom.hom)
      (kernel.lift_ι powMap incMap (inclusionGroupSchemeMap_comp_powEndGroupSchemeMap R n))
  apply isIso_of_bijective_algebraPoints
  intro A _ _
  refine ⟨fun p₁ p₂ hp ↦ ?_, fun q ↦ ?_⟩
  · have hp_eq : p₁ ≫ liftMap.hom.hom = p₂ ≫ liftMap.hom.hom := hp
    have hp' : p₁ ≫ incMap.hom.hom = p₂ ≫ incMap.hom.hom := by
      rw [← hι, ← Category.assoc, hp_eq, Category.assoc]
    apply (RootsOfUnityGroup.schemePointsMulEquiv (R := R) (A := A) n).injective
    apply Subtype.ext
    have h1 := congrArg (DiagonalizableGroup.multiplicativeGroupSchemePointsMulEquiv
      (R := R) (A := A)) hp'
    rwa [RootsOfUnityGroup.multiplicativeGroupSchemePointsMulEquiv_inclusionGroupSchemeMap,
      RootsOfUnityGroup.multiplicativeGroupSchemePointsMulEquiv_inclusionGroupSchemeMap] at h1
  · let u := DiagonalizableGroup.multiplicativeGroupSchemePointsMulEquiv (R := R) (A := A)
      (q ≫ (kernel.ι powMap).hom.hom)
    have hu : u ^ n = 1 := by
      have hk : (q ≫ (kernel.ι powMap).hom.hom) ≫ powMap.hom.hom = 1 := by
        rw [Category.assoc, GroupScheme.kernel_ι_comp_hom, MonObj.comp_one]
      have hk' := congrArg
        (DiagonalizableGroup.multiplicativeGroupSchemePointsMulEquiv (R := R) (A := A)) hk
      rwa [DiagonalizableGroup.multiplicativeGroupSchemePointsMulEquiv_powEndGroupSchemeMap,
        map_one, zpow_natCast] at hk'
    refine ⟨(RootsOfUnityGroup.schemePointsMulEquiv (R := R) (A := A) n).symm
      ⟨u, (mem_rootsOfUnity n u).mpr hu⟩, GroupScheme.kernel_hom_ext ?_⟩
    rw [Category.assoc, hι]
    apply (DiagonalizableGroup.multiplicativeGroupSchemePointsMulEquiv (R := R) (A := A)).injective
    rw [RootsOfUnityGroup.multiplicativeGroupSchemePointsMulEquiv_inclusionGroupSchemeMap,
      MulEquiv.apply_symm_apply]

/-- Over any commutative ring `R` and any `n : ℕ`, the roots-of-unity group scheme `μ_{n, R}` is
canonically isomorphic in `Grp (Over (Spec (.of R)))` to the categorical kernel of `[n]` on
`𝔾_{m, R}`. -/
noncomputable def rootsOfUnityGroupSchemeIsoKernelPowEnd (R : Type u) [CommRing R] (n : ℕ) :
    RootsOfUnityGroup.groupScheme R n ≅
      kernel (DiagonalizableGroup.powEndGroupSchemeMap (R := R) (n : ℤ)) :=
  @asIso _ _ _ _
    (kernel.lift (DiagonalizableGroup.powEndGroupSchemeMap (R := R) (n : ℤ))
      (RootsOfUnityGroup.inclusionGroupSchemeMap R n)
      (inclusionGroupSchemeMap_comp_powEndGroupSchemeMap R n))
    (isIso_lift_inclusionGroupSchemeMap R n)

@[reassoc (attr := simp), grind =]
theorem rootsOfUnityGroupSchemeIsoKernelPowEnd_hom_ι (R : Type u) [CommRing R] (n : ℕ) :
    (rootsOfUnityGroupSchemeIsoKernelPowEnd R n).hom ≫
      kernel.ι (DiagonalizableGroup.powEndGroupSchemeMap (R := R) (n : ℤ)) =
      RootsOfUnityGroup.inclusionGroupSchemeMap R n := by
  dsimp [rootsOfUnityGroupSchemeIsoKernelPowEnd]; exact kernel.lift_ι _ _ _

/-- Over any nontrivial commutative ring `R` and any `n ≥ 2`, the roots-of-unity group scheme
`μ_{n, R}` is not a zero object in `Grp (Over (Spec (.of R)))`. -/
theorem not_isZero_rootsOfUnityGroupScheme (R : Type u) [CommRing R] [Nontrivial R]
    {n : ℕ} (hn : 2 ≤ n) :
    ¬ IsZero (RootsOfUnityGroup.groupScheme R n) := by
  intro hzero
  have hid_hom : 𝟙 (RootsOfUnityGroup.groupScheme R n) =
      (0 : RootsOfUnityGroup.groupScheme R n ⟶ RootsOfUnityGroup.groupScheme R n) :=
    hzero.eq_of_src _ _
  have hid : (𝟙 (RootsOfUnityGroup.groupScheme R n).X :
      (RootsOfUnityGroup.groupScheme R n).X ⟶ (RootsOfUnityGroup.groupScheme R n).X) = 1 :=
    congrArg (fun k : RootsOfUnityGroup.groupScheme R n ⟶
      RootsOfUnityGroup.groupScheme R n ↦ k.hom.hom) hid_hom
  let A := MonoidAlgebra R (RootsOfUnityGroup.characterGroup.{u} n)
  let p : (Spec (CommRingCat.of A)).asOver (Spec (CommRingCat.of R)) ⟶
      (RootsOfUnityGroup.groupScheme R n).X :=
    (DiagonalizableGroup.groupSchemePointsMulEquiv (R := R) (A := A)
      (RootsOfUnityGroup.characterGroup.{u} n)).symm (WithConv.toConv (AlgHom.id R A))
  have hp1 : p = 1 := by
    rw [← Category.comp_id p, hid, MonObj.comp_one]
  have hzeta := congrArg (fun q ↦
    ((RootsOfUnityGroup.schemePointsMulEquiv (R := R) (A := A) n q : Aˣ) : A)) hp1
  rw [RootsOfUnityGroup.schemePointsMulEquiv_apply_coe, MulEquiv.apply_symm_apply,
    map_one] at hzeta
  change (AlgHom.id R A) (MonoidAlgebra.single (ULift.up (RootsOfUnityGroup.generator n)) 1) =
    (1 : A) at hzeta
  rw [AlgHom.id_apply, MonoidAlgebra.one_def] at hzeta
  have hne : ULift.up (RootsOfUnityGroup.generator n) ≠
      (1 : RootsOfUnityGroup.characterGroup.{u} n) := by
    intro heq
    have : Fact (1 < n) := ⟨hn⟩
    exact one_ne_zero (Multiplicative.ofAdd.injective (ULift.up.inj heq) : (1 : ZMod n) = 0)
  exact hne ((MonoidAlgebra.single_left_inj (one_ne_zero : (1 : R) ≠ 0)).mp hzeta)

/-- Over any nontrivial commutative ring `R` and any `n ≥ 2`, the categorical kernel of `[n]` on
`𝔾_{m, R}` is not a zero object in `Grp (Over (Spec (.of R)))`. -/
theorem not_isZero_kernel_powEndGroupSchemeMap (R : Type u) [CommRing R] [Nontrivial R]
    {n : ℕ} (hn : 2 ≤ n) :
    ¬ IsZero (kernel (DiagonalizableGroup.powEndGroupSchemeMap (R := R) (n : ℤ))) :=
  fun hzero ↦ not_isZero_rootsOfUnityGroupScheme R hn
    (hzero.of_iso (rootsOfUnityGroupSchemeIsoKernelPowEnd R n))

/-- Over any commutative ring `R`, `μ_{1, R}` is a zero object (the trivial group scheme `Spec R`)
in `Grp (Over (Spec (.of R)))`. -/
theorem isZero_rootsOfUnityGroupScheme_one (R : Type u) [CommRing R] :
    IsZero (RootsOfUnityGroup.groupScheme R 1) := by
  let G := RootsOfUnityGroup.groupScheme R 1
  have : IsAffine (Grp.trivial (Over (Spec (CommRingCat.of R)))).X.left := isAffine_Spec _
  let f : G ⟶ Grp.trivial (Over (Spec (CommRingCat.of R))) := 0
  have : IsIso f := by
    apply isIso_of_bijective_algebraPoints
    intro A _ _
    have : Subsingleton ((Spec (CommRingCat.of A)).asOver (Spec (CommRingCat.of R)) ⟶ G.X) := by
      refine (RootsOfUnityGroup.schemePointsMulEquiv (R := R) (A := A) 1).toEquiv
        |>.subsingleton_congr.mpr ⟨fun x y ↦ Subtype.ext ?_⟩
      have hx := (mem_rootsOfUnity 1 x.1).mp x.2
      have hy := (mem_rootsOfUnity 1 y.1).mp y.2
      rw [pow_one] at hx hy
      exact hx.trans hy.symm
    have : Subsingleton ((Spec (CommRingCat.of A)).asOver (Spec (CommRingCat.of R)) ⟶
        (Grp.trivial (Over (Spec (CommRingCat.of R)))).X) :=
      ⟨fun x y ↦ CartesianMonoidalCategory.toUnit_unique x y⟩
    exact ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun _ ↦ ⟨1, Subsingleton.elim _ _⟩⟩
  exact (Grp.isZero_trivial _).of_iso (asIso f)

/-- Over any commutative ring `R`, the categorical kernel of `[1]` on `𝔾_{m, R}` is a zero object
(the trivial group scheme `Spec R`) in `Grp (Over (Spec (.of R)))`. -/
theorem isZero_kernel_powEndGroupSchemeMap_one (R : Type u) [CommRing R] :
    IsZero (kernel (DiagonalizableGroup.powEndGroupSchemeMap (R := R) 1)) := by
  simpa using (isZero_rootsOfUnityGroupScheme_one R).of_iso
    (rootsOfUnityGroupSchemeIsoKernelPowEnd R 1).symm

/-- Over `ℚ`, the group of `ℚ`-points of `μ_{2, ℚ}` has order `2` (`{1, -1}`). -/
theorem natCard_ratPoints_rootsOfUnityGroupScheme_two :
    Nat.card ((Spec (CommRingCat.of ℚ)).asOver (Spec (CommRingCat.of ℚ)) ⟶
      (RootsOfUnityGroup.groupScheme ℚ 2).X) = 2 := by
  rw [Nat.card_congr (RootsOfUnityGroup.schemePointsMulEquiv (R := ℚ) (A := ℚ) 2).toEquiv]
  let e : Bool ≃ rootsOfUnity 2 ℚ :=
    { toFun := fun b ↦ if b then 1 else ⟨-1, by rw [mem_rootsOfUnity]; ext; norm_num⟩
      invFun := fun ζ ↦ decide (((ζ : ℚˣ) : ℚ) = 1)
      left_inv := by rintro (_ | _) <;> norm_num
      right_inv := by
        intro ζ
        have hsq : (((ζ : ℚˣ) : ℚ)) ^ 2 = 1 := by
          simpa using congrArg (fun u : ℚˣ ↦ (u : ℚ)) ((mem_rootsOfUnity 2 ζ.1).mp ζ.2)
        rcases sq_eq_one_iff.mp hsq with h1 | hneg
        · simp only [h1, decide_true, ↓reduceIte]; ext; exact h1.symm
        · have hne : (((ζ : ℚˣ) : ℚ)) ≠ 1 := by linarith
          simp only [hne, decide_false, Bool.false_eq_true, ↓reduceIte]; ext; exact hneg.symm }
  rw [← Nat.card_congr e]
  simp

/-- Non-vacuity witness for roots of unity: over `ℚ`, the group of `ℚ`-points of
`RootsOfUnityGroup.groupScheme ℚ 2` (`μ_{2, ℚ}`) is `Nontrivial` (`1 ≠ -1`). -/
theorem nontrivial_ratPoints_rootsOfUnityGroupScheme_two :
    Nontrivial ((Spec (CommRingCat.of ℚ)).asOver (Spec (CommRingCat.of ℚ)) ⟶
      (RootsOfUnityGroup.groupScheme ℚ 2).X) :=
  (RootsOfUnityGroup.schemePointsMulEquiv (R := ℚ) (A := ℚ) 2).toEquiv.nontrivial_congr.mpr
    ⟨1, ⟨-1, by rw [mem_rootsOfUnity]; ext; norm_num⟩, fun h ↦ by
      have hval : (1 : ℚ) = -1 := congrArg (fun x : rootsOfUnity 2 ℚ ↦ ((x : ℚˣ) : ℚ)) h
      norm_num at hval⟩

/-- Contrasting boundary witness: for `n = 1`, the group of `ℚ`-points of
`RootsOfUnityGroup.groupScheme ℚ 1` (`μ_{1, ℚ}`) is a `Subsingleton`. -/
theorem subsingleton_ratPoints_rootsOfUnityGroupScheme_one :
    Subsingleton ((Spec (CommRingCat.of ℚ)).asOver (Spec (CommRingCat.of ℚ)) ⟶
      (RootsOfUnityGroup.groupScheme ℚ 1).X) :=
  (RootsOfUnityGroup.schemePointsMulEquiv (R := ℚ) (A := ℚ) 1).toEquiv.subsingleton_congr.mpr
    ⟨fun x y ↦ Subtype.ext <| by
      have hx := (mem_rootsOfUnity 1 x.1).mp x.2; have hy := (mem_rootsOfUnity 1 y.1).mp y.2
      rw [pow_one] at hx hy; exact hx.trans hy.symm⟩

/-- The multiplicative group scheme `𝔾_{m, R}` bundled as an object of `AffineGroupSchemeCat`. -/
noncomputable abbrev multiplicativeDiagonalizableObj (R : Type u) [CommRing R] :
    AffineGroupSchemeCat (CommRingCat.of R) :=
  ⟨DiagonalizableGroup.multiplicativeGroupScheme R, by
    rw [affineGroupSchemeProperty_iff, DiagonalizableGroup.groupScheme_X_left]
    exact isAffine_Spec _⟩

/-- Non-vacuity witness for categorical kernels in `AffineGroupSchemeCat`: over `ℚ`, the `ℚ`-points
of the categorical kernel of the squaring endomorphism on `𝔾_{m, ℚ}` form a `Nontrivial` group. -/
theorem nontrivial_ratPoints_kernel_sq_multiplicativeGroupScheme :
    Nontrivial ((Spec (CommRingCat.of ℚ)).asOver (Spec (CommRingCat.of ℚ)) ⟶
      (kernel (ObjectProperty.homMk
        (DiagonalizableGroup.powEndGroupSchemeMap (R := ℚ) 2) :
        multiplicativeDiagonalizableObj ℚ ⟶ multiplicativeDiagonalizableObj ℚ)).obj.X) := by
  let f : multiplicativeDiagonalizableObj ℚ ⟶ multiplicativeDiagonalizableObj ℚ :=
    ObjectProperty.homMk (DiagonalizableGroup.powEndGroupSchemeMap (R := ℚ) 2)
  let Z := (Spec (CommRingCat.of ℚ)).asOver (Spec (CommRingCat.of ℚ))
  let eIso := (yonedaGrp.mapIso (kernelObjIso f ≪≫
    (rootsOfUnityGroupSchemeIsoKernelPowEnd ℚ 2).symm)).app (op Z)
  exact (Equiv.mk eIso.hom eIso.inv (GrpCat.inv_hom_apply eIso)
    (GrpCat.hom_inv_apply eIso)).nontrivial_congr.mpr
    nontrivial_ratPoints_rootsOfUnityGroupScheme_two

/-- Positive `[Nontrivial]` descent witness over the faithfully flat rank-2 extension `ℚ → ℚ × ℚ`:
the image of `-1 ∈ ℚˣ` under `schemeFaithfullyFlatDescentMulEquiv` is a non-identity `(ℚ × ℚ)`-point
lying in `schemeDescentSubgroup`. -/
theorem exists_ne_one_mem_schemeDescentSubgroup_ratProd :
    ∃ p : (Spec (CommRingCat.of (ℚ × ℚ))).asOver (Spec (CommRingCat.of ℚ)) ⟶
        (multiplicativeDiagonalizableObj ℚ).obj.X,
      p ≠ 1 ∧ p ∈ schemeDescentSubgroup ℚ (multiplicativeDiagonalizableObj ℚ) ℚ (ℚ × ℚ) := by
  let pA : (Spec (CommRingCat.of ℚ)).asOver (Spec (CommRingCat.of ℚ)) ⟶
      (multiplicativeDiagonalizableObj ℚ).obj.X :=
    (DiagonalizableGroup.multiplicativeGroupSchemePointsMulEquiv (R := ℚ) (A := ℚ)).symm (-1 : ℚˣ)
  have hpA : pA ≠ 1 := fun h ↦ by
    have hu := congrArg
      (DiagonalizableGroup.multiplicativeGroupSchemePointsMulEquiv (R := ℚ) (A := ℚ)) h
    rw [MulEquiv.apply_symm_apply, MulEquiv.map_one] at hu
    have hrat : (-1 : ℚ) = 1 := congrArg (fun u : ℚˣ ↦ (u : ℚ)) hu; norm_num at hrat
  let pDesc := schemeFaithfullyFlatDescentMulEquiv ℚ (multiplicativeDiagonalizableObj ℚ) ℚ
    (ℚ × ℚ) pA
  refine ⟨pDesc.1, fun h1 ↦ hpA ((schemeFaithfullyFlatDescentMulEquiv ℚ
    (multiplicativeDiagonalizableObj ℚ) ℚ (ℚ × ℚ)).injective
    (by rw [MulEquiv.map_one]; exact Subtype.ext h1)), pDesc.2⟩

/-- Negative `[Nontrivial]` non-tautology witness over `ℚ → ℚ × ℚ`: the `(ℚ × ℚ)`-point of
`𝔾_{m, ℚ}` corresponding to the non-diagonal unit `(2, 1) ∈ (ℚ × ℚ)ˣ` does not belong to
`schemeDescentSubgroup`. -/
theorem exists_notMem_schemeDescentSubgroup_ratProd :
    ∃ p : (Spec (CommRingCat.of (ℚ × ℚ))).asOver (Spec (CommRingCat.of ℚ)) ⟶
        (multiplicativeDiagonalizableObj ℚ).obj.X,
      p ∉ schemeDescentSubgroup ℚ (multiplicativeDiagonalizableObj ℚ) ℚ (ℚ × ℚ) := by
  let u : (ℚ × ℚ)ˣ := ⟨(2, 1), (1 / 2, 1), by ext <;> norm_num, by ext <;> norm_num⟩
  let p : (Spec (CommRingCat.of (ℚ × ℚ))).asOver (Spec (CommRingCat.of ℚ)) ⟶
      (multiplicativeDiagonalizableObj ℚ).obj.X :=
    (DiagonalizableGroup.multiplicativeGroupSchemePointsMulEquiv (R := ℚ) (A := ℚ × ℚ)).symm u
  refine ⟨p, fun hp ↦ ?_⟩
  rw [mem_schemeDescentSubgroup_iff] at hp
  let ψ : ((ℚ × ℚ) ⊗[ℚ] (ℚ × ℚ)) →ₐ[ℚ] ℚ :=
    (Algebra.TensorProduct.lid ℚ ℚ).toAlgHom.comp
      (Algebra.TensorProduct.map (AlgHom.fst ℚ ℚ ℚ) (AlgHom.snd ℚ ℚ ℚ))
  have hcomp (φ : (ℚ × ℚ) →ₐ[ℚ] ((ℚ × ℚ) ⊗[ℚ] (ℚ × ℚ))) :
      (Spec.map (CommRingCat.ofHom ψ.toRingHom)).asOver (Spec (CommRingCat.of ℚ)) ≫
        ((Spec.map (CommRingCat.ofHom φ.toRingHom)).asOver (Spec (CommRingCat.of ℚ)) ≫ p) =
        (Spec.map (CommRingCat.ofHom (ψ.comp φ).toRingHom)).asOver
          (Spec (CommRingCat.of ℚ)) ≫ p := by
    rw [← Category.assoc]; congr 1; apply Over.OverMorphism.ext
    erw [Over.comp_left]; simp only [OverClass.asOverHom_left]; erw [← Spec.map_comp]; rfl
  have hEq := congrArg
    (fun q ↦ DiagonalizableGroup.multiplicativeGroupSchemePointsMulEquiv (R := ℚ) (A := ℚ)
      ((Spec.map (CommRingCat.ofHom ψ.toRingHom)).asOver (Spec (CommRingCat.of ℚ)) ≫ q)) hp
  rw [hcomp, hcomp, DiagonalizableGroup.multiplicativeGroupSchemePointsMulEquiv_mapValue,
    DiagonalizableGroup.multiplicativeGroupSchemePointsMulEquiv_mapValue,
    MulEquiv.apply_symm_apply] at hEq
  have h1 := congrArg (fun x : ℚˣ ↦ (x : ℚ)) hEq
  simp [ψ, u] at h1

end Witnesses

end AffineGroupSchemeCat

end TauCeti
