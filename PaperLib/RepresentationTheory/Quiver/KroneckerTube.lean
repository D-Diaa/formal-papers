module

public import PaperLib.RepresentationTheory.Quiver.EuclideanTame
public import PaperLib.RepresentationTheory.Quiver.KroneckerDefect
public import TauCeti.RepresentationTheory.Quiver.Kronecker.Basic

import PaperLib.RepresentationTheory.Quiver.StandardResolution
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
import Mathlib.Algebra.Homology.DerivedCategory.Ext.MapBijective
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Dual.Lemmas
import TauCeti.CategoryTheory.Exact.Functor
import TauCeti.RepresentationTheory.Quiver.Kronecker.EulerForm
import TauCeti.RepresentationTheory.Quiver.Kronecker.Line
import TauCeti.RepresentationTheory.Quiver.Representation.Projective.Classification

/-!
# The Homogeneous Regular Tube at Infinity over the Kronecker Quiver

Constructs and studies the canonical homogeneous regular tube `kroneckerTube k` inside
finite-dimensional modules over the Kronecker path algebra `pathAlgebra k (Kronecker (Fin 2))` over
an arbitrary field `k`, under standard Lean axioms:

1. **The tube subcategory (`kroneckerTube`, `kroneckerTube_iff`)**: finite-dimensional left
   modules `M` on which arrow `1` acts bijectively and `(arrow 0) ∘ (arrow 1)⁻¹` is nilpotent.
2. **Exact abelian closure (`kroneckerTube_containsZero` ..
   `kroneckerTube_isStableUnderRetracts`)**:
   `kroneckerTube k` contains zero and is closed under isomorphisms, kernels, cokernels,
   finite products, extensions, and retracts.
3. **Defect and regularity (`kroneckerTube_defect_eq_zero`, `kroneckerTube_le_regularClass`)**:
   every module in `kroneckerTube k` has defect `0` and lies in `regularClass k (pathAlgebra k Q)`.
4. **Equivalence with `TubeCat k 1` and regular simple (`kroneckerTubeEquivTubeCat`,
   `kroneckerTubeSimple`)**: explicit category equivalence `(kroneckerTube k).FullSubcategory ≌
   TubeCat k 1` sending the simple `tubeIndec k 1 0 0` to `kroneckerTubeSimple k`, together with
   its `1`-dimensional endomorphism algebra and `τ`/`τ⁻¹`-invariance.

## Main declarations

* `RepresentationTheory.Quiver.kroneckerTube`, `RepresentationTheory.Quiver.kroneckerTube_iff`,
  `RepresentationTheory.Quiver.kroneckerTube_bijective_arrow1`,
  `RepresentationTheory.Quiver.kroneckerTube_isNilpotent`.
* `RepresentationTheory.Quiver.kroneckerTube_containsZero`,
  `RepresentationTheory.Quiver.kroneckerTube_isClosedUnderIsomorphisms`,
  `RepresentationTheory.Quiver.kroneckerTube_isClosedUnderKernels`,
  `RepresentationTheory.Quiver.kroneckerTube_isClosedUnderCokernels`,
  `RepresentationTheory.Quiver.kroneckerTube_isClosedUnderFiniteProducts`,
  `RepresentationTheory.Quiver.kroneckerTube_isClosedUnderExtensions`,
  `RepresentationTheory.Quiver.kroneckerTube_isStableUnderRetracts`.
* `RepresentationTheory.Quiver.kroneckerTube_defect_eq_zero`,
  `RepresentationTheory.Quiver.kroneckerTube_le_regularClass`.
* `RepresentationTheory.Quiver.kroneckerTubeEquivTubeCat`,
  `RepresentationTheory.Quiver.kroneckerTubeSimple`,
  `RepresentationTheory.Quiver.kroneckerTubeSimple_def`,
  `RepresentationTheory.Quiver.kroneckerTubeSimple_mem`,
  `RepresentationTheory.Quiver.kroneckerTubeSimple_dim`,
  `RepresentationTheory.Quiver.kroneckerTubeSimple_indec`,
  `RepresentationTheory.Quiver.finrank_hom_kroneckerTubeSimple`,
  `RepresentationTheory.Quiver.kroneckerTubeSimple_nonempty_iso_tau`,
  `RepresentationTheory.Quiver.kroneckerTubeSimple_nonempty_iso_tauInv`.

## Source correspondence

* C. M. Ringel, *Tame Algebras and Integral Quadratic Forms*, Lecture Notes in Math. **1099**,
  Springer (1984), §3.6.
* D. Simson and A. Skowroński, *Elements of the Representation Theory of Associative Algebras*,
  Vol. 2: *Tubes and Concealed Algebras of Euclidean Type*, LMS Student Texts **71**,
  Cambridge Univ. Press (2007), Ch. XI (§XI.4).
-/

public section

namespace RepresentationTheory.Quiver

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian TauCeti TauCeti.Quiver
open TauCeti.QuiverRep PaperLib
open PaperLib.CategoryTheory.ObjectProperty
  (le_addClosure addClosure_iff biproduct_mem_addClosure)
open Function (iterate_succ_apply iterate_succ_apply' iterate_add_apply iterate_zero_apply)
open scoped BigOperators ZeroObject ModuleCat

universe u

section KroneckerTubeDef

local instance instFinDimFullSubObjKrTube {k : Type u} [Field k]
    (M : (ModuleCat.finDimProp k (pathAlgebra k (Kronecker (Fin 2)))).FullSubcategory) :
    FiniteDimensional k M.obj :=
  (ModuleCat.finDimProp_iff k (pathAlgebra k (Kronecker (Fin 2))) _).mp M.2

local instance instClosedUnderFiniteProductsFinDimKrTube (k : Type u) [Field k] :
    (ModuleCat.finDimProp k (pathAlgebra k (Kronecker (Fin 2)))).IsClosedUnderFiniteProducts :=
  .mk'

local instance instIsKrullSchmidtFinDimPropKrTube {k : Type u} [Field k] :
    TauCeti.IsKrullSchmidt
      (ModuleCat.finDimProp k (pathAlgebra k (Kronecker (Fin 2)))).FullSubcategory := by
  let Λ := pathAlgebra k (Kronecker (Fin 2))
  refine (ModuleCat.finDimProp k Λ).isKrullSchmidt_fullSubcategory_of_exists_iso_biproduct
    fun X hX ↦ ?_
  have : FiniteDimensional k X := (ModuleCat.finDimProp_iff k Λ X).mp hX
  have : IsArtinian Λ X := isArtinian_of_tower k inferInstance
  obtain ⟨n, P, hP, ⟨e⟩⟩ := TauCeti.exists_indecomposable_iso_biproduct X
  refine ⟨n, P, fun i ↦ (TauCeti.indecomposable_iff_isLocalRing_end (P i) ?_).mp (hP i), ⟨e⟩⟩
  have : FiniteDimensional k (P i) := (ModuleCat.finDimProp_iff k Λ (P i)).mp
    ((ModuleCat.finDimProp k Λ).prop_of_retract
      ⟨biproduct.ι P i ≫ e.inv, e.hom ≫ biproduct.π P i, by simp⟩ hX)
  exact isFiniteLength_iff_isNoetherian_isArtinian.mpr
    ⟨isNoetherian_of_tower k inferInstance, isArtinian_of_tower k inferInstance⟩

private abbrev krQ : Type := Kronecker (Fin 2)
private abbrev srcP : Paths krQ := (Paths.of krQ).obj Kronecker.src
private abbrev tgtP : Paths krQ := (Paths.of krQ).obj Kronecker.tgt
private abbrev krAlg (k : Type u) [Field k] : Type u := pathAlgebra k krQ
private abbrev krFM (k : Type u) [Field k] : Type (u + 1) :=
  (ModuleCat.finDimProp k (krAlg k)).FullSubcategory

private noncomputable abbrev fmHom {k : Type u} [Field k] {M N : krFM k} (f : M.obj ⟶ N.obj) :
    M ⟶ N :=
  (ModuleCat.finDimProp k (krAlg k)).homMk f

private lemma fm_ext {k : Type u} [Field k] {M N : krFM k} {f g : M ⟶ N} (h : f.hom = g.hom) :
    f = g :=
  (ModuleCat.finDimProp k (krAlg k)).hom_ext h

private lemma finMod_isZero_iff {k : Type u} [Field k] (M : krFM k) :
    IsZero M ↔ IsZero M.obj :=
  (IsZero.iff_id_eq_zero M).trans
    ⟨fun h ↦ (IsZero.iff_id_eq_zero M.obj).mpr (congrArg (·.hom) h),
     fun h ↦ fm_ext ((IsZero.iff_id_eq_zero M.obj).mp h)⟩

private lemma finMod_indec_iff {k : Type u} [Field k] (M : krFM k) :
    Indecomposable M ↔ Indecomposable M.obj := by
  simp only [indecomposable_iff_idempotent_eq_zero_or_id, finMod_isZero_iff]
  exact and_congr_right fun _ ↦ ⟨fun h e he ↦
    (h (fmHom e) (fm_ext he)).imp
      (congrArg InducedCategory.Hom.hom) (congrArg InducedCategory.Hom.hom),
    fun h e he ↦ (h e.hom (congrArg (·.hom) he)).imp fm_ext fm_ext⟩

private lemma eval_quiverRepFunctor_obj {k : Type u} [Field k] (M : ModuleCat.{u} (krAlg k))
    (v : krQ) :
    ((quiverRepFunctor k krQ).obj M).obj ((Paths.of krQ).obj v) =
      ModuleCat.of k (vertexComponent (Q := krQ) k M v) := by
  rw [quiverRepFunctor_obj]
  exact quiverRepOfModule_obj k krQ M v

private lemma eval_quiverRepFunctor_map {k : Type u} [Field k] {M N : ModuleCat.{u} (krAlg k)}
    (f : M ⟶ N) (v : krQ) :
    ((quiverRepFunctor k krQ).map f).app ((Paths.of krQ).obj v) =
      ModuleCat.ofHom (vertexComponentMap (Q := krQ) k f.hom v) := by
  rw [quiverRepFunctor_map]
  exact quiverRepHomOfModule_app k krQ f.hom v

private lemma krRep_hom_ext {k : Type u} [Field k] {ρ σ : QuiverRep.{u, 0, 0, u} k krQ}
    {e e' : ρ ⟶ σ} (hsrc : e.app srcP = e'.app srcP) (htgt : e.app tgtP = e'.app tgtP) :
    e = e' := kroneckerRep_hom_ext hsrc htgt

private lemma krRepHom_src {k : Type u} [Field k] {M N M' N' : ModuleCat.{u} k}
    {f : Fin 2 → (M ⟶ N)} {f' : Fin 2 → (M' ⟶ N')} (g : M ⟶ M') (h : N ⟶ N')
    (w : ∀ a, f a ≫ h = g ≫ f' a) : (kroneckerRepHom g h w).app srcP = g :=
  kroneckerRepHom_app_src g h w

private lemma krRepHom_tgt {k : Type u} [Field k] {M N M' N' : ModuleCat.{u} k}
    {f : Fin 2 → (M ⟶ N)} {f' : Fin 2 → (M' ⟶ N')} (g : M ⟶ M') (h : N ⟶ N')
    (w : ∀ a, f a ≫ h = g ≫ f' a) : (kroneckerRepHom g h w).app tgtP = h :=
  kroneckerRepHom_app_tgt g h w

private lemma krIso_hom_src {k : Type u} [Field k] {ρ σ : QuiverRep.{u, 0, 0, u} k krQ}
    (g : ρ.obj srcP ≅ σ.obj srcP) (h : ρ.obj tgtP ≅ σ.obj tgtP)
    (w : ∀ a, ρ.map (Kronecker.arrowPath a) ≫ h.hom = g.hom ≫ σ.map (Kronecker.arrowPath a)) :
    (kroneckerIso g h w).hom.app srcP = g.hom := kroneckerIso_hom_app_src g h w

private lemma krIso_hom_tgt {k : Type u} [Field k] {ρ σ : QuiverRep.{u, 0, 0, u} k krQ}
    (g : ρ.obj srcP ≅ σ.obj srcP) (h : ρ.obj tgtP ≅ σ.obj tgtP)
    (w : ∀ a, ρ.map (Kronecker.arrowPath a) ≫ h.hom = g.hom ≫ σ.map (Kronecker.arrowPath a)) :
    (kroneckerIso g h w).hom.app tgtP = h.hom := kroneckerIso_hom_app_tgt g h w

private lemma fullSub_shortExact_map {C : Type*} [Category* C] [Abelian C]
    (P : ObjectProperty C) [P.ContainsZero] [P.IsClosedUnderKernels] [P.IsClosedUnderCokernels]
    {S : ShortComplex P.FullSubcategory} (hS : S.ShortExact) :
    (S.map P.ι).ShortExact :=
  have := hS.mono_f
  have := hS.epi_g
  have := P.preservesKernels_ι
  have := P.preservesMonomorphisms_ι_of_isNormalEpiCategory
  have := P.preservesEpimorphisms_ι_of_isNormalMonoCategory
  .mk' (ShortComplex.exact_of_f_is_kernel _ (KernelFork.mapIsLimit (.ofι S.f S.zero)
    hS.fIsKernel P.ι)) (P.ι.map_mono S.f) (P.ι.map_epi S.g)

private lemma fullSub_shortExact_of_map {C : Type*} [Category* C] [Abelian C]
    (P : ObjectProperty C) [P.ContainsZero] [P.IsClosedUnderKernels] [P.IsClosedUnderCokernels]
    [P.IsClosedUnderFiniteProducts] {S : ShortComplex P.FullSubcategory}
    (hS : (S.map P.ι).ShortExact) : S.ShortExact :=
  (ExactStructure.abelian_conflation S).mp
    ((TauCeti.ExactStructure.reflectsConflations_abelian_of_faithful P.ι).reflects_conflation
      ((ExactStructure.abelian_conflation (S.map P.ι)).mpr hS))

private noncomputable abbrev krArrow₀ {k : Type u} [Field k] (M : ModuleCat.{u} (krAlg k)) :
    vertexComponent (Q := krQ) k M Kronecker.src →ₗ[k]
      vertexComponent (Q := krQ) k M Kronecker.tgt :=
  pathMap (Q := krQ) k M (Kronecker.arrowPath (A := Fin 2) 0)

private noncomputable abbrev krArrow₁ {k : Type u} [Field k] (M : ModuleCat.{u} (krAlg k)) :
    vertexComponent (Q := krQ) k M Kronecker.src →ₗ[k]
      vertexComponent (Q := krQ) k M Kronecker.tgt :=
  pathMap (Q := krQ) k M (Kronecker.arrowPath (A := Fin 2) 1)

private lemma krArrow₀_naturality {k : Type u} [Field k] {M N : ModuleCat.{u} (krAlg k)}
    (f : M ⟶ N) :
    (vertexComponentMap (Q := krQ) k f.hom Kronecker.tgt).comp (krArrow₀ M) =
      (krArrow₀ N).comp (vertexComponentMap (Q := krQ) k f.hom Kronecker.src) :=
  vertexComponentMap_comp_pathMap (Q := krQ) k f.hom (Kronecker.arrowPath (A := Fin 2) 0)

private lemma krArrow₁_naturality {k : Type u} [Field k] {M N : ModuleCat.{u} (krAlg k)}
    (f : M ⟶ N) :
    (vertexComponentMap (Q := krQ) k f.hom Kronecker.tgt).comp (krArrow₁ M) =
      (krArrow₁ N).comp (vertexComponentMap (Q := krQ) k f.hom Kronecker.src) :=
  vertexComponentMap_comp_pathMap (Q := krQ) k f.hom (Kronecker.arrowPath (A := Fin 2) 1)

private lemma krArrow₀_naturality_apply {k : Type u} [Field k] {M N : ModuleCat.{u} (krAlg k)}
    (f : M ⟶ N) (x : vertexComponent (Q := krQ) k M Kronecker.src) :
    vertexComponentMap (Q := krQ) k f.hom Kronecker.tgt (krArrow₀ M x) =
      krArrow₀ N (vertexComponentMap (Q := krQ) k f.hom Kronecker.src x) :=
  LinearMap.congr_fun (krArrow₀_naturality f) x

private lemma krArrow₁_naturality_apply {k : Type u} [Field k] {M N : ModuleCat.{u} (krAlg k)}
    (f : M ⟶ N) (x : vertexComponent (Q := krQ) k M Kronecker.src) :
    vertexComponentMap (Q := krQ) k f.hom Kronecker.tgt (krArrow₁ M x) =
      krArrow₁ N (vertexComponentMap (Q := krQ) k f.hom Kronecker.src x) :=
  LinearMap.congr_fun (krArrow₁_naturality f) x

private noncomputable def krShift {k : Type u} [Field k] {M : ModuleCat.{u} (krAlg k)}
    (h1 : Function.Bijective (krArrow₁ M)) :
    vertexComponent (Q := krQ) k M Kronecker.tgt →ₗ[k]
      vertexComponent (Q := krQ) k M Kronecker.tgt :=
  (krArrow₀ M).comp (LinearEquiv.ofBijective _ h1).symm.toLinearMap

private lemma krShift_pow_eq_zero_of_mem {k : Type u} [Field k]
    {M : ModuleCat.{u} (krAlg k)} {h1 : Function.Bijective (krArrow₁ M)} {m : ℕ}
    (hm : ((pathMap k M (Kronecker.arrowPath (0 : Fin 2))).comp
      (LinearEquiv.ofBijective _ h1).symm.toLinearMap) ^ m = 0) :
    (krShift h1) ^ m = 0 := hm

private lemma krShift_comp_krArrow₁ {k : Type u} [Field k] {M : ModuleCat.{u} (krAlg k)}
    (h1 : Function.Bijective (krArrow₁ M)) :
    (krShift h1).comp (krArrow₁ M) = krArrow₀ M :=
  LinearMap.ext fun x ↦ by simp [krShift]

private lemma krShift_naturality {k : Type u} [Field k] {M N : ModuleCat.{u} (krAlg k)}
    (hM : Function.Bijective (krArrow₁ M)) (hN : Function.Bijective (krArrow₁ N)) (f : M ⟶ N) :
    (vertexComponentMap (Q := krQ) k f.hom Kronecker.tgt).comp (krShift hM) =
      (krShift hN).comp (vertexComponentMap (Q := krQ) k f.hom Kronecker.tgt) :=
  LinearMap.ext fun y ↦ by
    obtain ⟨x, rfl⟩ := hM.2 y
    have h0 := krArrow₀_naturality_apply f x
    have h1 := krArrow₁_naturality_apply f x
    have hsM := LinearMap.congr_fun (krShift_comp_krArrow₁ hM) x
    have hsN := LinearMap.congr_fun (krShift_comp_krArrow₁ hN)
      (vertexComponentMap (Q := krQ) k f.hom Kronecker.src x)
    simp only [LinearMap.comp_apply] at hsM hsN ⊢
    rw [hsM, h0, h1, hsN]

private lemma krShift_naturality_apply {k : Type u} [Field k] {M N : ModuleCat.{u} (krAlg k)}
    (hM : Function.Bijective (krArrow₁ M)) (hN : Function.Bijective (krArrow₁ N)) (f : M ⟶ N)
    (y : vertexComponent (Q := krQ) k M Kronecker.tgt) :
    vertexComponentMap (Q := krQ) k f.hom Kronecker.tgt (krShift hM y) =
      krShift hN (vertexComponentMap (Q := krQ) k f.hom Kronecker.tgt y) :=
  LinearMap.congr_fun (krShift_naturality hM hN f) y

private lemma krShift_pow_naturality_apply {k : Type u} [Field k] {M N : ModuleCat.{u} (krAlg k)}
    (hM : Function.Bijective (krArrow₁ M)) (hN : Function.Bijective (krArrow₁ N)) (f : M ⟶ N)
    (n : ℕ) (x : vertexComponent (Q := krQ) k M Kronecker.tgt) :
    vertexComponentMap (Q := krQ) k f.hom Kronecker.tgt ((krShift hM ^ n) x) =
      (krShift hN ^ n) (vertexComponentMap (Q := krQ) k f.hom Kronecker.tgt x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', pow_succ', Module.End.mul_eq_comp, Module.End.mul_eq_comp,
      LinearMap.comp_apply, LinearMap.comp_apply, krShift_naturality_apply hM hN f, ih]

/-- The homogeneous regular tube at `∞` in finite-dimensional left
`pathAlgebra k (Kronecker (Fin 2))`-modules: modules on which arrow `1` acts bijectively and
`(arrow 0) ∘ (arrow 1)⁻¹` is nilpotent. -/
def kroneckerTube (k : Type u) [Field k] :
    ObjectProperty
      ((ModuleCat.finDimProp k (pathAlgebra k (Kronecker (Fin 2)))).FullSubcategory) :=
  fun M ↦ ∃ (h1 : Function.Bijective (pathMap k M.obj (Kronecker.arrowPath (1 : Fin 2)))),
    IsNilpotent ((pathMap k M.obj (Kronecker.arrowPath (0 : Fin 2))).comp
      (LinearEquiv.ofBijective _ h1).symm.toLinearMap)

/-- Membership characterization for `kroneckerTube`. -/
@[simp, grind =] theorem kroneckerTube_iff {k : Type u} [Field k]
    (M : (ModuleCat.finDimProp k (pathAlgebra k (Kronecker (Fin 2)))).FullSubcategory) :
    kroneckerTube k M ↔
      ∃ (h1 : Function.Bijective (pathMap k M.obj (Kronecker.arrowPath (1 : Fin 2)))),
        IsNilpotent ((pathMap k M.obj (Kronecker.arrowPath (0 : Fin 2))).comp
          (LinearEquiv.ofBijective _ h1).symm.toLinearMap) := Iff.rfl

/-- Arrow `1` acts bijectively on every object of `kroneckerTube k`. -/
theorem kroneckerTube_bijective_arrow1 {k : Type u} [Field k]
    {M : (ModuleCat.finDimProp k (pathAlgebra k (Kronecker (Fin 2)))).FullSubcategory}
    (hM : kroneckerTube k M) :
    Function.Bijective (pathMap k M.obj (Kronecker.arrowPath (1 : Fin 2))) :=
  ((kroneckerTube_iff M).mp hM).choose

/-- On any `M ∈ kroneckerTube k`, `(arrow 0) ∘ (arrow 1)⁻¹` is nilpotent. -/
theorem kroneckerTube_isNilpotent {k : Type u} [Field k]
    {M : (ModuleCat.finDimProp k (pathAlgebra k (Kronecker (Fin 2)))).FullSubcategory}
    (hM : kroneckerTube k M) :
    IsNilpotent ((pathMap k M.obj (Kronecker.arrowPath (0 : Fin 2))).comp
      (LinearEquiv.ofBijective _ (kroneckerTube_bijective_arrow1 hM)).symm.toLinearMap) :=
  ((kroneckerTube_iff M).mp hM).choose_spec

/-- `kroneckerTube k` contains the zero object. -/
theorem kroneckerTube_containsZero (k : Type u) [Field k] :
    (kroneckerTube k).ContainsZero := by
  have h0 : IsZero (0 : krFM k).obj :=
    (ModuleCat.finDimProp k (krAlg k)).ι.map_isZero (isZero_zero _)
  have : Subsingleton (0 : krFM k).obj := ModuleCat.subsingleton_of_isZero h0
  have : Subsingleton (vertexComponent (Q := krQ) k (0 : krFM k).obj Kronecker.src) :=
    Subtype.val_injective.subsingleton
  have : Subsingleton (vertexComponent (Q := krQ) k (0 : krFM k).obj Kronecker.tgt) :=
    Subtype.val_injective.subsingleton
  refine ⟨0, isZero_zero _, ⟨?_, ⟨1, ?_⟩⟩⟩
  · exact ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun y ↦ ⟨0, Subsingleton.elim _ y⟩⟩
  · exact LinearMap.ext fun _ ↦ Subsingleton.elim _ 0

/-- `kroneckerTube k` is closed under isomorphisms. -/
theorem kroneckerTube_isClosedUnderIsomorphisms (k : Type u) [Field k] :
    (kroneckerTube k).IsClosedUnderIsomorphisms := ⟨fun {M N} e ⟨hM1, m, hm⟩ ↦ by
  let φs := vertexComponentMap (Q := krQ) k e.hom.hom.hom Kronecker.src
  let ψs := vertexComponentMap (Q := krQ) k e.inv.hom.hom Kronecker.src
  let φt := vertexComponentMap (Q := krQ) k e.hom.hom.hom Kronecker.tgt
  let ψt := vertexComponentMap (Q := krQ) k e.inv.hom.hom Kronecker.tgt
  have hcomp (v : krQ) :
      (vertexComponentMap (Q := krQ) k e.hom.hom.hom v).comp
          (vertexComponentMap (Q := krQ) k e.inv.hom.hom v) = LinearMap.id ∧
        (vertexComponentMap (Q := krQ) k e.inv.hom.hom v).comp
          (vertexComponentMap (Q := krQ) k e.hom.hom.hom v) = LinearMap.id :=
    ⟨by rw [← vertexComponentMap_comp, show e.hom.hom.hom.comp e.inv.hom.hom =
        (e.inv ≫ e.hom).hom.hom from rfl, e.inv_hom_id]; exact vertexComponentMap_id k v,
     by rw [← vertexComponentMap_comp, show e.inv.hom.hom.comp e.hom.hom.hom =
        (e.hom ≫ e.inv).hom.hom from rfl, e.hom_inv_id]; exact vertexComponentMap_id k v⟩
  have hcs (x) : φs (ψs x) = x := by simpa using LinearMap.congr_fun (hcomp Kronecker.src).1 x
  have hcs' (x) : ψs (φs x) = x := by simpa using LinearMap.congr_fun (hcomp Kronecker.src).2 x
  have hct (x) : φt (ψt x) = x := by simpa using LinearMap.congr_fun (hcomp Kronecker.tgt).1 x
  have hct' (x) : ψt (φt x) = x := by simpa using LinearMap.congr_fun (hcomp Kronecker.tgt).2 x
  have hN1 : Function.Bijective (krArrow₁ N.obj) := by
    have heq : krArrow₁ N.obj = φt.comp ((krArrow₁ M.obj).comp ψs) := LinearMap.ext fun x ↦ by
      rw [LinearMap.comp_apply, LinearMap.comp_apply]
      dsimp only [φt]
      rw [krArrow₁_naturality_apply e.hom.hom (ψs x)]
      change krArrow₁ N.obj x = krArrow₁ N.obj (φs (ψs x)); rw [hcs x]
    rw [heq]
    exact ⟨(Function.LeftInverse.injective hct').comp
      (hM1.1.comp (Function.LeftInverse.injective hcs)),
      (Function.RightInverse.surjective hct).comp
      (hM1.2.comp (Function.RightInverse.surjective hcs'))⟩
  have hm' := krShift_pow_eq_zero_of_mem hm
  refine ⟨hN1, m, LinearMap.ext fun x ↦ ?_⟩
  calc ((krShift hN1 ^ m) x) = (krShift hN1 ^ m) (φt (ψt x)) := by rw [hct x]
    _ = φt ((krShift hM1 ^ m) (ψt x)) :=
      (krShift_pow_naturality_apply hM1 hN1 e.hom.hom m (ψt x)).symm
    _ = 0 := by rw [hm', LinearMap.zero_apply, map_zero]⟩

private lemma kroneckerTube_of_krShift {k : Type u} [Field k] {M : krFM k}
    (h1 : Function.Bijective (krArrow₁ M.obj)) {m : ℕ} (hm : krShift h1 ^ m = 0) :
    kroneckerTube k M :=
  ⟨h1, m, hm⟩

private lemma krArrow_shortExact {k : Type u} [Field k] {S : ShortComplex (krFM k)}
    (hS : S.ShortExact) (v : krQ) :
    Function.Injective (vertexComponentMap (Q := krQ) k S.f.hom.hom v) ∧
      Function.Surjective (vertexComponentMap (Q := krQ) k S.g.hom.hom v) ∧
      Function.Exact (vertexComponentMap (Q := krQ) k S.f.hom.hom v)
        (vertexComponentMap (Q := krQ) k S.g.hom.hom v) := by
  let ι := (ModuleCat.finDimProp k (krAlg k)).ι
  have hS' : ((S.map ι).map (quiverRepFunctor k krQ)).ShortExact :=
    (fullSub_shortExact_map _ hS).map_of_exact (quiverRepFunctor k krQ)
  have hEv := hS'.map_of_exact ((evaluation (Paths krQ) (ModuleCat k)).obj ((Paths.of krQ).obj v))
  have hf_eq : (((S.map ι).map (quiverRepFunctor k krQ)).map
      ((evaluation (Paths krQ) (ModuleCat k)).obj ((Paths.of krQ).obj v))).f =
      ModuleCat.ofHom (vertexComponentMap (Q := krQ) k S.f.hom.hom v) := by
    change ((quiverRepFunctor k krQ).map S.f.hom).app ((Paths.of krQ).obj v) = _
    rw [eval_quiverRepFunctor_map]
  have hg_eq : (((S.map ι).map (quiverRepFunctor k krQ)).map
      ((evaluation (Paths krQ) (ModuleCat k)).obj ((Paths.of krQ).obj v))).g =
      ModuleCat.ofHom (vertexComponentMap (Q := krQ) k S.g.hom.hom v) := by
    change ((quiverRepFunctor k krQ).map S.g.hom).app ((Paths.of krQ).obj v) = _
    rw [eval_quiverRepFunctor_map]
  have hinj : Function.Injective (vertexComponentMap (Q := krQ) k S.f.hom.hom v) := by
    have hm := hEv.mono_f
    rw [hf_eq] at hm
    exact (ModuleCat.mono_iff_injective _).mp hm
  have hsur : Function.Surjective (vertexComponentMap (Q := krQ) k S.g.hom.hom v) := by
    have he := hEv.epi_g
    rw [hg_eq] at he
    exact (ModuleCat.epi_iff_surjective _).mp he
  have hex : Function.Exact (vertexComponentMap (Q := krQ) k S.f.hom.hom v)
      (vertexComponentMap (Q := krQ) k S.g.hom.hom v) := by
    have h' := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp hEv.exact
    rw [hf_eq, hg_eq] at h'
    exact h'
  exact ⟨hinj, hsur, hex⟩

private lemma eval_quiverRepFunctor_map_apply {k : Type u} [Field k] {M N : ModuleCat.{u} (krAlg k)}
    (f : M ⟶ N) (v : krQ) (x : vertexComponent (Q := krQ) k M v) :
    (((quiverRepFunctor k krQ).map f).app ((Paths.of krQ).obj v)).hom x =
      vertexComponentMap (Q := krQ) k f.hom v x :=
  congrArg (fun φ : ((quiverRepFunctor k krQ).obj M).obj ((Paths.of krQ).obj v) ⟶
      ((quiverRepFunctor k krQ).obj N).obj ((Paths.of krQ).obj v) ↦ φ.hom x)
    (eval_quiverRepFunctor_map f v)

private lemma krArrow₁_bijective_of_shortExact {k : Type u} [Field k] {S : ShortComplex (krFM k)}
    (hS : S.ShortExact) (h1 : Function.Bijective (krArrow₁ S.X₁.obj))
    (h3 : Function.Bijective (krArrow₁ S.X₃.obj)) : Function.Bijective (krArrow₁ S.X₂.obj) := by
  obtain ⟨_, hg_sur, hex_s⟩ := krArrow_shortExact hS Kronecker.src
  obtain ⟨hf_t, _, hex_t⟩ := krArrow_shortExact hS Kronecker.tgt
  refine ⟨(injective_iff_map_eq_zero _).mpr fun x hx ↦ ?_, fun z ↦ ?_⟩
  · have hgx : krArrow₁ S.X₃.obj (vertexComponentMap (Q := krQ) k S.g.hom.hom Kronecker.src x) =
        0 := by
      rw [← krArrow₁_naturality_apply S.g.hom x, hx, map_zero]
    obtain ⟨y, hy⟩ := (hex_s x).mp (h3.1 (hgx.trans (map_zero _).symm))
    have hy0 : vertexComponentMap (Q := krQ) k S.f.hom.hom Kronecker.tgt (krArrow₁ S.X₁.obj y) =
        0 := by
      rw [krArrow₁_naturality_apply S.f.hom y, hy, hx]
    have hy0' : krArrow₁ S.X₁.obj y = 0 := hf_t (hy0.trans (map_zero _).symm)
    rw [← hy, h1.1 (hy0'.trans (map_zero _).symm), map_zero]
  · obtain ⟨w, hw⟩ := h3.2 (vertexComponentMap (Q := krQ) k S.g.hom.hom Kronecker.tgt z)
    obtain ⟨y₀, hy₀⟩ := hg_sur w
    have hgy : vertexComponentMap (Q := krQ) k S.g.hom.hom Kronecker.tgt
        (krArrow₁ S.X₂.obj y₀) =
        vertexComponentMap (Q := krQ) k S.g.hom.hom Kronecker.tgt z :=
      (krArrow₁_naturality_apply S.g.hom y₀).trans
        ((congrArg (krArrow₁ S.X₃.obj) hy₀).trans hw)
    have hdiff : vertexComponentMap (Q := krQ) k S.g.hom.hom Kronecker.tgt
        (z - krArrow₁ S.X₂.obj y₀) = 0 := by
      rw [map_sub, hgy, sub_self]
    obtain ⟨t, ht⟩ := (hex_t (z - krArrow₁ S.X₂.obj y₀)).mp hdiff
    obtain ⟨u, hu⟩ := h1.2 t
    refine ⟨y₀ + vertexComponentMap (Q := krQ) k S.f.hom.hom Kronecker.src u, ?_⟩
    rw [map_add, ← krArrow₁_naturality_apply S.f.hom u, hu, ht]
    exact add_sub_cancel _ _

private lemma kroneckerTube_ext_aux {k : Type u} [Field k] {S : ShortComplex (krFM k)}
    (hS : S.ShortExact)
    (h1 : Function.Bijective (krArrow₁ S.X₁.obj)) (m₁ : ℕ) (hm₁ : krShift h1 ^ m₁ = 0)
    (h3 : Function.Bijective (krArrow₁ S.X₃.obj)) (m₃ : ℕ) (hm₃ : krShift h3 ^ m₃ = 0) :
    kroneckerTube k S.X₂ := by
  obtain ⟨_, _, hex_t⟩ := krArrow_shortExact hS Kronecker.tgt
  have h2 := krArrow₁_bijective_of_shortExact hS h1 h3
  refine kroneckerTube_of_krShift h2 (m := m₁ + m₃) ?_
  ext z
  simp only [LinearMap.zero_apply, pow_add, Module.End.mul_eq_comp, LinearMap.comp_apply]
  have hz3 : vertexComponentMap (Q := krQ) k S.g.hom.hom Kronecker.tgt
      ((krShift h2 ^ m₃) z) = 0 := by
    rw [krShift_pow_naturality_apply h2 h3 S.g.hom m₃ z, hm₃, LinearMap.zero_apply]
  obtain ⟨y, hy⟩ := (hex_t ((krShift h2 ^ m₃) z)).mp hz3
  rw [← hy, ← krShift_pow_naturality_apply h1 h2 S.f.hom m₁ y, hm₁, LinearMap.zero_apply, map_zero]

/-- `kroneckerTube k` is closed under extensions. -/
theorem kroneckerTube_isClosedUnderExtensions (k : Type u) [Field k] :
    (kroneckerTube k).IsClosedUnderExtensions := by
  refine ⟨fun {S} hS ⟨h1, m₁, hm₁⟩ ⟨h3, m₃, hm₃⟩ ↦ ?_⟩
  exact kroneckerTube_ext_aux hS h1 m₁ (krShift_pow_eq_zero_of_mem hm₁) h3 m₃
    (krShift_pow_eq_zero_of_mem hm₃)

private lemma kroneckerTube_ker_aux {k : Type u} [Field k] {X₁ X₂ : krFM k} {f : X₁ ⟶ X₂}
    {kf : KernelFork f} (hkf : IsLimit kf)
    (hM : Function.Bijective (krArrow₁ X₁.obj)) (m : ℕ) (hm : krShift hM ^ m = 0)
    (hN : Function.Bijective (krArrow₁ X₂.obj)) :
    kroneckerTube k kf.pt := by
  let ι := (ModuleCat.finDimProp k (krAlg k)).ι
  have := (ModuleCat.finDimProp k (krAlg k)).preservesKernels_ι
  have := (ModuleCat.finDimProp k (krAlg k)).preservesMonomorphisms_ι_of_isNormalEpiCategory
  have hK_mono : Mono (Fork.ι kf) := Fork.IsLimit.mono hkf
  have hι_mono : Mono (Fork.ι kf).hom := ι.map_mono (Fork.ι kf)
  have hK_inj (v : krQ) :
      Function.Injective (vertexComponentMap (Q := krQ) k (Fork.ι kf).hom.hom v) := by
    have : Mono ((quiverRepFunctor k krQ).map (Fork.ι kf).hom) :=
      (quiverRepFunctor k krQ).map_mono _
    have hm' := ((evaluation (Paths krQ) (ModuleCat k)).obj ((Paths.of krQ).obj v)).map_mono
      ((quiverRepFunctor k krQ).map (Fork.ι kf).hom)
    change Mono (((quiverRepFunctor k krQ).map (Fork.ι kf).hom).app ((Paths.of krQ).obj v)) at hm'
    rw [eval_quiverRepFunctor_map] at hm'
    exact (ModuleCat.mono_iff_injective _).mp hm'
  have hker : ∀ b : vertexComponent (Q := krQ) k X₁.obj Kronecker.src,
      vertexComponentMap (Q := krQ) k f.hom.hom Kronecker.src b = 0 →
      b ∈ LinearMap.range
        (vertexComponentMap (Q := krQ) k (Fork.ι kf).hom.hom Kronecker.src) := by
    intro b hb
    let sc : ShortComplex (krFM k) :=
      ShortComplex.mk (Fork.ι kf) f ((Fork.condition kf).trans Limits.comp_zero)
    have hsc_exact : sc.Exact :=
      ShortComplex.exact_of_f_is_kernel sc
        (IsLimit.ofIsoLimit hkf (Fork.ext (Iso.refl _) (by simp [sc])))
    have hex_ι : (sc.map ι).Exact :=
      hsc_exact.map_of_mono_of_preservesKernel ι inferInstance inferInstance
    let sc_ev := ((sc.map ι).map (quiverRepFunctor k krQ)).map
      ((evaluation (Paths krQ) (ModuleCat k)).obj ((Paths.of krQ).obj Kronecker.src))
    have hex_ev : sc_ev.Exact := (hex_ι.map (quiverRepFunctor k krQ)).map _
    have hrg := hex_ev.moduleCat_range_eq_ker
    have hb_ker : (b : ↑sc_ev.X₂) ∈ LinearMap.ker sc_ev.g.hom :=
      (LinearMap.mem_ker (f := sc_ev.g.hom)).mpr
        ((eval_quiverRepFunctor_map_apply f.hom Kronecker.src b).trans hb)
    obtain ⟨x, hx⟩ := (SetLike.ext_iff.mp hrg (b : ↑sc_ev.X₂)).mpr hb_ker
    exact ⟨x, (eval_quiverRepFunctor_map_apply (Fork.ι kf).hom Kronecker.src x).symm.trans hx⟩
  have hK1_inj : Function.Injective (krArrow₁ kf.pt.obj) := fun x y hxy ↦
    hK_inj Kronecker.src <| hM.1 <| by
      rw [← krArrow₁_naturality_apply (Fork.ι kf).hom x,
        ← krArrow₁_naturality_apply (Fork.ι kf).hom y, hxy]
  have hK1_sur : Function.Surjective (krArrow₁ kf.pt.obj) := fun z ↦ by
    obtain ⟨b, hb⟩ := hM.2 (vertexComponentMap (Q := krQ) k (Fork.ι kf).hom.hom Kronecker.tgt z)
    have hfb : vertexComponentMap (Q := krQ) k f.hom.hom Kronecker.src b = 0 := hN.1 <| by
      rw [← krArrow₁_naturality_apply f.hom b, hb]
      apply Subtype.ext
      rw [coe_vertexComponentMap_apply, coe_vertexComponentMap_apply, map_zero,
        ZeroMemClass.coe_zero]
      exact congrArg (fun g : kf.pt ⟶ _ ↦ g.hom.hom (z : kf.pt.obj))
        ((Fork.condition kf).trans Limits.comp_zero)
    obtain ⟨x, hx⟩ := hker b hfb
    refine ⟨x, hK_inj Kronecker.tgt ?_⟩
    rw [krArrow₁_naturality_apply (Fork.ι kf).hom x, hx, hb]
  have hK1 : Function.Bijective (krArrow₁ kf.pt.obj) := ⟨hK1_inj, hK1_sur⟩
  refine kroneckerTube_of_krShift hK1 (m := m) ?_
  refine LinearMap.ext fun x ↦ ?_
  rw [LinearMap.zero_apply]
  apply hK_inj Kronecker.tgt
  rw [krShift_pow_naturality_apply hK1 hM (Fork.ι kf).hom m x, hm, LinearMap.zero_apply,
    map_zero]

/-- `kroneckerTube k` is closed under kernels. -/
theorem kroneckerTube_isClosedUnderKernels (k : Type u) [Field k] :
    (kroneckerTube k).IsClosedUnderKernels := by
  refine ⟨fun {M} hK ↦ ?_⟩
  cases hK with
  | @of_isLimit X₁ X₂ f kf hkf hf =>
    obtain ⟨⟨hM, m, hm⟩, ⟨hN, _⟩⟩ := hf
    exact kroneckerTube_ker_aux hkf hM m (krShift_pow_eq_zero_of_mem hm) hN

private lemma kroneckerTube_cok_aux {k : Type u} [Field k] {X₁ X₂ : krFM k} {f : X₁ ⟶ X₂}
    {cf : CokernelCofork f} (hcf : IsColimit cf)
    (hM : Function.Bijective (krArrow₁ X₁.obj))
    (hN : Function.Bijective (krArrow₁ X₂.obj)) (m : ℕ) (hm : krShift hN ^ m = 0) :
    kroneckerTube k cf.pt := by
  let ι := (ModuleCat.finDimProp k (krAlg k)).ι
  have := (ModuleCat.finDimProp k (krAlg k)).preservesCokernels_ι
  have := (ModuleCat.finDimProp k (krAlg k)).preservesEpimorphisms_ι_of_isNormalMonoCategory
  have hQ_epi : Epi (Cofork.π cf) := Cofork.IsColimit.epi hcf
  have hι_epi : Epi (Cofork.π cf).hom := ι.map_epi (Cofork.π cf)
  have hQ_sur (v : krQ) :
      Function.Surjective (vertexComponentMap (Q := krQ) k (Cofork.π cf).hom.hom v) := by
    have : Epi ((quiverRepFunctor k krQ).map (Cofork.π cf).hom) :=
      (quiverRepFunctor k krQ).map_epi _
    have he' := ((evaluation (Paths krQ) (ModuleCat k)).obj ((Paths.of krQ).obj v)).map_epi
      ((quiverRepFunctor k krQ).map (Cofork.π cf).hom)
    change Epi (((quiverRepFunctor k krQ).map (Cofork.π cf).hom).app ((Paths.of krQ).obj v)) at he'
    rw [eval_quiverRepFunctor_map] at he'
    exact (ModuleCat.epi_iff_surjective _).mp he'
  have hcok : ∀ y : vertexComponent (Q := krQ) k X₂.obj Kronecker.tgt,
      vertexComponentMap (Q := krQ) k (Cofork.π cf).hom.hom Kronecker.tgt y = 0 →
      y ∈ LinearMap.range (vertexComponentMap (Q := krQ) k f.hom.hom Kronecker.tgt) := by
    intro y hy
    let sc : ShortComplex (krFM k) :=
      ShortComplex.mk f (Cofork.π cf) ((Cofork.condition cf).trans Limits.zero_comp)
    have hsc_exact : sc.Exact :=
      ShortComplex.exact_of_g_is_cokernel sc
        (IsColimit.ofIsoColimit hcf (Cofork.ext (Iso.refl _) (by simp [sc])))
    have hex_ι : (sc.map ι).Exact :=
      hsc_exact.map_of_epi_of_preservesCokernel ι inferInstance inferInstance
    let sc_ev := ((sc.map ι).map (quiverRepFunctor k krQ)).map
      ((evaluation (Paths krQ) (ModuleCat k)).obj ((Paths.of krQ).obj Kronecker.tgt))
    have hex_ev : sc_ev.Exact := (hex_ι.map (quiverRepFunctor k krQ)).map _
    have hrg := hex_ev.moduleCat_range_eq_ker
    have hy_ker : (y : ↑sc_ev.X₂) ∈ LinearMap.ker sc_ev.g.hom :=
      (LinearMap.mem_ker (f := sc_ev.g.hom)).mpr
        ((eval_quiverRepFunctor_map_apply (Cofork.π cf).hom Kronecker.tgt y).trans hy)
    obtain ⟨b, hb⟩ := (SetLike.ext_iff.mp hrg (y : ↑sc_ev.X₂)).mpr hy_ker
    exact ⟨b, (eval_quiverRepFunctor_map_apply f.hom Kronecker.tgt b).symm.trans hb⟩
  have hQ1_inj : Function.Injective (krArrow₁ cf.pt.obj) :=
      (injective_iff_map_eq_zero _).mpr fun q hq ↦ by
    obtain ⟨n, rfl⟩ := hQ_sur Kronecker.src q
    have hn : vertexComponentMap (Q := krQ) k (Cofork.π cf).hom.hom Kronecker.tgt (krArrow₁ _ n) =
        0 := by
      rw [krArrow₁_naturality_apply (Cofork.π cf).hom n]; exact hq
    obtain ⟨b, hb⟩ := hcok (krArrow₁ _ n) hn
    obtain ⟨a, ha⟩ := hM.2 b
    have hna : n = vertexComponentMap (Q := krQ) k f.hom.hom Kronecker.src a := hN.1 <| by
      rw [← krArrow₁_naturality_apply f.hom a, ha, hb]
    rw [hna]
    apply Subtype.ext
    rw [coe_vertexComponentMap_apply, coe_vertexComponentMap_apply, ZeroMemClass.coe_zero]
    exact congrArg (fun g : _ ⟶ cf.pt ↦ g.hom.hom (a : _))
      ((Cofork.condition cf).trans Limits.zero_comp)
  have hQ1_sur : Function.Surjective (krArrow₁ cf.pt.obj) := fun q ↦ by
    obtain ⟨y, rfl⟩ := hQ_sur Kronecker.tgt q
    obtain ⟨x, hx⟩ := hN.2 y
    exact ⟨vertexComponentMap (Q := krQ) k (Cofork.π cf).hom.hom Kronecker.src x, by
      rw [← krArrow₁_naturality_apply (Cofork.π cf).hom x, hx]⟩
  have hQ1 : Function.Bijective (krArrow₁ cf.pt.obj) := ⟨hQ1_inj, hQ1_sur⟩
  refine kroneckerTube_of_krShift hQ1 (m := m) ?_
  refine LinearMap.ext fun q ↦ ?_
  rw [LinearMap.zero_apply]
  obtain ⟨y, rfl⟩ := hQ_sur Kronecker.tgt q
  rw [← krShift_pow_naturality_apply hN hQ1 (Cofork.π cf).hom m y, hm, LinearMap.zero_apply,
    map_zero]

/-- `kroneckerTube k` is closed under cokernels. -/
theorem kroneckerTube_isClosedUnderCokernels (k : Type u) [Field k] :
    (kroneckerTube k).IsClosedUnderCokernels := by
  refine ⟨fun {M} hC ↦ ?_⟩
  cases hC with
  | @of_isColimit X₁ X₂ f cf hcf hf =>
    obtain ⟨⟨hM, _⟩, ⟨hN, m, hm⟩⟩ := hf
    exact kroneckerTube_cok_aux hcf hM hN m (krShift_pow_eq_zero_of_mem hm)

/-- `kroneckerTube k` is closed under finite products. -/
theorem kroneckerTube_isClosedUnderFiniteProducts (k : Type u) [Field k] :
    (kroneckerTube k).IsClosedUnderFiniteProducts := by
  have := kroneckerTube_containsZero k
  have := kroneckerTube_isClosedUnderIsomorphisms k
  have := kroneckerTube_isClosedUnderExtensions k
  have : (kroneckerTube k).IsClosedUnderBinaryProducts :=
    (kroneckerTube k).isClosedUnderBinaryProducts_of_prop_biprod fun _ _ hX hY ↦
      (kroneckerTube k).prop_biprod hX hY
  exact .mk'

/-- `kroneckerTube k` is stable under retracts. -/
theorem kroneckerTube_isStableUnderRetracts (k : Type u) [Field k] :
    (kroneckerTube k).IsStableUnderRetracts :=
  ⟨fun {A B} ret ⟨hB, m, hm⟩ ↦ by
    have hri_s : (vertexComponentMap (Q := krQ) k ret.r.hom.hom Kronecker.src).comp
        (vertexComponentMap (Q := krQ) k ret.i.hom.hom Kronecker.src) = LinearMap.id := by
      rw [← vertexComponentMap_comp]; refine LinearMap.ext fun x ↦ Subtype.ext ?_
      rw [coe_vertexComponentMap_apply, LinearMap.id_apply]
      have h0 := congrArg (fun g : A ⟶ A ↦ g.hom.hom (x : A.obj)) ret.retract
      exact h0
    have hri_t : (vertexComponentMap (Q := krQ) k ret.r.hom.hom Kronecker.tgt).comp
        (vertexComponentMap (Q := krQ) k ret.i.hom.hom Kronecker.tgt) = LinearMap.id := by
      rw [← vertexComponentMap_comp]; refine LinearMap.ext fun x ↦ Subtype.ext ?_
      rw [coe_vertexComponentMap_apply, LinearMap.id_apply]
      have h0 := congrArg (fun g : A ⟶ A ↦ g.hom.hom (x : A.obj)) ret.retract
      exact h0
    have his :
        Function.Injective (vertexComponentMap (Q := krQ) k ret.i.hom.hom Kronecker.src) :=
      Function.LeftInverse.injective fun x ↦ by
        simpa [LinearMap.comp_apply] using LinearMap.congr_fun hri_s x
    have hrt :
        Function.Surjective (vertexComponentMap (Q := krQ) k ret.r.hom.hom Kronecker.tgt) :=
      Function.RightInverse.surjective fun x ↦ by
        simpa [LinearMap.comp_apply] using LinearMap.congr_fun hri_t x
    have hA1_inj : Function.Injective (krArrow₁ A.obj) := fun x y hxy ↦ his <| hB.1 <| by
      rw [← krArrow₁_naturality_apply ret.i.hom x, ← krArrow₁_naturality_apply ret.i.hom y, hxy]
    have hA1_sur : Function.Surjective (krArrow₁ A.obj) := fun y ↦ by
      obtain ⟨b, hb⟩ := hB.2 (vertexComponentMap (Q := krQ) k ret.i.hom.hom Kronecker.tgt y)
      refine ⟨vertexComponentMap (Q := krQ) k ret.r.hom.hom Kronecker.src b, ?_⟩
      rw [← krArrow₁_naturality_apply ret.r.hom b, hb]
      simpa [LinearMap.comp_apply] using LinearMap.congr_fun hri_t y
    have hm' := krShift_pow_eq_zero_of_mem hm
    have hA1 : Function.Bijective (krArrow₁ A.obj) := ⟨hA1_inj, hA1_sur⟩
    refine ⟨hA1, m, ?_⟩
    refine LinearMap.ext fun y ↦ ?_
    obtain ⟨b, rfl⟩ := hrt y
    rw [LinearMap.zero_apply]
    change (krShift hA1 ^ m) (vertexComponentMap (Q := krQ) k ret.r.hom.hom Kronecker.tgt b) = 0
    rw [← krShift_pow_naturality_apply hB hA1 ret.r.hom m b, hm', LinearMap.zero_apply,
      map_zero]⟩

local instance instContainsZeroKrTube (k : Type u) [Field k] :
    (kroneckerTube k).ContainsZero := kroneckerTube_containsZero k

local instance instClosedIsoKrTube (k : Type u) [Field k] :
    (kroneckerTube k).IsClosedUnderIsomorphisms := kroneckerTube_isClosedUnderIsomorphisms k

local instance instClosedKernelsKrTube (k : Type u) [Field k] :
    (kroneckerTube k).IsClosedUnderKernels := kroneckerTube_isClosedUnderKernels k

local instance instClosedCokernelsKrTube (k : Type u) [Field k] :
    (kroneckerTube k).IsClosedUnderCokernels := kroneckerTube_isClosedUnderCokernels k

local instance instClosedFinProdKrTube (k : Type u) [Field k] :
    (kroneckerTube k).IsClosedUnderFiniteProducts := kroneckerTube_isClosedUnderFiniteProducts k

local instance instClosedExtKrTube (k : Type u) [Field k] :
    (kroneckerTube k).IsClosedUnderExtensions := kroneckerTube_isClosedUnderExtensions k

local instance instStableRetractsKrTube (k : Type u) [Field k] :
    (kroneckerTube k).IsStableUnderRetracts := kroneckerTube_isStableUnderRetracts k

local instance instHasFiniteBiproductsKrTube (k : Type u) [Field k] :
    HasFiniteBiproducts (kroneckerTube k).FullSubcategory := inferInstance

local instance instHasBinaryBiproductsKrTube (k : Type u) [Field k] :
    HasBinaryBiproducts (kroneckerTube k).FullSubcategory :=
  hasBinaryBiproducts_of_finite_biproducts _

private lemma cyclicQuiver_one_subsingleton (u v : CyclicQuiver 1) : u = v := by
  ext; exact Subsingleton.elim _ _

private abbrev c₀ : CyclicQuiver 1 := cyclicVertex 1 0
private abbrev p₀ : Paths (CyclicQuiver 1) := (Paths.of (CyclicQuiver 1)).obj c₀

private def cyclicOneArrow : c₀ ⟶ c₀ := ⟨Subsingleton.elim _ _⟩
private def cyclicOneStep : p₀ ⟶ p₀ := cyclicOneArrow.toPath

private def cyclicOnePow : ℕ → (p₀ ⟶ p₀)
  | 0 => 𝟙 p₀
  | n + 1 => cyclicOneStep ≫ cyclicOnePow n

private lemma cyclicOnePow_zero : cyclicOnePow 0 = 𝟙 p₀ := rfl
private lemma cyclicOnePow_succ (n : ℕ) :
    cyclicOnePow (n + 1) = cyclicOneStep ≫ cyclicOnePow n := rfl

private lemma length_cyclicOnePow (n : ℕ) :
    _root_.Quiver.Path.length (V := CyclicQuiver 1) (a := c₀) (b := c₀) (cyclicOnePow n) = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    exact ((_root_.Quiver.Path.length_comp (cyclicOneArrow.toPath : _root_.Quiver.Path c₀ c₀)
      (cyclicOnePow n : _root_.Quiver.Path c₀ c₀)).trans
      (congrArg (· + _) (_root_.Quiver.Path.length_toPath cyclicOneArrow))).trans
      ((congrArg (1 + ·) ih).trans (Nat.add_comm 1 n))

private lemma map_cyclicOneStep_pow {k : Type u} [Field k] (Y : TubeCat.{u} k 1) (n : ℕ) :
    ((Y.obj.map cyclicOneStep).hom) ^ n = (Y.obj.map (cyclicOnePow n)).hom := by
  induction n with
  | zero => rw [pow_zero, cyclicOnePow_zero, Y.obj.map_id]; rfl
  | succ n ih => rw [pow_succ, cyclicOnePow_succ, Functor.map_comp, ModuleCat.hom_comp, ← ih]; rfl

private lemma map_cyclicOneStep_nilpotent {k : Type u} [Field k] (Y : TubeCat.{u} k 1) :
    ∃ N : ℕ, ((Y.obj.map cyclicOneStep).hom) ^ N = 0 := by
  obtain ⟨_, N, hN⟩ := Y.property
  refine ⟨N, ?_⟩
  rw [map_cyclicOneStep_pow]
  exact congrArg ModuleCat.Hom.hom (hN _ (length_cyclicOnePow N).ge)

private noncomputable def tubeCatToKrRep {k : Type u} [Field k] (Y : TubeCat.{u} k 1) :
    QuiverRep.{u, 0, 0, u} k krQ :=
  let V := Y.obj.obj p₀
  kroneckerRep k V V ![Y.obj.map cyclicOneStep, 𝟙 V]

private noncomputable def tubeCatToKrObj {k : Type u} [Field k] (Y : TubeCat.{u} k 1) : krFM k :=
  let M := (quiverRepEquivalence.{u, 0, 0, u} k krQ).functor.obj (tubeCatToKrRep Y)
  have : IsFinDim k krQ (tubeCatToKrRep Y) := isFinDim_iff.mpr fun v ↦ by
    cases v <;> exact isFinDim_iff.mp Y.property.1 c₀
  ⟨M, (ModuleCat.finDimProp_iff k (krAlg k) M).mpr
    (module_finite_quiverRepEquivalenceFunctorObj_of_isFinDim k krQ _ this)⟩

private noncomputable def tubeCatToKrIso {k : Type u} [Field k] (Y : TubeCat.{u} k 1) :
    (quiverRepFunctor k krQ).obj (tubeCatToKrObj Y).obj ≅ tubeCatToKrRep Y :=
  let E := quiverRepEquivalence.{u, 0, 0, u} k krQ
  eqToIso (show (quiverRepFunctor k krQ).obj (tubeCatToKrObj Y).obj =
      (E.functor ⋙ E.inverse).obj (tubeCatToKrRep Y) from by
    rw [quiverRepEquivalence_inverse.{u, 0, 0, u} k krQ]; rfl) ≪≫
    (E.unitIso.app (tubeCatToKrRep Y)).symm

private lemma mem_kroneckerTube_tubeCatToKrObj {k : Type u} [Field k] (Y : TubeCat.{u} k 1) :
    kroneckerTube k (tubeCatToKrObj Y) := by
  let eIso := tubeCatToKrIso Y
  let φs : vertexComponent (Q := krQ) k (tubeCatToKrObj Y).obj Kronecker.src ≃ₗ[k]
      Y.obj.obj p₀ :=
    (eqToIso (show ModuleCat.of k (vertexComponent (Q := krQ) k (tubeCatToKrObj Y).obj
        Kronecker.src) =
        ((quiverRepFunctor k krQ).obj (tubeCatToKrObj Y).obj).obj srcP from
      (eval_quiverRepFunctor_obj (tubeCatToKrObj Y).obj Kronecker.src).symm) ≪≫
      eIso.app srcP ≪≫
      eqToIso (show (tubeCatToKrRep Y).obj srcP = Y.obj.obj p₀ from rfl)).toLinearEquiv
  let φt : vertexComponent (Q := krQ) k (tubeCatToKrObj Y).obj Kronecker.tgt ≃ₗ[k]
      Y.obj.obj p₀ :=
    (eqToIso (show ModuleCat.of k (vertexComponent (Q := krQ) k (tubeCatToKrObj Y).obj
        Kronecker.tgt) =
        ((quiverRepFunctor k krQ).obj (tubeCatToKrObj Y).obj).obj tgtP from
      (eval_quiverRepFunctor_obj (tubeCatToKrObj Y).obj Kronecker.tgt).symm) ≪≫
      eIso.app tgtP ≪≫
      eqToIso (show (tubeCatToKrRep Y).obj tgtP = Y.obj.obj p₀ from rfl)).toLinearEquiv
  have h1_comm : ∀ x, φt (krArrow₁ (tubeCatToKrObj Y).obj x) = φs x := fun x ↦ by
    have hn := ConcreteCategory.congr_hom (eIso.hom.naturality (Kronecker.arrowPath (1 : Fin 2))) x
    change φt (krArrow₁ (tubeCatToKrObj Y).obj x) =
      ((tubeCatToKrRep Y).map (Kronecker.arrowPath (1 : Fin 2))).hom (φs x) at hn
    dsimp only [tubeCatToKrRep] at hn
    rw [kroneckerRep_map_arrowPath] at hn
    exact hn
  have h0_comm : ∀ x, φt (krArrow₀ (tubeCatToKrObj Y).obj x) =
      (Y.obj.map (cyclicOneStep : p₀ ⟶ p₀)).hom (φs x) := fun x ↦ by
    have hn := ConcreteCategory.congr_hom (eIso.hom.naturality (Kronecker.arrowPath (0 : Fin 2))) x
    change φt (krArrow₀ (tubeCatToKrObj Y).obj x) =
      ((tubeCatToKrRep Y).map (Kronecker.arrowPath (0 : Fin 2))).hom (φs x) at hn
    dsimp only [tubeCatToKrRep] at hn
    rw [kroneckerRep_map_arrowPath] at hn
    exact hn
  have h1 : Function.Bijective (krArrow₁ (tubeCatToKrObj Y).obj) := by
    have : krArrow₁ (tubeCatToKrObj Y).obj = φt.symm.toLinearMap.comp φs.toLinearMap := by
      refine LinearMap.ext fun x ↦ φt.injective ?_
      simp [h1_comm]
    rw [this]; exact φt.symm.bijective.comp φs.bijective
  obtain ⟨N, hN⟩ := map_cyclicOneStep_nilpotent Y
  refine ⟨h1, N, ?_⟩
  let T_map : Y.obj.obj p₀ →ₗ[k] Y.obj.obj p₀ := (Y.obj.map (cyclicOneStep : p₀ ⟶ p₀)).hom
  have hconj : (φt.toLinearMap.comp (krShift h1)).comp φt.symm.toLinearMap = T_map := by
    refine LinearMap.ext fun y ↦ ?_
    obtain ⟨x, hx⟩ := h1.2 (φt.symm y)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [← hx]
    have hshift := LinearMap.congr_fun (krShift_comp_krArrow₁ h1) x
    simp only [LinearMap.comp_apply] at hshift
    rw [hshift, h0_comm]
    congr 1
    rw [← h1_comm, hx, φt.apply_symm_apply]
  have hpow : ∀ n, (φt.toLinearMap.comp ((krShift h1) ^ n)).comp φt.symm.toLinearMap =
      T_map ^ n := fun n ↦ by
    induction n with
    | zero =>
      refine LinearMap.ext fun y ↦ ?_
      rw [pow_zero, pow_zero]
      simp
    | succ n ih =>
      rw [pow_succ (krShift h1) n, pow_succ T_map n, ← ih, ← hconj]
      refine LinearMap.ext fun y ↦ ?_
      simp [Module.End.mul_eq_comp]
  refine LinearMap.ext fun z ↦ ?_
  have h0 := LinearMap.congr_fun (hpow N) (φt z)
  have hNT : T_map ^ N = 0 := hN
  rw [hNT, LinearMap.zero_apply] at h0
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply] at h0
  rw [LinearMap.zero_apply]
  exact φt.injective (h0.trans (map_zero φt).symm)

private noncomputable def krToTubeRep {k : Type u} [Field k] {M : krFM k}
    (h1 : Function.Bijective (krArrow₁ M.obj)) : QuiverRep.{u, 0, 0, u} k (CyclicQuiver 1) :=
  Paths.lift
    { obj := fun _ ↦ ModuleCat.of k (vertexComponent (Q := krQ) k M.obj Kronecker.tgt)
      map := fun _ ↦ ModuleCat.ofHom (krShift h1) }

private lemma krToTubeRep_map_apply {k : Type u} [Field k] {M : krFM k}
    (h1 : Function.Bijective (krArrow₁ M.obj)) {u v : CyclicQuiver 1}
    (p : _root_.Quiver.Path u v) (x : vertexComponent (Q := krQ) k M.obj Kronecker.tgt) :
    (((krToTubeRep h1).map (p : (Paths.of _).obj u ⟶ (Paths.of _).obj v)).hom :
      vertexComponent (Q := krQ) k M.obj Kronecker.tgt →ₗ[k]
        vertexComponent (Q := krQ) k M.obj Kronecker.tgt) x = (krShift h1 ^ p.length) x := by
  induction p with
  | nil =>
    have hid : (krToTubeRep h1).map (𝟙 ((Paths.of (CyclicQuiver 1)).obj u)) = 𝟙 _ :=
      (krToTubeRep h1).map_id ((Paths.of (CyclicQuiver 1)).obj u)
    rw [_root_.Quiver.Path.length_nil, pow_zero, Module.End.one_eq_id]
    change (((krToTubeRep h1).map (𝟙 ((Paths.of (CyclicQuiver 1)).obj u))).hom) x = LinearMap.id x
    rw [hid]; rfl
  | @cons b c q e ih =>
    let u' : Paths (CyclicQuiver 1) := (Paths.of _).obj u
    let b' : Paths (CyclicQuiver 1) := (Paths.of _).obj b
    let c' : Paths (CyclicQuiver 1) := (Paths.of _).obj c
    let q' : u' ⟶ b' := q
    let e' : b' ⟶ c' := e.toPath
    have hq : ((krToTubeRep h1).map (q' ≫ e')).hom x =
        ((krToTubeRep h1).map e').hom (((krToTubeRep h1).map q').hom x) := by
      rw [(krToTubeRep h1).map_comp]; rfl
    have he : ∀ y : vertexComponent (Q := krQ) k M.obj Kronecker.tgt,
        (((krToTubeRep h1).map e').hom :
          vertexComponent (Q := krQ) k M.obj Kronecker.tgt →ₗ[k]
            vertexComponent (Q := krQ) k M.obj Kronecker.tgt) y = krShift h1 y := fun y ↦
      congrArg (fun φ : (krToTubeRep h1).obj b' ⟶ (krToTubeRep h1).obj c' ↦ φ.hom y)
        (Paths.lift_toPath _ e)
    rw [_root_.Quiver.Path.length_cons, pow_succ', Module.End.mul_eq_comp, LinearMap.comp_apply]
    change ((krToTubeRep h1).map (q' ≫ e')).hom x = (krShift h1) ((krShift h1 ^ q.length) x)
    exact (hq.trans (he _)).trans (congrArg (krShift h1) ih)

private lemma mem_isTubeNilpotent_krToTubeRep {k : Type u} [Field k] {M : krFM k}
    (hM : kroneckerTube k M) : isTubeNilpotent k 1 (krToTubeRep hM.choose) := by
  let h1 := hM.choose
  obtain ⟨N, hN⟩ := hM.choose_spec
  refine ⟨isFinDim_iff.mpr fun _ ↦
    (inferInstance : FiniteDimensional k (vertexComponent (Q := krQ) k M.obj Kronecker.tgt)),
    N, fun {u v} p hp ↦ ?_⟩
  apply ModuleCat.hom_ext
  refine LinearMap.ext fun (x : vertexComponent (Q := krQ) k M.obj Kronecker.tgt) ↦ ?_
  have hap : (((krToTubeRep h1).map (p : (Paths.of _).obj u ⟶ (Paths.of _).obj v)).hom :
      vertexComponent (Q := krQ) k M.obj Kronecker.tgt →ₗ[k] _) x =
      (krShift h1 ^ p.length) x :=
    krToTubeRep_map_apply h1 p x
  change (((krToTubeRep h1).map (p : (Paths.of _).obj u ⟶ (Paths.of _).obj v)).hom :
    vertexComponent (Q := krQ) k M.obj Kronecker.tgt →ₗ[k] _) x = 0
  rw [hap]
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le' hp
  have hN' : krShift h1 ^ N = 0 := hN
  rw [hd, pow_add, Module.End.mul_eq_comp, LinearMap.comp_apply, hN', LinearMap.zero_apply,
    map_zero]; rfl

private noncomputable def krToTubeObj {k : Type u} [Field k]
    (M : (kroneckerTube k).FullSubcategory) : TubeCat.{u} k 1 :=
  ⟨krToTubeRep M.property.choose, mem_isTubeNilpotent_krToTubeRep M.property⟩

private noncomputable def krToTubeHom {k : Type u} [Field k] {M N : krFM k}
    (hM : Function.Bijective (krArrow₁ M.obj)) (hN : Function.Bijective (krArrow₁ N.obj))
    (f : M ⟶ N) : krToTubeRep hM ⟶ krToTubeRep hN :=
  Paths.liftNatTrans
    (fun _ ↦ ModuleCat.ofHom (vertexComponentMap (Q := krQ) k f.hom.hom Kronecker.tgt))
    fun {u v} e ↦ by
      apply ModuleCat.hom_ext
      refine LinearMap.ext fun x ↦ ?_
      have heM : (((krToTubeRep hM).map e.toPath).hom :
          vertexComponent (Q := krQ) k M.obj Kronecker.tgt →ₗ[k] _) x = krShift hM x :=
        congrArg (fun φ : (krToTubeRep hM).obj ((Paths.of _).obj u) ⟶
            (krToTubeRep hM).obj ((Paths.of _).obj v) ↦ φ.hom x) (Paths.lift_toPath _ e)
      have heN : (((krToTubeRep hN).map e.toPath).hom :
          vertexComponent (Q := krQ) k N.obj Kronecker.tgt →ₗ[k] _)
            (vertexComponentMap (Q := krQ) k f.hom.hom Kronecker.tgt x) =
          krShift hN (vertexComponentMap (Q := krQ) k f.hom.hom Kronecker.tgt x) :=
        congrArg (fun φ : (krToTubeRep hN).obj ((Paths.of _).obj u) ⟶
            (krToTubeRep hN).obj ((Paths.of _).obj v) ↦
              φ.hom (vertexComponentMap (Q := krQ) k f.hom.hom Kronecker.tgt x))
          (Paths.lift_toPath _ e)
      change vertexComponentMap (Q := krQ) k f.hom.hom Kronecker.tgt
          (((krToTubeRep hM).map e.toPath).hom x) =
        ((krToTubeRep hN).map e.toPath).hom
          (vertexComponentMap (Q := krQ) k f.hom.hom Kronecker.tgt x)
      rw [heM, heN, krShift_naturality_apply hM hN f.hom x]

private noncomputable def krToTubeFunctor (k : Type u) [Field k] :
    (kroneckerTube k).FullSubcategory ⥤ TubeCat.{u} k 1 where
  obj := krToTubeObj
  map {M N} f := ObjectProperty.homMk (krToTubeHom M.property.choose N.property.choose f.hom)
  map_id M := by
    apply ObjectProperty.hom_ext; apply NatTrans.ext; funext v
    apply ModuleCat.hom_ext
    change vertexComponentMap (Q := krQ) k (LinearMap.id : M.obj.obj →ₗ[_] M.obj.obj)
      Kronecker.tgt = LinearMap.id
    exact vertexComponentMap_id (Q := krQ) k Kronecker.tgt
  map_comp {M N P} f g := by
    apply ObjectProperty.hom_ext; apply NatTrans.ext; funext v
    apply ModuleCat.hom_ext
    change vertexComponentMap (Q := krQ) k (g.hom.hom.hom.comp f.hom.hom.hom) Kronecker.tgt =
      (vertexComponentMap (Q := krQ) k g.hom.hom.hom Kronecker.tgt).comp
        (vertexComponentMap (Q := krQ) k f.hom.hom.hom Kronecker.tgt)
    exact vertexComponentMap_comp (Q := krQ) k g.hom.hom.hom f.hom.hom.hom Kronecker.tgt

private lemma krRepHom_tube_w {k : Type u} [Field k] {Y Z : TubeCat.{u} k 1} (g : Y ⟶ Z) :
    ∀ a : Fin 2,
      ![Y.obj.map cyclicOneStep, 𝟙 (Y.obj.obj p₀)] a ≫ g.hom.app p₀ =
        g.hom.app p₀ ≫ ![Z.obj.map cyclicOneStep, 𝟙 (Z.obj.obj p₀)] a := fun a ↦ by
  fin_cases a
  · exact g.hom.naturality cyclicOneStep
  · exact (Category.id_comp _).trans (Category.comp_id _).symm

private noncomputable def tubeToKrFunctor (k : Type u) [Field k] :
    TubeCat.{u} k 1 ⥤ (kroneckerTube k).FullSubcategory where
  obj Y := ⟨tubeCatToKrObj Y, mem_kroneckerTube_tubeCatToKrObj Y⟩
  map {Y Z} g := (kroneckerTube k).homMk <| (ModuleCat.finDimProp k (krAlg k)).homMk <|
    (quiverRepEquivalence.{u, 0, 0, u} k krQ).functor.map <|
      kroneckerRepHom (g.hom.app p₀) (g.hom.app p₀) (krRepHom_tube_w g)
  map_id Y := by
    apply (kroneckerTube k).hom_ext; apply (ModuleCat.finDimProp k (krAlg k)).hom_ext
    dsimp only [tubeCatToKrObj]
    exact (congrArg (quiverRepEquivalence.{u, 0, 0, u} k krQ).functor.map
      (krRep_hom_ext
        ((krRepHom_src _ _ _).trans (NatTrans.id_app Y.obj p₀).symm)
        ((krRepHom_tgt _ _ _).trans (NatTrans.id_app Y.obj p₀).symm))).trans
      ((quiverRepEquivalence.{u, 0, 0, u} k krQ).functor.map_id (tubeCatToKrRep Y))
  map_comp {Y Z W} f g := by
    apply (kroneckerTube k).hom_ext; apply (ModuleCat.finDimProp k (krAlg k)).hom_ext
    dsimp only [tubeCatToKrObj]
    exact (congrArg (quiverRepEquivalence.{u, 0, 0, u} k krQ).functor.map
      (krRep_hom_ext
        ((krRepHom_src _ _ _).trans
          (congrArg₂ (· ≫ ·) (krRepHom_src _ _ _).symm (krRepHom_src _ _ _).symm))
        ((krRepHom_tgt _ _ _).trans
          (congrArg₂ (· ≫ ·) (krRepHom_tgt _ _ _).symm (krRepHom_tgt _ _ _).symm)))).trans
      ((quiverRepEquivalence.{u, 0, 0, u} k krQ).functor.map_comp _ _)

private lemma eqToIso_counit_nat {C D : Type*} [Category* C] [Category* D]
    (E : D ≌ C) (G : C ⥤ D) (hG : E.inverse = G) {M N : C} (f : M ⟶ N) :
    f ≫ (eqToIso (show E.functor.obj (G.obj N) = (E.inverse ⋙ E.functor).obj N from by
      rw [hG]; rfl) ≪≫ E.counitIso.app N).inv =
      (eqToIso (show E.functor.obj (G.obj M) = (E.inverse ⋙ E.functor).obj M from by
        rw [hG]; rfl) ≪≫ E.counitIso.app M).inv ≫ E.functor.map (G.map f) := by
  subst hG; simp

private lemma eqToIso_unit_nat {C D : Type*} [Category* C] [Category* D]
    (E : D ≌ C) (G : C ⥤ D) (hG : E.inverse = G) {M N : D} (f : M ⟶ N) :
    G.map (E.functor.map f) ≫
      (eqToIso (show G.obj (E.functor.obj N) = (E.functor ⋙ E.inverse).obj N from by
        rw [hG]; rfl) ≪≫ (E.unitIso.app N).symm).hom =
      (eqToIso (show G.obj (E.functor.obj M) = (E.functor ⋙ E.inverse).obj M from by
        rw [hG]; rfl) ≪≫ (E.unitIso.app M).symm).hom ≫ f := by
  subst hG; simp

private noncomputable def kroneckerTubeUnitObjIso {k : Type u} [Field k]
    (M : (kroneckerTube k).FullSubcategory) :
    (quiverRepFunctor.{u, 0, 0, u} k krQ).obj M.obj.obj ≅ tubeCatToKrRep (krToTubeObj M) :=
  let G := quiverRepFunctor.{u, 0, 0, u} k krQ
  let h1 := M.property.choose
  let e_src : (G.obj M.obj.obj).obj srcP ≅ (tubeCatToKrRep (krToTubeObj M)).obj srcP :=
    (LinearEquiv.ofBijective (krArrow₁ M.obj.obj) h1).toModuleIso
  let e_tgt : (G.obj M.obj.obj).obj tgtP ≅ (tubeCatToKrRep (krToTubeObj M)).obj tgtP :=
    Iso.refl _
  kroneckerIso e_src e_tgt fun a : Fin 2 ↦ by
    have hGa : (G.obj M.obj.obj).map (Kronecker.arrowPath a) =
        ModuleCat.ofHom (pathMap (Q := krQ) k M.obj.obj (Kronecker.arrowPath a)) := rfl
    have hTa : (tubeCatToKrRep (krToTubeObj M)).map (Kronecker.arrowPath a) =
        ![(krToTubeObj M).obj.map cyclicOneStep, 𝟙 ((krToTubeObj M).obj.obj p₀)] a :=
      kroneckerRep_map_arrowPath _ _ _ a
    refine (congrArg (· ≫ e_tgt.hom) hGa).trans (.trans ?_ (congrArg (e_src.hom ≫ ·) hTa).symm)
    fin_cases a
    · apply ModuleCat.hom_ext; refine LinearMap.ext fun x ↦ ?_
      have hL : (((krToTubeObj M).obj.map cyclicOneStep).hom :
          vertexComponent (Q := krQ) k M.obj.obj Kronecker.tgt →ₗ[k] _)
            (krArrow₁ M.obj.obj x) = krShift h1 (krArrow₁ M.obj.obj x) :=
        congrArg (fun φ : (krToTubeRep h1).obj p₀ ⟶ (krToTubeRep h1).obj p₀ ↦
          φ.hom (krArrow₁ M.obj.obj x)) (Paths.lift_toPath _ cyclicOneArrow)
      change krArrow₀ M.obj.obj x =
        ((krToTubeObj M).obj.map cyclicOneStep).hom (krArrow₁ M.obj.obj x)
      rw [hL]
      exact (LinearMap.congr_fun (krShift_comp_krArrow₁ h1) x).symm
    · apply ModuleCat.hom_ext; refine LinearMap.ext fun x ↦ rfl

private lemma krUnitObjIso_src_apply {k : Type u} [Field k]
    (M : (kroneckerTube k).FullSubcategory)
    (x : vertexComponent (Q := krQ) k M.obj.obj Kronecker.src) :
    ((kroneckerTubeUnitObjIso M).hom.app srcP).hom x = krArrow₁ M.obj.obj x := by
  have h : (kroneckerTubeUnitObjIso M).hom.app srcP =
      (LinearEquiv.ofBijective (krArrow₁ M.obj.obj) M.property.choose).toModuleIso.hom := by
    dsimp only [kroneckerTubeUnitObjIso]; exact krIso_hom_src _ _ _
  exact ConcreteCategory.congr_hom h x

private lemma krUnitObjIso_tgt_apply {k : Type u} [Field k]
    (M : (kroneckerTube k).FullSubcategory)
    (x : vertexComponent (Q := krQ) k M.obj.obj Kronecker.tgt) :
    ((kroneckerTubeUnitObjIso M).hom.app tgtP).hom x = x := by
  have h : (kroneckerTubeUnitObjIso M).hom.app tgtP = (Iso.refl _).hom := by
    dsimp only [kroneckerTubeUnitObjIso]; exact krIso_hom_tgt _ _ _
  exact ConcreteCategory.congr_hom h x

private noncomputable def kroneckerTubeUnitIso (k : Type u) [Field k] :
    𝟭 (kroneckerTube k).FullSubcategory ≅ krToTubeFunctor k ⋙ tubeToKrFunctor k :=
  let E := quiverRepEquivalence.{u, 0, 0, u} k krQ
  let G := quiverRepFunctor.{u, 0, 0, u} k krQ
  let cIso : ∀ M : ModuleCat.{u} (krAlg k), E.functor.obj (G.obj M) ≅ M := fun M ↦
    eqToIso (show E.functor.obj (G.obj M) = (E.inverse ⋙ E.functor).obj M from by
      rw [quiverRepEquivalence_inverse.{u, 0, 0, u} k krQ]; rfl) ≪≫ E.counitIso.app M
  NatIso.ofComponents (fun M ↦ (kroneckerTube k).isoMk ((ModuleCat.finDimProp k (krAlg k)).isoMk
    ((cIso M.obj.obj).symm ≪≫ E.functor.mapIso (kroneckerTubeUnitObjIso M)))) fun {M N} f ↦ by
    apply (kroneckerTube k).hom_ext; apply (ModuleCat.finDimProp k (krAlg k)).hom_ext
    let K : tubeCatToKrRep (krToTubeObj M) ⟶ tubeCatToKrRep (krToTubeObj N) :=
      kroneckerRepHom (((krToTubeFunctor k).map f).hom.app p₀)
        (((krToTubeFunctor k).map f).hom.app p₀) (krRepHom_tube_w ((krToTubeFunctor k).map f))
    change f.hom.hom ≫ (cIso N.obj.obj).inv ≫ E.functor.map (kroneckerTubeUnitObjIso N).hom =
      ((cIso M.obj.obj).inv ≫ E.functor.map (kroneckerTubeUnitObjIso M).hom) ≫ E.functor.map K
    have hnat := eqToIso_counit_nat E G (quiverRepEquivalence_inverse k krQ) f.hom.hom
    dsimp only [cIso] at hnat ⊢
    rw [← Category.assoc f.hom.hom, hnat, Category.assoc, Category.assoc,
      ← E.functor.map_comp, ← E.functor.map_comp]
    refine congrArg (_ ≫ ·) (congrArg E.functor.map ?_)
    apply krRep_hom_ext
    · apply ModuleCat.hom_ext
      refine LinearMap.ext fun (x : vertexComponent (Q := krQ) k M.obj.obj Kronecker.src) ↦ ?_
      have h1 := congrArg ((kroneckerTubeUnitObjIso N).hom.app srcP).hom
        (eval_quiverRepFunctor_map_apply f.hom.hom Kronecker.src x)
      have h2 := krUnitObjIso_src_apply N
        (vertexComponentMap (Q := krQ) k f.hom.hom.hom Kronecker.src x)
      have h3 := (krArrow₁_naturality_apply f.hom.hom x).symm
      have h4 := (ConcreteCategory.congr_hom
        (krRepHom_src (((krToTubeFunctor k).map f).hom.app p₀)
          (((krToTubeFunctor k).map f).hom.app p₀)
          (krRepHom_tube_w ((krToTubeFunctor k).map f))) (krArrow₁ M.obj.obj x)).symm
      have h5 := congrArg (K.app srcP).hom (krUnitObjIso_src_apply M x).symm
      exact (((h1.trans h2).trans h3).trans h4).trans h5
    · apply ModuleCat.hom_ext
      refine LinearMap.ext fun (x : vertexComponent (Q := krQ) k M.obj.obj Kronecker.tgt) ↦ ?_
      have h1 := congrArg ((kroneckerTubeUnitObjIso N).hom.app tgtP).hom
        (eval_quiverRepFunctor_map_apply f.hom.hom Kronecker.tgt x)
      have h2 := krUnitObjIso_tgt_apply N
        (vertexComponentMap (Q := krQ) k f.hom.hom.hom Kronecker.tgt x)
      have h3 := (ConcreteCategory.congr_hom
        (krRepHom_tgt (((krToTubeFunctor k).map f).hom.app p₀)
          (((krToTubeFunctor k).map f).hom.app p₀)
          (krRepHom_tube_w ((krToTubeFunctor k).map f))) x).symm
      have h4 := congrArg (K.app tgtP).hom (krUnitObjIso_tgt_apply M x).symm
      exact ((h1.trans h2).trans h3).trans h4

private noncomputable def krToTubeCompIso0 {k : Type u} [Field k] (Y : TubeCat.{u} k 1)
    (v : CyclicQuiver 1) :
    ((krToTubeFunctor k).obj ((tubeToKrFunctor k).obj Y)).obj.obj ((Paths.of _).obj v) ≅
      Y.obj.obj p₀ :=
  (tubeCatToKrIso Y).app tgtP

private noncomputable def kroneckerTubeCounitIso (k : Type u) [Field k] :
    tubeToKrFunctor k ⋙ krToTubeFunctor k ≅ 𝟭 (TubeCat.{u} k 1) :=
  let E := quiverRepEquivalence.{u, 0, 0, u} k krQ
  let G := quiverRepFunctor.{u, 0, 0, u} k krQ
  let compIso (Y : TubeCat.{u} k 1) (v : CyclicQuiver 1) :
      ((krToTubeFunctor k).obj ((tubeToKrFunctor k).obj Y)).obj.obj ((Paths.of _).obj v) ≅
        Y.obj.obj ((Paths.of _).obj v) :=
    krToTubeCompIso0 Y v ≪≫
      eqToIso (congrArg (fun u ↦ Y.obj.obj ((Paths.of _).obj u))
        (cyclicQuiver_one_subsingleton c₀ v))
  let objIso (Y : TubeCat.{u} k 1) :
      (krToTubeFunctor k).obj ((tubeToKrFunctor k).obj Y) ≅ Y :=
    (isTubeNilpotent k 1).isoMk (Paths.liftNatIso (compIso Y) fun {u v} e ↦ by
      have hu := cyclicQuiver_one_subsingleton u c₀
      have hv := cyclicQuiver_one_subsingleton v c₀
      subst hu; subst hv
      have hep : (e.toPath : p₀ ⟶ p₀) = cyclicOneStep :=
        congrArg _root_.Quiver.Hom.toPath (Subsingleton.elim e cyclicOneArrow)
      have hL : ((krToTubeFunctor k).obj ((tubeToKrFunctor k).obj Y)).obj.map e.toPath =
          ModuleCat.ofHom (krShift (mem_kroneckerTube_tubeCatToKrObj Y).choose) :=
        Paths.lift_toPath _ e
      rw [hL, hep]
      apply ModuleCat.hom_ext; refine LinearMap.ext fun y ↦ ?_
      let φt := ((tubeCatToKrIso Y).app tgtP).toLinearEquiv
      let φs := ((tubeCatToKrIso Y).app srcP).toLinearEquiv
      let h1 := (mem_kroneckerTube_tubeCatToKrObj Y).choose
      obtain ⟨x, rfl⟩ := h1.2 y
      have h1_comm := ConcreteCategory.congr_hom
        ((tubeCatToKrIso Y).hom.naturality (Kronecker.arrowPath (1 : Fin 2))) x
      have h0_comm := ConcreteCategory.congr_hom
        ((tubeCatToKrIso Y).hom.naturality (Kronecker.arrowPath (0 : Fin 2))) x
      have hsh := LinearMap.congr_fun (krShift_comp_krArrow₁ h1) x
      dsimp only [LinearMap.comp_apply] at hsh
      change φt ((krShift h1) (krArrow₁ (tubeCatToKrObj Y).obj x)) =
        (Y.obj.map cyclicOneStep).hom (φt (krArrow₁ (tubeCatToKrObj Y).obj x))
      rw [hsh]
      have h1' : φt (krArrow₁ (tubeCatToKrObj Y).obj x) = φs x := by
        dsimp only [φt, φs, tubeCatToKrRep] at h1_comm ⊢
        rw [kroneckerRep_map_arrowPath] at h1_comm
        exact h1_comm
      have h0' : φt (krArrow₀ (tubeCatToKrObj Y).obj x) =
          (Y.obj.map cyclicOneStep).hom (φs x) := by
        dsimp only [φt, φs, tubeCatToKrRep] at h0_comm ⊢
        rw [kroneckerRep_map_arrowPath] at h0_comm
        exact h0_comm
      rw [h0', h1'])
  NatIso.ofComponents objIso fun {Y Z} g ↦ by
    apply (isTubeNilpotent k 1).hom_ext; apply NatTrans.ext; funext (v : CyclicQuiver 1)
    have hv := cyclicQuiver_one_subsingleton v c₀
    subst hv
    let K : tubeCatToKrRep Y ⟶ tubeCatToKrRep Z :=
      kroneckerRepHom (g.hom.app p₀) (g.hom.app p₀) (krRepHom_tube_w g)
    have hnat := congrArg (fun nt : G.obj (E.functor.obj (tubeCatToKrRep Y)) ⟶ tubeCatToKrRep Z ↦
      nt.app tgtP) (eqToIso_unit_nat E G (quiverRepEquivalence_inverse k krQ) K)
    change ((krToTubeFunctor k).map ((tubeToKrFunctor k).map g)).hom.app p₀ ≫
        (objIso Z).hom.hom.app p₀ =
      (objIso Y).hom.hom.app p₀ ≫ g.hom.app p₀
    have hLHS : ((krToTubeFunctor k).map ((tubeToKrFunctor k).map g)).hom.app p₀ =
        (G.map (E.functor.map K)).app tgtP := by
      change ModuleCat.ofHom (vertexComponentMap (Q := krQ) k (E.functor.map K).hom Kronecker.tgt) =
        _
      rw [eval_quiverRepFunctor_map]
    have hObj (W : TubeCat.{u} k 1) :
        (objIso W).hom.hom.app p₀ = (tubeCatToKrIso W).hom.app tgtP := by
      dsimp only [objIso, compIso, krToTubeCompIso0]
      change ((tubeCatToKrIso W).app tgtP).hom ≫
        (eqToIso (rfl : W.obj.obj p₀ = W.obj.obj p₀)).hom = _
      exact Category.comp_id _
    rw [hLHS, hObj Z, hObj Y]
    have hK_tgt : K.app tgtP = g.hom.app p₀ := krRepHom_tgt _ _ _
    rw [← hK_tgt]
    change (G.map (E.functor.map K) ≫ (tubeCatToKrIso Z).hom).app tgtP =
      ((tubeCatToKrIso Y).hom ≫ K).app tgtP
    exact hnat

/-- Explicit category equivalence `(kroneckerTube k).FullSubcategory ≌ TubeCat k 1`. -/
noncomputable def kroneckerTubeEquivTubeCat (k : Type u) [Field k] :
    (kroneckerTube k).FullSubcategory ≌ TubeCat.{u} k 1 :=
  CategoryTheory.Equivalence.mk (krToTubeFunctor k) (tubeToKrFunctor k)
    (kroneckerTubeUnitIso k) (kroneckerTubeCounitIso k)

private lemma krTube_indec_iff {k : Type u} [Field k] {M : (kroneckerTube k).FullSubcategory} :
    Indecomposable M ↔ Indecomposable M.obj := by
  have hzero : IsZero M ↔ IsZero M.obj :=
    (IsZero.iff_id_eq_zero M).trans
      ⟨fun h ↦ (IsZero.iff_id_eq_zero M.obj).mpr (congrArg (·.hom) h),
       fun h ↦ (kroneckerTube k).hom_ext ((IsZero.iff_id_eq_zero M.obj).mp h)⟩
  rw [indecomposable_iff_idempotent_eq_zero_or_id, indecomposable_iff_idempotent_eq_zero_or_id,
    hzero]
  exact and_congr_right fun _ ↦ ⟨fun h e he ↦
    (h ((kroneckerTube k).homMk e) ((kroneckerTube k).hom_ext he)).imp
      (congrArg InducedCategory.Hom.hom) (congrArg InducedCategory.Hom.hom),
    fun h e he ↦ (h e.hom (congrArg (·.hom) he)).imp
      (kroneckerTube k).hom_ext (kroneckerTube k).hom_ext⟩

/-- Every object of `kroneckerTube k` has Kronecker defect `0`. -/
theorem kroneckerTube_defect_eq_zero {k : Type u} [Field k]
    {M : (ModuleCat.finDimProp k (pathAlgebra k (Kronecker (Fin 2)))).FullSubcategory}
    (hM : kroneckerTube k M) : kroneckerDefect M.obj = 0 := by
  obtain ⟨h1, _⟩ := hM
  have hfr := (LinearEquiv.ofBijective _ h1).finrank_eq
  rw [kroneckerDefect_def, kroneckerDimSrc_eq_finrank, kroneckerDimTgt_eq_finrank, hfr, sub_self]

/-- Every object of `kroneckerTube k` lies in `regularClass k` over the Kronecker quiver. -/
theorem kroneckerTube_le_regularClass (k : Type u) [Field k] :
    kroneckerTube k ≤ regularClass k (pathAlgebra k (Kronecker (Fin 2))) := fun M hM ↦ by
  have := kroneckerTube_isStableUnderRetracts k
  obtain ⟨n, A, hInd, ⟨e⟩⟩ := IsKrullSchmidt.exists_iso_biproduct M
  have hA : ∀ i, isRegularIndec k (krAlg k) (A i) := fun i ↦ by
    have hiA : Indecomposable (A i) :=
      (IsKrullSchmidt.indecomposable_iff_isLocalRing_end _).mpr (hInd i)
    have hAiTube : kroneckerTube k (A i) :=
      (kroneckerTube k).prop_of_retract ⟨biproduct.ι A i ≫ e.inv, e.hom ≫ biproduct.π A i, by
        simp⟩ hM
    exact (isRegularIndec_kronecker_iff (A i)).mpr ⟨hiA, kroneckerTube_defect_eq_zero hAiTube⟩
  exact (regularClass k (krAlg k)).prop_of_iso e.symm (biproduct_mem_addClosure A hA)

/-- The regular simple module `S_∞` in `kroneckerTube k`, obtained as the image of
`tubeIndec k 1 0 0` under `(kroneckerTubeEquivTubeCat k).inverse`. -/
@[expose] noncomputable def kroneckerTubeSimple (k : Type u) [Field k] :
    (ModuleCat.finDimProp k (pathAlgebra k (Kronecker (Fin 2)))).FullSubcategory :=
  ((kroneckerTubeEquivTubeCat k).inverse.obj (tubeIndec k 1 0 0)).obj

/-- Definition of `kroneckerTubeSimple k` as the inverse image of `tubeIndec k 1 0 0`. -/
@[simp] theorem kroneckerTubeSimple_def (k : Type u) [Field k] :
    ((kroneckerTubeEquivTubeCat k).inverse.obj (tubeIndec k 1 0 0)).obj =
      kroneckerTubeSimple k := rfl

/-- `kroneckerTubeSimple k` belongs to `kroneckerTube k`. -/
theorem kroneckerTubeSimple_mem (k : Type u) [Field k] :
    kroneckerTube k (kroneckerTubeSimple k) :=
  ((kroneckerTubeEquivTubeCat k).inverse.obj (tubeIndec k 1 0 0)).2

/-- `kroneckerTubeSimple k` has dimension vector `(1, 1)`. -/
theorem kroneckerTubeSimple_dim (k : Type u) [Field k] :
    kroneckerDimSrc (kroneckerTubeSimple k).obj = 1 ∧
      kroneckerDimTgt (kroneckerTubeSimple k).obj = 1 := by
  have hsum := sum_finrank_tubeIndec (k := k) (r := 1) 0 0
  have hcard1 : (Finset.univ : Finset (CyclicQuiver 1)) = {c₀} := by
    ext v; simp [cyclicQuiver_one_subsingleton v c₀]
  rw [hcard1, Finset.sum_singleton] at hsum
  norm_num at hsum
  have h00 : Module.finrank k ((tubeIndec k 1 0 0).obj.obj p₀) = 1 := hsum
  have hd := dimVector_eq_of_iso (tubeCatToKrIso (tubeIndec k 1 0 0))
  refine ⟨?_, ?_⟩
  · change dimVector
      ((quiverRepFunctor k krQ).obj (tubeCatToKrObj (tubeIndec k 1 0 0)).obj) .src = 1
    rw [congrFun hd .src, dimVector_apply]; exact h00
  · change dimVector
      ((quiverRepFunctor k krQ).obj (tubeCatToKrObj (tubeIndec k 1 0 0)).obj) .tgt = 1
    rw [congrFun hd .tgt, dimVector_apply]; exact h00

/-- `kroneckerTubeSimple k` is indecomposable. -/
theorem kroneckerTubeSimple_indec (k : Type u) [Field k] :
    Indecomposable (kroneckerTubeSimple k) := by
  have hiTube : Indecomposable (tubeIndec.{u} k 1 0 0) := indecomposable_tubeIndec (le_refl 0)
  have hTubeK := ((kroneckerTubeEquivTubeCat k).inverse.indecomposable_obj_of_map_bijective
    hiTube ((kroneckerTubeEquivTubeCat k).fullyFaithfulInverse.map_bijective _ _))
  exact krTube_indec_iff.mp hTubeK

/-- `End(kroneckerTubeSimple k) ≅ k` has dimension `1`. -/
theorem finrank_hom_kroneckerTubeSimple (k : Type u) [Field k] :
    Module.finrank k ((kroneckerTubeSimple k).obj ⟶ (kroneckerTubeSimple k).obj) = 1 := by
  let S := kroneckerTubeSimple k
  let V := vertexComponent (Q := krQ) k S.obj Kronecker.tgt
  have hV1 : Module.finrank k V = 1 := by
    have h := (kroneckerTubeSimple_dim k).2
    rwa [kroneckerDimTgt_eq_finrank] at h
  have : FiniteDimensional k V := Module.finite_of_finrank_eq_succ hV1
  have hEnd1 : Module.finrank k (V →ₗ[k] V) = 1 := by
    rw [Module.finrank_linearMap, hV1, one_mul]
  let φ : (S.obj ⟶ S.obj) →ₗ[k] (V →ₗ[k] V) :=
    { toFun := fun f ↦ vertexComponentMap (Q := krQ) k f.hom Kronecker.tgt
      map_add' := fun f g ↦ LinearMap.ext fun x ↦ Subtype.ext <| by
        rw [coe_vertexComponentMap_apply]
        simp [coe_vertexComponentMap_apply]
      map_smul' := fun c f ↦ LinearMap.ext fun x ↦ Subtype.ext <| by
        rw [coe_vertexComponentMap_apply]
        simp [coe_vertexComponentMap_apply] }
  have hφ_inj : Function.Injective φ := fun f g hfg ↦ by
    apply (quiverRepFunctor k krQ).map_injective
    apply kroneckerRep_hom_ext
    · change ((quiverRepFunctor k krQ).map f).app srcP = ((quiverRepFunctor k krQ).map g).app srcP
      rw [eval_quiverRepFunctor_map, eval_quiverRepFunctor_map]
      apply ModuleCat.hom_ext; refine LinearMap.ext fun x ↦ ?_
      apply (kroneckerTube_bijective_arrow1 (kroneckerTubeSimple_mem k)).1
      change krArrow₁ S.obj
          ((ModuleCat.ofHom (vertexComponentMap (Q := krQ) k f.hom Kronecker.src)).hom x) =
        krArrow₁ S.obj
          ((ModuleCat.ofHom (vertexComponentMap (Q := krQ) k g.hom Kronecker.src)).hom x)
      rw [ModuleCat.hom_ofHom, ModuleCat.hom_ofHom, ← krArrow₁_naturality_apply f x,
        ← krArrow₁_naturality_apply g x]
      exact congrArg (· (krArrow₁ S.obj x)) hfg
    · change ((quiverRepFunctor k krQ).map f).app tgtP = ((quiverRepFunctor k krQ).map g).app tgtP
      rw [eval_quiverRepFunctor_map, eval_quiverRepFunctor_map]
      exact ModuleCat.hom_ext hfg
  have : Module.Finite k (S.obj ⟶ S.obj) := Module.Finite.of_injective φ hφ_inj
  have hle : Module.finrank k (S.obj ⟶ S.obj) ≤ 1 :=
    (LinearMap.finrank_le_finrank_of_injective hφ_inj).trans hEnd1.le
  have hnt : Nontrivial (S.obj ⟶ S.obj) :=
    ⟨⟨𝟙 _, 0, fun h0 ↦ (kroneckerTubeSimple_indec k).1 ((IsZero.iff_id_eq_zero S).mpr (fm_ext h0))⟩⟩
  have hpos : 0 < Module.finrank k (S.obj ⟶ S.obj) := Module.finrank_pos
  exact Nat.le_antisymm hle hpos

private lemma linearMap_zero_or_bijective_of_dim_one {k : Type u} [Field k] {V W : Type u}
    [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    (hV : Module.finrank k V = 1) (hW : Module.finrank k W = 1) (L : V →ₗ[k] W) :
    L = 0 ∨ Function.Bijective L := by
  by_cases h0 : L = 0
  · exact Or.inl h0
  · right
    have hVfd : FiniteDimensional k V := Module.finite_of_finrank_eq_succ hV
    have hWfd : FiniteDimensional k W := Module.finite_of_finrank_eq_succ hW
    have hker : LinearMap.ker L = ⊥ := by
      have hsum := LinearMap.finrank_range_add_finrank_ker L
      have hr : LinearMap.range L ≠ ⊥ := fun hr ↦ h0 (LinearMap.range_eq_bot.mp hr)
      have hrpos : 0 < Module.finrank k (LinearMap.range L) := by
        by_contra hle
        exact hr (Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_not_pos hle))
      have hrle : Module.finrank k (LinearMap.range L) ≤ 1 :=
        hW ▸ Submodule.finrank_le (LinearMap.range L)
      have hker0 : Module.finrank k (LinearMap.ker L) = 0 := by omega
      exact Submodule.finrank_eq_zero.mp hker0
    have hinj : Function.Injective L := LinearMap.ker_eq_bot.mp hker
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (hV.trans hW.symm)).mp
      hinj⟩

private lemma not_both_krArrow_zero_of_indec_dim_one_one {k : Type u} [Field k]
    {M : ModuleCat.{u} (krAlg k)} (hiM : Indecomposable M)
    (hs : kroneckerDimSrc M = 1) (ht : kroneckerDimTgt M = 1) :
    ¬ (krArrow₀ M = 0 ∧ krArrow₁ M = 0) := by
  rintro ⟨h0, h1⟩
  let G := quiverRepFunctor.{u, 0, 0, u} k krQ
  let R := G.obj M
  have hw : ∀ a : Fin 2,
      R.map (Kronecker.arrowPath a) ≫ (0 : R.obj (Kronecker.tgt : Paths krQ) ⟶ _) =
        𝟙 (R.obj (Kronecker.src : Paths krQ)) ≫ R.map (Kronecker.arrowPath a) := fun a ↦ by
    apply ModuleCat.hom_ext
    refine LinearMap.ext fun (x : vertexComponent (Q := krQ) k M Kronecker.src) ↦ ?_
    fin_cases a
    · exact (LinearMap.congr_fun h0 x).symm
    · exact (LinearMap.congr_fun h1 x).symm
  let e : R ⟶ R := kroneckerHom (𝟙 (R.obj (Kronecker.src : Paths krQ))) 0 hw
  have hes : e.app (Kronecker.src : Paths krQ) = 𝟙 _ := kroneckerHom_app_src _ _ _
  have het : e.app (Kronecker.tgt : Paths krQ) = 0 := kroneckerHom_app_tgt _ _ _
  have hidem : e ≫ e = e := by
    apply kroneckerRep_hom_ext
    · calc (e ≫ e).app (Kronecker.src : Paths krQ) = e.app _ ≫ e.app _ := rfl
        _ = 𝟙 _ ≫ 𝟙 _ := congrArg₂ (· ≫ ·) hes hes
        _ = 𝟙 _ := Category.id_comp _
        _ = e.app _ := hes.symm
    · calc (e ≫ e).app (Kronecker.tgt : Paths krQ) = e.app _ ≫ e.app _ := rfl
        _ = 0 ≫ 0 := congrArg₂ (· ≫ ·) het het
        _ = 0 := Limits.zero_comp
        _ = e.app _ := het.symm
  have hiR : Indecomposable R := G.indecomposable_obj_of_map_bijective hiM
    ((Functor.FullyFaithful.ofFullyFaithful G).map_bijective _ _)
  rcases (indecomposable_iff_idempotent_eq_zero_or_id.mp hiR).2 e hidem with hz | hid
  · have h_src : 𝟙 (R.obj (Kronecker.src : Paths krQ)) = 0 :=
      hes.symm.trans (congrArg (fun g : R ⟶ R ↦ g.app (Kronecker.src : Paths krQ)) hz)
    have hsub : Subsingleton (vertexComponent (Q := krQ) k M Kronecker.src) :=
      ModuleCat.subsingleton_of_isZero ((IsZero.iff_id_eq_zero _).mpr h_src)
    have h0' : kroneckerDimSrc M = 0 := by
      rw [kroneckerDimSrc_eq_finrank]; exact Module.finrank_zero_of_subsingleton
    omega
  · have h_tgt : (0 : R.obj (Kronecker.tgt : Paths krQ) ⟶ _) = 𝟙 _ :=
      het.symm.trans (congrArg (fun g : R ⟶ R ↦ g.app (Kronecker.tgt : Paths krQ)) hid)
    have hsub : Subsingleton (vertexComponent (Q := krQ) k M Kronecker.tgt) :=
      ModuleCat.subsingleton_of_isZero ((IsZero.iff_id_eq_zero _).mpr h_tgt.symm)
    have h0' : kroneckerDimTgt M = 0 := by
      rw [kroneckerDimTgt_eq_finrank]; exact Module.finrank_zero_of_subsingleton
    omega

private lemma isIso_of_ne_zero_dim_one_one {k : Type u} [Field k] {M N : ModuleCat.{u} (krAlg k)}
    (hiM : Indecomposable M) (hiN : Indecomposable N)
    (hsM : kroneckerDimSrc M = 1) (htM : kroneckerDimTgt M = 1)
    (hsN : kroneckerDimSrc N = 1) (htN : kroneckerDimTgt N = 1)
    {f : M ⟶ N} (hf : f ≠ 0) : IsIso f := by
  let G := quiverRepFunctor.{u, 0, 0, u} k krQ
  let fs := vertexComponentMap (Q := krQ) k f.hom Kronecker.src
  let ft := vertexComponentMap (Q := krQ) k f.hom Kronecker.tgt
  have hsM' : Module.finrank k (vertexComponent (Q := krQ) k M Kronecker.src) = 1 := by
    rwa [← kroneckerDimSrc_eq_finrank]
  have htM' : Module.finrank k (vertexComponent (Q := krQ) k M Kronecker.tgt) = 1 := by
    rwa [← kroneckerDimTgt_eq_finrank]
  have hsN' : Module.finrank k (vertexComponent (Q := krQ) k N Kronecker.src) = 1 := by
    rwa [← kroneckerDimSrc_eq_finrank]
  have htN' : Module.finrank k (vertexComponent (Q := krQ) k N Kronecker.tgt) = 1 := by
    rwa [← kroneckerDimTgt_eq_finrank]
  have hfs_cases := linearMap_zero_or_bijective_of_dim_one hsM' hsN' fs
  have hft_cases := linearMap_zero_or_bijective_of_dim_one htM' htN' ft
  have hfs_ne : fs ≠ 0 := fun h0 ↦ by
    rcases hft_cases with h0' | hbij
    · apply hf; apply G.map_injective; apply krRep_hom_ext
      · rw [eval_quiverRepFunctor_map, eval_quiverRepFunctor_map]
        apply ModuleCat.hom_ext
        have hz : vertexComponentMap (Q := krQ) k (0 : M ⟶ N).hom Kronecker.src = 0 :=
          LinearMap.ext fun _ ↦ Subtype.ext <| by
            rw [coe_vertexComponentMap_apply, ModuleCat.hom_zero]; rfl
        rw [hz]; exact h0
      · rw [eval_quiverRepFunctor_map, eval_quiverRepFunctor_map]
        apply ModuleCat.hom_ext
        have hz : vertexComponentMap (Q := krQ) k (0 : M ⟶ N).hom Kronecker.tgt = 0 :=
          LinearMap.ext fun _ ↦ Subtype.ext <| by
            rw [coe_vertexComponentMap_apply, ModuleCat.hom_zero]; rfl
        rw [hz]; exact h0'
    · apply not_both_krArrow_zero_of_indec_dim_one_one hiM hsM htM
      constructor <;> refine LinearMap.ext fun x ↦ ?_
      · apply hbij.1
        have hn := krArrow₀_naturality_apply f x
        change ft (krArrow₀ M x) = krArrow₀ N (fs x) at hn
        rw [hn, h0]; simp
      · apply hbij.1
        have hn := krArrow₁_naturality_apply f x
        change ft (krArrow₁ M x) = krArrow₁ N (fs x) at hn
        rw [hn, h0]; simp
  have hfs_bij : Function.Bijective fs := hfs_cases.resolve_left hfs_ne
  have hft_ne : ft ≠ 0 := fun h0 ↦ by
    apply not_both_krArrow_zero_of_indec_dim_one_one hiN hsN htN
    constructor <;> refine LinearMap.ext fun y ↦ ?_
    · obtain ⟨x, rfl⟩ := hfs_bij.2 y
      have hn := krArrow₀_naturality_apply f x
      change ft (krArrow₀ M x) = krArrow₀ N (fs x) at hn
      rw [← hn, h0]; simp
    · obtain ⟨x, rfl⟩ := hfs_bij.2 y
      have hn := krArrow₁_naturality_apply f x
      change ft (krArrow₁ M x) = krArrow₁ N (fs x) at hn
      rw [← hn, h0]; simp
  have hft_bij : Function.Bijective ft := hft_cases.resolve_left hft_ne
  have happ : ∀ v : krQ, IsIso ((G.map f).app ((Paths.of krQ).obj v)) := fun v ↦ by
    rw [eval_quiverRepFunctor_map]
    cases v
    · exact (LinearEquiv.ofBijective fs hfs_bij).toModuleIso.isIso_hom
    · exact (LinearEquiv.ofBijective ft hft_bij).toModuleIso.isIso_hom
  have : ∀ v : Paths krQ, IsIso ((G.map f).app v) := happ
  have : IsIso (G.map f) := NatIso.isIso_of_isIso_app (G.map f)
  exact isIso_of_reflects_iso f G

/-- `τ (kroneckerTubeSimple k) ≅ kroneckerTubeSimple k`. -/
theorem kroneckerTubeSimple_nonempty_iso_tau (k : Type u) [Field k] :
    Nonempty (arTransObj k (kroneckerTubeSimple k).obj ≅ (kroneckerTubeSimple k).obj) := by
  let S := kroneckerTubeSimple k
  have hiS : Indecomposable S.obj := (finMod_indec_iff S).mp (kroneckerTubeSimple_indec k)
  have hRegS : isRegularIndec k (krAlg k) S :=
    (isRegularIndec_kronecker_iff S).mpr
      ⟨kroneckerTubeSimple_indec k, kroneckerTube_defect_eq_zero (kroneckerTubeSimple_mem k)⟩
  have hnP : ¬ Projective S.obj := fun hp ↦
    ((isRegularIndec_iff k (krAlg k) S).mp hRegS).2.1
      ((isPreprojectiveIndec_iff k (krAlg k) S).mpr ⟨kroneckerTubeSimple_indec k, 0, hp⟩)
  have hiτ : Indecomposable (arTransObj k S.obj) :=
    (indecomposable_arTransObj_iff k S.obj hiS).mpr hnP
  obtain ⟨hsS, htS⟩ := kroneckerTubeSimple_dim k
  obtain ⟨hsτ, htτ⟩ := kroneckerDim_arTransObj S.obj hiS hnP
  have hsS' : kroneckerDimSrc S.obj = 1 := hsS
  have htS' : kroneckerDimTgt S.obj = 1 := htS
  have hsτ' : kroneckerDimSrc (arTransObj k S.obj) = 1 := by
    rw [hsS', htS'] at hsτ; omega
  have htτ' : kroneckerDimTgt (arTransObj k S.obj) = 1 := by
    rw [hsS', htS'] at htτ; omega
  let G := quiverRepFunctor.{u, 0, 0, u} k krQ
  have hfdG : IsFinDim k krQ (G.obj S.obj) :=
    isFinDim_quiverRepFunctor_obj k krQ S.obj inferInstance
  have heul := eulerForm_eq_finrank_hom_sub_finrank_ext_one.{u, 0, 0, u} hfdG hfdG
  have hd0 : (fun v ↦ (dimVector (G.obj S.obj) v : ℤ)) .src =
      (fun v ↦ (dimVector (G.obj S.obj) v : ℤ)) .tgt := by
    change (kroneckerDimSrc S.obj : ℤ) = kroneckerDimTgt S.obj
    dsimp only [S]; rw [hsS, htS]
  have heul0 : eulerForm krQ (fun v ↦ (dimVector (G.obj S.obj) v : ℤ))
      (fun v ↦ (dimVector (G.obj S.obj) v : ℤ)) = 0 := by
    rw [← TauCeti.titsForm_def]
    exact (TauCeti.Quiver.Kronecker.titsForm_eq_zero_iff (A := Fin 2)
      (Fintype.card_fin 2) _).mpr hd0
  have hhom1 : Module.finrank k (G.obj S.obj ⟶ G.obj S.obj) = 1 :=
    (G.homLinearEquiv k S.obj S.obj).symm.finrank_eq.trans (finrank_hom_kroneckerTubeSimple k)
  have hextG1 : Module.finrank k (Ext.{u} (G.obj S.obj) (G.obj S.obj) 1) = 1 := by omega
  have hext1 : Module.finrank k (Ext.{u} S.obj S.obj 1) = 1 :=
    ((LinearEquiv.ofBijective (G.mapExtLinearMap k S.obj S.obj 1)
      (G.mapExt_bijective_of_preservesProjectiveObjects S.obj S.obj 1)).finrank_eq).trans hextG1
  have := instIsHereditaryPathAlgebra k krQ
  have hdual : Module.finrank k (S.obj ⟶ arTransObj k S.obj) = 1 := by
    have : FiniteDimensional k (Ext.{u} (G.obj S.obj) (G.obj S.obj) 1) :=
      finiteDimensional_ext_one.{u, 0, 0, u} hfdG hfdG
    have : FiniteDimensional k (Ext.{u} S.obj S.obj 1) :=
      (LinearEquiv.ofBijective (G.mapExtLinearMap k S.obj S.obj 1)
        (G.mapExt_bijective_of_preservesProjectiveObjects S.obj S.obj 1)).symm.finiteDimensional
    exact (hereditaryARExtDualEquiv k S.obj S.obj).finrank_eq.trans
      ((Subspace.dual_finrank_eq).trans hext1)
  have hnt : Nontrivial (S.obj ⟶ arTransObj k S.obj) := Module.nontrivial_of_finrank_eq_succ hdual
  obtain ⟨f, hf⟩ := exists_ne (0 : S.obj ⟶ arTransObj k S.obj)
  have : IsIso f := isIso_of_ne_zero_dim_one_one hiS hiτ hsS htS hsτ' htτ' hf
  exact ⟨(asIso f).symm⟩

/-- `τ⁻¹ (kroneckerTubeSimple k) ≅ kroneckerTubeSimple k`. -/
theorem kroneckerTubeSimple_nonempty_iso_tauInv (k : Type u) [Field k] :
    Nonempty (arInvTransObj k (kroneckerTubeSimple k).obj ≅ (kroneckerTubeSimple k).obj) := by
  let S := kroneckerTubeSimple k
  have hiS : Indecomposable S.obj := (finMod_indec_iff S).mp (kroneckerTubeSimple_indec k)
  have hRegS : isRegularIndec k (krAlg k) S :=
    (isRegularIndec_kronecker_iff S).mpr
      ⟨kroneckerTubeSimple_indec k, kroneckerTube_defect_eq_zero (kroneckerTubeSimple_mem k)⟩
  have hnP : ¬ Projective S.obj := fun hp ↦
    ((isRegularIndec_iff k (krAlg k) S).mp hRegS).2.1
      ((isPreprojectiveIndec_iff k (krAlg k) S).mpr ⟨kroneckerTubeSimple_indec k, 0, hp⟩)
  obtain ⟨e1⟩ := kroneckerTubeSimple_nonempty_iso_tau k
  obtain ⟨e2⟩ := nonempty_iso_arInvTransObj_of_iso k e1
  obtain ⟨e3⟩ := nonempty_iso_arInvTransObj_arTransObj k S.obj hiS hnP
  exact ⟨e2.symm ≪≫ e3⟩

end KroneckerTubeDef

end RepresentationTheory.Quiver
