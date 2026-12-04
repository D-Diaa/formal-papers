module

public import PaperLib.AlgebraicGeometry.FiniteEtale.ExactBaseChange
public import PaperLib.CategoryTheory.Galois.Correspondence
public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.FieldTheory.Galois.Infinite
public import Mathlib.FieldTheory.Galois.Profinite
public import Mathlib.FieldTheory.SeparableClosure
public import TauCeti.AlgebraicGeometry.FiniteEtale.Galois.FundamentalGroup
public import TauCeti.AlgebraicGeometry.Morphisms.Dominant
public import TauCeti.AlgebraicGeometry.Scheme.GenericPoint
public import TauCeti.AlgebraicGeometry.Scheme.Normal

import PaperLib.CategoryTheory.Galois.GaloisClosure
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.AlgebraicGeometry.Properties
import Mathlib.RingTheory.Etale.Field
import TauCeti.AlgebraicGeometry.IrreducibleOfConnectedDomainStalk
import TauCeti.AlgebraicGeometry.Morphisms.Etale.Normal
import TauCeti.AlgebraicGeometry.Morphisms.LocallyQuasiFinite
import TauCeti.FieldTheory.Galois.Quotient
import TauCeti.RingTheory.Etale.Field

/-!
# Generic-Fiber Computation of the Étale Fundamental Group of Normal Schemes

This module establishes Grothendieck's SGA1 generic-fiber computation of the étale fundamental group
of a locally Noetherian normal integral scheme `X` directly on `TauCeti.FiniteEtaleScheme` and
`TauCeti.FiniteEtaleScheme.fiber`:

1. **Normality, integrality, dominance, and surjectivity of connected finite étale covers**:
   étale morphisms preserve normality (`isNormalScheme_of_etale`), connected locally Noetherian
   normal schemes are integral (`isIntegral_of_connectedSpace_of_isNormalScheme`), and every
   connected finite étale cover of a locally Noetherian normal (integral) scheme is integral,
   dominant, and surjective (`isIntegral_of_isConnected_of_isNormalScheme`,
   `isDominant_of_isConnected_of_isNormalScheme`, `surjective_of_isConnected`).
2. **Generic point, generic geometric point, and surjectivity on `π₁`**:
   defines `genericPointHom` and `genericGeometricPoint`, identifies the generic fiber of any
   integral finite étale cover `Y` with `Spec Y.obj.left.functionField`
   (`pullbackGenericPointHomIso`), deduces finite separability of `k(Y) / k(X)` and connectedness
   of generic fibers, and proves `surjective_mapAutFiber_genericPointHom`.
3. **Maximal formally unramified extension and Galois covers**:
   defines `maximalUnramifiedExtension X Ω : IntermediateField X.functionField Ω`, shows it lies in
   `separableClosure X.functionField Ω`, is algebraic, separable, normal, and Galois over
   `X.functionField`, coincides with the supremum over Galois covers, and proves that a Galois
   integral finite étale cover `Y` has Galois function field extension with
   `Aut Y ≃* (Y.obj.left.functionField ≃ₐ[X.functionField] Y.obj.left.functionField)`.
4. **Main theorem & specializations**:
   constructs the canonical continuous topological group isomorphisms
   `galContinuousMulEquivAutFiberGeneric` and `autFiberGenericContinuousMulEquivGal` between
   `Gal(maximalUnramifiedExtension X Ω / k(X))` and `Aut (fiber (genericGeometricPoint X Ω))` for
   arbitrary separably closed `Ω / k(X)`, specializes to `Spec (.of K)`
   (`maximalUnramifiedExtension_spec_field_eq_separableClosure`), and characterizes triviality of
   the étale fundamental group.
5. **Witnesses**:
   exhibits nontrivial (`Spec (.of ℚ)`) and trivial (`Spec (.of K)` for separably closed `K`)
   normal integral schemes.

## Main declarations

- `TauCeti.FiniteEtaleScheme.isNormalScheme_of_etale`,
  `TauCeti.FiniteEtaleScheme.isIntegral_of_connectedSpace_of_isNormalScheme`,
  `TauCeti.FiniteEtaleScheme.isIntegral_of_isConnected_of_isNormalScheme`,
  `TauCeti.FiniteEtaleScheme.isDominant_of_isConnected_of_isNormalScheme`,
  `TauCeti.FiniteEtaleScheme.surjective_of_isConnected`
- `TauCeti.FiniteEtaleScheme.genericPointHom`,
  `TauCeti.FiniteEtaleScheme.genericGeometricPoint`,
  `TauCeti.FiniteEtaleScheme.pullbackGenericPointHomIso`,
  `TauCeti.FiniteEtaleScheme.connectedSpace_pullback_genericPointHom`,
  `TauCeti.FiniteEtaleScheme.surjective_mapAutFiber_genericPointHom`
- `TauCeti.FiniteEtaleScheme.maximalUnramifiedExtension`,
  `TauCeti.FiniteEtaleScheme.maximalUnramifiedExtension_le_separableClosure`,
  `TauCeti.FiniteEtaleScheme.isGalois_maximalUnramifiedExtension`,
  `TauCeti.FiniteEtaleScheme.isGalois_functionField_of_isGalois`,
  `TauCeti.FiniteEtaleScheme.autMulEquivGalFunctionField`
- `TauCeti.FiniteEtaleScheme.galContinuousMulEquivAutFiberGeneric`,
  `TauCeti.FiniteEtaleScheme.autFiberGenericContinuousMulEquivGal`,
  `TauCeti.FiniteEtaleScheme.maximalUnramifiedExtension_spec_field_eq_separableClosure`,
  `TauCeti.FiniteEtaleScheme.subsingleton_aut_fiber_generic_iff_maximalUnramifiedExtension_eq_bot`,
  `TauCeti.FiniteEtaleScheme.subsingleton_aut_fiber_generic_iff_forall_isConnected_isIso`
-/

public section

open CategoryTheory Limits AlgebraicGeometry Opposite PreGaloisCategory
open TauCeti.AlgebraicGeometry

universe u

namespace TauCeti.FiniteEtaleScheme

/-! ### 1. Normality, Integrality, Dominance, and Surjectivity of Connected Covers -/

section NormalityAndIntegrality

/-- Étale morphisms preserve normality of schemes (with no Noetherian assumptions). -/
theorem isNormalScheme_of_etale {X Y : Scheme.{u}} (f : Y ⟶ X) [Etale f] [IsNormalScheme X] :
    IsNormalScheme Y :=
  isNormalScheme_iff_forall_stalk.mpr fun y ↦
    (f.isDomain_and_isIntegrallyClosed_stalk_iff_of_etale y).mp ⟨inferInstance, inferInstance⟩

/-- Every connected locally Noetherian normal scheme is integral. -/
theorem isIntegral_of_connectedSpace_of_isNormalScheme (Y : Scheme.{u}) [ConnectedSpace Y]
    [IsLocallyNoetherian Y] [IsNormalScheme Y] : IsIntegral Y := by
  have : IrreducibleSpace Y :=
    irreducibleSpace_of_connected_of_isDomain_stalk Y fun _ ↦ inferInstance
  exact isIntegral_of_irreducibleSpace_of_isReduced Y

/-- Every categorically connected finite étale cover of a locally Noetherian normal scheme has
integral underlying scheme. -/
theorem isIntegral_of_isConnected_of_isNormalScheme {X : Scheme.{u}} [IsLocallyNoetherian X]
    [IsNormalScheme X] (Y : FiniteEtaleScheme X) [PreGaloisCategory.IsConnected Y] :
    IsIntegral Y.obj.left := by
  have : ConnectedSpace Y.obj.left := connectedSpace_of_isConnected Y
  have : IsLocallyNoetherian Y.obj.left := LocallyOfFiniteType.isLocallyNoetherian Y.obj.hom
  have : IsNormalScheme Y.obj.left := isNormalScheme_of_etale Y.obj.hom
  exact isIntegral_of_connectedSpace_of_isNormalScheme Y.obj.left

private lemma isDominant_of_isOpenMap {A B : Scheme.{u}} [IrreducibleSpace A] [IrreducibleSpace B]
    (f : A ⟶ B) (hopen : IsOpen (Set.range f)) : IsDominant f := by
  have hne : (Set.univ ∩ Set.range f).Nonempty := ⟨f (genericPoint A), trivial, _, rfl⟩
  obtain ⟨a, ha⟩ : genericPoint B ∈ Set.range f :=
    ((genericPoint_spec B).mem_open_set_iff hopen).mpr hne
  have hspec : f (genericPoint A) ⤳ genericPoint B :=
    ha ▸ (genericPoint_specializes a).map f.continuous
  exact isDominant_iff_genericPoint_eq.mpr (hspec.antisymm (genericPoint_specializes _)).eq

/-- Every finite étale cover with irreducible source over an integral scheme is dominant. -/
theorem isDominant_of_irreducibleSpace {X : Scheme.{u}} [IsIntegral X] (Y : FiniteEtaleScheme X)
    [IrreducibleSpace Y.obj.left] : IsDominant Y.obj.hom :=
  isDominant_of_isOpenMap Y.obj.hom Y.obj.hom.isOpenMap.isOpen_range

/-- Every connected finite étale cover of a locally Noetherian normal integral scheme is
dominant. -/
theorem isDominant_of_isConnected_of_isNormalScheme {X : Scheme.{u}} [IsIntegral X]
    [IsLocallyNoetherian X] [IsNormalScheme X] (Y : FiniteEtaleScheme X)
    [PreGaloisCategory.IsConnected Y] : IsDominant Y.obj.hom := by
  have : IsIntegral Y.obj.left := isIntegral_of_isConnected_of_isNormalScheme Y
  exact isDominant_of_irreducibleSpace Y

/-- Every connected finite étale cover of a connected scheme is surjective. -/
theorem surjective_of_isConnected {X : Scheme.{u}} [ConnectedSpace X]
    (Y : FiniteEtaleScheme X) [PreGaloisCategory.IsConnected Y] : Surjective Y.obj.hom := by
  have : ConnectedSpace Y.obj.left := connectedSpace_of_isConnected Y
  have hclopen : IsClopen (Set.range Y.obj.hom) :=
    ⟨Y.obj.hom.isClosedMap.isClosed_range, Y.obj.hom.isOpenMap.isOpen_range⟩
  exact ⟨Set.range_eq_univ.mp
    (hclopen.eq_univ ⟨Y.obj.hom (Classical.arbitrary Y.obj.left), _, rfl⟩)⟩

end NormalityAndIntegrality

/-! ### 2. Generic Point, Generic Geometric Point, and Generic Fibers -/

section GenericPoint

/-- The canonical morphism `Spec k(X) ⟶ X` from the spectrum of the function field of an
irreducible scheme `X` to its generic point. -/
@[expose] noncomputable def genericPointHom (X : Scheme.{u}) [IrreducibleSpace X] :
    Spec (.of X.functionField) ⟶ X :=
  X.fromSpecStalk (genericPoint X)

/-- Definitional expansion of `genericPointHom`. -/
theorem genericPointHom_def (X : Scheme.{u}) [IrreducibleSpace X] :
    genericPointHom X = X.fromSpecStalk (genericPoint X) := rfl

/-- The generic geometric point `Spec Ω ⟶ Spec k(X) ⟶ X` of an irreducible scheme `X` induced by a
field extension `Ω / k(X)`. -/
@[expose] noncomputable def genericGeometricPoint (X : Scheme.{u}) (Ω : Type u)
    [IrreducibleSpace X] [Field Ω] [Algebra X.functionField Ω] :
    Spec (.of Ω) ⟶ X :=
  Spec.map (CommRingCat.ofHom (algebraMap X.functionField Ω)) ≫ genericPointHom X

/-- Definitional expansion of `genericGeometricPoint`. -/
theorem genericGeometricPoint_def (X : Scheme.{u}) (Ω : Type u) [IrreducibleSpace X]
    [Field Ω] [Algebra X.functionField Ω] :
    genericGeometricPoint X Ω =
      Spec.map (CommRingCat.ofHom (algebraMap X.functionField Ω)) ≫ genericPointHom X := rfl

end GenericPoint

section GenericFiber

variable {X : Scheme.{u}} [IsIntegral X]

/-- The `X.functionField`-algebra structure on the function field of an integral finite étale
cover `Y` of `X`, induced by `Y.obj.hom.functionFieldMap`. -/
@[instance_reducible] noncomputable def functionFieldAlgebra (Y : FiniteEtaleScheme X)
    [IsIntegral Y.obj.left] :
    Algebra X.functionField Y.obj.left.functionField :=
  have : IsDominant Y.obj.hom := isDominant_of_irreducibleSpace Y
  Y.obj.hom.functionFieldMap.hom.toAlgebra

private lemma isIso_residue_genericPoint (S : Scheme.{u}) [IsIntegral S] :
    IsIso (S.residue (genericPoint S)) :=
  (ConcreteCategory.isIso_iff_bijective _).mpr
    ⟨(S.residue (genericPoint S)).hom.injective, IsLocalRing.residue_surjective⟩

private lemma irreducibleSpace_of_unique (α : Type*) [TopologicalSpace α] (h : Unique α) :
    IrreducibleSpace α :=
  { isPreirreducible_univ := fun _ _ _ _ ⟨x, _, hx⟩ ⟨y, _, hy⟩ ↦
      ⟨x, trivial, hx, by rwa [h.uniq y, ← h.uniq x] at hy⟩
    toNonempty := ⟨h.default⟩ }

private theorem unique_pullback_genericPointHom (Y : FiniteEtaleScheme X)
    [IrreducibleSpace Y.obj.left] :
    Nonempty (Unique (((pullback (genericPointHom X)).obj Y).obj.left)) := by
  have : IsDominant Y.obj.hom := isDominant_of_irreducibleSpace Y
  have : IsIso (X.residue (genericPoint X)) := isIso_residue_genericPoint X
  let eη : Spec (X.residueField (genericPoint X)) ≅ Spec (.of X.functionField) :=
    Scheme.Spec.mapIso (asIso (X.residue (genericPoint X))).op
  have heη : eη.hom ≫ genericPointHom X = X.fromSpecResidueField (genericPoint X) := rfl
  let eP : Limits.pullback Y.obj.hom (X.fromSpecResidueField (genericPoint X)) ≅
      Limits.pullback Y.obj.hom (genericPointHom X) :=
    { hom := Limits.pullback.map _ _ _ _ (𝟙 Y.obj.left) eη.hom (𝟙 X)
        (by simp) (by simpa using heη.symm)
      inv := Limits.pullback.map _ _ _ _ (𝟙 Y.obj.left) eη.inv (𝟙 X)
        (by simp) (by simp [← heη, Iso.inv_hom_id_assoc])
      hom_inv_id := Limits.pullback.hom_ext (by simp [Category.assoc]) (by simp [Category.assoc])
      inv_hom_id := Limits.pullback.hom_ext (by simp [Category.assoc]) (by simp [Category.assoc]) }
  let uFib : Unique (Y.obj.hom ⁻¹' {genericPoint X}) :=
    { default := ⟨genericPoint Y.obj.left, Y.obj.hom.genericPoint_eq_of_isDominant⟩
      uniq := fun ⟨y, hy⟩ ↦ Subtype.ext <| by
        by_contra hne
        have hsp : genericPoint Y.obj.left ⤳ y := genericPoint_specializes y
        have hlt : y < genericPoint Y.obj.left :=
          ⟨hsp, fun h' ↦ hne (Specializes.antisymm hsp h').eq.symm⟩
        exact (Y.obj.hom.strictMono hlt).ne
          (hy.trans Y.obj.hom.genericPoint_eq_of_isDominant.symm) }
  have : IsIso eP.hom := eP.isIso_hom
  exact ⟨((Scheme.Hom.homeomorph eP.hom).toEquiv.symm.trans
    (Y.obj.hom.fiberHomeo (genericPoint X)).toEquiv).unique⟩

/-- Pulling back an irreducible finite étale cover of an integral scheme `X` along
`genericPointHom X` yields a connected scheme. -/
theorem connectedSpace_pullback_genericPointHom_of_irreducible (Y : FiniteEtaleScheme X)
    [IrreducibleSpace Y.obj.left] :
    ConnectedSpace (((pullback (genericPointHom X)).obj Y).obj.left) := by
  obtain ⟨hU⟩ := unique_pullback_genericPointHom Y
  have : IrreducibleSpace (((pullback (genericPointHom X)).obj Y).obj.left) :=
    irreducibleSpace_of_unique _ hU
  infer_instance

/-- Pulling back a connected finite étale cover of a locally Noetherian normal integral scheme `X`
along `genericPointHom X` yields a connected scheme. -/
theorem connectedSpace_pullback_genericPointHom [IsLocallyNoetherian X] [IsNormalScheme X]
    (Y : FiniteEtaleScheme X) [ConnectedSpace Y.obj.left] :
    ConnectedSpace (((pullback (genericPointHom X)).obj Y).obj.left) := by
  have : IsIntegral Y.obj.left := isIntegral_of_isConnected_of_isNormalScheme Y
  exact connectedSpace_pullback_genericPointHom_of_irreducible Y

/-- For an integral finite étale cover `Y` of an integral scheme `X`, the generic fiber
`((pullback (genericPointHom X)).obj Y).obj` is canonically isomorphic over
`Spec (.of X.functionField)` to `Spec (.of Y.obj.left.functionField)`. -/
noncomputable def pullbackGenericPointHomIso (Y : FiniteEtaleScheme X) [IsIntegral Y.obj.left] :
    have : IsDominant Y.obj.hom := isDominant_of_irreducibleSpace Y
    Over.mk (Spec.map Y.obj.hom.functionFieldMap) ≅
      ((pullback (genericPointHom X)).obj Y).obj := by
  have : IsDominant Y.obj.hom := isDominant_of_irreducibleSpace Y
  let η : Spec (.of X.functionField) ⟶ X := genericPointHom X
  let P : Scheme.{u} := ((pullback η).obj Y).obj.left
  let θ : Spec Y.obj.left.functionField ⟶ P :=
    Limits.pullback.lift (Y.obj.left.fromSpecStalk (genericPoint Y.obj.left))
      (Spec.map Y.obj.hom.functionFieldMap) Y.obj.hom.SpecMap_functionFieldMap_fromSpecStalk.symm
  have hθ_isIso : IsIso θ := by
    obtain ⟨hU⟩ := unique_pullback_genericPointHom Y
    have : Subsingleton P := hU.instSubsingleton
    have : IrreducibleSpace P := irreducibleSpace_of_unique P hU
    have : IsNormalScheme P := isNormalScheme_of_etale ((pullback η).obj Y).obj.hom
    have : IsIntegral P := isIntegral_of_irreducibleSpace_of_isReduced P
    let _ : Field Γ(P, ⊤) := (isField_of_isIntegral_of_subsingleton P).toField
    have : IsAffine P := isAffine_of_isAffineHom ((pullback η).obj Y).obj.hom
    have htop_bij : Function.Bijective θ.appTop.hom := by
      refine ⟨θ.appTop.hom.injective, ?_⟩
      let eK := Scheme.ΓSpecIso Y.obj.left.functionField
      suffices hsurj : Function.Surjective (θ.appTop ≫ eK.hom).hom from fun s ↦ by
        obtain ⟨a, ha⟩ := hsurj (eK.hom s)
        exact ⟨a, (ConcreteCategory.bijective_of_isIso eK.hom).1 ha⟩
      obtain ⟨_, ⟨U, hU, rfl⟩, hηU, -⟩ :=
        X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (genericPoint X)) isOpen_univ
      let V : Y.obj.left.Opens := Y.obj.hom ⁻¹ᵁ U
      have hV : IsAffineOpen V := hU.preimage Y.obj.hom
      have hηV : genericPoint Y.obj.left ∈ V := by
        change Y.obj.hom (genericPoint Y.obj.left) ∈ U
        rwa [Y.obj.hom.genericPoint_eq_of_isDominant]
      have : Nonempty V := ⟨⟨_, hηV⟩⟩
      let fst : P ⟶ Y.obj.left := Limits.pullback.fst Y.obj.hom η
      have hθfst : θ ≫ fst = Y.obj.left.fromSpecStalk (genericPoint Y.obj.left) :=
        Limits.pullback.lift_fst _ _ _
      have hfst_top : fst ⁻¹ᵁ V = ⊤ := eq_top_iff.mpr fun p _ ↦ by
        let pt : Spec Y.obj.left.functionField := IsLocalRing.closedPoint Y.obj.left.functionField
        have hp_eq : fst p = genericPoint Y.obj.left := by
          rw [Subsingleton.elim p (θ pt), ← Scheme.Hom.comp_apply, hθfst]
          exact Scheme.fromSpecStalk_closedPoint
        change fst p ∈ V; rwa [hp_eq]
      let φ : Γ(Y.obj.left, V) ⟶ Γ(P, ⊤) := fst.appLE V ⊤ hfst_top.ge
      have hφ_comp : φ ≫ θ.appTop ≫ eK.hom = Y.obj.left.germToFunctionField V := by
        have h1 : φ ≫ θ.appTop =
            (Y.obj.left.fromSpecStalk (genericPoint Y.obj.left)).appLE V ⊤
              (TauCeti.AlgebraicGeometry.Scheme.fromSpecStalk_preimage_eq_top hηV).ge := by
          have htop : θ.appLE ⊤ ⊤ (by simp) = θ.appTop := by
            simp only [Scheme.Hom.appLE, Scheme.Hom.appTop]; exact Category.comp_id _
          simpa only [φ, htop, hθfst] using
            Scheme.Hom.appLE_comp_appLE θ fst V ⊤ ⊤ hfst_top.ge (by simp)
        rw [← Category.assoc, h1, Scheme.Hom.appLE, Scheme.fromSpecStalk_app hηV]
        simp only [Category.assoc]
        have hres :
            (Spec Y.obj.left.functionField).presheaf.map
                (homOfLE (le_top :
                  Y.obj.left.fromSpecStalk (genericPoint Y.obj.left) ⁻¹ᵁ V ≤ ⊤)).op ≫
              (Spec Y.obj.left.functionField).presheaf.map
                (homOfLE (TauCeti.AlgebraicGeometry.Scheme.fromSpecStalk_preimage_eq_top
                  hηV).ge).op = 𝟙 _ := by
          rw [← CategoryTheory.Functor.map_comp, ← op_comp]
          exact CategoryTheory.Functor.map_id _ _
        change Y.obj.left.germToFunctionField V ≫ eK.inv ≫
          ((Spec Y.obj.left.functionField).presheaf.map _ ≫
            (Spec Y.obj.left.functionField).presheaf.map _) ≫ eK.hom = _
        rw [hres, Category.id_comp, Iso.inv_hom_id, Category.comp_id]
      have : IsFractionRing Γ(Y.obj.left, V) Y.obj.left.functionField :=
        functionField_isFractionRing_of_isAffineOpen Y.obj.left V hV
      intro z
      obtain ⟨a, ⟨b, hb⟩, rfl⟩ :=
        IsLocalization.exists_mk'_eq (nonZeroDivisors Γ(Y.obj.left, V)) z
      have hb0 : Y.obj.left.germToFunctionField V b ≠ 0 :=
        map_ne_zero_of_mem_nonZeroDivisors _ (Y.obj.left.germToFunctionField_injective V) hb
      have hφb0 : φ b ≠ 0 := fun h0 ↦ hb0 <| by
        simpa [h0] using (ConcreteCategory.congr_hom hφ_comp b).symm
      refine ⟨φ a / φ b, ?_⟩
      have ha' : (θ.appTop ≫ eK.hom).hom (φ a) = Y.obj.left.germToFunctionField V a :=
        ConcreteCategory.congr_hom hφ_comp a
      have hb' : (θ.appTop ≫ eK.hom).hom (φ b) = Y.obj.left.germToFunctionField V b :=
        ConcreteCategory.congr_hom hφ_comp b
      rw [map_div₀, ha', hb', IsFractionRing.mk'_eq_div]
      rfl
    have : IsIso θ.appTop := (ConcreteCategory.isIso_iff_bijective _).mpr htop_bij
    have : IsIso (Spec.map θ.appTop) := inferInstanceAs (IsIso (Scheme.Spec.map θ.appTop.op))
    have : IsIso (θ ≫ P.isoSpec.hom) := by rw [← Scheme.isoSpec_hom_naturality θ]; infer_instance
    exact IsIso.of_isIso_comp_right θ P.isoSpec.hom
  exact Over.isoMk (asIso θ) (Limits.pullback.lift_snd _ _ _)

private theorem algebraEtale_functionField_of_isIntegral (Y : FiniteEtaleScheme X)
    [IsIntegral Y.obj.left] :
    let _ := Y.functionFieldAlgebra
    Algebra.Etale X.functionField Y.obj.left.functionField := by
  have : IsDominant Y.obj.hom := isDominant_of_irreducibleSpace Y
  let _ := Y.functionFieldAlgebra
  let e := pullbackGenericPointHomIso Y
  have het_spec : Etale (Spec.map Y.obj.hom.functionFieldMap) := by
    have : Spec.map Y.obj.hom.functionFieldMap =
        e.hom.left ≫ ((pullback (genericPointHom X)).obj Y).obj.hom := (Over.w e.hom).symm
    rw [this]
    infer_instance
  have het_hom : Y.obj.hom.functionFieldMap.hom.Etale :=
    (HasRingHomProperty.Spec_iff (P := @Etale)).mp het_spec
  exact het_hom.toAlgebra

/-- For an integral finite étale cover `Y` of an integral scheme `X`, `Y.obj.left.functionField` is
finite-dimensional over `X.functionField`. -/
theorem finiteDimensional_functionField_of_isIntegral (Y : FiniteEtaleScheme X)
    [IsIntegral Y.obj.left] :
    let _ := Y.functionFieldAlgebra
    FiniteDimensional X.functionField Y.obj.left.functionField := by
  let _ := Y.functionFieldAlgebra
  have : Algebra.Etale X.functionField Y.obj.left.functionField :=
    algebraEtale_functionField_of_isIntegral Y
  exact Algebra.FormallyUnramified.finite_of_free X.functionField Y.obj.left.functionField

/-- For an integral finite étale cover `Y` of an integral scheme `X`, `Y.obj.left.functionField` is
separable over `X.functionField`. -/
theorem isSeparable_functionField_of_isIntegral (Y : FiniteEtaleScheme X)
    [IsIntegral Y.obj.left] :
    let _ := Y.functionFieldAlgebra
    Algebra.IsSeparable X.functionField Y.obj.left.functionField := by
  let _ := Y.functionFieldAlgebra
  have : Algebra.Etale X.functionField Y.obj.left.functionField :=
    algebraEtale_functionField_of_isIntegral Y
  exact (Algebra.FormallyEtale.iff_isSeparable X.functionField Y.obj.left.functionField).mp
    inferInstance

/-- **Generic-point surjection on `π₁`**: for any locally Noetherian normal integral scheme `X` and
any separably closed field extension `Ω / k(X)`, the homomorphism
`mapAutFiber (genericPointHom X) rfl` from `π₁(Spec k(X), Spec Ω)` to
`π₁(X, genericGeometricPoint X Ω)` is surjective. -/
theorem surjective_mapAutFiber_genericPointHom [IsLocallyNoetherian X] [IsNormalScheme X]
    (Ω : Type u) [Field Ω] [IsSepClosed Ω] [Algebra X.functionField Ω] :
    Function.Surjective
      (mapAutFiber (genericPointHom X)
        (x := Spec.map (CommRingCat.ofHom (algebraMap X.functionField Ω)))
        (y := genericGeometricPoint X Ω) rfl) :=
  (surjective_mapAutFiber_iff_preservesConnectedSpace (genericPointHom X) rfl).mpr fun Y _ ↦
    connectedSpace_pullback_genericPointHom Y

end GenericFiber

/-! ### 3. Separable Closure Fiber, Maximal Unramified Extension, and Galois Covers -/

section SeparableClosureFiber

variable (K Ω : Type u) [Field K] [Field Ω] [Algebra K Ω]

private theorem isSeparable_apply_of_etale (A : Type u) [CommRing A] [Algebra K A]
    [Algebra.Etale K A] (φ : A →ₐ[K] Ω) (a : A) : IsSeparable K (φ a) := by
  classical
  obtain ⟨I, _, Ai, _, _, e, hAi⟩ := (Algebra.Etale.iff_exists_algEquiv_prod K A).mp inferInstance
  have := Fintype.ofFinite I
  let ψ : (Π i, Ai i) →ₐ[K] Ω := φ.comp e.symm.toAlgHom
  have hsum : ∑ i : I, ψ (Pi.single i (1 : Ai i)) = 1 := by
    rw [← map_sum, show (∑ i : I, Pi.single i (1 : Ai i)) = 1 by ext i; simp, map_one]
  obtain ⟨i, hi⟩ : ∃ i : I, ψ (Pi.single i (1 : Ai i)) ≠ 0 := by
    by_contra h; push Not at h; exact one_ne_zero (α := Ω) (by simpa [h] using hsum.symm)
  have hsmul : ∀ x y : Ai i, Pi.single i (x * y) = Pi.single i x * Pi.single i y := fun x y ↦ by
    ext j; by_cases hj : j = i
    · subst hj; simp
    · simp [hj]
  have hpsi1 : ψ (Pi.single i (1 : Ai i)) = 1 :=
    mul_left_cancel₀ hi <| by rw [← map_mul, ← hsmul, one_mul, mul_one]
  let θ : Ai i →ₐ[K] Ω :=
    { toFun := fun x ↦ ψ (Pi.single i x)
      map_one' := hpsi1, map_mul' := fun x y ↦ by rw [hsmul, map_mul]
      map_zero' := by simp, map_add' := fun x y ↦ by rw [Pi.single_add, map_add]
      commutes' := fun r ↦ by
        have h : Pi.single i (algebraMap K (Ai i) r) = r • Pi.single i (1 : Ai i) := by
          ext j; by_cases hj : j = i
          · subst hj; simp [Algebra.algebraMap_eq_smul_one]
          · simp [hj]
        rw [h, map_smul, hpsi1, Algebra.algebraMap_eq_smul_one] }
  have hφa : φ a = θ (e a i) := by
    have hmul : Pi.single i (1 : Ai i) * e a = Pi.single i (e a i) := by
      ext j; by_cases hj : j = i
      · subst hj; simp
      · simp [hj]
    calc φ a = ψ (e a) := by simp [ψ]
      _ = ψ (Pi.single i (1 : Ai i) * e a) := by rw [map_mul, hpsi1, one_mul]
      _ = θ (e a i) := by rw [hmul]; rfl
  have : Algebra.IsSeparable K (Ai i) := (hAi i).2
  rw [hφa, IsSeparable, minpoly.algHom_eq θ θ.injective]
  exact Algebra.IsSeparable.isSeparable K (e a i)

variable [IsSepClosed Ω]

private noncomputable def commAlgFiberSepClosureIso :
    CommAlgCat.FiniteEtale.fiber K (separableClosure K Ω) ≅ CommAlgCat.FiniteEtale.fiber K Ω :=
  let Ksep := separableClosure K Ω
  NatIso.ofComponents
    (fun A ↦
      have : Algebra.Etale K A.unop.obj := A.unop.property.right
      FintypeCat.equivEquivIso
        { toFun := fun (f : A.unop.obj →ₐ[K] Ksep) ↦ Ksep.val.comp f
          invFun := fun (g : A.unop.obj →ₐ[K] Ω) ↦ g.codRestrict Ksep.toSubalgebra fun a ↦
            isSeparable_apply_of_etale K Ω A.unop.obj g a
          left_inv := fun _ ↦ AlgHom.ext fun _ ↦ rfl
          right_inv := fun _ ↦ AlgHom.ext fun _ ↦ rfl })
    (fun _ ↦ by ext (_ : _ →ₐ[K] Ksep); exact AlgHom.ext fun _ ↦ rfl)

private noncomputable def fiberSepClosureIso :
    have : IsSepClosed (separableClosure K Ω) := IsSepClosure.sep_closed (k := K)
    fiber (Spec.map (CommRingCat.ofHom (algebraMap K (separableClosure K Ω)))) ≅
      fiber (Spec.map (CommRingCat.ofHom (algebraMap K Ω))) :=
  have : IsSepClosed (separableClosure K Ω) := IsSepClosure.sep_closed (k := K)
  fiberIsoFiniteEtaleFiber K (separableClosure K Ω) ≪≫
    Functor.isoWhiskerLeft _ (commAlgFiberSepClosureIso K Ω) ≪≫
    (fiberIsoFiniteEtaleFiber K Ω).symm

/-- Canonical topological group isomorphism identifying the absolute Galois group of `K` inside
any separably closed extension `Ω / K` with `π₁(Spec K, Spec Ω)`. -/
noncomputable def galSepClosureContinuousMulEquivAutFiber :
    Gal(separableClosure K Ω/K) ≃ₜ*
      Aut (fiber (Spec.map (CommRingCat.ofHom (algebraMap K Ω)))) := by
  have : IsSepClosed (separableClosure K Ω) := IsSepClosure.sep_closed (k := K)
  let γ := fiberSepClosureIso K Ω
  exact (galContinuousMulEquivAutFiber K (separableClosure K Ω)).trans
    { toFun := γ.conjAut, invFun := γ.symm.conjAut
      left_inv := fun _ ↦ by ext1; simp [Iso.conjAut_apply]
      right_inv := fun _ ↦ by ext1; simp [Iso.conjAut_apply]
      map_mul' := map_mul γ.conjAut
      continuous_toFun := γ.continuous_conjAut
      continuous_invFun := γ.symm.continuous_conjAut }

private theorem fiberIsoFiniteEtaleFiber_galSepClosure_apply
    (σ : Gal(separableClosure K Ω/K)) (Z : FiniteEtaleScheme (Spec (.of K)))
    (y : (fiber (Spec.map (CommRingCat.ofHom (algebraMap K Ω)))).obj Z)
    (a : ((finiteEtaleCommAlgCatOpEquivFiniteEtaleScheme (.of K)).inverse.obj Z).unop.obj) :
    let eΩ : (fiber (Spec.map (CommRingCat.ofHom (algebraMap K Ω)))).obj Z ≃
        (((finiteEtaleCommAlgCatOpEquivFiniteEtaleScheme (.of K)).inverse.obj Z).unop.obj →ₐ[K]
          Ω) := FintypeCat.equivEquivIso.symm ((fiberIsoFiniteEtaleFiber K Ω).app Z)
    have : Algebra.Etale K
        ((finiteEtaleCommAlgCatOpEquivFiniteEtaleScheme (.of K)).inverse.obj Z).unop.obj :=
      ((finiteEtaleCommAlgCatOpEquivFiniteEtaleScheme (.of K)).inverse.obj Z).unop.property.right
    eΩ ((galSepClosureContinuousMulEquivAutFiber K Ω σ).asIso.hom.app Z y) a =
      (σ ⟨eΩ y a, isSeparable_apply_of_etale K Ω _ (eΩ y) a⟩ : Ω) := by
  have : IsSepClosed (separableClosure K Ω) := IsSepClosure.sep_closed (k := K)
  let yS := (fiberSepClosureIso K Ω).inv.app Z y
  have hconj : (galSepClosureContinuousMulEquivAutFiber K Ω σ).asIso.hom.app Z y =
      (fiberSepClosureIso K Ω).hom.app Z (σ • yS) := by
    change ((fiberSepClosureIso K Ω).inv ≫
        (galContinuousMulEquivAutFiber K (separableClosure K Ω) σ).asIso.hom ≫
        (fiberSepClosureIso K Ω).hom).app Z y = _
    simp only [NatTrans.comp_app, FintypeCat.comp_apply,
      galContinuousMulEquivAutFiber_hom_app_apply, yS]
  have hval : (fiberIsoFiniteEtaleFiber K Ω).hom.app Z
        ((galSepClosureContinuousMulEquivAutFiber K Ω σ).asIso.hom.app Z y) =
      (commAlgFiberSepClosureIso K Ω).hom.app _
        (σ.toAlgHom.comp ((commAlgFiberSepClosureIso K Ω).inv.app _
          ((fiberIsoFiniteEtaleFiber K Ω).hom.app Z y))) := by
    rw [hconj]
    have hhom : (fiberIsoFiniteEtaleFiber K Ω).hom.app Z
          ((fiberSepClosureIso K Ω).hom.app Z (σ • yS)) =
        (commAlgFiberSepClosureIso K Ω).hom.app _
          ((fiberIsoFiniteEtaleFiber K (separableClosure K Ω)).hom.app Z (σ • yS)) := by
      simp [fiberSepClosureIso]
    have hinv : (fiberIsoFiniteEtaleFiber K (separableClosure K Ω)).hom.app Z yS =
        (commAlgFiberSepClosureIso K Ω).inv.app _ ((fiberIsoFiniteEtaleFiber K Ω).hom.app Z y) := by
      simp [yS, fiberSepClosureIso]
    rw [hhom, fiberIsoFiniteEtaleFiber_hom_app_smul K (separableClosure K Ω) Z σ yS, hinv]
  exact congrArg (fun (f : _ →ₐ[K] Ω) ↦ f a) hval

private theorem galSepClosure_restrictNormal_eq_gal [IsGalois K Ω] (σ : Gal(Ω/K)) :
    galSepClosureContinuousMulEquivAutFiber K Ω (σ.restrictNormal (separableClosure K Ω)) =
      galContinuousMulEquivAutFiber K Ω σ := by
  ext Z y
  apply (FintypeCat.equivEquivIso.symm ((fiberIsoFiniteEtaleFiber K Ω).app Z)).injective
  let eΩ : (fiber (Spec.map (CommRingCat.ofHom (algebraMap K Ω)))).obj Z ≃
      (((finiteEtaleCommAlgCatOpEquivFiniteEtaleScheme (.of K)).inverse.obj Z).unop.obj →ₐ[K] Ω) :=
    FintypeCat.equivEquivIso.symm ((fiberIsoFiniteEtaleFiber K Ω).app Z)
  change eΩ ((galSepClosureContinuousMulEquivAutFiber K Ω
      (σ.restrictNormal (separableClosure K Ω))).asIso.hom.app Z y) =
    eΩ ((galContinuousMulEquivAutFiber K Ω σ).asIso.hom.app Z y)
  ext a
  rw [fiberIsoFiniteEtaleFiber_galSepClosure_apply K Ω (σ.restrictNormal (separableClosure K Ω))
      Z y a, galContinuousMulEquivAutFiber_hom_app_apply,
    show eΩ (σ • y) = σ.toAlgHom.comp (eΩ y) from fiberIsoFiniteEtaleFiber_hom_app_smul K Ω Z σ y]
  exact AlgEquiv.restrictNormal_commutes σ (separableClosure K Ω) _

end SeparableClosureFiber

section MaximalUnramified

variable (X : Scheme.{u}) [IsIntegral X] (Ω : Type u) [Field Ω] [Algebra X.functionField Ω]

/-- The maximal formally unramified subextension of `Ω / k(X)`: the supremum in
`IntermediateField X.functionField Ω` of the images of all `k(X)`-algebra embeddings from function
fields of integral finite étale covers of `X` into `Ω`. -/
@[expose] noncomputable def maximalUnramifiedExtension : IntermediateField X.functionField Ω :=
  ⨆ (Y : FiniteEtaleScheme X) (_ : IsIntegral Y.obj.left),
    let _ := Y.functionFieldAlgebra
    ⨆ (ι : Y.obj.left.functionField →ₐ[X.functionField] Ω), ι.fieldRange

/-- Definitional expansion of `maximalUnramifiedExtension`. -/
theorem maximalUnramifiedExtension_def :
    maximalUnramifiedExtension X Ω =
      ⨆ (Y : FiniteEtaleScheme X) (_ : IsIntegral Y.obj.left),
        let _ := Y.functionFieldAlgebra
        ⨆ (ι : Y.obj.left.functionField →ₐ[X.functionField] Ω), ι.fieldRange := rfl

/-- The image of any `k(X)`-algebra embedding from the function field of an integral finite étale
cover `Y` of `X` into `Ω` lies inside `maximalUnramifiedExtension X Ω`. -/
theorem fieldRange_le_maximalUnramifiedExtension (Y : FiniteEtaleScheme X) [IsIntegral Y.obj.left]
    (ι : let _ := Y.functionFieldAlgebra; Y.obj.left.functionField →ₐ[X.functionField] Ω) :
    let _ := Y.functionFieldAlgebra
    ι.fieldRange ≤ maximalUnramifiedExtension X Ω := by
  let _ := Y.functionFieldAlgebra
  rw [maximalUnramifiedExtension_def]
  exact le_iSup_of_le Y (le_iSup_of_le inferInstance (le_iSup_of_le ι le_rfl))

/-- `maximalUnramifiedExtension X Ω` is contained in `separableClosure X.functionField Ω`. -/
theorem maximalUnramifiedExtension_le_separableClosure :
    maximalUnramifiedExtension X Ω ≤ separableClosure X.functionField Ω := by
  rw [maximalUnramifiedExtension_def]
  refine iSup_le fun Y ↦ iSup_le fun _ ↦ ?_
  let _ := Y.functionFieldAlgebra
  have : Algebra.IsSeparable X.functionField Y.obj.left.functionField :=
    isSeparable_functionField_of_isIntegral Y
  refine iSup_le fun ι _ ⟨a, ha⟩ ↦ mem_separableClosure_iff.mpr ?_
  rw [← ha]; change IsSeparable X.functionField (ι a)
  rw [IsSeparable, minpoly.algHom_eq ι ι.injective]
  exact Algebra.IsSeparable.isSeparable X.functionField a

/-- `maximalUnramifiedExtension X Ω` is separable over `X.functionField`. -/
instance isSeparable_maximalUnramifiedExtension :
    Algebra.IsSeparable X.functionField (maximalUnramifiedExtension X Ω) :=
  (le_separableClosure_iff X.functionField Ω (maximalUnramifiedExtension X Ω)).mp
    (maximalUnramifiedExtension_le_separableClosure X Ω)

/-- `maximalUnramifiedExtension X Ω` is algebraic over `X.functionField`. -/
instance isAlgebraic_maximalUnramifiedExtension :
    Algebra.IsAlgebraic X.functionField (maximalUnramifiedExtension X Ω) :=
  inferInstance

private noncomputable def maximalUnramifiedSubfieldSep :
    IntermediateField X.functionField (separableClosure X.functionField Ω) where
  carrier := {x | (x : Ω) ∈ maximalUnramifiedExtension X Ω}
  mul_mem' hx hy := (maximalUnramifiedExtension X Ω).mul_mem hx hy
  add_mem' hx hy := (maximalUnramifiedExtension X Ω).add_mem hx hy
  algebraMap_mem' r := (maximalUnramifiedExtension X Ω).algebraMap_mem r
  inv_mem' _ hx := (maximalUnramifiedExtension X Ω).inv_mem hx

private theorem mem_maximalUnramifiedSubfieldSep_iff {x : separableClosure X.functionField Ω} :
    x ∈ maximalUnramifiedSubfieldSep X Ω ↔ (x : Ω) ∈ maximalUnramifiedExtension X Ω := Iff.rfl

private noncomputable def maximalUnramifiedSubfieldSepEquiv :
    maximalUnramifiedSubfieldSep X Ω ≃ₐ[X.functionField] maximalUnramifiedExtension X Ω where
  toFun x := ⟨x.1.1, x.2⟩
  invFun y := ⟨⟨y.1, maximalUnramifiedExtension_le_separableClosure X Ω y.2⟩, y.2⟩
  left_inv _ := by ext; rfl
  right_inv _ := by ext; rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

variable [IsSepClosed Ω]

private noncomputable def genericPiOneHomSep :
    Gal(separableClosure X.functionField Ω/X.functionField) →ₜ*
      Aut (fiber (genericGeometricPoint X Ω)) :=
  (mapAutFiber (genericPointHom X)
      (x := Spec.map (CommRingCat.ofHom (algebraMap X.functionField Ω)))
      (y := genericGeometricPoint X Ω) rfl).comp
    { toFun := galSepClosureContinuousMulEquivAutFiber X.functionField Ω
      map_one' := map_one _
      map_mul' := map_mul _
      continuous_toFun := (galSepClosureContinuousMulEquivAutFiber X.functionField Ω).continuous }

private theorem genericPiOneHomSep_apply
    (σ : Gal(separableClosure X.functionField Ω/X.functionField)) :
    genericPiOneHomSep X Ω σ =
      mapAutFiber (genericPointHom X)
        (x := Spec.map (CommRingCat.ofHom (algebraMap X.functionField Ω)))
        (y := genericGeometricPoint X Ω) rfl
        (galSepClosureContinuousMulEquivAutFiber X.functionField Ω σ) := rfl

private theorem surjective_genericPiOneHomSep [IsLocallyNoetherian X] [IsNormalScheme X] :
    Function.Surjective (genericPiOneHomSep X Ω) :=
  (surjective_mapAutFiber_genericPointHom Ω).comp
    (galSepClosureContinuousMulEquivAutFiber X.functionField Ω).surjective

private noncomputable def genericFiberEquivAlgHom (Y : FiniteEtaleScheme X)
    [IsIntegral Y.obj.left] :
    let _ := Y.functionFieldAlgebra
    { e : (fiber (genericGeometricPoint X Ω)).obj Y ≃
        (Y.obj.left.functionField →ₐ[X.functionField] Ω) //
      ∀ (σ : Gal(separableClosure X.functionField Ω/X.functionField))
        (z : (fiber (genericGeometricPoint X Ω)).obj Y) (a : Y.obj.left.functionField),
        e ((genericPiOneHomSep X Ω σ).asIso.hom.app Y z) a =
          (σ ⟨e z a,
            have : Algebra.IsSeparable X.functionField Y.obj.left.functionField :=
              isSeparable_functionField_of_isIntegral Y
            mem_separableClosure_iff.mpr <| by
              rw [IsSeparable, minpoly.algHom_eq (e z) (e z).injective]
              exact Algebra.IsSeparable.isSeparable X.functionField a⟩ : Ω) } := by
  have : IsDominant Y.obj.hom := isDominant_of_irreducibleSpace Y
  let _ := Y.functionFieldAlgebra
  let η : Spec (.of X.functionField) ⟶ X := genericPointHom X
  let xK : Spec (.of Ω) ⟶ Spec (.of X.functionField) :=
    Spec.map (CommRingCat.ofHom (algebraMap X.functionField Ω))
  let W : FiniteEtaleScheme (Spec (.of X.functionField)) := (pullback η).obj Y
  let E := finiteEtaleCommAlgCatOpEquivFiniteEtaleScheme (.of X.functionField)
  let A : CommAlgCat.FiniteEtale.{u} X.functionField := (E.inverse.obj W).unop
  let e1 : (fiber (genericGeometricPoint X Ω)).obj Y ≃ (fiber xK).obj W :=
    (FintypeCat.equivEquivIso.symm ((pullbackCompFiberIso η xK).app Y)).symm
  let e2 : (fiber xK).obj W ≃ (A.obj →ₐ[X.functionField] Ω) :=
    FintypeCat.equivEquivIso.symm ((fiberIsoFiniteEtaleFiber X.functionField Ω).app W)
  have hobj : (E.functor.obj (op A)).obj =
      Over.mk (Spec.map (CommRingCat.ofHom (algebraMap X.functionField A.obj))) := by
    rw [finiteEtaleCommAlgCatOpEquivFiniteEtaleScheme_functor, spec_obj_obj]; rfl
  let eOver : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap X.functionField A.obj))) ≅
      Over.mk (Spec.map Y.obj.hom.functionFieldMap) :=
    eqToIso hobj.symm ≪≫
      ((finiteEtaleSchemeProperty (Spec (.of X.functionField))).ι.mapIso (E.counitIso.app W)) ≪≫
      (pullbackGenericPointHomIso Y).symm
  let ψHom : Y.obj.left.functionField ⟶ .of A.obj :=
    (Scheme.ΓSpecIso Y.obj.left.functionField).inv ≫ eOver.hom.left.appTop ≫
      (Scheme.ΓSpecIso (.of A.obj)).hom
  have : IsIso eOver.hom.left := inferInstanceAs (IsIso ((Over.forget _).map eOver.hom))
  have : IsIso eOver.hom.left.appTop := inferInstanceAs (IsIso (Scheme.Γ.map eOver.hom.left.op))
  let ψ : Y.obj.left.functionField ≅ .of A.obj := asIso ψHom
  have hSpec_ψ : Spec.map ψ.hom = eOver.hom.left := by
    let fOver : Spec (.of A.obj) ⟶ Spec Y.obj.left.functionField := eOver.hom.left
    change Spec.map ((Scheme.ΓSpecIso Y.obj.left.functionField).inv ≫ fOver.appTop ≫
      (Scheme.ΓSpecIso (.of A.obj)).hom) = fOver
    rw [Spec.map_comp, Spec.map_comp, ← Scheme.isoSpec_Spec_inv, ← Scheme.isoSpec_Spec_hom,
      Scheme.isoSpec_hom_naturality fOver, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have hcomm_ψ : Y.obj.hom.functionFieldMap ≫ ψ.hom =
      CommRingCat.ofHom (algebraMap X.functionField A.obj) := by
    apply Spec.map_injective; rw [Spec.map_comp, hSpec_ψ]; exact Over.w eOver.hom
  let eAlg : Y.obj.left.functionField ≃ₐ[X.functionField] A.obj :=
    AlgEquiv.ofRingEquiv (f := ψ.commRingCatIsoToRingEquiv) fun r ↦
      ConcreteCategory.congr_hom hcomm_ψ r
  let e3 : (A.obj →ₐ[X.functionField] Ω) ≃ (Y.obj.left.functionField →ₐ[X.functionField] Ω) :=
    { toFun := fun φ ↦ φ.comp eAlg.toAlgHom, invFun := fun φ ↦ φ.comp eAlg.symm.toAlgHom
      left_inv := fun _ ↦ by ext a; simp, right_inv := fun _ ↦ by ext a; simp }
  refine ⟨(e1.trans e2).trans e3, fun σ z a ↦ ?_⟩
  have h1 : e1 ((genericPiOneHomSep X Ω σ).asIso.hom.app Y z) =
      (galSepClosureContinuousMulEquivAutFiber X.functionField Ω σ).asIso.hom.app W (e1 z) := by
    let γ := (galSepClosureContinuousMulEquivAutFiber X.functionField Ω σ).asIso
    have hmap := ConcreteCategory.congr_hom (mapFiberIso_hom_app η γ Y) z
    have hEq : (genericPiOneHomSep X Ω σ).asIso =
        mapFiberIso η (x := xK) (y := genericGeometricPoint X Ω) rfl rfl γ :=
      mapAutFiber_apply_asIso (genericPointHom X) (x := xK) (y := genericGeometricPoint X Ω) rfl _
    rw [hEq]
    change e1 ((mapFiberIso η (y := xK ≫ η) (y' := xK ≫ η) rfl rfl γ).hom.app Y z) = _
    rw [hmap]
    exact (FintypeCat.equivEquivIso.symm ((pullbackCompFiberIso η xK).app Y)).symm_apply_apply _
  change e2 (e1 ((genericPiOneHomSep X Ω σ).asIso.hom.app Y z)) (eAlg a) = _
  rw [h1]
  exact fiberIsoFiniteEtaleFiber_galSepClosure_apply X.functionField Ω σ W (e1 z) (eAlg a)

/-- Canonical bijection identifying the geometric fiber at `genericGeometricPoint X Ω` of an
integral finite étale cover `Y` with the set of `k(X)`-algebra embeddings `k(Y) →ₐ[k(X)] Ω`. -/
noncomputable def genericGeometricFiberEquiv (Y : FiniteEtaleScheme X) [IsIntegral Y.obj.left] :
    let _ := Y.functionFieldAlgebra
    (fiber (genericGeometricPoint X Ω)).obj Y ≃
      (Y.obj.left.functionField →ₐ[X.functionField] Ω) :=
  (genericFiberEquivAlgHom X Ω Y).1

private theorem ker_genericPiOneHomSep_eq_fixingSubgroup [IsLocallyNoetherian X]
    [IsNormalScheme X] :
    (genericPiOneHomSep X Ω).toMonoidHom.ker =
      (maximalUnramifiedSubfieldSep X Ω).fixingSubgroup := by
  ext σ
  rw [MonoidHom.mem_ker, ContinuousMonoidHom.coe_toMonoidHom,
    IntermediateField.mem_fixingSubgroup_iff]
  constructor
  · intro hσ x hx
    have hσ' : genericPiOneHomSep X Ω σ = 1 := hσ
    let Fσ : IntermediateField X.functionField (separableClosure X.functionField Ω) :=
      { carrier := {y | σ y = y}
        mul_mem' := fun ha hb ↦ by change σ (_ * _) = _; rw [map_mul, ha, hb]
        add_mem' := fun ha hb ↦ by change σ (_ + _) = _; rw [map_add, ha, hb]
        algebraMap_mem' := fun r ↦ σ.commutes r
        inv_mem' := fun _ ha ↦ by change σ _⁻¹ = _; rw [map_inv₀, ha] }
    have hle : maximalUnramifiedExtension X Ω ≤
        IntermediateField.map (separableClosure X.functionField Ω).val Fσ := by
      rw [maximalUnramifiedExtension_def]
      refine iSup_le fun Y ↦ iSup_le fun _ ↦ ?_
      let _ := Y.functionFieldAlgebra
      refine iSup_le fun ι _ ⟨a, ha⟩ ↦ ?_
      rw [← ha]
      obtain ⟨e, he⟩ := genericFiberEquivAlgHom X Ω Y
      have hsep_a : ι a ∈ separableClosure X.functionField Ω :=
        maximalUnramifiedExtension_le_separableClosure X Ω
          (fieldRange_le_maximalUnramifiedExtension X Ω Y ι ⟨a, rfl⟩)
      refine ⟨⟨ι a, hsep_a⟩, Subtype.ext ?_, rfl⟩
      have hz := he σ (e.symm ι) a
      rw [show (genericPiOneHomSep X Ω σ).asIso.hom.app Y (e.symm ι) = e.symm ι by rw [hσ']; rfl,
        e.apply_symm_apply] at hz
      exact hz.symm
    obtain ⟨y, hy, hyx⟩ := hle ((mem_maximalUnramifiedSubfieldSep_iff X Ω).mp hx)
    rwa [← Subtype.ext hyx]
  · intro hfix
    ext Y z
    change (genericPiOneHomSep X Ω σ).asIso.hom.app Y z = z
    obtain ⟨W, f, w, rfl, _, _⟩ :=
      fiber_in_connected_component (fiber (genericGeometricPoint X Ω)) Y z
    have : IsIntegral W.obj.left := isIntegral_of_isConnected_of_isNormalScheme W
    let _ := W.functionFieldAlgebra
    have hnat := ConcreteCategory.congr_hom ((genericPiOneHomSep X Ω σ).asIso.hom.naturality f) w
    simp only [FintypeCat.comp_apply] at hnat
    rw [hnat]
    suffices hWfix : (genericPiOneHomSep X Ω σ).asIso.hom.app W w = w by rw [hWfix]
    obtain ⟨e, he⟩ := genericFiberEquivAlgHom X Ω W
    apply e.injective; ext a; rw [he σ w a]
    exact congrArg Subtype.val
      (hfix ⟨e w a, _⟩ (fieldRange_le_maximalUnramifiedExtension X Ω W (e w) ⟨a, rfl⟩))

private theorem isGalois_maximalUnramifiedSubfieldSep [IsLocallyNoetherian X] [IsNormalScheme X] :
    IsGalois X.functionField (maximalUnramifiedSubfieldSep X Ω) := by
  rw [← InfiniteGalois.normal_iff_isGalois, ← ker_genericPiOneHomSep_eq_fixingSubgroup X Ω]
  exact (genericPiOneHomSep X Ω).toMonoidHom.normal_ker

/-- For any locally Noetherian normal integral scheme `X` and separably closed `Ω / k(X)`,
`maximalUnramifiedExtension X Ω` is a normal extension of `X.functionField`. -/
instance normal_maximalUnramifiedExtension [IsLocallyNoetherian X] [IsNormalScheme X] :
    Normal X.functionField (maximalUnramifiedExtension X Ω) :=
  have := isGalois_maximalUnramifiedSubfieldSep X Ω
  Normal.of_algEquiv (maximalUnramifiedSubfieldSepEquiv X Ω)

/-- For any locally Noetherian normal integral scheme `X` and separably closed `Ω / k(X)`,
`maximalUnramifiedExtension X Ω` is a Galois extension of `X.functionField`. -/
instance isGalois_maximalUnramifiedExtension [IsLocallyNoetherian X] [IsNormalScheme X] :
    IsGalois X.functionField (maximalUnramifiedExtension X Ω) where

private lemma functionFieldMap_congr {A B : Scheme.{u}} [IrreducibleSpace A] [IrreducibleSpace B]
    {f g : A ⟶ B} [IsDominant f] [IsDominant g] (h : f = g) :
    f.functionFieldMap = g.functionFieldMap := by
  subst h; rfl

/-- For a locally Noetherian normal integral scheme `X` and separably closed `Ω / k(X)`,
`maximalUnramifiedExtension X Ω` coincides with the supremum over Galois finite étale covers. -/
theorem maximalUnramifiedExtension_eq_iSup_isGalois [IsLocallyNoetherian X] [IsNormalScheme X] :
    maximalUnramifiedExtension X Ω =
      ⨆ (Y : FiniteEtaleScheme X) (_ : PreGaloisCategory.IsGalois Y),
        have : IsIntegral Y.obj.left := isIntegral_of_isConnected_of_isNormalScheme Y
        let _ := Y.functionFieldAlgebra
        ⨆ (ι : Y.obj.left.functionField →ₐ[X.functionField] Ω), ι.fieldRange := by
  refine le_antisymm ?_ (iSup_le fun Y ↦ iSup_le fun _ ↦ by
    have : IsIntegral Y.obj.left := isIntegral_of_isConnected_of_isNormalScheme Y
    let _ := Y.functionFieldAlgebra
    exact iSup_le fun ι ↦ fieldRange_le_maximalUnramifiedExtension X Ω Y ι)
  rw [maximalUnramifiedExtension_def]
  refine iSup_le fun Y ↦ iSup_le fun _ ↦ ?_
  let _ := Y.functionFieldAlgebra
  have : PreGaloisCategory.IsConnected Y := instIsConnectedOfConnectedSpace Y
  let Z : FiniteEtaleScheme X := galoisClosure Y
  let p : Z ⟶ Y := galoisClosureProj Y
  have : IsIntegral Z.obj.left := isIntegral_of_isConnected_of_isNormalScheme Z
  let _ := Z.functionFieldAlgebra
  have : IsDominant p.hom.left :=
    isDominant_of_isOpenMap p.hom.left p.hom.left.isOpenMap.isOpen_range
  have : IsDominant Y.obj.hom := isDominant_of_irreducibleSpace Y
  have : IsDominant Z.obj.hom := isDominant_of_irreducibleSpace Z
  have hp_comp : Y.obj.hom.functionFieldMap ≫ p.hom.left.functionFieldMap =
      Z.obj.hom.functionFieldMap :=
    (Scheme.Hom.functionFieldMap_comp p.hom.left Y.obj.hom).symm.trans
      (functionFieldMap_congr (Over.w p.hom))
  let fAlg : Y.obj.left.functionField →ₐ[X.functionField] Z.obj.left.functionField :=
    { toRingHom := p.hom.left.functionFieldMap.hom
      commutes' := fun r ↦ ConcreteCategory.congr_hom hp_comp r }
  have : Algebra.IsSeparable X.functionField Z.obj.left.functionField :=
    isSeparable_functionField_of_isIntegral Z
  refine iSup_le fun ι ↦ ?_
  let _ : Algebra Y.obj.left.functionField Z.obj.left.functionField := fAlg.toRingHom.toAlgebra
  let _ : Algebra Y.obj.left.functionField Ω := ι.toRingHom.toAlgebra
  have : IsScalarTower X.functionField Y.obj.left.functionField Z.obj.left.functionField :=
    IsScalarTower.of_algebraMap_eq fun r ↦ (fAlg.commutes r).symm
  have : Algebra.IsSeparable Y.obj.left.functionField Z.obj.left.functionField :=
    Algebra.isSeparable_tower_top_of_isSeparable X.functionField _ _
  let ι'₀ : Z.obj.left.functionField →ₐ[Y.obj.left.functionField] Ω := IsSepClosed.lift
  let ι' : Z.obj.left.functionField →ₐ[X.functionField] Ω :=
    { toRingHom := ι'₀.toRingHom
      commutes' := fun r ↦ by
        change ι'₀ (algebraMap X.functionField Z.obj.left.functionField r) = _
        rw [IsScalarTower.algebraMap_apply X.functionField Y.obj.left.functionField
          Z.obj.left.functionField r, ι'₀.commutes]
        exact ι.commutes r }
  have hle : ι.fieldRange ≤ ι'.fieldRange := fun _ ⟨a, ha⟩ ↦
    ⟨fAlg a, by rw [← ha]; exact ι'₀.commutes a⟩
  exact hle.trans (le_iSup_of_le Z (le_iSup_of_le inferInstance (le_iSup_of_le ι' le_rfl)))

/-- Membership characterization for `maximalUnramifiedExtension X Ω` on a locally Noetherian normal
integral scheme `X`. -/
theorem mem_maximalUnramifiedExtension_iff [IsLocallyNoetherian X] [IsNormalScheme X] {x : Ω} :
    x ∈ maximalUnramifiedExtension X Ω ↔
      ∃ (Y : FiniteEtaleScheme X) (_ : IsIntegral Y.obj.left),
        let _ := Y.functionFieldAlgebra
        ∃ ι : Y.obj.left.functionField →ₐ[X.functionField] Ω, x ∈ ι.fieldRange := by
  refine ⟨fun hx ↦ ?_, fun ⟨Y, _, ι, hx⟩ ↦ fieldRange_le_maximalUnramifiedExtension X Ω Y ι hx⟩
  let Ksep := separableClosure X.functionField Ω
  let xS : Ksep := ⟨x, maximalUnramifiedExtension_le_separableClosure X Ω hx⟩
  let E : IntermediateField X.functionField Ksep := IntermediateField.adjoin X.functionField {xS}
  have hE_le : E ≤ maximalUnramifiedSubfieldSep X Ω :=
    IntermediateField.adjoin_simple_le_iff.mpr ((mem_maximalUnramifiedSubfieldSep_iff X Ω).mpr hx)
  have : FiniteDimensional X.functionField E :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsAlgebraic.isAlgebraic xS).isIntegral
  have hker_le : (genericPiOneHomSep X Ω).toMonoidHom.ker ≤ E.fixingSubgroup := by
    rw [ker_genericPiOneHomSep_eq_fixingSubgroup X Ω]
    exact IntermediateField.fixingSubgroup_le hE_le
  let U_sub : Subgroup (Aut (fiber (genericGeometricPoint X Ω))) :=
    E.fixingSubgroup.map (genericPiOneHomSep X Ω).toMonoidHom
  have hpre : (genericPiOneHomSep X Ω) ⁻¹' (U_sub : Set _) = (E.fixingSubgroup : Set _) := by
    ext σ
    simp only [Set.mem_preimage, SetLike.mem_coe, U_sub, Subgroup.mem_map,
      ContinuousMonoidHom.coe_toMonoidHom]
    refine ⟨fun ⟨τ, hτ, hστ⟩ ↦ ?_, fun hσ ↦ ⟨σ, hσ, rfl⟩⟩
    have hdiff : τ⁻¹ * σ ∈ (genericPiOneHomSep X Ω).toMonoidHom.ker := by
      change genericPiOneHomSep X Ω (τ⁻¹ * σ) = 1
      rw [map_mul, map_inv, show genericPiOneHomSep X Ω τ = genericPiOneHomSep X Ω σ from hστ,
        inv_mul_cancel]
    simpa [mul_inv_cancel_left] using E.fixingSubgroup.mul_mem hτ (hker_le hdiff)
  have hU_open : IsOpen (U_sub : Set (Aut (fiber (genericGeometricPoint X Ω)))) := by
    have hquot : Topology.IsQuotientMap (genericPiOneHomSep X Ω) :=
      (genericPiOneHomSep X Ω).continuous.isClosedMap.isQuotientMap
        (genericPiOneHomSep X Ω).continuous (surjective_genericPiOneHomSep X Ω)
    rw [← hquot.isOpen_preimage, hpre]
    exact IntermediateField.fixingSubgroup_isOpen E
  let U : OpenSubgroup (Aut (fiber (genericGeometricPoint X Ω))) := ⟨U_sub, hU_open⟩
  let P := pointedConnectedObjectOfOpenSubgroup (fiber (genericGeometricPoint X Ω))
    (Aut (fiber (genericGeometricPoint X Ω))) U
  have hP_int : IsIntegral P.obj.obj.left := isIntegral_of_isConnected_of_isNormalScheme P.obj
  let _ := P.obj.functionFieldAlgebra
  obtain ⟨e, he⟩ := genericFiberEquivAlgHom X Ω P.obj
  let ι : P.obj.obj.left.functionField →ₐ[X.functionField] Ω := e P.pt
  let ιS : P.obj.obj.left.functionField →ₐ[X.functionField] Ksep :=
    ι.codRestrict Ksep.toSubalgebra fun a ↦
      maximalUnramifiedExtension_le_separableClosure X Ω
        (fieldRange_le_maximalUnramifiedExtension X Ω P.obj ι ⟨a, rfl⟩)
  have hstab_eq : ιS.fieldRange.fixingSubgroup = E.fixingSubgroup := by
    ext σ
    rw [IntermediateField.mem_fixingSubgroup_iff,
      ← show genericPiOneHomSep X Ω σ ∈ U ↔ σ ∈ E.fixingSubgroup from by
        change σ ∈ (genericPiOneHomSep X Ω) ⁻¹' (U_sub : Set _) ↔ _; rw [hpre]; rfl,
      ← openStabilizer_pointedConnectedObjectOfOpenSubgroup
        (fiber (genericGeometricPoint X Ω)) (Aut (fiber (genericGeometricPoint X Ω))) U,
      mem_openStabilizer_iff, mulAction_def]
    refine ⟨fun hfix ↦ e.injective <| AlgHom.ext fun a ↦ by
      rw [he σ P.pt a]; exact congrArg Subtype.val (hfix (ιS a) ⟨a, rfl⟩),
      fun hpt _ ⟨a, ha⟩ ↦ Subtype.ext <| by
        rw [← ha]; have := congrArg (fun f ↦ f a) (congrArg e hpt); rwa [he σ P.pt a] at this⟩
  have hrange_eq : ιS.fieldRange = E := by
    rw [← InfiniteGalois.fixedField_fixingSubgroup ιS.fieldRange, hstab_eq,
      InfiniteGalois.fixedField_fixingSubgroup]
  obtain ⟨a, ha⟩ : xS ∈ ιS.fieldRange :=
    hrange_eq.symm ▸ IntermediateField.mem_adjoin_simple_self _ _
  exact ⟨P.obj, hP_int, ι, ⟨a, congrArg Subtype.val ha⟩⟩

end MaximalUnramified

section GaloisCovers

variable {X : Scheme.{u}} [IsIntegral X]

private theorem degree_eq_finrank_functionField (Y : FiniteEtaleScheme X) [IsIntegral Y.obj.left] :
    let _ := Y.functionFieldAlgebra
    GaloisCategory.degree Y = Module.finrank X.functionField Y.obj.left.functionField := by
  classical
  dsimp only
  let _ := Y.functionFieldAlgebra
  have : FiniteDimensional X.functionField Y.obj.left.functionField :=
    finiteDimensional_functionField_of_isIntegral Y
  have : Algebra.IsSeparable X.functionField Y.obj.left.functionField :=
    isSeparable_functionField_of_isIntegral Y
  let Ω := SeparableClosure X.functionField
  let pb := Field.powerBasisOfFiniteOfSeparable X.functionField Y.obj.left.functionField
  have hsep : IsSeparable X.functionField pb.gen :=
    Algebra.IsSeparable.isSeparable X.functionField pb.gen
  rw [← GaloisCategory.card_fiber_eq_degree (fiber (genericGeometricPoint X Ω)) Y,
    Nat.card_congr (genericGeometricFiberEquiv X Ω Y),
    AlgHom.natCard_of_powerBasis pb hsep (IsSepClosed.splits_codomain _ hsep), pb.finrank]

private noncomputable def autToGalFunctionField (Y : FiniteEtaleScheme X) [IsIntegral Y.obj.left] :
    let _ := Y.functionFieldAlgebra
    Aut Y →* (Y.obj.left.functionField ≃ₐ[X.functionField] Y.obj.left.functionField) := by
  have : IsDominant Y.obj.hom := isDominant_of_irreducibleSpace Y
  let _ := Y.functionFieldAlgebra
  refine
    { toFun := fun φ ↦
        let f := φ.asIso.inv.hom.left
        let g := φ.asIso.hom.hom.left
        have : IsIso f := inferInstanceAs (IsIso ((Over.forget X).map φ.asIso.inv.hom))
        have : IsIso g := inferInstanceAs (IsIso ((Over.forget X).map φ.asIso.hom.hom))
        { toFun := f.functionFieldMap.hom, invFun := g.functionFieldMap.hom
          left_inv := fun a ↦ ConcreteCategory.congr_hom
            ((Scheme.Hom.functionFieldMap_comp g f).symm.trans
              ((functionFieldMap_congr (congrArg (fun m ↦ m.hom.left) φ.asIso.hom_inv_id)).trans
                Scheme.Hom.functionFieldMap_id)) a
          right_inv := fun a ↦ ConcreteCategory.congr_hom
            ((Scheme.Hom.functionFieldMap_comp f g).symm.trans
              ((functionFieldMap_congr (congrArg (fun m ↦ m.hom.left) φ.asIso.inv_hom_id)).trans
                Scheme.Hom.functionFieldMap_id)) a
          map_mul' := map_mul f.functionFieldMap.hom, map_add' := map_add f.functionFieldMap.hom
          commutes' := fun r ↦ ConcreteCategory.congr_hom
            ((Scheme.Hom.functionFieldMap_comp f Y.obj.hom).symm.trans
              (functionFieldMap_congr (Over.w φ.asIso.inv.hom))) r }
      map_one' := by
        ext a
        change ((𝟙 Y.obj.left : Y.obj.left ⟶ Y.obj.left).functionFieldMap.hom) a = a
        rw [Scheme.Hom.functionFieldMap_id]; rfl
      map_mul' := fun φ ψ ↦ by
        ext a
        have hinv : (φ * ψ).asIso.inv.hom.left = φ.asIso.inv.hom.left ≫ ψ.asIso.inv.hom.left :=
          congrArg (fun (m : Y ⟶ Y) ↦ m.hom.left)
            (by rw [Aut.mul_asIso, Iso.trans_inv] : (φ * ψ).asIso.inv = φ.asIso.inv ≫ ψ.asIso.inv)
        have : IsIso φ.asIso.inv.hom.left :=
          inferInstanceAs (IsIso ((Over.forget X).map φ.asIso.inv.hom))
        have : IsIso ψ.asIso.inv.hom.left :=
          inferInstanceAs (IsIso ((Over.forget X).map ψ.asIso.inv.hom))
        exact ConcreteCategory.congr_hom ((functionFieldMap_congr hinv).trans
          (Scheme.Hom.functionFieldMap_comp φ.asIso.inv.hom.left ψ.asIso.inv.hom.left)) a }

private theorem injective_autToGalFunctionField (Y : FiniteEtaleScheme X) [IsIntegral Y.obj.left] :
    let _ := Y.functionFieldAlgebra
    Function.Injective (autToGalFunctionField Y) := by
  dsimp only
  let _ := Y.functionFieldAlgebra
  intro φ ψ h
  have : IsIso φ.asIso.inv.hom.left := inferInstanceAs (IsIso ((Over.forget X).map φ.asIso.inv.hom))
  have : IsIso ψ.asIso.inv.hom.left := inferInstanceAs (IsIso ((Over.forget X).map ψ.asIso.inv.hom))
  let _ : Y.obj.left.Over X := ⟨Y.obj.hom⟩
  have : IsSeparated (Y.obj.left ↘ X) := show IsSeparated Y.obj.hom from inferInstance
  have : φ.asIso.inv.hom.left.IsOver X := ⟨Over.w φ.asIso.inv.hom⟩
  have : ψ.asIso.inv.hom.left.IsOver X := ⟨Over.w ψ.asIso.inv.hom⟩
  have hleft : φ.asIso.inv.hom.left = ψ.asIso.inv.hom.left :=
    Scheme.Hom.ext_of_functionFieldMap_eq X (CommRingCat.hom_ext <| RingHom.ext fun a ↦
      AlgEquiv.congr_fun h a)
  exact inv_injective (Aut.ext (Iso.ext (ObjectProperty.hom_ext _ (Over.OverMorphism.ext hleft))))

/-- For any integral scheme `X` and any integral Galois finite étale cover `Y` of `X`, the function
field extension `k(Y) / k(X)` is Galois. -/
theorem isGalois_functionField_of_isGalois (Y : FiniteEtaleScheme X) [IsIntegral Y.obj.left]
    [PreGaloisCategory.IsGalois Y] :
    let _ := Y.functionFieldAlgebra
    IsGalois X.functionField Y.obj.left.functionField := by
  let _ := Y.functionFieldAlgebra
  have : FiniteDimensional X.functionField Y.obj.left.functionField :=
    finiteDimensional_functionField_of_isIntegral Y
  have hcard_aut : Nat.card (Aut Y) =
      Module.finrank X.functionField Y.obj.left.functionField := by
    rw [← degree_eq_finrank_functionField Y]
    exact (PreGaloisCategory.isGalois_iff_card_aut_eq_degree Y).mp inferInstance
  exact IsGalois.of_card_aut_eq_finrank X.functionField Y.obj.left.functionField
    (le_antisymm (Nat.card_eq_fintype_card.trans_le AlgEquiv.card_le)
      (hcard_aut ▸ Nat.card_le_card_of_injective (autToGalFunctionField Y)
        (injective_autToGalFunctionField Y)))

/-- For any integral scheme `X` and any integral Galois finite étale cover `Y` of `X`, the
automorphism group `Aut Y` is canonically isomorphic to `Gal(k(Y) / k(X))` via inverse pullback on
function fields. -/
noncomputable def autMulEquivGalFunctionField (Y : FiniteEtaleScheme X) [IsIntegral Y.obj.left]
    [PreGaloisCategory.IsGalois Y] :
    let _ := Y.functionFieldAlgebra
    Aut Y ≃* (Y.obj.left.functionField ≃ₐ[X.functionField] Y.obj.left.functionField) := by
  classical
  let _ := Y.functionFieldAlgebra
  have : FiniteDimensional X.functionField Y.obj.left.functionField :=
    finiteDimensional_functionField_of_isIntegral Y
  have : IsGalois X.functionField Y.obj.left.functionField := isGalois_functionField_of_isGalois Y
  have : Fintype (Aut Y) := Fintype.ofFinite (Aut Y)
  have hcard_eq : Fintype.card (Aut Y) =
      Fintype.card (Y.obj.left.functionField ≃ₐ[X.functionField] Y.obj.left.functionField) := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
      IsGalois.card_aut_eq_finrank, ← degree_eq_finrank_functionField Y]
    exact (PreGaloisCategory.isGalois_iff_card_aut_eq_degree Y).mp inferInstance
  exact MulEquiv.ofBijective (autToGalFunctionField Y)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨injective_autToGalFunctionField Y, hcard_eq⟩)

/-- Action of `autMulEquivGalFunctionField Y φ` on `a : Y.obj.left.functionField`. -/
@[simp]
theorem autMulEquivGalFunctionField_apply (Y : FiniteEtaleScheme X) [IsIntegral Y.obj.left]
    [PreGaloisCategory.IsGalois Y] (φ : Aut Y) (a : Y.obj.left.functionField) :
    have : IsIso φ.asIso.inv.hom.left :=
      inferInstanceAs (IsIso ((Over.forget X).map φ.asIso.inv.hom))
    autMulEquivGalFunctionField Y φ a = φ.asIso.inv.hom.left.functionFieldMap.hom a := by
  simp [autMulEquivGalFunctionField, autToGalFunctionField]

end GaloisCovers

/-! ### 4. Main Theorem, Specialization to Fields, and Triviality Equivalences -/

section MainTheorem

private theorem continuous_algEquivConj {K A B : Type*} [Field K] [Field A] [Field B]
    [Algebra K A] [Algebra K B] (g : A ≃ₐ[K] B) :
    Continuous (fun σ : A ≃ₐ[K] A ↦ g.symm.trans (σ.trans g)) := by
  let φ : (A ≃ₐ[K] A) →* (B ≃ₐ[K] B) :=
    { toFun := fun σ ↦ g.symm.trans (σ.trans g)
      map_one' := by ext y; simp
      map_mul' := fun _ _ ↦ by ext y; simp }
  refine continuous_of_continuousAt_one φ ?_
  rw [ContinuousAt, map_one, Filter.tendsto_def]
  intro s hs
  rw [krullTopology_mem_nhds_one_iff] at hs ⊢
  obtain ⟨F, hF_fin, hFs⟩ := hs
  let F' : IntermediateField K A := F.map g.symm.toAlgHom
  let l : F →ₗ[K] F' :=
    { toFun := fun x ↦ ⟨g.symm x.1, ⟨x.1, x.2, rfl⟩⟩
      map_add' := fun _ _ ↦ Subtype.ext (map_add g.symm _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (map_smul g.symm _ _) }
  have hF'_fin : FiniteDimensional K F' :=
    Module.Finite.of_surjective l fun ⟨_, ⟨y, hy, rfl⟩⟩ ↦ ⟨⟨y, hy⟩, rfl⟩
  refine ⟨F', hF'_fin, fun σ hσ ↦ hFs fun ⟨y, hy⟩ ↦ ?_⟩
  have hfix : σ (g.symm y) = g.symm y := hσ ⟨g.symm y, ⟨y, hy, rfl⟩⟩
  change g (σ (g.symm y)) = y
  rw [hfix, g.apply_symm_apply]

private noncomputable def algEquivGalContinuousMulEquiv {K E₁ E₂ : Type*}
    [Field K] [Field E₁] [Field E₂] [Algebra K E₁] [Algebra K E₂] (e : E₁ ≃ₐ[K] E₂) :
    (E₁ ≃ₐ[K] E₁) ≃ₜ* (E₂ ≃ₐ[K] E₂) where
  toFun σ := e.symm.trans (σ.trans e)
  invFun τ := e.symm.symm.trans (τ.trans e.symm)
  left_inv _ := by ext x; simp
  right_inv _ := by ext y; simp
  map_mul' _ _ := by ext y; simp
  continuous_toFun := continuous_algEquivConj e
  continuous_invFun := continuous_algEquivConj e.symm

variable (X : Scheme.{u}) [IsIntegral X] [IsLocallyNoetherian X] [IsNormalScheme X]
  (Ω : Type u) [Field Ω] [IsSepClosed Ω] [Algebra X.functionField Ω]

private instance normal_maximalUnramifiedSubfieldSep :
    Normal X.functionField (maximalUnramifiedSubfieldSep X Ω) :=
  (isGalois_maximalUnramifiedSubfieldSep X Ω).to_normal

private noncomputable def genericPiOneQuotientMulEquiv :
    Gal(separableClosure X.functionField Ω/X.functionField) ⧸
        (maximalUnramifiedSubfieldSep X Ω).fixingSubgroup ≃*
      Aut (fiber (genericGeometricPoint X Ω)) :=
  QuotientGroup.liftEquiv _ (surjective_genericPiOneHomSep X Ω)
    (ker_genericPiOneHomSep_eq_fixingSubgroup X Ω).symm

private theorem continuous_genericPiOneQuotientMulEquiv :
    Continuous (genericPiOneQuotientMulEquiv X Ω) :=
  (QuotientGroup.isQuotientMap_mk _).continuous_iff.mpr (genericPiOneHomSep X Ω).continuous

private noncomputable def genericPiOneQuotientContinuousMulEquiv :
    Gal(separableClosure X.functionField Ω/X.functionField) ⧸
        (maximalUnramifiedSubfieldSep X Ω).fixingSubgroup ≃ₜ*
      Aut (fiber (genericGeometricPoint X Ω)) where
  __ := genericPiOneQuotientMulEquiv X Ω
  __ := Continuous.homeoOfEquivCompactToT2 (f := (genericPiOneQuotientMulEquiv X Ω).toEquiv)
    (continuous_genericPiOneQuotientMulEquiv X Ω)

/-- **Grothendieck's SGA1 generic-fiber computation of `π₁`**: for any locally Noetherian normal
integral scheme `X` and separably closed field extension `Ω / k(X)`, the étale fundamental group
`Aut (fiber (genericGeometricPoint X Ω))` is canonically topologically isomorphic to
`Gal(maximalUnramifiedExtension X Ω / k(X))`. -/
noncomputable def autFiberGenericContinuousMulEquivGal :
    Aut (fiber (genericGeometricPoint X Ω)) ≃ₜ*
      (maximalUnramifiedExtension X Ω ≃ₐ[X.functionField] maximalUnramifiedExtension X Ω) :=
  have : Normal X.functionField (separableClosure X.functionField Ω) := IsGalois.to_normal
  (genericPiOneQuotientContinuousMulEquiv X Ω).symm.trans
    ((TauCeti.quotientFixingSubgroupEquiv X.functionField (separableClosure X.functionField Ω)
      (maximalUnramifiedSubfieldSep X Ω)).trans
      (algEquivGalContinuousMulEquiv (maximalUnramifiedSubfieldSepEquiv X Ω)))

/-- **Inverse SGA1 generic-fiber isomorphism**: canonical topological group isomorphism
`Gal(maximalUnramifiedExtension X Ω / k(X)) ≃ₜ* Aut (fiber (genericGeometricPoint X Ω))`. -/
noncomputable def galContinuousMulEquivAutFiberGeneric :
    (maximalUnramifiedExtension X Ω ≃ₐ[X.functionField] maximalUnramifiedExtension X Ω) ≃ₜ*
      Aut (fiber (genericGeometricPoint X Ω)) :=
  (autFiberGenericContinuousMulEquivGal X Ω).symm

/-- The inverse of `galContinuousMulEquivAutFiberGeneric` is
`autFiberGenericContinuousMulEquivGal`. -/
@[simp]
theorem galContinuousMulEquivAutFiberGeneric_symm :
    (galContinuousMulEquivAutFiberGeneric X Ω).symm =
      autFiberGenericContinuousMulEquivGal X Ω := by rfl

/-- The inverse of `autFiberGenericContinuousMulEquivGal` is
`galContinuousMulEquivAutFiberGeneric`. -/
@[simp]
theorem autFiberGenericContinuousMulEquivGal_symm :
    (autFiberGenericContinuousMulEquivGal X Ω).symm =
      galContinuousMulEquivAutFiberGeneric X Ω := by rfl

/-- Naturality of `autFiberGenericContinuousMulEquivGal` on `mapAutFiber (genericPointHom X) rfl`
for an arbitrary separably closed extension `Ω / k(X)`: evaluating on
`x : maximalUnramifiedExtension X Ω` coincides with applying `σ ∈ Gal(k(X)^s / k(X))`. -/
@[simp]
theorem autFiberGenericContinuousMulEquivGal_mapAutFiber_galSepClosure_apply
    (σ : Gal(separableClosure X.functionField Ω/X.functionField))
    (x : maximalUnramifiedExtension X Ω) :
    ((autFiberGenericContinuousMulEquivGal X Ω
        (mapAutFiber (genericPointHom X)
          (x := Spec.map (CommRingCat.ofHom (algebraMap X.functionField Ω)))
          (y := genericGeometricPoint X Ω) rfl
          (galSepClosureContinuousMulEquivAutFiber X.functionField Ω σ))) x : Ω) =
      (σ ⟨x.1, maximalUnramifiedExtension_le_separableClosure X Ω x.2⟩ : Ω) := by
  let Lsep := maximalUnramifiedSubfieldSep X Ω
  have : Normal X.functionField (separableClosure X.functionField Ω) := IsGalois.to_normal
  have hmk : genericPiOneQuotientContinuousMulEquiv X Ω
      (σ : Gal(separableClosure X.functionField Ω/X.functionField) ⧸ Lsep.fixingSubgroup) =
      genericPiOneHomSep X Ω σ := rfl
  have hstep : autFiberGenericContinuousMulEquivGal X Ω (genericPiOneHomSep X Ω σ) =
      algEquivGalContinuousMulEquiv (maximalUnramifiedSubfieldSepEquiv X Ω)
        (AlgEquiv.restrictNormalHom Lsep σ) := by
    rw [autFiberGenericContinuousMulEquivGal, ContinuousMulEquiv.trans_apply, ← hmk,
      ContinuousMulEquiv.symm_apply_apply, ContinuousMulEquiv.trans_apply,
      TauCeti.quotientFixingSubgroupEquiv_mk]
  rw [← genericPiOneHomSep_apply, hstep]
  change ((maximalUnramifiedSubfieldSepEquiv X Ω
      ((AlgEquiv.restrictNormalHom Lsep σ)
        ((maximalUnramifiedSubfieldSepEquiv X Ω).symm x))) : Ω) = _
  exact congrArg Subtype.val
    (AlgEquiv.restrictNormal_commutes σ Lsep ((maximalUnramifiedSubfieldSepEquiv X Ω).symm x))

/-- Fiber-action characterization of `galContinuousMulEquivAutFiberGeneric`: on the generic
geometric fiber of an integral finite étale cover `Y`,
`τ ∈ Gal(maximalUnramifiedExtension X Ω / k(X))` acts by postcomposition on `k(Y) →ₐ[k(X)] Ω`. -/
@[simp]
theorem genericGeometricFiberEquiv_galContinuousMulEquivAutFiberGeneric_apply
    (Y : FiniteEtaleScheme X) [IsIntegral Y.obj.left]
    (τ : maximalUnramifiedExtension X Ω ≃ₐ[X.functionField] maximalUnramifiedExtension X Ω)
    (z : (fiber (genericGeometricPoint X Ω)).obj Y) (a : Y.obj.left.functionField) :
    let _ := Y.functionFieldAlgebra
    genericGeometricFiberEquiv X Ω Y
        ((galContinuousMulEquivAutFiberGeneric X Ω τ).asIso.hom.app Y z) a =
      (τ ⟨genericGeometricFiberEquiv X Ω Y z a,
        fieldRange_le_maximalUnramifiedExtension X Ω Y (genericGeometricFiberEquiv X Ω Y z)
          ⟨a, rfl⟩⟩ : Ω) := by
  let _ := Y.functionFieldAlgebra
  obtain ⟨σ, hσ⟩ := surjective_genericPiOneHomSep X Ω (galContinuousMulEquivAutFiberGeneric X Ω τ)
  have hτ : autFiberGenericContinuousMulEquivGal X Ω (genericPiOneHomSep X Ω σ) = τ := by
    rw [hσ, ← autFiberGenericContinuousMulEquivGal_symm, ContinuousMulEquiv.apply_symm_apply]
  rw [← hσ, genericGeometricFiberEquiv, (genericFiberEquivAlgHom X Ω Y).2 σ z a, ← hτ,
    genericPiOneHomSep_apply, autFiberGenericContinuousMulEquivGal_mapAutFiber_galSepClosure_apply]

/-- When `Ω / k(X)` is Galois (e.g., `Ω = SeparableClosure X.functionField`),
`autFiberGenericContinuousMulEquivGal` sends `mapAutFiber (genericPointHom X) rfl` of
`galContinuousMulEquivAutFiber X.functionField Ω σ` to `AlgEquiv.restrictNormalHom _ σ`. -/
@[simp]
theorem autFiberGenericContinuousMulEquivGal_mapAutFiber_gal [IsGalois X.functionField Ω]
    (σ : Gal(Ω/X.functionField)) :
    autFiberGenericContinuousMulEquivGal X Ω
        (mapAutFiber (genericPointHom X)
          (x := Spec.map (CommRingCat.ofHom (algebraMap X.functionField Ω)))
          (y := genericGeometricPoint X Ω) rfl
          (galContinuousMulEquivAutFiber X.functionField Ω σ)) =
      AlgEquiv.restrictNormalHom (maximalUnramifiedExtension X Ω) σ := by
  ext x
  rw [← galSepClosure_restrictNormal_eq_gal X.functionField Ω σ]
  change ((autFiberGenericContinuousMulEquivGal X Ω _) x : Ω) =
    (AlgEquiv.restrictNormalHom (maximalUnramifiedExtension X Ω) σ x : Ω)
  rw [autFiberGenericContinuousMulEquivGal_mapAutFiber_galSepClosure_apply,
    AlgEquiv.restrictNormalHom_apply]
  exact AlgEquiv.restrictNormal_commutes σ (separableClosure X.functionField Ω) _

/-- Inverse intertwining of `galContinuousMulEquivAutFiberGeneric` with
`mapAutFiber (genericPointHom X) rfl` when `Ω / k(X)` is Galois. -/
@[simp]
theorem galContinuousMulEquivAutFiberGeneric_restrictNormalHom [IsGalois X.functionField Ω]
    (σ : Gal(Ω/X.functionField)) :
    galContinuousMulEquivAutFiberGeneric X Ω
        (AlgEquiv.restrictNormalHom (maximalUnramifiedExtension X Ω) σ) =
      mapAutFiber (genericPointHom X)
        (x := Spec.map (CommRingCat.ofHom (algebraMap X.functionField Ω)))
        (y := genericGeometricPoint X Ω) rfl
        (galContinuousMulEquivAutFiber X.functionField Ω σ) := by
  rw [← autFiberGenericContinuousMulEquivGal_mapAutFiber_gal X Ω σ,
    ← autFiberGenericContinuousMulEquivGal_symm, ContinuousMulEquiv.symm_apply_apply]

/-- For a locally Noetherian normal integral scheme `X` and separably closed `Ω / k(X)`, the étale
fundamental group at the generic geometric point is trivial if and only if
`maximalUnramifiedExtension X Ω = ⊥`. -/
theorem subsingleton_aut_fiber_generic_iff_maximalUnramifiedExtension_eq_bot :
    Subsingleton (Aut (fiber (genericGeometricPoint X Ω))) ↔
      maximalUnramifiedExtension X Ω = ⊥ := by
  rw [(autFiberGenericContinuousMulEquivGal X Ω).toEquiv.subsingleton_congr]
  constructor
  · intro hsub
    let Lsep := maximalUnramifiedSubfieldSep X Ω
    have hfix : Lsep.fixingSubgroup = ⊤ := by
      ext σ
      simp only [Subgroup.mem_top, iff_true, IntermediateField.mem_fixingSubgroup_iff]
      intro x hx
      apply Subtype.ext
      have h1 : autFiberGenericContinuousMulEquivGal X Ω (genericPiOneHomSep X Ω σ) = 1 :=
        Subsingleton.elim _ _
      have := congrArg (fun (f : maximalUnramifiedExtension X Ω ≃ₐ[X.functionField]
          maximalUnramifiedExtension X Ω) ↦ (f ⟨x.1, hx⟩ : Ω)) h1
      rwa [genericPiOneHomSep_apply,
        autFiberGenericContinuousMulEquivGal_mapAutFiber_galSepClosure_apply] at this
    have hLsep : Lsep = ⊥ := by
      rw [← InfiniteGalois.fixedField_fixingSubgroup Lsep, hfix, InfiniteGalois.fixedField_bot]
    refine le_antisymm (fun y hy ↦ ?_) bot_le
    have hy' : (⟨y, maximalUnramifiedExtension_le_separableClosure X Ω hy⟩ :
        separableClosure X.functionField Ω) ∈ Lsep := hy
    rw [hLsep, IntermediateField.mem_bot] at hy'
    obtain ⟨r, hr⟩ := hy'
    exact IntermediateField.mem_bot.mpr ⟨r, congrArg Subtype.val hr⟩
  · intro hbot
    refine ⟨fun a b ↦ ?_⟩
    ext ⟨x, hx⟩
    rw [hbot, IntermediateField.mem_bot] at hx
    obtain ⟨r, rfl⟩ := hx
    exact congrArg Subtype.val ((a.commutes r).trans (b.commutes r).symm)

/-- For a locally Noetherian normal integral scheme `X` and separably closed `Ω / k(X)`, the étale
fundamental group at the generic geometric point is trivial if and only if every connected finite
étale cover of `X` is an isomorphism. -/
theorem subsingleton_aut_fiber_generic_iff_forall_isConnected_isIso :
    Subsingleton (Aut (fiber (genericGeometricPoint X Ω))) ↔
      ∀ Y : FiniteEtaleScheme X, PreGaloisCategory.IsConnected Y → IsIso Y.obj.hom := by
  constructor
  · intro hsub Y hY
    have htr : MulAction.IsPretransitive (Aut (fiber (genericGeometricPoint X Ω)))
        ((fiber (genericGeometricPoint X Ω)).obj Y) :=
      FiberFunctor.isPretransitive_of_isConnected (fiber (genericGeometricPoint X Ω)) Y
    have hsubF : Subsingleton ((fiber (genericGeometricPoint X Ω)).obj Y) :=
      ⟨fun a b ↦ by obtain ⟨σ, rfl⟩ := htr.exists_smul_eq a b; rw [Subsingleton.elim σ 1, one_smul]⟩
    have hdeg : GaloisCategory.degree Y = 1 := by
      rw [← GaloisCategory.card_fiber_eq_degree (fiber (genericGeometricPoint X Ω)) Y]
      exact Nat.card_eq_one_iff_unique.mpr
        ⟨hsubF, nonempty_fiber_of_isConnected (fiber (genericGeometricPoint X Ω)) Y⟩
    exact (finrank_eq_one_iff_isIso Y (genericPoint X)).mp
      ((finrank_eq_degree Y (genericPoint X)).trans hdeg)
  · intro hall
    rw [subsingleton_aut_fiber_generic_iff_maximalUnramifiedExtension_eq_bot]
    refine le_antisymm ?_ bot_le
    rw [maximalUnramifiedExtension_def]
    refine iSup_le fun Y ↦ iSup_le fun _ ↦ ?_
    let _ := Y.functionFieldAlgebra
    have : PreGaloisCategory.IsConnected Y := instIsConnectedOfConnectedSpace Y
    have : IsIso Y.obj.hom := hall Y inferInstance
    have : IsIso Y.obj.hom.functionFieldMap :=
      ⟨(inv Y.obj.hom).functionFieldMap,
        (Scheme.Hom.functionFieldMap_comp (inv Y.obj.hom) Y.obj.hom).symm.trans
          ((functionFieldMap_congr (IsIso.inv_hom_id Y.obj.hom)).trans
            Scheme.Hom.functionFieldMap_id),
        (Scheme.Hom.functionFieldMap_comp Y.obj.hom (inv Y.obj.hom)).symm.trans
          ((functionFieldMap_congr (IsIso.hom_inv_id Y.obj.hom)).trans
            Scheme.Hom.functionFieldMap_id)⟩
    refine iSup_le fun ι _ ⟨a, ha⟩ ↦ ?_
    obtain ⟨r, hr⟩ := (ConcreteCategory.bijective_of_isIso Y.obj.hom.functionFieldMap).2 a
    exact IntermediateField.mem_bot.mpr ⟨r, by rw [← ha, ← hr]; exact (ι.commutes r).symm⟩

end MainTheorem

section SpecFieldSpecialization

private theorem isIso_genericPointHom_spec_field (K : Type u) [Field K] :
    IsIso (genericPointHom (Spec (.of K))) := by
  let S := Spec (.of K)
  let η : Spec S.functionField ⟶ S := S.fromSpecStalk (genericPoint S)
  have hfrac : IsFractionRing Γ(S, ⊤) S.functionField :=
    functionField_isFractionRing_of_isAffineOpen S ⊤ (isAffineOpen_top S)
  have hgerm_surj : Function.Surjective (S.germToFunctionField ⊤).hom := fun z ↦ by
    let _ : Algebra Γ(S, ⊤) S.functionField := (S.germToFunctionField ⊤).hom.toAlgebra
    obtain ⟨a, ⟨b, hb⟩, rfl⟩ := IsLocalization.exists_mk'_eq (nonZeroDivisors Γ(S, ⊤)) z
    have hbU : IsUnit b := by
      rw [← MulEquiv.isUnit_map (Scheme.ΓSpecIso (.of K)).commRingCatIsoToRingEquiv.toMulEquiv]
      exact (map_ne_zero_of_mem_nonZeroDivisors _
        (Scheme.ΓSpecIso (.of K)).commRingCatIsoToRingEquiv.injective hb).isUnit
    obtain ⟨u, rfl⟩ := hbU
    refine ⟨a * ↑u⁻¹, ?_⟩
    exact (IsLocalization.mk'_eq_iff_eq_mul.mpr <| by
      change (S.germToFunctionField ⊤).hom a =
        (S.germToFunctionField ⊤).hom (a * ↑u⁻¹) * (S.germToFunctionField ⊤).hom ↑u
      rw [← map_mul, mul_assoc, Units.inv_mul, mul_one]).symm
  have happ : η.appTop ≫ (Scheme.ΓSpecIso S.functionField).hom = S.germToFunctionField ⊤ := by
    have hη : genericPoint S ∈ (⊤ : S.Opens) := trivial
    have h1 := Scheme.fromSpecStalk_app hη
    change η.app ⊤ ≫
        (Spec S.functionField).presheaf.map (eqToHom (Scheme.Hom.preimage_top η).symm).op ≫
        (Scheme.ΓSpecIso S.functionField).hom = _
    rw [h1]
    simp only [Category.assoc]
    have hres : (Spec S.functionField).presheaf.map (homOfLE (le_top : η ⁻¹ᵁ ⊤ ≤ ⊤)).op ≫
        (Spec S.functionField).presheaf.map
          (eqToHom (Scheme.Hom.preimage_top η).symm).op = 𝟙 _ := by
      rw [← CategoryTheory.Functor.map_comp, ← op_comp]
      exact CategoryTheory.Functor.map_id _ _
    change S.germToFunctionField ⊤ ≫ (Scheme.ΓSpecIso S.functionField).inv ≫
      ((Spec S.functionField).presheaf.map (homOfLE (le_top : η ⁻¹ᵁ ⊤ ≤ ⊤)).op ≫
        (Spec S.functionField).presheaf.map (eqToHom (Scheme.Hom.preimage_top η).symm).op) ≫
      (Scheme.ΓSpecIso S.functionField).hom = _
    rw [hres, Category.id_comp, Iso.inv_hom_id, Category.comp_id]
  have : IsIso (η.appTop ≫ (Scheme.ΓSpecIso S.functionField).hom) := by
    rw [happ, ConcreteCategory.isIso_iff_bijective]
    exact ⟨S.germToFunctionField_injective ⊤, hgerm_surj⟩
  have : IsIso η.appTop :=
    IsIso.of_isIso_comp_right η.appTop (Scheme.ΓSpecIso S.functionField).hom
  have : IsIso (Spec.map η.appTop) := inferInstanceAs (IsIso (Scheme.Spec.map η.appTop.op))
  have : IsIso (η ≫ S.isoSpec.hom) := by rw [← Scheme.isoSpec_hom_naturality η]; infer_instance
  exact IsIso.of_isIso_comp_right η S.isoSpec.hom

private noncomputable def specFieldFunctionFieldIso (K : Type u) [Field K] :
    (Spec (.of K)).functionField ≅ .of K :=
  have : IsIso (genericPointHom (Spec (.of K))) := isIso_genericPointHom_spec_field K
  have : IsIso (inv (genericPointHom (Spec (.of K)))).appTop :=
    inferInstanceAs (IsIso (Scheme.Γ.map (inv (genericPointHom (Spec (.of K)))).op))
  asIso ((Scheme.ΓSpecIso (Spec (.of K)).functionField).inv ≫
    (inv (genericPointHom (Spec (.of K)))).appTop ≫ (Scheme.ΓSpecIso (.of K)).hom)

private theorem specMap_specFieldFunctionFieldIso (K : Type u) [Field K] :
    have : IsIso (genericPointHom (Spec (.of K))) := isIso_genericPointHom_spec_field K
    Spec.map (specFieldFunctionFieldIso K).hom = inv (genericPointHom (Spec (.of K))) := by
  have : IsIso (genericPointHom (Spec (.of K))) := isIso_genericPointHom_spec_field K
  let fInv : Spec (.of K) ⟶ Spec (Spec (.of K)).functionField :=
    inv (genericPointHom (Spec (.of K)))
  change Spec.map ((Scheme.ΓSpecIso (Spec (.of K)).functionField).inv ≫
    fInv.appTop ≫ (Scheme.ΓSpecIso (.of K)).hom) = fInv
  rw [Spec.map_comp, Spec.map_comp, ← Scheme.isoSpec_Spec_inv, ← Scheme.isoSpec_Spec_hom,
    Scheme.isoSpec_hom_naturality fInv, Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- For any field `K` and any field extension `Ω / k(Spec K)`, `maximalUnramifiedExtension` of
`Spec (.of K)` inside `Ω` equals the full separable closure of `k(Spec K)` in `Ω`. -/
theorem maximalUnramifiedExtension_spec_field_eq_separableClosure (K Ω : Type u) [Field K]
    [Field Ω] [Algebra (Spec (.of K)).functionField Ω] :
    maximalUnramifiedExtension (Spec (.of K)) Ω =
      separableClosure (Spec (.of K)).functionField Ω := by
  refine le_antisymm (maximalUnramifiedExtension_le_separableClosure (Spec (.of K)) Ω) ?_
  let S := Spec (.of K)
  let F := S.functionField
  have : IsIso (genericPointHom S) := isIso_genericPointHom_spec_field K
  intro x hx
  let E : IntermediateField F Ω := IntermediateField.adjoin F {x}
  have hsep_x : IsSeparable F x := mem_separableClosure_iff.mp hx
  have : FiniteDimensional F E := IntermediateField.adjoin.finiteDimensional hsep_x.isIntegral
  have : Algebra.IsSeparable F E :=
    (IntermediateField.isSeparable_adjoin_simple_iff_isSeparable F Ω).mpr hsep_x
  have hE_et : Algebra.Etale F E := Algebra.Etale.of_isSeparable F E
  let fSpec : Spec (.of E) ⟶ Spec (.of F) := Spec.map (CommRingCat.ofHom (algebraMap F E))
  have : IsFinite fSpec :=
    (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr inferInstance)
  have : Etale fSpec :=
    (HasRingHomProperty.Spec_iff (P := @Etale)).mpr (RingHom.etale_algebraMap.mpr hE_et)
  let f : Spec (.of E) ⟶ S := fSpec ≫ genericPointHom S
  let Y : FiniteEtaleScheme S :=
    ⟨Over.mk f, (finiteEtaleSchemeProperty_iff (Over.mk f)).mpr
      ⟨show IsFinite f from inferInstance, show Etale f from inferInstance⟩⟩
  have hY_int : IsIntegral Y.obj.left := inferInstanceAs (IsIntegral (Spec (.of E)))
  have : IsIso (genericPointHom (Spec (.of E))) := isIso_genericPointHom_spec_field E
  have : IsDominant Y.obj.hom := isDominant_of_irreducibleSpace Y
  let _ := Y.functionFieldAlgebra
  let ψE : (Spec (.of E)).functionField ≅ .of E := specFieldFunctionFieldIso E
  have hcomm_ψE : Y.obj.hom.functionFieldMap ≫ ψE.hom = CommRingCat.ofHom (algebraMap F E) := by
    apply Spec.map_injective
    rw [Spec.map_comp, specMap_specFieldFunctionFieldIso E]
    have hsq := Y.obj.hom.SpecMap_functionFieldMap_fromSpecStalk
    change Spec.map Y.obj.hom.functionFieldMap ≫ genericPointHom S =
      genericPointHom (Spec (.of E)) ≫ fSpec ≫ genericPointHom S at hsq
    rw [← Category.assoc] at hsq
    rw [(cancel_mono (genericPointHom S)).mp hsq, IsIso.inv_hom_id_assoc]
  let ι : Y.obj.left.functionField →ₐ[F] Ω :=
    E.val.comp
      { toRingHom := ψE.hom.hom
        commutes' := fun r ↦ ConcreteCategory.congr_hom hcomm_ψE r }
  have hx_mem : x ∈ ι.fieldRange := by
    refine ⟨ψE.inv ⟨x, IntermediateField.mem_adjoin_simple_self F x⟩, ?_⟩
    change E.val (ψE.hom (ψE.inv ⟨x, IntermediateField.mem_adjoin_simple_self F x⟩)) = x
    have hinv : ψE.hom (ψE.inv ⟨x, IntermediateField.mem_adjoin_simple_self F x⟩) =
        ⟨x, IntermediateField.mem_adjoin_simple_self F x⟩ :=
      ConcreteCategory.congr_hom ψE.inv_hom_id _
    rw [hinv]; rfl
  exact fieldRange_le_maximalUnramifiedExtension S Ω Y ι hx_mem

end SpecFieldSpecialization

/-! ### 5. Positive and Negative Witnesses -/

section Witnesses

/-- Trivial witness: for any separably closed field `K`, `maximalUnramifiedExtension (Spec K) K` is
trivial (`⊥`). -/
theorem maximalUnramifiedExtension_spec_isSepClosed_eq_bot (K : Type u) [Field K] [IsSepClosed K]
    [Algebra (Spec (.of K)).functionField K] :
    maximalUnramifiedExtension (Spec (.of K)) K = ⊥ := by
  let eK : (Spec (.of K)).functionField ≃+* K :=
    (specFieldFunctionFieldIso K).commRingCatIsoToRingEquiv
  have : IsSepClosed (Spec (.of K)).functionField :=
    ⟨fun p hp ↦ by
      simpa [Polynomial.map_map] using
        (IsSepClosed.splits_of_separable (p.map eK.toRingHom) hp.map).map eK.symm.toRingHom⟩
  rw [maximalUnramifiedExtension_spec_field_eq_separableClosure,
    IsSepClosed.separableClosure_eq_bot_iff _ _]
  infer_instance

/-- Trivial witness: for any separably closed field `K`, the étale fundamental group of `Spec K` at
its generic geometric point is trivial. -/
theorem subsingleton_aut_fiber_generic_spec_isSepClosed (K : Type u) [Field K] [IsSepClosed K]
    [Algebra (Spec (.of K)).functionField K] :
    Subsingleton (Aut (fiber (genericGeometricPoint (Spec (.of K)) K))) :=
  (subsingleton_aut_fiber_generic_iff_maximalUnramifiedExtension_eq_bot (Spec (.of K)) K).mpr
    (maximalUnramifiedExtension_spec_isSepClosed_eq_bot K)

/-- Nontrivial witness: over `Spec (.of ℚ)`, the maximal formally unramified extension inside
`SeparableClosure (Spec (.of ℚ)).functionField` is strictly larger than `⊥`. -/
theorem maximalUnramifiedExtension_spec_rat_ne_bot :
    maximalUnramifiedExtension (Spec (.of ℚ))
        (SeparableClosure (Spec (.of ℚ)).functionField) ≠ ⊥ := by
  have : IsSepClosed (SeparableClosure (Spec (.of ℚ)).functionField) :=
    IsSepClosure.sep_closed (k := (Spec (.of ℚ)).functionField)
  rw [maximalUnramifiedExtension_spec_field_eq_separableClosure, ne_eq,
    IsSepClosed.separableClosure_eq_bot_iff _ _]
  intro hsep
  let eQ : (Spec (.of ℚ)).functionField ≃+* ℚ :=
    (specFieldFunctionFieldIso ℚ).commRingCatIsoToRingEquiv
  have hsepQ : IsSepClosed ℚ :=
    ⟨fun p hp ↦ by
      simpa [Polynomial.map_map] using
        (IsSepClosed.splits_of_separable (p.map eQ.symm.toRingHom) hp.map).map eQ.toRingHom⟩
  exact not_isSquare_of_neg (by norm_num : (-1 : ℚ) < 0)
    (@IsSepClosed.isSquare ℚ _ hsepQ (-1) ⟨by norm_num⟩)

/-- Nontrivial witness: the étale fundamental group of `Spec (.of ℚ)` at its generic geometric
point is nontrivial. -/
theorem not_subsingleton_aut_fiber_generic_spec_rat :
    ¬ Subsingleton (Aut (fiber (genericGeometricPoint (Spec (.of ℚ))
      (SeparableClosure (Spec (.of ℚ)).functionField)))) := by
  rw [subsingleton_aut_fiber_generic_iff_maximalUnramifiedExtension_eq_bot]
  exact maximalUnramifiedExtension_spec_rat_ne_bot

end Witnesses

end TauCeti.FiniteEtaleScheme
