module

public import PaperLib.AlgebraicGeometry.Morphisms.FrobeniusCover
public import PaperLib.AlgebraicGeometry.Morphisms.Separable
public import Mathlib.AlgebraicGeometry.Sites.SmallAffineZariski

import TauCeti.AlgebraicGeometry.Sites.SmallAffineZariski

/-!
# Global Separable Normalization and Universal Factorization Descent

This module globalizes the affine separable integral-closure intersection from
`PaperLib.AlgebraicGeometry.Morphisms.Separable` across the small affine Zariski site of any
integral base scheme, constructing the global separable normalization of a dominant quasi-compact
quasi-separated morphism $f : X \to Y$ between integral schemes together with its canonical
factorization morphisms and universal descent morphism:

1. **Affine Frobenius-cover bridge**: upgrades `Spec B ⟶ Spec (separableInterSubalgebra A K L B)`
   to `AlgebraicGeometry.IsFrobCover` (`isFrobCover_specMap_separableInterSubalgebra_val`) and
   packages the affine Frobenius-cover–separable factorization
   (`affine_isFrobCover_isSeparableMorphism_factorization`).
2. **Separable normalization presheaf and localization**: defines
   `f.separableNormalizationSubalgebra U` over every open $U \subseteq Y$, identifies it over
   nonempty opens with `separableInterSubalgebra`, packages the presheaf
   `f.separableNormalizationDiagram` and structure morphism `f.separableNormalizationDiagramMap`,
   and proves principal localization compatibility
   (`isLocalization_away_separableNormalizationSubalgebra`,
   `coequifibered_separableNormalizationDiagramMap`).
3. **Global gluing and universal descent**: glues the relative affine spectra into
   `f.separableNormalization` with canonical morphisms `f.toSeparableNormalization` and
   `f.fromSeparableNormalization` satisfying
   `f.toSeparableNormalization ≫ f.fromSeparableNormalization = f`, and constructs the universal
   factorization descent morphism `f.separableNormalizationDesc`.

## Main declarations

* `AlgebraicGeometry.Scheme.Hom.isFrobCover_specMap_separableInterSubalgebra_val`,
  `AlgebraicGeometry.Scheme.Hom.affine_isFrobCover_isSeparableMorphism_factorization`
* `AlgebraicGeometry.Scheme.Hom.genericPoint_mem_preimage`,
  `AlgebraicGeometry.Scheme.Hom.appAlgebra`,
  `AlgebraicGeometry.Scheme.Hom.separableNormalizationSubalgebra`,
  `AlgebraicGeometry.Scheme.Hom.sectionFunctionFieldAlgebra`,
  `AlgebraicGeometry.Scheme.Hom.separableNormalizationDiagram`,
  `AlgebraicGeometry.Scheme.Hom.separableNormalizationDiagramMap`,
  `AlgebraicGeometry.Scheme.Hom.isLocalization_away_separableNormalizationSubalgebra`,
  `AlgebraicGeometry.Scheme.Hom.coequifibered_separableNormalizationDiagramMap`
* `AlgebraicGeometry.Scheme.Hom.separableNormalizationGlueData`,
  `AlgebraicGeometry.Scheme.Hom.separableNormalization`,
  `AlgebraicGeometry.Scheme.Hom.separableNormalizationOpenCover`,
  `AlgebraicGeometry.Scheme.Hom.separableNormalizationChart`,
  `AlgebraicGeometry.Scheme.Hom.toSeparableNormalization`,
  `AlgebraicGeometry.Scheme.Hom.fromSeparableNormalization`,
  `AlgebraicGeometry.Scheme.Hom.toSeparableNormalization_fromSeparableNormalization`,
  `AlgebraicGeometry.Scheme.Hom.separableNormalizationDesc`
-/

@[expose] public section

open CategoryTheory Limits TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Hom

section AffineFrobCover

variable (A K L B : Type u) [CommRing A] [Field K] [Field L] [CommRing B] [Algebra A K]
  [Algebra K L] [Algebra A L] [IsScalarTower A K L] [Algebra A B] [Algebra B L]
  [IsScalarTower A B L]

/-- **Affine Frobenius-cover leg**: for a module-finite $A$-algebra $B$ with faithful $B \to L$
inside a field extension $L / K$, the spectrum morphism $\mathrm{Spec}(B) \to \mathrm{Spec}(A')$
for `A' := separableInterSubalgebra A K L B` is a Frobenius cover (`IsFrobCover`). -/
instance isFrobCover_specMap_separableInterSubalgebra_val [Module.Finite A B] [FaithfulSMul B L] :
    IsFrobCover (Spec.map (CommRingCat.ofHom (separableInterSubalgebra A K L B).val.toRingHom)) :=
  have : Algebra.IsIntegral A B := Algebra.IsIntegral.of_finite A B; ⟨⟩

end AffineFrobCover

/-- **Affine Frobenius-Cover–Separable Factorization**: for a module-finite faithful extension
$A \to B$ over a Noetherian domain $A$ into a domain $B$, $\mathrm{Spec}(B) \to \mathrm{Spec}(A)$
factors through $A' = A^s \cap B$ as an `IsFrobCover` followed by a finite surjective dominant
separable morphism. -/
theorem affine_isFrobCover_isSeparableMorphism_factorization (A B : Type u) [CommRing A]
    [IsNoetherianRing A] [IsDomain A] [CommRing B] [IsDomain B] [Algebra A B] [Module.Finite A B]
    [FaithfulSMul A B] :
    let : Algebra (FractionRing A) (FractionRing B) := FractionRing.liftAlgebra A (FractionRing B)
    let A' := separableInterSubalgebra A (FractionRing A) (FractionRing B) B
    let p : Spec (.of B) ⟶ Spec (.of A') := Spec.map (CommRingCat.ofHom A'.val.toRingHom)
    let q : Spec (.of A') ⟶ Spec (.of A) := Spec.map (CommRingCat.ofHom (algebraMap A A'))
    p ≫ q = Spec.map (CommRingCat.ofHom (algebraMap A B)) ∧
      IsFrobCover p ∧ IsFinite q ∧ Surjective q ∧ IsDominant q ∧ q.IsSeparableMorphism := by
  let : Algebra (FractionRing A) (FractionRing B) := FractionRing.liftAlgebra A (FractionRing B)
  have : Algebra.IsIntegral A B := Algebra.IsIntegral.of_finite A B
  exact ⟨specMap_separableInterSubalgebra_comp A (FractionRing A) (FractionRing B) B, inferInstance,
    inferInstance, inferInstance, inferInstance,
    isSeparableMorphism_specMap_separableInterSubalgebra A (FractionRing A) (FractionRing B) B⟩

section PresheafAndLocalization

private lemma isLocalization_away_of_pow_eq_zero_of_subsingleton
    {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] [Subsingleton S]
    (x : R) {n : ℕ} (hx : x ^ n = 0) : IsLocalization.Away x S := by
  refine ⟨⟨fun _ ↦ isUnit_of_subsingleton _, fun _ ↦ ⟨⟨0, 1⟩, Subsingleton.elim _ _⟩,
    fun {_ _} _ ↦ ⟨⟨x ^ n, pow_mem (Submonoid.mem_powers x) n⟩, ?_⟩⟩⟩
  dsimp only; rw [hx, zero_mul, zero_mul]

private lemma isLocalization_away_of_ringEquiv {A B S T : Type*}
    [CommRing A] [CommRing B] [CommRing S] [CommRing T] [Algebra A B] [Algebra S T]
    (a₀ : A) (rS : S) [IsLocalization.Away a₀ B] (eA : A ≃+* S) (eB : B ≃+* T)
    (hr : eA.symm rS = a₀)
    (her : ∀ y : S, eB.symm (algebraMap S T y) = algebraMap A B (eA.symm y)) :
    IsLocalization.Away rS T := by
  refine ⟨⟨?_, ?_, ?_⟩⟩
  · rintro ⟨_, k, rfl⟩
    have hu := (IsLocalization.map_units B ⟨a₀ ^ k, pow_mem (Submonoid.mem_powers _) k⟩).map
      eB.toRingHom
    have heq : algebraMap S T (rS ^ k) = eB (algebraMap A B (a₀ ^ k)) :=
      eB.symm.injective (by rw [eB.symm_apply_apply, map_pow, map_pow, her, hr, ← map_pow])
    dsimp only; rwa [heq]
  · intro z
    obtain ⟨⟨x, _, k, rfl⟩, hx⟩ := IsLocalization.surj (.powers a₀) (eB.symm z)
    refine ⟨⟨eA x, ⟨rS ^ k, pow_mem (Submonoid.mem_powers _) k⟩⟩, eB.symm.injective ?_⟩
    dsimp only; rw [map_mul, map_pow, map_pow, her, hr, ← map_pow, her, eA.symm_apply_apply]
    exact hx
  · intro x y hxy
    have hxy' : algebraMap A B (eA.symm x) = algebraMap A B (eA.symm y) := by
      rw [← her x, ← her y, hxy]
    obtain ⟨⟨_, k, rfl⟩, hk⟩ := (IsLocalization.eq_iff_exists (.powers a₀) B).mp hxy'
    refine ⟨⟨rS ^ k, pow_mem (Submonoid.mem_powers _) k⟩, eA.symm.injective ?_⟩
    dsimp only; rw [map_mul, map_mul, map_pow, hr]; exact hk

private lemma isLocalization_away_preimage_basicOpen {X Y : Scheme.{u}}
    (f : X ⟶ Y) [QuasiCompact f] [QuasiSeparated f] {V : Y.Opens} (hV : IsAffineOpen V)
    (r : Γ(Y, V)) [Algebra Γ(X, f ⁻¹ᵁ V) Γ(X, f ⁻¹ᵁ Y.basicOpen r)]
    (halg : algebraMap Γ(X, f ⁻¹ᵁ V) Γ(X, f ⁻¹ᵁ Y.basicOpen r) =
      (X.presheaf.map (homOfLE (f.preimage_mono (Y.basicOpen_le r))).op).hom) :
    IsLocalization.Away (f.app V r) Γ(X, f ⁻¹ᵁ Y.basicOpen r) := by
  let _ : Algebra Γ(X, f ⁻¹ᵁ V) Γ(X, X.basicOpen (f.app V r)) :=
    (X.presheaf.map (homOfLE (X.basicOpen_le (f.app V r))).op).hom.toAlgebra
  have : IsLocalization.Away (f.app V r) Γ(X, X.basicOpen (f.app V r)) :=
    isLocalization_basicOpen_of_qcqs (f.isCompact_preimage hV.isCompact)
      (f.isQuasiSeparated_preimage hV.isQuasiSeparated) (f.app V r)
  let e : Γ(X, X.basicOpen (f.app V r)) ≃ₐ[Γ(X, f ⁻¹ᵁ V)] Γ(X, f ⁻¹ᵁ Y.basicOpen r) :=
    { toRingEquiv :=
        (X.presheaf.mapIso (eqToIso (f.preimage_basicOpen r)).op).commRingCatIsoToRingEquiv
      commutes' b := by
        rw [RingHom.algebraMap_toAlgebra, halg]
        change (X.presheaf.map (homOfLE (X.basicOpen_le (f.app V r))).op ≫
          X.presheaf.map (eqToHom (f.preimage_basicOpen r)).op) b = _
        rw [← X.presheaf.map_comp, ← op_comp]; simp }
  exact IsLocalization.isLocalization_of_algEquiv (.powers (f.app V r)) e

/-- A dominant morphism of irreducible schemes pulls back opens containing `genericPoint Y` to
opens containing `genericPoint X`. -/
theorem genericPoint_mem_preimage {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IrreducibleSpace X] [IrreducibleSpace Y] [IsDominant f] {U : Y.Opens}
    (hU : genericPoint Y ∈ U) : genericPoint X ∈ f ⁻¹ᵁ U := by
  change f (genericPoint X) ∈ U; rwa [f.genericPoint_eq_of_isDominant]

/-- Algebra structure on $\Gamma(X, f^{-1}(U))$ over $\Gamma(Y, U)$ induced by `f.app U`. -/
@[instance_reducible]
noncomputable def appAlgebra {X Y : Scheme.{u}} (f : X ⟶ Y) (U : Y.Opens) :
    Algebra Γ(Y, U) Γ(X, f ⁻¹ᵁ U) := (f.app U).hom.toAlgebra

/-- Definitional equation for `f.appAlgebra U`. -/
theorem appAlgebra_def {X Y : Scheme.{u}} (f : X ⟶ Y) (U : Y.Opens) :
    f.appAlgebra U = (f.app U).hom.toAlgebra := rfl

/-- The algebra map of `f.appAlgebra U` acts on sections by `f.app U`. -/
@[simp]
theorem algebraMap_appAlgebra_apply {X Y : Scheme.{u}} (f : X ⟶ Y) (U : Y.Opens) (s : Γ(Y, U)) :
    @algebraMap Γ(Y, U) Γ(X, f ⁻¹ᵁ U) _ _ (f.appAlgebra U) s = f.app U s := rfl

variable {X Y : Scheme.{u}} (f : X ⟶ Y) [IsIntegral X] [IsIntegral Y] [IsDominant f]

/-- For a dominant morphism $f : X \to Y$ between integral schemes and an open $U \subseteq Y$,
`f.separableNormalizationSubalgebra U` is the $\Gamma(Y, U)$-subalgebra $\mathcal{A}'_f(U)
\subseteq \Gamma(X, f^{-1}(U))$ of sections integral over $\Gamma(Y, U)$ whose germ in $K(X)$
(whenever $\xi_Y \in U$) is separable over $K(Y)$. -/
noncomputable def separableNormalizationSubalgebra (U : Y.Opens) :
    @Subalgebra Γ(Y, U) Γ(X, f ⁻¹ᵁ U) _ _ (f.appAlgebra U) :=
  let _ : Algebra Γ(Y, U) Γ(X, f ⁻¹ᵁ U) := f.appAlgebra U
  let _ : Algebra Y.functionField X.functionField := f.functionFieldAlgebra
  { carrier := { b | _root_.IsIntegral Γ(Y, U) b ∧
      ∀ hU : genericPoint Y ∈ U,
        IsSeparable Y.functionField
          (X.presheaf.germ (f ⁻¹ᵁ U) (genericPoint X) (f.genericPoint_mem_preimage hU) b) }
    mul_mem' {a b} ha hb := ⟨ha.1.mul hb.1, fun hU ↦
      map_mul (X.presheaf.germ (f ⁻¹ᵁ U) (genericPoint X) (f.genericPoint_mem_preimage hU)).hom
        a b ▸ (separableClosure Y.functionField X.functionField).mul_mem (ha.2 hU) (hb.2 hU)⟩
    one_mem' := ⟨isIntegral_one, fun hU ↦
      map_one (X.presheaf.germ (f ⁻¹ᵁ U) (genericPoint X) (f.genericPoint_mem_preimage hU)).hom ▸
        (separableClosure Y.functionField X.functionField).one_mem⟩
    add_mem' {a b} ha hb := ⟨ha.1.add hb.1, fun hU ↦
      map_add (X.presheaf.germ (f ⁻¹ᵁ U) (genericPoint X) (f.genericPoint_mem_preimage hU)).hom
        a b ▸ (separableClosure Y.functionField X.functionField).add_mem (ha.2 hU) (hb.2 hU)⟩
    zero_mem' := ⟨isIntegral_zero, fun hU ↦
      map_zero (X.presheaf.germ (f ⁻¹ᵁ U) (genericPoint X) (f.genericPoint_mem_preimage hU)).hom ▸
        (separableClosure Y.functionField X.functionField).zero_mem⟩
    algebraMap_mem' a := ⟨isIntegral_algebraMap, fun hU ↦ by
      have : Nonempty U := ⟨⟨genericPoint Y, hU⟩⟩
      have hEq : X.presheaf.germ (f ⁻¹ᵁ U) (genericPoint X) (f.genericPoint_mem_preimage hU)
          (f.app U a) = f.functionFieldMap (Y.germToFunctionField U a) :=
        congr($(f.germToFunctionField_functionFieldMap U) a).symm
      exact hEq ▸ isSeparable_algebraMap (Y.germToFunctionField U a)⟩ }

/-- Definitional carrier characterization of `f.separableNormalizationSubalgebra U`. -/
theorem separableNormalizationSubalgebra_def (U : Y.Opens) :
    (f.separableNormalizationSubalgebra U : Set Γ(X, f ⁻¹ᵁ U)) =
      { b | (f.app U).hom.IsIntegralElem b ∧
        ∀ hU : genericPoint Y ∈ U,
          @IsSeparable Y.functionField X.functionField _ _ f.functionFieldAlgebra
            (X.presheaf.germ (f ⁻¹ᵁ U) (genericPoint X) (f.genericPoint_mem_preimage hU) b) } := rfl

/-- Membership characterization for `f.separableNormalizationSubalgebra U`: a section
$b \in \Gamma(X, f^{-1}(U))$ lies in $\mathcal{A}'_f(U)$ iff it is integral over $\Gamma(Y, U)$
and, whenever $\xi_Y \in U$, its germ in $K(X)$ is separable over $K(Y)$. -/
@[simp, grind =]
theorem mem_separableNormalizationSubalgebra_iff {U : Y.Opens} {b : Γ(X, f ⁻¹ᵁ U)} :
    b ∈ f.separableNormalizationSubalgebra U ↔
      (f.app U).hom.IsIntegralElem b ∧
        ∀ hU : genericPoint Y ∈ U,
          @IsSeparable Y.functionField X.functionField _ _ f.functionFieldAlgebra
            (X.presheaf.germ (f ⁻¹ᵁ U) (genericPoint X) (f.genericPoint_mem_preimage hU) b) :=
  Iff.rfl

/-- Over any nonempty open $U \subseteq Y$, a section $b \in \Gamma(X, f^{-1}(U))$ lies in
`f.separableNormalizationSubalgebra U` iff it is integral over $\Gamma(Y, U)$ and its germ in
$K(X)$ is separable over $K(Y)$. -/
theorem mem_separableNormalizationSubalgebra_iff_of_nonempty (U : Y.Opens) [hU : Nonempty U]
    {b : Γ(X, f ⁻¹ᵁ U)} :
    b ∈ f.separableNormalizationSubalgebra U ↔
      (f.app U).hom.IsIntegralElem b ∧
        @IsSeparable Y.functionField X.functionField _ _ f.functionFieldAlgebra
          (X.germToFunctionField (f ⁻¹ᵁ U) b) := by
  have hη : genericPoint Y ∈ U :=
    ((genericPoint_spec Y).mem_open_set_iff U.isOpen).mpr (by simpa using hU)
  rw [mem_separableNormalizationSubalgebra_iff]
  exact ⟨fun hb ↦ ⟨hb.1, hb.2 hη⟩, fun hb ↦ ⟨hb.1, fun _ ↦ hb.2⟩⟩

/-- Algebra structure on $K(X)$ over $\Gamma(Y, U)$ for nonempty $U \subseteq Y$. -/
@[instance_reducible]
noncomputable def sectionFunctionFieldAlgebra (U : Y.Opens) [Nonempty U] :
    Algebra Γ(Y, U) X.functionField :=
  (Y.germToFunctionField U ≫ f.functionFieldMap).hom.toAlgebra

/-- Definitional equation for `f.sectionFunctionFieldAlgebra U`. -/
theorem sectionFunctionFieldAlgebra_def (U : Y.Opens) [Nonempty U] :
    f.sectionFunctionFieldAlgebra U =
      (Y.germToFunctionField U ≫ f.functionFieldMap).hom.toAlgebra := rfl

/-- The algebra map of `f.sectionFunctionFieldAlgebra U` acts on sections by
`f.functionFieldMap (Y.germToFunctionField U s)`. -/
@[simp]
theorem algebraMap_sectionFunctionFieldAlgebra_apply (U : Y.Opens) [Nonempty U] (s : Γ(Y, U)) :
    @algebraMap Γ(Y, U) X.functionField _ _ (f.sectionFunctionFieldAlgebra U) s =
      f.functionFieldMap (Y.germToFunctionField U s) := rfl

/-- Scalar tower $\Gamma(Y, U) \to K(Y) \to K(X)$ for nonempty $U \subseteq Y$. -/
theorem isScalarTower_section_functionField (U : Y.Opens) [Nonempty U] :
    let _ : Algebra Y.functionField X.functionField := f.functionFieldAlgebra
    let _ : Algebra Γ(Y, U) X.functionField := f.sectionFunctionFieldAlgebra U
    IsScalarTower Γ(Y, U) Y.functionField X.functionField :=
  let _ : Algebra Y.functionField X.functionField := f.functionFieldAlgebra
  let _ : Algebra Γ(Y, U) X.functionField := f.sectionFunctionFieldAlgebra U
  .of_algebraMap_eq fun _ ↦ rfl

/-- Scalar tower $\Gamma(Y, U) \to \Gamma(X, f^{-1}(U)) \to K(X)$ for nonempty $U \subseteq Y$. -/
theorem isScalarTower_section_preimage_functionField (U : Y.Opens) [Nonempty U] :
    let _ : Algebra Γ(Y, U) Γ(X, f ⁻¹ᵁ U) := f.appAlgebra U
    let _ : Algebra Γ(Y, U) X.functionField := f.sectionFunctionFieldAlgebra U
    IsScalarTower Γ(Y, U) Γ(X, f ⁻¹ᵁ U) X.functionField :=
  let _ : Algebra Γ(Y, U) Γ(X, f ⁻¹ᵁ U) := f.appAlgebra U
  let _ : Algebra Γ(Y, U) X.functionField := f.sectionFunctionFieldAlgebra U
  .of_algebraMap_eq fun s ↦ congr($(f.germToFunctionField_functionFieldMap U) s)

/-- Over any nonempty open $U \subseteq Y$, `f.separableNormalizationSubalgebra U` agrees with
`separableInterSubalgebra Γ(Y, U) Y.functionField X.functionField Γ(X, f ⁻¹ᵁ U)`. -/
theorem separableNormalizationSubalgebra_eq_separableInterSubalgebra (U : Y.Opens) [Nonempty U] :
    let _ : Algebra Γ(Y, U) Γ(X, f ⁻¹ᵁ U) := f.appAlgebra U
    let _ : Algebra Y.functionField X.functionField := f.functionFieldAlgebra
    let _ : Algebra Γ(Y, U) X.functionField := f.sectionFunctionFieldAlgebra U
    have : IsScalarTower Γ(Y, U) Y.functionField X.functionField :=
      f.isScalarTower_section_functionField U
    have : IsScalarTower Γ(Y, U) Γ(X, f ⁻¹ᵁ U) X.functionField :=
      f.isScalarTower_section_preimage_functionField U
    f.separableNormalizationSubalgebra U =
      separableInterSubalgebra Γ(Y, U) Y.functionField X.functionField Γ(X, f ⁻¹ᵁ U) := by
  let _ : Algebra Γ(Y, U) Γ(X, f ⁻¹ᵁ U) := f.appAlgebra U
  let _ : Algebra Y.functionField X.functionField := f.functionFieldAlgebra
  let _ : Algebra Γ(Y, U) X.functionField := f.sectionFunctionFieldAlgebra U
  have := f.isScalarTower_section_functionField U
  have := f.isScalarTower_section_preimage_functionField U
  ext b
  rw [f.mem_separableNormalizationSubalgebra_iff_of_nonempty U, mem_separableInterSubalgebra_iff]
  exact and_congr_left'
    (isIntegral_algHom_iff (IsScalarTower.toAlgHom Γ(Y, U) Γ(X, f ⁻¹ᵁ U) X.functionField)
      (X.germToFunctionField_injective (f ⁻¹ᵁ U))).symm

/-- Presheaf of commutative rings on $Y$ assigning to $U \subseteq Y$ the ring of sections in
`f.separableNormalizationSubalgebra U`. -/
@[simps obj]
noncomputable def separableNormalizationDiagram : Y.Opensᵒᵖ ⥤ CommRingCat.{u} where
  obj U := .of (@Subalgebra.toSubring _ _ _ _ (f.appAlgebra U.unop)
    (f.separableNormalizationSubalgebra U.unop))
  map {V U} i :=
    CommRingCat.ofHom ((X.presheaf.map (homOfLE (f.preimage_mono i.unop.le)).op).hom.restrict
      (@Subalgebra.toSubring _ _ _ _ (f.appAlgebra V.unop)
        (f.separableNormalizationSubalgebra V.unop))
      (@Subalgebra.toSubring _ _ _ _ (f.appAlgebra U.unop)
        (f.separableNormalizationSubalgebra U.unop)) fun x hx ↦ by
        refine ⟨?_, fun hU ↦ ?_⟩
        · let _ : Algebra Γ(Y, V.unop) Γ(X, f ⁻¹ᵁ V.unop) := f.appAlgebra V.unop
          let _ : Algebra Γ(Y, U.unop) Γ(X, f ⁻¹ᵁ U.unop) := f.appAlgebra U.unop
          let _ : Algebra Γ(Y, V.unop) Γ(Y, U.unop) := (Y.presheaf.map i).hom.toAlgebra
          let _ : Algebra Γ(X, f ⁻¹ᵁ V.unop) Γ(X, f ⁻¹ᵁ U.unop) :=
            (X.presheaf.map (homOfLE (f.preimage_mono i.unop.le)).op).hom.toAlgebra
          let _ : Algebra Γ(Y, V.unop) Γ(X, f ⁻¹ᵁ U.unop) :=
            (f.appLE V.unop (f ⁻¹ᵁ U.unop) (f.preimage_mono i.unop.le)).hom.toAlgebra
          have : IsScalarTower Γ(Y, V.unop) Γ(Y, U.unop) Γ(X, f ⁻¹ᵁ U.unop) :=
            .of_algebraMap_eq fun s ↦ by
              change f.appLE V.unop (f ⁻¹ᵁ U.unop) _ s = f.app U.unop (Y.presheaf.map i s)
              rw [← CommRingCat.comp_apply, f.naturality]; rfl
          have : IsScalarTower Γ(Y, V.unop) Γ(X, f ⁻¹ᵁ V.unop) Γ(X, f ⁻¹ᵁ U.unop) :=
            .of_algebraMap_eq fun _ ↦ rfl
          exact (hx.1.map (IsScalarTower.toAlgHom Γ(Y, V.unop)
            Γ(X, f ⁻¹ᵁ V.unop) Γ(X, f ⁻¹ᵁ U.unop))).tower_top
        · rw [X.presheaf.germ_res_apply (homOfLE (f.preimage_mono i.unop.le))
            (genericPoint X) (f.genericPoint_mem_preimage hU) x]
          exact hx.2 (i.unop.le hU))
  map_id _ := by apply CommRingCat.hom_ext; ext x; simp
  map_comp i j := by
    simp only [← CommRingCat.ofHom_comp]
    rw [← homOfLE_comp (f.preimage_mono j.unop.le) (f.preimage_mono i.unop.le), op_comp]
    simp_rw [X.presheaf.map_comp]; rfl

/-- Definitional value of `f.separableNormalizationDiagram` on an open `U : Y.Opens`. -/
theorem separableNormalizationDiagram_def (U : Y.Opens) :
    f.separableNormalizationDiagram.obj (.op U) =
      .of (@Subalgebra.toSubring _ _ _ _ (f.appAlgebra U)
        (f.separableNormalizationSubalgebra U)) :=
  rfl

/-- On underlying sections, restriction maps of `f.separableNormalizationDiagram` agree with
restriction in `X.presheaf`. -/
@[simp, grind =]
theorem coe_separableNormalizationDiagram_map_apply {V U : Y.Opens} (h : U ≤ V)
    (x : f.separableNormalizationSubalgebra V) :
    Subtype.val (f.separableNormalizationDiagram.map (homOfLE h).op x :
      f.separableNormalizationSubalgebra U) =
      X.presheaf.map (homOfLE (f.preimage_mono h)).op x.1 := rfl

/-- Structure morphism of presheaves `Y.presheaf ⟶ f.separableNormalizationDiagram`. -/
noncomputable def separableNormalizationDiagramMap :
    Y.presheaf ⟶ f.separableNormalizationDiagram where
  app U :=
    let _ := f.appAlgebra U.unop
    CommRingCat.ofHom (algebraMap Γ(Y, U.unop) (f.separableNormalizationSubalgebra U.unop))
  naturality {_ _} i := by
    ext s; apply Subtype.ext; exact ConcreteCategory.congr_hom (f.naturality i) s

/-- Definitional component of `f.separableNormalizationDiagramMap` on an open `U : Y.Opens`. -/
theorem separableNormalizationDiagramMap_def (U : Y.Opens) :
    f.separableNormalizationDiagramMap.app (.op U) =
      let _ := f.appAlgebra U
      CommRingCat.ofHom (algebraMap Γ(Y, U) (f.separableNormalizationSubalgebra U)) := rfl

/-- On underlying sections, `f.separableNormalizationDiagramMap.app (.op U)` acts as `f.app U`. -/
@[simp, grind =]
theorem coe_separableNormalizationDiagramMap_app_apply (U : Y.Opens) (s : Γ(Y, U)) :
    Subtype.val (f.separableNormalizationDiagramMap.app (.op U) s :
      f.separableNormalizationSubalgebra U) = f.app U s := rfl

/-- Over an empty open `U : Y.Opens`, `f.separableNormalizationSubalgebra U` is a subsingleton. -/
theorem subsingleton_separableNormalizationSubalgebra_of_not_nonempty {U : Y.Opens}
    (hUn : ¬ Nonempty U) : Subsingleton (f.separableNormalizationSubalgebra U) := by
  have hbot : U = ⊥ := eq_bot_iff.mpr fun x hx ↦ hUn ⟨⟨x, hx⟩⟩
  have : Subsingleton Γ(Y, U) :=
    CommRingCat.subsingleton_of_isTerminal (Y.sheaf.isTerminalOfEqEmpty hbot)
  exact (f.separableNormalizationDiagramMap.app (.op U)).hom.codomain_trivial

variable [QuasiCompact f] [QuasiSeparated f]

/-- For a dominant quasi-compact quasi-separated morphism $f : X \to Y$ between integral schemes,
an affine open $U \subseteq Y$, and a section $r \in \Gamma(Y, U)$,
`f.separableNormalizationDiagram.obj (.op (Y.basicOpen r))` is a localization of
`f.separableNormalizationDiagram.obj (.op U)` away from the image of $r$. -/
theorem isLocalization_away_separableNormalizationSubalgebra {U : Y.Opens} (hU : IsAffineOpen U)
    (r : Γ(Y, U)) :
    let _ : Algebra (f.separableNormalizationDiagram.obj (.op U))
        (f.separableNormalizationDiagram.obj (.op (Y.basicOpen r))) :=
      (f.separableNormalizationDiagram.map (homOfLE (Y.basicOpen_le r)).op).hom.toAlgebra
    IsLocalization.Away (f.separableNormalizationDiagramMap.app (.op U) r)
      (f.separableNormalizationDiagram.obj (.op (Y.basicOpen r))) := by
  let _ : Algebra (f.separableNormalizationDiagram.obj (.op U))
      (f.separableNormalizationDiagram.obj (.op (Y.basicOpen r))) :=
    (f.separableNormalizationDiagram.map (homOfLE (Y.basicOpen_le r)).op).hom.toAlgebra
  by_cases hUr : Nonempty (Y.basicOpen r)
  · have : Nonempty U := Nonempty.map (Set.inclusion (Y.basicOpen_le r)) hUr
    let A := Γ(Y, U); let B := Γ(X, f ⁻¹ᵁ U)
    let Af := Γ(Y, Y.basicOpen r); let Bf := Γ(X, f ⁻¹ᵁ Y.basicOpen r)
    let K := Y.functionField; let L := X.functionField
    let _ : Algebra A B := f.appAlgebra U
    let _ : Algebra Af Bf := f.appAlgebra (Y.basicOpen r)
    let _ : Algebra A Af := (Y.presheaf.map (homOfLE (Y.basicOpen_le r)).op).hom.toAlgebra
    let _ : Algebra B Bf :=
      (X.presheaf.map (homOfLE (f.preimage_mono (Y.basicOpen_le r))).op).hom.toAlgebra
    let _ : Algebra A Bf :=
      (f.appLE U (f ⁻¹ᵁ Y.basicOpen r) (f.preimage_mono (Y.basicOpen_le r))).hom.toAlgebra
    let _ : Algebra K L := f.functionFieldAlgebra
    let _ : Algebra A L := f.sectionFunctionFieldAlgebra U
    let _ : Algebra Af L := f.sectionFunctionFieldAlgebra (Y.basicOpen r)
    have : IsScalarTower A B Bf := .of_algebraMap_eq fun _ ↦ rfl
    have : IsScalarTower A Af Bf := .of_algebraMap_eq fun s ↦ by
      change f.appLE U (f ⁻¹ᵁ Y.basicOpen r) _ s =
        (Y.presheaf.map (homOfLE (Y.basicOpen_le r)).op ≫ f.app (Y.basicOpen r)) s
      rw [Scheme.Hom.app_eq_appLE, Scheme.Hom.map_appLE]
    have : IsScalarTower A Af K := .of_algebraMap_eq fun s ↦
      (Y.presheaf.germ_res_apply (homOfLE (Y.basicOpen_le r)) (genericPoint Y) _ s).symm
    have : IsScalarTower B Bf L := .of_algebraMap_eq fun s ↦
      (X.presheaf.germ_res_apply (homOfLE (f.preimage_mono (Y.basicOpen_le r)))
        (genericPoint X) _ s).symm
    have := f.isScalarTower_section_functionField U
    have := f.isScalarTower_section_preimage_functionField U
    have := f.isScalarTower_section_functionField (Y.basicOpen r)
    have := f.isScalarTower_section_preimage_functionField (Y.basicOpen r)
    have : IsLocalization.Away r Af := hU.isLocalization_basicOpen r
    have : IsLocalization.Away (algebraMap A B r) Bf :=
      isLocalization_away_preimage_basicOpen f hU r rfl
    let A' := separableInterSubalgebra A K L B
    let Af' := separableInterSubalgebra Af K L Bf
    let eU : A' ≃+* f.separableNormalizationSubalgebra U :=
      (RingEquiv.subringCongr (congrArg Subalgebra.toSubring
        (f.separableNormalizationSubalgebra_eq_separableInterSubalgebra U))).symm
    let er : Af' ≃+* f.separableNormalizationSubalgebra (Y.basicOpen r) :=
      (RingEquiv.subringCongr (congrArg Subalgebra.toSubring
        (f.separableNormalizationSubalgebra_eq_separableInterSubalgebra (Y.basicOpen r)))).symm
    let _ : Algebra A' Af' :=
      ((er.symm.toRingHom.comp
        (f.separableNormalizationDiagram.map (homOfLE (Y.basicOpen_le r)).op).hom).comp
          eU.toRingHom).toAlgebra
    have : IsScalarTower A' Af' Bf := .of_algebraMap_eq fun _ ↦ rfl
    have : IsScalarTower A A' Af' := .of_algebraMap_eq fun a ↦
      Subtype.ext (IsScalarTower.algebraMap_apply A B Bf a)
    have : IsLocalization.Away (algebraMap A A' r) Af' :=
      isLocalization_away_separableInterSubalgebra (A := A) (Aₘ := Af) (K := K) (L := L)
        (B := B) (Bₘ := Bf) r
    exact isLocalization_away_of_ringEquiv (algebraMap A A' r)
      (f.separableNormalizationDiagramMap.app (.op U) r) eU er (Subtype.ext rfl)
      (fun _ ↦ Subtype.ext rfl)
  · have hbot : Y.basicOpen r = ⊥ := eq_bot_iff.mpr fun x hx ↦ hUr ⟨⟨x, hx⟩⟩
    have : Subsingleton Γ(Y, Y.basicOpen r) :=
      CommRingCat.subsingleton_of_isTerminal (Y.sheaf.isTerminalOfEqEmpty hbot)
    have : Subsingleton (f.separableNormalizationDiagram.obj (.op (Y.basicOpen r))) :=
      f.subsingleton_separableNormalizationSubalgebra_of_not_nonempty hUr
    have : IsLocalization.Away r Γ(Y, Y.basicOpen r) := hU.isLocalization_basicOpen r
    obtain ⟨⟨_, n, rfl⟩, hn⟩ :=
      (IsLocalization.eq_iff_exists (.powers r) Γ(Y, Y.basicOpen r)).mp
        (Subsingleton.elim (algebraMap Γ(Y, U) Γ(Y, Y.basicOpen r) 1)
          (algebraMap Γ(Y, U) Γ(Y, Y.basicOpen r) 0))
    have hrn : r ^ n = 0 := by simpa only [mul_one, mul_zero] using hn
    exact isLocalization_away_of_pow_eq_zero_of_subsingleton _
      (by rw [← map_pow, hrn, map_zero])

/-- For a dominant quasi-compact quasi-separated morphism $f : X \to Y$ between integral schemes,
`f.separableNormalizationDiagramMap` is coequifibered on the small affine Zariski site of $Y$. -/
theorem coequifibered_separableNormalizationDiagramMap :
    ((Scheme.AffineZariskiSite.toOpensFunctor Y).op.whiskerLeft
      f.separableNormalizationDiagramMap).Coequifibered :=
  Scheme.AffineZariskiSite.coequifibered_iff_forall_isLocalizationAway.mpr fun U r ↦
    f.isLocalization_away_separableNormalizationSubalgebra U.2 r

end PresheafAndLocalization

section GluingAndDescent

variable {X Y : Scheme.{u}} (f : X ⟶ Y) [IsIntegral X] [IsIntegral Y] [IsDominant f]

/-- For any factorization $f = p \gg q$ through an integral scheme $Z$ with $p$ dominant and $q$
integral, dominant, and separable, pulling back sections along $p$ over an affine open
$U \subseteq Y$ lands in `f.separableNormalizationSubalgebra U`. -/
theorem appLE_mem_separableNormalizationSubalgebra {Z : Scheme.{u}} [IsIntegral Z]
    (p : X ⟶ Z) (q : Z ⟶ Y) [IsDominant p] [IsIntegralHom q] [IsDominant q] (hpq : f = p ≫ q)
    (hq : q.IsSeparableMorphism) {U : Y.Opens} (hU : IsAffineOpen U) (c : Γ(Z, q ⁻¹ᵁ U)) :
    p.appLE (q ⁻¹ᵁ U) (f ⁻¹ᵁ U) (by simp [hpq]) c ∈ f.separableNormalizationSubalgebra U := by
  rw [mem_separableNormalizationSubalgebra_iff]
  refine ⟨?_, fun hUY ↦ ?_⟩
  · let _ : Algebra Γ(Y, U) Γ(Z, q ⁻¹ᵁ U) := q.appAlgebra U
    let _ : Algebra Γ(Z, q ⁻¹ᵁ U) Γ(X, f ⁻¹ᵁ U) :=
      (p.appLE (q ⁻¹ᵁ U) (f ⁻¹ᵁ U) (by simp [hpq])).hom.toAlgebra
    let _ : Algebra Γ(Y, U) Γ(X, f ⁻¹ᵁ U) := f.appAlgebra U
    have : IsScalarTower Γ(Y, U) Γ(Z, q ⁻¹ᵁ U) Γ(X, f ⁻¹ᵁ U) := .of_algebraMap_eq fun a ↦ by
      change f.app U a = (q.app U ≫ p.appLE (q ⁻¹ᵁ U) (f ⁻¹ᵁ U) _) a
      rw [q.app_eq_appLE, Hom.appLE_comp_appLE, f.app_eq_appLE]; simp_rw [hpq]
    exact IsIntegral.algebraMap (R := Γ(Y, U)) (B := Γ(X, f ⁻¹ᵁ U)) (q.isIntegral_app U hU c)
  · have : Nonempty U := ⟨⟨genericPoint Y, hUY⟩⟩
    let _ : Algebra Y.functionField Z.functionField := q.functionFieldAlgebra
    let _ : Algebra Z.functionField X.functionField := p.functionFieldAlgebra
    let _ : Algebra Y.functionField X.functionField := f.functionFieldAlgebra
    have : IsScalarTower Y.functionField Z.functionField X.functionField :=
      .of_algebraMap_eq fun y ↦ by
        change f.functionFieldMap y = p.functionFieldMap (q.functionFieldMap y)
        rw [functionFieldMap_congr hpq, functionFieldMap_comp]; rfl
    have : Algebra.IsSeparable Y.functionField Z.functionField := hq
    have hgerm : X.presheaf.germ (f ⁻¹ᵁ U) (genericPoint X) (f.genericPoint_mem_preimage hUY)
        (p.appLE (q ⁻¹ᵁ U) (f ⁻¹ᵁ U) (by simp [hpq]) c) =
        p.functionFieldMap (Z.germToFunctionField (q ⁻¹ᵁ U) c) := by
      have happLE : p.appLE (q ⁻¹ᵁ U) (f ⁻¹ᵁ U) (by simp [hpq]) =
          p.app (q ⁻¹ᵁ U) ≫ X.presheaf.map (homOfLE (by simp [hpq])).op := rfl
      rw [happLE, CommRingCat.comp_apply,
        X.presheaf.germ_res_apply (homOfLE _) (genericPoint X) _ _]
      exact congr($(p.germToFunctionField_functionFieldMap (q ⁻¹ᵁ U)) c).symm
    rw [hgerm]
    exact IsSeparable.map
      (IsScalarTower.toAlgHom Y.functionField Z.functionField X.functionField)
      p.functionFieldMap.hom.injective (Algebra.IsSeparable.isSeparable Y.functionField _)

variable [QuasiCompact f] [QuasiSeparated f]

/-- Relative gluing data on the small affine Zariski site of $Y$ forming the global separable
normalization of $Y$ in $X$ along $f$. -/
noncomputable def separableNormalizationGlueData :
    (Scheme.AffineZariskiSite.directedCover Y).RelativeGluingData :=
  Scheme.AffineZariskiSite.relativeGluingData f.coequifibered_separableNormalizationDiagramMap

/-- Definitional equation for `f.separableNormalizationGlueData`. -/
theorem separableNormalizationGlueData_def :
    f.separableNormalizationGlueData =
      Scheme.AffineZariskiSite.relativeGluingData
        f.coequifibered_separableNormalizationDiagramMap := rfl

/-- Locally directed forgetful functor instance for `f.separableNormalizationGlueData`. -/
instance instIsLocallyDirectedSeparableNormalizationGlueData :
    (f.separableNormalizationGlueData.functor ⋙ Scheme.forget).IsLocallyDirected :=
  Cover.RelativeGluingData.instIsLocallyDirectedI₀CompFunctorForgetOfIsThin ..

/-- The **global separable normalization** $Y'_f$ of $Y$ in $X$ along a dominant quasi-compact
quasi-separated morphism $f : X \to Y$ between integral schemes, glued from
$\mathrm{Spec}(\mathcal{A}'_f(U))$ across the small affine Zariski site of $Y$. -/
noncomputable def separableNormalization : Scheme.{u} :=
  f.separableNormalizationGlueData.glued

/-- Definitional equation for `f.separableNormalization`. -/
theorem separableNormalization_def :
    f.separableNormalization = f.separableNormalizationGlueData.glued := rfl

/-- Canonical open cover of `f.separableNormalization` indexed by `Y.AffineZariskiSite`. -/
noncomputable def separableNormalizationOpenCover : f.separableNormalization.OpenCover :=
  f.separableNormalizationGlueData.cover

/-- Definitional equation for `f.separableNormalizationOpenCover`. -/
theorem separableNormalizationOpenCover_def :
    f.separableNormalizationOpenCover = f.separableNormalizationGlueData.cover := rfl

/-- Chart morphism `Spec (.of _) ⟶ f.separableNormalization` with explicit affine-site source. -/
noncomputable def separableNormalizationChart (U : Y.AffineZariskiSite) :
    Spec (.of (@Subalgebra.toSubring _ _ _ _ (f.appAlgebra U.toOpens)
      (f.separableNormalizationSubalgebra U.toOpens))) ⟶ f.separableNormalization :=
  f.separableNormalizationOpenCover.f U

/-- Definitional equation for `f.separableNormalizationChart U`. -/
theorem separableNormalizationChart_def (U : Y.AffineZariskiSite) :
    f.separableNormalizationChart U = f.separableNormalizationOpenCover.f U := rfl

/-- Every chart map `f.separableNormalizationChart U` is an open immersion. -/
instance instIsOpenImmersionSeparableNormalizationChart (U : Y.AffineZariskiSite) :
    IsOpenImmersion (f.separableNormalizationChart U) :=
  f.separableNormalizationOpenCover.map_prop U

private lemma toChart_compat {U V : Y.AffineZariskiSite} (i : U ⟶ V)
    (hle : f ⁻¹ᵁ U.toOpens ≤ f ⁻¹ᵁ V.toOpens) :
    X.homOfLE hle ≫ (f ⁻¹ᵁ V.toOpens).toSpecΓ ≫
      Spec.map (CommRingCat.ofHom (@Subalgebra.toSubring _ _ _ _ (f.appAlgebra V.toOpens)
        (f.separableNormalizationSubalgebra V.toOpens)).subtype) ≫
      f.separableNormalizationChart V =
    (f ⁻¹ᵁ U.toOpens).toSpecΓ ≫
      Spec.map (CommRingCat.ofHom (@Subalgebra.toSubring _ _ _ _ (f.appAlgebra U.toOpens)
        (f.separableNormalizationSubalgebra U.toOpens)).subtype) ≫
      f.separableNormalizationChart U := by
  let r : CommRingCat.of (@Subalgebra.toSubring _ _ _ _ (f.appAlgebra V.toOpens)
      (f.separableNormalizationSubalgebra V.toOpens)) ⟶
    CommRingCat.of (@Subalgebra.toSubring _ _ _ _ (f.appAlgebra U.toOpens)
      (f.separableNormalizationSubalgebra U.toOpens)) :=
    f.separableNormalizationDiagram.map ((Scheme.AffineZariskiSite.toOpensFunctor Y).map i).op
  let ιV := CommRingCat.ofHom (@Subalgebra.toSubring _ _ _ _ (f.appAlgebra V.toOpens)
    (f.separableNormalizationSubalgebra V.toOpens)).subtype
  let ιU := CommRingCat.ofHom (@Subalgebra.toSubring _ _ _ _ (f.appAlgebra U.toOpens)
    (f.separableNormalizationSubalgebra U.toOpens)).subtype
  have hι : Spec.map r ≫ f.separableNormalizationChart V = f.separableNormalizationChart U :=
    colimit.w f.separableNormalizationGlueData.functor i
  have hring : r ≫ ιU = ιV ≫ X.presheaf.map (homOfLE hle).op := rfl
  calc X.homOfLE hle ≫ (f ⁻¹ᵁ V.toOpens).toSpecΓ ≫ Spec.map ιV ≫ f.separableNormalizationChart V
      = ((f ⁻¹ᵁ U.toOpens).toSpecΓ ≫ Spec.map (X.presheaf.map (homOfLE hle).op)) ≫
          Spec.map ιV ≫ f.separableNormalizationChart V := by
        rw [← Category.assoc, ← Scheme.Opens.toSpecΓ_SpecMap_presheaf_map _ _ hle, Category.assoc]
    _ = (f ⁻¹ᵁ U.toOpens).toSpecΓ ≫ Spec.map (ιV ≫ X.presheaf.map (homOfLE hle).op) ≫
          f.separableNormalizationChart V := by
        rw [Spec.map_comp, Category.assoc, Category.assoc]
    _ = (f ⁻¹ᵁ U.toOpens).toSpecΓ ≫ Spec.map ιU ≫ Spec.map r ≫ f.separableNormalizationChart V := by
        rw [← hring, Spec.map_comp, Category.assoc]
    _ = (f ⁻¹ᵁ U.toOpens).toSpecΓ ≫ Spec.map ιU ≫ f.separableNormalizationChart U := by rw [hι]

open TauCeti.AlgebraicGeometry.Scheme.AffineZariskiSite in
/-- Transition compatibility across the pulled-back small affine Zariski cover for gluing
`f.toSeparableNormalization`. -/
theorem toSeparableNormalization_compat
    {U V : ((Scheme.AffineZariskiSite.directedCover Y).pullback₁ f).I₀} (i : U ⟶ V) :
    Scheme.Cover.trans ((Scheme.AffineZariskiSite.directedCover Y).pullback₁ f) i ≫
      (pullbackRestrictIsoRestrict f (Scheme.AffineZariskiSite.toOpens V)).hom ≫
      (f ⁻¹ᵁ V.toOpens).toSpecΓ ≫
      Spec.map (CommRingCat.ofHom (@Subalgebra.toSubring _ _ _ _ (f.appAlgebra V.toOpens)
        (f.separableNormalizationSubalgebra V.toOpens)).subtype) ≫
      f.separableNormalizationChart V =
    (pullbackRestrictIsoRestrict f (Scheme.AffineZariskiSite.toOpens U)).hom ≫
      (f ⁻¹ᵁ U.toOpens).toSpecΓ ≫
      Spec.map (CommRingCat.ofHom (@Subalgebra.toSubring _ _ _ _ (f.appAlgebra U.toOpens)
        (f.separableNormalizationSubalgebra U.toOpens)).subtype) ≫
      f.separableNormalizationChart U := by
  have hle := f.preimage_mono ((Scheme.AffineZariskiSite.toOpensFunctor Y).map i).le
  exact (directedCover_pullback₁_trans_pullbackRestrictIsoRestrict_hom_assoc f i _).trans
    ((Category.assoc _ _ _).trans (congrArg _ (toChart_compat f i hle)))

/-- Canonical morphism $p_f : X \to Y'_f$ (`X ⟶ f.separableNormalization`), forming the radicial
leg of the factorization of $f$. -/
noncomputable def toSeparableNormalization : X ⟶ f.separableNormalization :=
  Scheme.OpenCover.glueMorphismsOfLocallyDirected
    ((Scheme.AffineZariskiSite.directedCover Y).pullback₁ f)
    (fun U ↦ (pullbackRestrictIsoRestrict f U.toOpens).hom ≫ (f ⁻¹ᵁ U.toOpens).toSpecΓ ≫
      Spec.map (CommRingCat.ofHom (@Subalgebra.toSubring _ _ _ _ (f.appAlgebra U.toOpens)
        (f.separableNormalizationSubalgebra U.toOpens)).subtype) ≫
      f.separableNormalizationChart U)
    (f.toSeparableNormalization_compat)

/-- Definitional equation for `f.toSeparableNormalization`. -/
theorem toSeparableNormalization_def :
    f.toSeparableNormalization =
      Scheme.OpenCover.glueMorphismsOfLocallyDirected
        ((Scheme.AffineZariskiSite.directedCover Y).pullback₁ f)
        (fun U ↦ (pullbackRestrictIsoRestrict f U.toOpens).hom ≫ (f ⁻¹ᵁ U.toOpens).toSpecΓ ≫
          Spec.map (CommRingCat.ofHom (@Subalgebra.toSubring _ _ _ _ (f.appAlgebra U.toOpens)
            (f.separableNormalizationSubalgebra U.toOpens)).subtype) ≫
          f.separableNormalizationChart U)
        (f.toSeparableNormalization_compat) := rfl

/-- Restriction of `f.toSeparableNormalization` to the preimage `f ⁻¹ᵁ U.toOpens` of an affine
open `U : Y.AffineZariskiSite`. -/
@[reassoc]
theorem ι_toSeparableNormalization (U : Y.AffineZariskiSite) :
    (f ⁻¹ᵁ U.toOpens).ι ≫ f.toSeparableNormalization =
      (f ⁻¹ᵁ U.toOpens).toSpecΓ ≫
        Spec.map (CommRingCat.ofHom (@Subalgebra.toSubring _ _ _ _ (f.appAlgebra U.toOpens)
          (f.separableNormalizationSubalgebra U.toOpens)).subtype) ≫
        f.separableNormalizationChart U := by
  rw [← cancel_epi (pullbackRestrictIsoRestrict f U.toOpens).hom, ← Category.assoc,
    pullbackRestrictIsoRestrict_hom_ι]
  exact Scheme.OpenCover.map_glueMorphismsOfLocallyDirected
    ((Scheme.AffineZariskiSite.directedCover Y).pullback₁ f) _
    (f.toSeparableNormalization_compat)
    (U : ((Scheme.AffineZariskiSite.directedCover Y).pullback₁ f).I₀)

/-- Canonical structure morphism $q_f : Y'_f \to Y$ (`f.separableNormalization ⟶ Y`), forming the
integral separable leg of the factorization of $f$. -/
noncomputable def fromSeparableNormalization : f.separableNormalization ⟶ Y :=
  f.separableNormalizationGlueData.toBase

/-- Definitional equation for `f.fromSeparableNormalization`. -/
theorem fromSeparableNormalization_def :
    f.fromSeparableNormalization = f.separableNormalizationGlueData.toBase := rfl

/-- Composition of the chart morphism `f.separableNormalizationChart U` with
`f.fromSeparableNormalization`. -/
@[reassoc]
theorem ι_fromSeparableNormalization (U : Y.AffineZariskiSite) :
    f.separableNormalizationChart U ≫ f.fromSeparableNormalization =
      Spec.map (CommRingCat.ofHom
        (let _ := f.appAlgebra U.toOpens
        algebraMap Γ(Y, U.toOpens) (f.separableNormalizationSubalgebra U.toOpens))) ≫
        U.2.fromSpec :=
  colimit.ι_desc _ _

/-- Preimage of an affine open `U : Y.AffineZariskiSite` along `f.fromSeparableNormalization`
equals the open range of the chart `f.separableNormalizationChart U`. -/
theorem fromSeparableNormalization_preimage (U : Y.AffineZariskiSite) :
    f.fromSeparableNormalization ⁻¹ᵁ U.toOpens =
      (f.separableNormalizationChart U).opensRange := by
  have h := f.separableNormalizationGlueData.toBase_preimage_eq_opensRange_ι U
  have hU : ((Scheme.AffineZariskiSite.directedCover Y).f U).opensRange = U.toOpens := by
    apply TopologicalSpace.Opens.ext
    change Set.range ((Scheme.AffineZariskiSite.directedCover Y).f U) = (U.toOpens : Set Y)
    rw [Scheme.AffineZariskiSite.directedCover_f, Scheme.Opens.range_ι]
  rwa [hU] at h

/-- The canonical factorization identity
`f.toSeparableNormalization ≫ f.fromSeparableNormalization = f`. -/
@[reassoc (attr := simp)]
theorem toSeparableNormalization_fromSeparableNormalization :
    f.toSeparableNormalization ≫ f.fromSeparableNormalization = f := by
  refine Scheme.Cover.hom_ext (X.openCoverOfIsOpenCover (fun U : Y.affineOpens ↦ f ⁻¹ᵁ U.1)
    (f.iSup_preimage_eq_top (iSup_affineOpens_eq_top Y))) _ _ fun U ↦ ?_
  let U' : Y.AffineZariskiSite := ⟨U.1, U.2⟩
  refine (f.ι_toSeparableNormalization_assoc U' _).trans ?_
  rw [f.ι_fromSeparableNormalization U', ← Spec.map_comp_assoc]
  have hcomp : CommRingCat.ofHom
      (let _ := f.appAlgebra U'.toOpens
      algebraMap Γ(Y, U'.toOpens) (f.separableNormalizationSubalgebra U'.toOpens)) ≫
      CommRingCat.ofHom (@Subalgebra.toSubring _ _ _ _ (f.appAlgebra U'.toOpens)
        (f.separableNormalizationSubalgebra U'.toOpens)).subtype = f.app U'.toOpens := by
    ext s; rfl
  rw [hcomp, Scheme.Opens.toSpecΓ_naturality_assoc, IsAffineOpen.toSpecΓ_fromSpec,
    morphismRestrict_ι]
  rfl

/-- Cocone on `f.separableNormalizationGlueData.functor` with vertex $Z$ for universal descent. -/
noncomputable def separableNormalizationDescCocone
    {Z : Scheme.{u}} [IsIntegral Z] (p : X ⟶ Z) (q : Z ⟶ Y) [IsDominant p] [IsIntegralHom q]
    [IsDominant q] (hpq : f = p ≫ q) (hq : q.IsSeparableMorphism) :
    Cocone f.separableNormalizationGlueData.functor where
  pt := Z
  ι.app U :=
    let U' : Y.AffineZariskiSite := U
    Spec.map (CommRingCat.ofHom
      ((p.appLE (q ⁻¹ᵁ U'.toOpens) (f ⁻¹ᵁ U'.toOpens) (by simp [hpq])).hom.codRestrict
        (@Subalgebra.toSubring _ _ _ _ (f.appAlgebra U'.toOpens)
          (f.separableNormalizationSubalgebra U'.toOpens))
        (f.appLE_mem_separableNormalizationSubalgebra p q hpq hq U'.2))) ≫
      (U'.2.preimage q).fromSpec
  ι.naturality {U V} i := by
    let U' : Y.AffineZariskiSite := U; let V' : Y.AffineZariskiSite := V
    let r : CommRingCat.of (@Subalgebra.toSubring _ _ _ _ (f.appAlgebra V'.toOpens)
        (f.separableNormalizationSubalgebra V'.toOpens)) ⟶
      CommRingCat.of (@Subalgebra.toSubring _ _ _ _ (f.appAlgebra U'.toOpens)
        (f.separableNormalizationSubalgebra U'.toOpens)) :=
      f.separableNormalizationDiagram.map ((Scheme.AffineZariskiSite.toOpensFunctor Y).map i).op
    let ψ (W : Y.AffineZariskiSite) := CommRingCat.ofHom
      ((p.appLE (q ⁻¹ᵁ W.toOpens) (f ⁻¹ᵁ W.toOpens) (by simp [hpq])).hom.codRestrict
        (@Subalgebra.toSubring _ _ _ _ (f.appAlgebra W.toOpens)
          (f.separableNormalizationSubalgebra W.toOpens))
        (f.appLE_mem_separableNormalizationSubalgebra p q hpq hq W.2))
    change Spec.map r ≫ (Spec.map (ψ V') ≫ (V'.2.preimage q).fromSpec) =
      (Spec.map (ψ U') ≫ (U'.2.preimage q).fromSpec) ≫ 𝟙 Z
    rw [Category.comp_id, ← Spec.map_comp_assoc,
      ← (V'.2.preimage q).map_fromSpec (U'.2.preimage q)
        (homOfLE (q.preimage_mono (Scheme.AffineZariskiSite.toOpens_mono i.le))).op,
      ← Spec.map_comp_assoc]
    congr 2; apply CommRingCat.hom_ext; ext c
    change X.presheaf.map (homOfLE _).op (p.appLE (q ⁻¹ᵁ V'.toOpens) (f ⁻¹ᵁ V'.toOpens) _ c) =
      p.appLE (q ⁻¹ᵁ U'.toOpens) (f ⁻¹ᵁ U'.toOpens) _ (Z.presheaf.map (homOfLE _).op c)
    rw [← CommRingCat.comp_apply, ← CommRingCat.comp_apply, appLE_map, map_appLE]

/-- Universal factorization descent morphism $d_{p, q} : Y'_f \to Z$
(`f.separableNormalization ⟶ Z`) for any factorization $f = p \gg q$ through an integral scheme
$Z$ with $p$ dominant and $q$ integral, dominant, and separable. -/
noncomputable def separableNormalizationDesc
    {Z : Scheme.{u}} [IsIntegral Z] (p : X ⟶ Z) (q : Z ⟶ Y) [IsDominant p] [IsIntegralHom q]
    [IsDominant q] (hpq : f = p ≫ q) (hq : q.IsSeparableMorphism) :
    f.separableNormalization ⟶ Z :=
  colimit.desc f.separableNormalizationGlueData.functor
    (f.separableNormalizationDescCocone p q hpq hq)

/-- Definitional equation for `f.separableNormalizationDesc p q hpq hq`. -/
theorem separableNormalizationDesc_def
    {Z : Scheme.{u}} [IsIntegral Z] (p : X ⟶ Z) (q : Z ⟶ Y) [IsDominant p] [IsIntegralHom q]
    [IsDominant q] (hpq : f = p ≫ q) (hq : q.IsSeparableMorphism) :
    f.separableNormalizationDesc p q hpq hq =
      colimit.desc f.separableNormalizationGlueData.functor
        (f.separableNormalizationDescCocone p q hpq hq) := rfl

/-- Composition of the chart morphism `f.separableNormalizationChart U` with the universal
descent morphism `f.separableNormalizationDesc p q hpq hq`. -/
@[reassoc (attr := simp)]
theorem ι_separableNormalizationDesc
    {Z : Scheme.{u}} [IsIntegral Z] (p : X ⟶ Z) (q : Z ⟶ Y) [IsDominant p] [IsIntegralHom q]
    [IsDominant q] (hpq : f = p ≫ q) (hq : q.IsSeparableMorphism) (U : Y.AffineZariskiSite) :
    f.separableNormalizationChart U ≫ f.separableNormalizationDesc p q hpq hq =
      Spec.map (CommRingCat.ofHom
        ((p.appLE (q ⁻¹ᵁ U.toOpens) (f ⁻¹ᵁ U.toOpens) (by simp [hpq])).hom.codRestrict
          (@Subalgebra.toSubring _ _ _ _ (f.appAlgebra U.toOpens)
            (f.separableNormalizationSubalgebra U.toOpens))
          (f.appLE_mem_separableNormalizationSubalgebra p q hpq hq U.2))) ≫
        (U.2.preimage q).fromSpec :=
  colimit.ι_desc (f.separableNormalizationDescCocone p q hpq hq)
    (U : (Scheme.AffineZariskiSite.directedCover Y).I₀)

end GluingAndDescent

end AlgebraicGeometry.Scheme.Hom
