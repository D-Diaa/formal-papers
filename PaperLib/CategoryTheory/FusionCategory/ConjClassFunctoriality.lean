/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.CategoryTheory.FusionCategory.ConjugacyClasses
public import PaperLib.CategoryTheory.FusionCategory.DeligneProduct
public import PaperLib.CategoryTheory.FusionCategory.EquivalenceInvariance

import Mathlib.LinearAlgebra.Dimension.Finrank
import TauCeti.CategoryTheory.Monoidal.Rigid.Functor
import TauCeti.CategoryTheory.Semisimple.Equivalence

/-!
# Functoriality and Permanence of Fusion-Category Conjugacy Classes

Establishes permanence and functoriality properties for conjugacy classes, class functions,
pseudo-unitarity, positivity, integrality, and Grothendieck-ring commutativity across Deligne
tensor products, fusion subcategories, and monoidal equivalences.

## Main declarations

* `CategoryTheory.essentiallySmall_of_fusion`, `CategoryTheory.frobeniusPerronDim_universe_eq`,
  `CategoryTheory.frobeniusPerronGlobalDim_universe_eq`,
  `CategoryTheory.isWeaklyIntegral_universe_iff`, `CategoryTheory.isIntegral_universe_iff`,
  `CategoryTheory.isPFusion_universe_iff`, `CategoryTheory.comm_splitK0_universe_iff`:
  universe independence of Frobenius–Perron invariants and `SplitK0` commutativity.
* `CategoryTheory.isPseudoUnitary_deligneProd_iff`,
  `CategoryTheory.leftDim_deligneProd_eq_frobeniusPerronDim`,
  `CategoryTheory.isWeaklyIntegral_deligneProd`, `CategoryTheory.isWeaklyIntegral_fullSubcategory`,
  `CategoryTheory.isIntegral_deligneProd_iff`, `CategoryTheory.isIntegral_fullSubcategory`,
  `CategoryTheory.isIntegral_iff_of_equivalence`,
  `CategoryTheory.isWeaklyIntegral_iff_of_equivalence`, `CategoryTheory.comm_splitK0_deligneProd`,
  `CategoryTheory.comm_splitK0_of_equivalence`, `CategoryTheory.comm_splitK0_fullSubcategory`,
  `CategoryTheory.isPointedFusion_of_pointedSubcatProp`,
  `CategoryTheory.isPointedFusion_of_pointedSubgroupProp`,
  `CategoryTheory.frobeniusPerronGlobalDim_pointedSubcat_deligneProd`:
  permanence across Deligne products, fusion subcategories, and monoidal equivalences.
* `CategoryTheory.fusionCoeff_map_of_equivalence`, `CategoryTheory.cfEquivOfEquivalence`,
  `CategoryTheory.cfEquivOfEquivalence_irredChar`, `CategoryTheory.equivConjClassIndex`,
  `CategoryTheory.classFuncChar_equivConjClassIndex`,
  `CategoryTheory.frobeniusPerronDim_equivConjClassIndex`:
  conjugacy-class functoriality under monoidal equivalences.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory TauCeti

universe w w' w₁ w₂ v v₁ v₂ u u₁ u₂

namespace CategoryTheory

attribute [local instance] Abelian.hasFiniteBiproducts

/-! ### 1. Universe Independence of Frobenius–Perron Invariants -/

section UniverseIrrel

/-- Any `k`-linear finite semisimple category with finite-dimensional hom spaces and finitely many
simple classes is essentially small in universe `w`, where `k : Type w`. -/
theorem essentiallySmall_of_fusion (k : Type w) [Field k] (C : Type u) [Category.{v} C]
    [Abelian C] [Linear k C] [IsFiniteSemisimpleCategory C]
    [∀ X Y : C, FiniteDimensional k (X ⟶ Y)] [Finite (SimpleClasses C)] :
    EssentiallySmall.{w} C := by
  rw [essentiallySmall_iff]
  refine ⟨?_, ⟨fun X Y ↦ ?_⟩⟩
  · have hinj : Function.Injective
        (fun X : Skeleton C ↦ TauCeti.simpleMultiplicities X.out) := by
      intro X Y hXY
      rw [← Quotient.out_eq X, ← Quotient.out_eq Y]
      exact Quot.sound ((TauCeti.nonempty_iso_iff_simpleMultiplicities_eq X.out Y.out).2 hXY)
    classical
    let _ : Fintype (SimpleClasses C) := Fintype.ofFinite _
    obtain ⟨e⟩ := Fintype.truncEquivFin (SimpleClasses C)
    have _ : Small.{w} (SimpleClasses C →₀ ℕ) :=
      small_of_injective (f := fun m : SimpleClasses C →₀ ℕ ↦
        fun i : Fin (Fintype.card (SimpleClasses C)) ↦ m (e.symm i))
        fun m₁ m₂ h ↦ by ext S; simpa using congrFun h (e S)
    exact small_of_injective hinj
  · let b := Module.finBasis k (X ⟶ Y)
    exact ⟨Fin (Module.finrank k (X ⟶ Y)) → k, ⟨b.equivFun.toEquiv⟩⟩

variable (k : Type w') [Field k] [IsAlgClosed k]
  {C : Type u} [Category.{v} C] [Abelian C] [MonoidalCategory C] [MonoidalPreadditive C]
  [RigidCategory C] [Linear k C] [IsFiniteSemisimpleCategory C]
  [∀ X Y : C, FiniteDimensional k (X ⟶ Y)] [Simple (𝟙_ C)]

/-- `frobeniusPerronDim` does not depend on the `EssentiallySmall.{w}` universe witness. -/
theorem frobeniusPerronDim_universe_eq [EssentiallySmall.{w₁} C] [EssentiallySmall.{w₂} C]
    [Finite (SimpleClasses C)] (X : C) :
    frobeniusPerronDim.{w₁} k X = frobeniusPerronDim.{w₂} k X :=
  frobeniusPerronDim_map_of_monoidal.{w', w₂, w₁, v, v, u, u} k (𝟭 C) X

/-- `frobeniusPerronGlobalDim` does not depend on the `EssentiallySmall.{w}` universe witness. -/
theorem frobeniusPerronGlobalDim_universe_eq [EssentiallySmall.{w₁} C] [EssentiallySmall.{w₂} C]
    [Fintype (SimpleClasses C)] :
    frobeniusPerronGlobalDim.{w₁} k C = frobeniusPerronGlobalDim.{w₂} k C := by
  simp only [frobeniusPerronGlobalDim_def]
  exact Finset.sum_congr rfl fun S _ ↦ by
    rw [frobeniusPerronDim_universe_eq.{w', w₁, w₂, v, u} k S.repr]

/-- `IsWeaklyIntegral` does not depend on the `EssentiallySmall.{w}` universe witness. -/
theorem isWeaklyIntegral_universe_iff [EssentiallySmall.{w₁} C] [EssentiallySmall.{w₂} C]
    [Fintype (SimpleClasses C)] :
    IsWeaklyIntegral.{w₁} k C ↔ IsWeaklyIntegral.{w₂} k C := by
  simp only [isWeaklyIntegral_iff,
    frobeniusPerronGlobalDim_universe_eq.{w', w₁, w₂, v, u} k]

/-- `IsIntegral` does not depend on the `EssentiallySmall.{w}` universe witness. -/
theorem isIntegral_universe_iff [EssentiallySmall.{w₁} C] [EssentiallySmall.{w₂} C]
    [Fintype (SimpleClasses C)] :
    IsIntegral.{w₁} k C ↔ IsIntegral.{w₂} k C := by
  simp only [isIntegral_iff, frobeniusPerronDim_universe_eq.{w', w₁, w₂, v, u} k]

/-- `IsPFusion` does not depend on the `EssentiallySmall.{w}` universe witness. -/
theorem isPFusion_universe_iff [EssentiallySmall.{w₁} C] [EssentiallySmall.{w₂} C]
    [Fintype (SimpleClasses C)] (p : ℕ) :
    IsPFusion.{w₁} k C p ↔ IsPFusion.{w₂} k C p := by
  simp only [isPFusion_iff, frobeniusPerronGlobalDim_universe_eq.{w', w₁, w₂, v, u} k]

omit [RigidCategory C] [Simple (𝟙_ C)] in
/-- Commutativity of `SplitK0` does not depend on the `EssentiallySmall.{w}` universe witness. -/
theorem comm_splitK0_universe_iff [EssentiallySmall.{w₁} C] [EssentiallySmall.{w₂} C] :
    (∀ x y : SplitK0.{w₁} C, x * y = y * x) ↔
      (∀ x y : SplitK0.{w₂} C, x * y = y * x) := by
  let e₁₂ : SplitK0.{w₁} C →+* SplitK0.{w₂} C := SplitK0.mapRingHom (𝟭 C)
  let e₂₁ : SplitK0.{w₂} C →+* SplitK0.{w₁} C := SplitK0.mapRingHom (𝟭 C)
  have hsurj₁₂ : Function.Surjective e₁₂ := fun y ↦ by
    have hlin : (LinearMap.id : SplitK0.{w₂} C →ₗ[ℤ] SplitK0.{w₂} C) =
        (e₁₂.comp e₂₁).toAddMonoidHom.toIntLinearMap :=
      (SplitK0.simpleBasis.{w₂} C).ext fun S ↦ by simp [e₁₂, e₂₁]
    exact ⟨e₂₁ y, (LinearMap.congr_fun hlin y).symm⟩
  have hsurj₂₁ : Function.Surjective e₂₁ := fun x ↦ by
    have hlin : (LinearMap.id : SplitK0.{w₁} C →ₗ[ℤ] SplitK0.{w₁} C) =
        (e₂₁.comp e₁₂).toAddMonoidHom.toIntLinearMap :=
      (SplitK0.simpleBasis.{w₁} C).ext fun S ↦ by simp [e₁₂, e₂₁]
    exact ⟨e₁₂ x, (LinearMap.congr_fun hlin x).symm⟩
  constructor
  · intro h x y
    obtain ⟨x', rfl⟩ := hsurj₁₂ x; obtain ⟨y', rfl⟩ := hsurj₁₂ y
    rw [← map_mul, ← map_mul, h x' y']
  · intro h x y
    obtain ⟨x', rfl⟩ := hsurj₂₁ x; obtain ⟨y', rfl⟩ := hsurj₂₁ y
    rw [← map_mul, ← map_mul, h x' y']

end UniverseIrrel

/-! ### 2. Permanence Under Deligne Products, Subcategories, and Equivalences -/

section DelignePermanence

private lemma endAlgEquiv_unit_deligneProd_tmul (k : Type w) [Field k] [IsAlgClosed k]
    {C : Type u₁} [Category.{v₁} C] [Abelian C] [Linear k C] [MonoidalCategory C]
    [MonoidalPreadditive C] [MonoidalLinear k C] [IsFiniteSemisimpleCategory C]
    [∀ X Y : C, FiniteDimensional k (X ⟶ Y)] [Simple (𝟙_ C)] [Finite (SimpleClasses C)]
    {D : Type u₂} [Category.{v₂} D] [Abelian D] [Linear k D] [MonoidalCategory D]
    [MonoidalPreadditive D] [MonoidalLinear k D] [IsFiniteSemisimpleCategory D]
    [∀ X Y : D, FiniteDimensional k (X ⟶ Y)] [Simple (𝟙_ D)] [Finite (SimpleClasses D)]
    (f : 𝟙_ C ⟶ 𝟙_ C) (g : 𝟙_ D ⟶ 𝟙_ D)
    (h : 𝟙_ (DeligneProd k C D) ⟶ 𝟙_ (DeligneProd k C D))
    (hh : h PUnit.unit PUnit.unit = ExternalTensorBox.homMk (k := k) f g) :
    endAlgEquivOfSimple k (𝟙_ (DeligneProd k C D)) (End.of h) =
      endAlgEquivOfSimple k (𝟙_ C) (End.of f) *
        endAlgEquivOfSimple k (𝟙_ D) (End.of g) := by
  let a := endAlgEquivOfSimple k (𝟙_ C) (End.of f)
  let b := endAlgEquivOfSimple k (𝟙_ D) (End.of g)
  have hf : f = a • 𝟙 (𝟙_ C) := (endAlgEquivOfSimple_smul_id (k := k) (End.of f)).symm
  have hg : g = b • 𝟙 (𝟙_ D) := (endAlgEquivOfSimple_smul_id (k := k) (End.of g)).symm
  have hsmul : h = (a * b) • 𝟙 (𝟙_ (DeligneProd k C D)) := by
    ext ⟨⟩ ⟨⟩
    rw [hh, hf, hg]
    simp only [Mat_.smul_apply, Mat_.id_apply_self]
    change (a • 𝟙 (𝟙_ C)) ⊗ₜ[k] (b • 𝟙 (𝟙_ D)) =
      (a * b) • (𝟙 (𝟙_ C) ⊗ₜ[k] 𝟙 (𝟙_ D))
    rw [TensorProduct.smul_tmul, smul_smul, TensorProduct.tmul_smul]
  exact (endAlgEquivOfSimple_apply_eq_iff (End.of h) (a * b)).mpr hsmul

private lemma endAlgEquiv_leftDim_deligneBox
    {C : Type u₁} [Category.{v₁} C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
    [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C] [PivotalCategory C]
    [IsFiniteSemisimpleCategory C] [∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)] [Simple (𝟙_ C)]
    [Finite (SimpleClasses C)]
    {D : Type u₂} [Category.{v₂} D] [Abelian D] [Linear ℂ D] [MonoidalCategory D]
    [MonoidalPreadditive D] [MonoidalLinear ℂ D] [RigidCategory D] [PivotalCategory D]
    [IsFiniteSemisimpleCategory D] [∀ X Y : D, FiniteDimensional ℂ (X ⟶ Y)] [Simple (𝟙_ D)]
    [Finite (SimpleClasses D)]
    (X : C) (Y : D) :
    endAlgEquivOfSimple ℂ (𝟙_ (DeligneProd ℂ C D))
        (End.of (leftDim (deligneBox ℂ X Y))) =
      endAlgEquivOfSimple ℂ (𝟙_ C) (End.of (leftDim X)) *
        endAlgEquivOfSimple ℂ (𝟙_ D) (End.of (leftDim Y)) := by
  refine endAlgEquiv_unit_deligneProd_tmul ℂ (leftDim X) (leftDim Y)
    (leftDim (deligneBox ℂ X Y)) ?_
  rw [← leftTrace_id, ← leftTrace_id, ← leftTrace_id, Mat_.leftTrace_apply]
  let _ : Unique (deligneBox ℂ X Y).ι := inferInstanceAs (Unique PUnit)
  rw [Fintype.sum_unique, Mat_.id_apply_self]
  change leftTrace (𝟙 (⟨X, Y⟩ : ExternalTensorBox ℂ C D)) = _
  rw [ExternalTensorBox.id_def, ExternalTensorBox.leftTrace_tmul]

section DeligneComplex

variable {C : Type u₁} [Category.{v₁} C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C] [PivotalCategory C]
  [IsFiniteSemisimpleCategory C] [∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)] [Simple (𝟙_ C)]
  [Fintype (SimpleClasses C)]
variable {D : Type u₂} [Category.{v₂} D] [Abelian D] [Linear ℂ D] [MonoidalCategory D]
  [MonoidalPreadditive D] [MonoidalLinear ℂ D] [RigidCategory D] [PivotalCategory D]
  [IsFiniteSemisimpleCategory D] [∀ X Y : D, FiniteDimensional ℂ (X ⟶ Y)] [Simple (𝟙_ D)]
  [Fintype (SimpleClasses D)]

/-- **Permanence of pseudo-unitarity**: `DeligneProd ℂ C D` is pseudo-unitary if and only if
both `C` and `D` are pseudo-unitary. -/
theorem isPseudoUnitary_deligneProd_iff :
    IsPseudoUnitary.{0} (DeligneProd ℂ C D) ↔
      let _ := essentiallySmall_of_fusion ℂ C
      let _ := essentiallySmall_of_fusion ℂ D
      IsPseudoUnitary.{0} C ∧ IsPseudoUnitary.{0} D := by
  let _ := essentiallySmall_of_fusion ℂ C
  let _ := essentiallySmall_of_fusion ℂ D
  dsimp only
  rw [isPseudoUnitary_iff_norm_leftDim_eq, isPseudoUnitary_iff_norm_leftDim_eq,
    isPseudoUnitary_iff_norm_leftDim_eq]
  have h1 : endAlgEquivOfSimple ℂ (𝟙_ C) (End.of (leftDim (𝟙_ C))) = 1 :=
    (endAlgEquivOfSimple_apply_eq_iff _ 1).mpr (by rw [leftDim_unit, one_smul])
  have h2 : endAlgEquivOfSimple ℂ (𝟙_ D) (End.of (leftDim (𝟙_ D))) = 1 :=
    (endAlgEquivOfSimple_apply_eq_iff _ 1).mpr (by rw [leftDim_unit, one_smul])
  constructor
  · intro h
    refine ⟨fun X _ ↦ ?_, fun Y _ ↦ ?_⟩
    · have _ : Simple (deligneBox ℂ X (𝟙_ D)) := instSimpleDeligneBox ℂ X (𝟙_ D)
      have hx := h (deligneBox ℂ X (𝟙_ D))
      rw [endAlgEquiv_leftDim_deligneBox, h2, mul_one,
        frobeniusPerronDim_deligneBox, frobeniusPerronDim_tensorUnit, mul_one] at hx
      exact hx
    · have _ : Simple (deligneBox ℂ (𝟙_ C) Y) := instSimpleDeligneBox ℂ (𝟙_ C) Y
      have hy := h (deligneBox ℂ (𝟙_ C) Y)
      rw [endAlgEquiv_leftDim_deligneBox, h1, one_mul,
        frobeniusPerronDim_deligneBox, frobeniusPerronDim_tensorUnit, one_mul] at hy
      exact hy
  · rintro ⟨hC, hD⟩ U _
    let p := (deligneSimpleClassesEquiv ℂ (C := C) (D := D)).symm (SimpleClasses.classOf U)
    have hiso : U ≅ deligneBox ℂ p.1.repr p.2.repr := by
      have hp : deligneSimpleClassesEquiv ℂ p = SimpleClasses.classOf U :=
        (deligneSimpleClassesEquiv ℂ).apply_symm_apply _
      exact (SimpleClasses.classOfReprIso U).symm ≪≫ eqToIso (congrArg SimpleClasses.repr hp.symm)
        ≪≫ deligneSimpleClassesEquivReprIso ℂ p
    rw [leftDim_congr hiso, frobeniusPerronDim_eq_of_iso ℂ hiso,
      endAlgEquiv_leftDim_deligneBox, norm_mul, hC p.1.repr, hD p.2.repr,
      frobeniusPerronDim_deligneBox]

end DeligneComplex

section DeligneComplexFinite

variable {C : Type u₁} [Category.{v₁} C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C] [PivotalCategory C]
  [IsFiniteSemisimpleCategory C] [∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)] [Simple (𝟙_ C)]
  [Finite (SimpleClasses C)]
variable {D : Type u₂} [Category.{v₂} D] [Abelian D] [Linear ℂ D] [MonoidalCategory D]
  [MonoidalPreadditive D] [MonoidalLinear ℂ D] [RigidCategory D] [PivotalCategory D]
  [IsFiniteSemisimpleCategory D] [∀ X Y : D, FiniteDimensional ℂ (X ⟶ Y)] [Simple (𝟙_ D)]
  [Finite (SimpleClasses D)]

/-- The canonical positive pivotal property `∀ X, leftDim X = FPdim X • 𝟙` passes to
`DeligneProd ℂ C D`. -/
theorem leftDim_deligneProd_eq_frobeniusPerronDim
    [EssentiallySmall.{0} C] [EssentiallySmall.{0} D]
    (hC : ∀ X : C, leftDim X = (frobeniusPerronDim.{0} ℂ X : ℂ) • 𝟙 (𝟙_ C))
    (hD : ∀ Y : D, leftDim Y = (frobeniusPerronDim.{0} ℂ Y : ℂ) • 𝟙 (𝟙_ D))
    (M : DeligneProd ℂ C D) :
    leftDim M = (frobeniusPerronDim.{0} ℂ M : ℂ) • 𝟙 (𝟙_ (DeligneProd ℂ C D)) := by
  classical
  let _ := Fintype.ofFinite (SimpleClasses C)
  let _ := Fintype.ofFinite (SimpleClasses D)
  have hsimple : ∀ U : SimpleClasses (DeligneProd ℂ C D),
      SplitK0.leftDimChar.{0} ℂ (DeligneProd ℂ C D) (SplitK0.of U.repr) =
        (frobeniusPerronDim.{0} ℂ U.repr : ℂ) := fun U ↦ by
    let p := (deligneSimpleClassesEquiv ℂ (C := C) (D := D)).symm U
    have hiso : U.repr ≅ deligneBox ℂ p.1.repr p.2.repr :=
      eqToIso (congrArg SimpleClasses.repr
        ((deligneSimpleClassesEquiv ℂ (C := C) (D := D)).apply_symm_apply U).symm) ≪≫
        deligneSimpleClassesEquivReprIso ℂ p
    rw [SplitK0.leftDimChar_of, endAlgEquivOfSimple_apply_eq_iff, leftDim_congr hiso,
      frobeniusPerronDim_eq_of_iso ℂ hiso]
    refine (endAlgEquivOfSimple_apply_eq_iff _ _).mp ?_
    rw [endAlgEquiv_leftDim_deligneBox,
      (endAlgEquivOfSimple_apply_eq_iff _ _).mpr (hC p.1.repr),
      (endAlgEquivOfSimple_apply_eq_iff _ _).mpr (hD p.2.repr),
      frobeniusPerronDim_deligneBox, Complex.ofReal_mul]
  rw [← SplitK0.leftDimChar_of_smul_id.{0} ℂ M, frobeniusPerronDim_eq_sum,
    SplitK0.of_eq_sum, map_finsuppSum, Finsupp.sum_fintype _ _ (by simp)]
  simp [hsimple, Finset.sum_smul]

end DeligneComplexFinite

end DelignePermanence

section PermanenceGeneral

variable (k : Type w) [Field k] [IsAlgClosed k]

/-- If `C` and `D` are weakly integral, then `DeligneProd k C D` is weakly integral. -/
theorem isWeaklyIntegral_deligneProd
    {C : Type u₁} [Category.{v₁} C] [Abelian C] [Linear k C] [MonoidalCategory C]
    [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
    [IsFiniteSemisimpleCategory C] [∀ X Y : C, FiniteDimensional k (X ⟶ Y)] [Simple (𝟙_ C)]
    [EssentiallySmall.{w} C] [Fintype (SimpleClasses C)]
    {D : Type u₂} [Category.{v₂} D] [Abelian D] [Linear k D] [MonoidalCategory D]
    [MonoidalPreadditive D] [MonoidalLinear k D] [RigidCategory D]
    [IsFiniteSemisimpleCategory D] [∀ X Y : D, FiniteDimensional k (X ⟶ Y)] [Simple (𝟙_ D)]
    [EssentiallySmall.{w} D] [Fintype (SimpleClasses D)]
    (hC : IsWeaklyIntegral.{w} k C) (hD : IsWeaklyIntegral.{w} k D) :
    IsWeaklyIntegral.{w} k (DeligneProd k C D) := by
  obtain ⟨m, hm⟩ := hC; obtain ⟨n, hn⟩ := hD
  exact ⟨m * n, by rw [frobeniusPerronGlobalDim_deligneProd, hm, hn, Nat.cast_mul]⟩

/-- `DeligneProd k C D` is integral if and only if both `C` and `D` are integral. -/
theorem isIntegral_deligneProd_iff
    {C : Type u₁} [Category.{v₁} C] [Abelian C] [Linear k C] [MonoidalCategory C]
    [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
    [IsFiniteSemisimpleCategory C] [∀ X Y : C, FiniteDimensional k (X ⟶ Y)] [Simple (𝟙_ C)]
    [EssentiallySmall.{w} C] [Fintype (SimpleClasses C)]
    {D : Type u₂} [Category.{v₂} D] [Abelian D] [Linear k D] [MonoidalCategory D]
    [MonoidalPreadditive D] [MonoidalLinear k D] [RigidCategory D]
    [IsFiniteSemisimpleCategory D] [∀ X Y : D, FiniteDimensional k (X ⟶ Y)] [Simple (𝟙_ D)]
    [EssentiallySmall.{w} D] [Fintype (SimpleClasses D)] :
    IsIntegral.{w} k (DeligneProd k C D) ↔ IsIntegral.{w} k C ∧ IsIntegral.{w} k D := by
  simp only [isIntegral_iff]
  constructor
  · intro h
    refine ⟨fun S ↦ ?_, fun T ↦ ?_⟩
    · obtain ⟨n, hn⟩ := h (deligneSimpleClassesEquiv k (S, SimpleClasses.classOf (𝟙_ D)))
      rw [frobeniusPerronDim_eq_of_iso k (deligneSimpleClassesEquivReprIso k _),
        frobeniusPerronDim_deligneBox_simple,
        frobeniusPerronDim_eq_of_iso k (SimpleClasses.classOfReprIso (𝟙_ D)),
        frobeniusPerronDim_tensorUnit, mul_one] at hn
      exact ⟨n, hn⟩
    · obtain ⟨n, hn⟩ := h (deligneSimpleClassesEquiv k (SimpleClasses.classOf (𝟙_ C), T))
      rw [frobeniusPerronDim_eq_of_iso k (deligneSimpleClassesEquivReprIso k _),
        frobeniusPerronDim_deligneBox_simple,
        frobeniusPerronDim_eq_of_iso k (SimpleClasses.classOfReprIso (𝟙_ C)),
        frobeniusPerronDim_tensorUnit, one_mul] at hn
      exact ⟨n, hn⟩
  · rintro ⟨hC, hD⟩ U
    let p := (deligneSimpleClassesEquiv k (C := C) (D := D)).symm U
    obtain ⟨m, hm⟩ := hC p.1; obtain ⟨n, hn⟩ := hD p.2
    have hU : U = deligneSimpleClassesEquiv k p :=
      ((deligneSimpleClassesEquiv k (C := C) (D := D)).apply_symm_apply U).symm
    refine ⟨m * n, ?_⟩
    rw [hU, frobeniusPerronDim_eq_of_iso k (deligneSimpleClassesEquivReprIso k p),
      frobeniusPerronDim_deligneBox_simple, hm, hn, Nat.cast_mul]

/-- Commutativity of `SplitK0` is preserved by `DeligneProd`. -/
theorem comm_splitK0_deligneProd
    {C : Type u₁} [Category.{v₁} C] [Abelian C] [Linear k C] [MonoidalCategory C]
    [MonoidalPreadditive C] [MonoidalLinear k C] [IsFiniteSemisimpleCategory C]
    [∀ X Y : C, FiniteDimensional k (X ⟶ Y)] [EssentiallySmall.{w} C] [Finite (SimpleClasses C)]
    {D : Type u₂} [Category.{v₂} D] [Abelian D] [Linear k D] [MonoidalCategory D]
    [MonoidalPreadditive D] [MonoidalLinear k D] [IsFiniteSemisimpleCategory D]
    [∀ X Y : D, FiniteDimensional k (X ⟶ Y)] [EssentiallySmall.{w} D] [Finite (SimpleClasses D)]
    (hC : ∀ x y : SplitK0.{w} C, x * y = y * x)
    (hD : ∀ x y : SplitK0.{w} D, x * y = y * x)
    (x y : SplitK0.{w} (DeligneProd k C D)) : x * y = y * x := by
  classical
  let _ := Fintype.ofFinite (SimpleClasses C)
  let _ := Fintype.ofFinite (SimpleClasses D)
  let _ := instFintypeSimpleClassesDeligneProd k (C := C) (D := D)
  have hbasis : ∀ U V : SimpleClasses (DeligneProd k C D),
      SplitK0.simpleBasis (DeligneProd k C D) U * SplitK0.simpleBasis (DeligneProd k C D) V =
        SplitK0.simpleBasis (DeligneProd k C D) V * SplitK0.simpleBasis (DeligneProd k C D) U := by
    intro U V
    obtain ⟨⟨S₁, T₁⟩, rfl⟩ := (deligneSimpleClassesEquiv k (C := C) (D := D)).surjective U
    obtain ⟨⟨S₂, T₂⟩, rfl⟩ := (deligneSimpleClassesEquiv k (C := C) (D := D)).surjective V
    rw [SplitK0.simpleBasis_mul_simpleBasis_eq_sum_fusionCoeff k,
      SplitK0.simpleBasis_mul_simpleBasis_eq_sum_fusionCoeff k]
    refine Finset.sum_congr rfl fun W _ ↦ ?_
    obtain ⟨⟨S₃, T₃⟩, rfl⟩ := (deligneSimpleClassesEquiv k (C := C) (D := D)).surjective W
    have hc1 := congrArg ((SplitK0.simpleBasis C).repr · S₃) (hC (SplitK0.simpleBasis C S₁)
      (SplitK0.simpleBasis C S₂))
    have hc2 := congrArg ((SplitK0.simpleBasis D).repr · T₃) (hD (SplitK0.simpleBasis D T₁)
      (SplitK0.simpleBasis D T₂))
    rw [SplitK0.simpleBasis_repr_simpleBasis_mul_simpleBasis_eq_fusionCoeff k,
      SplitK0.simpleBasis_repr_simpleBasis_mul_simpleBasis_eq_fusionCoeff k] at hc1 hc2
    have hc1n : fusionCoeff k S₁ S₂ S₃ = fusionCoeff k S₂ S₁ S₃ := by exact_mod_cast hc1
    have hc2n : fusionCoeff k T₁ T₂ T₃ = fusionCoeff k T₂ T₁ T₃ := by exact_mod_cast hc2
    rw [fusionCoeff_deligneProd, fusionCoeff_deligneProd, hc1n, hc2n]
  have hl : (AddMonoidHom.mulLeft x).toIntLinearMap = (AddMonoidHom.mulRight x).toIntLinearMap :=
    (SplitK0.simpleBasis (DeligneProd k C D)).ext fun V ↦ by
      have hr : (AddMonoidHom.mulRight (SplitK0.simpleBasis (DeligneProd k C D) V)).toIntLinearMap =
          (AddMonoidHom.mulLeft (SplitK0.simpleBasis (DeligneProd k C D) V)).toIntLinearMap :=
        (SplitK0.simpleBasis (DeligneProd k C D)).ext fun U ↦ hbasis U V
      exact LinearMap.congr_fun hr x
  exact LinearMap.congr_fun hl y

/-- Every fusion subcategory of a weakly integral fusion category is weakly integral. -/
theorem isWeaklyIntegral_fullSubcategory
    {C : Type u} [Category.{v} C] [Abelian C] [Linear k C] [MonoidalCategory C]
    [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
    [IsFiniteSemisimpleCategory C] [∀ X Y : C, FiniteDimensional k (X ⟶ Y)] [Simple (𝟙_ C)]
    [EssentiallySmall.{w'} C] [Fintype (SimpleClasses C)]
    (P : ObjectProperty C) [IsFusionSubcategory P] (hWI : IsWeaklyIntegral.{w'} k C) :
    let _ := fullSubcategoryRigidCategory P
    IsWeaklyIntegral.{w'} k P.FullSubcategory := by
  classical
  let _ := fullSubcategoryRigidCategory P
  dsimp only
  rw [isWeaklyIntegral_iff]
  have hex (S : SimpleClasses C) : ∃ n : ℕ, frobeniusPerronDim.{w'} k S.repr ^ 2 = (n : ℝ) := by
    obtain ⟨n, _, hn⟩ := exists_nat_eq_sq_frobeniusPerronDim_of_isWeaklyIntegral hWI S
    exact ⟨n, hn⟩
  choose f hf using hex
  refine ⟨∑ S ∈ Finset.univ.filter (fun S : SimpleClasses C ↦ P S.repr), f S, ?_⟩
  rw [frobeniusPerronGlobalDim_fullSubcategory P k]
  push_cast
  exact Finset.sum_congr rfl fun S _ ↦ hf S

/-- Every fusion subcategory of an integral fusion category is integral. -/
theorem isIntegral_fullSubcategory
    {C : Type u} [Category.{v} C] [Abelian C] [Linear k C] [MonoidalCategory C]
    [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
    [IsFiniteSemisimpleCategory C] [∀ X Y : C, FiniteDimensional k (X ⟶ Y)] [Simple (𝟙_ C)]
    [EssentiallySmall.{w'} C] [Fintype (SimpleClasses C)]
    (P : ObjectProperty C) [IsFusionSubcategory P] (hInt : IsIntegral.{w'} k C) :
    let _ := fullSubcategoryRigidCategory P
    IsIntegral.{w'} k P.FullSubcategory := by
  let _ := fullSubcategoryRigidCategory P
  dsimp only
  intro S
  obtain ⟨n, hn⟩ := hInt (simpleClassesFullSubcategoryEquiv P S).1
  refine ⟨n, ?_⟩
  rw [frobeniusPerronDim_fullSubcategory_eq P k S.repr,
    frobeniusPerronDim_eq_of_iso k (simpleClassesFullSubcategoryEquivReprIso P S).symm, hn]

/-- Commutativity of `SplitK0` passes to any fusion subcategory. -/
theorem comm_splitK0_fullSubcategory
    {C : Type u} [Category.{v} C] [Abelian C] [MonoidalCategory C] [MonoidalPreadditive C]
    [RigidCategory C] [IsFiniteSemisimpleCategory C] [EssentiallySmall.{w'} C]
    (P : ObjectProperty C) [IsFusionSubcategory P]
    (hcomm : ∀ x y : SplitK0.{w'} C, x * y = y * x) :
    let _ := fullSubcategoryRigidCategory P
    ∀ x y : SplitK0.{w'} P.FullSubcategory, x * y = y * x := by
  let _ := fullSubcategoryRigidCategory P
  dsimp only
  intro x y
  have hinj : Function.Injective (SplitK0.mapRingHom P.ι :
      SplitK0.{w'} P.FullSubcategory →+* SplitK0.{w'} C) := by
    intro a b hab
    refine (SplitK0.simpleBasis P.FullSubcategory).repr.injective ?_
    ext S
    let T := (simpleClassesFullSubcategoryEquiv P S).1
    let φ₁ : SplitK0.{w'} P.FullSubcategory →ₗ[ℤ] ℤ :=
      { toFun := fun z ↦ (SplitK0.simpleBasis C).repr (SplitK0.mapRingHom P.ι z) T
        map_add' := fun u v ↦ by simp
        map_smul' := fun r u ↦ by
          rw [RingHom.id_apply, map_zsmul, map_zsmul, Finsupp.coe_smul, Pi.smul_apply] }
    let φ₂ : SplitK0.{w'} P.FullSubcategory →ₗ[ℤ] ℤ :=
      { toFun := fun z ↦ (SplitK0.simpleBasis P.FullSubcategory).repr z S
        map_add' := fun u v ↦ by simp
        map_smul' := fun r u ↦ by
          rw [RingHom.id_apply, map_zsmul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul] }
    have hval : φ₁ = φ₂ := (SplitK0.simpleBasis P.FullSubcategory).ext fun U ↦ by
      classical
      dsimp only [φ₁, φ₂, LinearMap.coe_mk, AddHom.coe_mk]
      have hmap : SplitK0.mapRingHom P.ι (SplitK0.simpleBasis P.FullSubcategory U) =
          SplitK0.simpleBasis C (simpleClassesFullSubcategoryEquiv P U).1 := by
        rw [SplitK0.simpleBasis_apply, SplitK0.mapRingHom_of, ObjectProperty.ι_obj,
          SplitK0.of_congr (simpleClassesFullSubcategoryEquivReprIso P U).symm,
          SplitK0.simpleBasis_apply]
      rw [hmap, Module.Basis.repr_self, Module.Basis.repr_self, Finsupp.single_apply,
        Finsupp.single_apply]
      have hiff : (simpleClassesFullSubcategoryEquiv P U).1 = T ↔ U = S :=
        ⟨fun h ↦ (simpleClassesFullSubcategoryEquiv P).injective (Subtype.ext h),
         fun h ↦ by simp [h, T]⟩
      simp only [hiff]
    have ha := LinearMap.congr_fun hval a
    have hb := LinearMap.congr_fun hval b
    dsimp only [φ₁, φ₂, LinearMap.coe_mk, AddHom.coe_mk] at ha hb
    rw [← ha, ← hb, hab]
  exact hinj (by rw [map_mul, map_mul, hcomm (SplitK0.mapRingHom P.ι x) (SplitK0.mapRingHom P.ι y)])

/-- `IsIntegral` is invariant under monoidal equivalences. -/
theorem isIntegral_iff_of_equivalence
    {D : Type u₁} [Category.{v₁} D] [Abelian D] [MonoidalCategory D] [MonoidalPreadditive D]
    [RigidCategory D] [Linear k D] [IsFiniteSemisimpleCategory D]
    [∀ X Y : D, FiniteDimensional k (X ⟶ Y)] [Simple (𝟙_ D)] [EssentiallySmall.{w₁} D]
    [Fintype (SimpleClasses D)]
    {E : Type u₂} [Category.{v₂} E] [Abelian E] [MonoidalCategory E] [MonoidalPreadditive E]
    [RigidCategory E] [Linear k E] [IsFiniteSemisimpleCategory E]
    [∀ X Y : E, FiniteDimensional k (X ⟶ Y)] [Simple (𝟙_ E)] [EssentiallySmall.{w₂} E]
    [Fintype (SimpleClasses E)]
    (e : D ≌ E) [e.functor.Additive] [e.functor.Monoidal] :
    IsIntegral.{w₁} k D ↔ IsIntegral.{w₂} k E := by
  simp only [isIntegral_iff]
  constructor
  · intro h T
    obtain ⟨n, hn⟩ := h ((SimpleClasses.equiv e).symm T)
    have hT := simpleClasses_dim_eq_of_equivalence k e ((SimpleClasses.equiv e).symm T)
    rw [Equiv.apply_symm_apply] at hT
    exact ⟨n, hT.trans hn⟩
  · intro h S
    obtain ⟨n, hn⟩ := h (SimpleClasses.equiv e S)
    exact ⟨n, (simpleClasses_dim_eq_of_equivalence k e S).symm.trans hn⟩

/-- `IsWeaklyIntegral` is invariant under monoidal equivalences. -/
theorem isWeaklyIntegral_iff_of_equivalence
    {D : Type u₁} [Category.{v₁} D] [Abelian D] [MonoidalCategory D] [MonoidalPreadditive D]
    [RigidCategory D] [Linear k D] [IsFiniteSemisimpleCategory D]
    [∀ X Y : D, FiniteDimensional k (X ⟶ Y)] [Simple (𝟙_ D)] [EssentiallySmall.{w₁} D]
    [Fintype (SimpleClasses D)]
    {E : Type u₂} [Category.{v₂} E] [Abelian E] [MonoidalCategory E] [MonoidalPreadditive E]
    [RigidCategory E] [Linear k E] [IsFiniteSemisimpleCategory E]
    [∀ X Y : E, FiniteDimensional k (X ⟶ Y)] [Simple (𝟙_ E)] [EssentiallySmall.{w₂} E]
    [Fintype (SimpleClasses E)]
    (e : D ≌ E) [e.functor.Additive] [e.functor.Monoidal] :
    IsWeaklyIntegral.{w₁} k D ↔ IsWeaklyIntegral.{w₂} k E := by
  simp only [isWeaklyIntegral_iff, frobeniusPerronGlobalDim_eq_of_monoidal_equivalence k e]

/-- Commutativity of `SplitK0` transfers across a monoidal equivalence. -/
theorem comm_splitK0_of_equivalence
    {D : Type u₁} [Category.{v₁} D] [Abelian D] [MonoidalCategory D] [MonoidalPreadditive D]
    [EssentiallySmall.{w₁} D]
    {E : Type u₂} [Category.{v₂} E] [Abelian E] [MonoidalCategory E] [MonoidalPreadditive E]
    [EssentiallySmall.{w₂} E]
    (e : D ≌ E) [e.functor.Additive] [e.functor.Monoidal]
    (hD : ∀ x y : SplitK0.{w₁} D, x * y = y * x) :
    ∀ x y : SplitK0.{w₂} E, x * y = y * x := by
  let φ : SplitK0.{w₁} D →+* SplitK0.{w₂} E := SplitK0.mapRingHom e.functor
  have heq : (SplitK0.mapEquiv e).toAddMonoidHom = φ.toAddMonoidHom :=
    SplitK0.hom_ext fun X ↦ by simp [φ]
  have hsurj : Function.Surjective φ := fun y ↦ by
    obtain ⟨a, ha⟩ := (SplitK0.mapEquiv e).surjective y
    exact ⟨a, (DFunLike.congr_fun heq a).symm.trans ha⟩
  intro x y
  obtain ⟨x', rfl⟩ := hsurj x; obtain ⟨y', rfl⟩ := hsurj y
  rw [← map_mul, ← map_mul, hD x' y']

/-- The maximal pointed subcategory `pointedSubcatProp k C` is pointed as a fusion category. -/
theorem isPointedFusion_of_pointedSubcatProp
    {C : Type u} [Category.{v} C] [Abelian C] [Linear k C] [MonoidalCategory C]
    [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
    [IsFiniteSemisimpleCategory C] [∀ X Y : C, FiniteDimensional k (X ⟶ Y)] [Simple (𝟙_ C)]
    [EssentiallySmall.{w'} C] [Finite (SimpleClasses C)] :
    let _ := fullSubcategoryRigidCategory (pointedSubcatProp.{w'} k C)
    IsPointedFusion.{w'} k (pointedSubcatProp.{w'} k C).FullSubcategory := by
  let _ := fullSubcategoryRigidCategory (pointedSubcatProp.{w'} k C)
  dsimp only
  intro S
  rw [isInvertibleSimpleClass_iff, frobeniusPerronDim_fullSubcategory_eq _ k S.repr,
    frobeniusPerronDim_eq_of_iso k (simpleClassesFullSubcategoryEquivReprIso _ S).symm]
  exact (simpleSetObjProp_repr_iff _ _).mp (simpleClassesFullSubcategoryEquiv _ S).2

/-- Every subgroup-defined pointed subcategory `pointedSubgroupProp k H` is pointed. -/
theorem isPointedFusion_of_pointedSubgroupProp
    {C : Type u} [Category.{v} C] [Abelian C] [Linear k C] [MonoidalCategory C]
    [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
    [IsFiniteSemisimpleCategory C] [∀ X Y : C, FiniteDimensional k (X ⟶ Y)] [Simple (𝟙_ C)]
    [EssentiallySmall.{w'} C] [Finite (SimpleClasses C)]
    (H : Subgroup (InvertibleSimpleClasses.{w'} k C)) :
    let _ := fullSubcategoryRigidCategory (pointedSubgroupProp.{w'} k H)
    IsPointedFusion.{w'} k (pointedSubgroupProp.{w'} k H).FullSubcategory := by
  let _ := fullSubcategoryRigidCategory (pointedSubgroupProp.{w'} k H)
  dsimp only
  intro S
  rw [isInvertibleSimpleClass_iff, frobeniusPerronDim_fullSubcategory_eq _ k S.repr,
    frobeniusPerronDim_eq_of_iso k (simpleClassesFullSubcategoryEquivReprIso _ S).symm]
  obtain ⟨g, hg⟩ := (simpleSetObjProp_repr_iff _ _).mp (simpleClassesFullSubcategoryEquiv _ S).2
  exact hg ▸ g.1.2

/-- Multiplicativity of the pointed subcategory global FPdim on `DeligneProd k C D`:
`FPdim((DeligneProd k C D)_pt) = FPdim(C_pt) * FPdim(D_pt)`. -/
theorem frobeniusPerronGlobalDim_pointedSubcat_deligneProd
    {C : Type u₁} [Category.{v₁} C] [Abelian C] [Linear k C] [MonoidalCategory C]
    [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
    [IsFiniteSemisimpleCategory C] [∀ X Y : C, FiniteDimensional k (X ⟶ Y)] [Simple (𝟙_ C)]
    [EssentiallySmall.{w} C] [Fintype (SimpleClasses C)]
    {D : Type u₂} [Category.{v₂} D] [Abelian D] [Linear k D] [MonoidalCategory D]
    [MonoidalPreadditive D] [MonoidalLinear k D] [RigidCategory D]
    [IsFiniteSemisimpleCategory D] [∀ X Y : D, FiniteDimensional k (X ⟶ Y)] [Simple (𝟙_ D)]
    [EssentiallySmall.{w} D] [Fintype (SimpleClasses D)] :
    let _ := fullSubcategoryRigidCategory (pointedSubcatProp.{w} k (DeligneProd k C D))
    let _ := fullSubcategoryRigidCategory (pointedSubcatProp.{w} k C)
    let _ := fullSubcategoryRigidCategory (pointedSubcatProp.{w} k D)
    frobeniusPerronGlobalDim.{w} k (pointedSubcatProp.{w} k (DeligneProd k C D)).FullSubcategory =
      frobeniusPerronGlobalDim.{w} k (pointedSubcatProp.{w} k C).FullSubcategory *
        frobeniusPerronGlobalDim.{w} k (pointedSubcatProp.{w} k D).FullSubcategory := by
  let _ := fullSubcategoryRigidCategory (pointedSubcatProp.{w} k (DeligneProd k C D))
  let _ := fullSubcategoryRigidCategory (pointedSubcatProp.{w} k C)
  let _ := fullSubcategoryRigidCategory (pointedSubcatProp.{w} k D)
  dsimp only
  rw [frobeniusPerronGlobalDim_pointedSubcat k, frobeniusPerronGlobalDim_pointedSubcat k,
    frobeniusPerronGlobalDim_pointedSubcat k, ← Nat.cast_mul, ← Nat.card_prod]
  congr 1
  refine Nat.card_congr ?_
  have heq_dim (p : SimpleClasses C × SimpleClasses D) :
      IsInvertibleSimpleClass.{w} k (deligneSimpleClassesEquiv k p) ↔
        IsInvertibleSimpleClass.{w} k p.1 ∧ IsInvertibleSimpleClass.{w} k p.2 := by
    rw [isInvertibleSimpleClass_iff, isInvertibleSimpleClass_iff, isInvertibleSimpleClass_iff,
      frobeniusPerronDim_eq_of_iso k (deligneSimpleClassesEquivReprIso k p),
      frobeniusPerronDim_deligneBox_simple]
    have h1 : 1 ≤ frobeniusPerronDim.{w} k p.1.repr :=
      one_le_frobeniusPerronDim k (Simple.not_isZero p.1.repr)
    have h2 : 1 ≤ frobeniusPerronDim.{w} k p.2.repr :=
      one_le_frobeniusPerronDim k (Simple.not_isZero p.2.repr)
    constructor
    · intro hm
      refine ⟨le_antisymm ?_ h1, le_antisymm ?_ h2⟩ <;> nlinarith
    · rintro ⟨hm1, hm2⟩; rw [hm1, hm2, mul_one]
  exact
    { toFun := fun g ↦
        let p := (deligneSimpleClassesEquiv k (C := C) (D := D)).symm g.1
        have hp : IsInvertibleSimpleClass.{w} k p.1 ∧ IsInvertibleSimpleClass.{w} k p.2 :=
          (heq_dim p).mp <| by simpa [p] using g.2
        (⟨p.1, hp.1⟩, ⟨p.2, hp.2⟩)
      invFun := fun ⟨g, h⟩ ↦
        ⟨deligneSimpleClassesEquiv k (g.1, h.1), (heq_dim (g.1, h.1)).mpr ⟨g.2, h.2⟩⟩
      left_inv := fun g ↦ Subtype.ext ((deligneSimpleClassesEquiv k).apply_symm_apply g.1)
      right_inv := by
        rintro ⟨g, h⟩
        refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_) <;>
          simp only [(deligneSimpleClassesEquiv k (C := C) (D := D)).symm_apply_apply] }

end PermanenceGeneral

/-! ### 3. Conjugacy-Class Functoriality Under Equivalences -/

section EquivFunctoriality

variable (k : Type w) [Field k] [IsAlgClosed k]
variable {D : Type u₁} [Category.{v₁} D] [Abelian D] [Linear k D] [MonoidalCategory D]
  [MonoidalPreadditive D] [MonoidalLinear k D] [RigidCategory D] [IsFiniteSemisimpleCategory D]
  [∀ X Y : D, FiniteDimensional k (X ⟶ Y)] [Simple (𝟙_ D)]
variable {E : Type u₂} [Category.{v₂} E] [Abelian E] [Linear k E] [MonoidalCategory E]
  [MonoidalPreadditive E] [MonoidalLinear k E] [RigidCategory E] [IsFiniteSemisimpleCategory E]
  [∀ X Y : E, FiniteDimensional k (X ⟶ Y)] [Simple (𝟙_ E)]
variable (e : D ≌ E) [e.functor.Additive] [e.functor.Monoidal]

omit [MonoidalPreadditive D] [MonoidalLinear k D] [RigidCategory D] [Simple (𝟙_ D)]
  [MonoidalPreadditive E] [MonoidalLinear k E] [RigidCategory E] [IsFiniteSemisimpleCategory E]
  [Simple (𝟙_ E)] [e.functor.Additive] in
/-- A `k`-linear additive monoidal equivalence preserves fusion coefficients. -/
theorem fusionCoeff_map_of_equivalence (S T U : SimpleClasses D) :
    fusionCoeff k (SimpleClasses.equiv e S) (SimpleClasses.equiv e T)
        (SimpleClasses.equiv e U) = fusionCoeff k S T U := by
  let _ := IsFiniteSemisimpleCategory.of_equivalence e
  rw [fusionCoeff_eq_simpleMultiplicities k, fusionCoeff_eq_simpleMultiplicities k]
  have hiso : (SimpleClasses.equiv e S).repr ⊗ (SimpleClasses.equiv e T).repr ≅
      e.functor.obj (S.repr ⊗ T.repr) :=
    tensorIso (SimpleClasses.equivApplyReprIso e S) (SimpleClasses.equivApplyReprIso e T) ≪≫
      Functor.Monoidal.μIso e.functor S.repr T.repr
  rw [simpleMultiplicities_eq_of_iso hiso]
  exact simpleMultiplicities_map_equivalence_apply e (S.repr ⊗ T.repr) U

/-- Class-function `k`-algebra isomorphism induced by a `k`-linear additive monoidal
equivalence `e : D ≌ E`. -/
def cfEquivOfEquivalence [PivotalCategory D] [PivotalCategory E]
    [Fintype (SimpleClasses D)] [Fintype (SimpleClasses E)] :
    ClassFunctions k D ≃ₐ[k] ClassFunctions k E :=
  AlgEquiv.ofLinearEquiv
    ((irredCharBasis k D).equiv (irredCharBasis k E) (SimpleClasses.equiv e))
    (by
      have h1 : (1 : ClassFunctions k D) = irredCharBasis k D (SimpleClasses.classOf (𝟙_ D)) := by
        rw [irredCharBasis_apply, irredChar_unit]
      have hu : SimpleClasses.equiv e (SimpleClasses.classOf (𝟙_ D)) =
          SimpleClasses.classOf (𝟙_ E) := by
        rw [SimpleClasses.equiv_apply_classOf, SimpleClasses.classOf_eq_iff_nonempty_iso]
        exact ⟨(Functor.Monoidal.εIso e.functor).symm⟩
      rw [h1, Module.Basis.equiv_apply, hu, irredCharBasis_apply, irredChar_unit])
    (by
      let f := ((irredCharBasis k D).equiv (irredCharBasis k E) (SimpleClasses.equiv e)).toLinearMap
      have hf_apply (X : SimpleClasses D) :
          f (irredChar k X) = irredChar k (SimpleClasses.equiv e X) := by
        dsimp only [f]
        rw [← irredCharBasis_apply k X, LinearEquiv.coe_coe, Module.Basis.equiv_apply,
          irredCharBasis_apply]
      have hbilin : LinearMap.compr₂ (LinearMap.mul k (ClassFunctions k D)) f =
          LinearMap.compl₁₂ (LinearMap.mul k (ClassFunctions k E)) f f := by
        refine (irredCharBasis k D).ext fun S ↦ (irredCharBasis k D).ext fun T ↦ ?_
        dsimp only [LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, LinearMap.mul_apply',
          LinearEquiv.coe_coe]
        rw [irredCharBasis_apply, irredCharBasis_apply, irredChar_mul, map_sum,
          hf_apply S, hf_apply T, irredChar_mul, ← Equiv.sum_comp (SimpleClasses.equiv e)]
        refine Finset.sum_congr rfl fun U _ ↦ ?_
        rw [map_smul, hf_apply U, fusionCoeff_map_of_equivalence k e S T U]
      exact fun x y ↦ LinearMap.congr_fun (LinearMap.congr_fun hbilin x) y)

omit [e.functor.Additive] in
@[simp]
theorem cfEquivOfEquivalence_irredChar [PivotalCategory D] [PivotalCategory E]
    [Fintype (SimpleClasses D)] [Fintype (SimpleClasses E)] (S : SimpleClasses D) :
    cfEquivOfEquivalence k e (irredChar k S) = irredChar k (SimpleClasses.equiv e S) := by
  change ((irredCharBasis k D).equiv (irredCharBasis k E) (SimpleClasses.equiv e))
    (irredChar k S) = _
  rw [← irredCharBasis_apply k S, Module.Basis.equiv_apply, irredCharBasis_apply]

section EquivConjClass

variable [PivotalCategory D] [PivotalCategory E]
  [EssentiallySmall.{w₁} D] [Fintype (SimpleClasses D)]
  [IsFiniteSemisimpleCategory (Center D)] [Finite (SimpleClasses (Center D))]
  [EssentiallySmall.{w₂} E] [Fintype (SimpleClasses E)]
  [IsFiniteSemisimpleCategory (Center E)] [Finite (SimpleClasses (Center E))]

/-- Conjugacy-class index bijection `ConjClassIndex k D ≃ ConjClassIndex k E` induced by a
monoidal equivalence `e : D ≌ E` when `SplitK0` is commutative. -/
def equivConjClassIndex
    (hcommD : ∀ x y : SplitK0.{w₁} D, x * y = y * x)
    (hcommE : ∀ x y : SplitK0.{w₂} E, x * y = y * x) :
    ConjClassIndex k D ≃ ConjClassIndex k E where
  toFun j := (existsUnique_conjClassIndex_of_algHom k E hcommE
    ((classFuncChar k D hcommD j).comp (cfEquivOfEquivalence k e).symm.toAlgHom)).choose
  invFun l := (existsUnique_conjClassIndex_of_algHom k D hcommD
    ((classFuncChar k E hcommE l).comp (cfEquivOfEquivalence k e).toAlgHom)).choose
  left_inv j := by
    let l := (existsUnique_conjClassIndex_of_algHom k E hcommE
      ((classFuncChar k D hcommD j).comp (cfEquivOfEquivalence k e).symm.toAlgHom)).choose
    have hl := (existsUnique_conjClassIndex_of_algHom k E hcommE
      ((classFuncChar k D hcommD j).comp (cfEquivOfEquivalence k e).symm.toAlgHom)).choose_spec.1
    have hj' := existsUnique_conjClassIndex_of_algHom k D hcommD
      ((classFuncChar k E hcommE l).comp (cfEquivOfEquivalence k e).toAlgHom)
    have hcomp : (classFuncChar k E hcommE l).comp (cfEquivOfEquivalence k e).toAlgHom =
        classFuncChar k D hcommD j := by
      ext f
      have hf := DFunLike.congr_fun hl (cfEquivOfEquivalence k e f)
      dsimp only [AlgHom.comp_apply] at hf ⊢
      have hs : (cfEquivOfEquivalence k e).symm (cfEquivOfEquivalence k e f) = f :=
        AlgEquiv.symm_apply_apply _ _
      rw [show (cfEquivOfEquivalence k e).symm.toAlgHom ((cfEquivOfEquivalence k e) f) = f from
        hs] at hf
      exact hf.symm
    exact hj'.unique hj'.choose_spec.1 hcomp
  right_inv l := by
    let j := (existsUnique_conjClassIndex_of_algHom k D hcommD
      ((classFuncChar k E hcommE l).comp (cfEquivOfEquivalence k e).toAlgHom)).choose
    have hj := (existsUnique_conjClassIndex_of_algHom k D hcommD
      ((classFuncChar k E hcommE l).comp (cfEquivOfEquivalence k e).toAlgHom)).choose_spec.1
    have hl' := existsUnique_conjClassIndex_of_algHom k E hcommE
      ((classFuncChar k D hcommD j).comp (cfEquivOfEquivalence k e).symm.toAlgHom)
    have hcomp : (classFuncChar k D hcommD j).comp (cfEquivOfEquivalence k e).symm.toAlgHom =
        classFuncChar k E hcommE l := by
      ext f
      have hf := DFunLike.congr_fun hj ((cfEquivOfEquivalence k e).symm f)
      dsimp only [AlgHom.comp_apply] at hf ⊢
      have hs : (cfEquivOfEquivalence k e) ((cfEquivOfEquivalence k e).symm f) = f :=
        AlgEquiv.apply_symm_apply _ _
      rw [show (cfEquivOfEquivalence k e).toAlgHom ((cfEquivOfEquivalence k e).symm f) = f from
        hs] at hf
      exact hf.symm
    exact hl'.unique hl'.choose_spec.1 hcomp

omit [e.functor.Additive] in
theorem classFuncChar_equivConjClassIndex
    (hcommD : ∀ x y : SplitK0.{w₁} D, x * y = y * x)
    (hcommE : ∀ x y : SplitK0.{w₂} E, x * y = y * x)
    (j : ConjClassIndex k D) (S : SimpleClasses D) :
    classFuncChar k E hcommE (equivConjClassIndex k e hcommD hcommE j)
        (irredChar k (SimpleClasses.equiv e S)) =
      classFuncChar k D hcommD j (irredChar k S) := by
  have hl := (existsUnique_conjClassIndex_of_algHom k E hcommE
    ((classFuncChar k D hcommD j).comp
      (cfEquivOfEquivalence k e).symm.toAlgHom)).choose_spec.1
  have hf := DFunLike.congr_fun hl (irredChar k (SimpleClasses.equiv e S))
  change (classFuncChar k D hcommD j)
      ((cfEquivOfEquivalence k e).symm (irredChar k (SimpleClasses.equiv e S))) =
    classFuncChar k E hcommE (equivConjClassIndex k e hcommD hcommE j)
      (irredChar k (SimpleClasses.equiv e S)) at hf
  conv_lhs at hf => rw [← cfEquivOfEquivalence_irredChar k e S, AlgEquiv.symm_apply_apply]
  exact hf.symm

end EquivConjClass

end EquivFunctoriality

/-- Conjugacy-class bijection `equivConjClassIndex` preserves Frobenius–Perron dimensions under
canonical positive pivotal structures. -/
theorem frobeniusPerronDim_equivConjClassIndex
    {D : Type u₁} [Category.{v₁} D] [Abelian D] [Linear ℂ D] [MonoidalCategory D]
    [MonoidalPreadditive D] [MonoidalLinear ℂ D] [RigidCategory D] [PivotalCategory D]
    [IsFiniteSemisimpleCategory D] [∀ X Y : D, FiniteDimensional ℂ (X ⟶ Y)] [Simple (𝟙_ D)]
    [EssentiallySmall.{w₁} D] [Fintype (SimpleClasses D)]
    {E : Type u₂} [Category.{v₂} E] [Abelian E] [Linear ℂ E] [MonoidalCategory E]
    [MonoidalPreadditive E] [MonoidalLinear ℂ E] [RigidCategory E] [PivotalCategory E]
    [IsFiniteSemisimpleCategory E] [∀ X Y : E, FiniteDimensional ℂ (X ⟶ Y)] [Simple (𝟙_ E)]
    [EssentiallySmall.{w₂} E] [Fintype (SimpleClasses E)]
    (e : D ≌ E) [e.functor.Additive] [e.functor.Monoidal]
    [IsFiniteSemisimpleCategory (Center D)] [Finite (SimpleClasses (Center D))]
    [IsFiniteSemisimpleCategory (Center E)] [Finite (SimpleClasses (Center E))]
    (hcommD : ∀ x y : SplitK0.{w₁} D, x * y = y * x)
    (hcommE : ∀ x y : SplitK0.{w₂} E, x * y = y * x)
    (hposD : ∀ X : D, leftDim X = (frobeniusPerronDim.{w₁} ℂ X : ℂ) • 𝟙 (𝟙_ D))
    (hposE : ∀ Y : E, leftDim Y = (frobeniusPerronDim.{w₂} ℂ Y : ℂ) • 𝟙 (𝟙_ E))
    (j : ConjClassIndex ℂ D) :
    frobeniusPerronDim.{w₂} ℂ (equivConjClassIndex ℂ e hcommD hcommE j).1.repr.1 =
      frobeniusPerronDim.{w₁} ℂ j.1.repr.1 := by
  have h1 := frobeniusPerronGlobalDim_div_conjClass_eq_sum_norm_sq hcommD hposD j
  have h2 := frobeniusPerronGlobalDim_div_conjClass_eq_sum_norm_sq hcommE hposE
    (equivConjClassIndex ℂ e hcommD hcommE j)
  have hsum : ∑ T : SimpleClasses E,
        ‖classFuncChar ℂ E hcommE (equivConjClassIndex ℂ e hcommD hcommE j) (irredChar ℂ T)‖ ^ 2 =
      ∑ S : SimpleClasses D, ‖classFuncChar ℂ D hcommD j (irredChar ℂ S)‖ ^ 2 := by
    rw [← Equiv.sum_comp (SimpleClasses.equiv e)]
    exact Finset.sum_congr rfl fun S _ ↦ by
      rw [classFuncChar_equivConjClassIndex ℂ e hcommD hcommE j S]
  have hdiv : frobeniusPerronGlobalDim.{w₂} ℂ E /
        frobeniusPerronDim.{w₂} ℂ (equivConjClassIndex ℂ e hcommD hcommE j).1.repr.1 =
      frobeniusPerronGlobalDim.{w₁} ℂ D / frobeniusPerronDim.{w₁} ℂ j.1.repr.1 := by
    rw [h2, hsum, ← h1]
  rw [frobeniusPerronGlobalDim_eq_of_monoidal_equivalence ℂ e] at hdiv
  have hgd : frobeniusPerronGlobalDim.{w₂} ℂ E ≠ 0 :=
    (lt_of_lt_of_le (by norm_num) (one_le_frobeniusPerronGlobalDim ℂ)).ne'
  have hmul := congrArg (· / frobeniusPerronGlobalDim.{w₂} ℂ E) hdiv
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv,
    mul_comm (frobeniusPerronGlobalDim.{w₂} ℂ E), mul_inv_cancel_right₀ hgd,
    mul_comm (frobeniusPerronGlobalDim.{w₂} ℂ E), mul_inv_cancel_right₀ hgd] at hmul
  exact inv_injective hmul

end CategoryTheory
