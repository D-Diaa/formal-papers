module

public import PaperLib.AlgebraicGeometry.FiniteEtale.NormalGenericFiber
public import PaperLib.AlgebraicGeometry.PerverseSheaves.Alteration
public import PaperLib.FieldTheory.Galois.RestrictionIndex

import PaperLib.AlgebraicGeometry.Geometrically.ClosureReduction
import Mathlib.FieldTheory.PurelyInseparable.Tower
import TauCeti.AlgebraicGeometry.AffineScheme
import TauCeti.AlgebraicGeometry.FiniteEtale.BaseChange
import TauCeti.RingTheory.Etale.Field

/-!
# Generically Finite Morphisms and Finite-Index Pushforward on `π₁` and `π₁ᵃᵇ`

This module develops the theory of generically finite dominant morphisms between integral schemes
and establishes finite-index pushforward bounds on both the étale fundamental group `π₁` and its
topological abelianization `π₁ᵃᵇ` when the target scheme is locally Noetherian and normal:

1. **Generically finite morphisms (`AlgebraicGeometry.IsGenericallyFinite`)**:
   - Defines `AlgebraicGeometry.IsGenericallyFinite φ` for `φ : W ⟶ Y` as integrality of `W` and
     `Y`, dominance of `φ`, and finite-dimensionality of `W.functionField` over `Y.functionField`.
   - Provides `_def`/`_iff` characterizations, projections, stability under isomorphisms,
     identities, and composition, and proves that dominant finite morphisms, morphisms finite over
     a nonempty open subscheme of the target, and all alterations
     (`AlgebraicGeometry.IsAlteration.isGenericallyFinite`) are generically finite.
2. **Separable-closure Galois restriction and purely inseparable `π₁` invariance**:
   - Constructs the continuous restriction homomorphism `galSepClosureRestrictHom K L Ω` from
     `Gal(separableClosure L Ω / L)` to `Gal(separableClosure K Ω / K)` for any tower `K / L / Ω`
     with `Ω` separably closed, and proves that its image has exact index
     `Module.finrank K (separableClosure K L)` when `L / K` is finite.
   - Proves topological invariance of `π₁` along purely inseparable field extensions
     (`bijective_mapAutFiber_spec_of_isPurelyInseparable`), basepoint-independence of the image
     index (`index_range_mapAutFiber_eq_of_geometricPoints`), and the exact separable-degree index
     formula `index_range_mapAutFiber_spec_eq_finrank_separableClosure` on `Spec`.
3. **Finite-index pushforward on `π₁` and `π₁ᵃᵇ` into normal integral schemes**:
   - Combines `surjective_mapAutFiber_genericPointHom` with the exact field-level index formula to
     prove that for any generically finite morphism `φ : W ⟶ Y` into a locally Noetherian normal
     scheme `Y` and compatible geometric points `w ≫ φ = y`, the image of `mapAutFiber φ hw` in
     `π₁(Y, y)` has index dividing
     `Module.finrank Y.functionField (separableClosure Y.functionField W.functionField)`
     (and hence has finite index at most `[k(W) : k(Y)]`).
   - Reuses `TopologicalAbelianization.index_range_map_dvd` and
     `TopologicalAbelianization.finiteIndex_range_map` from
     `PaperLib.FieldTheory.Galois.RestrictionIndex` to transfer both the separable-degree
     divisibility bound and `Subgroup.FiniteIndex` to the induced pushforward on `π₁ᵃᵇ`.
4. **Witnesses**:
   - Exhibits nontrivial positive and negative witnesses for `AlgebraicGeometry.IsGenericallyFinite`
     on `Spec (.of ℚ)` and `Spec (.of (ℚ × ℚ))`.

## Main declarations

* `AlgebraicGeometry.IsGenericallyFinite`, `AlgebraicGeometry.isGenericallyFinite_def`,
  `AlgebraicGeometry.isGenericallyFinite_iff`,
  `AlgebraicGeometry.isGenericallyFinite_iff_finiteDimensional`,
  `AlgebraicGeometry.IsGenericallyFinite.isIntegral_source`,
  `AlgebraicGeometry.IsGenericallyFinite.isIntegral_target`,
  `AlgebraicGeometry.IsGenericallyFinite.isDominant`,
  `AlgebraicGeometry.IsGenericallyFinite.finiteDimensional_functionField`,
  `AlgebraicGeometry.isGenericallyFinite_of_isIso`, `AlgebraicGeometry.isGenericallyFinite_id`,
  `AlgebraicGeometry.IsGenericallyFinite.comp`,
  `AlgebraicGeometry.IsGenericallyFinite.of_isFinite_of_isDominant`,
  `AlgebraicGeometry.isGenericallyFinite_of_exists_denseOpen_isFinite`,
  `AlgebraicGeometry.IsAlteration.isGenericallyFinite`.
* `TauCeti.FiniteEtaleScheme.galSepClosureRestrictHom`,
  `TauCeti.FiniteEtaleScheme.galSepClosureRestrictHom_apply_coe`,
  `TauCeti.FiniteEtaleScheme.index_range_galSepClosureRestrictHom_eq_finrank_separableClosure`,
  `TauCeti.FiniteEtaleScheme.finiteIndex_range_galSepClosureRestrictHom`,
  `TauCeti.FiniteEtaleScheme.index_range_galSepClosureRestrictHom_le_finrank`.
* `TauCeti.FiniteEtaleScheme.bijective_mapAutFiber_spec_of_isPurelyInseparable`,
  `TauCeti.FiniteEtaleScheme.index_range_mapAutFiber_eq_of_geometricPoints`,
  `TauCeti.FiniteEtaleScheme.index_range_mapAutFiber_spec_eq_finrank_separableClosure`,
  `TauCeti.FiniteEtaleScheme.finiteIndex_range_mapAutFiber_spec`.
* In `TauCeti.FiniteEtaleScheme`:
  `index_range_mapAutFiber_dvd_finrank_separableClosure`,
  `finiteIndex_range_mapAutFiber_of_isGenericallyFinite`,
  `index_range_mapAutFiber_le_finrank`,
  `index_range_topologicalAbelianization_mapAutFiber_dvd_finrank_separableClosure`,
  `finiteIndex_range_topologicalAbelianization_mapAutFiber_of_isGenericallyFinite`.
* `AlgebraicGeometry.isGenericallyFinite_id_spec_rat`,
  `AlgebraicGeometry.not_isGenericallyFinite_id_spec_prod_rat`.
-/

public section

open CategoryTheory Limits AlgebraicGeometry Opposite PreGaloisCategory
open TauCeti.AlgebraicGeometry
open scoped TensorProduct Polynomial nonZeroDivisors

universe u

/-! ### 1. Generically Finite Morphisms of Integral Schemes -/

namespace AlgebraicGeometry

section IsGenericallyFiniteAPI

/-- A morphism `φ : W ⟶ Y` of schemes in `Scheme.{u}` is *generically finite* (and dominant) if `W`
and `Y` are integral schemes, `φ` is dominant, and the induced extension of function fields
`Y.functionField → W.functionField` is finite-dimensional. -/
@[expose] def IsGenericallyFinite {W Y : Scheme.{u}} (φ : W ⟶ Y) : Prop :=
  ∃ (_ : IsIntegral W) (_ : IsIntegral Y) (_ : IsDominant φ),
    let _ : Algebra Y.functionField W.functionField := φ.functionFieldMap.hom.toAlgebra
    FiniteDimensional Y.functionField W.functionField

/-- Definitional expansion of `AlgebraicGeometry.IsGenericallyFinite`. -/
theorem isGenericallyFinite_def {W Y : Scheme.{u}} (φ : W ⟶ Y) :
    IsGenericallyFinite φ =
      (∃ (_ : IsIntegral W) (_ : IsIntegral Y) (_ : IsDominant φ),
        let _ : Algebra Y.functionField W.functionField := φ.functionFieldMap.hom.toAlgebra
        FiniteDimensional Y.functionField W.functionField) := rfl

/-- Characterization of `AlgebraicGeometry.IsGenericallyFinite`. -/
@[grind =]
theorem isGenericallyFinite_iff {W Y : Scheme.{u}} (φ : W ⟶ Y) :
    IsGenericallyFinite φ ↔
      ∃ (_ : IsIntegral W) (_ : IsIntegral Y) (_ : IsDominant φ),
        let _ : Algebra Y.functionField W.functionField := φ.functionFieldMap.hom.toAlgebra
        FiniteDimensional Y.functionField W.functionField := Iff.rfl

/-- Characterization of `IsGenericallyFinite` when `W`, `Y` are already integral and `φ` is
dominant. -/
theorem isGenericallyFinite_iff_finiteDimensional {W Y : Scheme.{u}} [IsIntegral W] [IsIntegral Y]
    (φ : W ⟶ Y) [IsDominant φ] :
    IsGenericallyFinite φ ↔
      (let _ : Algebra Y.functionField W.functionField := φ.functionFieldMap.hom.toAlgebra
      FiniteDimensional Y.functionField W.functionField) :=
  ⟨fun ⟨_, _, _, h⟩ ↦ h, fun h ↦ ⟨inferInstance, inferInstance, inferInstance, h⟩⟩

/-- The source of a generically finite morphism is integral. -/
theorem IsGenericallyFinite.isIntegral_source {W Y : Scheme.{u}} {φ : W ⟶ Y}
    (hφ : IsGenericallyFinite φ) : IsIntegral W :=
  let ⟨hW, _, _, _⟩ := hφ; hW

/-- The target of a generically finite morphism is integral. -/
theorem IsGenericallyFinite.isIntegral_target {W Y : Scheme.{u}} {φ : W ⟶ Y}
    (hφ : IsGenericallyFinite φ) : IsIntegral Y :=
  let ⟨_, hY, _, _⟩ := hφ; hY

/-- Every generically finite morphism is dominant. -/
theorem IsGenericallyFinite.isDominant {W Y : Scheme.{u}} {φ : W ⟶ Y}
    (hφ : IsGenericallyFinite φ) : IsDominant φ :=
  let ⟨_, _, hd, _⟩ := hφ; hd

/-- Function-field finiteness projection of `IsGenericallyFinite`. -/
theorem IsGenericallyFinite.finiteDimensional_functionField {W Y : Scheme.{u}} {φ : W ⟶ Y}
    (hφ : IsGenericallyFinite φ) :
    have := hφ.isIntegral_source; have := hφ.isIntegral_target; have := hφ.isDominant
    let _ : Algebra Y.functionField W.functionField := φ.functionFieldMap.hom.toAlgebra
    FiniteDimensional Y.functionField W.functionField :=
  let ⟨_, _, _, hfd⟩ := hφ; hfd

/-- Every isomorphism onto an integral scheme is generically finite. -/
theorem isGenericallyFinite_of_isIso {W Y : Scheme.{u}} (φ : W ⟶ Y) [IsIntegral Y] [IsIso φ] :
    IsGenericallyFinite φ := by
  have : IsIntegral W := IsIntegral.of_isIso (inv φ)
  have hsurj : Function.Surjective φ := fun y ↦
    ⟨inv φ y, by rw [← Scheme.Hom.comp_apply, IsIso.inv_hom_id]; rfl⟩
  have : IsDominant φ := ⟨by rw [DenseRange, Set.range_eq_univ.mpr hsurj]; exact dense_univ⟩
  refine ⟨inferInstance, inferInstance, inferInstance, ?_⟩
  let _ : Algebra Y.functionField W.functionField := φ.functionFieldMap.hom.toAlgebra
  have hsurj_inv : Function.Surjective (inv φ) := fun w ↦
    ⟨φ w, by rw [← Scheme.Hom.comp_apply, IsIso.hom_inv_id]; rfl⟩
  have : IsDominant (inv φ) :=
    ⟨by rw [DenseRange, Set.range_eq_univ.mpr hsurj_inv]; exact dense_univ⟩
  have hcongr {g₁ g₂ : W ⟶ W} [IsDominant g₁] [IsDominant g₂] (h : g₁ = g₂) :
      g₁.functionFieldMap = g₂.functionFieldMap := by subst h; rfl
  have hcomp' : (inv φ).functionFieldMap ≫ φ.functionFieldMap = 𝟙 W.functionField :=
    (Scheme.Hom.functionFieldMap_comp φ (inv φ)).symm.trans
      ((hcongr (IsIso.hom_inv_id φ)).trans Scheme.Hom.functionFieldMap_id)
  exact Module.Finite.of_surjective (Algebra.linearMap Y.functionField W.functionField) fun z ↦
    ⟨(inv φ).functionFieldMap z, ConcreteCategory.congr_hom hcomp' z⟩

/-- The identity morphism on any integral scheme is generically finite. -/
@[simp]
theorem isGenericallyFinite_id (X : Scheme.{u}) [IsIntegral X] : IsGenericallyFinite (𝟙 X) :=
  isGenericallyFinite_of_isIso (𝟙 X)

/-- Generically finite morphisms are stable under composition. -/
theorem IsGenericallyFinite.comp {W Y Z : Scheme.{u}} {φ : W ⟶ Y} {ψ : Y ⟶ Z}
    (hφ : IsGenericallyFinite φ) (hψ : IsGenericallyFinite ψ) :
    IsGenericallyFinite (φ ≫ ψ) := by
  have := hφ.isIntegral_source; have := hφ.isIntegral_target; have := hψ.isIntegral_target
  have := hφ.isDominant; have := hψ.isDominant
  refine ⟨inferInstance, inferInstance, inferInstance, ?_⟩
  let _ : Algebra Y.functionField W.functionField := φ.functionFieldMap.hom.toAlgebra
  let _ : Algebra Z.functionField Y.functionField := ψ.functionFieldMap.hom.toAlgebra
  let _ : Algebra Z.functionField W.functionField := (φ ≫ ψ).functionFieldMap.hom.toAlgebra
  have : IsScalarTower Z.functionField Y.functionField W.functionField :=
    .of_algebraMap_eq fun z ↦ by
      change (φ ≫ ψ).functionFieldMap z = φ.functionFieldMap (ψ.functionFieldMap z)
      rw [Scheme.Hom.functionFieldMap_comp]; rfl
  have := hφ.finiteDimensional_functionField; have := hψ.finiteDimensional_functionField
  exact Module.Finite.trans Y.functionField W.functionField

/-- Any dominant finite morphism between integral schemes is generically finite. -/
theorem IsGenericallyFinite.of_isFinite_of_isDominant {W Y : Scheme.{u}} [IsIntegral W]
    [IsIntegral Y] (φ : W ⟶ Y) [IsFinite φ] [IsDominant φ] :
    IsGenericallyFinite φ := by
  refine ⟨inferInstance, inferInstance, inferInstance, ?_⟩
  obtain ⟨_, ⟨U, hU, rfl⟩, hηU, -⟩ :=
    Y.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (genericPoint Y)) isOpen_univ
  have hU' : IsAffineOpen U := hU
  have : Nonempty U := ⟨⟨_, hηU⟩⟩
  let V : W.Opens := φ ⁻¹ᵁ U
  have hV : IsAffineOpen V := hU'.preimage φ
  let _ : Algebra Γ(Y, U) Γ(W, V) := (φ.app U).hom.toAlgebra
  let _ : Algebra Y.functionField W.functionField := φ.functionFieldMap.hom.toAlgebra
  let _ : Algebra Γ(Y, U) W.functionField :=
    (Y.germToFunctionField U ≫ φ.functionFieldMap).hom.toAlgebra
  have : IsScalarTower Γ(Y, U) Y.functionField W.functionField := .of_algebraMap_eq' rfl
  have hfin : Module.Finite Γ(Y, U) Γ(W, V) := RingHom.finite_algebraMap.mp (φ.finite_app U hU')
  have : IsDomain Γ(Y, U) :=
    (affine_isIntegral_iff Γ(Y, U)).mp (isIntegral_of_isOpenImmersion hU'.fromSpec)
  have : IsDomain Γ(W, V) :=
    (affine_isIntegral_iff Γ(W, V)).mp (isIntegral_of_isOpenImmersion hV.fromSpec)
  have : IsFractionRing Γ(Y, U) Y.functionField :=
    functionField_isFractionRing_of_isAffineOpen Y U hU'
  have : IsFractionRing Γ(W, V) W.functionField :=
    functionField_isFractionRing_of_isAffineOpen W V hV
  have hcomp := φ.germToFunctionField_functionFieldMap U
  let bMap : Γ(W, V) →ₐ[Γ(Y, U)] W.functionField :=
    { toRingHom := algebraMap Γ(W, V) W.functionField
      commutes' := fun r ↦ (ConcreteCategory.congr_hom hcomp r).symm }
  obtain ⟨s, hs⟩ := hfin.fg_top
  let E : IntermediateField Y.functionField W.functionField :=
    IntermediateField.adjoin Y.functionField (bMap '' (s : Set Γ(W, V)))
  have : FiniteDimensional Y.functionField E := by
    refine IntermediateField.finiteDimensional_adjoin fun z hz ↦ ?_
    obtain ⟨w, -, rfl⟩ := hz
    obtain ⟨P, hPmon, hP⟩ := Algebra.IsIntegral.isIntegral (R := Γ(Y, U)) w
    refine ⟨P.map (algebraMap Γ(Y, U) Y.functionField), hPmon.map _, ?_⟩
    rw [Polynomial.eval₂_map]
    have hcomm_alg : (algebraMap Y.functionField W.functionField).comp
        (algebraMap Γ(Y, U) Y.functionField) = bMap.toRingHom.comp (algebraMap Γ(Y, U) Γ(W, V)) :=
      RingHom.ext fun r ↦ ConcreteCategory.congr_hom hcomp r
    rw [hcomm_alg]
    change Polynomial.eval₂ (bMap.toRingHom.comp (algebraMap Γ(Y, U) Γ(W, V)))
      (bMap.toRingHom w) P = 0
    rw [← Polynomial.hom_eval₂, hP, map_zero]
  have hB_le (w : Γ(W, V)) : bMap w ∈ E := by
    have hw : w ∈ Submodule.span Γ(Y, U) (s : Set Γ(W, V)) := by rw [hs]; trivial
    refine Submodule.span_induction (fun x hx ↦ IntermediateField.subset_adjoin _ _ ⟨x, hx, rfl⟩)
      (by rw [map_zero]; exact E.zero_mem)
      (fun x y _ _ hx hy ↦ by rw [map_add]; exact E.add_mem hx hy)
      (fun r x _ hx ↦ ?_) hw
    rw [Algebra.smul_def, map_mul, bMap.commutes,
      IsScalarTower.algebraMap_apply Γ(Y, U) Y.functionField W.functionField r]
    exact E.mul_mem (E.algebraMap_mem _) hx
  have htop : E = ⊤ := top_unique fun z _ ↦ by
    obtain ⟨a, ⟨b, hb⟩, rfl⟩ := IsLocalization.exists_mk'_eq (nonZeroDivisors Γ(W, V)) z
    have hb_ne : bMap b ≠ 0 :=
      map_ne_zero_of_mem_nonZeroDivisors bMap (IsFractionRing.injective Γ(W, V) W.functionField) hb
    have hmk : IsLocalization.mk' W.functionField a ⟨b, hb⟩ = bMap a * (bMap b)⁻¹ := by
      rw [eq_mul_inv_iff_mul_eq₀ hb_ne]
      exact IsLocalization.mk'_spec W.functionField a ⟨b, hb⟩
    rw [hmk]; exact E.mul_mem (hB_le a) (E.inv_mem (hB_le b))
  exact Module.Finite.equiv
    ((IntermediateField.equivOfEq htop).trans IntermediateField.topEquiv).toLinearEquiv

private theorem isGenericallyFinite_of_isOpenImmersion {U Y : Scheme.{u}} [Nonempty U]
    [IsIntegral Y] (j : U ⟶ Y) [IsOpenImmersion j] : IsGenericallyFinite j := by
  have : IsIntegral U := isIntegral_of_isOpenImmersion j
  have : IsDominant j := isDominant_iff_genericPoint_eq.mpr (genericPoint_eq_of_isOpenImmersion j)
  refine ⟨inferInstance, inferInstance, inferInstance, ?_⟩
  let _ : Algebra Y.functionField U.functionField := j.functionFieldMap.hom.toAlgebra
  obtain ⟨_, ⟨A, hA, rfl⟩, hηA, -⟩ :=
    U.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (genericPoint U)) isOpen_univ
  have hA' : IsAffineOpen A := hA
  have : Nonempty A := ⟨⟨_, hηA⟩⟩
  let B : Y.Opens := j ''ᵁ A
  have hB : IsAffineOpen B := hA'.image_of_isOpenImmersion j
  have : Nonempty B := ⟨⟨j (genericPoint U), ⟨genericPoint U, hηA, rfl⟩⟩⟩
  have : IsDomain Γ(U, A) :=
    (affine_isIntegral_iff Γ(U, A)).mp (isIntegral_of_isOpenImmersion hA'.fromSpec)
  have : IsDomain Γ(Y, B) :=
    (affine_isIntegral_iff Γ(Y, B)).mp (isIntegral_of_isOpenImmersion hB.fromSpec)
  have : IsFractionRing Γ(U, A) U.functionField :=
    functionField_isFractionRing_of_isAffineOpen U A hA'
  have : IsFractionRing Γ(Y, B) Y.functionField :=
    functionField_isFractionRing_of_isAffineOpen Y B hB
  have hpre : j ⁻¹ᵁ B = A := TopologicalSpace.Opens.ext
    (Set.preimage_image_eq _ j.isOpenEmbedding.injective)
  have : IsIso (j.app B) := inferInstanceAs (IsIso (j.app (j ''ᵁ A)))
  have hsurjB : Function.Surjective (j.appLE B A hpre.ge) := by
    rw [Scheme.Hom.appLE]
    have : IsIso (U.presheaf.map (homOfLE hpre.ge).op) := by
      rw [show homOfLE hpre.ge = eqToHom hpre.symm from Subsingleton.elim _ _]; infer_instance
    exact (ConcreteCategory.bijective_of_isIso (j.app B ≫ U.presheaf.map (homOfLE hpre.ge).op)).2
  have hcomm_j : j.appLE B A hpre.ge ≫ U.germToFunctionField A =
      Y.germToFunctionField B ≫ j.functionFieldMap := by
    rw [Scheme.Hom.appLE, Category.assoc,
      show U.presheaf.map (homOfLE hpre.ge).op ≫ U.germToFunctionField A =
        U.germToFunctionField (j ⁻¹ᵁ B) from U.presheaf.germ_res (homOfLE hpre.ge) _ hηA,
      j.germToFunctionField_functionFieldMap B]
  refine Module.Finite.of_surjective (Algebra.linearMap Y.functionField U.functionField) fun z ↦ ?_
  obtain ⟨r, ⟨s, hs⟩, rfl⟩ := IsLocalization.exists_mk'_eq (nonZeroDivisors Γ(U, A)) z
  obtain ⟨r', hr'⟩ := hsurjB r; obtain ⟨s', hs'⟩ := hsurjB s
  have hs'_nzd : s' ∈ nonZeroDivisors Γ(Y, B) :=
    mem_nonZeroDivisors_of_ne_zero fun h0 ↦ nonZeroDivisors.ne_zero hs (by rw [← hs', h0, map_zero])
  refine ⟨IsLocalization.mk' Y.functionField r' ⟨s', hs'_nzd⟩, ?_⟩
  have hmap_r : j.functionFieldMap (algebraMap Γ(Y, B) Y.functionField r') =
      algebraMap Γ(U, A) U.functionField r := by
    rw [← hr']; exact (ConcreteCategory.congr_hom hcomm_j r').symm
  have hmap_s : j.functionFieldMap (algebraMap Γ(Y, B) Y.functionField s') =
      algebraMap Γ(U, A) U.functionField s := by
    rw [← hs']; exact (ConcreteCategory.congr_hom hcomm_j s').symm
  apply mul_right_cancel₀ (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hs)
  calc algebraMap Y.functionField U.functionField
          (IsLocalization.mk' Y.functionField r' ⟨s', hs'_nzd⟩) *
          algebraMap Γ(U, A) U.functionField s
      = j.functionFieldMap (IsLocalization.mk' Y.functionField r' ⟨s', hs'_nzd⟩ *
          algebraMap Γ(Y, B) Y.functionField s') := by rw [map_mul, hmap_s]; rfl
    _ = algebraMap Γ(U, A) U.functionField r := by rw [IsLocalization.mk'_spec, hmap_r]
    _ = IsLocalization.mk' U.functionField r ⟨s, hs⟩ *
          algebraMap Γ(U, A) U.functionField s := (IsLocalization.mk'_spec _ r ⟨s, hs⟩).symm

/-- Any dominant morphism between integral schemes that becomes finite after pullback to a nonempty
open subscheme of the target is generically finite. -/
theorem isGenericallyFinite_of_exists_denseOpen_isFinite {W Y : Scheme.{u}} [IsIntegral W]
    [IsIntegral Y] (φ : W ⟶ Y) [IsDominant φ] (U : Scheme.{u}) (j : U ⟶ Y) [Nonempty U]
    [IsOpenImmersion j] [IsFinite (pullback.snd φ j)] :
    IsGenericallyFinite φ := by
  have : IsIntegral U := isIntegral_of_isOpenImmersion j
  have hη : φ (genericPoint W) = j (genericPoint U) := by
    rw [φ.genericPoint_eq_of_isDominant, genericPoint_eq_of_isOpenImmersion j]
  obtain ⟨z, -, -⟩ := Scheme.Pullback.exists_preimage_pullback (genericPoint W) (genericPoint U) hη
  have : Nonempty ↥(pullback φ j) := ⟨z⟩
  have : IsIntegral (pullback φ j) := isIntegral_of_isOpenImmersion (pullback.fst φ j)
  have : IsDominant (pullback.fst φ j) :=
    isDominant_iff_genericPoint_eq.mpr (genericPoint_eq_of_isOpenImmersion (pullback.fst φ j))
  have : IsDominant (pullback.snd φ j) := by
    rw [isDominant_iff_genericPoint_eq]
    apply j.isOpenEmbedding.injective
    rw [← Scheme.Hom.comp_apply, ← pullback.condition, Scheme.Hom.comp_apply,
      genericPoint_eq_of_isOpenImmersion (pullback.fst φ j),
      φ.genericPoint_eq_of_isDominant, genericPoint_eq_of_isOpenImmersion j]
  have hcomp_gf : IsGenericallyFinite (pullback.fst φ j ≫ φ) := by
    rw [pullback.condition]
    exact (IsGenericallyFinite.of_isFinite_of_isDominant (pullback.snd φ j)).comp
      (isGenericallyFinite_of_isOpenImmersion j)
  refine ⟨inferInstance, inferInstance, inferInstance, ?_⟩
  let _ : Algebra Y.functionField W.functionField := φ.functionFieldMap.hom.toAlgebra
  let _ : Algebra Y.functionField (pullback φ j).functionField :=
    (pullback.fst φ j ≫ φ).functionFieldMap.hom.toAlgebra
  have := hcomp_gf.finiteDimensional_functionField
  let ιW : W.functionField →ₐ[Y.functionField] (pullback φ j).functionField :=
    { toRingHom := (pullback.fst φ j).functionFieldMap.hom
      commutes' := fun y ↦ by
        change (pullback.fst φ j).functionFieldMap (φ.functionFieldMap y) =
          (pullback.fst φ j ≫ φ).functionFieldMap y
        rw [Scheme.Hom.functionFieldMap_comp]; rfl }
  exact FiniteDimensional.of_injective ιW.toLinearMap ιW.injective

/-- Every alteration `f : X₁ ⟶ X` (`AlgebraicGeometry.IsAlteration`) is a generically finite
dominant morphism. -/
theorem IsAlteration.isGenericallyFinite {X₁ X : Scheme.{u}} {f : X₁ ⟶ X} (hf : IsAlteration f) :
    IsGenericallyFinite f := by
  have := hf.isIntegral_source; have := hf.isIntegral_target
  have : IsDominant f := ⟨hf.dominant⟩
  obtain ⟨U, j, _, _, _, _⟩ := hf.exists_denseOpen_isFinite
  exact isGenericallyFinite_of_exists_denseOpen_isFinite f U j

end IsGenericallyFiniteAPI

end AlgebraicGeometry

/-! ### 2. Separable-Closure Restriction Index and Purely Inseparable `π₁` Invariance -/

namespace TauCeti.FiniteEtaleScheme

section GaloisCokernel

private noncomputable def tensorEquivOfPurelyInseparableOfSeparable (F E M : Type u) [Field F]
    [Field E] [Field M] [Algebra F E] [IsPurelyInseparable F E] [Algebra E M] [Algebra F M]
    [IsScalarTower F E M] [Algebra.IsSeparable E M] :
    E ⊗[F] separableClosure F M ≃ₐ[E] M := by
  let S := separableClosure F M
  have : Algebra.IsSeparable F S := separableClosure.isSeparable F M
  have : IsDomain (S ⊗[F] E) := (S.linearDisjoint_of_isPurelyInseparable_of_isSeparable E).isDomain
  have hSF : IsField (S ⊗[F] E) :=
    Algebra.TensorProduct.isField_of_isAlgebraic F S E (.inl inferInstance)
  let _ : Field (E ⊗[F] S) :=
    ((Algebra.TensorProduct.comm F S E).symm.toMulEquiv.isField hSF).toField
  let ψ : E ⊗[F] S →ₐ[E] M :=
    Algebra.TensorProduct.productLeftAlgHom (IsScalarTower.toAlgHom E E M) S.val
  refine AlgEquiv.ofBijective ψ ⟨ψ.injective, ?_⟩
  let N : IntermediateField E M := ψ.fieldRange
  suffices hN : N = ⊤ from fun z ↦
    let ⟨w, hw⟩ := hN.ge (IntermediateField.mem_top (x := z)); ⟨w, hw⟩
  let N_F : IntermediateField F M := N.restrictScalars F
  have hS_le : S ≤ N_F := fun x hx ↦
    ⟨1 ⊗ₜ[F] (⟨x, hx⟩ : S), by change ψ (1 ⊗ₜ[F] (⟨x, hx⟩ : S)) = x; simp [ψ]⟩
  have : Algebra.IsAlgebraic F M := Algebra.IsAlgebraic.trans F E M
  have hinsep_NF : IsPurelyInseparable N_F M := (separableClosure_le_iff F M N_F).mp hS_le
  have : Algebra.IsAlgebraic N M := Algebra.IsAlgebraic.tower_top (K := E) N
  have : IsPurelyInseparable N M :=
    ⟨inferInstance, fun x hx ↦ by
      have hx' : IsSeparable N_F x := by
        rwa [IsSeparable, show minpoly N_F x = minpoly N x from rfl]
      obtain ⟨r, hr⟩ := IsPurelyInseparable.inseparable N_F x hx'
      exact ⟨⟨r.1, r.2⟩, hr⟩⟩
  have : Algebra.IsSeparable N M := Algebra.isSeparable_tower_top_of_isSeparable E N M
  have hbij := IsPurelyInseparable.bijective_algebraMap_of_isSeparable N M
  refine top_unique fun z _ ↦ ?_
  obtain ⟨n, rfl⟩ := hbij.2 z; exact n.2

private theorem tensorEquivOfPurelyInseparableOfSeparable_tmul (F E M : Type u) [Field F] [Field E]
    [Field M] [Algebra F E] [Algebra E M] [Algebra F M] [IsScalarTower F E M]
    [IsPurelyInseparable F E] [Algebra.IsSeparable E M] (e : E) (s : separableClosure F M) :
    tensorEquivOfPurelyInseparableOfSeparable F E M (e ⊗ₜ[F] s) = algebraMap E M e * s.1 := by
  change Algebra.TensorProduct.productLeftAlgHom
    (IsScalarTower.toAlgHom E E M) (separableClosure F M).val (e ⊗ₜ[F] s) = _
  simp

private theorem isGalois_separableClosure_of_isSepClosed (K Ω : Type u) [Field K] [Field Ω]
    [IsSepClosed Ω] [Algebra K Ω] : IsGalois K (separableClosure K Ω) := by
  have : IsSepClosed (separableClosure K Ω) := IsSepClosure.sep_closed (k := K)
  have : Algebra.IsSeparable K (separableClosure K Ω) := separableClosure.isSeparable K Ω
  exact
    { to_isSeparable := inferInstance
      to_normal :=
        { toIsAlgebraic := Algebra.IsSeparable.isAlgebraic K (separableClosure K Ω)
          splits' := fun x ↦
            IsSepClosed.splits_codomain (minpoly K x) (Algebra.IsSeparable.isSeparable K x) } }

private noncomputable def sepClosureIncAlgHom (K L Ω : Type u) [Field K] [Field L] [Field Ω]
    [Algebra K L] [Algebra L Ω] [Algebra K Ω] [IsScalarTower K L Ω] :
    separableClosure K Ω →ₐ[K] (separableClosure L Ω).restrictScalars K where
  toFun x := ⟨x.1, mem_separableClosure_iff.mpr ((mem_separableClosure_iff.mp x.2).tower_top L)⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

private noncomputable def liftGalSepClosureToBase (K L Ω : Type u) [Field K] [Field L] [Field Ω]
    [Algebra K L] [Algebra L Ω] [Algebra K Ω] [IsScalarTower K L Ω]
    (σ : Gal(separableClosure L Ω/L)) :
    (separableClosure L Ω).restrictScalars K ≃ₐ[K] (separableClosure L Ω).restrictScalars K where
  __ := σ.toRingEquiv
  commutes' r := by
    have hr : (algebraMap K ((separableClosure L Ω).restrictScalars K) r : separableClosure L Ω) =
        algebraMap L (separableClosure L Ω) (algebraMap K L r) :=
      Subtype.ext (IsScalarTower.algebraMap_apply K L Ω r)
    exact hr.symm ▸ σ.commutes (algebraMap K L r)

/-- In any tower of fields `K / L / Ω` with `Ω` separably closed, the canonical restriction
homomorphism `Gal(separableClosure L Ω / L) →ₜ* Gal(separableClosure K Ω / K)` is continuous. -/
noncomputable def galSepClosureRestrictHom (K L Ω : Type u) [Field K] [Field L] [Field Ω]
    [IsSepClosed Ω] [Algebra K L] [Algebra L Ω] [Algebra K Ω] [IsScalarTower K L Ω] :
    Gal(separableClosure L Ω/L) →ₜ* Gal(separableClosure K Ω/K) := by
  let Ksep := separableClosure K Ω
  let LsepK : Type u := (separableClosure L Ω).restrictScalars K
  let inc : Ksep →ₐ[K] LsepK := sepClosureIncAlgHom K L Ω
  let E : IntermediateField K LsepK := inc.fieldRange
  let eKsep : Ksep ≃ₐ[K] E := AlgEquiv.ofInjectiveField inc
  have : IsGalois K Ksep := isGalois_separableClosure_of_isSepClosed K Ω
  have : Normal K Ksep := IsGalois.to_normal
  have : Normal K E := Normal.of_algEquiv eKsep
  let toGal : Gal(separableClosure L Ω/L) →* Gal(Ksep/K) :=
    { toFun := fun σ ↦
        eKsep.trans
          ((AlgEquiv.restrictNormalHom E (liftGalSepClosureToBase K L Ω σ)).trans eKsep.symm)
      map_one' := by
        ext x
        have h1 : liftGalSepClosureToBase K L Ω 1 = 1 := by ext; rfl
        simp [h1]
      map_mul' := fun σ τ ↦ by
        ext x
        have hm : liftGalSepClosureToBase K L Ω (σ * τ) =
            liftGalSepClosureToBase K L Ω σ * liftGalSepClosureToBase K L Ω τ := by ext; rfl
        have hmul := map_mul (AlgEquiv.restrictNormalHom E)
          (liftGalSepClosureToBase K L Ω σ) (liftGalSepClosureToBase K L Ω τ)
        simp only [hm, AlgEquiv.trans_apply, AlgEquiv.mul_apply]
        rw [hmul, AlgEquiv.mul_apply, eKsep.apply_symm_apply] }
  refine ⟨toGal, continuous_of_continuousAt_one toGal ?_⟩
  rw [ContinuousAt, map_one, Filter.tendsto_def]
  intro s hs
  rw [krullTopology_mem_nhds_one_iff] at hs ⊢
  obtain ⟨M, hMfin, hMs⟩ := hs
  obtain ⟨b, hb⟩ := hMfin.fg_top
  let toLsep : M → separableClosure L Ω := fun y ↦ inc y.1
  let ML : IntermediateField L (separableClosure L Ω) :=
    IntermediateField.adjoin L (toLsep '' (b : Set M))
  have hMLfin : FiniteDimensional L ML :=
    IntermediateField.finiteDimensional_adjoin fun z _ ↦ Algebra.IsIntegral.isIntegral z
  refine ⟨ML, hMLfin, fun σ hσ ↦ hMs fun y ↦ ?_⟩
  have hinc_mem : toLsep y ∈ ML := by
    have hy' : y ∈ Submodule.span K (b : Set M) := by rw [hb]; trivial
    refine Submodule.span_induction (p := fun y _ ↦ toLsep y ∈ ML)
      (fun z hz ↦ IntermediateField.subset_adjoin L _ ⟨z, hz, rfl⟩)
      (by change (0 : separableClosure L Ω) ∈ ML; exact zero_mem _)
      (fun z₁ z₂ _ _ h₁ h₂ ↦ add_mem h₁ h₂)
      (fun r z _ hz ↦ ?_) hy'
    have hsmul : toLsep (r • z) =
        algebraMap L (separableClosure L Ω) (algebraMap K L r) * toLsep z :=
      Subtype.ext (by
        have h1 : ((r • z).1 : Ω) = algebraMap K Ω r * (z.1 : Ω) := Algebra.smul_def r (z.1 : Ω)
        change ((r • z).1 : Ω) = algebraMap L Ω (algebraMap K L r) * (z.1 : Ω)
        rw [h1, IsScalarTower.algebraMap_apply K L Ω r])
    rw [hsmul]
    exact mul_mem (IntermediateField.algebraMap_mem _ _) hz
  change toGal σ y.1 = y.1
  apply Subtype.ext
  have hcomm := AlgEquiv.restrictNormal_commutes (liftGalSepClosureToBase K L Ω σ) E (eKsep y.1)
  have he : ((toGal σ) y.1 : Ω) =
      (((AlgEquiv.restrictNormalHom E
        (liftGalSepClosureToBase K L Ω σ) (eKsep y.1)).1 : LsepK) : Ω) := by
    have hsymm := eKsep.apply_symm_apply
      (AlgEquiv.restrictNormalHom E (liftGalSepClosureToBase K L Ω σ) (eKsep y.1))
    exact congrArg (fun z : E ↦ ((z.1 : LsepK) : Ω)) hsymm
  have hcomm' : (((AlgEquiv.restrictNormalHom E
      (liftGalSepClosureToBase K L Ω σ) (eKsep y.1)).1 : LsepK) : Ω) = (σ (toLsep y) : Ω) :=
    congrArg (fun z : LsepK ↦ (z : Ω)) hcomm
  have hfix : (σ (toLsep y) : Ω) = (y.1 : Ω) :=
    congrArg Subtype.val (hσ ⟨toLsep y, hinc_mem⟩)
  exact he.trans (hcomm'.trans hfix)

/-- Pointwise evaluation of `galSepClosureRestrictHom`: on `x ∈ separableClosure K Ω`, it applies
`σ ∈ Gal(separableClosure L Ω / L)` to `x` inside `Ω`. -/
@[simp]
theorem galSepClosureRestrictHom_apply_coe (K L Ω : Type u) [Field K] [Field L] [Field Ω]
    [IsSepClosed Ω] [Algebra K L] [Algebra L Ω] [Algebra K Ω] [IsScalarTower K L Ω]
    (σ : Gal(separableClosure L Ω/L)) (x : separableClosure K Ω) :
    ((galSepClosureRestrictHom K L Ω σ) x : Ω) =
      (σ ⟨x.1, mem_separableClosure_iff.mpr ((mem_separableClosure_iff.mp x.2).tower_top L)⟩ :
        Ω) := by
  let Ksep := separableClosure K Ω
  let LsepK : Type u := (separableClosure L Ω).restrictScalars K
  let inc : Ksep →ₐ[K] LsepK := sepClosureIncAlgHom K L Ω
  let E : IntermediateField K LsepK := inc.fieldRange
  let eKsep : Ksep ≃ₐ[K] E := AlgEquiv.ofInjectiveField inc
  have : IsGalois K Ksep := isGalois_separableClosure_of_isSepClosed K Ω
  have : Normal K Ksep := IsGalois.to_normal
  have : Normal K E := Normal.of_algEquiv eKsep
  have hcomm := AlgEquiv.restrictNormal_commutes (liftGalSepClosureToBase K L Ω σ) E (eKsep x)
  have he : ((eKsep.symm
      (AlgEquiv.restrictNormalHom E (liftGalSepClosureToBase K L Ω σ) (eKsep x))) : Ω) =
      (((AlgEquiv.restrictNormalHom E
        (liftGalSepClosureToBase K L Ω σ) (eKsep x)).1 : LsepK) : Ω) :=
    congrArg (fun z : E ↦ ((z.1 : LsepK) : Ω))
      (eKsep.apply_symm_apply
        (AlgEquiv.restrictNormalHom E (liftGalSepClosureToBase K L Ω σ) (eKsep x)))
  exact he.trans (congrArg (fun z : LsepK ↦ (z : Ω)) hcomm)

/-- **Galois cokernel finiteness**: for any finite field extension `L / K` inside a separably closed
field `Ω`, the image of `galSepClosureRestrictHom K L Ω` has index equal to
`Module.finrank K (separableClosure K L)`. -/
theorem index_range_galSepClosureRestrictHom_eq_finrank_separableClosure (K L Ω : Type u)
    [Field K] [Field L] [Field Ω] [IsSepClosed Ω] [Algebra K L] [FiniteDimensional K L]
    [Algebra L Ω] [Algebra K Ω] [IsScalarTower K L Ω] :
    (galSepClosureRestrictHom K L Ω).toMonoidHom.range.index =
      Module.finrank K (separableClosure K L) := by
  let Ksep := separableClosure K Ω
  let Lsep := separableClosure L Ω
  let F := separableClosure K L
  have : IsGalois K Ksep := isGalois_separableClosure_of_isSepClosed K Ω
  have : Algebra.IsSeparable K F := separableClosure.isSeparable K L
  have : IsPurelyInseparable F L := separableClosure.isPurelyInseparable K L
  let ιF : F →ₐ[K] Ksep :=
    { toFun := fun x ↦ ⟨algebraMap L Ω x.1, by
        rw [mem_separableClosure_iff,
          show algebraMap L Ω x.1 = (IsScalarTower.toAlgHom K L Ω) x.1 from rfl, IsSeparable,
          minpoly.algHom_eq (IsScalarTower.toAlgHom K L Ω) (RingHom.injective _)]
        exact mem_separableClosure_iff.mp x.2⟩
      map_one' := Subtype.ext (map_one _), map_mul' := fun _ _ ↦ Subtype.ext (map_mul _ _ _)
      map_zero' := Subtype.ext (map_zero _), map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
      commutes' := fun r ↦ Subtype.ext ((IsScalarTower.algebraMap_apply K L Ω r).symm) }
  let F' : IntermediateField K Ksep := ιF.fieldRange
  have hrange : (galSepClosureRestrictHom K L Ω).toMonoidHom.range = F'.fixingSubgroup := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨σ, rfl⟩ ⟨_, ⟨y, rfl⟩⟩
      apply Subtype.ext
      change ((galSepClosureRestrictHom K L Ω σ) (ιF y) : Ω) = (ιF y : Ω)
      rw [galSepClosureRestrictHom_apply_coe]
      exact congrArg Subtype.val (σ.commutes y.1)
    · intro τ hτ
      let _ : Algebra F Ω :=
        { ((algebraMap L Ω).comp (algebraMap F L)).toAlgebra with
          smul := (· • ·)
          smul_def' := fun a x ↦ Algebra.smul_def a.1 x }
      let _ : Algebra F Lsep :=
        { ((algebraMap L Lsep).comp (algebraMap F L)).toAlgebra with
          smul := (· • ·)
          smul_def' := fun a x ↦ Algebra.smul_def a.1 x }
      have : IsScalarTower K F Ω :=
        IsScalarTower.of_algebraMap_eq (R := K) (S := F) (A := Ω) fun r ↦ by
          change algebraMap K Ω r = algebraMap L Ω (algebraMap F L (algebraMap K F r))
          rw [← IsScalarTower.algebraMap_apply K F L r, ← IsScalarTower.algebraMap_apply K L Ω r]
      have : IsScalarTower F L Lsep := ⟨fun a b x ↦ mul_smul a.1 b x⟩
      have : IsScalarTower F Lsep Ω :=
        IsScalarTower.of_algebraMap_eq (R := F) (S := Lsep) (A := Ω) fun _ ↦ rfl
      let EL : IntermediateField F Lsep := separableClosure F Lsep
      have hEL_eq_Ksep (z : Lsep) : z ∈ EL ↔ z.1 ∈ Ksep := by
        rw [mem_separableClosure_iff, mem_separableClosure_iff]
        refine ⟨fun hz ↦ ?_, fun hzK ↦ ?_⟩
        · have hzΩ : IsSeparable F z.1 := by
            rw [IsSeparable] at hz ⊢
            change (minpoly F ((IsScalarTower.toAlgHom F Lsep Ω) z)).Separable
            rwa [minpoly.algHom_eq (IsScalarTower.toAlgHom F Lsep Ω) Lsep.val.injective]
          let MF : IntermediateField F Ω := IntermediateField.adjoin F {z.1}
          have : Algebra.IsSeparable F MF :=
            (IntermediateField.isSeparable_adjoin_simple_iff_isSeparable F Ω).mpr hzΩ
          have : IsScalarTower K MF Ω :=
            ⟨fun r a x ↦ by
              change (r • a).1 * x = r • (a.1 * x)
              rw [Algebra.smul_def, Algebra.smul_def, Subalgebra.coe_mul, mul_assoc]
              rfl⟩
          have : Algebra.IsSeparable K MF := Algebra.IsSeparable.trans K F MF
          have h := Algebra.IsSeparable.isSeparable K
            (⟨z.1, IntermediateField.mem_adjoin_simple_self F z.1⟩ : MF)
          rw [IsSeparable] at h ⊢
          change (minpoly K ((IsScalarTower.toAlgHom K MF Ω)
            ⟨z.1, IntermediateField.mem_adjoin_simple_self F z.1⟩)).Separable
          rwa [minpoly.algHom_eq (IsScalarTower.toAlgHom K MF Ω) MF.val.injective]
        · have hzF : IsSeparable F z.1 := hzK.tower_top F
          rw [IsSeparable] at hzF ⊢
          rwa [← minpoly.algHom_eq (IsScalarTower.toAlgHom F Lsep Ω) Lsep.val.injective]
      let ψEquiv : L ⊗[F] EL ≃ₐ[L] Lsep := tensorEquivOfPurelyInseparableOfSeparable F L Lsep
      let eEL_Ksep : EL ≃+* Ksep :=
        { toFun := fun x ↦ ⟨x.1.1, (hEL_eq_Ksep x.1).mp x.2⟩
          invFun := fun y ↦
            have hyL : y.1 ∈ Lsep :=
              mem_separableClosure_iff.mpr ((mem_separableClosure_iff.mp y.2).tower_top L)
            ⟨⟨y.1, hyL⟩, (hEL_eq_Ksep ⟨y.1, hyL⟩).mpr y.2⟩
          left_inv := fun _ ↦ by ext; rfl
          right_inv := fun _ ↦ by ext; rfl
          map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl }
      let τEL : EL ≃ₐ[F] EL :=
        { __ := eEL_Ksep.trans (τ.toRingEquiv.trans eEL_Ksep.symm)
          commutes' := fun c ↦ by
            apply Subtype.ext; apply Subtype.ext
            have hc : eEL_Ksep (algebraMap F EL c) = ιF c := by ext; rfl
            have hfix : τ (ιF c) = ιF c := hτ ⟨ιF c, ⟨c, rfl⟩⟩
            change (eEL_Ksep.symm (τ (eEL_Ksep (algebraMap F EL c))) : Ω) =
              (algebraMap F EL c : Ω)
            rw [hc, hfix]; rfl }
      let τTensor : L ⊗[F] EL ≃ₐ[L] L ⊗[F] EL :=
        { __ := (Algebra.TensorProduct.congr (AlgEquiv.refl : L ≃ₐ[F] L) τEL).toRingEquiv
          commutes' := fun l ↦ by
            change (Algebra.TensorProduct.congr (AlgEquiv.refl : L ≃ₐ[F] L) τEL) (l ⊗ₜ[F] 1) =
              l ⊗ₜ[F] 1
            simp }
      let σ : Gal(Lsep/L) := ψEquiv.symm.trans (τTensor.trans ψEquiv)
      refine ⟨σ, ?_⟩
      ext x
      change ((galSepClosureRestrictHom K L Ω σ) x : Ω) = (τ x : Ω)
      rw [galSepClosureRestrictHom_apply_coe]
      let xL : Lsep :=
        ⟨x.1, mem_separableClosure_iff.mpr ((mem_separableClosure_iff.mp x.2).tower_top L)⟩
      let xEL : EL := ⟨xL, (hEL_eq_Ksep xL).mpr x.2⟩
      have hψx : ψEquiv (1 ⊗ₜ[F] xEL) = xL := by
        rw [show ψEquiv (1 ⊗ₜ[F] xEL) = algebraMap L Lsep 1 * xEL.1 from
          tensorEquivOfPurelyInseparableOfSeparable_tmul F L Lsep 1 xEL, map_one, one_mul]
      have hσx : σ xL = ψEquiv (1 ⊗ₜ[F] τEL xEL) := by
        change ψEquiv (τTensor (ψEquiv.symm xL)) = _
        rw [← hψx, ψEquiv.symm_apply_apply]; rfl
      change (σ xL : Ω) = (τ x : Ω)
      rw [hσx, show ψEquiv (1 ⊗ₜ[F] τEL xEL) = algebraMap L Lsep 1 * (τEL xEL).1 from
        tensorEquivOfPurelyInseparableOfSeparable_tmul F L Lsep 1 (τEL xEL), map_one, one_mul]
      rfl
  rw [hrange, ← F'.finrank_eq_fixingSubgroup_index]
  exact (AlgEquiv.ofInjectiveField ιF).symm.toLinearEquiv.finrank_eq

/-- **Galois cokernel finiteness (`Subgroup.FiniteIndex`)**: for any finite field extension `L / K`
inside a separably closed field `Ω`, `(galSepClosureRestrictHom K L Ω).range` has finite index. -/
theorem finiteIndex_range_galSepClosureRestrictHom (K L Ω : Type u) [Field K] [Field L]
    [Field Ω] [IsSepClosed Ω] [Algebra K L] [FiniteDimensional K L] [Algebra L Ω] [Algebra K Ω]
    [IsScalarTower K L Ω] :
    (galSepClosureRestrictHom K L Ω).toMonoidHom.range.FiniteIndex := by
  have : FiniteDimensional K (separableClosure K L) := FiniteDimensional.left K _ L
  rw [Subgroup.finiteIndex_iff, index_range_galSepClosureRestrictHom_eq_finrank_separableClosure]
  exact Module.finrank_pos.ne'

/-- Degree upper bound on `(galSepClosureRestrictHom K L Ω).range.index`. -/
theorem index_range_galSepClosureRestrictHom_le_finrank (K L Ω : Type u) [Field K] [Field L]
    [Field Ω] [IsSepClosed Ω] [Algebra K L] [FiniteDimensional K L] [Algebra L Ω] [Algebra K Ω]
    [IsScalarTower K L Ω] :
    (galSepClosureRestrictHom K L Ω).toMonoidHom.range.index ≤ Module.finrank K L := by
  rw [index_range_galSepClosureRestrictHom_eq_finrank_separableClosure]
  exact Submodule.finrank_le (separableClosure K L).toSubmodule

private theorem fiberCompInclIso_eqToIso_left {S : Scheme.{u}} {Ω : Type u} [Field Ω]
    [IsSepClosed Ω] {x y : Spec (.of Ω) ⟶ S} (heq : x = y) (Z : FiniteEtaleScheme S)
    (z : (fiber y).obj Z) :
    ((fiberCompInclIso x).hom.app Z ((eqToIso (congrArg fiber heq)).inv.app Z z)).left =
      ((fiberCompInclIso y).hom.app Z z).left := by
  subst heq; simp

private theorem fiberCompInclIso_pullbackComp_left {S T : Scheme.{u}} {Ω : Type u} [Field Ω]
    [IsSepClosed Ω] (f : T ⟶ S) (x : Spec (.of Ω) ⟶ T) (Z : FiniteEtaleScheme S)
    (z₁ : (fiber (x ≫ f)).obj Z) :
    ((fiberCompInclIso x).hom.app ((pullback f).obj Z)
      ((pullbackCompFiberIso f x).inv.app Z z₁)).left ≫ pullback.fst Z.obj.hom f =
      ((fiberCompInclIso (x ≫ f)).hom.app Z z₁).left := by
  have hsec := ConcreteCategory.congr_hom
    ((equivOfIsSepClosedFunctorCompInclIso Ω).hom.naturality ((pullbackComp x f).hom.app Z)) z₁
  simp only [Functor.comp_map, ObjectProperty.ι_map, pullbackComp_hom_app_hom] at hsec
  rw [← pullbackCompFiberIso_inv_app] at hsec
  have hsec' : (equivOfIsSepClosedFunctorCompInclIso Ω).hom.app
        ((pullback x).obj ((pullback f).obj Z)) ((pullbackCompFiberIso f x).inv.app Z z₁) =
      (equivOfIsSepClosedFunctorCompInclIso Ω).hom.app ((pullback (x ≫ f)).obj Z) z₁ ≫
        (Over.pullbackComp x f).hom.app Z.obj := hsec
  have hcomp_fst : ((Over.pullbackComp x f).hom.app Z.obj).left ≫
      pullback.fst ((Over.pullback f).obj Z.obj).hom x ≫ pullback.fst Z.obj.hom f =
      pullback.fst Z.obj.hom (x ≫ f) := by
    simp [Over.pullbackComp, Over.mapPullbackAdj]
  rw [fiberCompInclIso_hom_app_apply, fiberCompInclIso_hom_app_apply, hsec']
  simp only [Over.comp_left, Over.homMk_left, Category.id_comp, Over.mapPullbackAdj,
    Adjunction.mkOfHomEquiv_homEquiv, Equiv.coe_fn_symm_mk]
  exact congrArg (_ ≫ ·) hcomp_fst

private theorem fiberCompInclIso_left_injective {S : Scheme.{u}} {Ω : Type u} [Field Ω]
    [IsSepClosed Ω] (x : Spec (.of Ω) ⟶ S) (Z : FiniteEtaleScheme S)
    {z₁ z₂ : (fiber x).obj Z}
    (h : ((fiberCompInclIso x).hom.app Z z₁).left = ((fiberCompInclIso x).hom.app Z z₂).left) :
    z₁ = z₂ := by
  have h' : (fiberCompInclIso x).hom.app Z z₁ = (fiberCompInclIso x).hom.app Z z₂ :=
    CommaMorphism.ext h (Subsingleton.elim _ _)
  have hinj := (ConcreteCategory.bijective_of_isIso ((fiberCompInclIso x).hom.app Z)).1
  exact hinj h'

private theorem fiberCompInclIso_smul_left (F Ω : Type u) [Field F] [Field Ω] [IsSepClosed Ω]
    [Algebra F Ω] (τ : Gal(Ω/F)) (X : FiniteEtaleScheme (Spec (.of F)))
    (z : (fiber (Spec.map (CommRingCat.ofHom (algebraMap F Ω)))).obj X) :
    ((fiberCompInclIso (Spec.map (CommRingCat.ofHom (algebraMap F Ω)))).hom.app X (τ • z)).left =
      Spec.map (CommRingCat.ofHom τ.toRingHom) ≫
        ((fiberCompInclIso (Spec.map (CommRingCat.ofHom (algebraMap F Ω)))).hom.app X z).left := by
  have h1 := algSpec_map_fiberIsoFiniteEtaleFiber_hom_app F Ω X (τ • z)
  have h2 := algSpec_map_fiberIsoFiniteEtaleFiber_hom_app F Ω X z
  have hsmul := fiberIsoFiniteEtaleFiber_hom_app_smul F Ω X τ z
  have hcomp_alg : CommAlgCat.ofHom ((fiberIsoFiniteEtaleFiber F Ω).hom.app X (τ • z)) =
      CommAlgCat.ofHom ((fiberIsoFiniteEtaleFiber F Ω).hom.app X z) ≫
        CommAlgCat.ofHom (τ : Ω →ₐ[F] Ω) := by
    rw [hsmul]; rfl
  have hmap : (algSpec (.of F)).map
        (CommAlgCat.ofHom ((fiberIsoFiniteEtaleFiber F Ω).hom.app X (τ • z))).op =
      (algSpec (.of F)).map (CommAlgCat.ofHom (τ : Ω →ₐ[F] Ω)).op ≫
        (algSpec (.of F)).map
          (CommAlgCat.ofHom ((fiberIsoFiniteEtaleFiber F Ω).hom.app X z)).op := by
    rw [hcomp_alg, op_comp, Functor.map_comp]
  rw [h1, h2] at hmap
  have hτ_left : ((algSpec (.of F)).map (CommAlgCat.ofHom (τ : Ω →ₐ[F] Ω)).op).left =
      Spec.map (CommRingCat.ofHom τ.toRingHom) := by
    rw [AlgebraicGeometry.algSpec_map_left]; rfl
  let c := (((finiteEtaleCommAlgCatOpEquivFiniteEtaleScheme (.of F)).counitIso.inv.app X).hom ≫
    eqToHom (by
      rw [finiteEtaleCommAlgCatOpEquivFiniteEtaleScheme_functor, Functor.comp_obj,
        spec_obj_obj])).left
  have : IsIso c := inferInstance
  let s : Spec (.of Ω) ⟶ Spec (.of Ω) := Spec.map (CommRingCat.ofHom τ.toRingHom)
  let l₁ : Spec (.of Ω) ⟶ X.obj.left :=
    ((fiberCompInclIso (Spec.map (CommRingCat.ofHom (algebraMap F Ω)))).hom.app X (τ • z)).left
  let l₀ : Spec (.of Ω) ⟶ X.obj.left :=
    ((fiberCompInclIso (Spec.map (CommRingCat.ofHom (algebraMap F Ω)))).hom.app X z).left
  have hleft : l₁ ≫ c = (s ≫ l₀) ≫ c := by
    have h := congrArg Over.Hom.left hmap
    have h' : l₁ ≫ c = s ≫ (l₀ ≫ c) := by
      change l₁ ≫ c = ((algSpec (.of F)).map (CommAlgCat.ofHom (τ : Ω →ₐ[F] Ω)).op).left ≫
        (l₀ ≫ c) at h
      rw [hτ_left] at h
      exact h
    exact h'.trans (Category.assoc s l₀ c).symm
  exact (cancel_mono c).mp hleft

private theorem mapFiberIso_hom_app_apply_eq {S T : Scheme.{u}} {Ω : Type u} [Field Ω]
    [IsSepClosed Ω] (f : T ⟶ S) {x : Spec (.of Ω) ⟶ T} {y : Spec (.of Ω) ⟶ S} (heq : x ≫ f = y)
    (γ : fiber x ≅ fiber x) (Z : FiniteEtaleScheme S) (z : (fiber y).obj Z) :
    (mapFiberIso f heq heq γ).hom.app Z z =
      (eqToIso (congrArg fiber heq)).hom.app Z
        ((pullbackCompFiberIso f x).hom.app Z
          (γ.hom.app ((pullback f).obj Z)
            ((pullbackCompFiberIso f x).inv.app Z
              ((eqToIso (congrArg fiber heq)).inv.app Z z)))) := by
  subst heq
  have h := ConcreteCategory.congr_hom (mapFiberIso_hom_app f γ Z) z
  simpa only [eqToIso_refl, Iso.refl_hom, Iso.refl_inv, NatTrans.id_app,
    FintypeCat.id_apply, FintypeCat.comp_apply] using h

private theorem mapAutFiber_cancel_eq {S T : Scheme.{u}} {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (f : T ⟶ S) {x : Spec (.of Ω) ⟶ T} {y : Spec (.of Ω) ⟶ S} (heq : x ≫ f = y)
    (γ : Aut (fiber x)) (Z : FiniteEtaleScheme S) (z : (fiber y).obj Z) :
    (pullbackCompFiberIso f x).inv.app Z
        ((eqToIso (congrArg fiber heq)).inv.app Z ((mapAutFiber f heq γ).asIso.hom.app Z z)) =
      γ.asIso.hom.app ((pullback f).obj Z)
        ((pullbackCompFiberIso f x).inv.app Z ((eqToIso (congrArg fiber heq)).inv.app Z z)) := by
  rw [mapAutFiber_apply_asIso, mapFiberIso_hom_app_apply_eq]
  have h1 := ConcreteCategory.congr_hom ((eqToIso (congrArg fiber heq)).hom_inv_id_app Z)
    ((pullbackCompFiberIso f x).hom.app Z (γ.asIso.hom.app ((pullback f).obj Z)
      ((pullbackCompFiberIso f x).inv.app Z ((eqToIso (congrArg fiber heq)).inv.app Z z))))
  have h2 := ConcreteCategory.congr_hom ((pullbackCompFiberIso f x).hom_inv_id_app Z)
    (γ.asIso.hom.app ((pullback f).obj Z)
      ((pullbackCompFiberIso f x).inv.app Z ((eqToIso (congrArg fiber heq)).inv.app Z z)))
  simp only [FintypeCat.comp_apply, FintypeCat.id_apply] at h1 h2
  rw [h1, h2]

private theorem mapAutFiber_eq_of_fiberCompInclIso_left {S T : Scheme.{u}} {Ω : Type u} [Field Ω]
    [IsSepClosed Ω] (f : T ⟶ S) {x : Spec (.of Ω) ⟶ T} {y : Spec (.of Ω) ⟶ S} (hx : x ≫ f = y)
    (s : Spec (.of Ω) ⟶ Spec (.of Ω)) (γT : Aut (fiber x)) (γS : Aut (fiber y))
    (hT : ∀ (W : FiniteEtaleScheme T) (z' : (fiber x).obj W),
      ((fiberCompInclIso x).hom.app W (γT.asIso.hom.app W z')).left =
        s ≫ ((fiberCompInclIso x).hom.app W z').left)
    (hS : ∀ (Z : FiniteEtaleScheme S) (z : (fiber y).obj Z),
      ((fiberCompInclIso y).hom.app Z (γS.asIso.hom.app Z z)).left =
        s ≫ ((fiberCompInclIso y).hom.app Z z).left) :
    mapAutFiber f hx γT = γS := by
  ext Z z
  apply fiberCompInclIso_left_injective y Z
  let z' : (fiber x).obj ((pullback f).obj Z) :=
    (pullbackCompFiberIso f x).inv.app Z ((eqToIso (congrArg fiber hx)).inv.app Z z)
  let w : (fiber y).obj Z := (mapAutFiber f hx γT).asIso.hom.app Z z
  let p : Spec (.of Ω) ⟶ Limits.pullback Z.obj.hom f :=
    ((fiberCompInclIso x).hom.app ((pullback f).obj Z) z').left
  have hz_left : p ≫ pullback.fst Z.obj.hom f = ((fiberCompInclIso y).hom.app Z z).left :=
    (fiberCompInclIso_pullbackComp_left f x Z ((eqToIso (congrArg fiber hx)).inv.app Z z)).trans
      (fiberCompInclIso_eqToIso_left hx Z z)
  have hw_pull : ((fiberCompInclIso x).hom.app ((pullback f).obj Z)
        ((pullbackCompFiberIso f x).inv.app Z ((eqToIso (congrArg fiber hx)).inv.app Z w))).left ≫
      pullback.fst Z.obj.hom f = ((fiberCompInclIso y).hom.app Z w).left :=
    (fiberCompInclIso_pullbackComp_left f x Z ((eqToIso (congrArg fiber hx)).inv.app Z w)).trans
      (fiberCompInclIso_eqToIso_left hx Z w)
  have hcancel : (pullbackCompFiberIso f x).inv.app Z
        ((eqToIso (congrArg fiber hx)).inv.app Z w) = γT.asIso.hom.app ((pullback f).obj Z) z' :=
    mapAutFiber_cancel_eq f hx γT Z z
  calc ((fiberCompInclIso y).hom.app Z w).left
      = ((fiberCompInclIso x).hom.app ((pullback f).obj Z)
          (γT.asIso.hom.app ((pullback f).obj Z) z')).left ≫
          pullback.fst Z.obj.hom f := by rw [← hw_pull, hcancel]
    _ = (s ≫ p) ≫ pullback.fst Z.obj.hom f :=
          congrArg (· ≫ pullback.fst Z.obj.hom f) (hT ((pullback f).obj Z) z')
    _ = s ≫ ((fiberCompInclIso y).hom.app Z z).left := by rw [Category.assoc, hz_left]
    _ = ((fiberCompInclIso y).hom.app Z (γS.asIso.hom.app Z z)).left := (hS Z z).symm

private theorem mapAutFiber_specMap_galContinuousMulEquiv_of_isGalois (K L Ω : Type u)
    [Field K] [Field L] [Field Ω] [IsSepClosed Ω] [Algebra K L] [Algebra L Ω] [Algebra K Ω]
    [IsGalois L Ω] [IsGalois K Ω]
    (hx : Spec.map (CommRingCat.ofHom (algebraMap L Ω)) ≫
        Spec.map (CommRingCat.ofHom (algebraMap K L)) =
      Spec.map (CommRingCat.ofHom (algebraMap K Ω)))
    (σ : Gal(Ω/L)) (τ : Gal(Ω/K)) (hστ : ∀ x : Ω, τ x = σ x) :
    mapAutFiber (Spec.map (CommRingCat.ofHom (algebraMap K L))) hx
        (galContinuousMulEquivAutFiber L Ω σ) =
      galContinuousMulEquivAutFiber K Ω τ := by
  have hσ_ring : σ.toRingHom = τ.toRingHom := RingHom.ext fun a ↦ (hστ a).symm
  refine mapAutFiber_eq_of_fiberCompInclIso_left _ hx
    (Spec.map (CommRingCat.ofHom σ.toRingHom)) _ _
    (fun W z' ↦ by
      rw [galContinuousMulEquivAutFiber_hom_app_apply]
      exact fiberCompInclIso_smul_left L Ω σ W z')
    (fun Z z ↦ by
      rw [galContinuousMulEquivAutFiber_hom_app_apply, hσ_ring]
      exact fiberCompInclIso_smul_left K Ω τ Z z)

/-- **Topological invariance of `π₁` along purely inseparable field extensions**: for any purely
inseparable extension of fields `E / F` and any separably closed extension `Ω / E`, the pushforward
`mapAutFiber (Spec E ⟶ Spec F)` is bijective. -/
theorem bijective_mapAutFiber_spec_of_isPurelyInseparable (F E Ω : Type u) [Field F] [Field E]
    [Field Ω] [IsSepClosed Ω] [Algebra F E] [IsPurelyInseparable F E] [Algebra E Ω] [Algebra F Ω]
    [IsScalarTower F E Ω] :
    Function.Bijective
      (mapAutFiber (Spec.map (CommRingCat.ofHom (algebraMap F E)))
        (x := Spec.map (CommRingCat.ofHom (algebraMap E Ω)))
        (y := Spec.map (CommRingCat.ofHom (algebraMap F Ω)))
        (by rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq])) := by
  classical
  let fFE := Spec.map (CommRingCat.ofHom (algebraMap F E))
  have hsurj : Function.Surjective
      (mapAutFiber fFE
        (x := Spec.map (CommRingCat.ofHom (algebraMap E Ω)))
        (y := Spec.map (CommRingCat.ofHom (algebraMap F Ω)))
        (by rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq])) := by
    rw [surjective_mapAutFiber_iff_preservesConnectedSpace]
    intro X hX
    exact (AlgebraicGeometry.connectedSpace_pullback_iff_of_isPurelyInseparable E X.obj.hom).mpr hX
  refine ⟨?_, hsurj⟩
  rw [injective_mapAutFiber_iff_forall_mono]
  intro Y
  have : (CommAlgCat.FiniteEtale.baseChange.{u} F E).EssSurj := by
    constructor
    intro B
    obtain ⟨I, _, Bi, hFieldBi, hAlgBi, eB, hBi⟩ :=
      (Algebra.Etale.iff_exists_algEquiv_prod E B.obj).mp B.property.right
    have := Fintype.ofFinite I
    let _ (i : I) : Algebra F (Bi i) := ((algebraMap E (Bi i)).comp (algebraMap F E)).toAlgebra
    have (i : I) : IsScalarTower F E (Bi i) := .of_algebraMap_eq' rfl
    have (i : I) : FiniteDimensional E (Bi i) := (hBi i).1
    have (i : I) : Algebra.IsSeparable E (Bi i) := (hBi i).2
    let Ai (i : I) : Type u := separableClosure F (Bi i)
    have (i : I) : Algebra.IsSeparable F (Ai i) := separableClosure.isSeparable F (Bi i)
    have (i : I) : FiniteDimensional F (Ai i) := by
      let eqv := tensorEquivOfPurelyInseparableOfSeparable F E (Bi i)
      have : Module.Finite E (E ⊗[F] Ai i) := Module.Finite.equiv eqv.symm.toLinearEquiv
      have hrk : Module.rank F (Ai i) = (Module.finrank E (E ⊗[F] Ai i) : Cardinal) := by
        simpa [Module.rank_baseChange] using (Module.finrank_eq_rank E (E ⊗[F] Ai i)).symm
      exact Module.finite_of_rank_eq_nat hrk
    let A₀ : Type u := ∀ i : I, Ai i
    have : Module.Finite F A₀ := inferInstance
    have : Algebra.Etale F A₀ :=
      (Algebra.Etale.iff_exists_algEquiv_prod F A₀).mpr
        ⟨I, inferInstance, Ai, inferInstance, inferInstance, AlgEquiv.refl,
          fun i ↦ ⟨inferInstance, inferInstance⟩⟩
    let eTensor : E ⊗[F] A₀ ≃ₐ[E] B.obj :=
      ((Algebra.TensorProduct.piRight F E E Ai).trans
        (AlgEquiv.piCongrRight fun i ↦
          tensorEquivOfPurelyInseparableOfSeparable F E (Bi i))).trans eB.symm
    exact ⟨.of F A₀, ⟨CommAlgCat.FiniteEtale.isoMk eTensor⟩⟩
  have := essSurj_pullback_of_essSurj_baseChange F E
  obtain ⟨X, ⟨eY⟩⟩ := Functor.EssSurj.mem_essImage (pullback fFE) Y
  exact ⟨X, eY.inv, inferInstance⟩

/-- Conjugating basepoints on a connected source scheme preserves the subgroup index of the image of
`mapAutFiber`. -/
theorem index_range_mapAutFiber_eq_of_geometricPoints {W Y : Scheme.{u}} [ConnectedSpace W]
    (φ : W ⟶ Y) {Ω Ω' : Type u} [Field Ω] [IsSepClosed Ω] [Field Ω'] [IsSepClosed Ω']
    {x : Spec (.of Ω) ⟶ W} {y : Spec (.of Ω) ⟶ Y} (hx : x ≫ φ = y)
    {x' : Spec (.of Ω') ⟶ W} {y' : Spec (.of Ω') ⟶ Y} (hx' : x' ≫ φ = y') :
    (mapAutFiber φ hx').toMonoidHom.range.index =
      (mapAutFiber φ hx).toMonoidHom.range.index := by
  obtain ⟨γ⟩ := FiberFunctor.nonempty_iso (fiber x) (fiber x')
  have hrange : (mapAutFiber φ hx').toMonoidHom.range =
      (mapAutFiber φ hx).toMonoidHom.range.map (mapFiberIso φ hx hx' γ).conjAut := by
    ext τ
    simp only [MonoidHom.mem_range, Subgroup.mem_map, ContinuousMonoidHom.coe_toMonoidHom]
    constructor
    · rintro ⟨σ', rfl⟩
      refine ⟨mapAutFiber φ hx (γ.conjAut.symm σ'), ⟨γ.conjAut.symm σ', rfl⟩, ?_⟩
      change (mapFiberIso φ hx hx' γ).conjAut (mapAutFiber φ hx (γ.conjAut.symm σ')) =
        mapAutFiber φ hx' σ'
      rw [← mapAutFiber_conjAut, MulEquiv.apply_symm_apply]
    · rintro ⟨_, ⟨σ, rfl⟩, rfl⟩
      exact ⟨γ.conjAut σ, mapAutFiber_conjAut φ hx hx' γ σ⟩
  rw [hrange, Subgroup.index_map_equiv]

/-- **Field-level fundamental-group cokernel via `mapAutFiber`**: for any finite extension of fields
`L / K` and any geometric point `x : Spec Ω ⟶ Spec L` with `Ω` separably closed, the image of
`mapAutFiber (Spec L ⟶ Spec K)` has index equal to the separable degree
`Module.finrank K (separableClosure K L)`. -/
theorem index_range_mapAutFiber_spec_eq_finrank_separableClosure (K L Ω : Type u) [Field K]
    [Field L] [Field Ω] [IsSepClosed Ω] [Algebra K L] [FiniteDimensional K L]
    (x : Spec (.of Ω) ⟶ Spec (.of L)) (y : Spec (.of Ω) ⟶ Spec (.of K))
    (hx : x ≫ Spec.map (CommRingCat.ofHom (algebraMap K L)) = y) :
    (mapAutFiber (Spec.map (CommRingCat.ofHom (algebraMap K L))) hx).toMonoidHom.range.index =
      Module.finrank K (separableClosure K L) := by
  let F := separableClosure K L
  have : Algebra.IsSeparable K F := separableClosure.isSeparable K L
  have : IsPurelyInseparable F L := separableClosure.isPurelyInseparable K L
  have : FiniteDimensional K F := FiniteDimensional.left K F L
  let Ω₀ := SeparableClosure L
  have : IsSepClosed Ω₀ := IsSepClosure.sep_closed (k := L)
  let _ : Algebra F Ω₀ :=
    { ((algebraMap L Ω₀).comp (algebraMap F L)).toAlgebra with
      smul := (· • ·)
      smul_def' := fun a c ↦ Algebra.smul_def a.1 c }
  let _ : Algebra K Ω₀ := ((algebraMap L Ω₀).comp (algebraMap K L)).toAlgebra
  have : IsScalarTower F L Ω₀ := ⟨fun a b c ↦ mul_smul a.1 b c⟩
  have : IsScalarTower K F Ω₀ :=
    .of_algebraMap_eq fun r ↦ congrArg (algebraMap L Ω₀) (IsScalarTower.algebraMap_apply K F L r)
  have : IsScalarTower K L Ω₀ := .of_algebraMap_eq fun _ ↦ rfl
  let xL₀ : Spec (.of Ω₀) ⟶ Spec (.of L) := Spec.map (CommRingCat.ofHom (algebraMap L Ω₀))
  let xF₀ : Spec (.of Ω₀) ⟶ Spec (.of F) := Spec.map (CommRingCat.ofHom (algebraMap F Ω₀))
  let xK₀ : Spec (.of Ω₀) ⟶ Spec (.of K) := Spec.map (CommRingCat.ofHom (algebraMap K Ω₀))
  have hxFL : xL₀ ≫ Spec.map (CommRingCat.ofHom (algebraMap F L)) = xF₀ := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  have hxKF : xF₀ ≫ Spec.map (CommRingCat.ofHom (algebraMap K F)) = xK₀ := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq]
  have hxKL : xL₀ ≫ Spec.map (CommRingCat.ofHom (algebraMap K L)) = xK₀ := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  rw [index_range_mapAutFiber_eq_of_geometricPoints _ hxKL hx]
  have hfac : Spec.map (CommRingCat.ofHom (algebraMap F L)) ≫
      Spec.map (CommRingCat.ofHom (algebraMap K F)) =
      Spec.map (CommRingCat.ofHom (algebraMap K L)) := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq]
  have hcomp_aux : ∀ {f : Spec (.of L) ⟶ Spec (.of K)} (hf : xL₀ ≫ f = xK₀)
      (heq : Spec.map (CommRingCat.ofHom (algebraMap F L)) ≫
        Spec.map (CommRingCat.ofHom (algebraMap K F)) = f),
      mapAutFiber f hf =
        (mapAutFiber (Spec.map (CommRingCat.ofHom (algebraMap K F))) hxKF).comp
          (mapAutFiber (Spec.map (CommRingCat.ofHom (algebraMap F L))) hxFL) := by
    rintro _ hf rfl
    exact mapAutFiber_comp _ _ hxFL hxKF hf
  have hcomp := hcomp_aux hxKL hfac
  have hsurj_FL : Function.Surjective
      (mapAutFiber (Spec.map (CommRingCat.ofHom (algebraMap F L))) hxFL) :=
    (bijective_mapAutFiber_spec_of_isPurelyInseparable F L Ω₀).2
  have hrange_eq :
      (mapAutFiber (Spec.map (CommRingCat.ofHom (algebraMap K L))) hxKL).toMonoidHom.range =
        (mapAutFiber (Spec.map (CommRingCat.ofHom (algebraMap K F))) hxKF).toMonoidHom.range := by
    rw [hcomp]
    ext τ
    simp only [MonoidHom.mem_range, ContinuousMonoidHom.coe_toMonoidHom]
    exact ⟨fun ⟨σ, hσ⟩ ↦ ⟨_, hσ⟩, fun ⟨σ', hσ'⟩ ↦
      let ⟨σ, hσ⟩ := hsurj_FL σ'
      ⟨σ, by change mapAutFiber _ hxKF (mapAutFiber _ hxFL σ) = τ; rw [hσ]; exact hσ'⟩⟩
  rw [hrange_eq]
  let Ω₁ := SeparableClosure F
  have : IsSepClosed Ω₁ := IsSepClosure.sep_closed (k := F)
  have : Algebra.IsSeparable F Ω₁ := IsSepClosure.separable (k := F)
  let _ : Algebra K Ω₁ := ((algebraMap F Ω₁).comp (algebraMap K F)).toAlgebra
  have : IsScalarTower K F Ω₁ := .of_algebraMap_eq' rfl
  have : Algebra.IsSeparable K Ω₁ := Algebra.IsSeparable.trans K F Ω₁
  have : IsGalois F Ω₁ := IsSepClosure.isGalois (k := F) (K := Ω₁)
  have : IsGalois K Ω₁ :=
    { to_isSeparable := inferInstance
      to_normal :=
        { toIsAlgebraic := Algebra.IsSeparable.isAlgebraic K Ω₁
          splits' := fun x ↦
            IsSepClosed.splits_codomain (minpoly K x) (Algebra.IsSeparable.isSeparable K x) } }
  let xF₁ : Spec (.of Ω₁) ⟶ Spec (.of F) := Spec.map (CommRingCat.ofHom (algebraMap F Ω₁))
  let xK₁ : Spec (.of Ω₁) ⟶ Spec (.of K) := Spec.map (CommRingCat.ofHom (algebraMap K Ω₁))
  have hxKF₁ : xF₁ ≫ Spec.map (CommRingCat.ofHom (algebraMap K F)) = xK₁ := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  rw [index_range_mapAutFiber_eq_of_geometricPoints _ hxKF₁ hxKF]
  let F' : IntermediateField K Ω₁ := (IsScalarTower.toAlgHom K F Ω₁).fieldRange
  let eK : Gal(Ω₁/K) ≃* Aut (fiber xK₁) := (galContinuousMulEquivAutFiber K Ω₁).toMulEquiv
  have hrange_gal :
      (mapAutFiber (Spec.map (CommRingCat.ofHom (algebraMap K F))) hxKF₁).toMonoidHom.range =
        F'.fixingSubgroup.map (eK : Gal(Ω₁/K) →* Aut (fiber xK₁)) := by
    ext τ
    obtain ⟨σK, rfl⟩ := (galContinuousMulEquivAutFiber K Ω₁).surjective τ
    simp only [MonoidHom.mem_range, Subgroup.mem_map, ContinuousMonoidHom.coe_toMonoidHom]
    constructor
    · rintro ⟨γ, hγ⟩
      obtain ⟨σF, rfl⟩ := (galContinuousMulEquivAutFiber F Ω₁).surjective γ
      change mapAutFiber (Spec.map (CommRingCat.ofHom (algebraMap K F))) hxKF₁
          (galContinuousMulEquivAutFiber F Ω₁ σF) = galContinuousMulEquivAutFiber K Ω₁ σK at hγ
      let τF : Gal(Ω₁/K) :=
        { __ := σF.toRingEquiv
          commutes' := fun r ↦ by
            rw [IsScalarTower.algebraMap_apply K F Ω₁ r]; exact σF.commutes _ }
      rw [mapAutFiber_specMap_galContinuousMulEquiv_of_isGalois K F Ω₁ hxKF₁ σF τF (fun _ ↦ rfl),
        (galContinuousMulEquivAutFiber K Ω₁).injective.eq_iff] at hγ
      refine ⟨σK, fun ⟨_, ⟨c, rfl⟩⟩ ↦ ?_, rfl⟩
      rw [← hγ]; exact σF.commutes c
    · rintro ⟨w, hfix, hw⟩
      have hw' : w = σK := (galContinuousMulEquivAutFiber K Ω₁).injective hw
      subst hw'
      let σF : Gal(Ω₁/F) :=
        { __ := w.toRingEquiv
          commutes' := fun c ↦ hfix ⟨algebraMap F Ω₁ c, ⟨c, rfl⟩⟩ }
      exact ⟨galContinuousMulEquivAutFiber F Ω₁ σF,
        mapAutFiber_specMap_galContinuousMulEquiv_of_isGalois K F Ω₁ hxKF₁ σF w (fun _ ↦ rfl)⟩
  refine (congrArg Subgroup.index hrange_gal).trans
    ((Subgroup.index_map_equiv (H := F'.fixingSubgroup) eK).trans ?_)
  rw [← F'.finrank_eq_fixingSubgroup_index]
  exact (AlgEquiv.ofInjectiveField (IsScalarTower.toAlgHom K F Ω₁)).symm.toLinearEquiv.finrank_eq

/-- For any finite field extension `L / K`, `mapAutFiber (Spec L ⟶ Spec K)` has finite-index image
at every geometric point. -/
theorem finiteIndex_range_mapAutFiber_spec (K L Ω : Type u) [Field K] [Field L] [Field Ω]
    [IsSepClosed Ω] [Algebra K L] [FiniteDimensional K L]
    (x : Spec (.of Ω) ⟶ Spec (.of L)) (y : Spec (.of Ω) ⟶ Spec (.of K))
    (hx : x ≫ Spec.map (CommRingCat.ofHom (algebraMap K L)) = y) :
    (mapAutFiber (Spec.map (CommRingCat.ofHom (algebraMap K L)))
      hx).toMonoidHom.range.FiniteIndex := by
  have : FiniteDimensional K (separableClosure K L) := FiniteDimensional.left K _ L
  rw [Subgroup.finiteIndex_iff,
    index_range_mapAutFiber_spec_eq_finrank_separableClosure K L Ω x y hx]
  exact Module.finrank_pos.ne'

end GaloisCokernel

/-! ### 3. Finite-Index Pushforward on `π₁` and `π₁ᵃᵇ` into Normal Integral Schemes -/

section SchemePushforward

/-- **Fundamental-group index divisibility for generically finite morphisms**: if `φ : W ⟶ Y` is a
generically finite dominant morphism into a locally Noetherian normal scheme `Y`, then for any
compatible geometric points `w : Spec Ω ⟶ W` and `y : Spec Ω ⟶ Y` (`w ≫ φ = y`, `Ω` separably
closed), the subgroup `(mapAutFiber φ hw).range` of `π₁(Y, y)` has index dividing the separable
function-field degree `[separableClosure k(Y) k(W) : k(Y)]`. -/
theorem index_range_mapAutFiber_dvd_finrank_separableClosure {W Y : Scheme.{u}}
    [IsLocallyNoetherian Y] [IsNormalScheme Y] {φ : W ⟶ Y} (hφ : IsGenericallyFinite φ)
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] {w : Spec (.of Ω) ⟶ W} {y : Spec (.of Ω) ⟶ Y}
    (hw : w ≫ φ = y) :
    have := hφ.isIntegral_source; have := hφ.isIntegral_target; have := hφ.isDominant
    let _ : Algebra Y.functionField W.functionField := φ.functionFieldMap.hom.toAlgebra
    (mapAutFiber φ hw).toMonoidHom.range.index ∣
      Module.finrank Y.functionField (separableClosure Y.functionField W.functionField) := by
  have := hφ.isIntegral_source; have := hφ.isIntegral_target; have := hφ.isDominant
  let K : Type u := Y.functionField
  let L : Type u := W.functionField
  let _ : Algebra K L := φ.functionFieldMap.hom.toAlgebra
  have : FiniteDimensional K L := hφ.finiteDimensional_functionField
  let Ω₀ := SeparableClosure L
  have : IsSepClosed Ω₀ := IsSepClosure.sep_closed (k := L)
  let _ : Algebra K Ω₀ := ((algebraMap L Ω₀).comp (algebraMap K L)).toAlgebra
  have : IsScalarTower K L Ω₀ := .of_algebraMap_eq' rfl
  let xW : Spec (.of Ω₀) ⟶ Spec W.functionField := Spec.map (CommRingCat.ofHom (algebraMap L Ω₀))
  let xY : Spec (.of Ω₀) ⟶ Spec Y.functionField := Spec.map (CommRingCat.ofHom (algebraMap K Ω₀))
  have hxWY : xW ≫ Spec.map φ.functionFieldMap = xY := by
    change Spec.map (CommRingCat.ofHom (algebraMap L Ω₀)) ≫
      Spec.map (CommRingCat.ofHom (algebraMap K L)) = xY
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]; rfl
  have hw₀ : genericGeometricPoint W Ω₀ ≫ φ = genericGeometricPoint Y Ω₀ := by
    rw [genericGeometricPoint_def, genericGeometricPoint_def, genericPointHom_def,
      genericPointHom_def, Category.assoc, ← φ.SpecMap_functionFieldMap_fromSpecStalk]
    exact (Category.assoc xW (Spec.map φ.functionFieldMap) _).symm.trans
      (congrArg (· ≫ Y.fromSpecStalk (genericPoint Y)) hxWY)
  rw [index_range_mapAutFiber_eq_of_geometricPoints φ hw₀ hw]
  have hcomp₁ := mapAutFiber_comp (genericPointHom W) φ
    (x := xW) (y := genericGeometricPoint W Ω₀) (z := genericGeometricPoint Y Ω₀) rfl hw₀ hw₀
  have hw₀' : xW ≫ Spec.map φ.functionFieldMap ≫ genericPointHom Y =
      genericGeometricPoint Y Ω₀ := by
    rw [← Category.assoc, hxWY]; rfl
  have hcomp₂ := mapAutFiber_comp (Spec.map φ.functionFieldMap) (genericPointHom Y)
    (x := xW) (y := xY) (z := genericGeometricPoint Y Ω₀) hxWY rfl hw₀'
  have heq_hom : genericPointHom W ≫ φ = Spec.map φ.functionFieldMap ≫ genericPointHom Y :=
    φ.SpecMap_functionFieldMap_fromSpecStalk.symm
  have hcomp_eq : (mapAutFiber φ hw₀).comp
        (mapAutFiber (genericPointHom W) (x := xW) (y := genericGeometricPoint W Ω₀) rfl) =
      (mapAutFiber (genericPointHom Y) (x := xY) (y := genericGeometricPoint Y Ω₀) rfl).comp
        (mapAutFiber (Spec.map φ.functionFieldMap) hxWY) := by
    rw [← hcomp₁, ← hcomp₂]
    have hmap_congr : ∀ {g₁ g₂ : Spec W.functionField ⟶ Y} (heq : g₁ = g₂)
        (h₁ : xW ≫ g₁ = genericGeometricPoint Y Ω₀) (h₂ : xW ≫ g₂ = genericGeometricPoint Y Ω₀),
        mapAutFiber g₁ h₁ = mapAutFiber g₂ h₂ := by
      rintro g₁ _ rfl h₁ h₂; rfl
    exact hmap_congr heq_hom hw₀ hw₀'
  let H_field := (mapAutFiber (Spec.map φ.functionFieldMap) hxWY).toMonoidHom.range
  let πY := (mapAutFiber (genericPointHom Y)
    (x := xY) (y := genericGeometricPoint Y Ω₀) rfl).toMonoidHom
  have hsub : H_field.map πY ≤ (mapAutFiber φ hw₀).toMonoidHom.range := by
    rintro _ ⟨_, ⟨σ, rfl⟩, rfl⟩
    refine ⟨mapAutFiber (genericPointHom W) (x := xW) (y := genericGeometricPoint W Ω₀) rfl σ, ?_⟩
    exact DFunLike.congr_fun hcomp_eq σ
  have hsurjY : Function.Surjective πY := surjective_mapAutFiber_genericPointHom (X := Y) Ω₀
  have hidx : H_field.index = Module.finrank K (separableClosure K L) :=
    index_range_mapAutFiber_spec_eq_finrank_separableClosure K L Ω₀ xW xY hxWY
  exact (Subgroup.index_dvd_of_le hsub).trans (hidx ▸ H_field.index_map_dvd hsurjY)

/-- **Fundamental-group finite index for generically finite morphisms**: for any generically finite
morphism `φ : W ⟶ Y` into a locally Noetherian normal scheme `Y` and compatible geometric points
`w ≫ φ = y`, `(mapAutFiber φ hw).range` has finite index in `π₁(Y, y)`. -/
theorem finiteIndex_range_mapAutFiber_of_isGenericallyFinite {W Y : Scheme.{u}}
    [IsLocallyNoetherian Y] [IsNormalScheme Y] {φ : W ⟶ Y} (hφ : IsGenericallyFinite φ)
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] {w : Spec (.of Ω) ⟶ W} {y : Spec (.of Ω) ⟶ Y}
    (hw : w ≫ φ = y) :
    (mapAutFiber φ hw).toMonoidHom.range.FiniteIndex := by
  have := hφ.isIntegral_source; have := hφ.isIntegral_target; have := hφ.isDominant
  let _ : Algebra Y.functionField W.functionField := φ.functionFieldMap.hom.toAlgebra
  have := hφ.finiteDimensional_functionField
  have : FiniteDimensional Y.functionField (separableClosure Y.functionField W.functionField) :=
    FiniteDimensional.left Y.functionField _ W.functionField
  rw [Subgroup.finiteIndex_iff]
  exact ne_zero_of_dvd_ne_zero Module.finrank_pos.ne'
    (index_range_mapAutFiber_dvd_finrank_separableClosure hφ hw)

/-- Degree upper bound `[π₁(Y, y) : im π₁(φ)] ≤ [k(W) : k(Y)]` for any generically finite morphism
into a locally Noetherian normal scheme `Y`. -/
theorem index_range_mapAutFiber_le_finrank {W Y : Scheme.{u}}
    [IsLocallyNoetherian Y] [IsNormalScheme Y] {φ : W ⟶ Y} (hφ : IsGenericallyFinite φ)
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] {w : Spec (.of Ω) ⟶ W} {y : Spec (.of Ω) ⟶ Y}
    (hw : w ≫ φ = y) :
    have := hφ.isIntegral_source; have := hφ.isIntegral_target; have := hφ.isDominant
    let _ : Algebra Y.functionField W.functionField := φ.functionFieldMap.hom.toAlgebra
    (mapAutFiber φ hw).toMonoidHom.range.index ≤
      Module.finrank Y.functionField W.functionField := by
  have := hφ.isIntegral_source; have := hφ.isIntegral_target; have := hφ.isDominant
  let _ : Algebra Y.functionField W.functionField := φ.functionFieldMap.hom.toAlgebra
  have := hφ.finiteDimensional_functionField
  have : FiniteDimensional Y.functionField (separableClosure Y.functionField W.functionField) :=
    FiniteDimensional.left Y.functionField _ W.functionField
  exact (Nat.le_of_dvd Module.finrank_pos
    (index_range_mapAutFiber_dvd_finrank_separableClosure hφ hw)).trans
    (Submodule.finrank_le (separableClosure Y.functionField W.functionField).toSubmodule)

/-- **Abelianized `π₁ᵃᵇ` cokernel divisibility**: for any generically finite dominant morphism
`φ : W ⟶ Y` into a locally Noetherian normal scheme `Y` and any compatible geometric points
`w ≫ φ = y`, the image of the induced map on `TopologicalAbelianization` has index dividing
`[separableClosure k(Y) k(W) : k(Y)]`. -/
theorem index_range_topologicalAbelianization_mapAutFiber_dvd_finrank_separableClosure
    {W Y : Scheme.{u}} [IsLocallyNoetherian Y] [IsNormalScheme Y] {φ : W ⟶ Y}
    (hφ : IsGenericallyFinite φ) {Ω : Type u} [Field Ω] [IsSepClosed Ω] {w : Spec (.of Ω) ⟶ W}
    {y : Spec (.of Ω) ⟶ Y} (hw : w ≫ φ = y) :
    have := hφ.isIntegral_source; have := hφ.isIntegral_target; have := hφ.isDominant
    let _ : Algebra Y.functionField W.functionField := φ.functionFieldMap.hom.toAlgebra
    (TopologicalAbelianization.map (mapAutFiber φ hw).toMonoidHom
      (mapAutFiber φ hw).continuous).range.index ∣
      Module.finrank Y.functionField (separableClosure Y.functionField W.functionField) :=
  (TopologicalAbelianization.index_range_map_dvd _ _).trans
    (index_range_mapAutFiber_dvd_finrank_separableClosure hφ hw)

/-- **Abelianized `π₁ᵃᵇ` finite cokernel**: for any generically finite dominant morphism
`φ : W ⟶ Y` into a locally Noetherian normal scheme `Y` and any compatible geometric points
`w ≫ φ = y`, the induced map on `TopologicalAbelianization` has finite-index image (equivalently,
finite cokernel). -/
theorem finiteIndex_range_topologicalAbelianization_mapAutFiber_of_isGenericallyFinite
    {W Y : Scheme.{u}} [IsLocallyNoetherian Y] [IsNormalScheme Y] {φ : W ⟶ Y}
    (hφ : IsGenericallyFinite φ) {Ω : Type u} [Field Ω] [IsSepClosed Ω] {w : Spec (.of Ω) ⟶ W}
    {y : Spec (.of Ω) ⟶ Y} (hw : w ≫ φ = y) :
    (TopologicalAbelianization.map (mapAutFiber φ hw).toMonoidHom
      (mapAutFiber φ hw).continuous).range.FiniteIndex := by
  have := finiteIndex_range_mapAutFiber_of_isGenericallyFinite hφ hw
  exact TopologicalAbelianization.finiteIndex_range_map
    (mapAutFiber φ hw).toMonoidHom (mapAutFiber φ hw).continuous

end SchemePushforward

end TauCeti.FiniteEtaleScheme

/-! ### 4. Witnesses -/

namespace AlgebraicGeometry

section Witnesses

/-- Positive witness: the identity morphism on the integral scheme `Spec ℚ` is generically
finite. -/
theorem isGenericallyFinite_id_spec_rat : IsGenericallyFinite (𝟙 (Spec (.of ℚ))) :=
  isGenericallyFinite_id (Spec (.of ℚ))

/-- Negative witness: the identity morphism on the disconnected affine scheme `Spec (ℚ × ℚ)` is not
generically finite, since `ℚ × ℚ` is not an integral domain. -/
theorem not_isGenericallyFinite_id_spec_prod_rat :
    ¬ IsGenericallyFinite (𝟙 (Spec (.of (ℚ × ℚ)))) := by
  intro h
  have hdom : IsDomain (ℚ × ℚ) := (affine_isIntegral_iff (.of (ℚ × ℚ))).mp h.isIntegral_source
  have hmul : ((1 : ℚ), (0 : ℚ)) * ((0 : ℚ), (1 : ℚ)) = 0 := by ext <;> simp
  rcases mul_eq_zero.mp hmul with h1 | h2
  · exact one_ne_zero (congrArg Prod.fst h1)
  · exact one_ne_zero (congrArg Prod.snd h2)

end Witnesses

end AlgebraicGeometry
