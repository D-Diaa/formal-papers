module

public import PaperLib.RepresentationTheory.TauTilting.Counting
public import PaperLib.RepresentationTheory.TauTilting.QuiverPresentation
public import PaperLib.RepresentationTheory.Tilting.Defs.TiltingObject
public import PaperLib.RepresentationTheory.Tilting.TorsionPair.Bongartz
public import PaperLib.RepresentationTheory.Tilting.TorsionPair.TauRigid

import Mathlib.LinearAlgebra.Trace
import TauCeti.Algebra.Category.ModuleCat.HomCocycle
import TauCeti.Algebra.Category.ModuleCat.KrullSchmidt
import TauCeti.Algebra.Category.ModuleCat.Projective.Dimension
import TauCeti.Algebra.Homology.Ext.Realization
import TauCeti.Algebra.Module.Injective.DivisionRing
import TauCeti.LinearAlgebra.Dual.Cogenerator

/-!
# Bongartz Completion and Rank Bounds for Partial Tilting and $\tau$-Rigid Modules

This module proves Bongartz's rank bound `|T| ≤ s(Λ)` and tilting characterization for classical
partial tilting modules over a finite-dimensional `k`-algebra `Λ`, and extends the bound to
arbitrary $\tau$-rigid modules `|M| ≤ s(Λ)` via passage to the quotient modulo the annihilator
ideal:

1. **Ext¹-splitting and Bongartz completion (`ModuleCat.isExtOneSplit_iff_forall_ext_eq_zero`,
   `ModuleCat.finiteProjectiveModules_le_additiveClosure_self`,
   `ModuleCat.exists_bongartz_completion`)**: identification of `IsExtOneSplit M Y` with
   vanishing of `Ext¹(M, Y)`, containment of finitely generated projectives in `add(Λ)`, and
   existence of a finite-dimensional Bongartz complement `E` such that `T ⊞ E` is classical
   partial tilting and coresolves all finitely generated projectives.
2. **Grothendieck-group rank and classical Bongartz bound
   (`ModuleCat.indecSummandCount_eq_simpleIsoClassCount_of_coresolved`,
   `ModuleCat.indecSummandCount_le_simpleIsoClassCount_of_isPartialTilting`,
   `ModuleCat.coresolved_iff_indecSummandCount_eq_of_isPartialTilting`)**: elementary
   Grothendieck-group rank comparison via pushouts of coresolutions and Schanuel's lemma, yielding
   `|T| = s(Λ)` when `T` coresolves all finitely generated projectives, and in general `|T| ≤ s(Λ)`
   with equality iff `T` is classical `1`-tilting.
3. **Annihilator reduction and $\tau$-rigid rank bound (`ModuleCat.isTauRigid_quotModule`,
   `ModuleCat.isPartialTilting_quotModule_annihilator_of_isTauRigid`,
   `ModuleCat.indecSummandCount_le_simpleIsoClassCount_of_isTauRigid`)**: preservation of
   $\tau$-rigidity under quotienting by an annihilating two-sided ideal, surjectivity of the
   trace pairing `End_k(M_B) →ₗ[B] D(Bᵐᵒᵖ)` for the faithful quotient module `M_B` over
   `B := Λ ⧸ ann(M)` yielding `D(Bᵐᵒᵖ) ∈ Fac_B(M_B)` and `IsPartialTilting M_B 1`, and
   consequently `|M| ≤ s(Λ)` for every finite-dimensional $\tau$-rigid module `M`.

## Main declarations

* `ModuleCat.isExtOneSplit_iff_forall_ext_eq_zero`: `IsExtOneSplit M Y ↔ ∀ e : Ext¹(M, Y), e = 0`.
* `ModuleCat.finiteProjectiveModules_le_additiveClosure_self`: every finitely generated
  projective `Λ`-module lies in `TauCeti.additiveClosure (ModuleCat.of Λ Λ)`.
* `ModuleCat.exists_bongartz_completion`: finite-dimensional Bongartz completion of a classical
  partial tilting module.
* `ModuleCat.indecSummandCount_eq_simpleIsoClassCount_of_coresolved`: `indecSummandCount T =
  simpleIsoClassCount Λ` when `T` is partial `1`-tilting and coresolves finitely generated
  projectives.
* `ModuleCat.indecSummandCount_le_simpleIsoClassCount_of_isPartialTilting`,
  `ModuleCat.coresolved_iff_indecSummandCount_eq_of_isPartialTilting`: Bongartz's rank bound
  and `1`-tilting equality characterization for classical partial tilting modules.
* `ModuleCat.isTauRigid_quotModule`, `ModuleCat.indecSummandCount_quotModule`,
  `ModuleCat.isPartialTilting_quotModule_annihilator_of_isTauRigid`,
  `ModuleCat.indecSummandCount_le_simpleIsoClassCount_of_isTauRigid`: descent of $\tau$-rigidity
  and summand counts to quotient algebras, classical partial tilting over
  `Λ ⧸ Module.annihilator Λ M`, and Bongartz's rank bound for $\tau$-rigid modules.
-/

@[expose] public section

namespace ModuleCat

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian CategoryTheory.ObjectProperty
  TauCeti PaperLib.ModuleCat
open scoped ModuleCat ModuleCat.Algebra ZeroObject

universe w u

/-! ### 1. Ext¹ Splitting, Regular Additive Closure, and Bongartz Completion -/

section BongartzCompletion

private lemma isExtOneSplit_iff_forall_ext_eq_zero_of_hasExt {Λ : Type u} [Ring Λ]
    [HasExt.{w} (ModuleCat.{u} Λ)] (M Y : ModuleCat.{u} Λ) :
    IsExtOneSplit M Y ↔ ∀ e : Ext.{w} M Y 1, e = 0 := by
  constructor
  · intro hsplit e
    have hS₀ := TauCeti.kernelSequence_shortExact (Projective.π M)
    have : Projective (ShortComplex.kernelSequence (Projective.π M)).X₂ :=
      inferInstanceAs (Projective (Projective.over M))
    obtain ⟨E, i, p, hip, hT, hTe⟩ := hS₀.exists_extClass_eq Y e
    obtain ⟨s, hs⟩ := hsplit (ShortComplex.mk i p hip) hT rfl rfl
    have hs' : s ≫ p = 𝟙 (ShortComplex.mk i p hip).X₃ := hs
    rw [← hTe, ← Ext.mk₀_id_comp hT.extClass, ← hs', ← Ext.mk₀_comp_mk₀,
      Ext.comp_assoc_of_second_deg_zero, hT.comp_extClass, Ext.comp_zero]
    rfl
  · intro h0 S hS hX₁ hX₃
    subst hX₁; subst hX₃
    obtain ⟨x, hx⟩ :=
      Ext.contravariant_sequence_exact₁ hS S.X₁ (Ext.mk₀ (𝟙 S.X₁)) rfl (by simp [h0 _])
    have hfr : S.f ≫ Ext.addEquiv₀ x = 𝟙 S.X₁ := Ext.homEquiv₀.symm.injective (by
      rw [Ext.homEquiv₀_symm_apply, Ext.homEquiv₀_symm_apply, ← Ext.mk₀_comp_mk₀,
        Ext.mk₀_addEquiv₀_apply]
      exact hx)
    let spl :=
      ShortComplex.Splitting.ofExactOfRetraction S hS.exact (Ext.addEquiv₀ x) hfr hS.epi_g
    exact ⟨spl.s, spl.s_g⟩

/-- In `ModuleCat.{u} Λ`, every short exact sequence `0 ⟶ Y ⟶ E ⟶ M ⟶ 0` splits if and only if
`Ext¹(M, Y) = 0`. -/
theorem isExtOneSplit_iff_forall_ext_eq_zero {Λ : Type u} [Ring Λ] (M Y : ModuleCat.{u} Λ) :
    let _ := CategoryTheory.HasExt.standard (ModuleCat.{u} Λ)
    IsExtOneSplit M Y ↔ ∀ e : Ext.{u + 1} M Y 1, e = 0 := by
  dsimp only
  let _ := CategoryTheory.HasExt.standard (ModuleCat.{u} Λ)
  exact isExtOneSplit_iff_forall_ext_eq_zero_of_hasExt M Y

/-- Every finitely generated projective `Λ`-module lies in the additive closure of
`ModuleCat.of Λ Λ`. -/
theorem finiteProjectiveModules_le_additiveClosure_self {Λ : Type u} [Ring Λ] :
    TauCeti.finiteProjectiveModules Λ ≤ TauCeti.additiveClosure (ModuleCat.of Λ Λ) := by
  intro P hP
  obtain ⟨hfin, hproj⟩ := TauCeti.finiteProjectiveModules_iff.mp hP
  obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin' Λ P
  let π : (⨁ fun _ : Fin n ↦ ModuleCat.of Λ Λ) ⟶ P :=
    (ModuleCat.biproductIsoPi fun _ : Fin n ↦ ModuleCat.of Λ Λ).hom ≫ ModuleCat.ofHom f
  have : Epi (ModuleCat.ofHom f : ModuleCat.of Λ (Fin n → Λ) ⟶ P) :=
    (ModuleCat.epi_iff_surjective _).mpr hf
  have : Epi π := epi_comp _ _
  have : Projective P := ModuleCat.projective_of_categoryTheory_projective P
  exact TauCeti.additiveClosure_iff.mpr
    ⟨n, ⟨Retract.mk (Projective.factorThru (𝟙 P) π) π (Projective.factorThru_comp (𝟙 P) π)⟩⟩

private lemma finiteDimensional_biproduct_const {k Λ : Type u} [Field k] [Ring Λ] [Algebra k Λ]
    (M : ModuleCat.{u} Λ) [FiniteDimensional k M] (r : ℕ) :
    FiniteDimensional k (⨁ fun _ : Fin r ↦ M : ModuleCat.{u} Λ) :=
  ((ModuleCat.biproductIsoPi fun _ : Fin r ↦ M).toLinearEquiv.restrictScalars k).symm
    |>.finiteDimensional

private lemma biproduct_fin_succ_iso {Λ : Type u} [Ring Λ] {N : ℕ}
    (X : Fin (N + 1) → ModuleCat.{u} Λ) :
    Nonempty ((⨁ fun t : Fin N ↦ X t.castSucc) ⊞ X (Fin.last N) ≅ ⨁ X) := by
  let eL : ((∀ t : Fin N, X t.castSucc) × X (Fin.last N)) ≃ₗ[Λ] (∀ t : Fin (N + 1), X t) :=
    { toFun := fun ⟨f, y⟩ ↦ Fin.snoc f y
      invFun := fun g ↦ (fun t ↦ g t.castSucc, g (Fin.last N))
      left_inv := fun p ↦ Prod.ext (funext fun t ↦ by simp) (by simp)
      right_inv := fun g ↦
        funext (Fin.lastCases (Fin.snoc_last _ _) (fun t ↦ Fin.snoc_castSucc _ _ t))
      map_add' := fun p q ↦ funext (Fin.lastCases (by simp [Fin.snoc_last])
        fun t ↦ by simp [Fin.snoc_castSucc])
      map_smul' := fun c ⟨f, y⟩ ↦ funext (Fin.lastCases (by simp [Fin.snoc_last])
        fun t ↦ by simp [Fin.snoc_castSucc]) }
  exact ⟨biprodIsoProd _ _ ≪≫ ((ModuleCat.biproductIsoPi _).toLinearEquiv.prodCongr
    (LinearEquiv.refl Λ _)).toModuleIso ≪≫ eL.toModuleIso ≪≫ (ModuleCat.biproductIsoPi X).symm⟩

/-- **Bongartz completion** for finite-dimensional classical partial tilting modules: any partial
`1`-tilting module `T` admits a finite-dimensional complement `E` such that `T ⊞ E` is partial
`1`-tilting and coresolves all finitely generated projective `Λ`-modules in length `1`. -/
theorem exists_bongartz_completion {k Λ : Type u} [Field k] [Ring Λ] [Algebra k Λ]
    [FiniteDimensional k Λ] (T : ModuleCat.{u} Λ) [FiniteDimensional k T]
    (hT : IsPartialTilting T 1) :
    ∃ (E : ModuleCat.{u} Λ) (_ : FiniteDimensional k E),
      IsPartialTilting (T ⊞ E) 1 ∧
        TauCeti.finiteProjectiveModules Λ ≤
          isCoresolvedOneBy (TauCeti.additiveClosure (T ⊞ E)) := by
  have : IsArtinianRing Λ := IsArtinianRing.of_finite k Λ
  have : IsNoetherianRing Λ := inferInstance
  have : Module.Finite Λ T := Module.Finite.of_restrictScalars_finite k Λ T
  have : Module.FinitePresentation Λ T := Module.finitePresentation_of_finite Λ T
  let P : FiniteProjectivePresentation T := FiniteProjectivePresentation.ofFinitePresentation
  have : FiniteDimensional k P.P₁ := Module.Finite.trans Λ P.P₁
  have hReg : ∀ (R : ModuleCat.{u} Λ), (R ≃ₗ[Λ] Λ) → (finDimProp k Λ) R := fun R e ↦ by
    let e' : R ≃ₗ[k] Λ :=
      { toFun := fun x ↦ e x, invFun := fun x ↦ e.symm x,
        left_inv := e.left_inv, right_inv := e.right_inv, map_add' := e.map_add,
        map_smul' := fun c x ↦ by
          change e (algebraMap k Λ c • x) = c • e x; rw [e.map_smul, algebraMap_smul] }
    exact (finDimProp_iff k Λ R).mpr e'.symm.finiteDimensional
  have hRegProp : (finDimProp k Λ) (ModuleCat.of Λ Λ) := hReg _ (LinearEquiv.refl Λ Λ)
  have hExtCokFin_of : ∀ (N : ModuleCat.{u} Λ), (finDimProp k Λ) N →
      FiniteDimensional k
        (Ext.{u} (ModuleCat.of Λ (P.P₀ ⧸ LinearMap.range P.p)) N 1) := fun N hN ↦ by
    have : FiniteDimensional k N := (finDimProp_iff k Λ N).mp hN
    exact LinearMap.finiteDimensional_ext_cokernel (K := k) P.p N
  let eT : ModuleCat.of Λ (P.P₀ ⧸ LinearMap.range P.p) ≅ T :=
    (P.exact.linearEquivOfSurjective P.surjective).toModuleIso
  have hExtFin : FiniteDimensional k (Ext.{u} T (ModuleCat.of Λ Λ) 1) :=
    have := hExtCokFin_of (ModuleCat.of Λ Λ) hRegProp
    (TauCeti.extLinearEquivOfIso k eT (Iso.refl (ModuleCat.of Λ Λ)) 1).finiteDimensional
  let r := Module.finrank k (Ext.{u} T (ModuleCat.of Λ Λ) 1)
  let b := Module.finBasis k (Ext.{u} T (ModuleCat.of Λ Λ) 1)
  have hgen : ∀ ξ : Ext.{u} T (ModuleCat.of Λ Λ) 1, ∃ f : Fin r → End T,
      ξ = ∑ j, (Ext.mk₀ (f j).asHom).comp (b j) (zero_add 1) := fun ξ ↦ by
    refine ⟨fun j ↦ End.of ((b.repr ξ j : k) • 𝟙 T), ?_⟩
    conv_lhs => rw [← b.sum_repr ξ]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change (b.repr ξ j : k) • b j = (Ext.mk₀ ((b.repr ξ j : k) • 𝟙 T)).comp (b j) (zero_add 1)
    rw [Ext.mk₀_smul, Ext.smul_comp, Ext.mk₀_id_comp]
  obtain ⟨E, i, p, hip, hS, he⟩ := exists_bongartz_shortExact T (ModuleCat.of Λ Λ) b
  have hEfin : FiniteDimensional k E :=
    (finDimProp_iff k Λ E).mp ((finDimProp k Λ).prop_X₂_of_shortExact hS hRegProp
      ((finDimProp_iff k Λ (⨁ fun _ : Fin r ↦ T : ModuleCat.{u} Λ)).mpr
        (finiteDimensional_biproduct_const T r)))
  have ⟨_, hTT⟩ := (isPartialTilting_one_iff.{u}).mp hT
  have he' : ∀ j : Fin r,
      (Ext.mk₀ (biproduct.ι (fun _ : Fin r ↦ T) j ≫ eqToHom rfl)).comp
        (hS.extClass.comp (Ext.mk₀ (eqToHom rfl)) (add_zero 1)) (zero_add 1) = b j := fun j ↦ by
    simpa using he j
  exact ⟨E, hEfin, isPartialTilting_one_iff.{u}.mpr
      ⟨hasProjectiveDimensionLE_one_biprod_of_bongartz hS rfl rfl,
       ext_biprod_eq_zero_of_bongartz hTT b hgen hS rfl rfl he' 0⟩,
    finiteProjectiveModules_le_additiveClosure_self.trans
      (additiveClosure_le_isCoresolvedOneBy_biprod_of_bongartz hTT b hgen hS rfl rfl he')⟩

end BongartzCompletion

/-! ### 2. Grothendieck-Group Rank and Bongartz's Bound for Partial Tilting Modules -/

section BongartzBoundPartialTilting

private lemma finiteDimensional_of_additiveClosure {k Λ : Type u} [Field k] [Ring Λ] [Algebra k Λ]
    {T V : ModuleCat.{u} Λ} [FiniteDimensional k T] (hV : TauCeti.additiveClosure T V) :
    FiniteDimensional k V := by
  obtain ⟨n, ⟨r⟩⟩ := TauCeti.additiveClosure_iff.mp hV
  have hB : FiniteDimensional k (⨁ fun _ : Fin n ↦ T : ModuleCat.{u} Λ) :=
    finiteDimensional_biproduct_const T n
  exact (finDimProp_iff k Λ V).mp ((finDimProp k Λ).prop_of_retract r
    ((finDimProp_iff k Λ (⨁ fun _ : Fin n ↦ T : ModuleCat.{u} Λ)).mpr hB))

private lemma isNoetherian_of_additiveClosure {k Λ : Type u} [Field k] [Ring Λ] [Algebra k Λ]
    {T V : ModuleCat.{u} Λ} [FiniteDimensional k T] (hV : TauCeti.additiveClosure T V) :
    IsNoetherian Λ V :=
  have : FiniteDimensional k V := finiteDimensional_of_additiveClosure hV
  isNoetherian_of_tower k inferInstance

private lemma isArtinian_of_additiveClosure {k Λ : Type u} [Field k] [Ring Λ] [Algebra k Λ]
    {T V : ModuleCat.{u} Λ} [FiniteDimensional k T] (hV : TauCeti.additiveClosure T V) :
    IsArtinian Λ V :=
  have : FiniteDimensional k V := finiteDimensional_of_additiveClosure hV
  isArtinian_of_tower k inferInstance

private lemma indecomposableMultiplicity_biprod {Λ : Type u} [Ring Λ] (M N X : ModuleCat.{u} Λ)
    [IsNoetherian Λ M] [IsArtinian Λ M] [IsNoetherian Λ N] [IsArtinian Λ N] :
    TauCeti.indecomposableMultiplicity Λ ↥(M ⊞ N) X =
      TauCeti.indecomposableMultiplicity Λ M X + TauCeti.indecomposableMultiplicity Λ N X := by
  rw [TauCeti.indecomposableMultiplicity_eq_of_linearEquiv (biprodIsoProd M N).toLinearEquiv,
    TauCeti.indecomposableMultiplicity_prod]

private lemma indecomposableMultiplicity_biprod_addT {k Λ : Type u} [Field k] [Ring Λ]
    [Algebra k Λ] {T A B : ModuleCat.{u} Λ} [FiniteDimensional k T]
    (hA : TauCeti.additiveClosure T A) (hB : TauCeti.additiveClosure T B) (X : ModuleCat.{u} Λ)
    [IsArtinian Λ ↥(A ⊞ B)] :
    let : IsArtinian Λ A := isArtinian_of_additiveClosure (k := k) hA
    let : IsArtinian Λ B := isArtinian_of_additiveClosure (k := k) hB
    TauCeti.indecomposableMultiplicity Λ ↥(A ⊞ B) X =
      TauCeti.indecomposableMultiplicity Λ A X + TauCeti.indecomposableMultiplicity Λ B X :=
  have : IsNoetherian Λ A := isNoetherian_of_additiveClosure (k := k) hA
  have : IsArtinian Λ A := isArtinian_of_additiveClosure (k := k) hA
  have : IsNoetherian Λ B := isNoetherian_of_additiveClosure (k := k) hB
  have : IsArtinian Λ B := isArtinian_of_additiveClosure (k := k) hB
  indecomposableMultiplicity_biprod A B X

private lemma iso_biprod_of_shortExact_of_ext_zero {Λ : Type u} [Ring Λ]
    [HasExt.{w} (ModuleCat.{u} Λ)] {S : ShortComplex (ModuleCat.{u} Λ)} (hS : S.ShortExact)
    (h0 : ∀ e : Ext.{w} S.X₃ S.X₁ 1, e = 0) : Nonempty (S.X₂ ≅ S.X₁ ⊞ S.X₃) := by
  obtain ⟨s, hs⟩ :=
    (isExtOneSplit_iff_forall_ext_eq_zero_of_hasExt S.X₃ S.X₁).mpr h0 S hS rfl rfl
  exact ⟨(ShortComplex.Splitting.ofExactOfSection S hS.exact s hs hS.mono_f).isoBinaryBiproduct⟩

private lemma biproduct_eq_of_coresolution_pair {Λ : Type u} [Ring Λ]
    [HasExt.{w} (ModuleCat.{u} Λ)] {T P : ModuleCat.{u} Λ}
    (hTT : ∀ e : Ext.{w} T T 1, e = 0)
    {S S' : ShortComplex (ModuleCat.{u} Λ)} (hS : S.ShortExact) (hS' : S'.ShortExact)
    (h1 : S.X₁ = P) (h1' : S'.X₁ = P)
    (hS2 : TauCeti.additiveClosure T S.X₂) (hS3 : TauCeti.additiveClosure T S.X₃)
    (hS'2 : TauCeti.additiveClosure T S'.X₂) (hS'3 : TauCeti.additiveClosure T S'.X₃) :
    Nonempty (S.X₂ ⊞ S'.X₃ ≅ S'.X₂ ⊞ S.X₃) := by
  let u : S.X₁ ⟶ S'.X₂ := eqToHom (h1.trans h1'.symm) ≫ S'.f
  let sq := IsPushout.of_hasPushout S.f u
  obtain ⟨e1⟩ := iso_biprod_of_shortExact_of_ext_zero (TauCeti.shortExact_cobaseChange hS sq)
    (ext_eq_zero_of_additiveClosure hTT hS3 hS'2)
  have hS'_ext : (ShortComplex.mk u S'.g (by simp [u, S'.zero])).ShortExact :=
    ShortComplex.shortExact_of_iso
      (ShortComplex.isoMk (eqToIso (h1'.trans h1.symm)) (Iso.refl _) (Iso.refl _)
        (by simp [u]) (by simp)) hS'
  obtain ⟨e2⟩ := iso_biprod_of_shortExact_of_ext_zero
    (TauCeti.shortExact_cobaseChange hS'_ext sq.flip)
    (ext_eq_zero_of_additiveClosure hTT hS'3 hS2)
  exact ⟨e2.symm ≪≫ e1⟩

private lemma exactK0_biprod_finiteProjective {Λ : Type u} [Ring Λ]
    (A B : (TauCeti.finiteProjectiveModules Λ).FullSubcategory) :
    (ExactK0.of ⟨A.obj ⊞ B.obj,
      (TauCeti.finiteProjectiveModules Λ).prop_biprod_of_isClosedUnderBinaryProducts
        A.property B.property⟩ :
        ExactK0.{u} (TauCeti.finiteProjectiveModulesExactStructure Λ)) =
      ExactK0.of A + ExactK0.of B := by
  let AB : (TauCeti.finiteProjectiveModules Λ).FullSubcategory :=
    ⟨A.obj ⊞ B.obj,
      (TauCeti.finiteProjectiveModules Λ).prop_biprod_of_isClosedUnderBinaryProducts
        A.property B.property⟩
  have hconf : (TauCeti.finiteProjectiveModulesExactStructure Λ).Conflation
      (ShortComplex.mk (ObjectProperty.homMk biprod.inl : A ⟶ AB)
        (ObjectProperty.homMk biprod.snd : AB ⟶ B) (ObjectProperty.hom_ext _ biprod.inl_snd)) := by
    rw [TauCeti.finiteProjectiveModulesExactStructure_conflation_iff]
    exact (ShortComplex.Splitting.ofHasBinaryBiproduct A.obj B.obj).shortExact
  exact ExactK0.of_conflation hconf

private noncomputable def coresolutionWitness {Λ : Type u} [Ring Λ] {T : ModuleCat.{u} Λ}
    (hCov : TauCeti.finiteProjectiveModules Λ ≤ isCoresolvedOneBy (TauCeti.additiveClosure T))
    (P : (TauCeti.finiteProjectiveModules Λ).FullSubcategory) :
    ShortComplex (ModuleCat.{u} Λ) :=
  ((isCoresolvedOneBy_iff_exists_eq (TauCeti.additiveClosure T) P.obj).mp
    (hCov P.obj P.property)).choose

private lemma coresolutionWitness_spec {Λ : Type u} [Ring Λ] {T : ModuleCat.{u} Λ}
    (hCov : TauCeti.finiteProjectiveModules Λ ≤ isCoresolvedOneBy (TauCeti.additiveClosure T))
    (P : (TauCeti.finiteProjectiveModules Λ).FullSubcategory) :
    (coresolutionWitness hCov P).ShortExact ∧
      (coresolutionWitness hCov P).X₁ = P.obj ∧
      TauCeti.additiveClosure T (coresolutionWitness hCov P).X₂ ∧
      TauCeti.additiveClosure T (coresolutionWitness hCov P).X₃ :=
  ((isCoresolvedOneBy_iff_exists_eq (TauCeti.additiveClosure T) P.obj).mp
    (hCov P.obj P.property)).choose_spec

private noncomputable def coresolutionInvariant {k Λ : Type u} [Field k] [Ring Λ] [Algebra k Λ]
    (T : ModuleCat.{u} Λ) [FiniteDimensional k T]
    (hTT : ∀ e : Ext.{u} T T 1, e = 0)
    (hCov : TauCeti.finiteProjectiveModules Λ ≤ isCoresolvedOneBy (TauCeti.additiveClosure T))
    {m : ℕ} (U : Fin m → ModuleCat.{u} Λ) :
    ExactK0.AdditiveInvariant (TauCeti.finiteProjectiveModulesExactStructure Λ) (Fin m → ℤ) where
  obj P i :=
    let S := coresolutionWitness hCov P
    let hS := coresolutionWitness_spec hCov P
    let : IsArtinian Λ S.X₂ := isArtinian_of_additiveClosure (k := k) hS.2.2.1
    let : IsArtinian Λ S.X₃ := isArtinian_of_additiveClosure (k := k) hS.2.2.2
    (TauCeti.indecomposableMultiplicity Λ S.X₂ (U i) : ℤ) -
      (TauCeti.indecomposableMultiplicity Λ S.X₃ (U i) : ℤ)
  map_conflation {S} hS := by
    ext i
    have hST := (TauCeti.finiteProjectiveModulesExactStructure_conflation_iff Λ S).mp hS
    have : Projective (S.map (TauCeti.finiteProjectiveModules Λ).ι).X₃ :=
      ModuleCat.projective_of_categoryTheory_projective S.X₃.obj
    let S1 := coresolutionWitness hCov S.X₁; let S2 := coresolutionWitness hCov S.X₂
    let S3 := coresolutionWitness hCov S.X₃
    have hS1 := coresolutionWitness_spec hCov S.X₁
    have hS2 := coresolutionWitness_spec hCov S.X₂
    have hS3 := coresolutionWitness_spec hCov S.X₃
    let S13 := S1.biprod S3
    have hS13 : S13.ShortExact := hS1.1.biprod hS3.1
    let eMid : S.X₂.obj ≅ S13.X₁ := hST.splittingOfProjective.isoBinaryBiproduct ≪≫
      biprod.mapIso (eqToIso hS1.2.1.symm) (eqToIso hS3.2.1.symm)
    let S2' : ShortComplex (ModuleCat.{u} Λ) :=
      ShortComplex.mk (eMid.hom ≫ S13.f) (S13.g ≫ (Iso.refl S13.X₃).hom) (by simp)
    have hS2' : S2'.ShortExact := ShortComplex.shortExact_of_iso
      (ShortComplex.isoMk eMid.symm (Iso.refl _) (Iso.refl _) (by simp [S2']) (by simp [S2'])) hS13
    have hadd12 := TauCeti.additiveClosure_biprod hS1.2.2.1 hS3.2.2.1
    have hadd13 := TauCeti.additiveClosure_biprod hS1.2.2.2 hS3.2.2.2
    obtain ⟨ebip⟩ := biproduct_eq_of_coresolution_pair hTT hS2.1 hS2' hS2.2.1 rfl
      hS2.2.2.1 hS2.2.2.2 hadd12 hadd13
    have : IsNoetherian Λ S2.X₂ := isNoetherian_of_additiveClosure (k := k) hS2.2.2.1
    have : IsArtinian Λ S2.X₂ := isArtinian_of_additiveClosure (k := k) hS2.2.2.1
    have : IsNoetherian Λ S2.X₃ := isNoetherian_of_additiveClosure (k := k) hS2.2.2.2
    have : IsArtinian Λ S2.X₃ := isArtinian_of_additiveClosure (k := k) hS2.2.2.2
    have : IsNoetherian Λ S1.X₂ := isNoetherian_of_additiveClosure (k := k) hS1.2.2.1
    have : IsArtinian Λ S1.X₂ := isArtinian_of_additiveClosure (k := k) hS1.2.2.1
    have : IsNoetherian Λ S1.X₃ := isNoetherian_of_additiveClosure (k := k) hS1.2.2.2
    have : IsArtinian Λ S1.X₃ := isArtinian_of_additiveClosure (k := k) hS1.2.2.2
    have : IsNoetherian Λ S3.X₂ := isNoetherian_of_additiveClosure (k := k) hS3.2.2.1
    have : IsArtinian Λ S3.X₂ := isArtinian_of_additiveClosure (k := k) hS3.2.2.1
    have : IsNoetherian Λ S3.X₃ := isNoetherian_of_additiveClosure (k := k) hS3.2.2.2
    have : IsArtinian Λ S3.X₃ := isArtinian_of_additiveClosure (k := k) hS3.2.2.2
    have : IsNoetherian Λ S2'.X₂ := instIsNoetherianBiprod S1.X₂ S3.X₂
    have : IsArtinian Λ S2'.X₂ := instIsArtinianBiprod S1.X₂ S3.X₂
    have : IsNoetherian Λ S2'.X₃ := instIsNoetherianBiprod S1.X₃ S3.X₃
    have : IsArtinian Λ S2'.X₃ := instIsArtinianBiprod S1.X₃ S3.X₃
    have hmul := TauCeti.indecomposableMultiplicity_eq_of_linearEquiv (N := U i) ebip.toLinearEquiv
    have h2' : TauCeti.indecomposableMultiplicity Λ S2'.X₂ (U i) =
        TauCeti.indecomposableMultiplicity Λ S1.X₂ (U i) +
          TauCeti.indecomposableMultiplicity Λ S3.X₂ (U i) :=
      indecomposableMultiplicity_biprod_addT (k := k) hS1.2.2.1 hS3.2.2.1 (U i)
    have h3' : TauCeti.indecomposableMultiplicity Λ S2'.X₃ (U i) =
        TauCeti.indecomposableMultiplicity Λ S1.X₃ (U i) +
          TauCeti.indecomposableMultiplicity Λ S3.X₃ (U i) :=
      indecomposableMultiplicity_biprod_addT (k := k) hS1.2.2.2 hS3.2.2.2 (U i)
    rw [indecomposableMultiplicity_biprod, indecomposableMultiplicity_biprod, h2', h3'] at hmul
    dsimp only [Pi.add_apply, S1, S2, S3] at hmul ⊢
    omega

private lemma schanuel_biproduct_iso_of_shortExact {Λ : Type u} [Ring Λ]
    {K₀ F₀ K₁ F₁ V₀ : ModuleCat.{u} Λ} {f₀ : K₀ ⟶ F₀} {g₀ : F₀ ⟶ V₀} {zero₀ : f₀ ≫ g₀ = 0}
    (hS₀ : (ShortComplex.mk f₀ g₀ zero₀).ShortExact)
    {f₁ : K₁ ⟶ F₁} {g₁ : F₁ ⟶ V₀} {zero₁ : f₁ ≫ g₁ = 0}
    (hS₁ : (ShortComplex.mk f₁ g₁ zero₁).ShortExact)
    [Module.Projective Λ F₀] [Module.Projective Λ F₁] :
    Nonempty (K₀ ⊞ F₁ ≅ F₀ ⊞ K₁) := by
  let S₀ := ShortComplex.mk f₀ g₀ zero₀
  let S₁ := ShortComplex.mk f₁ g₁ zero₁
  obtain ⟨e, he⟩ := TauCeti.exists_linearEquiv_comp_fst_eq_comp_snd_comp
    (a := g₀.hom) (b := g₁.hom) (by rw [LinearMap.range_eq_top.mpr
      ((ModuleCat.epi_iff_surjective g₀).mp hS₀.epi_g),
      LinearMap.range_eq_top.mpr ((ModuleCat.epi_iff_surjective g₁).mp hS₁.epi_g)])
  let K_L := LinearMap.ker (g₀.hom ∘ₗ LinearMap.fst Λ F₀ F₁)
  let K_R := LinearMap.ker (g₁.hom ∘ₗ LinearMap.snd Λ F₀ F₁)
  let eK : K_L ≃ₗ[Λ] K_R :=
    { toFun := fun ⟨x, hx⟩ ↦ ⟨e x, by
        rw [LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.snd_apply]
        have hx' := LinearMap.congr_fun he x
        rw [LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.fst_apply] at hx
        simpa [hx] using hx'.symm⟩
      invFun := fun ⟨y, hy⟩ ↦ ⟨e.symm y, by
        rw [LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.fst_apply]
        have hy' := LinearMap.congr_fun he (e.symm y)
        rw [LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.snd_apply] at hy
        simpa [hy] using hy'⟩
      left_inv := fun x ↦ Subtype.ext (e.left_inv x.1)
      right_inv := fun y ↦ Subtype.ext (e.right_inv y.1)
      map_add' := fun _ _ ↦ Subtype.ext (e.map_add _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (e.map_smul _ _) }
  let α_raw : (K₀ × F₁) →ₗ[Λ] K_L :=
    { toFun := fun ⟨k, y⟩ ↦ ⟨(f₀.hom k, y), by
        simpa [K_L] using ConcreteCategory.congr_hom zero₀ k⟩
      map_add' := fun _ _ ↦ Subtype.ext (Prod.ext (map_add _ _ _) rfl)
      map_smul' := fun _ _ ↦ Subtype.ext (Prod.ext (map_smul _ _ _) rfl) }
  have hα_bij : Function.Bijective α_raw := ⟨fun ⟨k₁, y₁⟩ ⟨k₂, y₂⟩ h ↦ by
    have hp := congrArg Subtype.val h
    exact Prod.ext ((ModuleCat.mono_iff_injective f₀).mp hS₀.mono_f
      (congrArg Prod.fst hp : f₀.hom k₁ = _)) (congrArg Prod.snd hp : y₁ = y₂),
    fun ⟨⟨f₀', y⟩, hm⟩ ↦ by
      obtain ⟨k, hk⟩ := (ShortComplex.moduleCat_exact_iff S₀).mp hS₀.exact f₀' hm
      exact ⟨(k, y), Subtype.ext (Prod.ext hk rfl)⟩⟩
  let β_raw : (F₀ × K₁) →ₗ[Λ] K_R :=
    { toFun := fun ⟨x, k⟩ ↦ ⟨(x, f₁.hom k), by
        simpa [K_R] using ConcreteCategory.congr_hom zero₁ k⟩
      map_add' := fun _ _ ↦ Subtype.ext (Prod.ext rfl (map_add _ _ _))
      map_smul' := fun _ _ ↦ Subtype.ext (Prod.ext rfl (map_smul _ _ _)) }
  have hβ_bij : Function.Bijective β_raw := ⟨fun ⟨x₁, k₁⟩ ⟨x₂, k₂⟩ h ↦ by
    have hp := congrArg Subtype.val h
    exact Prod.ext (congrArg Prod.fst hp : x₁ = x₂)
      ((ModuleCat.mono_iff_injective f₁).mp hS₁.mono_f (congrArg Prod.snd hp : f₁.hom k₁ = _)),
    fun ⟨⟨x, f₁'⟩, hm⟩ ↦ by
      obtain ⟨k, hk⟩ := (ShortComplex.moduleCat_exact_iff S₁).mp hS₁.exact f₁' hm
      exact ⟨(x, k), Subtype.ext (Prod.ext rfl hk)⟩⟩
  let eProd := ((LinearEquiv.ofBijective α_raw hα_bij).trans eK).trans
    (LinearEquiv.ofBijective β_raw hβ_bij).symm
  exact ⟨biprodIsoProd K₀ F₁ ≪≫ eProd.toModuleIso ≪≫ (biprodIsoProd F₀ K₁).symm⟩

private lemma exists_horseshoe_lift {Λ : Type u} [Ring Λ]
    {P V₀ V₁ K₁ F₁ : ModuleCat.{u} Λ} {fP : P ⟶ V₀} {gP : V₀ ⟶ V₁} {zeroP : fP ≫ gP = 0}
    (hSP : (ShortComplex.mk fP gP zeroP).ShortExact)
    {f₁ : K₁ ⟶ F₁} {g₁ : F₁ ⟶ V₁} {zero₁ : f₁ ≫ g₁ = 0}
    (hS₁ : (ShortComplex.mk f₁ g₁ zero₁).ShortExact)
    [Module.Projective Λ F₁] :
    ∃ (φ : K₁ ⟶ P ⊞ F₁) (ψ : P ⊞ F₁ ⟶ V₀) (h0 : φ ≫ ψ = 0),
      (ShortComplex.mk φ ψ h0).ShortExact := by
  let S_P := ShortComplex.mk fP gP zeroP
  let S₁ := ShortComplex.mk f₁ g₁ zero₁
  have : Projective F₁ := ModuleCat.projective_of_categoryTheory_projective F₁
  have : Epi gP := hSP.epi_g
  have : Mono (ShortComplex.mk fP gP zeroP).f := hSP.mono_f
  let h : F₁ ⟶ V₀ := Projective.factorThru g₁ gP
  have hh : h ≫ gP = g₁ := Projective.factorThru_comp g₁ gP
  obtain ⟨u, hu⟩ := hSP.exact.lift' (f₁ ≫ h) (by rw [Category.assoc, hh, zero₁])
  let φ : K₁ ⟶ P ⊞ F₁ := biprod.lift (-u) f₁
  let ψ : P ⊞ F₁ ⟶ V₀ := biprod.desc fP h
  have hφψ : φ ≫ ψ = 0 := by rw [biprod.lift_desc, Preadditive.neg_comp, hu, neg_add_cancel]
  refine ⟨φ, ψ, hφψ, ShortComplex.ShortExact.mk' ?_ ?_ ?_⟩
  · rw [ShortComplex.moduleCat_exact_iff]; intro z hz
    let p := (biprod.fst : P ⊞ F₁ ⟶ P).hom z
    let y := (biprod.snd : P ⊞ F₁ ⟶ F₁).hom z
    have hz_eq : (biprod.inl : P ⟶ P ⊞ F₁).hom p + (biprod.inr : F₁ ⟶ P ⊞ F₁).hom y = z :=
      ConcreteCategory.congr_hom (biprod.total (X := P) (Y := F₁)) z
    have hψz : fP.hom p + h.hom y = 0 := by
      have h1 : ψ.hom ((biprod.inl : P ⟶ P ⊞ F₁).hom p +
          (biprod.inr : F₁ ⟶ P ⊞ F₁).hom y) = ψ.hom z := congrArg ψ.hom hz_eq
      have h2 : ψ.hom ((biprod.inl : P ⟶ P ⊞ F₁).hom p) = fP.hom p :=
        ConcreteCategory.congr_hom (biprod.inl_desc fP h) p
      have h3 : ψ.hom ((biprod.inr : F₁ ⟶ P ⊞ F₁).hom y) = h.hom y :=
        ConcreteCategory.congr_hom (biprod.inr_desc fP h) y
      rwa [map_add, h2, h3, (hz : ψ.hom z = 0)] at h1
    have hy_ker : g₁.hom y = 0 := by
      have := congrArg gP.hom hψz
      rw [map_add, map_zero, ← ConcreteCategory.comp_apply fP gP, zeroP,
        ← ConcreteCategory.comp_apply h gP, hh] at this
      simpa using this
    obtain ⟨k, hk⟩ := (ShortComplex.moduleCat_exact_iff S₁).mp hS₁.exact y hy_ker
    refine ⟨k, ?_⟩
    have hφ2 : (biprod.snd : P ⊞ F₁ ⟶ F₁).hom (φ.hom k) = y := by
      change (φ ≫ biprod.snd).hom k = y; rw [biprod.lift_snd]; exact hk
    have hφ1_f : fP.hom ((biprod.fst : P ⊞ F₁ ⟶ P).hom (φ.hom k)) = fP.hom p := by
      have hfst : (biprod.fst : P ⊞ F₁ ⟶ P).hom (φ.hom k) = -u.hom k := by
        change (φ ≫ biprod.fst).hom k = -u.hom k; rw [biprod.lift_fst]; rfl
      have hk1 : f₁.hom k = y := hk
      rw [hfst, map_neg, ← ConcreteCategory.comp_apply u fP, hu, ConcreteCategory.comp_apply f₁ h,
        hk1]
      exact neg_eq_iff_add_eq_zero.mpr (by rw [add_comm]; exact hψz)
    have hφ1 := (ModuleCat.mono_iff_injective fP).mp hSP.mono_f hφ1_f
    change φ.hom k = z
    have htot := ConcreteCategory.congr_hom (biprod.total (X := P) (Y := F₁)) (φ.hom k)
    simp only [ModuleCat.hom_id, LinearMap.id_apply, ModuleCat.hom_add, LinearMap.add_apply,
      ModuleCat.hom_comp, LinearMap.comp_apply] at htot
    rw [← hz_eq, ← htot, hφ1, hφ2]
  · rw [ModuleCat.mono_iff_injective, injective_iff_map_eq_zero]; intro k hk
    have hk2 : f₁.hom k = 0 := by
      have := congrArg (biprod.snd : P ⊞ F₁ ⟶ F₁).hom hk
      simpa [φ, ← ConcreteCategory.comp_apply] using this
    exact (ModuleCat.mono_iff_injective f₁).mp hS₁.mono_f (hk2.trans (map_zero _).symm)
  · rw [ModuleCat.epi_iff_surjective]; intro v₀
    obtain ⟨y, hy⟩ := (ModuleCat.epi_iff_surjective g₁).mp hS₁.epi_g (gP.hom v₀)
    obtain ⟨p, hp⟩ := (ShortComplex.moduleCat_exact_iff S_P).mp hSP.exact (v₀ - h.hom y) (by
      rw [map_sub, ← ConcreteCategory.comp_apply h gP, hh, hy, sub_self])
    refine ⟨(biprod.inl : P ⟶ P ⊞ F₁).hom p + (biprod.inr : F₁ ⟶ P ⊞ F₁).hom y, ?_⟩
    rw [map_add, ← ConcreteCategory.comp_apply, biprod.inl_desc,
      ← ConcreteCategory.comp_apply, biprod.inr_desc, hp, sub_add_cancel]

private lemma shortExact_replace_X₁_X₃ {Λ : Type u} [Ring Λ] {A' C' : ModuleCat.{u} Λ}
    {S : ShortComplex (ModuleCat.{u} Λ)} (hS : S.ShortExact) (e₁ : A' ≅ S.X₁) (e₃ : S.X₃ ≅ C') :
    (ShortComplex.mk (e₁.hom ≫ S.f) (S.g ≫ e₃.hom) (by simp [S.zero_assoc])).ShortExact :=
  ShortComplex.shortExact_of_iso
    (ShortComplex.isoMk e₁.symm (Iso.refl _) e₃ (by simp) (by simp)) hS

/-- **Bongartz's rank equality for tilting modules**: if a finite-dimensional classical partial
`1`-tilting module `T` coresolves every finitely generated projective `Λ`-module in length `1`,
then `indecSummandCount T = simpleIsoClassCount Λ`. -/
theorem indecSummandCount_eq_simpleIsoClassCount_of_coresolved
    {k Λ : Type u} [Field k] [Ring Λ] [Algebra k Λ] [FiniteDimensional k Λ]
    (T : ModuleCat.{u} Λ) [FiniteDimensional k T] (hT : IsPartialTilting T 1)
    (hCov : TauCeti.finiteProjectiveModules Λ ≤ isCoresolvedOneBy (TauCeti.additiveClosure T)) :
    let : IsArtinianRing Λ := IsArtinianRing.of_finite k Λ
    let : IsArtinian Λ T := isArtinian_of_tower k (inferInstance : IsArtinian k T)
    indecSummandCount T = simpleIsoClassCount Λ := by
  classical
  have : IsArtinianRing Λ := IsArtinianRing.of_finite k Λ
  have : IsNoetherianRing Λ := inferInstance
  have : Module.Finite Λ T := Module.Finite.of_restrictScalars_finite k Λ T
  have : IsNoetherian Λ T := isNoetherian_of_tower k inferInstance
  have : IsArtinian Λ T := isArtinian_of_tower k inferInstance
  set m := indecSummandCount T
  obtain ⟨U, _, _, hUind, hUnoniso, hUret, hUex, _, _, _⟩ := exists_dedup_indecomposables_card T
  change Fin m → ModuleCat.{u} Λ at U
  have ⟨_, hTT⟩ := (isPartialTilting_one_iff.{u}).mp hT
  let inv := coresolutionInvariant (k := k) T hTT hCov U
  let F : ExactK0.{u} (TauCeti.finiteProjectiveModulesExactStructure Λ) →ₗ[ℤ] (Fin m → ℤ) :=
    (ExactK0.lift inv).toIntLinearMap
  have hUmem : ∀ j : Fin m, TauCeti.additiveClosure T (U j) := fun j ↦
    (TauCeti.additiveClosure T).prop_of_retract (hUret j).some (TauCeti.additiveClosure_self T)
  let pres : ∀ j : Fin m, ∃ (Q₀ Q₁ : (TauCeti.finiteProjectiveModules Λ).FullSubcategory)
      (S : ShortComplex (ModuleCat.{u} Λ)),
      S.ShortExact ∧ S.X₁ = Q₁.obj ∧ S.X₂ = Q₀.obj ∧ S.X₃ = U j := fun j ↦ by
    have : FiniteDimensional k (U j) := finiteDimensional_of_additiveClosure (hUmem j)
    have : Module.Finite Λ (U j) := Module.Finite.of_restrictScalars_finite k Λ (U j)
    obtain ⟨d, π, hπ⟩ := Module.Finite.exists_fin' Λ (U j)
    have hpd0 : HasProjectiveDimensionLE (ModuleCat.of Λ (LinearMap.ker π)) 0 :=
      (LinearMap.hasProjectiveDimensionLE_succ_iff_ker hπ 0).mp (hT.of_retract (hUret j).some).1
    have hproj1 : Module.Projective Λ (LinearMap.ker π) :=
      (IsProjective.iff_projective (R := Λ) _).mpr
        ((projective_iff_hasProjectiveDimensionLE_zero _).mpr hpd0)
    exact ⟨⟨_, TauCeti.finiteProjectiveModules_iff.mpr ⟨inferInstance, inferInstance⟩⟩,
      ⟨_, TauCeti.finiteProjectiveModules_iff.mpr ⟨inferInstance, hproj1⟩⟩,
      π.shortComplexKer, π.shortExact_shortComplexKer hπ, rfl, rfl, rfl⟩
  let Q₀ : Fin m → (TauCeti.finiteProjectiveModules Λ).FullSubcategory := fun j ↦ (pres j).choose
  let Q₁ : Fin m → (TauCeti.finiteProjectiveModules Λ).FullSubcategory :=
    fun j ↦ (pres j).choose_spec.choose
  let S_Q : Fin m → ShortComplex (ModuleCat.{u} Λ) :=
    fun j ↦ (pres j).choose_spec.choose_spec.choose
  have hS_Q : ∀ j, (S_Q j).ShortExact ∧ (S_Q j).X₁ = (Q₁ j).obj ∧
      (S_Q j).X₂ = (Q₀ j).obj ∧ (S_Q j).X₃ = U j :=
    fun j ↦ (pres j).choose_spec.choose_spec.choose_spec
  let x : Fin m → ExactK0.{u} (TauCeti.finiteProjectiveModulesExactStructure Λ) :=
    fun j ↦ ExactK0.of (Q₀ j) - ExactK0.of (Q₁ j)
  have hinv_eq : ∀ (P : (TauCeti.finiteProjectiveModules Λ).FullSubcategory)
      (S : ShortComplex (ModuleCat.{u} Λ)), S.ShortExact → S.X₁ = P.obj →
      TauCeti.additiveClosure T S.X₂ → TauCeti.additiveClosure T S.X₃ →
      [IsArtinian Λ S.X₂] → [IsArtinian Λ S.X₃] → ∀ (i : Fin m),
        F (ExactK0.of P) i = (TauCeti.indecomposableMultiplicity Λ S.X₂ (U i) : ℤ) -
          (TauCeti.indecomposableMultiplicity Λ S.X₃ (U i) : ℤ) := by
    intro P S hS hSP h2 h3 _ _ i
    change ExactK0.lift inv (ExactK0.of P) i = _
    rw [ExactK0.lift_of]
    let c := coresolutionWitness hCov P
    have hc := coresolutionWitness_spec hCov P
    obtain ⟨ebip⟩ :=
      biproduct_eq_of_coresolution_pair hTT hc.1 hS hc.2.1 hSP hc.2.2.1 hc.2.2.2 h2 h3
    have : IsNoetherian Λ c.X₂ := isNoetherian_of_additiveClosure (k := k) hc.2.2.1
    have : IsArtinian Λ c.X₂ := isArtinian_of_additiveClosure (k := k) hc.2.2.1
    have : IsNoetherian Λ c.X₃ := isNoetherian_of_additiveClosure (k := k) hc.2.2.2
    have : IsArtinian Λ c.X₃ := isArtinian_of_additiveClosure (k := k) hc.2.2.2
    have : IsNoetherian Λ S.X₂ := isNoetherian_of_additiveClosure (k := k) h2
    have : IsNoetherian Λ S.X₃ := isNoetherian_of_additiveClosure (k := k) h3
    have hmul := TauCeti.indecomposableMultiplicity_eq_of_linearEquiv (N := U i) ebip.toLinearEquiv
    rw [indecomposableMultiplicity_biprod, indecomposableMultiplicity_biprod] at hmul
    change (TauCeti.indecomposableMultiplicity Λ (coresolutionWitness hCov P).X₂ (U i) : ℤ) -
        (TauCeti.indecomposableMultiplicity Λ (coresolutionWitness hCov P).X₃ (U i) : ℤ) = _
    omega
  have hFx : ∀ j : Fin m, F (x j) = Pi.single j 1 := fun j ↦ by
    obtain ⟨hSQ, hQ1, hQ0, hUj⟩ := hS_Q j
    obtain ⟨S_W, hSW, hSW1, hW2, hW3⟩ :=
      (isCoresolvedOneBy_iff_exists_eq (TauCeti.additiveClosure T) (Q₁ j).obj).mp
        (hCov (Q₁ j).obj (Q₁ j).property)
    let u : (S_Q j).X₁ ⟶ S_W.X₂ := eqToHom (hQ1.trans hSW1.symm) ≫ S_W.f
    let sq := IsPushout.of_hasPushout (S_Q j).f u
    have hUmem' : TauCeti.additiveClosure T (S_Q j).X₃ := hUj ▸ hUmem j
    obtain ⟨eSplit⟩ := iso_biprod_of_shortExact_of_ext_zero (TauCeti.shortExact_cobaseChange hSQ sq)
      (ext_eq_zero_of_additiveClosure hTT hUmem' hW2)
    let Z : ModuleCat.{u} Λ := pushout (S_Q j).f u
    have hZmem : TauCeti.additiveClosure T Z :=
      (TauCeti.additiveClosure T).prop_of_iso eSplit.symm
        (TauCeti.additiveClosure_biprod hW2 hUmem')
    have hSW' : (ShortComplex.mk u S_W.g (by simp [u, S_W.zero])).ShortExact :=
      ShortComplex.shortExact_of_iso
        (ShortComplex.isoMk (eqToIso (hSW1.trans hQ1.symm)) (Iso.refl _) (Iso.refl _)
          (by simp [u]) (by simp)) hSW
    have : IsNoetherian Λ S_W.X₂ := isNoetherian_of_additiveClosure (k := k) hW2
    have : IsArtinian Λ S_W.X₂ := isArtinian_of_additiveClosure (k := k) hW2
    have : IsArtinian Λ S_W.X₃ := isArtinian_of_additiveClosure (k := k) hW3
    have : IsNoetherian Λ Z := isNoetherian_of_additiveClosure (k := k) hZmem
    have : IsArtinian Λ Z := isArtinian_of_additiveClosure (k := k) hZmem
    ext i
    rw [map_sub, Pi.sub_apply, hinv_eq (Q₀ j) _ (TauCeti.shortExact_cobaseChange hSW' sq.flip)
        hQ0 hZmem hW3 i, hinv_eq (Q₁ j) S_W hSW hSW1 hW2 hW3 i]
    have hZmul : TauCeti.indecomposableMultiplicity Λ Z (U i) =
        TauCeti.indecomposableMultiplicity Λ S_W.X₂ (U i) +
          TauCeti.indecomposableMultiplicity Λ (U j) (U i) := by
      rw [TauCeti.indecomposableMultiplicity_eq_of_linearEquiv
          (eSplit ≪≫ eqToIso (congrArg (S_W.X₂ ⊞ ·) hUj) ≪≫ biprodIsoProd _ _).toLinearEquiv,
        TauCeti.indecomposableMultiplicity_prod]
    have hUite := TauCeti.indecomposableMultiplicity_eq_ite
      (fun a ↦ (TauCeti.indecomposable_iff_isIndecomposableModule _).mp (hUind a))
      (fun a b hab ↦ ⟨fun e ↦ hUnoniso hab ⟨e.toModuleIso⟩⟩) i j
    change (TauCeti.indecomposableMultiplicity Λ Z (U i) : ℤ) - _ - _ = _
    rcases eq_or_ne j i with rfl | hji
    · simp [hZmul, hUite]
    · have hij : i ≠ j := hji.symm
      simp [hZmul, hUite, hji, hij]
  have hx_lin : LinearIndependent ℤ x := by
    rw [Fintype.linearIndependent_iff]; intro c hc j
    have hFc := congrArg (fun z ↦ F z j) hc
    simp only [map_sum, map_zsmul, map_zero, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Pi.zero_apply, hFx] at hFc
    simpa [Pi.single_apply] using hFc
  have hres_biprod : ∀ (N : ℕ) (idx : Fin N → Fin m),
      ∃ (K F : (TauCeti.finiteProjectiveModules Λ).FullSubcategory)
        (f : K.obj ⟶ F.obj) (g : F.obj ⟶ ⨁ fun t : Fin N ↦ U (idx t)) (h0 : f ≫ g = 0),
        (ShortComplex.mk f g h0).ShortExact ∧
        ExactK0.of F - ExactK0.of K ∈ Submodule.span ℤ (Set.range x) := fun N ↦ by
    induction N with
    | zero =>
      intro idx
      let Z : (TauCeti.finiteProjectiveModules Λ).FullSubcategory :=
        ⟨0, (TauCeti.finiteProjectiveModules Λ).prop_zero⟩
      let S := ShortComplex.mk (𝟙 (0 : ModuleCat.{u} Λ))
        (0 : (0 : ModuleCat.{u} Λ) ⟶ ⨁ fun t : Fin 0 ↦ U (idx t)) (by simp)
      have hS := (ShortComplex.Splitting.ofIsIsoOfIsZero S inferInstance
        (TauCeti.isZero_biproduct_of_isEmpty _)).shortExact
      exact ⟨Z, Z, 𝟙 _, 0, by simp, hS, by simp⟩
    | succ N ih =>
      intro idx
      obtain ⟨K', F', f', g', h0', hS', hmem'⟩ := ih fun t : Fin N ↦ idx t.castSucc
      obtain ⟨hSQ, hQ1, hQ0, hUj⟩ := hS_Q (idx (Fin.last N))
      obtain ⟨eSum⟩ := biproduct_fin_succ_iso fun t : Fin (N + 1) ↦ U (idx t)
      let S_bip := (ShortComplex.mk f' g' h0').biprod (S_Q (idx (Fin.last N)))
      let eK : K'.obj ⊞ (Q₁ (idx (Fin.last N))).obj ≅ S_bip.X₁ :=
        biprod.mapIso (Iso.refl K'.obj) (eqToIso hQ1.symm)
      let eF : F'.obj ⊞ (Q₀ (idx (Fin.last N))).obj ≅ S_bip.X₂ :=
        biprod.mapIso (Iso.refl F'.obj) (eqToIso hQ0.symm)
      let eOut : S_bip.X₃ ≅ ⨁ fun t : Fin (N + 1) ↦ U (idx t) :=
        biprod.mapIso (Iso.refl _) (eqToIso hUj) ≪≫ eSum
      let K : (TauCeti.finiteProjectiveModules Λ).FullSubcategory :=
        ⟨K'.obj ⊞ (Q₁ (idx (Fin.last N))).obj, (TauCeti.finiteProjectiveModules Λ)
          |>.prop_biprod_of_isClosedUnderBinaryProducts K'.property (Q₁ _).property⟩
      let F_mod : (TauCeti.finiteProjectiveModules Λ).FullSubcategory :=
        ⟨F'.obj ⊞ (Q₀ (idx (Fin.last N))).obj, (TauCeti.finiteProjectiveModules Λ)
          |>.prop_biprod_of_isClosedUnderBinaryProducts F'.property (Q₀ _).property⟩
      let f_out : K.obj ⟶ F_mod.obj := eK.hom ≫ S_bip.f ≫ eF.inv
      let g_out : F_mod.obj ⟶ ⨁ fun t : Fin (N + 1) ↦ U (idx t) :=
        eF.hom ≫ S_bip.g ≫ eOut.hom
      have h0_out : f_out ≫ g_out = 0 := by
        dsimp only [f_out, g_out]
        rw [Category.assoc, Category.assoc, eF.inv_hom_id_assoc, S_bip.zero_assoc, zero_comp,
          comp_zero]
      refine ⟨K, F_mod, f_out, g_out, h0_out, ShortComplex.shortExact_of_iso
        (ShortComplex.isoMk (S₁ := S_bip) (S₂ := ShortComplex.mk f_out g_out h0_out)
          eK.symm eF.symm eOut
          (by dsimp [f_out]; rw [← Category.assoc, eK.inv_hom_id, Category.id_comp])
          (by dsimp [g_out]; rw [← Category.assoc, eF.inv_hom_id, Category.id_comp]))
        (hS'.biprod hSQ), ?_⟩
      dsimp only [F_mod, K]
      rw [exactK0_biprod_finiteProjective F' _, exactK0_biprod_finiteProjective K' _]
      rw [show (ExactK0.of F' + ExactK0.of (Q₀ (idx (Fin.last N)))) -
          (ExactK0.of K' + ExactK0.of (Q₁ (idx (Fin.last N)))) =
          (ExactK0.of F' - ExactK0.of K') + x (idx (Fin.last N)) by dsimp [x]; abel]
      exact Submodule.add_mem _ hmem' (Submodule.subset_span (Set.mem_range_self _))
  have hres_addT : ∀ V : ModuleCat.{u} Λ, TauCeti.additiveClosure T V →
      ∃ (K F : (TauCeti.finiteProjectiveModules Λ).FullSubcategory)
        (f : K.obj ⟶ F.obj) (g : F.obj ⟶ V) (h0 : f ≫ g = 0),
        (ShortComplex.mk f g h0).ShortExact ∧
        ExactK0.of F - ExactK0.of K ∈ Submodule.span ℤ (Set.range x) := fun V hV ↦ by
    have : IsArtinian Λ V := isArtinian_of_additiveClosure (k := k) hV
    obtain ⟨N, Y, hYind, ⟨eV⟩⟩ := TauCeti.exists_indecomposable_iso_biproduct V
    have hYex : ∀ t : Fin N, ∃ j : Fin m, Nonempty (Y t ≅ U j) := fun t ↦ by
      have hYt_ret : Retract (Y t) V :=
        ⟨biproduct.ι Y t ≫ eV.inv, eV.hom ≫ biproduct.π Y t, by simp⟩
      obtain ⟨rT⟩ := retract_of_indecomposable_mem_additiveClosure (hYind t)
        ((TauCeti.additiveClosure T).prop_of_retract hYt_ret hV)
      exact hUex (Y t) rT (hYind t)
    choose idx hidx using hYex
    let eVU : V ≅ ⨁ fun t : Fin N ↦ U (idx t) := eV ≪≫ biproduct.mapIso fun t ↦ (hidx t).some
    obtain ⟨K, F_mod, f, g, h0, hS, hmem⟩ := hres_biprod N idx
    exact ⟨K, F_mod, f, g ≫ eVU.inv, by simp [reassoc_of% h0], ShortComplex.shortExact_of_iso
      (ShortComplex.isoMk (S₁ := ShortComplex.mk f g h0)
        (S₂ := ShortComplex.mk f (g ≫ eVU.inv) (by simp [reassoc_of% h0]))
        (Iso.refl _) (Iso.refl _) eVU.symm (by simp) (by simp)) hS, hmem⟩
  have hx_span : Submodule.span ℤ (Set.range x) = ⊤ := by
    rw [eq_top_iff]; intro z _
    induction z using ExactK0.induction_on with
    | zero => exact Submodule.zero_mem _
    | of P =>
      obtain ⟨S_P, hSP, hP1, hV₀, hV₁⟩ :=
        (isCoresolvedOneBy_iff_exists_eq (TauCeti.additiveClosure T) P.obj).mp
          (hCov P.obj P.property)
      obtain ⟨K₀, F₀, f₀, g₀, h0₀, hS₀, hmem₀⟩ := hres_addT S_P.X₂ hV₀
      obtain ⟨K₁, F₁, f₁, g₁, h0₁, hS₁, hmem₁⟩ := hres_addT S_P.X₃ hV₁
      have : Module.Projective Λ F₁.obj := (TauCeti.finiteProjectiveModules_iff.mp F₁.property).2
      have : Module.Projective Λ F₀.obj := (TauCeti.finiteProjectiveModules_iff.mp F₀.property).2
      obtain ⟨φ, ψ, hφψ, hSh⟩ := exists_horseshoe_lift
        (shortExact_replace_X₁_X₃ hSP (eqToIso hP1.symm) (Iso.refl _)) hS₁
      let PF₁ : (TauCeti.finiteProjectiveModules Λ).FullSubcategory :=
        ⟨P.obj ⊞ F₁.obj, (TauCeti.finiteProjectiveModules Λ)
          |>.prop_biprod_of_isClosedUnderBinaryProducts P.property F₁.property⟩
      have : Module.Projective Λ PF₁.obj := (TauCeti.finiteProjectiveModules_iff.mp PF₁.property).2
      obtain ⟨eSch⟩ := schanuel_biproduct_iso_of_shortExact hS₀ hSh
      let K₀PF₁ : (TauCeti.finiteProjectiveModules Λ).FullSubcategory :=
        ⟨K₀.obj ⊞ PF₁.obj, (TauCeti.finiteProjectiveModules Λ)
          |>.prop_biprod_of_isClosedUnderBinaryProducts K₀.property PF₁.property⟩
      let F₀K₁ : (TauCeti.finiteProjectiveModules Λ).FullSubcategory :=
        ⟨F₀.obj ⊞ K₁.obj, (TauCeti.finiteProjectiveModules Λ)
          |>.prop_biprod_of_isClosedUnderBinaryProducts F₀.property K₁.property⟩
      have hK0eq :
          (ExactK0.of K₀PF₁ : ExactK0.{u} (TauCeti.finiteProjectiveModulesExactStructure Λ)) =
            ExactK0.of F₀K₁ :=
        ExactK0.of_congr ((TauCeti.finiteProjectiveModules Λ).fullyFaithfulι.preimageIso eSch)
      dsimp only [K₀PF₁, F₀K₁, PF₁] at hK0eq
      rw [exactK0_biprod_finiteProjective K₀ PF₁, exactK0_biprod_finiteProjective P F₁,
        exactK0_biprod_finiteProjective F₀ K₁] at hK0eq
      have hP_eq :
          (ExactK0.of P : ExactK0.{u} (TauCeti.finiteProjectiveModulesExactStructure Λ)) =
            (ExactK0.of F₀ - ExactK0.of K₀) - (ExactK0.of F₁ - ExactK0.of K₁) := by
        rw [eq_sub_iff_add_eq, eq_sub_iff_add_eq]
        calc ExactK0.of P + (ExactK0.of F₁ - ExactK0.of K₁) + ExactK0.of K₀
            = (ExactK0.of K₀ + (ExactK0.of P + ExactK0.of F₁)) - ExactK0.of K₁ := by abel
          _ = (ExactK0.of F₀ + ExactK0.of K₁) - ExactK0.of K₁ := by rw [hK0eq]
          _ = ExactK0.of F₀ := by abel
      rw [hP_eq]; exact Submodule.sub_mem _ hmem₀ hmem₁
    | add a b ha hb => exact Submodule.add_mem _ (ha trivial) (hb trivial)
    | neg a ha => exact Submodule.neg_mem _ (ha trivial)
  obtain ⟨P_fam, hPind, hPnoniso, hPexh⟩ := exists_exhaustive_indecomp_proj_family Λ
  have h1 := Module.finrank_eq_card_basis (Module.Basis.mk hx_lin hx_span.ge)
  have h2 := Module.finrank_eq_card_basis
    (TauCeti.indecomposableProjectiveClassBasis P_fam hPind hPnoniso hPexh)
  simpa using h1.symm.trans h2

/-- **Bongartz's rank bound** for classical partial tilting modules: any finite-dimensional
partial `1`-tilting `Λ`-module `T` satisfies `indecSummandCount T ≤ simpleIsoClassCount Λ`. -/
theorem indecSummandCount_le_simpleIsoClassCount_of_isPartialTilting
    {k Λ : Type u} [Field k] [Ring Λ] [Algebra k Λ] [FiniteDimensional k Λ]
    (T : ModuleCat.{u} Λ) [FiniteDimensional k T] (hT : IsPartialTilting T 1) :
    let : IsArtinianRing Λ := IsArtinianRing.of_finite k Λ
    let : IsArtinian Λ T := isArtinian_of_tower k (inferInstance : IsArtinian k T)
    indecSummandCount T ≤ simpleIsoClassCount Λ := by
  have : IsArtinianRing Λ := IsArtinianRing.of_finite k Λ
  have : Module.Finite Λ T := Module.Finite.of_restrictScalars_finite k Λ T
  have : IsNoetherian Λ T := isNoetherian_of_tower k inferInstance
  have : IsArtinian Λ T := isArtinian_of_tower k inferInstance
  obtain ⟨E, hEfin, hTE, hCov⟩ := exists_bongartz_completion (k := k) T hT
  have : FiniteDimensional k ↥(T ⊞ E) :=
    (finDimProp_iff k Λ (T ⊞ E)).mp
      ((finDimProp k Λ).prop_biprod_of_isClosedUnderBinaryProducts
        ((finDimProp_iff k Λ T).mpr inferInstance) ((finDimProp_iff k Λ E).mpr hEfin))
  have : Module.Finite Λ ↥(T ⊞ E) := Module.Finite.of_restrictScalars_finite k Λ ↥(T ⊞ E)
  have : IsNoetherian Λ ↥(T ⊞ E) := isNoetherian_of_tower k inferInstance
  have : IsArtinian Λ ↥(T ⊞ E) := isArtinian_of_tower k inferInstance
  have hle : indecSummandCount T ≤ indecSummandCount (T ⊞ E) :=
    indecSummandCount_le_of_retract (Retract.mk biprod.inl biprod.fst (by simp))
  rw [indecSummandCount_eq_simpleIsoClassCount_of_coresolved (k := k) (T ⊞ E) hTE hCov] at hle
  exact hle

/-- **Characterization of classical `1`-tilting modules by summand count**: a finite-dimensional
partial `1`-tilting `Λ`-module `T` coresolves all finitely generated projectives in length `1` if
and only if `indecSummandCount T = simpleIsoClassCount Λ`. -/
theorem coresolved_iff_indecSummandCount_eq_of_isPartialTilting
    {k Λ : Type u} [Field k] [Ring Λ] [Algebra k Λ] [FiniteDimensional k Λ]
    (T : ModuleCat.{u} Λ) [FiniteDimensional k T] (hT : IsPartialTilting T 1) :
    let : IsArtinianRing Λ := IsArtinianRing.of_finite k Λ
    let : IsArtinian Λ T := isArtinian_of_tower k (inferInstance : IsArtinian k T)
    TauCeti.finiteProjectiveModules Λ ≤ isCoresolvedOneBy (TauCeti.additiveClosure T) ↔
      indecSummandCount T = simpleIsoClassCount Λ := by
  have : IsArtinianRing Λ := IsArtinianRing.of_finite k Λ
  have : Module.Finite Λ T := Module.Finite.of_restrictScalars_finite k Λ T
  have : IsNoetherian Λ T := isNoetherian_of_tower k inferInstance
  have : IsArtinian Λ T := isArtinian_of_tower k inferInstance
  refine ⟨fun hCov ↦
    indecSummandCount_eq_simpleIsoClassCount_of_coresolved (k := k) T hT hCov, fun heq ↦ ?_⟩
  obtain ⟨E, hEfin, hTE, hCov⟩ := exists_bongartz_completion (k := k) T hT
  have : FiniteDimensional k ↥(T ⊞ E) :=
    (finDimProp_iff k Λ (T ⊞ E)).mp
      ((finDimProp k Λ).prop_biprod_of_isClosedUnderBinaryProducts
        ((finDimProp_iff k Λ T).mpr inferInstance) ((finDimProp_iff k Λ E).mpr hEfin))
  have : Module.Finite Λ ↥(T ⊞ E) := Module.Finite.of_restrictScalars_finite k Λ ↥(T ⊞ E)
  have : IsNoetherian Λ ↥(T ⊞ E) := isNoetherian_of_tower k inferInstance
  have : IsArtinian Λ ↥(T ⊞ E) := isArtinian_of_tower k inferInstance
  have hcount : indecSummandCount (T ⊞ E) = indecSummandCount T := by
    rw [indecSummandCount_eq_simpleIsoClassCount_of_coresolved (k := k) (T ⊞ E) hTE hCov, heq]
  obtain ⟨X, _, _, hXind, hXnoniso, hXret, _, _, _, _⟩ := exists_dedup_indecomposables_card T
  obtain ⟨W, _, _, hWind, _, hWret, hWex, _, _, hWadd⟩ := exists_dedup_indecomposables_card (T ⊞ E)
  have hW_in_X : ∀ l, ∃ i, Nonempty (W l ≅ X i) := by
    by_contra hnot; push Not at hnot; obtain ⟨l₀, hl₀⟩ := hnot
    let Z : Fin (indecSummandCount T + 1) → ModuleCat.{u} Λ := Fin.snoc X (W l₀)
    have hZ_last : Z (Fin.last (indecSummandCount T)) = W l₀ := by simp [Z]
    have hZ_cast : ∀ j : Fin (indecSummandCount T), Z j.castSucc = X j := fun j ↦ by simp [Z]
    have hZ_ind : ∀ a, Indecomposable (Z a) :=
      Fin.lastCases (hZ_last.symm ▸ hWind l₀) fun i ↦ (hZ_cast i).symm ▸ hXind i
    have hZ_noniso : Pairwise fun a b ↦ ¬ Nonempty (Z a ≅ Z b) := by
      intro a b hab ⟨e⟩
      refine Fin.lastCases (fun b hb e' ↦ ?_) (fun a' b hb e' ↦ ?_) a b hab e
      · refine Fin.lastCases (fun hb' _ ↦ hb' rfl) (fun j _ e'' ↦ ?_) b hb e'
        exact (hl₀ j).false (eqToIso hZ_last.symm ≪≫ e'' ≪≫ eqToIso (hZ_cast j))
      · refine Fin.lastCases (fun _ e'' ↦ ?_) (fun j hne e'' ↦ ?_) b hb e'
        · exact (hl₀ a').false (eqToIso hZ_last.symm ≪≫ e''.symm ≪≫ eqToIso (hZ_cast a'))
        · exact hXnoniso (fun h ↦ hne (congrArg Fin.castSucc h))
            ⟨eqToIso (hZ_cast a').symm ≪≫ e'' ≪≫ eqToIso (hZ_cast j)⟩
    have hZ_ret : ∀ a, Retract (Z a) (T ⊞ E) :=
      Fin.lastCases ((Retract.mk (eqToHom hZ_last) (eqToHom hZ_last.symm)
          (by simp)).trans (hWret l₀).some)
        fun i ↦ (Retract.mk (eqToHom (hZ_cast i)) (eqToHom (hZ_cast i).symm) (by simp)).trans
          ((hXret i).some.trans (Retract.mk biprod.inl biprod.fst (by simp)))
    choose f hf using fun a ↦ hWex (Z a) (hZ_ret a) (hZ_ind a)
    have hfinj : Function.Injective f := fun a b hab ↦ by
      by_contra hne
      exact hZ_noniso hne ⟨(hf a).some ≪≫ eqToIso (congrArg W hab) ≪≫ (hf b).some.symm⟩
    have hle := Fintype.card_le_of_injective f hfinj
    simp only [Fintype.card_fin] at hle; omega
  have hbW_mem_T : TauCeti.additiveClosure T (biproduct W) :=
    (TauCeti.additiveClosure T).prop_of_isLimit (biproduct.isLimit W) fun ⟨l⟩ ↦ by
      obtain ⟨i, ⟨e⟩⟩ := hW_in_X l
      exact (TauCeti.additiveClosure T).prop_of_iso e.symm
        ((TauCeti.additiveClosure T).prop_of_retract
          (hXret i).some (TauCeti.additiveClosure_self T))
  have hTE_le_T : TauCeti.additiveClosure (T ⊞ E) ≤ TauCeti.additiveClosure T := by
    rw [← hWadd]; exact TauCeti.additiveClosure_le_iff.mpr hbW_mem_T
  exact hCov.trans (isCoresolvedOneBy_mono hTE_le_T)

end BongartzBoundPartialTilting

/-! ### 3. Annihilator Reduction and Bongartz's Bound for $\tau$-Rigid Modules -/

section BongartzBoundTauRigid

private noncomputable def oppToBaseEquiv (k B : Type u) [Field k] [Ring B] [Algebra k B]
    (L : ModuleCat.{u} Bᵐᵒᵖ) (eL : L ≃ₗ[Bᵐᵒᵖ] Bᵐᵒᵖ) : L ≃ₗ[k] B where
  toFun x := (eL x).unop
  invFun b := eL.symm (MulOpposite.op b)
  left_inv x := by simp
  right_inv b := by simp
  map_add' x y := by rw [map_add]; rfl
  map_smul' c x := by
    change (eL ((algebraMap k Bᵐᵒᵖ c) • x)).unop = c • (eL x).unop
    rw [eL.map_smul]
    change (eL x).unop * algebraMap k B c = c • (eL x).unop
    rw [← Algebra.commutes, ← Algebra.smul_def]

private def lsmulEnd (k : Type u) {B : Type u} [Field k] [Ring B] [Algebra k B]
    (M : ModuleCat.{u} B) : B →ₗ[k] (M →ₗ[k] M) where
  toFun b :=
    { toFun := fun x ↦ b • x
      map_add' := fun x y ↦ smul_add b x y
      map_smul' := fun c x ↦ by
        change b • (algebraMap k B c • x) = algebraMap k B c • (b • x)
        rw [← mul_smul, ← Algebra.commutes, mul_smul] }
  map_add' b₁ b₂ := LinearMap.ext fun x ↦ add_smul b₁ b₂ x
  map_smul' c b := LinearMap.ext fun x ↦ by
    change (c • b) • x = algebraMap k B c • (b • x)
    rw [Algebra.smul_def, mul_smul]

private noncomputable def traceToDual (k : Type u) {B : Type u} [Field k] [Ring B] [Algebra k B]
    (M : ModuleCat.{u} B) (L : ModuleCat.{u} Bᵐᵒᵖ) (eL : L ≃ₗ[Bᵐᵒᵖ] Bᵐᵒᵖ) :
    (M →ₗ[k] M) →ₗ[B] finDimDualLeft k L :=
  let eOpp := oppToBaseEquiv k B L eL
  let eQ : finDimDualLeft k L ≃ₗ[k] Module.Dual k B :=
    (finDimDualLeftEquiv k L).trans (LinearEquiv.dualMap eOpp.symm)
  { toFun := fun f ↦ eQ.symm ((LinearMap.trace k M).comp
      ((LinearMap.llcomp k M M M f).comp (lsmulEnd k M)))
    map_add' := fun f g ↦ eQ.injective <| by
      ext b
      simp only [eQ, LinearEquiv.apply_symm_apply, map_add, LinearMap.add_apply,
        LinearMap.coe_comp, Function.comp_apply]
    map_smul' := fun a f ↦ eQ.injective <| by
      ext b
      dsimp only [RingHom.id_apply]
      have hL : eQ (eQ.symm ((LinearMap.trace k M).comp
          ((LinearMap.llcomp k M M M (a • f)).comp (lsmulEnd k M)))) b =
          LinearMap.trace k M ((a • f) ∘ₗ lsmulEnd k M b) := by
        rw [LinearEquiv.apply_symm_apply]; rfl
      have hop : MulOpposite.op a • eOpp.symm b = eOpp.symm (b * a) := by
        apply eL.injective; rw [eL.map_smul]
        change MulOpposite.op a * eL (eL.symm (MulOpposite.op b)) =
          eL (eL.symm (MulOpposite.op (b * a)))
        simp [MulOpposite.op_mul]
      have hR : eQ (a • eQ.symm ((LinearMap.trace k M).comp
          ((LinearMap.llcomp k M M M f).comp (lsmulEnd k M)))) b =
          LinearMap.trace k M (f ∘ₗ lsmulEnd k M (b * a)) := by
        have h1 : eQ (a • eQ.symm ((LinearMap.trace k M).comp
            ((LinearMap.llcomp k M M M f).comp (lsmulEnd k M)))) b =
            finDimDualLeftEquiv k L (a • eQ.symm ((LinearMap.trace k M).comp
              ((LinearMap.llcomp k M M M f).comp (lsmulEnd k M)))) (eOpp.symm b) := rfl
        rw [h1, finDimDualLeftEquiv_smul, hop]
        have hR' : eQ (eQ.symm ((LinearMap.trace k M).comp
            ((LinearMap.llcomp k M M M f).comp (lsmulEnd k M)))) (b * a) =
            LinearMap.trace k M (f ∘ₗ lsmulEnd k M (b * a)) := by
          rw [LinearEquiv.apply_symm_apply]; rfl
        exact hR'
      rw [hL, hR]
      have hmul1 : (a • f) ∘ₗ lsmulEnd k M b = lsmulEnd k M a ∘ₗ (f ∘ₗ lsmulEnd k M b) := by
        ext x; rfl
      have hmul2 : f ∘ₗ lsmulEnd k M (b * a) = (f ∘ₗ lsmulEnd k M b) ∘ₗ lsmulEnd k M a := by
        ext x; change f ((b * a) • x) = f (b • (a • x)); rw [mul_smul]
      rw [hmul1, hmul2]
      exact LinearMap.trace_mul_comm k (lsmulEnd k M a) (f ∘ₗ lsmulEnd k M b) }

private lemma oppDual_traceToDual_apply {k B : Type u} [Field k] [Ring B] [Algebra k B]
    (M : ModuleCat.{u} B) (L : ModuleCat.{u} Bᵐᵒᵖ) (eL : L ≃ₗ[Bᵐᵒᵖ] Bᵐᵒᵖ)
    (f : M →ₗ[k] M) (b : B) :
    ((finDimDualLeftEquiv k L).trans
        (LinearEquiv.dualMap (oppToBaseEquiv k B L eL).symm))
      (traceToDual k M L eL f) b = LinearMap.trace k M (f ∘ₗ lsmulEnd k M b) := by
  let eQ : finDimDualLeft k L ≃ₗ[k] Module.Dual k B :=
    (finDimDualLeftEquiv k L).trans (LinearEquiv.dualMap (oppToBaseEquiv k B L eL).symm)
  exact congrArg (fun φ ↦ φ b) (LinearEquiv.apply_symm_apply eQ _)

private lemma surjective_traceToDual {k B : Type u} [Field k] [Ring B] [Algebra k B]
    [FiniteDimensional k B] (M : ModuleCat.{u} B) [FiniteDimensional k M]
    (hfaith : ∀ b : B, (∀ x : M, b • x = 0) → b = 0)
    (L : ModuleCat.{u} Bᵐᵒᵖ) (eL : L ≃ₗ[Bᵐᵒᵖ] Bᵐᵒᵖ) :
    Function.Surjective (traceToDual k M L eL) := by
  let eQ : finDimDualLeft k L ≃ₗ[k] Module.Dual k B :=
    (finDimDualLeftEquiv k L).trans (LinearEquiv.dualMap (oppToBaseEquiv k B L eL).symm)
  let Φ := traceToDual k M L eL
  let W : Submodule k (Module.Dual k B) :=
    (LinearMap.range (Φ.restrictScalars k)).map eQ.toLinearMap
  by_contra hnot
  have hW_ne : W ≠ ⊤ := fun htop ↦ hnot fun q ↦ by
    obtain ⟨q', ⟨f, hf⟩, hqq'⟩ := htop ▸ (Submodule.mem_top : eQ q ∈ ⊤)
    exact ⟨f, eQ.injective ((congrArg eQ hf).trans hqq')⟩
  have hex : ∃ η : Module.Dual k B, η ∉ W := by
    by_contra h; push Not at h; exact hW_ne (eq_top_iff.mpr fun x _ ↦ h x)
  obtain ⟨η, hη⟩ := hex
  obtain ⟨φ, hφW, hφη⟩ := LinearMap.exists_extend_of_notMem (0 : W →ₗ[k] k) hη 1
  obtain ⟨b, rfl⟩ := (Module.evalEquiv k B).surjective φ
  have htr0 : ∀ f : M →ₗ[k] M, LinearMap.trace k M (f ∘ₗ lsmulEnd k M b) = 0 := fun f ↦ by
    have h0 := LinearMap.congr_fun hφW ⟨eQ (Φ f), ⟨Φ f, ⟨f, rfl⟩, rfl⟩⟩
    dsimp only [LinearMap.comp_apply, Submodule.coe_subtype, LinearMap.zero_apply] at h0
    have hev : (Module.evalEquiv k B b) (eQ (Φ f)) = eQ (Φ f) b := rfl
    rw [hev, oppDual_traceToDual_apply] at h0
    exact h0
  let v := Module.finBasis k M
  have hA : LinearMap.toMatrix v v (lsmulEnd k M b) = 0 :=
    Matrix.ext_iff_trace_mul_left.mpr fun X ↦ by
      have htr := htr0 (Matrix.toLin v v X)
      rw [LinearMap.trace_eq_matrix_trace k v, LinearMap.toMatrix_comp v v v,
        LinearMap.toMatrix_toLin] at htr
      simpa using htr
  have hlsmul0 : lsmulEnd k M b = 0 :=
    (LinearMap.toMatrix v v).injective (hA.trans (map_zero _).symm)
  have hb0 : b = 0 := hfaith b fun x ↦ LinearMap.congr_fun hlsmul0 x
  subst hb0; simp at hφη

/-- Descending a $\tau$-rigid `Λ`-module `M` annihilated by a two-sided ideal `I` to `Λ ⧸ I`
preserves $\tau$-rigidity. -/
theorem isTauRigid_quotModule {k Λ : Type u} [Field k] [Ring Λ] [Algebra k Λ]
    [FiniteDimensional k Λ] (I : Ideal Λ) [I.IsTwoSided] (M : ModuleCat.{u} Λ)
    [FiniteDimensional k M] (hI : Module.IsTorsionBySet Λ M (I : Set Λ))
    (hM : let : Module.Finite Λ M := Module.Finite.of_restrictScalars_finite k Λ M
      IsTauRigid k M) :
    let : FiniteDimensional k (Λ ⧸ I) :=
      Module.Finite.of_surjective (Ideal.Quotient.mkₐ k I).toLinearMap
        fun q ↦ Ideal.Quotient.mk_surjective q
    let : Module.Finite (Λ ⧸ I) (quotModule I M hI) :=
      Module.Finite.of_restrictScalars_finite k (Λ ⧸ I) (quotModule I M hI)
    IsTauRigid k (quotModule I M hI) := by
  dsimp only
  let B := Λ ⧸ I
  let M_B := quotModule I M hI
  have : FiniteDimensional k B :=
    Module.Finite.of_surjective (Ideal.Quotient.mkₐ k I).toLinearMap
      fun q ↦ Ideal.Quotient.mk_surjective q
  have : FiniteDimensional k M_B := finiteDimensional_quotModule I M hI
  have : Module.Finite Λ M := Module.Finite.of_restrictScalars_finite k Λ M
  have : Module.Finite B M_B := Module.Finite.of_restrictScalars_finite k B M_B
  rw [isTauRigid_iff]
  refine (subsingleton_hom_arTranslate_iff_isExtOneSplit_fac (k := k) M_B M_B).mpr ?_
  intro Y_B ⟨⟨r, p, hp⟩, hYfin⟩
  have : FiniteDimensional k Y_B := (finDimProp_iff k B Y_B).mp hYfin
  let F := ModuleCat.restrictScalars (Ideal.Quotient.mk I)
  let Y : ModuleCat.{u} Λ := F.obj Y_B
  have hYfin_k : FiniteDimensional k Y :=
    ({ toFun := fun x ↦ x, invFun := fun x ↦ x, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
       map_add' := fun _ _ ↦ rfl,
       map_smul' := fun c x ↦ ModuleCat.restrictScalars.smul_def (Ideal.Quotient.mk I)
         (algebraMap k Λ c) x } : Y ≃ₗ[k] Y_B).symm.finiteDimensional
  have hYfac : isFinitelyGeneratedByObj M Y := by
    let p' : (⨁ fun _ : Fin r ↦ M : ModuleCat.{u} Λ) ⟶ Y :=
      biproduct.desc fun j ↦ (quotModuleRestrictScalarsIso I M hI).inv ≫
        F.map (biproduct.ι (fun _ : Fin r ↦ M_B) j ≫ p)
    refine ⟨r, p', (ModuleCat.epi_iff_surjective p').mpr fun y ↦ ?_⟩
    obtain ⟨z, hz⟩ := (ModuleCat.epi_iff_surjective p).mp hp (y : Y_B)
    refine ⟨∑ j : Fin r, (biproduct.ι (fun _ : Fin r ↦ M) j).hom
      ((quotModuleRestrictScalarsIso I M hI).hom.hom
        ((biproduct.π (fun _ : Fin r ↦ M_B) j).hom z)), ?_⟩
    have hz_tot : z = ∑ j : Fin r, (biproduct.ι (fun _ : Fin r ↦ M_B) j).hom
        ((biproduct.π (fun _ : Fin r ↦ M_B) j).hom z) := by
      have htot := ConcreteCategory.congr_hom (biproduct.total (f := fun _ : Fin r ↦ M_B)) z
      simpa only [ModuleCat.hom_id, LinearMap.id_apply, ModuleCat.hom_sum, LinearMap.sum_apply,
        ModuleCat.hom_comp, LinearMap.comp_apply] using htot.symm
    change p'.hom (∑ j : Fin r, _) = y
    rw [map_sum]; conv_rhs => rw [← hz, hz_tot, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj := ConcreteCategory.congr_hom (biproduct.ι_desc (f := fun _ : Fin r ↦ M)
      (fun j ↦ (quotModuleRestrictScalarsIso I M hI).inv ≫
        F.map (biproduct.ι (fun _ : Fin r ↦ M_B) j ≫ p)) j)
      ((quotModuleRestrictScalarsIso I M hI).hom.hom
        ((biproduct.π (fun _ : Fin r ↦ M_B) j).hom z))
    change (biproduct.ι (fun _ : Fin r ↦ M) j ≫ p').hom _ = _
    rw [hj]; rfl
  have hsplit_res : IsExtOneSplit (F.obj M_B) Y := isExtOneSplit_of_iso
    (quotModuleRestrictScalarsIso I M hI).symm (Iso.refl Y)
    (((subsingleton_hom_arTranslate_iff_isExtOneSplit_fac (k := k) M M).mp
      ((isTauRigid_iff k M).mp hM)) Y ⟨hYfac, hYfin_k⟩)
  intro S hS hS1 hS3
  let SF := S.map F
  have hSF : SF.ShortExact := by
    have : Mono SF.f := (ModuleCat.mono_iff_injective SF.f).mpr
      ((ModuleCat.mono_iff_injective S.f).mp hS.mono_f)
    have : Epi SF.g := (ModuleCat.epi_iff_surjective SF.g).mpr
      ((ModuleCat.epi_iff_surjective S.g).mp hS.epi_g)
    refine ShortComplex.ShortExact.mk' ?_ inferInstance inferInstance
    rw [ShortComplex.moduleCat_exact_iff]; exact (ShortComplex.moduleCat_exact_iff S).mp hS.exact
  obtain ⟨s', hs'⟩ := hsplit_res SF hSF (congrArg F.obj hS1) (congrArg F.obj hS3)
  let sMap : S.X₃ →ₗ[B] S.X₂ :=
    { toFun := s'.hom
      map_add' := s'.hom.map_add
      map_smul' := fun q x ↦ by
        obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
        exact s'.hom.map_smul r x }
  refine ⟨ModuleCat.ofHom sMap,
    ModuleCat.hom_ext (LinearMap.ext fun x ↦ ConcreteCategory.congr_hom hs' x)⟩

/-- For a finite-dimensional $\tau$-rigid `Λ`-module `M`, its descent `M_B` to the quotient
algebra `B := Λ ⧸ Module.annihilator Λ M` is a classical partial `1`-tilting `B`-module. -/
theorem isPartialTilting_quotModule_annihilator_of_isTauRigid
    {k Λ : Type u} [Field k] [Ring Λ] [Algebra k Λ] [FiniteDimensional k Λ]
    (M : ModuleCat.{u} Λ) [FiniteDimensional k M]
    (hM : let : Module.Finite Λ M := Module.Finite.of_restrictScalars_finite k Λ M
      IsTauRigid k M) :
    IsPartialTilting
      (quotModule (Module.annihilator Λ M) M (Module.isTorsionBySet_annihilator Λ M))
      1 := by
  let I := Module.annihilator Λ M
  let B := Λ ⧸ I
  let M_B := quotModule I M (Module.isTorsionBySet_annihilator Λ M)
  have : FiniteDimensional k B := Module.Finite.of_surjective
    (Ideal.Quotient.mkₐ k I).toLinearMap fun q ↦ Ideal.Quotient.mk_surjective q
  have hMBfin : FiniteDimensional k M_B := finiteDimensional_quotModule I M _
  have : IsArtinianRing B := IsArtinianRing.of_finite k B
  have : IsNoetherianRing B := inferInstance
  have : Module.Finite B M_B := Module.Finite.of_restrictScalars_finite k B M_B
  have hSplitFac : ∀ Y : ModuleCat.{u} B,
      (isFinitelyGeneratedByObj M_B ⊓ finDimProp k B) Y → IsExtOneSplit M_B Y :=
    (subsingleton_hom_arTranslate_iff_isExtOneSplit_fac (k := k) M_B M_B).mp
      ((isTauRigid_iff k M_B).mp (isTauRigid_quotModule I M _ hM))
  have hfaith : ∀ b : B, (∀ x : M_B, b • x = 0) → b = 0 := fun b hb ↦ by
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective b
    rw [Ideal.Quotient.eq_zero_iff_mem, Module.mem_annihilator]
    exact fun m ↦ hb m
  have hEmbedDual : ∀ (L : ModuleCat.{u} Bᵐᵒᵖ) (eL : L ≃ₗ[Bᵐᵒᵖ] Bᵐᵒᵖ),
      ∃ (Q : ModuleCat.{u} B), isFinitelyGeneratedByObj M_B Q ∧ FiniteDimensional k Q ∧
        Injective Q ∧ ∀ Y : ModuleCat.{u} B, FiniteDimensional k Y →
          ∃ (n : ℕ) (f : Y →ₗ[B] (Fin n → Q)), Function.Injective f := fun L eL ↦ by
    have : FiniteDimensional k L := (oppToBaseEquiv k B L eL).symm.finiteDimensional
    have : Module.Projective Bᵐᵒᵖ L := Module.Projective.of_equiv eL.symm
    let Q := finDimDualLeft k L
    have hQfin : FiniteDimensional k Q := inferInstance
    have : Module.Injective B Q := LinearEquiv.moduleInjective_of_dual_projective
      (finDimDualLeftEquiv k L) (fun a q x ↦ finDimDualLeftEquiv_smul k L a q x)
    have hQinj : Injective Q := (Module.injective_iff_injective_object B Q).mp inferInstance
    let v := Module.finBasis k M_B
    let d := Module.finrank k M_B
    let evalB : (M_B →ₗ[k] M_B) →ₗ[B] (Fin d → M_B) :=
      { toFun := fun f j ↦ f (v j), map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    let evalBInv : (Fin d → M_B) →ₗ[B] (M_B →ₗ[k] M_B) :=
      { toFun := fun w ↦
          { toFun := fun x ↦ ∑ j : Fin d, v.repr x j • w j
            map_add' := fun x y ↦ by simp [add_smul, Finset.sum_add_distrib]
            map_smul' := fun c x ↦ by
              simp only [map_smul, Finsupp.smul_apply, smul_eq_mul, Finset.smul_sum]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [mul_comm, mul_smul]; exact smul_comm (v.repr x j) c (w j) }
        map_add' := fun w₁ w₂ ↦ LinearMap.ext fun x ↦ by simp [smul_add, Finset.sum_add_distrib]
        map_smul' := fun b w ↦ LinearMap.ext fun x ↦ by
          simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, Pi.smul_apply,
            Finset.smul_sum, RingHom.id_apply]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [← algebraMap_smul B (v.repr x j), ← mul_smul, Algebra.commutes, mul_smul,
            algebraMap_smul] }
    let π₀ : ModuleCat.of B (Fin d → M_B) ⟶ Q := ModuleCat.ofHom
      (X := ModuleCat.of B (Fin d → M_B)) (Y := Q) ((traceToDual k M_B L eL).comp evalBInv)
    have : Epi π₀ := (ModuleCat.epi_iff_surjective π₀).mpr fun q ↦ by
      obtain ⟨f, rfl⟩ := surjective_traceToDual M_B hfaith L eL q
      refine ⟨evalB f, congrArg (traceToDual k M_B L eL) (v.ext fun j ↦ ?_)⟩
      simp [evalB, evalBInv, v.repr_self, Finsupp.single_apply]
    let eOpp := oppToBaseEquiv k B L eL
    let eQ := (finDimDualLeftEquiv k L).trans (LinearEquiv.dualMap eOpp.symm)
    have heQ : ∀ (a : B) (q : Q) (x : B), eQ (a • q) x = eQ q (x * a) := fun a q x ↦ by
      change finDimDualLeftEquiv k L (a • q) (eOpp.symm x) =
        finDimDualLeftEquiv k L q (eOpp.symm (x * a))
      rw [finDimDualLeftEquiv_smul]; congr 1; apply eL.injective; rw [eL.map_smul]
      change MulOpposite.op a * eL (eL.symm (MulOpposite.op x)) =
        eL (eL.symm (MulOpposite.op (x * a)))
      simp [MulOpposite.op_mul]
    exact ⟨Q, ⟨d, (ModuleCat.biproductIsoPi fun _ : Fin d ↦ M_B).hom ≫ π₀, epi_comp _ _⟩,
      hQfin, hQinj, fun Y _ ↦ eQ.exists_injective_linearMap_pi_of_dual heQ Y⟩
  obtain ⟨Q, hDualFac, hDualFin, hDualInj, hCogen⟩ :=
    hEmbedDual (ModuleCat.of Bᵐᵒᵖ Bᵐᵒᵖ) (LinearEquiv.refl Bᵐᵒᵖ Bᵐᵒᵖ)
  have hpd : HasProjectiveDimensionLE M_B 1 := by
    refine ModuleCat.hasProjectiveDimensionLT_of_subsingleton_ext_finite M_B 2 fun Y hY ↦ ?_
    have : FiniteDimensional k Y := Module.Finite.trans B Y
    obtain ⟨n, f, hf⟩ := hCogen Y this
    let I₀ : ModuleCat.{u} B := ⨁ fun _ : Fin n ↦ Q
    have hI₀_prop : isFinitelyGeneratedByObj M_B I₀ ∧ Injective I₀ := by
      clear f hf
      induction n with
      | zero =>
        have hz : IsZero (⨁ fun _ : Fin 0 ↦ Q : ModuleCat.{u} B) :=
          TauCeti.isZero_biproduct_of_isEmpty _
        exact ⟨(isFinitelyGeneratedByObj M_B).prop_of_isZero hz,
          ⟨fun {_ _} _ _ _ ↦ ⟨0, hz.eq_of_tgt _ _⟩⟩⟩
      | succ n ih =>
        obtain ⟨ih_fac, ih_inj⟩ := ih
        obtain ⟨eSum⟩ := biproduct_fin_succ_iso fun _ : Fin (n + 1) ↦ Q
        have hinj : Injective ((⨁ fun _ : Fin n ↦ Q : ModuleCat.{u} B) ⊞ Q) := ⟨fun u v _ ↦ by
          obtain ⟨g₁, hg₁⟩ := ih_inj.factors (u ≫ biprod.fst) v
          obtain ⟨g₂, hg₂⟩ := hDualInj.factors (u ≫ biprod.snd) v
          exact ⟨biprod.lift g₁ g₂, by apply biprod.hom_ext <;> simp [hg₁, hg₂]⟩⟩
        exact ⟨(isFinitelyGeneratedByObj M_B).prop_of_iso eSum
            ((isFinitelyGeneratedByObj M_B).prop_biprod_of_isClosedUnderBinaryProducts
              ih_fac hDualFac), Injective.of_iso eSum hinj⟩
    let ι : Y ⟶ I₀ := ModuleCat.ofHom (Y := ModuleCat.of B (Fin n → Q)) f ≫
      (ModuleCat.biproductIsoPi fun _ : Fin n ↦ Q).inv
    have : Mono ι :=
      have : Mono (ModuleCat.ofHom (Y := ModuleCat.of B (Fin n → Q)) f) :=
        (ModuleCat.mono_iff_injective _).mpr hf
      mono_comp _ _
    let S := ShortComplex.cokernelSequence ι
    have hS := TauCeti.cokernelSequence_shortExact ι
    have : Injective S.X₂ := hI₀_prop.2
    have hCokExt : ∀ e : Ext.{u} M_B S.X₃ 1, e = 0 :=
      (isExtOneSplit_iff_forall_ext_eq_zero_of_hasExt M_B S.X₃).mp
        (hSplitFac S.X₃ ⟨(isFinitelyGeneratedByObj M_B).prop_of_epi S.g hI₀_prop.1,
          (finDimProp_iff k B S.X₃).mp ((finDimProp k B).prop_of_epi S.g
            ((finDimProp_iff k B I₀).mpr (finiteDimensional_biproduct_const Q n)))⟩)
    refine subsingleton_of_forall_eq 0 fun e ↦ ?_
    obtain ⟨x₁, rfl⟩ := Ext.covariant_sequence_exact₁ M_B hS e (Ext.eq_zero_of_injective _) rfl
    rw [hCokExt x₁, Ext.zero_comp]; rfl
  exact isPartialTilting_one_iff.{u}.mpr ⟨hpd,
    (isExtOneSplit_iff_forall_ext_eq_zero_of_hasExt M_B M_B).mp
      (hSplitFac M_B ⟨isFinitelyGeneratedByObj_self M_B, hMBfin⟩)⟩

/-- Descending a finite-dimensional `Λ`-module annihilated by a two-sided ideal `I` to `Λ ⧸ I`
preserves its indecomposable summand count. -/
theorem indecSummandCount_quotModule {k Λ : Type u} [Field k] [Ring Λ] [Algebra k Λ]
    (I : Ideal Λ) [I.IsTwoSided] (M : ModuleCat.{u} Λ)
    [FiniteDimensional k M] (hI : Module.IsTorsionBySet Λ M (I : Set Λ)) :
    let : IsArtinian Λ M := isArtinian_of_tower k (inferInstance : IsArtinian k M)
    let : FiniteDimensional k (quotModule I M hI) :=
      finiteDimensional_quotModule I M hI
    let : IsArtinian (Λ ⧸ I) (quotModule I M hI) :=
      isArtinian_of_tower k (inferInstance : IsArtinian k (quotModule I M hI))
    indecSummandCount (quotModule I M hI) = indecSummandCount M := by
  dsimp only
  let B := Λ ⧸ I
  let M_B := quotModule I M hI
  have : IsNoetherian Λ M := isNoetherian_of_tower k inferInstance
  have : IsArtinian Λ M := isArtinian_of_tower k inferInstance
  have : FiniteDimensional k M_B := finiteDimensional_quotModule I M hI
  have : IsNoetherian B M_B := isNoetherian_of_tower k inferInstance
  have : IsArtinian B M_B := isArtinian_of_tower k inferInstance
  obtain ⟨X, _, _, hXind, hXnoniso, hXret, hXex, _, _, _⟩ := exists_dedup_indecomposables_card M
  obtain ⟨W, _, _, hWind, hWnoniso, hWret, hWex, _, _, _⟩ := exists_dedup_indecomposables_card M_B
  let F := ModuleCat.restrictScalars (Ideal.Quotient.mk I)
  let liftMap : ∀ {A B' : ModuleCat.{u} B}, (F.obj A ⟶ F.obj B') → (A ⟶ B') := fun {A B'} g ↦
    ModuleCat.ofHom
      ({ toFun := g.hom
         map_add' := g.hom.map_add
         map_smul' := fun q x ↦ by
           obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
           exact g.hom.map_smul r x } : A →ₗ[B] B')
  have hle1 : indecSummandCount M_B ≤ indecSummandCount M := by
    have hY_ind : ∀ j, Indecomposable (F.obj (W j)) := fun j ↦ by
      rw [indecomposable_iff_idempotent_eq_zero_or_id]
      refine ⟨fun h0 ↦ (hWind j).1 (ModuleCat.isZero_iff_subsingleton.mpr
        (ModuleCat.isZero_iff_subsingleton.mp h0 : Subsingleton (F.obj (W j)))), fun e he ↦ ?_⟩
      rcases (indecomposable_iff_idempotent_eq_zero_or_id.mp (hWind j)).2 (liftMap e)
        (ModuleCat.hom_ext (LinearMap.ext fun x ↦ ConcreteCategory.congr_hom he x)) with h0 | h1
      · exact Or.inl (ModuleCat.hom_ext (LinearMap.ext fun x ↦ ConcreteCategory.congr_hom h0 x))
      · exact Or.inr (ModuleCat.hom_ext (LinearMap.ext fun x ↦ ConcreteCategory.congr_hom h1 x))
    choose f hf using fun j ↦ hXex (F.obj (W j))
      (((hWret j).some.map F).trans (quotModuleRestrictScalarsIso I M hI).retract)
      (hY_ind j)
    have hfinj : Function.Injective f := fun i j hij ↦ by
      by_contra hne
      have eF := (hf i).some ≪≫ eqToIso (congrArg X hij) ≪≫ (hf j).some.symm
      let eB : W i ≅ W j :=
        { hom := liftMap eF.hom
          inv := liftMap eF.inv
          hom_inv_id := ModuleCat.hom_ext
            (LinearMap.ext fun x ↦ ConcreteCategory.congr_hom eF.hom_inv_id x)
          inv_hom_id := ModuleCat.hom_ext
            (LinearMap.ext fun x ↦ ConcreteCategory.congr_hom eF.inv_hom_id x) }
      exact hWnoniso hne ⟨eB⟩
    simpa using Fintype.card_le_of_injective f hfinj
  have hle2 : indecSummandCount M ≤ indecSummandCount M_B := by
    have hXi_tor : ∀ i, Module.IsTorsionBySet Λ (X i) (I : Set Λ) := fun i x r ↦
      (ModuleCat.mono_iff_injective (hXret i).some.i).mp inferInstance
        (by rw [map_smul, hI (a := r), map_zero])
    let Z : Fin (indecSummandCount M) → ModuleCat.{u} B :=
      fun i ↦ quotModule I (X i) (hXi_tor i)
    choose g hg using fun i ↦ hWex (Z i)
      { i := quotModuleHomEquiv I (hXi_tor i) hI (hXret i).some.i
        r := quotModuleHomEquiv I hI (hXi_tor i) (hXret i).some.r
        retract := by
          rw [← quotModuleHomEquiv_comp, (hXret i).some.retract,
            quotModuleHomEquiv_id] }
      ((indecomposable_quotModule_iff I (X i) (hXi_tor i)).mpr (hXind i))
    have hginj : Function.Injective g := fun i j hij ↦ by
      by_contra hne
      have eZ : Z i ≅ Z j := (hg i).some ≪≫ eqToIso (congrArg W hij) ≪≫ (hg j).some.symm
      exact hXnoniso hne ⟨{
        hom := (quotModuleHomEquiv I (hXi_tor i) (hXi_tor j)).symm eZ.hom
        inv := (quotModuleHomEquiv I (hXi_tor j) (hXi_tor i)).symm eZ.inv
        hom_inv_id := by
          rw [← quotModuleHomEquiv_symm_comp, eZ.hom_inv_id,
            quotModuleHomEquiv_symm_id]
        inv_hom_id := by
          rw [← quotModuleHomEquiv_symm_comp, eZ.inv_hom_id,
            quotModuleHomEquiv_symm_id] }⟩
    simpa using Fintype.card_le_of_injective g hginj
  exact le_antisymm hle1 hle2

/-- **Bongartz's rank bound for $\tau$-rigid modules**: any finite-dimensional $\tau$-rigid
`Λ`-module `M` satisfies `indecSummandCount M ≤ simpleIsoClassCount Λ`. -/
theorem indecSummandCount_le_simpleIsoClassCount_of_isTauRigid
    {k Λ : Type u} [Field k] [Ring Λ] [Algebra k Λ] [FiniteDimensional k Λ]
    (M : ModuleCat.{u} Λ) [FiniteDimensional k M]
    (hM : let : Module.Finite Λ M := Module.Finite.of_restrictScalars_finite k Λ M
      IsTauRigid k M) :
    let : IsArtinianRing Λ := IsArtinianRing.of_finite k Λ
    let : IsArtinian Λ M := isArtinian_of_tower k (inferInstance : IsArtinian k M)
    indecSummandCount M ≤ simpleIsoClassCount Λ := by
  let I := Module.annihilator Λ M
  let B := Λ ⧸ I
  let M_B := quotModule I M (Module.isTorsionBySet_annihilator Λ M)
  have : FiniteDimensional k B := Module.Finite.of_surjective
    (Ideal.Quotient.mkₐ k I).toLinearMap fun q ↦ Ideal.Quotient.mk_surjective q
  have : FiniteDimensional k M_B := finiteDimensional_quotModule I M _
  have : IsArtinianRing Λ := IsArtinianRing.of_finite k Λ
  have : IsArtinian Λ M := isArtinian_of_tower k (inferInstance : IsArtinian k M)
  have : IsArtinianRing B := IsArtinianRing.of_finite k B
  have : IsArtinian B M_B := isArtinian_of_tower k (inferInstance : IsArtinian k M_B)
  have h1 : indecSummandCount M = indecSummandCount M_B :=
    (indecSummandCount_quotModule (k := k) I M (Module.isTorsionBySet_annihilator Λ M)).symm
  have h2 : indecSummandCount M_B ≤ simpleIsoClassCount B :=
    indecSummandCount_le_simpleIsoClassCount_of_isPartialTilting (k := k) M_B
      (isPartialTilting_quotModule_annihilator_of_isTauRigid (k := k) M hM)
  have h3 : simpleIsoClassCount B ≤ simpleIsoClassCount Λ := simpleIsoClassCount_quotient_le I
  omega

end BongartzBoundTauRigid

end ModuleCat
