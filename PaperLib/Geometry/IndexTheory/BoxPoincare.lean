/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.IndexTheory.BoxCover
public import TauCeti.Geometry.Manifold.DeRham.MayerVietoris
public import TauCeti.Geometry.Manifold.DeRham.CompactlySupportedMayerVietoris
public import TauCeti.Geometry.Manifold.DeRham.PoincarePairing
public import TauCeti.Geometry.Manifold.DeRham.Euclidean
public import TauCeti.Geometry.Manifold.DeRham.NormedSpace
public import TauCeti.Geometry.Manifold.DeRham.Integration.Localization
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.BoundarylessStokes
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.OpenSubset
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Leibniz

/-!
# Poincaré Duality and Finite-Dimensionality for Finite Unions of Open Boxes

This module proves finite-dimensionality of ordinary and compactly supported de Rham cohomology
and Poincaré duality for arbitrary finite unions of axis-aligned open boxes in `ℝ^N`.

## Main declarations

* `TauCeti.compactlySupportedMayerVietorisδ`: the connecting homomorphism
  `H^k_c(U ⊔ V) → H^{k+1}_c(U ⊓ V)` and its explicit cocycle description.
* `TauCeti.exact_mayerVietoris_cohomology` and
  `TauCeti.exact_compactlySupportedMayerVietoris_cohomology`: exactness of the ordinary and
  compactly supported Mayer–Vietoris long exact sequences.
* `TauCeti.finiteDimensional_deRhamCohomology_listBoxUnion` and
  `TauCeti.finiteDimensional_compactlySupportedDeRhamCohomology_listBoxUnion`: finite-dimensionality
  of `H^k_dR(U)` and `H^k_c(U)` for every finite union of open boxes `U`.
* `TauCeti.poincarePairing_map_eq_extendByZero` and `TauCeti.poincarePairing_mayerVietorisδ`:
  compatibility of the Poincaré pairing with Mayer–Vietoris maps and connecting homomorphisms.
* `TauCeti.bijective_poincarePairing_listBoxUnion`: Poincaré duality
  `H^k_dR(U) ≃ (H^l_c(U))^*` (`k + l = N`) for every finite union of open boxes `U`.
-/

public section

noncomputable section

open CategoryTheory Limits Set Filter Topology TopologicalSpace
open scoped ContDiff Manifold

namespace TauCeti

/-! ### Compactly supported Mayer–Vietoris connecting homomorphism -/

section CompactlySupportedConnecting

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]

variable (I) in
/-- The connecting map `H^k_c(U ⊔ V) → H^{k+1}_c(U ⊓ V)` of the compactly supported
Mayer–Vietoris long exact sequence. -/
def compactlySupportedMayerVietorisδ (U V : Opens M) (k : ℕ) :
    compactlySupportedDeRhamCohomology I (U ⊔ V : Opens M) k →ₗ[ℝ]
      compactlySupportedDeRhamCohomology I (U ⊓ V : Opens M) (k + 1) :=
  ((compactlySupportedMayerVietorisShortComplex_shortExact (I := I) U V).δ k (k + 1) rfl).hom

/-- Description of `compactlySupportedMayerVietorisδ` on cohomology classes: if a compactly
supported closed form `ψ` on `U ⊔ V` splits as `ext η₁ + ext η₂` with `η₁ ∈ Ω_c^k(U)`,
`η₂ ∈ Ω_c^k(V)`, and `τ ∈ Ω_c^{k+1}(U ⊓ V)` is closed with `ext τ = dη₁` and `-ext τ = dη₂`,
then `δ_c([ψ]) = [τ]`. -/
theorem compactlySupportedMayerVietorisδ_mk (U V : Opens M) {k : ℕ}
    (ψ : compactlySupportedClosedForms I (U ⊔ V : Opens M) k)
    (η₁ : compactlySupportedForms I U k) (η₂ : compactlySupportedForms I V k)
    (hψ : compactlySupportedForms.extendByZero (le_sup_left : U ≤ U ⊔ V) k η₁ +
      compactlySupportedForms.extendByZero (le_sup_right : V ≤ U ⊔ V) k η₂ =
      ⟨ψ.1, compactlySupportedClosedForms_le_compactlySupportedForms I k ψ.2⟩)
    (τ : compactlySupportedClosedForms I (U ⊓ V : Opens M) (k + 1))
    (hτU : compactlySupportedForms.extendByZero (inf_le_left : U ⊓ V ≤ U) (k + 1)
      ⟨τ.1, compactlySupportedClosedForms_le_compactlySupportedForms I (k + 1) τ.2⟩ =
      compactlySupportedForms.mextDerivₗ I U k η₁)
    (hτV : -compactlySupportedForms.extendByZero (inf_le_right : U ⊓ V ≤ V) (k + 1)
      ⟨τ.1, compactlySupportedClosedForms_le_compactlySupportedForms I (k + 1) τ.2⟩ =
      compactlySupportedForms.mextDerivₗ I V k η₂) :
    compactlySupportedMayerVietorisδ I U V k
        (compactlySupportedDeRhamCohomology.mk I k ψ) =
      compactlySupportedDeRhamCohomology.mk I (k + 1) τ := by
  let x₂ : (compactlySupportedDeRhamComplex I U ⊞ compactlySupportedDeRhamComplex I V).X k :=
    (biprod.inl : compactlySupportedDeRhamComplex I U ⟶
      compactlySupportedDeRhamComplex I U ⊞ compactlySupportedDeRhamComplex I V).f k
        ((compactlySupportedDeRhamComplexXIso I k).inv η₁) +
      (biprod.inr : compactlySupportedDeRhamComplex I V ⟶
        compactlySupportedDeRhamComplex I U ⊞ compactlySupportedDeRhamComplex I V).f k
          ((compactlySupportedDeRhamComplexXIso I k).inv η₂)
  have hext_inv {A B : Opens M} (hAB : A ≤ B) (j : ℕ) (η : compactlySupportedForms I A j) :
      (compactlySupportedDeRhamComplex.extendByZero (I := I) hAB).f j
        ((compactlySupportedDeRhamComplexXIso I j).inv η) =
      (compactlySupportedDeRhamComplexXIso I j).inv
        (compactlySupportedForms.extendByZero hAB j η) := by
    rw [(Iso.eq_comp_inv _).mpr (compactlySupportedDeRhamComplex.extendByZero_f hAB j)]
    simp
  have hx₂ : (biprod.desc
      (compactlySupportedDeRhamComplex.extendByZero (I := I) (le_sup_left : U ≤ U ⊔ V))
      (compactlySupportedDeRhamComplex.extendByZero (I := I)
        (le_sup_right : V ≤ U ⊔ V))).f k x₂ =
      (compactlySupportedDeRhamComplexXIso I k).inv
        ⟨ψ.1, compactlySupportedClosedForms_le_compactlySupportedForms I k ψ.2⟩ := by
    conv_rhs =>
      rw [← hψ, map_add, ← hext_inv (le_sup_left : U ≤ U ⊔ V) k η₁,
        ← hext_inv (le_sup_right : V ≤ U ⊔ V) k η₂]
    simp [x₂, ← ModuleCat.comp_apply]
  have hτ : (biprod.lift
      (compactlySupportedDeRhamComplex.extendByZero (I := I) (inf_le_left : U ⊓ V ≤ U))
      (-compactlySupportedDeRhamComplex.extendByZero (I := I) (inf_le_right : U ⊓ V ≤ V))).f
        (k + 1)
        ((compactlySupportedDeRhamComplexXIso I (k + 1)).inv
          ⟨τ.1, compactlySupportedClosedForms_le_compactlySupportedForms I (k + 1) τ.2⟩) =
      (compactlySupportedDeRhamComplex I U ⊞
        compactlySupportedDeRhamComplex I V).d k (k + 1) x₂ := by
    have hτV' : -((compactlySupportedDeRhamComplex.extendByZero (I := I)
          (inf_le_right : U ⊓ V ≤ V)).f (k + 1)
        ((compactlySupportedDeRhamComplexXIso I (k + 1)).inv
          ⟨τ.1, compactlySupportedClosedForms_le_compactlySupportedForms I (k + 1) τ.2⟩)) =
        (compactlySupportedDeRhamComplexXIso I (k + 1)).inv
          (compactlySupportedForms.mextDerivₗ I V k η₂) := by
      rw [hext_inv, ← map_neg, hτV]
    simp only [x₂, biprod.lift_eq, HomologicalComplex.add_f_apply, HomologicalComplex.comp_f,
      HomologicalComplex.neg_f_apply, Preadditive.neg_comp, ModuleCat.hom_add, ModuleCat.hom_neg,
      ModuleCat.hom_comp, LinearMap.add_apply, LinearMap.neg_apply, LinearMap.comp_apply,
      map_add, HomologicalComplex.Hom.comm_apply, compactlySupportedDeRhamComplex_d_apply,
      Iso.inv_hom_id_apply]
    have h1 : ((compactlySupportedDeRhamComplex.extendByZero (I := I)
          (inf_le_left : U ⊓ V ≤ U)).f (k + 1))
        ((compactlySupportedDeRhamComplexXIso I (k + 1)).inv
          ⟨τ.1, compactlySupportedClosedForms_le_compactlySupportedForms I (k + 1) τ.2⟩) =
        (compactlySupportedDeRhamComplexXIso I (k + 1)).inv
          (compactlySupportedForms.mextDerivₗ I U k η₁) := by
      rw [hext_inv, hτU]
    rw [h1, ← map_neg ((biprod.inr : compactlySupportedDeRhamComplex I V ⟶
      compactlySupportedDeRhamComplex I U ⊞ compactlySupportedDeRhamComplex I V).f (k + 1)).hom,
      hτV']
  rw [compactlySupportedMayerVietorisδ,
    compactlySupportedDeRhamCohomology.mk_eq_moduleCatHomologyClass,
    compactlySupportedDeRhamCohomology.mk_eq_moduleCatHomologyClass,
    HomologicalComplex.moduleCatHomologyClass_apply,
    HomologicalComplex.moduleCatHomologyClass_apply]
  have hEx := compactlySupportedMayerVietorisShortComplex_shortExact (I := I) U V
  exact hEx.moduleCat_δ_homologyπ k (k + 1) rfl _ x₂
    (hx₂.trans (HomologicalComplex.iCycles_moduleCatCyclesMk _ _ _ _ _ _).symm) _
    ((congrArg _ (HomologicalComplex.iCycles_moduleCatCyclesMk _ _ _ _ _ _)).trans hτ)

/-- Exactness of the ordinary Mayer–Vietoris long exact sequence on de Rham cohomology. -/
theorem exact_mayerVietoris_cohomology (U V : Opens M) (k : ℕ) :
    let F (j : ℕ) :=
      (deRhamCohomology.map (Opens.inclusion (le_sup_left : U ≤ U ⊔ V))
          (contMDiff_inclusion _) j).prod
        (deRhamCohomology.map (Opens.inclusion (le_sup_right : V ≤ U ⊔ V))
          (contMDiff_inclusion _) j)
    let G (j : ℕ) :=
      (deRhamCohomology.map (Opens.inclusion (inf_le_left : U ⊓ V ≤ U))
          (contMDiff_inclusion _) j).coprod
        (-deRhamCohomology.map (Opens.inclusion (inf_le_right : U ⊓ V ≤ V))
          (contMDiff_inclusion _) j)
    Function.Exact (deRhamCohomology.mayerVietorisδ I U V k) (F (k + 1)) ∧
      Function.Exact (F k) (G k) ∧
      Function.Exact (G k) (deRhamCohomology.mayerVietorisδ I U V k) ∧
      Function.Injective (F 0) := by
  have hS : (ShortComplex.mk
      (biprod.lift
        (deRhamComplex.map (I := I) (I' := I) (Opens.inclusion (le_sup_left : U ≤ U ⊔ V))
          (contMDiff_inclusion _))
        (deRhamComplex.map (I := I) (I' := I) (Opens.inclusion (le_sup_right : V ≤ U ⊔ V))
          (contMDiff_inclusion _)))
      (biprod.desc
        (deRhamComplex.map (I := I) (I' := I) (Opens.inclusion (inf_le_left : U ⊓ V ≤ U))
          (contMDiff_inclusion _))
        (-deRhamComplex.map (I := I) (I' := I) (Opens.inclusion (inf_le_right : U ⊓ V ≤ V))
          (contMDiff_inclusion _)))
      (mayerVietorisShortComplex I U V).zero).ShortExact :=
    mayerVietorisShortComplex_shortExact (I := I) U V
  have h123 := exact_biprod_homology_seq hS k
  have hinj := injective_biprod_homology_zero hS
  have hneg (j : ℕ) :
      (HomologicalComplex.homologyMap
        (-deRhamComplex.map (I := I) (I' := I)
          (Opens.inclusion (inf_le_right : U ⊓ V ≤ V)) (contMDiff_inclusion _)) j).hom =
      -deRhamCohomology.map (Opens.inclusion (inf_le_right : U ⊓ V ≤ V))
        (contMDiff_inclusion _) j := by
    rw [HomologicalComplex.homologyMap_neg, ModuleCat.hom_neg, deRhamComplex.homologyMap_map,
      ModuleCat.hom_ofHom]
  have hmap (A B : Opens M) (hAB : A ≤ B) (j : ℕ) :
      (HomologicalComplex.homologyMap
        (deRhamComplex.map (I := I) (I' := I) (Opens.inclusion hAB) (contMDiff_inclusion _))
        j).hom =
      deRhamCohomology.map (Opens.inclusion hAB) (contMDiff_inclusion _) j := by
    rw [deRhamComplex.homologyMap_map, ModuleCat.hom_ofHom]
  have hδ : (hS.δ k (k + 1) rfl).hom = deRhamCohomology.mayerVietorisδ I U V k :=
    (congrArg ModuleCat.Hom.hom (deRhamCohomology.ofHom_mayerVietorisδ U V k)).symm
  simp only [hδ, hmap, hneg] at h123
  simp only [hmap] at hinj
  exact ⟨h123.1, h123.2.1, h123.2.2, hinj⟩

/-- Exactness of the compactly supported Mayer–Vietoris long exact sequence. -/
theorem exact_compactlySupportedMayerVietoris_cohomology (U V : Opens M) (k : ℕ) :
    let Fc (j : ℕ) :=
      (compactlySupportedDeRhamCohomology.extendByZero (I := I)
          (inf_le_left : U ⊓ V ≤ U) j).prod
        (-compactlySupportedDeRhamCohomology.extendByZero (I := I)
          (inf_le_right : U ⊓ V ≤ V) j)
    let Gc (j : ℕ) :=
      (compactlySupportedDeRhamCohomology.extendByZero (I := I)
          (le_sup_left : U ≤ U ⊔ V) j).coprod
        (compactlySupportedDeRhamCohomology.extendByZero (I := I)
          (le_sup_right : V ≤ U ⊔ V) j)
    Function.Exact (compactlySupportedMayerVietorisδ I U V k) (Fc (k + 1)) ∧
      Function.Exact (Fc k) (Gc k) ∧
      Function.Exact (Gc k) (compactlySupportedMayerVietorisδ I U V k) ∧
      Function.Injective (Fc 0) := by
  have hS : (ShortComplex.mk
      (biprod.lift
        (compactlySupportedDeRhamComplex.extendByZero (I := I) (inf_le_left : U ⊓ V ≤ U))
        (-compactlySupportedDeRhamComplex.extendByZero (I := I) (inf_le_right : U ⊓ V ≤ V)))
      (biprod.desc
        (compactlySupportedDeRhamComplex.extendByZero (I := I) (le_sup_left : U ≤ U ⊔ V))
        (compactlySupportedDeRhamComplex.extendByZero (I := I) (le_sup_right : V ≤ U ⊔ V)))
      (compactlySupportedMayerVietorisShortComplex I U V).zero).ShortExact :=
    compactlySupportedMayerVietorisShortComplex_shortExact (I := I) U V
  have h123 := exact_biprod_homology_seq hS k
  have hinj := injective_biprod_homology_zero hS
  have hneg (j : ℕ) :
      (HomologicalComplex.homologyMap
        (-compactlySupportedDeRhamComplex.extendByZero (I := I)
          (inf_le_right : U ⊓ V ≤ V)) j).hom =
      -compactlySupportedDeRhamCohomology.extendByZero (I := I)
        (inf_le_right : U ⊓ V ≤ V) j := by
    rw [HomologicalComplex.homologyMap_neg, ModuleCat.hom_neg,
      compactlySupportedDeRhamComplex.homologyMap_extendByZero, ModuleCat.hom_ofHom]
  have hext (A B : Opens M) (hAB : A ≤ B) (j : ℕ) :
      (HomologicalComplex.homologyMap
        (compactlySupportedDeRhamComplex.extendByZero (I := I) hAB) j).hom =
      compactlySupportedDeRhamCohomology.extendByZero (I := I) hAB j := by
    rw [compactlySupportedDeRhamComplex.homologyMap_extendByZero, ModuleCat.hom_ofHom]
  have hδ : (hS.δ k (k + 1) rfl).hom = compactlySupportedMayerVietorisδ I U V k := rfl
  simp only [hδ, hext, hneg] at h123
  simp only [hext, hneg] at hinj
  exact ⟨h123.1, h123.2.1, h123.2.2, hinj⟩

end CompactlySupportedConnecting

/-! ### Finite-dimensionality of `H^k_dR` and `H^k_c` on finite unions of open boxes -/

section FiniteDimensional

private theorem finiteDimensional_deRhamCohomology_openBox {N : ℕ} (B : OpenBox N) (k : ℕ) :
    FiniteDimensional ℝ (deRhamCohomology 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) B.toOpens k) := by
  let Φ := B.diffeomorphEuclidean
  have heq := deRhamCohomology.equivOfDiffeomorph Φ k
  cases k with
  | zero =>
    have hfin : Module.finrank ℝ (deRhamCohomology 𝓘(ℝ, EuclideanSpace ℝ (Fin N))
        (EuclideanSpace ℝ (Fin N)) 0) = 1 :=
      finrank_deRhamCohomology_zero
        𝓘(ℝ, EuclideanSpace ℝ (Fin N)) (EuclideanSpace ℝ (Fin N))
    have : FiniteDimensional ℝ (deRhamCohomology 𝓘(ℝ, EuclideanSpace ℝ (Fin N))
        (EuclideanSpace ℝ (Fin N)) 0) :=
      Module.finite_of_finrank_eq_succ hfin
    exact Module.Finite.equiv heq.symm
  | succ k =>
    have : Subsingleton (deRhamCohomology 𝓘(ℝ, EuclideanSpace ℝ (Fin N))
        (EuclideanSpace ℝ (Fin N)) (k + 1)) :=
      subsingleton_deRhamCohomology_normedSpace (EuclideanSpace ℝ (Fin N)) k
    have : Subsingleton (deRhamCohomology 𝓘(ℝ, EuclideanSpace ℝ (Fin N))
        B.toOpens (k + 1)) :=
      heq.toEquiv.subsingleton
    exact inferInstance

private theorem finiteDimensional_compactlySupportedDeRhamCohomology_openBox
    {N : ℕ} (B : OpenBox N) (k : ℕ) :
    FiniteDimensional ℝ
      (compactlySupportedDeRhamCohomology 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) B.toOpens k) := by
  let Φ := B.diffeomorphEuclidean
  have heq := compactlySupportedDeRhamCohomology.equivOfDiffeomorph Φ k
  by_cases hk : k = N
  · subst hk
    have hfin : Module.finrank ℝ (compactlySupportedDeRhamCohomology
        𝓘(ℝ, EuclideanSpace ℝ (Fin k)) (EuclideanSpace ℝ (Fin k)) k) = 1 :=
      finrank_compactlySupportedDeRhamCohomology_normedSpace (EuclideanSpace ℝ (Fin k))
        (finrank_euclideanSpace_fin)
    have : FiniteDimensional ℝ (compactlySupportedDeRhamCohomology
        𝓘(ℝ, EuclideanSpace ℝ (Fin k)) (EuclideanSpace ℝ (Fin k)) k) :=
      Module.finite_of_finrank_eq_succ hfin
    exact Module.Finite.equiv heq.symm
  · have : Subsingleton (compactlySupportedDeRhamCohomology
        𝓘(ℝ, EuclideanSpace ℝ (Fin N)) (EuclideanSpace ℝ (Fin N)) k) :=
      subsingleton_compactlySupportedDeRhamCohomology_normedSpace (EuclideanSpace ℝ (Fin N))
        (by rwa [finrank_euclideanSpace_fin])
    have : Subsingleton (compactlySupportedDeRhamCohomology
        𝓘(ℝ, EuclideanSpace ℝ (Fin N)) B.toOpens k) :=
      heq.toEquiv.subsingleton
    exact inferInstance

/-- Every finite union of open boxes in `ℝ^N` has finite-dimensional de Rham cohomology in every
degree. -/
theorem finiteDimensional_deRhamCohomology_listBoxUnion {N : ℕ} (L : List (OpenBox N)) (k : ℕ) :
    FiniteDimensional ℝ
      (deRhamCohomology 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) (listBoxUnion L) k) := by
  revert k
  refine listBoxUnion_induction
    (fun U ↦ ∀ k, FiniteDimensional ℝ
      (deRhamCohomology 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) U k))
    (fun k ↦ by
      have : IsEmpty (⊥ : Opens (EuclideanSpace ℝ (Fin N))) := ⟨fun x ↦ x.2⟩
      have : Subsingleton (deRhamCohomology 𝓘(ℝ, EuclideanSpace ℝ (Fin N))
          (⊥ : Opens (EuclideanSpace ℝ (Fin N))) k) :=
        subsingleton_deRhamCohomology_of_isEmpty _ k
      exact inferInstance)
    (fun B k ↦ finiteDimensional_deRhamCohomology_openBox B k)
    (fun U V hU hV hUV k ↦ ?_) L
  cases k with
  | zero =>
    have hinj :=
      (exact_mayerVietoris_cohomology (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin N))) U V 0).2.2.2
    have : FiniteDimensional ℝ
        (deRhamCohomology 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) U 0 ×
          deRhamCohomology 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) V 0) :=
      have := hU 0
      have := hV 0
      inferInstance
    exact Module.Finite.of_injective _ hinj
  | succ k =>
    have hex :=
      (exact_mayerVietoris_cohomology (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin N))) U V k).1
    have := hUV k
    have : FiniteDimensional ℝ
        (deRhamCohomology 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) U (k + 1) ×
          deRhamCohomology 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) V (k + 1)) :=
      have := hU (k + 1)
      have := hV (k + 1)
      inferInstance
    exact abFiniteDim_of_exact hex

/-- Every finite union of open boxes in `ℝ^N` has finite-dimensional compactly supported de Rham
cohomology in every degree. -/
theorem finiteDimensional_compactlySupportedDeRhamCohomology_listBoxUnion
    {N : ℕ} (L : List (OpenBox N)) (k : ℕ) :
    FiniteDimensional ℝ
      (compactlySupportedDeRhamCohomology 𝓘(ℝ, EuclideanSpace ℝ (Fin N))
        (listBoxUnion L) k) := by
  revert k
  refine listBoxUnion_induction
    (fun U ↦ ∀ k, FiniteDimensional ℝ
      (compactlySupportedDeRhamCohomology 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) U k))
    (fun k ↦ by
      have : IsEmpty (⊥ : Opens (EuclideanSpace ℝ (Fin N))) := ⟨fun x ↦ x.2⟩
      have : Subsingleton (compactlySupportedDeRhamCohomology 𝓘(ℝ, EuclideanSpace ℝ (Fin N))
          (⊥ : Opens (EuclideanSpace ℝ (Fin N))) k) :=
        subsingleton_compactlySupportedDeRhamCohomology_of_isEmpty _ k
      exact inferInstance)
    (fun B k ↦ finiteDimensional_compactlySupportedDeRhamCohomology_openBox B k)
    (fun U V hU hV hUV k ↦ ?_) L
  have hex := (exact_compactlySupportedMayerVietoris_cohomology
    (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin N))) U V k).2.2.1
  have : FiniteDimensional ℝ
      (compactlySupportedDeRhamCohomology 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) U k ×
        compactlySupportedDeRhamCohomology 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) V k) :=
    have := hU k
    have := hV k
    inferInstance
  have := hUV (k + 1)
  exact abFiniteDim_of_exact hex

end FiniteDimensional

/-! ### Poincaré pairing compatibility with Mayer–Vietoris -/

section PoincareSquares

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

omit [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
/-- Reindexing an orientation along `finCongr rfl` is the identity. -/
theorem orientation_reindex_finCongr_refl {a : ℕ} (o : Manifold.Orientation I M (Fin a)) :
    o.reindex (finCongr rfl) = o := by
  apply Manifold.Orientation.ext
  intro x
  simp only [Manifold.Orientation.orientationAt_reindex, finCongr_refl,
    _root_.Orientation.reindex_refl, Equiv.refl_apply]

omit [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
/-- Composition of `finCongr` orientation reindexings. -/
theorem orientation_reindex_finCongr_comp {a b c : ℕ} (hab : a = b) (hbc : b = c)
    (o : Manifold.Orientation I M (Fin a)) :
    (o.reindex (finCongr hab)).reindex (finCongr hbc) = o.reindex (finCongr (hab.trans hbc)) := by
  subst hab
  subst hbc
  rw [orientation_reindex_finCongr_refl, orientation_reindex_finCongr_refl]

omit [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
/-- Reindexing an orientation along `finCongr h` preserves `integralTopForm` under degree cast. -/
theorem integralTopForm_reindex_cast {a b : ℕ} (h : a = b)
    (o : Manifold.Orientation I M (Fin a)) (φ : SmoothForm I M ℝ a) :
    integralTopForm (o.reindex (finCongr h))
        (LinearEquiv.cast (R := ℝ) (M := fun q : ℕ ↦ SmoothForm I M ℝ q) h φ).1 =
      integralTopForm o φ.1 := by
  subst h
  rw [orientation_reindex_finCongr_refl]
  rfl

omit [FiniteDimensional ℝ E] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
/-- Wedge of a smooth form on `W` with the extension by zero of a compactly supported form on
`U ≤ W` equals the extension by zero of the wedge of the restriction with that form. -/
private theorem roughForm_wedge_extendByZero {U W : Opens M} (h : U ≤ W) {k l : ℕ}
    (α : SmoothForm I W ℝ k) (η : compactlySupportedForms I U l) :
    RoughForm.wedge α.1 (RoughForm.extendByZero W η.1.1) =
      RoughForm.extendByZero W
        (RoughForm.wedge (SmoothForm.mpullback (Opens.inclusion h) (contMDiff_inclusion h) α).1
          η.1.1) := by
  funext x
  by_cases hx : (x : M) ∈ U
  · rw [RoughForm.extendByZero_apply_of_mem _ hx]
    have hα :
        (SmoothForm.mpullback (Opens.inclusion h) (contMDiff_inclusion h) α).1 ⟨x.1, hx⟩ =
          α.1 x := by
      rw [SmoothForm.coe_mpullback, mpullback_inclusion_apply]
      rfl
    have hη : RoughForm.extendByZero W η.1.1 x = η.1.1 ⟨x.1, hx⟩ :=
      RoughForm.extendByZero_apply_of_mem _ hx
    ext v
    have h1 := RoughForm.wedge_apply α.1 (RoughForm.extendByZero W η.1.1) x v
    have h2 := RoughForm.wedge_apply
      (SmoothForm.mpullback (Opens.inclusion h) (contMDiff_inclusion h) α).1 η.1.1 ⟨x.1, hx⟩ v
    exact h1.trans (by rw [← hα, hη]; exact h2.symm)
  · rw [RoughForm.extendByZero_apply_of_notMem _ hx]
    ext v
    rw [RoughForm.wedge_apply, RoughForm.extendByZero_apply_of_notMem _ hx]
    simp

omit [BoundarylessManifold I M] [SigmaCompactSpace M] in
/-- Integration of `α ∧ ext η` on `W` equals integration of `α|_U ∧ η` on `U`. -/
private theorem integralTopForm_wedge_extendByZero {k l : ℕ}
    (o : Manifold.Orientation I M (Fin (k + l))) {U W : Opens M} (h : U ≤ W)
    (α : SmoothForm I W ℝ k) (η : compactlySupportedForms I U l) :
    integralTopForm (o.restrict W) (RoughForm.wedge α.1 (RoughForm.extendByZero W η.1.1)) =
      integralTopForm (o.restrict U)
        (RoughForm.wedge (SmoothForm.mpullback (Opens.inclusion h) (contMDiff_inclusion h) α).1
          η.1.1) := by
  rw [roughForm_wedge_extendByZero h α η]
  have hcomp : IsCompact (_root_.tsupport (α := E [⋀^Fin (k + l)]→L[ℝ] ℝ)
      (RoughForm.wedge (SmoothForm.mpullback (Opens.inclusion h) (contMDiff_inclusion h) α).1
        η.1.1)) := by
    have hmem := SmoothForm.wedge_mem_compactlySupportedForms
      (SmoothForm.mpullback (Opens.inclusion h) (contMDiff_inclusion h) α) η.2
    simpa only [mem_compactlySupportedForms, SmoothForm.coe_wedge] using hmem
  exact integralTopForm_extendByZero o h hcomp

omit [SigmaCompactSpace M] in
/-- Compatibility of the Poincaré pairing with restriction vs. extension by zero along
`U ≤ W`. -/
theorem poincarePairing_map_eq_extendByZero {k l : ℕ}
    (o : Manifold.Orientation I M (Fin (k + l))) {U W : Opens M}
    [SigmaCompactSpace U] [SigmaCompactSpace W] (h : U ≤ W)
    (c : deRhamCohomology I W k) (d : compactlySupportedDeRhamCohomology I U l) :
    poincarePairing I U (o.restrict U)
        (deRhamCohomology.map (Opens.inclusion h) (contMDiff_inclusion h) k c) d =
      poincarePairing I W (o.restrict W) c
        (compactlySupportedDeRhamCohomology.extendByZero h l d) := by
  obtain ⟨α, rfl⟩ := deRhamCohomology.mk_surjective I k c
  obtain ⟨η, rfl⟩ := compactlySupportedDeRhamCohomology.mk_surjective I l d
  rw [deRhamCohomology.map_mk, compactlySupportedDeRhamCohomology.extendByZero_mk,
    poincarePairing_mk, poincarePairing_mk, closedForms.coe_mpullback,
    compactlySupportedClosedForms.coe_extendByZero]
  exact (integralTopForm_wedge_extendByZero o h α.1
    ⟨η.1, compactlySupportedClosedForms_le_compactlySupportedForms I l η.2⟩).symm

omit [SigmaCompactSpace M] in
/-- Stokes' theorem for the wedge of a smooth `k`-form `α` with a compactly supported `l`-form
`η` on an oriented boundaryless manifold `W` of dimension `k + l + 1`:
`∫_W dα ∧ η = (-1)^(k+1) ∫_W α ∧ dη`. -/
private theorem integralTopForm_mextDeriv_wedge_eq {k l : ℕ}
    (o : Manifold.Orientation I M (Fin (k + l + 1))) {W : Opens M} [SigmaCompactSpace W]
    (α : SmoothForm I W ℝ k) (η : compactlySupportedForms I W l) :
    integralTopForm ((o.reindex (finCongr (by omega : k + l + 1 = k + 1 + l))).restrict W)
        (RoughForm.wedge (mextDerivₗ I k α).1 η.1.1) =
      (-1 : ℝ) ^ (k + 1) *
        integralTopForm ((o.reindex (finCongr (by omega : k + l + 1 = k + (l + 1)))).restrict W)
          (RoughForm.wedge α.1 (compactlySupportedForms.mextDerivₗ I W l η).1.1) := by
  have hreind (n : ℕ) (hn : k + l + 1 = n) :
      (o.reindex (finCongr hn)).restrict W = (o.restrict W).reindex (finCongr hn) := by
    subst hn
    rw [orientation_reindex_finCongr_refl, orientation_reindex_finCongr_refl]
  rw [hreind _ (by omega), hreind _ (by omega)]
  have hleib := SmoothForm.mextDerivₗ_wedge α η.1
  let φ₁ : SmoothForm I W ℝ (k + l + 1) :=
    LinearEquiv.cast (R := ℝ) (M := fun q ↦ SmoothForm I W ℝ q)
      (show k + 1 + l = k + l + 1 by omega) (SmoothForm.wedge (mextDerivₗ I k α) η.1)
  let φ₂ : SmoothForm I W ℝ (k + l + 1) :=
    LinearEquiv.cast (R := ℝ) (M := fun q ↦ SmoothForm I W ℝ q)
      (show k + (l + 1) = k + l + 1 by omega) (SmoothForm.wedge α (mextDerivₗ I l η.1))
  have hcs₁' : φ₁ ∈ compactlySupportedForms I W (k + l + 1) :=
    (cast_mem_compactlySupportedForms_iff I _).mpr
      (SmoothForm.wedge_mem_compactlySupportedForms _ η.2)
  have hcs₂' : φ₂ ∈ compactlySupportedForms I W (k + l + 1) :=
    (cast_mem_compactlySupportedForms_iff I _).mpr
      (SmoothForm.wedge_mem_compactlySupportedForms α
        (mextDerivₗ_mem_compactlySupportedForms I η.2))
  have hstokes : integralTopForm (o.restrict W)
      (mextDerivₗ I (k + l) (SmoothForm.wedge α η.1)).1 = 0 := by
    rw [mextDerivₗ_apply]
    exact integralTopForm_mextDeriv_eq_zero (o.restrict W)
      ((SmoothForm.wedge α η.1).isSmoothForm.of_le (by simp))
      ((mem_compactlySupportedForms I).mp (SmoothForm.wedge_mem_compactlySupportedForms α η.2))
  have hadd : integralTopForm (o.restrict W)
      (mextDerivₗ I (k + l) (SmoothForm.wedge α η.1)).1 =
      integralTopForm (o.restrict W) φ₁.1 +
      (-1 : ℝ) ^ k * integralTopForm (o.restrict W) φ₂.1 := by
    have hleib' : mextDerivₗ I (k + l) (SmoothForm.wedge α η.1) =
        φ₁ + (-1 : ℝ) ^ k • φ₂ := hleib
    rw [hleib', Submodule.coe_add,
      integralTopForm_add (o.restrict W)
        (φ₁.isSmoothForm.of_le (by simp))
        (((-1 : ℝ) ^ k • φ₂).isSmoothForm.of_le (by simp))
        ((mem_compactlySupportedForms I).mp hcs₁')
        ((mem_compactlySupportedForms I).mp (Submodule.smul_mem _ _ hcs₂')),
      Submodule.coe_smul, integralTopForm_smul]
  have hcast (n : ℕ) (hn : k + l + 1 = n) (φ : SmoothForm I W ℝ n) :
      integralTopForm ((o.restrict W).reindex (finCongr hn)) φ.1 =
      integralTopForm (o.restrict W)
        (LinearEquiv.cast (R := ℝ) (M := fun q ↦ SmoothForm I W ℝ q) hn.symm φ).1 := by
    have h := integralTopForm_reindex_cast hn.symm ((o.restrict W).reindex (finCongr hn)) φ
    rw [orientation_reindex_finCongr_comp, orientation_reindex_finCongr_refl] at h
    exact h.symm
  have hcast₁ := hcast (k + 1 + l) (by omega) (SmoothForm.wedge (mextDerivₗ I k α) η.1)
  have hcast₂ := hcast (k + (l + 1)) (by omega) (SmoothForm.wedge α (mextDerivₗ I l η.1))
  simp only [SmoothForm.coe_wedge] at hcast₁ hcast₂
  rw [compactlySupportedForms.coe_mextDerivₗ, hcast₁, hcast₂]
  rw [hstokes] at hadd
  rw [pow_succ, mul_neg_one]
  linarith

omit [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
/-- Integration of `(α - β) ∧ τ` equals the difference of integrals. -/
private theorem integralTopForm_wedge_sub_left {k l : ℕ} {W : Opens M}
    (oW : Manifold.Orientation I W (Fin (k + l)))
    (α β : SmoothForm I W ℝ k) (τ : compactlySupportedForms I W l) :
    integralTopForm oW (RoughForm.wedge (α - β).1 τ.1.1) =
      integralTopForm oW (RoughForm.wedge α.1 τ.1.1) -
        integralTopForm oW (RoughForm.wedge β.1 τ.1.1) := by
  have hcsA := SmoothForm.wedge_mem_compactlySupportedForms α τ.2
  have hcsB := SmoothForm.wedge_mem_compactlySupportedForms β τ.2
  have hsub : (α - β).1 = α.1 + -β.1 := by
    rw [sub_eq_add_neg, Submodule.coe_add, Submodule.coe_neg]
  have hwnL : RoughForm.wedge (-β.1) τ.1.1 = (-SmoothForm.wedge β τ.1).1 := by
    funext x; ext v
    simp [SmoothForm.coe_wedge, RoughForm.wedge_apply]
  have hwA : RoughForm.wedge α.1 τ.1.1 = (SmoothForm.wedge α τ.1).1 :=
    (SmoothForm.coe_wedge α τ.1).symm
  rw [hsub, RoughForm.wedge_add_left, hwA, hwnL,
    integralTopForm_add oW
      ((SmoothForm.wedge α τ.1).isSmoothForm.of_le (by simp))
      ((-SmoothForm.wedge β τ.1).isSmoothForm.of_le (by simp))
      ((mem_compactlySupportedForms I).mp hcsA)
      ((mem_compactlySupportedForms I).mp (Submodule.neg_mem _ hcsB)),
    Submodule.coe_neg, ← neg_one_smul ℝ (SmoothForm.wedge β τ.1).1, integralTopForm_smul,
    SmoothForm.coe_wedge, SmoothForm.coe_wedge]
  ring

omit [SigmaCompactSpace M] in
/-- Integral-level identity underlying the Mayer–Vietoris connecting-homomorphism square for
Poincaré duality. -/
private theorem integralTopForm_mayerVietoris_identity {k l : ℕ}
    (o : Manifold.Orientation I M (Fin (k + l + 1))) (U V : Opens M)
    [SigmaCompactSpace U] [SigmaCompactSpace V]
    (φ : SmoothForm I (U ⊓ V : Opens M) ℝ k)
    (α : SmoothForm I U ℝ k) (β : SmoothForm I V ℝ k)
    (hαβ : SmoothForm.mpullback (Opens.inclusion inf_le_left) (contMDiff_inclusion _) α -
      SmoothForm.mpullback (Opens.inclusion inf_le_right) (contMDiff_inclusion _) β = φ)
    (σ : SmoothForm I (U ⊔ V : Opens M) ℝ (k + 1))
    (hσU : SmoothForm.mpullback (Opens.inclusion le_sup_left) (contMDiff_inclusion _) σ =
      mextDerivₗ I k α)
    (hσV : SmoothForm.mpullback (Opens.inclusion le_sup_right) (contMDiff_inclusion _) σ =
      mextDerivₗ I k β)
    (ψ : compactlySupportedForms I (U ⊔ V : Opens M) l)
    (η₁ : compactlySupportedForms I U l) (η₂ : compactlySupportedForms I V l)
    (hη : compactlySupportedForms.extendByZero (le_sup_left : U ≤ U ⊔ V) l η₁ +
      compactlySupportedForms.extendByZero (le_sup_right : V ≤ U ⊔ V) l η₂ = ψ)
    (τ : compactlySupportedForms I (U ⊓ V : Opens M) (l + 1))
    (hτU : compactlySupportedForms.extendByZero (inf_le_left : U ⊓ V ≤ U) (l + 1) τ =
      compactlySupportedForms.mextDerivₗ I U l η₁)
    (hτV : -compactlySupportedForms.extendByZero (inf_le_right : U ⊓ V ≤ V) (l + 1) τ =
      compactlySupportedForms.mextDerivₗ I V l η₂) :
    integralTopForm
        ((o.reindex (finCongr (by omega : k + l + 1 = (k + 1) + l))).restrict (U ⊔ V))
        (RoughForm.wedge σ.1 ψ.1.1) =
      (-1 : ℝ) ^ (k + 1) *
        integralTopForm
          ((o.reindex (finCongr (by omega : k + l + 1 = k + (l + 1)))).restrict (U ⊓ V))
          (RoughForm.wedge φ.1 τ.1.1) := by
  let o₁ := o.reindex (finCongr (by omega : k + l + 1 = (k + 1) + l))
  let o₂ := o.reindex (finCongr (by omega : k + l + 1 = k + (l + 1)))
  let eη₁ := compactlySupportedForms.extendByZero (le_sup_left : U ≤ U ⊔ V) l η₁
  let eη₂ := compactlySupportedForms.extendByZero (le_sup_right : V ≤ U ⊔ V) l η₂
  have hψ_val : ψ.1.1 = RoughForm.extendByZero (U ⊔ V) η₁.1.1 +
      RoughForm.extendByZero (U ⊔ V) η₂.1.1 := by
    have h := congrArg (fun x : compactlySupportedForms I (U ⊔ V : Opens M) l ↦ x.1.1) hη
    simpa only [Submodule.coe_add, compactlySupportedForms.coe_extendByZero] using h.symm
  have hsplit : integralTopForm (o₁.restrict (U ⊔ V)) (RoughForm.wedge σ.1 ψ.1.1) =
      integralTopForm (o₁.restrict U) (RoughForm.wedge (mextDerivₗ I k α).1 η₁.1.1) +
      integralTopForm (o₁.restrict V) (RoughForm.wedge (mextDerivₗ I k β).1 η₂.1.1) := by
    have hcs₁ := SmoothForm.wedge_mem_compactlySupportedForms σ eη₁.2
    have hcs₂ := SmoothForm.wedge_mem_compactlySupportedForms σ eη₂.2
    have hw₁ : (SmoothForm.wedge σ eη₁.1).1 =
        RoughForm.wedge σ.1 (RoughForm.extendByZero (U ⊔ V) η₁.1.1) := by
      rw [SmoothForm.coe_wedge, compactlySupportedForms.coe_extendByZero]
    have hw₂ : (SmoothForm.wedge σ eη₂.1).1 =
        RoughForm.wedge σ.1 (RoughForm.extendByZero (U ⊔ V) η₂.1.1) := by
      rw [SmoothForm.coe_wedge, compactlySupportedForms.coe_extendByZero]
    rw [hψ_val, RoughForm.wedge_add_right, ← hw₁, ← hw₂,
      integralTopForm_add (o₁.restrict (U ⊔ V))
        ((SmoothForm.wedge σ eη₁.1).isSmoothForm.of_le (by simp))
        ((SmoothForm.wedge σ eη₂.1).isSmoothForm.of_le (by simp))
        ((mem_compactlySupportedForms I).mp hcs₁)
        ((mem_compactlySupportedForms I).mp hcs₂),
      hw₁, hw₂, integralTopForm_wedge_extendByZero o₁ le_sup_left σ η₁,
      integralTopForm_wedge_extendByZero o₁ le_sup_right σ η₂, hσU, hσV]
  have hU := integralTopForm_mextDeriv_wedge_eq o (W := U) α η₁
  have hV := integralTopForm_mextDeriv_wedge_eq o (W := V) β η₂
  have hU' : integralTopForm (o₂.restrict U)
      (RoughForm.wedge α.1 (compactlySupportedForms.mextDerivₗ I U l η₁).1.1) =
      integralTopForm (o₂.restrict (U ⊓ V))
        (RoughForm.wedge (SmoothForm.mpullback (Opens.inclusion inf_le_left)
          (contMDiff_inclusion _) α).1 τ.1.1) := by
    rw [← hτU, compactlySupportedForms.coe_extendByZero]
    exact integralTopForm_wedge_extendByZero o₂ inf_le_left α τ
  have hV' : integralTopForm (o₂.restrict V)
      (RoughForm.wedge β.1 (compactlySupportedForms.mextDerivₗ I V l η₂).1.1) =
      -integralTopForm (o₂.restrict (U ⊓ V))
        (RoughForm.wedge (SmoothForm.mpullback (Opens.inclusion inf_le_right)
          (contMDiff_inclusion _) β).1 τ.1.1) := by
    have hneg : (compactlySupportedForms.mextDerivₗ I V l η₂).1.1 =
        -(RoughForm.extendByZero V τ.1.1) := by
      have h := congrArg (fun x : compactlySupportedForms I V (l + 1) ↦ x.1.1) hτV
      simpa only [Submodule.coe_neg, compactlySupportedForms.coe_extendByZero] using h.symm
    have hwn : RoughForm.wedge β.1 (-(RoughForm.extendByZero V τ.1.1)) =
        (-1 : ℝ) • RoughForm.wedge β.1 (RoughForm.extendByZero V τ.1.1) := by
      funext x; ext v
      simp [RoughForm.wedge_apply]
    rw [hneg, hwn, integralTopForm_smul, integralTopForm_wedge_extendByZero o₂ inf_le_right β τ]
    ring
  have hsub : integralTopForm (o₂.restrict (U ⊓ V)) (RoughForm.wedge φ.1 τ.1.1) =
      integralTopForm (o₂.restrict (U ⊓ V))
        (RoughForm.wedge (SmoothForm.mpullback (Opens.inclusion inf_le_left)
          (contMDiff_inclusion _) α).1 τ.1.1) -
      integralTopForm (o₂.restrict (U ⊓ V))
        (RoughForm.wedge (SmoothForm.mpullback (Opens.inclusion inf_le_right)
          (contMDiff_inclusion _) β).1 τ.1.1) := by
    rw [← hαβ]
    exact integralTopForm_wedge_sub_left (o₂.restrict (U ⊓ V)) _ _ τ
  rw [hsplit, hU, hV, hU', hV', hsub]
  ring

/-- **Connecting-homomorphism square for Poincaré duality.** For `[φ] ∈ H^k(U ⊓ V)` and
`[ψ] ∈ H^l_c(U ⊔ V)` with `k + l + 1 = dim M`,
`⟨δ_MV [φ], [ψ]⟩_{U ⊔ V} = (-1)^(k+1) ⟨[φ], δ_c [ψ]⟩_{U ⊓ V}`. -/
theorem poincarePairing_mayerVietorisδ {k l : ℕ}
    (o : Manifold.Orientation I M (Fin (k + l + 1))) (U V : Opens M)
    [SigmaCompactSpace U] [SigmaCompactSpace V]
    [SigmaCompactSpace ↥(U ⊔ V)] [SigmaCompactSpace ↥(U ⊓ V)]
    (c : deRhamCohomology I (U ⊓ V : Opens M) k)
    (d : compactlySupportedDeRhamCohomology I (U ⊔ V : Opens M) l) :
    poincarePairing I (U ⊔ V : Opens M)
        ((o.reindex (finCongr (by omega : k + l + 1 = (k + 1) + l))).restrict (U ⊔ V))
        (deRhamCohomology.mayerVietorisδ I U V k c) d =
      (-1 : ℝ) ^ (k + 1) *
        poincarePairing I (U ⊓ V : Opens M)
          ((o.reindex (finCongr (by omega : k + l + 1 = k + (l + 1)))).restrict (U ⊓ V))
          c (compactlySupportedMayerVietorisδ I U V l d) := by
  obtain ⟨φ, rfl⟩ := deRhamCohomology.mk_surjective I k c
  obtain ⟨ψ, rfl⟩ := compactlySupportedDeRhamCohomology.mk_surjective I l d
  obtain ⟨⟨α, β⟩, hαβ⟩ := SmoothForm.surjective_mayerVietoris U V φ.1
  rw [LinearMap.coprod_apply, LinearMap.neg_apply, ← sub_eq_add_neg] at hαβ
  obtain ⟨σ, hσU, hσV⟩ := exists_closedForms_mpullback_eq_mextDerivₗ α β (hαβ ▸ φ.2)
  let ψ₀ : compactlySupportedForms I (U ⊔ V : Opens M) l :=
    ⟨ψ.1, compactlySupportedClosedForms_le_compactlySupportedForms I l ψ.2⟩
  obtain ⟨⟨η₁, η₂⟩, hη⟩ :=
    compactlySupportedForms.surjective_coprod_extendByZero U V ψ₀
  rw [LinearMap.coprod_apply] at hη
  have hdη : compactlySupportedForms.extendByZero (le_sup_left : U ≤ U ⊔ V) (l + 1)
        (compactlySupportedForms.mextDerivₗ I U l η₁) +
      compactlySupportedForms.extendByZero (le_sup_right : V ≤ U ⊔ V) (l + 1)
        (compactlySupportedForms.mextDerivₗ I V l η₂) = 0 := by
    rw [← compactlySupportedForms.mextDerivₗ_extendByZero,
      ← compactlySupportedForms.mextDerivₗ_extendByZero, ← map_add, hη]
    apply Subtype.ext
    rw [compactlySupportedForms.coe_mextDerivₗ, Submodule.coe_zero]
    exact (mem_closedForms_iff_mextDerivₗ_eq_zero I ψ.1).mp
      (compactlySupportedClosedForms_le_closedForms I l ψ.2)
  obtain ⟨τ₀, hτ₀U, hτ₀V⟩ :=
    compactlySupportedForms.extendByZero_add_extendByZero_eq_zero_iff.mp hdη
  have hdτ₀ : compactlySupportedForms.mextDerivₗ I (U ⊓ V : Opens M) (l + 1) τ₀ = 0 :=
    compactlySupportedForms.extendByZero_injective (inf_le_left : U ⊓ V ≤ U) (l + 2) <| by
      rw [map_zero, ← compactlySupportedForms.mextDerivₗ_extendByZero, hτ₀U]
      exact LinearMap.congr_fun (compactlySupportedForms.mextDerivₗ_comp_mextDerivₗ I l) η₁
  let τ : compactlySupportedClosedForms I (U ⊓ V : Opens M) (l + 1) :=
    ⟨τ₀.1, (mem_compactlySupportedClosedForms I).mpr
      ⟨τ₀.2, (mem_closedForms_iff_mextDerivₗ_eq_zero I τ₀.1).mpr
        (by simpa only [compactlySupportedForms.coe_mextDerivₗ, Submodule.coe_zero] using
          congrArg Subtype.val hdτ₀)⟩⟩
  have hτU : compactlySupportedForms.extendByZero (inf_le_left : U ⊓ V ≤ U) (l + 1)
      ⟨τ.1, compactlySupportedClosedForms_le_compactlySupportedForms I (l + 1) τ.2⟩ =
      compactlySupportedForms.mextDerivₗ I U l η₁ := hτ₀U
  have hτV : -compactlySupportedForms.extendByZero (inf_le_right : U ⊓ V ≤ V) (l + 1)
      ⟨τ.1, compactlySupportedClosedForms_le_compactlySupportedForms I (l + 1) τ.2⟩ =
      compactlySupportedForms.mextDerivₗ I V l η₂ := by
    rw [hτ₀V, neg_neg]
  rw [deRhamCohomology.mayerVietorisδ_mk U V φ α β hαβ σ hσU hσV,
    compactlySupportedMayerVietorisδ_mk U V ψ η₁ η₂ hη τ hτU hτV,
    poincarePairing_mk, poincarePairing_mk]
  exact integralTopForm_mayerVietoris_identity o U V φ.1 α β hαβ σ.1 hσU hσV ψ₀
    η₁ η₂ hη τ₀ hτU hτV

end PoincareSquares

/-! ### Poincaré duality for finite unions of open boxes -/

section BoxPoincareDuality

/-- Single-box base case for Poincaré duality. -/
private theorem bijective_poincarePairing_openBox {N k l : ℕ} (hkl : k + l = N) (B : OpenBox N) :
    Function.Bijective
      (poincarePairing 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) B.toOpens
        (((euclideanOrientation N).reindex (finCongr hkl.symm)).restrict B.toOpens)) := by
  let E := EuclideanSpace ℝ (Fin N)
  let oB := ((euclideanOrientation N).reindex (finCongr hkl.symm)).restrict B.toOpens
  let Φ := B.diffeomorphEuclidean
  have : ConnectedSpace B.toOpens :=
    connectedSpace_iff_univ.mpr <| by
      simpa [Set.image_univ, Φ.toHomeomorph.surjective.range_eq] using
        isConnected_univ.image Φ Φ.continuous.continuousOn
  have : Nonempty B.toOpens := ⟨Φ 0⟩
  cases k with
  | zero =>
    let oB' : Manifold.Orientation 𝓘(ℝ, E) B.toOpens (Fin l) :=
      oB.reindex (finCongr (zero_add l))
    have hconst : Function.Bijective (deRhamCohomology.const 𝓘(ℝ, E) B.toOpens) :=
      ⟨deRhamCohomology.const_injective,
        fun c ↦ (deRhamCohomology.exists_eq_const c).imp fun _ h ↦ h.symm⟩
    have hint : Function.Bijective (compactlySupportedDeRhamCohomology.integral oB') :=
      compactlySupportedDeRhamCohomology.bijective_integral_of_diffeomorph_normedSpace oB' Φ
    have hval (r : ℝ) (y : compactlySupportedDeRhamCohomology 𝓘(ℝ, E) B.toOpens l) :
        poincarePairing 𝓘(ℝ, E) B.toOpens oB
            (deRhamCohomology.const 𝓘(ℝ, E) B.toOpens r) y =
          r * compactlySupportedDeRhamCohomology.integral oB' y := by
      obtain ⟨ψ, rfl⟩ := compactlySupportedDeRhamCohomology.mk_surjective _ l y
      rw [deRhamCohomology.const_eq_mk, poincarePairing_mk,
        compactlySupportedDeRhamCohomology.integral_mk]
      have hwedge : RoughForm.wedge
          ((closedFormsZeroEquiv 𝓘(ℝ, E) B.toOpens).symm
            (LocallyConstant.const B.toOpens r)).1.1
          ψ.1.1 =
          r • (LinearEquiv.cast (R := ℝ)
            (M := fun q ↦ SmoothForm 𝓘(ℝ, E) B.toOpens ℝ q)
            (zero_add l).symm ψ.1).1 := by
        ext x v
        rw [coe_closedFormsZeroEquiv_symm_apply, RoughForm.ofFunction_wedge_apply]
        simp only [LocallyConstant.coe_const, Function.const_apply, Pi.smul_apply,
          ContinuousAlternatingMap.smul_apply, smul_eq_mul, SmoothForm.cast_apply]
        rfl
      rw [hwedge, integralTopForm_smul]
      congr 1
      have hcast := integralTopForm_reindex_cast (zero_add l).symm oB' ψ.1
      rw [orientation_reindex_finCongr_comp, orientation_reindex_finCongr_refl] at hcast
      exact hcast
    obtain ⟨y₁, hy₁⟩ := hint.2 1
    constructor
    · intro c₁ c₂ hc
      obtain ⟨r₁, rfl⟩ := hconst.2 c₁
      obtain ⟨r₂, rfl⟩ := hconst.2 c₂
      have h12 := DFunLike.congr_fun hc y₁
      rw [hval, hval, hy₁, mul_one, mul_one] at h12
      rw [h12]
    · intro φ
      refine ⟨deRhamCohomology.const 𝓘(ℝ, E) B.toOpens (φ y₁),
        LinearMap.ext fun y ↦ ?_⟩
      have hy : y = compactlySupportedDeRhamCohomology.integral oB' y • y₁ :=
        hint.1 (by rw [map_smul, hy₁, smul_eq_mul, mul_one])
      rw [hval]
      conv_rhs => rw [hy, map_smul, smul_eq_mul]
      ring
  | succ k' =>
    have h1 : Subsingleton (deRhamCohomology 𝓘(ℝ, E) B.toOpens (k' + 1)) :=
      have := subsingleton_deRhamCohomology_normedSpace E k'
      (deRhamCohomology.equivOfDiffeomorph Φ (k' + 1)).toEquiv.subsingleton
    have h2 : Subsingleton (compactlySupportedDeRhamCohomology 𝓘(ℝ, E) B.toOpens l) :=
      have := subsingleton_compactlySupportedDeRhamCohomology_normedSpace E (k := l)
        (by rw [finrank_euclideanSpace_fin]; omega)
      (compactlySupportedDeRhamCohomology.equivOfDiffeomorph Φ l).toEquiv.subsingleton
    have h3 : Subsingleton
        (compactlySupportedDeRhamCohomology 𝓘(ℝ, E) B.toOpens l →ₗ[ℝ] ℝ) := by
      refine subsingleton_of_forall_eq 0 fun f ↦ LinearMap.ext fun y ↦ ?_
      rw [Subsingleton.elim y 0, map_zero, LinearMap.zero_apply]
    exact ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun y ↦ ⟨0, Subsingleton.elim _ y⟩⟩

/-- **Poincaré duality for finite unions of open boxes in `ℝ^N`.** For any `k + l = N` and any
finite union of open boxes `U = listBoxUnion L`, the Poincaré pairing
`H^k_dR(U) → (H^l_c(U))^*` is bijective. -/
theorem bijective_poincarePairing_listBoxUnion {N : ℕ} (L : List (OpenBox N))
    {k l : ℕ} (hkl : k + l = N) :
    Function.Bijective
      (poincarePairing 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) (listBoxUnion L)
        (((euclideanOrientation N).reindex (finCongr hkl.symm)).restrict (listBoxUnion L))) := by
  let E := EuclideanSpace ℝ (Fin N)
  refine listBoxUnion_induction
    (fun U ↦ ∀ (k l : ℕ) (hkl : k + l = N),
      Function.Bijective
        (poincarePairing 𝓘(ℝ, E) U
          (((euclideanOrientation N).reindex (finCongr hkl.symm)).restrict U)))
    (fun k l _ ↦ ?_)
    (fun B k l hkl ↦ bijective_poincarePairing_openBox hkl B)
    (fun U V hU hV hUV k l hkl ↦ ?_) L k l hkl
  · have : IsEmpty (⊥ : Opens E) := ⟨fun x ↦ x.2⟩
    have h1 : Subsingleton (deRhamCohomology 𝓘(ℝ, E) (⊥ : Opens E) k) :=
      subsingleton_deRhamCohomology_of_isEmpty _ k
    have h2 : Subsingleton (compactlySupportedDeRhamCohomology 𝓘(ℝ, E) (⊥ : Opens E) l) :=
      subsingleton_compactlySupportedDeRhamCohomology_of_isEmpty _ l
    have h3 : Subsingleton
        (compactlySupportedDeRhamCohomology 𝓘(ℝ, E) (⊥ : Opens E) l →ₗ[ℝ] ℝ) := by
      refine subsingleton_of_forall_eq 0 fun f ↦ LinearMap.ext fun y ↦ ?_
      rw [Subsingleton.elim y 0, map_zero, LinearMap.zero_apply]
    exact ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun y ↦ ⟨0, Subsingleton.elim _ y⟩⟩
  · let o {a b : ℕ} (hab : a + b = N) : Manifold.Orientation 𝓘(ℝ, E) E (Fin (a + b)) :=
      (euclideanOrientation N).reindex (finCongr hab.symm)
    let P (W : Opens E) {a b : ℕ} (hab : a + b = N) :=
      poincarePairing 𝓘(ℝ, E) W ((o hab).restrict W)
    let F (j : ℕ) :=
      (deRhamCohomology.map (Opens.inclusion (le_sup_left : U ≤ U ⊔ V))
          (contMDiff_inclusion (I := 𝓘(ℝ, E)) _) j).prod
        (deRhamCohomology.map (Opens.inclusion (le_sup_right : V ≤ U ⊔ V))
          (contMDiff_inclusion (I := 𝓘(ℝ, E)) _) j)
    let G (j : ℕ) :=
      (deRhamCohomology.map (Opens.inclusion (inf_le_left : U ⊓ V ≤ U))
          (contMDiff_inclusion (I := 𝓘(ℝ, E)) _) j).coprod
        (-deRhamCohomology.map (Opens.inclusion (inf_le_right : U ⊓ V ≤ V))
          (contMDiff_inclusion (I := 𝓘(ℝ, E)) _) j)
    let Fc (j : ℕ) :=
      (compactlySupportedDeRhamCohomology.extendByZero (I := 𝓘(ℝ, E))
          (inf_le_left : U ⊓ V ≤ U) j).prod
        (-compactlySupportedDeRhamCohomology.extendByZero (I := 𝓘(ℝ, E))
          (inf_le_right : U ⊓ V ≤ V) j)
    let Gc (j : ℕ) :=
      (compactlySupportedDeRhamCohomology.extendByZero (I := 𝓘(ℝ, E))
          (le_sup_left : U ≤ U ⊔ V) j).coprod
        (compactlySupportedDeRhamCohomology.extendByZero (I := 𝓘(ℝ, E))
          (le_sup_right : V ≤ U ⊔ V) j)
    have hsqF {a b : ℕ} (hab : a + b = N)
        (c : deRhamCohomology 𝓘(ℝ, E) (U ⊔ V : Opens E) a) :
        (Gc b).dualMap (P (U ⊔ V) hab c) =
          (1 : ℝˣ) • prodDualPairing (P U hab) (P V hab) (F a c) := by
      rw [one_smul]
      refine LinearMap.ext fun ⟨d₁, d₂⟩ ↦ ?_
      simp only [LinearMap.dualMap_apply, LinearMap.coprod_apply, Gc, map_add,
        prodDualPairing_apply, LinearMap.prod_apply, Function.prod_apply, F, P]
      rw [poincarePairing_map_eq_extendByZero (o hab) le_sup_left,
        poincarePairing_map_eq_extendByZero (o hab) le_sup_right]
    have hsqG {a b : ℕ} (hab : a + b = N)
        (c : deRhamCohomology 𝓘(ℝ, E) U a × deRhamCohomology 𝓘(ℝ, E) V a) :
        (Fc b).dualMap (prodDualPairing (P U hab) (P V hab) c) =
          (1 : ℝˣ) • P (U ⊓ V) hab (G a c) := by
      rw [one_smul]
      refine LinearMap.ext fun d ↦ ?_
      simp only [LinearMap.dualMap_apply, prodDualPairing_apply, LinearMap.prod_apply,
        Function.prod_apply, LinearMap.neg_apply, Fc, LinearMap.coprod_apply, G, P, map_add,
        map_neg, LinearMap.add_apply]
      rw [poincarePairing_map_eq_extendByZero (o hab) inf_le_left,
        poincarePairing_map_eq_extendByZero (o hab) inf_le_right]
    cases k with
    | zero =>
      have hMV := exact_mayerVietoris_cohomology (I := 𝓘(ℝ, E)) U V 0
      have hMVc := exact_compactlySupportedMayerVietoris_cohomology (I := 𝓘(ℝ, E)) U V l
      have hsub : Subsingleton (compactlySupportedDeRhamCohomology 𝓘(ℝ, E) (U ⊓ V : Opens E)
          (l + 1)) :=
        subsingleton_compactlySupportedDeRhamCohomology_of_finrank_lt
          𝓘(ℝ, E) (U ⊓ V : Opens E)
          (by rw [finrank_euclideanSpace_fin]; omega)
      have hGc_surj : Function.Surjective (Gc l) := fun y ↦
        (hMVc.2.2.1 y).mp (Subsingleton.elim _ 0)
      have hGc_inj : Function.Injective (Gc l).dualMap :=
        dualMap_injective_of_surjective hGc_surj
      refine bijective_of_five_lemma_units
        (f₁ := (0 : Unit →ₗ[ℝ] Unit)) (f₂ := (0 : Unit →ₗ[ℝ] _))
        (f₃ := F 0) (f₄ := G 0)
        (g₁ := (0 : Unit →ₗ[ℝ] Unit)) (g₂ := (0 : Unit →ₗ[ℝ] _))
        (g₃ := (Gc l).dualMap) (g₄ := (Fc l).dualMap)
        (α₁ := (0 : Unit →ₗ[ℝ] Unit)) (α₂ := (0 : Unit →ₗ[ℝ] Unit))
        (α₃ := P (U ⊔ V) hkl) (α₄ := prodDualPairing (P U hkl) (P V hkl))
        (α₅ := P (U ⊓ V) hkl)
        (fun x ↦ ⟨fun _ ↦ ⟨0, Subsingleton.elim _ x⟩, fun _ ↦ rfl⟩)
        (fun x ↦ ⟨fun hx ↦ ⟨0, (hMV.2.2.2 (hx.trans (map_zero _).symm)).symm⟩,
          fun ⟨_, h⟩ ↦ by rw [← h, LinearMap.zero_apply, map_zero]⟩)
        hMV.2.1
        (fun x ↦ ⟨fun _ ↦ ⟨0, Subsingleton.elim _ x⟩, fun _ ↦ rfl⟩)
        (fun x ↦ ⟨fun hx ↦ ⟨0, (hGc_inj (hx.trans (map_zero _).symm)).symm⟩,
          fun ⟨_, h⟩ ↦ by rw [← h, LinearMap.zero_apply, map_zero]⟩)
        (exact_dualMap hMVc.2.1)
        1 1 1 1
        (fun _ ↦ by simp) (fun _ ↦ by simp) (hsqF hkl) (hsqG hkl)
        (fun y ↦ ⟨0, Subsingleton.elim _ y⟩)
        ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun y ↦ ⟨0, Subsingleton.elim _ y⟩⟩
        (bijective_prodDualPairing (hU 0 l hkl) (hV 0 l hkl))
        (hUV 0 l hkl).1
    | succ k' =>
      have hkl' : k' + (l + 1) = N := by omega
      have hMVk' := exact_mayerVietoris_cohomology (I := 𝓘(ℝ, E)) U V k'
      have hMVk := exact_mayerVietoris_cohomology (I := 𝓘(ℝ, E)) U V (k' + 1)
      have hMVcl := exact_compactlySupportedMayerVietoris_cohomology (I := 𝓘(ℝ, E)) U V l
      have hsqδ (c : deRhamCohomology 𝓘(ℝ, E) (U ⊓ V : Opens E) k') :
          (compactlySupportedMayerVietorisδ 𝓘(ℝ, E) U V l).dualMap (P (U ⊓ V) hkl' c) =
            ((-1 : ℝˣ) ^ (k' + 1)) • P (U ⊔ V) hkl
              (deRhamCohomology.mayerVietorisδ 𝓘(ℝ, E) U V k' c) := by
        ext d
        let o₀ : Manifold.Orientation 𝓘(ℝ, E) E (Fin (k' + l + 1)) :=
          (euclideanOrientation N).reindex (finCongr (by omega : N = k' + l + 1))
        have ho₁ : o₀.reindex (finCongr (by omega : k' + l + 1 = (k' + 1) + l)) = o hkl :=
          orientation_reindex_finCongr_comp _ _ _
        have ho₂ : o₀.reindex (finCongr (by omega : k' + l + 1 = k' + (l + 1))) = o hkl' :=
          orientation_reindex_finCongr_comp _ _ _
        have hδ := poincarePairing_mayerVietorisδ o₀ U V c d
        rw [ho₁, ho₂] at hδ
        simp only [LinearMap.dualMap_apply, Units.smul_def, LinearMap.smul_apply, smul_eq_mul,
          Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one, P]
        rw [hδ, ← mul_assoc, ← mul_pow]
        norm_num
      refine bijective_of_five_lemma_units
        (f₁ := G k') (f₂ := deRhamCohomology.mayerVietorisδ 𝓘(ℝ, E) U V k')
        (f₃ := F (k' + 1)) (f₄ := G (k' + 1))
        (g₁ := (Fc (l + 1)).dualMap)
        (g₂ := (compactlySupportedMayerVietorisδ 𝓘(ℝ, E) U V l).dualMap)
        (g₃ := (Gc l).dualMap) (g₄ := (Fc l).dualMap)
        (α₁ := prodDualPairing (P U hkl') (P V hkl')) (α₂ := P (U ⊓ V) hkl')
        (α₃ := P (U ⊔ V) hkl) (α₄ := prodDualPairing (P U hkl) (P V hkl))
        (α₅ := P (U ⊓ V) hkl)
        hMVk'.2.2.1 hMVk'.1 hMVk.2.1
        (exact_dualMap hMVcl.1) (exact_dualMap hMVcl.2.2.1) (exact_dualMap hMVcl.2.1)
        1 ((-1 : ℝˣ) ^ (k' + 1)) 1 1
        (hsqG hkl') hsqδ (hsqF hkl) (hsqG hkl)
        (bijective_prodDualPairing (hU k' (l + 1) hkl') (hV k' (l + 1) hkl')).2
        (hUV k' (l + 1) hkl')
        (bijective_prodDualPairing (hU (k' + 1) l hkl) (hV (k' + 1) l hkl))
        (hUV (k' + 1) l hkl).1

end BoxPoincareDuality

end TauCeti
