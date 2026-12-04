/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LocallyConvex.PeriodicSchauder.Sec4_6_3.IteratedDiffOp

/-!
# Quotient Maps, Isotypic Product Injectivity, and Inductive 3×3 Diagram for `S_I(G)`

For a modulated abelian topological group `G`, an open or arbitrary subset `I ⊆ ℝ`, and a finite
tuple `S : List G` (counted with multiplicity), this module builds the quotient-level algebraic and
continuous linear map framework underlying the canonical quotient isomorphisms:

1. **Forward continuous linear quotient maps**: `modulatedEntireToExpQuotientMap`,
   `modulatedExpToSchwartzQuotientMap`, `modulatedEntireToSchwartzQuotientMap`, and
   `modulatedExpInclQuotientMap`, with `@[simp]` quotient-class evaluation and factorization laws.
2. **`G₁`-isotypic compatibility and product injectivity**: induced quotient projectors
   `modulatedExpQuotientIsotypicProj` and `modulatedSchwartzQuotientIsotypicProj`, intertwining
   with forward quotient maps, identification of the `χ`-isotypic quotient with
   `S_I(G)(χ) / (P_S S_I(G) ∩ S_I(G)(χ))`, and direct injectivity of
   `S_I(G) / P_S S_I(G) → ∏ χ, (S_I(G) / P_S S_I(G))(χ)` proved via `Q_S^I` and Fourier
   inversion on `G₁`.
3. **Inductive 3×3 exact diagram and algebraic bijectivity**: exact short sequences
   `0 → P_γ E / P_{γ :: S₀} E → E / P_{γ :: S₀} E → E / P_{[γ]} E → 0`, tail identifications
   `E / P_{S₀} E ≃L[ℂ] P_γ E / P_{γ :: S₀} E` via `R_γ`, commutative forward 3×3 squares, the
   `N = 1` split-homotopy base case, and inductive bijectivity of all forward quotient maps whenever
   `0 ∈ I` and `1 < modReal γ` for all `γ ∈ S`.

## Main declarations

- Forward quotient maps & bijectivity:
  `ModulatedBruhat.modulatedEntireToExpQuotientMap`,
  `ModulatedBruhat.modulatedExpToSchwartzQuotientMap`,
  `ModulatedBruhat.modulatedEntireToSchwartzQuotientMap`,
  `ModulatedBruhat.modulatedExpInclQuotientMap`,
  `ModulatedBruhat.modulatedEntireToExpQuotientMap_bijective`,
  `ModulatedBruhat.modulatedExpToSchwartzQuotientMap_bijective`,
  `ModulatedBruhat.modulatedEntireToSchwartzQuotientMap_bijective`,
  `ModulatedBruhat.modulatedExpInclQuotientMap_bijective`.
- `G₁`-isotypic compatibility & product injectivity:
  `ModulatedBruhat.modulatedExpQuotientIsotypicProj`,
  `ModulatedBruhat.modulatedSchwartzQuotientIsotypicProj`,
  `ModulatedBruhat.modulatedExpQuotientIsotypicEquiv`,
  `ModulatedBruhat.modulatedSchwartzQuotientIsotypicEquiv`,
  `ModulatedBruhat.modulatedExpQuotientIsotypicProduct`,
  `ModulatedBruhat.modulatedExpQuotientIsotypicProduct_injective`,
  `ModulatedBruhat.modulatedSchwartzQuotientIsotypicProduct`,
  `ModulatedBruhat.modulatedSchwartzQuotientIsotypicProduct_injective`.
- Inductive 3×3 exact diagram:
  `ModulatedBruhat.modulatedExpQuotientRangeIncl`, `ModulatedBruhat.modulatedExpQuotientProjHead`,
  `ModulatedBruhat.modulatedSchwartzQuotientRangeIncl`,
  `ModulatedBruhat.modulatedSchwartzQuotientProjHead`,
  `ModulatedBruhat.modulatedExpQuotientTailEquiv`,
  `ModulatedBruhat.modulatedSchwartzQuotientTailEquiv`,
  `ModulatedBruhat.modulatedEntireToExpRangeQuotientMap`,
  `ModulatedBruhat.modulatedExpToSchwartzRangeQuotientMap`.
-/

public section

noncomputable section

open Filter Set Topology
open scoped BigOperators ComplexOrder NNReal SchwartzMap

namespace ModulatedBruhat

open PaperLib.ModulatedBruhat

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] [ModulatedGroup G]

/-! ### Forward continuous linear quotient maps -/

section QuotientMaps

/-- Forward continuous linear quotient map `S_E(G) / P_S S_E(G) →L[ℂ] S_I(G) / P_S S_I(G)`. -/
def modulatedEntireToExpQuotientMap (I : Set ℝ) (S : List G) :
    (ModulatedEntireSchwartz G ⧸
      LinearMap.range (modulatedExpIterDiffOp (G := G) Set.univ S).toLinearMap) →L[ℂ]
    (ModulatedExpSchwartz G I ⧸
      LinearMap.range (modulatedExpIterDiffOp (G := G) I S).toLinearMap) :=
  (LinearMap.range (modulatedExpIterDiffOp (G := G) Set.univ S).toLinearMap).liftQL
    ((LinearMap.range (modulatedExpIterDiffOp (G := G) I S).toLinearMap).mkQL.comp
      (modulatedEntireToExp I)) <| by
    rintro _ ⟨ψ, rfl⟩
    rw [LinearMap.mem_ker]
    change Submodule.Quotient.mk (modulatedEntireToExp I (modulatedExpIterDiffOp Set.univ S ψ)) =
      (0 : ModulatedExpSchwartz G I ⧸
        LinearMap.range (modulatedExpIterDiffOp (G := G) I S).toLinearMap)
    rw [Submodule.Quotient.mk_eq_zero]
    exact ⟨modulatedEntireToExp I ψ,
      (DFunLike.congr_fun (modulatedEntireToExp_comp_iterDiffOp I S) ψ).symm⟩

@[simp]
theorem modulatedEntireToExpQuotientMap_mk (I : Set ℝ) (S : List G)
    (φ : ModulatedEntireSchwartz G) :
    modulatedEntireToExpQuotientMap I S (Submodule.Quotient.mk φ) =
      Submodule.Quotient.mk (modulatedEntireToExp I φ) := by rfl

/-- Forward continuous linear quotient map `S_I(G) / P_S S_I(G) →L[ℂ] S(G) / P_S S(G)` when
`0 ∈ I`. -/
def modulatedExpToSchwartzQuotientMap (I : Set ℝ) (h0 : (0 : ℝ) ∈ I) (S : List G) :
    (ModulatedExpSchwartz G I ⧸
      LinearMap.range (modulatedExpIterDiffOp (G := G) I S).toLinearMap) →L[ℂ]
    (ModulatedSchwartz G ⧸
      LinearMap.range (modulatedSchwartzIterDiffOp (G := G) S).toLinearMap) :=
  (LinearMap.range (modulatedExpIterDiffOp (G := G) I S).toLinearMap).liftQL
    ((LinearMap.range (modulatedSchwartzIterDiffOp (G := G) S).toLinearMap).mkQL.comp
      (modulatedExpToSchwartz I h0)) <| by
    rintro _ ⟨ψ, rfl⟩
    rw [LinearMap.mem_ker]
    change Submodule.Quotient.mk (modulatedExpToSchwartz I h0 (modulatedExpIterDiffOp I S ψ)) =
      (0 : ModulatedSchwartz G ⧸
        LinearMap.range (modulatedSchwartzIterDiffOp (G := G) S).toLinearMap)
    rw [Submodule.Quotient.mk_eq_zero]
    exact ⟨modulatedExpToSchwartz I h0 ψ,
      (DFunLike.congr_fun (modulatedExpToSchwartz_comp_iterDiffOp I h0 S) ψ).symm⟩

@[simp]
theorem modulatedExpToSchwartzQuotientMap_mk (I : Set ℝ) (h0 : (0 : ℝ) ∈ I) (S : List G)
    (φ : ModulatedExpSchwartz G I) :
    modulatedExpToSchwartzQuotientMap I h0 S (Submodule.Quotient.mk φ) =
      Submodule.Quotient.mk (modulatedExpToSchwartz I h0 φ) := by rfl

/-- Forward continuous linear quotient map `S_E(G) / P_S S_E(G) →L[ℂ] S(G) / P_S S(G)`. -/
def modulatedEntireToSchwartzQuotientMap (S : List G) :
    (ModulatedEntireSchwartz G ⧸
      LinearMap.range (modulatedExpIterDiffOp (G := G) Set.univ S).toLinearMap) →L[ℂ]
    (ModulatedSchwartz G ⧸
      LinearMap.range (modulatedSchwartzIterDiffOp (G := G) S).toLinearMap) :=
  modulatedExpToSchwartzQuotientMap Set.univ (Set.mem_univ 0) S

@[simp]
theorem modulatedEntireToSchwartzQuotientMap_mk (S : List G) (φ : ModulatedEntireSchwartz G) :
    modulatedEntireToSchwartzQuotientMap S (Submodule.Quotient.mk φ) =
      Submodule.Quotient.mk (modulatedEntireToSchwartz φ) := by
  change Submodule.Quotient.mk (modulatedExpToSchwartz Set.univ (Set.mem_univ 0) φ) = _
  rw [← modulatedEntireToSchwartz_eq_expToSchwartz]

/-- Forward continuous linear quotient map
`S_{I₂}(G) / P_S S_{I₂}(G) →L[ℂ] S_{I₁}(G) / P_S S_{I₁}(G)` for `I₁ ⊆ I₂`. -/
def modulatedExpInclQuotientMap {I₁ I₂ : Set ℝ} (hI : I₁ ⊆ I₂) (S : List G) :
    (ModulatedExpSchwartz G I₂ ⧸
      LinearMap.range (modulatedExpIterDiffOp (G := G) I₂ S).toLinearMap) →L[ℂ]
    (ModulatedExpSchwartz G I₁ ⧸
      LinearMap.range (modulatedExpIterDiffOp (G := G) I₁ S).toLinearMap) :=
  (LinearMap.range (modulatedExpIterDiffOp (G := G) I₂ S).toLinearMap).liftQL
    ((LinearMap.range (modulatedExpIterDiffOp (G := G) I₁ S).toLinearMap).mkQL.comp
      (modulatedExpIncl hI)) <| by
    rintro _ ⟨ψ, rfl⟩
    rw [LinearMap.mem_ker]
    change Submodule.Quotient.mk (modulatedExpIncl hI (modulatedExpIterDiffOp I₂ S ψ)) =
      (0 : ModulatedExpSchwartz G I₁ ⧸
        LinearMap.range (modulatedExpIterDiffOp (G := G) I₁ S).toLinearMap)
    rw [Submodule.Quotient.mk_eq_zero]
    exact ⟨modulatedExpIncl hI ψ,
      (DFunLike.congr_fun (modulatedExpIncl_comp_iterDiffOp hI S) ψ).symm⟩

@[simp]
theorem modulatedExpInclQuotientMap_mk {I₁ I₂ : Set ℝ} (hI : I₁ ⊆ I₂) (S : List G)
    (φ : ModulatedExpSchwartz G I₂) :
    modulatedExpInclQuotientMap hI S (Submodule.Quotient.mk φ) =
      Submodule.Quotient.mk (modulatedExpIncl hI φ) := by rfl

/-- Factorization `S_E/P_S S_E → S_I/P_S S_I → S/P_S S` equals `S_E/P_S S_E → S/P_S S`. -/
theorem modulatedExpToSchwartzQuotientMap_comp_entireToExpQuotientMap (I : Set ℝ)
    (h0 : (0 : ℝ) ∈ I) (S : List G) :
    (modulatedExpToSchwartzQuotientMap I h0 S).comp (modulatedEntireToExpQuotientMap I S) =
      modulatedEntireToSchwartzQuotientMap S := by
  refine ContinuousLinearMap.ext fun q ↦ ?_
  induction q using Submodule.Quotient.induction_on with
  | _ φ =>
    simp only [ContinuousLinearMap.comp_apply, modulatedEntireToExpQuotientMap_mk,
      modulatedExpToSchwartzQuotientMap_mk, modulatedEntireToSchwartzQuotientMap_mk]
    exact congrArg
      (LinearMap.range (modulatedSchwartzIterDiffOp (G := G) S).toLinearMap).mkQ
      (DFunLike.congr_fun (modulatedExpToSchwartz_comp_entireToExp (G := G) I h0) φ)

/-- Factorization `S_{I₂}/P_S → S_{I₁}/P_S → S/P_S` equals `S_{I₂}/P_S → S/P_S` when
`I₁ ⊆ I₂` and `0 ∈ I₁`. -/
theorem modulatedExpToSchwartzQuotientMap_comp_expInclQuotientMap {I₁ I₂ : Set ℝ} (hI : I₁ ⊆ I₂)
    (h0 : (0 : ℝ) ∈ I₁) (S : List G) :
    (modulatedExpToSchwartzQuotientMap I₁ h0 S).comp (modulatedExpInclQuotientMap hI S) =
      modulatedExpToSchwartzQuotientMap I₂ (hI h0) S := by
  refine ContinuousLinearMap.ext fun q ↦ ?_
  induction q using Submodule.Quotient.induction_on with
  | _ φ =>
    simp only [ContinuousLinearMap.comp_apply, modulatedExpInclQuotientMap_mk,
      modulatedExpToSchwartzQuotientMap_mk]
    have hcomp : modulatedExpToSchwartz I₁ h0 (modulatedExpIncl hI φ) =
        modulatedExpToSchwartz I₂ (hI h0) φ := by
      ext χ u; simp
    exact congrArg
      (LinearMap.range (modulatedSchwartzIterDiffOp (G := G) S).toLinearMap).mkQ hcomp

end QuotientMaps

/-! ### `G₁`-isotypic projectors and direct product injectivity on quotients -/

section IsotypicCompatibility

/-- Continuous linear `G₁`-isotypic projector `Π_χ` induced on `S_I(G) / P_S S_I(G)`. -/
def modulatedExpQuotientIsotypicProj (I : Set ℝ) (S : List G)
    (χ : PontryaginDual (normOneSubgroup G)) :
    (ModulatedExpSchwartz G I ⧸
      LinearMap.range (modulatedExpIterDiffOp (G := G) I S).toLinearMap) →L[ℂ]
    (ModulatedExpSchwartz G I ⧸
      LinearMap.range (modulatedExpIterDiffOp (G := G) I S).toLinearMap) :=
  quotientProj (modulatedExpIterDiffOp I S) (modulatedExpIsotypicProj I χ)
    (modulatedExpIsotypicProj_comp_iterDiffOp I χ S)

/-- Continuous linear `G₁`-isotypic projector `Π_χ` induced on `S(G) / P_S S(G)`. -/
def modulatedSchwartzQuotientIsotypicProj (S : List G)
    (χ : PontryaginDual (normOneSubgroup G)) :
    (ModulatedSchwartz G ⧸
      LinearMap.range (modulatedSchwartzIterDiffOp (G := G) S).toLinearMap) →L[ℂ]
    (ModulatedSchwartz G ⧸
      LinearMap.range (modulatedSchwartzIterDiffOp (G := G) S).toLinearMap) :=
  quotientProj (modulatedSchwartzIterDiffOp S) (modulatedSchwartzIsotypicProj χ)
    (modulatedSchwartzIsotypicProj_comp_iterDiffOp χ S)

@[simp]
theorem modulatedExpQuotientIsotypicProj_mk (I : Set ℝ) (S : List G)
    (χ : PontryaginDual (normOneSubgroup G)) (φ : ModulatedExpSchwartz G I) :
    modulatedExpQuotientIsotypicProj I S χ (Submodule.Quotient.mk φ) =
      Submodule.Quotient.mk (modulatedExpIsotypicProj I χ φ) :=
  quotientProj_mk ..

@[simp]
theorem modulatedSchwartzQuotientIsotypicProj_mk (S : List G)
    (χ : PontryaginDual (normOneSubgroup G)) (φ : ModulatedSchwartz G) :
    modulatedSchwartzQuotientIsotypicProj S χ (Submodule.Quotient.mk φ) =
      Submodule.Quotient.mk (modulatedSchwartzIsotypicProj χ φ) :=
  quotientProj_mk ..

/-- `modulatedExpQuotientIsotypicProj` is idempotent. -/
theorem modulatedExpQuotientIsotypicProj_idempotent (I : Set ℝ) (S : List G)
    (χ : PontryaginDual (normOneSubgroup G)) :
    (modulatedExpQuotientIsotypicProj (G := G) I S χ).comp
        (modulatedExpQuotientIsotypicProj I S χ) =
      modulatedExpQuotientIsotypicProj I S χ :=
  quotientProj_comp_self _ _ _ (modulatedExpIsotypicProj_idempotent I χ)

/-- `modulatedSchwartzQuotientIsotypicProj` is idempotent. -/
theorem modulatedSchwartzQuotientIsotypicProj_idempotent (S : List G)
    (χ : PontryaginDual (normOneSubgroup G)) :
    (modulatedSchwartzQuotientIsotypicProj (G := G) S χ).comp
        (modulatedSchwartzQuotientIsotypicProj S χ) =
      modulatedSchwartzQuotientIsotypicProj S χ :=
  quotientProj_comp_self _ _ _ (modulatedSchwartzIsotypicProj_idempotent χ)

/-- `modulatedEntireToExpQuotientMap` intertwines `G₁`-isotypic projections. -/
theorem modulatedEntireToExpQuotientMap_comm_isotypicProj (I : Set ℝ) (S : List G)
    (χ : PontryaginDual (normOneSubgroup G)) :
    (modulatedExpQuotientIsotypicProj (G := G) I S χ).comp
        (modulatedEntireToExpQuotientMap I S) =
      (modulatedEntireToExpQuotientMap I S).comp
        (modulatedExpQuotientIsotypicProj Set.univ S χ) := by
  refine ContinuousLinearMap.ext fun q ↦ ?_
  induction q using Submodule.Quotient.induction_on with
  | _ φ =>
    simp only [ContinuousLinearMap.comp_apply, modulatedEntireToExpQuotientMap_mk,
      modulatedExpQuotientIsotypicProj_mk]
    have hInter : modulatedEntireToExp I (modulatedExpIsotypicProj Set.univ χ φ) =
        modulatedExpIsotypicProj I χ (modulatedEntireToExp I φ) := by
      rw [modulatedEntireToExp_eq_expIncl]
      exact DFunLike.congr_fun
        (modulatedExpIncl_comp_isotypicProj (G := G) (Set.subset_univ I) χ) φ
    exact congrArg
      (LinearMap.range (modulatedExpIterDiffOp (G := G) I S).toLinearMap).mkQ hInter.symm

/-- `modulatedExpToSchwartzQuotientMap` intertwines `G₁`-isotypic projections. -/
theorem modulatedExpToSchwartzQuotientMap_comm_isotypicProj (I : Set ℝ) (h0 : (0 : ℝ) ∈ I)
    (S : List G) (χ : PontryaginDual (normOneSubgroup G)) :
    (modulatedSchwartzQuotientIsotypicProj (G := G) S χ).comp
        (modulatedExpToSchwartzQuotientMap I h0 S) =
      (modulatedExpToSchwartzQuotientMap I h0 S).comp
        (modulatedExpQuotientIsotypicProj I S χ) := by
  refine ContinuousLinearMap.ext fun q ↦ ?_
  induction q using Submodule.Quotient.induction_on with
  | _ φ =>
    simp only [ContinuousLinearMap.comp_apply, modulatedExpToSchwartzQuotientMap_mk,
      modulatedSchwartzQuotientIsotypicProj_mk, modulatedExpQuotientIsotypicProj_mk]
    exact congrArg
      (LinearMap.range (modulatedSchwartzIterDiffOp (G := G) S).toLinearMap).mkQ
      (DFunLike.congr_fun (modulatedExpToSchwartz_comp_isotypicProj (G := G) I h0 χ) φ).symm

/-- `modulatedEntireToSchwartzQuotientMap` intertwines `G₁`-isotypic projections. -/
theorem modulatedEntireToSchwartzQuotientMap_comm_isotypicProj (S : List G)
    (χ : PontryaginDual (normOneSubgroup G)) :
    (modulatedSchwartzQuotientIsotypicProj (G := G) S χ).comp
        (modulatedEntireToSchwartzQuotientMap S) =
      (modulatedEntireToSchwartzQuotientMap S).comp
        (modulatedExpQuotientIsotypicProj Set.univ S χ) :=
  modulatedExpToSchwartzQuotientMap_comm_isotypicProj Set.univ (Set.mem_univ 0) S χ

/-- Canonical linear topological identification of the `χ`-isotypic part of `S_I(G) / P_S S_I(G)`
with the quotient of the `χ`-isotypic component `S_I(G)(χ)` by `P_S S_I(G) ∩ S_I(G)(χ)`. -/
def modulatedExpQuotientIsotypicEquiv (I : Set ℝ) (S : List G)
    (χ : PontryaginDual (normOneSubgroup G)) :
    LinearMap.range (modulatedExpQuotientIsotypicProj (G := G) I S χ).toLinearMap ≃L[ℂ]
      ((LinearMap.range (modulatedExpIsotypicProj (G := G) I χ).toLinearMap) ⧸
        ((LinearMap.range (modulatedExpIterDiffOp (G := G) I S).toLinearMap).comap
          (LinearMap.range (modulatedExpIsotypicProj (G := G) I χ).toLinearMap).subtype)) :=
  quotientEquivOfIntertwiningProj
    (modulatedExpIterDiffOp I S)
    (modulatedExpIsotypicProj I χ)
    (modulatedExpIsotypicProj_comp_iterDiffOp I χ S)
    (modulatedExpIsotypicProj_idempotent I χ)

/-- Canonical linear topological identification of the `χ`-isotypic part of `S(G) / P_S S(G)`
with the quotient of the `χ`-isotypic component `S(G)(χ)` by `P_S S(G) ∩ S(G)(χ)`. -/
def modulatedSchwartzQuotientIsotypicEquiv (S : List G)
    (χ : PontryaginDual (normOneSubgroup G)) :
    LinearMap.range (modulatedSchwartzQuotientIsotypicProj (G := G) S χ).toLinearMap ≃L[ℂ]
      ((LinearMap.range (modulatedSchwartzIsotypicProj (G := G) χ).toLinearMap) ⧸
        ((LinearMap.range (modulatedSchwartzIterDiffOp (G := G) S).toLinearMap).comap
          (LinearMap.range (modulatedSchwartzIsotypicProj (G := G) χ).toLinearMap).subtype)) :=
  quotientEquivOfIntertwiningProj
    (modulatedSchwartzIterDiffOp S)
    (modulatedSchwartzIsotypicProj χ)
    (modulatedSchwartzIsotypicProj_comp_iterDiffOp χ S)
    (modulatedSchwartzIsotypicProj_idempotent χ)

/-- Canonical continuous linear product map on quotients:
`S_I(G) / P_S S_I(G) →L[ℂ] ∏ χ, (S_I(G) / P_S S_I(G))(χ)`. -/
def modulatedExpQuotientIsotypicProduct (I : Set ℝ) (S : List G) :
    (ModulatedExpSchwartz G I ⧸
      LinearMap.range (modulatedExpIterDiffOp (G := G) I S).toLinearMap) →L[ℂ]
      (∀ χ : PontryaginDual (normOneSubgroup G),
        LinearMap.range (modulatedExpQuotientIsotypicProj (G := G) I S χ).toLinearMap) :=
  ContinuousLinearMap.pi fun χ ↦
    (modulatedExpQuotientIsotypicProj I S χ).codRestrict _ fun q ↦ ⟨q, rfl⟩

/-- Canonical continuous linear product map on quotients:
`S(G) / P_S S(G) →L[ℂ] ∏ χ, (S(G) / P_S S(G))(χ)`. -/
def modulatedSchwartzQuotientIsotypicProduct (S : List G) :
    (ModulatedSchwartz G ⧸
      LinearMap.range (modulatedSchwartzIterDiffOp (G := G) S).toLinearMap) →L[ℂ]
      (∀ χ : PontryaginDual (normOneSubgroup G),
        LinearMap.range (modulatedSchwartzQuotientIsotypicProj (G := G) S χ).toLinearMap) :=
  ContinuousLinearMap.pi fun χ ↦
    (modulatedSchwartzQuotientIsotypicProj S χ).codRestrict _ fun q ↦ ⟨q, rfl⟩

/-- The canonical product map `S(G) / P_S S(G) → ∏ χ, (S(G) / P_S S(G))(χ)` is injective whenever
`1 < modReal γ` for all `γ ∈ S`. -/
theorem modulatedSchwartzQuotientIsotypicProduct_injective (S : List G)
    (hS : ∀ γ ∈ S, 1 < modReal γ) :
    Function.Injective (modulatedSchwartzQuotientIsotypicProduct (G := G) S) := by
  rw [injective_iff_map_eq_zero]
  intro q hq
  induction q using Submodule.Quotient.induction_on with
  | _ φ =>
    rw [Submodule.Quotient.mk_eq_zero, range_modulatedSchwartzIterDiffOp_eq_ker S hS,
      LinearMap.mem_ker]
    apply modulatedExpIsotypicProduct_injective Set.univ
    rw [map_zero]
    refine funext fun χ ↦ Subtype.ext ?_
    have hχ : modulatedSchwartzQuotientIsotypicProj S χ (Submodule.Quotient.mk φ) = 0 :=
      congrArg (fun f ↦ (f χ).1) hq
    rw [modulatedSchwartzQuotientIsotypicProj_mk, Submodule.Quotient.mk_eq_zero] at hχ
    obtain ⟨ψ, hψ⟩ := hχ
    have hcomm := DFunLike.congr_fun
      (modulatedExpIsotypicProj_comp_iterProjToEntire (G := G) χ S hS) φ
    have hQ0 := DFunLike.congr_fun
      (modulatedSchwartzIterProjToEntire_comp_iterDiffOp (G := G) S hS) ψ
    simp only [ContinuousLinearMap.comp_apply, zero_apply] at hcomm hQ0
    rw [modulatedExpIsotypicProduct_apply]
    simp only [ContinuousLinearMap.coe_coe] at hψ ⊢
    rw [hcomm, ← hψ, hQ0]
    rfl

/-- The canonical product map `S_I(G) / P_S S_I(G) → ∏ χ, (S_I(G) / P_S S_I(G))(χ)` is injective
directly whenever `0 ∈ I` and `1 < modReal γ` for all `γ ∈ S`. -/
theorem modulatedExpQuotientIsotypicProduct_injective (I : Set ℝ) (h0 : (0 : ℝ) ∈ I) (S : List G)
    (hS : ∀ γ ∈ S, 1 < modReal γ) :
    Function.Injective (modulatedExpQuotientIsotypicProduct (G := G) I S) := by
  rw [injective_iff_map_eq_zero]
  intro q hq
  induction q using Submodule.Quotient.induction_on with
  | _ φ =>
    rw [Submodule.Quotient.mk_eq_zero, range_modulatedExpIterDiffOp_eq_ker I h0 S hS,
      LinearMap.mem_ker]
    apply modulatedExpIsotypicProduct_injective Set.univ
    rw [map_zero]
    refine funext fun χ ↦ Subtype.ext ?_
    have hχ : modulatedExpQuotientIsotypicProj I S χ (Submodule.Quotient.mk φ) = 0 :=
      congrArg (fun f ↦ (f χ).1) hq
    rw [modulatedExpQuotientIsotypicProj_mk, Submodule.Quotient.mk_eq_zero] at hχ
    obtain ⟨ψ, hψ⟩ := hχ
    have hcomm := DFunLike.congr_fun
      (modulatedExpIsotypicProj_comp_iterProjToEntire (G := G) χ S hS)
      (modulatedExpToSchwartz I h0 φ)
    have hSχ := DFunLike.congr_fun
      (modulatedExpToSchwartz_comp_isotypicProj (G := G) I h0 χ) φ
    have hSP := DFunLike.congr_fun (modulatedExpToSchwartz_comp_iterDiffOp (G := G) I h0 S) ψ
    have hQ0 := DFunLike.congr_fun
      (modulatedSchwartzIterProjToEntire_comp_iterDiffOp (G := G) S hS)
      (modulatedExpToSchwartz I h0 ψ)
    simp only [ContinuousLinearMap.comp_apply, zero_apply] at hcomm hSχ hSP hQ0
    simp only [ContinuousLinearMap.coe_coe] at hψ ⊢
    rw [modulatedExpIsotypicProduct_apply, modulatedExpIterProjToEntire_apply]
    have hψ' : modulatedExpIterDiffOp I S ψ = modulatedExpIsotypicProj I χ φ := hψ
    rw [hcomm, ← hSχ, ← hψ', hSP, hQ0]
    rfl

end IsotypicCompatibility

/-! ### Inductive 3×3 diagram and algebraic bijectivity -/

section ExactDiagram

/-- Canonical inclusion `P_γ(S_I(G)) / P_{γ :: S₀}(S_I(G)) →L[ℂ] S_I(G) / P_{γ :: S₀}(S_I(G))`. -/
def modulatedExpQuotientRangeIncl (I : Set ℝ) (γ : G) (S₀ : List G) :
    ((LinearMap.range (modulatedExpDiffOp (G := G) I γ).toLinearMap) ⧸
      ((LinearMap.range (modulatedExpIterDiffOp (G := G) I (γ :: S₀)).toLinearMap).comap
        (LinearMap.range (modulatedExpDiffOp (G := G) I γ).toLinearMap).subtype)) →L[ℂ]
    (ModulatedExpSchwartz G I ⧸
      LinearMap.range (modulatedExpIterDiffOp (G := G) I (γ :: S₀)).toLinearMap) :=
  ((LinearMap.range (modulatedExpIterDiffOp (G := G) I (γ :: S₀)).toLinearMap).comap
      (LinearMap.range (modulatedExpDiffOp (G := G) I γ).toLinearMap).subtype).liftQL
    ((LinearMap.range (modulatedExpIterDiffOp (G := G) I (γ :: S₀)).toLinearMap).mkQL.comp
      (LinearMap.range (modulatedExpDiffOp (G := G) I γ).toLinearMap).subtypeL)
    (fun _ hy ↦ (Submodule.Quotient.mk_eq_zero _).mpr hy)

/-- Canonical projection `S_I(G) / P_{γ :: S₀}(S_I(G)) →L[ℂ] S_I(G) / P_{[γ]}(S_I(G))`. -/
def modulatedExpQuotientProjHead (I : Set ℝ) (γ : G) (S₀ : List G) :
    (ModulatedExpSchwartz G I ⧸
      LinearMap.range (modulatedExpIterDiffOp (G := G) I (γ :: S₀)).toLinearMap) →L[ℂ]
    (ModulatedExpSchwartz G I ⧸
      LinearMap.range (modulatedExpIterDiffOp (G := G) I [γ]).toLinearMap) :=
  (LinearMap.range (modulatedExpIterDiffOp (G := G) I (γ :: S₀)).toLinearMap).liftQL
    (LinearMap.range (modulatedExpIterDiffOp (G := G) I [γ]).toLinearMap).mkQL <| by
      rintro _ ⟨ψ, rfl⟩
      rw [LinearMap.mem_ker]
      change Submodule.Quotient.mk (modulatedExpIterDiffOp I (γ :: S₀) ψ) =
        (0 : ModulatedExpSchwartz G I ⧸
          LinearMap.range (modulatedExpIterDiffOp (G := G) I [γ]).toLinearMap)
      rw [Submodule.Quotient.mk_eq_zero, modulatedExpIterDiffOp_singleton,
        modulatedExpIterDiffOp_cons]
      exact ⟨modulatedExpIterDiffOp I S₀ ψ, rfl⟩

/-- Canonical inclusion `P_γ(S(G)) / P_{γ :: S₀}(S(G)) →L[ℂ] S(G) / P_{γ :: S₀}(S(G))`. -/
def modulatedSchwartzQuotientRangeIncl (γ : G) (S₀ : List G) :
    ((LinearMap.range (modulatedSchwartzDiffOp (G := G) γ).toLinearMap) ⧸
      ((LinearMap.range (modulatedSchwartzIterDiffOp (G := G) (γ :: S₀)).toLinearMap).comap
        (LinearMap.range (modulatedSchwartzDiffOp (G := G) γ).toLinearMap).subtype)) →L[ℂ]
    (ModulatedSchwartz G ⧸
      LinearMap.range (modulatedSchwartzIterDiffOp (G := G) (γ :: S₀)).toLinearMap) :=
  ((LinearMap.range (modulatedSchwartzIterDiffOp (G := G) (γ :: S₀)).toLinearMap).comap
      (LinearMap.range (modulatedSchwartzDiffOp (G := G) γ).toLinearMap).subtype).liftQL
    ((LinearMap.range (modulatedSchwartzIterDiffOp (G := G) (γ :: S₀)).toLinearMap).mkQL.comp
      (LinearMap.range (modulatedSchwartzDiffOp (G := G) γ).toLinearMap).subtypeL)
    (fun _ hy ↦ (Submodule.Quotient.mk_eq_zero _).mpr hy)

/-- Canonical projection `S(G) / P_{γ :: S₀}(S(G)) →L[ℂ] S(G) / P_{[γ]}(S(G))`. -/
def modulatedSchwartzQuotientProjHead (γ : G) (S₀ : List G) :
    (ModulatedSchwartz G ⧸
      LinearMap.range (modulatedSchwartzIterDiffOp (G := G) (γ :: S₀)).toLinearMap) →L[ℂ]
    (ModulatedSchwartz G ⧸
      LinearMap.range (modulatedSchwartzIterDiffOp (G := G) [γ]).toLinearMap) :=
  (LinearMap.range (modulatedSchwartzIterDiffOp (G := G) (γ :: S₀)).toLinearMap).liftQL
    (LinearMap.range (modulatedSchwartzIterDiffOp (G := G) [γ]).toLinearMap).mkQL <| by
      rintro _ ⟨ψ, rfl⟩
      rw [LinearMap.mem_ker]
      change Submodule.Quotient.mk (modulatedSchwartzIterDiffOp (γ :: S₀) ψ) =
        (0 : ModulatedSchwartz G ⧸
          LinearMap.range (modulatedSchwartzIterDiffOp (G := G) [γ]).toLinearMap)
      rw [Submodule.Quotient.mk_eq_zero, modulatedSchwartzIterDiffOp_singleton,
        modulatedSchwartzIterDiffOp_cons]
      exact ⟨modulatedSchwartzIterDiffOp S₀ ψ, rfl⟩

@[simp]
theorem modulatedExpQuotientRangeIncl_mk (I : Set ℝ) (γ : G) (S₀ : List G)
    (y : LinearMap.range (modulatedExpDiffOp (G := G) I γ).toLinearMap) :
    modulatedExpQuotientRangeIncl I γ S₀ (Submodule.Quotient.mk y) =
      Submodule.Quotient.mk y.1 := by rfl

@[simp]
theorem modulatedExpQuotientProjHead_mk (I : Set ℝ) (γ : G) (S₀ : List G)
    (φ : ModulatedExpSchwartz G I) :
    modulatedExpQuotientProjHead I γ S₀ (Submodule.Quotient.mk φ) =
      Submodule.Quotient.mk φ := by rfl

@[simp]
theorem modulatedSchwartzQuotientRangeIncl_mk (γ : G) (S₀ : List G)
    (y : LinearMap.range (modulatedSchwartzDiffOp (G := G) γ).toLinearMap) :
    modulatedSchwartzQuotientRangeIncl γ S₀ (Submodule.Quotient.mk y) =
      Submodule.Quotient.mk y.1 := by rfl

@[simp]
theorem modulatedSchwartzQuotientProjHead_mk (γ : G) (S₀ : List G)
    (φ : ModulatedSchwartz G) :
    modulatedSchwartzQuotientProjHead γ S₀ (Submodule.Quotient.mk φ) =
      Submodule.Quotient.mk φ := by rfl

/-- Exactness at the left term on `S_I(G)`: `modulatedExpQuotientRangeIncl` is injective. -/
theorem modulatedExpQuotientRangeIncl_injective (I : Set ℝ) (γ : G) (S₀ : List G) :
    Function.Injective (modulatedExpQuotientRangeIncl (G := G) I γ S₀) := by
  intro q₁ q₂ hEq
  induction q₁ using Submodule.Quotient.induction_on with
  | _ y₁ =>
    induction q₂ using Submodule.Quotient.induction_on with
    | _ y₂ =>
      change Submodule.Quotient.mk y₁.1 = Submodule.Quotient.mk y₂.1 at hEq
      rw [Submodule.Quotient.eq] at hEq ⊢
      exact hEq

/-- Exactness at the right term on `S_I(G)`: `modulatedExpQuotientProjHead` is surjective. -/
theorem modulatedExpQuotientProjHead_surjective (I : Set ℝ) (γ : G) (S₀ : List G) :
    Function.Surjective (modulatedExpQuotientProjHead (G := G) I γ S₀) := by
  intro q
  induction q using Submodule.Quotient.induction_on with
  | _ φ => exact ⟨Submodule.Quotient.mk φ, rfl⟩

/-- Exactness in the middle on `S_I(G)`:
`range (modulatedExpQuotientRangeIncl) = ker (modulatedExpQuotientProjHead)`. -/
theorem range_modulatedExpQuotientRangeIncl_eq_ker (I : Set ℝ) (γ : G) (S₀ : List G) :
    LinearMap.range (modulatedExpQuotientRangeIncl (G := G) I γ S₀).toLinearMap =
      LinearMap.ker (modulatedExpQuotientProjHead (G := G) I γ S₀).toLinearMap := by
  ext q
  induction q using Submodule.Quotient.induction_on with
  | _ φ =>
    constructor
    · rintro ⟨r, hr⟩
      induction r using Submodule.Quotient.induction_on with
      | _ y =>
        rw [LinearMap.mem_ker]
        have hEq : Submodule.Quotient.mk y.1 =
            (Submodule.Quotient.mk φ : ModulatedExpSchwartz G I ⧸
              LinearMap.range (modulatedExpIterDiffOp (G := G) I (γ :: S₀)).toLinearMap) := hr
        rw [Submodule.Quotient.eq] at hEq
        obtain ⟨ψ, hψ⟩ := hEq
        change Submodule.Quotient.mk φ = (0 : ModulatedExpSchwartz G I ⧸
          LinearMap.range (modulatedExpIterDiffOp (G := G) I [γ]).toLinearMap)
        rw [Submodule.Quotient.mk_eq_zero, modulatedExpIterDiffOp_singleton]
        obtain ⟨x, hx⟩ := y.2
        refine ⟨x - modulatedExpIterDiffOp I S₀ ψ, ?_⟩
        have hx' : modulatedExpDiffOp I γ x = y.1 := hx
        have hsub : y.1 - φ = modulatedExpDiffOp I γ (modulatedExpIterDiffOp I S₀ ψ) := by
          simpa [modulatedExpIterDiffOp_cons] using hψ.symm
        change modulatedExpDiffOp I γ (x - modulatedExpIterDiffOp I S₀ ψ) = φ
        rw [map_sub, hx', ← hsub]
        abel
    · intro hker
      rw [LinearMap.mem_ker] at hker
      change Submodule.Quotient.mk φ = (0 : ModulatedExpSchwartz G I ⧸
        LinearMap.range (modulatedExpIterDiffOp (G := G) I [γ]).toLinearMap) at hker
      rw [Submodule.Quotient.mk_eq_zero, modulatedExpIterDiffOp_singleton] at hker
      exact ⟨Submodule.Quotient.mk ⟨φ, hker⟩, rfl⟩

/-- Exactness at the left term on `S(G)`: `modulatedSchwartzQuotientRangeIncl` is injective. -/
theorem modulatedSchwartzQuotientRangeIncl_injective (γ : G) (S₀ : List G) :
    Function.Injective (modulatedSchwartzQuotientRangeIncl (G := G) γ S₀) := by
  intro q₁ q₂ hEq
  induction q₁ using Submodule.Quotient.induction_on with
  | _ y₁ =>
    induction q₂ using Submodule.Quotient.induction_on with
    | _ y₂ =>
      change Submodule.Quotient.mk y₁.1 = Submodule.Quotient.mk y₂.1 at hEq
      rw [Submodule.Quotient.eq] at hEq ⊢
      exact hEq

/-- Exactness at the right term on `S(G)`: `modulatedSchwartzQuotientProjHead` is surjective. -/
theorem modulatedSchwartzQuotientProjHead_surjective (γ : G) (S₀ : List G) :
    Function.Surjective (modulatedSchwartzQuotientProjHead (G := G) γ S₀) := by
  intro q
  induction q using Submodule.Quotient.induction_on with
  | _ φ => exact ⟨Submodule.Quotient.mk φ, rfl⟩

/-- Exactness in the middle on `S(G)`:
`range (modulatedSchwartzQuotientRangeIncl) = ker (modulatedSchwartzQuotientProjHead)`. -/
theorem range_modulatedSchwartzQuotientRangeIncl_eq_ker (γ : G) (S₀ : List G) :
    LinearMap.range (modulatedSchwartzQuotientRangeIncl (G := G) γ S₀).toLinearMap =
      LinearMap.ker (modulatedSchwartzQuotientProjHead (G := G) γ S₀).toLinearMap := by
  ext q
  induction q using Submodule.Quotient.induction_on with
  | _ φ =>
    constructor
    · rintro ⟨r, hr⟩
      induction r using Submodule.Quotient.induction_on with
      | _ y =>
        rw [LinearMap.mem_ker]
        have hEq : Submodule.Quotient.mk y.1 =
            (Submodule.Quotient.mk φ : ModulatedSchwartz G ⧸
              LinearMap.range (modulatedSchwartzIterDiffOp (G := G) (γ :: S₀)).toLinearMap) := hr
        rw [Submodule.Quotient.eq] at hEq
        obtain ⟨ψ, hψ⟩ := hEq
        change Submodule.Quotient.mk φ = (0 : ModulatedSchwartz G ⧸
          LinearMap.range (modulatedSchwartzIterDiffOp (G := G) [γ]).toLinearMap)
        rw [Submodule.Quotient.mk_eq_zero, modulatedSchwartzIterDiffOp_singleton]
        obtain ⟨x, hx⟩ := y.2
        refine ⟨x - modulatedSchwartzIterDiffOp S₀ ψ, ?_⟩
        have hx' : modulatedSchwartzDiffOp γ x = y.1 := hx
        have hsub : y.1 - φ = modulatedSchwartzDiffOp γ (modulatedSchwartzIterDiffOp S₀ ψ) := by
          simpa [modulatedSchwartzIterDiffOp_cons] using hψ.symm
        change modulatedSchwartzDiffOp γ (x - modulatedSchwartzIterDiffOp S₀ ψ) = φ
        rw [map_sub, hx', ← hsub]
        abel
    · intro hker
      rw [LinearMap.mem_ker] at hker
      change Submodule.Quotient.mk φ = (0 : ModulatedSchwartz G ⧸
        LinearMap.range (modulatedSchwartzIterDiffOp (G := G) [γ]).toLinearMap) at hker
      rw [Submodule.Quotient.mk_eq_zero, modulatedSchwartzIterDiffOp_singleton] at hker
      exact ⟨Submodule.Quotient.mk ⟨φ, hker⟩, rfl⟩

private def quotientEqCLM {E : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    {N₁ N₂ : Submodule ℂ E} (h : N₁ = N₂) :
    (E ⧸ N₁) ≃L[ℂ] (E ⧸ N₂) :=
  ContinuousLinearEquiv.equivOfInverse
    (N₁.liftQL N₂.mkQL fun _ hx ↦ by
      rw [LinearMap.mem_ker]
      exact (Submodule.Quotient.mk_eq_zero N₂).mpr (h ▸ hx))
    (N₂.liftQL N₁.mkQL fun _ hx ↦ by
      rw [LinearMap.mem_ker]
      exact (Submodule.Quotient.mk_eq_zero N₁).mpr (h.symm ▸ hx))
    (fun q ↦ by induction q using Submodule.Quotient.induction_on with | _ _ => rfl)
    (fun q ↦ by induction q using Submodule.Quotient.induction_on with | _ _ => rfl)

private lemma quotientEqCLM_mk {E : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    {N₁ N₂ : Submodule ℂ E} (h : N₁ = N₂) (x : E) :
    quotientEqCLM h (Submodule.Quotient.mk x) = Submodule.Quotient.mk x := rfl

private lemma quotientEqCLM_symm_mk {E : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    {N₁ N₂ : Submodule ℂ E} (h : N₁ = N₂) (x : E) :
    (quotientEqCLM h).symm (Submodule.Quotient.mk x) = Submodule.Quotient.mk x := rfl

/-- Topological isomorphism `S_I(G) / P_{S₀}(S_I(G)) ≃L[ℂ] P_γ(S_I(G)) / P_{γ :: S₀}(S_I(G))`
induced by `P_γ` (using its continuous left inverse `R_γ` when `0 ∈ I`). -/
def modulatedExpQuotientTailEquiv (I : Set ℝ) (h0 : (0 : ℝ) ∈ I) {γ : G} (hγ : 1 < modReal γ)
    (S₀ : List G) :
    (ModulatedExpSchwartz G I ⧸
      LinearMap.range (modulatedExpIterDiffOp (G := G) I S₀).toLinearMap) ≃L[ℂ]
    ((LinearMap.range (modulatedExpDiffOp (G := G) I γ).toLinearMap) ⧸
      ((LinearMap.range (modulatedExpIterDiffOp (G := G) I (γ :: S₀)).toLinearMap).comap
        (LinearMap.range (modulatedExpDiffOp (G := G) I γ).toLinearMap).subtype)) :=
  (quotientRangeEquivOfLeftInverse
    (modulatedExpDiffOp I γ)
    (modulatedExpLeftInv I h0 hγ)
    (modulatedExpIterDiffOp I S₀)
    (modulatedExpLeftInv_comp_diffOp I h0 hγ)).trans
    (quotientEqCLM (by rw [modulatedExpIterDiffOp_cons]; rfl))

@[simp]
theorem modulatedExpQuotientTailEquiv_mk (I : Set ℝ) (h0 : (0 : ℝ) ∈ I) {γ : G}
    (hγ : 1 < modReal γ) (S₀ : List G) (φ : ModulatedExpSchwartz G I) :
    modulatedExpQuotientTailEquiv I h0 hγ S₀ (Submodule.Quotient.mk φ) =
      Submodule.Quotient.mk ⟨modulatedExpDiffOp I γ φ,
        LinearMap.mem_range.mpr ⟨φ, rfl⟩⟩ := by
  rw [modulatedExpQuotientTailEquiv, ContinuousLinearEquiv.trans_apply,
    quotientRangeEquivOfLeftInverse_mk, quotientEqCLM_mk]

@[simp]
theorem modulatedExpQuotientTailEquiv_symm_mk (I : Set ℝ) (h0 : (0 : ℝ) ∈ I) {γ : G}
    (hγ : 1 < modReal γ) (S₀ : List G)
    (y : LinearMap.range (modulatedExpDiffOp (G := G) I γ).toLinearMap) :
    (modulatedExpQuotientTailEquiv I h0 hγ S₀).symm (Submodule.Quotient.mk y) =
      Submodule.Quotient.mk (modulatedExpLeftInv I h0 hγ y.1) := by
  rw [modulatedExpQuotientTailEquiv, ContinuousLinearEquiv.symm_trans_apply,
    quotientEqCLM_symm_mk]
  exact quotientRangeEquivOfLeftInverse_symm_mk ..

/-- Topological isomorphism `S(G) / P_{S₀}(S(G)) ≃L[ℂ] P_γ(S(G)) / P_{γ :: S₀}(S(G))`
induced by `P_γ` (using its continuous left inverse `R_γ`). -/
def modulatedSchwartzQuotientTailEquiv {γ : G} (hγ : 1 < modReal γ) (S₀ : List G) :
    (ModulatedSchwartz G ⧸
      LinearMap.range (modulatedSchwartzIterDiffOp (G := G) S₀).toLinearMap) ≃L[ℂ]
    ((LinearMap.range (modulatedSchwartzDiffOp (G := G) γ).toLinearMap) ⧸
      ((LinearMap.range (modulatedSchwartzIterDiffOp (G := G) (γ :: S₀)).toLinearMap).comap
        (LinearMap.range (modulatedSchwartzDiffOp (G := G) γ).toLinearMap).subtype)) :=
  (quotientRangeEquivOfLeftInverse
    (modulatedSchwartzDiffOp γ)
    (modulatedSchwartzLeftInv hγ)
    (modulatedSchwartzIterDiffOp S₀)
    (modulatedSchwartzLeftInv_comp_diffOp hγ)).trans
    (quotientEqCLM (by rw [modulatedSchwartzIterDiffOp_cons]; rfl))

@[simp]
theorem modulatedSchwartzQuotientTailEquiv_mk {γ : G} (hγ : 1 < modReal γ) (S₀ : List G)
    (φ : ModulatedSchwartz G) :
    modulatedSchwartzQuotientTailEquiv hγ S₀ (Submodule.Quotient.mk φ) =
      Submodule.Quotient.mk ⟨modulatedSchwartzDiffOp γ φ,
        LinearMap.mem_range.mpr ⟨φ, rfl⟩⟩ := by
  rw [modulatedSchwartzQuotientTailEquiv, ContinuousLinearEquiv.trans_apply,
    quotientRangeEquivOfLeftInverse_mk, quotientEqCLM_mk]

@[simp]
theorem modulatedSchwartzQuotientTailEquiv_symm_mk {γ : G} (hγ : 1 < modReal γ) (S₀ : List G)
    (y : LinearMap.range (modulatedSchwartzDiffOp (G := G) γ).toLinearMap) :
    (modulatedSchwartzQuotientTailEquiv hγ S₀).symm (Submodule.Quotient.mk y) =
      Submodule.Quotient.mk (modulatedSchwartzLeftInv hγ y.1) := by
  rw [modulatedSchwartzQuotientTailEquiv, ContinuousLinearEquiv.symm_trans_apply,
    quotientEqCLM_symm_mk]
  exact quotientRangeEquivOfLeftInverse_symm_mk ..

/-- Forward continuous linear map on range quotients:
`P_γ S_E(G) / P_{γ :: S₀} S_E(G) →L[ℂ] P_γ S_I(G) / P_{γ :: S₀} S_I(G)`. -/
def modulatedEntireToExpRangeQuotientMap (I : Set ℝ) (γ : G) (S₀ : List G) :
    ((LinearMap.range (modulatedExpDiffOp (G := G) Set.univ γ).toLinearMap) ⧸
      ((LinearMap.range (modulatedExpIterDiffOp (G := G) Set.univ (γ :: S₀)).toLinearMap).comap
        (LinearMap.range (modulatedExpDiffOp (G := G) Set.univ γ).toLinearMap).subtype)) →L[ℂ]
    ((LinearMap.range (modulatedExpDiffOp (G := G) I γ).toLinearMap) ⧸
      ((LinearMap.range (modulatedExpIterDiffOp (G := G) I (γ :: S₀)).toLinearMap).comap
        (LinearMap.range (modulatedExpDiffOp (G := G) I γ).toLinearMap).subtype)) :=
  let S₁E := LinearMap.range (modulatedExpDiffOp (G := G) Set.univ γ).toLinearMap
  let S₁I := LinearMap.range (modulatedExpDiffOp (G := G) I γ).toLinearMap
  let N₁E := (LinearMap.range
    (modulatedExpIterDiffOp (G := G) Set.univ (γ :: S₀)).toLinearMap).comap S₁E.subtype
  let N₁I := (LinearMap.range (modulatedExpIterDiffOp (G := G) I (γ :: S₀)).toLinearMap).comap
    S₁I.subtype
  let res : S₁E →L[ℂ] S₁I :=
    ((modulatedEntireToExp I).comp S₁E.subtypeL).codRestrict S₁I fun ⟨_, ψ, hψ⟩ ↦
      ⟨modulatedEntireToExp I ψ, by
        have hInter := DFunLike.congr_fun (modulatedEntireToExp_comp_iterDiffOp I [γ]) ψ
        simp only [modulatedExpIterDiffOp_singleton, ContinuousLinearMap.comp_apply] at hInter
        exact hInter.symm.trans (congrArg (modulatedEntireToExp I) hψ)⟩
  N₁E.liftQL (N₁I.mkQL.comp res) <| by
    rintro ⟨y, _⟩ ⟨ψ, hψ⟩
    rw [LinearMap.mem_ker]
    change Submodule.Quotient.mk (res ⟨y, _⟩) = (0 : S₁I ⧸ N₁I)
    rw [Submodule.Quotient.mk_eq_zero]
    refine ⟨modulatedEntireToExp I ψ, ?_⟩
    have hInter := DFunLike.congr_fun (modulatedEntireToExp_comp_iterDiffOp I (γ :: S₀)) ψ
    simp only [ContinuousLinearMap.comp_apply] at hInter
    change (modulatedExpIterDiffOp I (γ :: S₀) (modulatedEntireToExp I ψ)) =
      modulatedEntireToExp I y
    exact hInter.symm.trans (congrArg (modulatedEntireToExp I) hψ)

@[simp]
theorem modulatedEntireToExpRangeQuotientMap_mk (I : Set ℝ) (γ : G) (S₀ : List G)
    (φ : ModulatedEntireSchwartz G) :
    modulatedEntireToExpRangeQuotientMap I γ S₀
        (Submodule.Quotient.mk ⟨modulatedExpDiffOp Set.univ γ φ,
          LinearMap.mem_range.mpr ⟨φ, rfl⟩⟩) =
      Submodule.Quotient.mk ⟨modulatedExpDiffOp I γ (modulatedEntireToExp I φ),
        LinearMap.mem_range.mpr ⟨modulatedEntireToExp I φ, rfl⟩⟩ := by
  refine congrArg Submodule.Quotient.mk (Subtype.ext ?_)
  change modulatedEntireToExp I (modulatedExpDiffOp Set.univ γ φ) =
    modulatedExpDiffOp I γ (modulatedEntireToExp I φ)
  rw [modulatedEntireToExp_eq_expIncl]
  exact DFunLike.congr_fun (modulatedExpIncl_comp_diffOp (Set.subset_univ I) γ) φ

/-- Forward continuous linear map on range quotients when `0 ∈ I`:
`P_γ S_I(G) / P_{γ :: S₀} S_I(G) →L[ℂ] P_γ S(G) / P_{γ :: S₀} S(G)`. -/
def modulatedExpToSchwartzRangeQuotientMap (I : Set ℝ) (h0 : (0 : ℝ) ∈ I) (γ : G) (S₀ : List G) :
    ((LinearMap.range (modulatedExpDiffOp (G := G) I γ).toLinearMap) ⧸
      ((LinearMap.range (modulatedExpIterDiffOp (G := G) I (γ :: S₀)).toLinearMap).comap
        (LinearMap.range (modulatedExpDiffOp (G := G) I γ).toLinearMap).subtype)) →L[ℂ]
    ((LinearMap.range (modulatedSchwartzDiffOp (G := G) γ).toLinearMap) ⧸
      ((LinearMap.range (modulatedSchwartzIterDiffOp (G := G) (γ :: S₀)).toLinearMap).comap
        (LinearMap.range (modulatedSchwartzDiffOp (G := G) γ).toLinearMap).subtype)) :=
  let S₁I := LinearMap.range (modulatedExpDiffOp (G := G) I γ).toLinearMap
  let S₁S := LinearMap.range (modulatedSchwartzDiffOp (G := G) γ).toLinearMap
  let N₁I := (LinearMap.range (modulatedExpIterDiffOp (G := G) I (γ :: S₀)).toLinearMap).comap
    S₁I.subtype
  let N₁S := (LinearMap.range (modulatedSchwartzIterDiffOp (G := G) (γ :: S₀)).toLinearMap).comap
    S₁S.subtype
  let res : S₁I →L[ℂ] S₁S :=
    ((modulatedExpToSchwartz I h0).comp S₁I.subtypeL).codRestrict S₁S fun ⟨_, ψ, hψ⟩ ↦
      ⟨modulatedExpToSchwartz I h0 ψ, by
        have hInter := DFunLike.congr_fun (modulatedExpToSchwartz_comp_diffOp I h0 γ) ψ
        simp only [ContinuousLinearMap.comp_apply] at hInter
        exact hInter.symm.trans (congrArg (modulatedExpToSchwartz I h0) hψ)⟩
  N₁I.liftQL (N₁S.mkQL.comp res) <| by
    rintro ⟨y, _⟩ ⟨ψ, hψ⟩
    rw [LinearMap.mem_ker]
    change Submodule.Quotient.mk (res ⟨y, _⟩) = (0 : S₁S ⧸ N₁S)
    rw [Submodule.Quotient.mk_eq_zero]
    refine ⟨modulatedExpToSchwartz I h0 ψ, ?_⟩
    have hInter := DFunLike.congr_fun (modulatedExpToSchwartz_comp_iterDiffOp I h0 (γ :: S₀)) ψ
    simp only [ContinuousLinearMap.comp_apply] at hInter
    change (modulatedSchwartzIterDiffOp (γ :: S₀) (modulatedExpToSchwartz I h0 ψ)) =
      modulatedExpToSchwartz I h0 y
    exact hInter.symm.trans (congrArg (modulatedExpToSchwartz I h0) hψ)

@[simp]
theorem modulatedExpToSchwartzRangeQuotientMap_mk (I : Set ℝ) (h0 : (0 : ℝ) ∈ I) (γ : G)
    (S₀ : List G) (φ : ModulatedExpSchwartz G I) :
    modulatedExpToSchwartzRangeQuotientMap I h0 γ S₀
        (Submodule.Quotient.mk ⟨modulatedExpDiffOp I γ φ,
          LinearMap.mem_range.mpr ⟨φ, rfl⟩⟩) =
      Submodule.Quotient.mk ⟨modulatedSchwartzDiffOp γ (modulatedExpToSchwartz I h0 φ),
        LinearMap.mem_range.mpr ⟨modulatedExpToSchwartz I h0 φ, rfl⟩⟩ := by
  refine congrArg Submodule.Quotient.mk (Subtype.ext ?_)
  exact DFunLike.congr_fun (modulatedExpToSchwartz_comp_diffOp I h0 γ) φ

/-- Intertwining of `modulatedEntireToExpQuotientMap` and `modulatedEntireToExpRangeQuotientMap`
via `modulatedExpQuotientTailEquiv`. -/
theorem modulatedEntireToExp_tail_comm (I : Set ℝ) (h0 : (0 : ℝ) ∈ I) {γ : G} (hγ : 1 < modReal γ)
    (S₀ : List G) :
    (modulatedEntireToExpRangeQuotientMap (G := G) I γ S₀).comp
        (modulatedExpQuotientTailEquiv Set.univ (Set.mem_univ 0) hγ S₀).toContinuousLinearMap =
      (modulatedExpQuotientTailEquiv I h0 hγ S₀).toContinuousLinearMap.comp
        (modulatedEntireToExpQuotientMap I S₀) := by
  refine ContinuousLinearMap.ext fun q ↦ ?_
  induction q using Submodule.Quotient.induction_on with
  | _ φ => simp

/-- Intertwining of `modulatedExpToSchwartzQuotientMap` and
`modulatedExpToSchwartzRangeQuotientMap` via tail equivalences. -/
theorem modulatedExpToSchwartz_tail_comm (I : Set ℝ) (h0 : (0 : ℝ) ∈ I) {γ : G} (hγ : 1 < modReal γ)
    (S₀ : List G) :
    (modulatedExpToSchwartzRangeQuotientMap (G := G) I h0 γ S₀).comp
        (modulatedExpQuotientTailEquiv I h0 hγ S₀).toContinuousLinearMap =
      (modulatedSchwartzQuotientTailEquiv hγ S₀).toContinuousLinearMap.comp
        (modulatedExpToSchwartzQuotientMap I h0 S₀) := by
  refine ContinuousLinearMap.ext fun q ↦ ?_
  induction q using Submodule.Quotient.induction_on with
  | _ φ => simp

/-- Commutativity of the top-left square for forward maps (`S_E` to `S_I`). -/
theorem modulatedEntireToExpMap_diagram_left_comm (I : Set ℝ) (γ : G) (S₀ : List G) :
    (modulatedExpQuotientRangeIncl (G := G) I γ S₀).comp
        (modulatedEntireToExpRangeQuotientMap I γ S₀) =
      (modulatedEntireToExpQuotientMap I (γ :: S₀)).comp
        (modulatedExpQuotientRangeIncl Set.univ γ S₀) := by
  refine ContinuousLinearMap.ext fun q ↦ ?_
  induction q using Submodule.Quotient.induction_on with
  | _ y => rfl

/-- Commutativity of the top-right square for forward maps (`S_E` to `S_I`). -/
theorem modulatedEntireToExpMap_diagram_right_comm (I : Set ℝ) (γ : G) (S₀ : List G) :
    (modulatedExpQuotientProjHead (G := G) I γ S₀).comp
        (modulatedEntireToExpQuotientMap I (γ :: S₀)) =
      (modulatedEntireToExpQuotientMap I [γ]).comp
        (modulatedExpQuotientProjHead Set.univ γ S₀) := by
  refine ContinuousLinearMap.ext fun q ↦ ?_
  induction q using Submodule.Quotient.induction_on with
  | _ φ => simp

/-- Commutativity of the bottom-left square for forward maps (`S_I` to `S`). -/
theorem modulatedExpToSchwartzMap_diagram_left_comm (I : Set ℝ) (h0 : (0 : ℝ) ∈ I) (γ : G)
    (S₀ : List G) :
    (modulatedSchwartzQuotientRangeIncl (G := G) γ S₀).comp
        (modulatedExpToSchwartzRangeQuotientMap I h0 γ S₀) =
      (modulatedExpToSchwartzQuotientMap I h0 (γ :: S₀)).comp
        (modulatedExpQuotientRangeIncl I γ S₀) := by
  refine ContinuousLinearMap.ext fun q ↦ ?_
  induction q using Submodule.Quotient.induction_on with
  | _ y => rfl

/-- Commutativity of the bottom-right square for forward maps (`S_I` to `S`). -/
theorem modulatedExpToSchwartzMap_diagram_right_comm (I : Set ℝ) (h0 : (0 : ℝ) ∈ I) (γ : G)
    (S₀ : List G) :
    (modulatedSchwartzQuotientProjHead (G := G) γ S₀).comp
        (modulatedExpToSchwartzQuotientMap I h0 (γ :: S₀)) =
      (modulatedExpToSchwartzQuotientMap I h0 [γ]).comp
        (modulatedExpQuotientProjHead I γ S₀) := by
  refine ContinuousLinearMap.ext fun q ↦ ?_
  induction q using Submodule.Quotient.induction_on with
  | _ φ => simp

private lemma bijective_of_shortFive
    {A₁ B₁ C₁ A₂ B₂ C₂ : Type*}
    [AddCommGroup A₁] [Module ℂ A₁] [AddCommGroup B₁] [Module ℂ B₁]
    [AddCommGroup C₁] [Module ℂ C₁] [AddCommGroup A₂] [Module ℂ A₂]
    [AddCommGroup B₂] [Module ℂ B₂] [AddCommGroup C₂] [Module ℂ C₂]
    (i₁ : A₁ →ₗ[ℂ] B₁) (p₁ : B₁ →ₗ[ℂ] C₁) (i₂ : A₂ →ₗ[ℂ] B₂) (p₂ : B₂ →ₗ[ℂ] C₂)
    (hp₁ : Function.Surjective p₁)
    (h1 : LinearMap.range i₁ = LinearMap.ker p₁)
    (hi₂ : Function.Injective i₂)
    (h2 : LinearMap.range i₂ = LinearMap.ker p₂)
    (fA : A₁ →ₗ[ℂ] A₂) (fB : B₁ →ₗ[ℂ] B₂) (fC : C₁ →ₗ[ℂ] C₂)
    (hL : i₂.comp fA = fB.comp i₁) (hR : p₂.comp fB = fC.comp p₁)
    (hfA : Function.Bijective fA) (hfC : Function.Bijective fC) :
    Function.Bijective fB := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro b₁ hb₁
    have hp1 : p₁ b₁ = 0 := hfC.1 <| by
      have hEq := DFunLike.congr_fun hR b₁
      simp only [LinearMap.comp_apply, hb₁, map_zero] at hEq
      exact hEq.symm.trans (map_zero fC).symm
    have hker1 : b₁ ∈ LinearMap.range i₁ := h1 ▸ (LinearMap.mem_ker.mpr hp1)
    obtain ⟨a₁, rfl⟩ := hker1
    have ha1 : a₁ = 0 := hfA.1 <| hi₂ <| by
      have hEq := DFunLike.congr_fun hL a₁
      simp only [LinearMap.comp_apply, hb₁] at hEq
      exact hEq.trans ((congrArg i₂ (map_zero fA)).trans (map_zero i₂)).symm
    simp [ha1]
  · intro b₂
    obtain ⟨c₁, hc₁⟩ := hfC.2 (p₂ b₂)
    obtain ⟨b₁, hb₁⟩ := hp₁ c₁
    have hdiff_ker : b₂ - fB b₁ ∈ LinearMap.ker p₂ := by
      rw [LinearMap.mem_ker, map_sub]
      have hEq := DFunLike.congr_fun hR b₁
      simp only [LinearMap.comp_apply, hb₁, hc₁] at hEq
      rw [hEq, sub_self]
    have hdiff_rng : b₂ - fB b₁ ∈ LinearMap.range i₂ := h2 ▸ hdiff_ker
    obtain ⟨a₂, ha₂⟩ := hdiff_rng
    obtain ⟨a₁, ha₁⟩ := hfA.2 a₂
    refine ⟨b₁ + i₁ a₁, ?_⟩
    have hEq := DFunLike.congr_fun hL a₁
    simp only [LinearMap.comp_apply, ha₁] at hEq
    rw [map_add, ← hEq, ha₂]
    abel

private lemma modulatedEntireToExpQuotientMap_singleton_bijective (I : Set ℝ) (h0 : (0 : ℝ) ∈ I)
    {γ : G} (hγ : 1 < modReal γ) :
    Function.Bijective (modulatedEntireToExpQuotientMap (G := G) I [γ]) := by
  have hS1 : ∀ δ ∈ ([γ] : List G), 1 < modReal δ := by simpa using hγ
  refine ⟨?_, ?_⟩
  · rw [injective_iff_map_eq_zero]
    intro q hq
    induction q using Submodule.Quotient.induction_on with
    | _ φ =>
      rw [modulatedEntireToExpQuotientMap_mk, Submodule.Quotient.mk_eq_zero,
        range_modulatedExpIterDiffOp_eq_ker I h0 [γ] hS1, LinearMap.mem_ker] at hq
      rw [Submodule.Quotient.mk_eq_zero,
        range_modulatedExpIterDiffOp_eq_ker Set.univ (Set.mem_univ 0) [γ] hS1, LinearMap.mem_ker]
      simp only [ContinuousLinearMap.coe_coe] at hq ⊢
      rw [modulatedExpIterProjToEntire_apply, ← modulatedEntireToSchwartz_eq_expToSchwartz]
      have hcomp := DFunLike.congr_fun (modulatedExpToSchwartz_comp_entireToExp (G := G) I h0) φ
      simp only [ContinuousLinearMap.comp_apply] at hcomp
      rw [← hcomp]
      simpa [modulatedExpIterProjToEntire_apply] using hq
  · intro q
    induction q using Submodule.Quotient.induction_on with
    | _ φ =>
      refine ⟨Submodule.Quotient.mk (modulatedExpIterProjToEntire I h0 [γ] hS1 φ), ?_⟩
      rw [modulatedEntireToExpQuotientMap_mk, Submodule.Quotient.eq]
      refine ⟨-(modulatedExpIterLeftInv I h0 [γ] hS1 φ), ?_⟩
      have hid := DFunLike.congr_fun
        (modulatedExpIterDiffOp_comp_leftInv_add_proj (G := G) I h0 [γ] hS1) φ
      simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hid
      change modulatedExpIterDiffOp I [γ] (-(modulatedExpIterLeftInv I h0 [γ] hS1 φ)) =
        modulatedEntireToExp I (modulatedExpIterProjToEntire I h0 [γ] hS1 φ) - φ
      rw [map_neg]
      exact eq_sub_of_add_eq (by
        rw [neg_add_eq_sub, sub_eq_iff_eq_add, add_comm]
        exact hid.symm)

private lemma modulatedExpToSchwartzQuotientMap_singleton_bijective (I : Set ℝ) (h0 : (0 : ℝ) ∈ I)
    {γ : G} (hγ : 1 < modReal γ) :
    Function.Bijective (modulatedExpToSchwartzQuotientMap (G := G) I h0 [γ]) := by
  have hS1 : ∀ δ ∈ ([γ] : List G), 1 < modReal δ := by simpa using hγ
  refine ⟨?_, ?_⟩
  · rw [injective_iff_map_eq_zero]
    intro q hq
    induction q using Submodule.Quotient.induction_on with
    | _ φ =>
      rw [modulatedExpToSchwartzQuotientMap_mk, Submodule.Quotient.mk_eq_zero,
        range_modulatedSchwartzIterDiffOp_eq_ker [γ] hS1, LinearMap.mem_ker] at hq
      rw [Submodule.Quotient.mk_eq_zero,
        range_modulatedExpIterDiffOp_eq_ker I h0 [γ] hS1, LinearMap.mem_ker]
      simp only [ContinuousLinearMap.coe_coe] at hq ⊢
      rw [modulatedExpIterProjToEntire_apply]
      exact hq
  · intro q
    induction q using Submodule.Quotient.induction_on with
    | _ φ =>
      refine ⟨Submodule.Quotient.mk
        (modulatedEntireToExp I (modulatedSchwartzIterProjToEntire [γ] hS1 φ)), ?_⟩
      rw [modulatedExpToSchwartzQuotientMap_mk, Submodule.Quotient.eq]
      have hE := DFunLike.congr_fun (modulatedExpToSchwartz_comp_entireToExp (G := G) I h0)
        (modulatedSchwartzIterProjToEntire [γ] hS1 φ)
      simp only [ContinuousLinearMap.comp_apply] at hE
      rw [hE]
      refine ⟨-(modulatedSchwartzIterLeftInv [γ] hS1 φ), ?_⟩
      have hid := DFunLike.congr_fun
        (modulatedSchwartzIterDiffOp_comp_leftInv_add_proj (G := G) [γ] hS1) φ
      simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hid
      change modulatedSchwartzIterDiffOp [γ] (-(modulatedSchwartzIterLeftInv [γ] hS1 φ)) =
        modulatedEntireToSchwartz (modulatedSchwartzIterProjToEntire [γ] hS1 φ) - φ
      rw [map_neg]
      exact eq_sub_of_add_eq (by
        rw [neg_add_eq_sub, sub_eq_iff_eq_add, add_comm]
        exact hid.symm)

/-- The canonical quotient map `S_E(G) / P_S S_E(G) →L[ℂ] S_I(G) / P_S S_I(G)` is bijective
whenever `0 ∈ I` and `1 < modReal γ` for all `γ ∈ S`, proved by induction on `S` via the
3×3 diagram. -/
theorem modulatedEntireToExpQuotientMap_bijective (I : Set ℝ) (h0 : (0 : ℝ) ∈ I) (S : List G)
    (hS : ∀ γ ∈ S, 1 < modReal γ) :
    Function.Bijective (modulatedEntireToExpQuotientMap (G := G) I S) := by
  induction S with
  | nil =>
    refine ⟨fun a b _ ↦ ?_, fun b ↦ ?_⟩
    · induction a using Submodule.Quotient.induction_on with
      | _ x =>
        induction b using Submodule.Quotient.induction_on with
        | _ y =>
          rw [Submodule.Quotient.eq]
          exact ⟨x - y, by simp⟩
    · induction b using Submodule.Quotient.induction_on with
      | _ y =>
        refine ⟨0, ?_⟩
        rw [map_zero]
        symm
        rw [Submodule.Quotient.mk_eq_zero]
        exact ⟨y, by simp⟩
  | cons γ S₀ ih =>
    have hγ : 1 < modReal γ := hS γ List.mem_cons_self
    have hS₀ : ∀ δ ∈ S₀, 1 < modReal δ := fun δ hδ ↦ hS δ (List.mem_cons_of_mem γ hδ)
    have hTail : Function.Bijective (modulatedEntireToExpRangeQuotientMap (G := G) I γ S₀) := by
      have hcomp : ((modulatedExpQuotientTailEquiv I h0 hγ S₀).toContinuousLinearMap.comp
          (modulatedEntireToExpQuotientMap I S₀)).comp
          (modulatedExpQuotientTailEquiv Set.univ (Set.mem_univ 0) hγ S₀).symm.toContinuousLinearMap
          = modulatedEntireToExpRangeQuotientMap (G := G) I γ S₀ := by
        rw [← modulatedEntireToExp_tail_comm I h0 hγ S₀, ContinuousLinearMap.comp_assoc]
        ext q
        simp
      rw [← hcomp]
      exact ((modulatedExpQuotientTailEquiv I h0 hγ S₀).bijective.comp (ih hS₀)).comp
        (modulatedExpQuotientTailEquiv Set.univ (Set.mem_univ 0) hγ S₀).symm.bijective
    exact bijective_of_shortFive
      (modulatedExpQuotientRangeIncl Set.univ γ S₀).toLinearMap
      (modulatedExpQuotientProjHead Set.univ γ S₀).toLinearMap
      (modulatedExpQuotientRangeIncl I γ S₀).toLinearMap
      (modulatedExpQuotientProjHead I γ S₀).toLinearMap
      (modulatedExpQuotientProjHead_surjective Set.univ γ S₀)
      (range_modulatedExpQuotientRangeIncl_eq_ker Set.univ γ S₀)
      (modulatedExpQuotientRangeIncl_injective I γ S₀)
      (range_modulatedExpQuotientRangeIncl_eq_ker I γ S₀)
      (modulatedEntireToExpRangeQuotientMap I γ S₀).toLinearMap
      (modulatedEntireToExpQuotientMap I (γ :: S₀)).toLinearMap
      (modulatedEntireToExpQuotientMap I [γ]).toLinearMap
      (congrArg ContinuousLinearMap.toLinearMap
        (modulatedEntireToExpMap_diagram_left_comm I γ S₀))
      (congrArg ContinuousLinearMap.toLinearMap
        (modulatedEntireToExpMap_diagram_right_comm I γ S₀))
      hTail
      (modulatedEntireToExpQuotientMap_singleton_bijective I h0 hγ)

/-- The canonical quotient map `S_I(G) / P_S S_I(G) →L[ℂ] S(G) / P_S S(G)` is bijective
whenever `0 ∈ I` and `1 < modReal γ` for all `γ ∈ S`, proved by induction on `S` via the
3×3 diagram. -/
theorem modulatedExpToSchwartzQuotientMap_bijective (I : Set ℝ) (h0 : (0 : ℝ) ∈ I) (S : List G)
    (hS : ∀ γ ∈ S, 1 < modReal γ) :
    Function.Bijective (modulatedExpToSchwartzQuotientMap (G := G) I h0 S) := by
  induction S with
  | nil =>
    refine ⟨fun a b _ ↦ ?_, fun b ↦ ?_⟩
    · induction a using Submodule.Quotient.induction_on with
      | _ x =>
        induction b using Submodule.Quotient.induction_on with
        | _ y =>
          rw [Submodule.Quotient.eq]
          exact ⟨x - y, by simp⟩
    · induction b using Submodule.Quotient.induction_on with
      | _ y =>
        refine ⟨0, ?_⟩
        rw [map_zero]
        symm
        rw [Submodule.Quotient.mk_eq_zero]
        exact ⟨y, by simp⟩
  | cons γ S₀ ih =>
    have hγ : 1 < modReal γ := hS γ List.mem_cons_self
    have hS₀ : ∀ δ ∈ S₀, 1 < modReal δ := fun δ hδ ↦ hS δ (List.mem_cons_of_mem γ hδ)
    have hTail :
        Function.Bijective (modulatedExpToSchwartzRangeQuotientMap (G := G) I h0 γ S₀) := by
      have hcomp : ((modulatedSchwartzQuotientTailEquiv hγ S₀).toContinuousLinearMap.comp
          (modulatedExpToSchwartzQuotientMap I h0 S₀)).comp
          (modulatedExpQuotientTailEquiv I h0 hγ S₀).symm.toContinuousLinearMap =
          modulatedExpToSchwartzRangeQuotientMap (G := G) I h0 γ S₀ := by
        rw [← modulatedExpToSchwartz_tail_comm I h0 hγ S₀, ContinuousLinearMap.comp_assoc]
        ext q
        simp
      rw [← hcomp]
      exact ((modulatedSchwartzQuotientTailEquiv hγ S₀).bijective.comp (ih hS₀)).comp
        (modulatedExpQuotientTailEquiv I h0 hγ S₀).symm.bijective
    exact bijective_of_shortFive
      (modulatedExpQuotientRangeIncl I γ S₀).toLinearMap
      (modulatedExpQuotientProjHead I γ S₀).toLinearMap
      (modulatedSchwartzQuotientRangeIncl γ S₀).toLinearMap
      (modulatedSchwartzQuotientProjHead γ S₀).toLinearMap
      (modulatedExpQuotientProjHead_surjective I γ S₀)
      (range_modulatedExpQuotientRangeIncl_eq_ker I γ S₀)
      (modulatedSchwartzQuotientRangeIncl_injective γ S₀)
      (range_modulatedSchwartzQuotientRangeIncl_eq_ker γ S₀)
      (modulatedExpToSchwartzRangeQuotientMap I h0 γ S₀).toLinearMap
      (modulatedExpToSchwartzQuotientMap I h0 (γ :: S₀)).toLinearMap
      (modulatedExpToSchwartzQuotientMap I h0 [γ]).toLinearMap
      (congrArg ContinuousLinearMap.toLinearMap
        (modulatedExpToSchwartzMap_diagram_left_comm I h0 γ S₀))
      (congrArg ContinuousLinearMap.toLinearMap
        (modulatedExpToSchwartzMap_diagram_right_comm I h0 γ S₀))
      hTail
      (modulatedExpToSchwartzQuotientMap_singleton_bijective I h0 hγ)

/-- The canonical quotient map `S_E(G) / P_S S_E(G) →L[ℂ] S(G) / P_S S(G)` is bijective whenever
`1 < modReal γ` for all `γ ∈ S`. -/
theorem modulatedEntireToSchwartzQuotientMap_bijective (S : List G)
    (hS : ∀ γ ∈ S, 1 < modReal γ) :
    Function.Bijective (modulatedEntireToSchwartzQuotientMap (G := G) S) :=
  modulatedExpToSchwartzQuotientMap_bijective Set.univ (Set.mem_univ 0) S hS

/-- The canonical interval-inclusion quotient map
`S_{I₂}(G) / P_S S_{I₂}(G) →L[ℂ] S_{I₁}(G) / P_S S_{I₁}(G)` is bijective whenever `I₁ ⊆ I₂`,
`0 ∈ I₁`, and `1 < modReal γ` for all `γ ∈ S`. -/
theorem modulatedExpInclQuotientMap_bijective {I₁ I₂ : Set ℝ} (hI : I₁ ⊆ I₂) (h0 : (0 : ℝ) ∈ I₁)
    (S : List G) (hS : ∀ γ ∈ S, 1 < modReal γ) :
    Function.Bijective (modulatedExpInclQuotientMap (G := G) hI S) := by
  have h1 := modulatedExpToSchwartzQuotientMap_bijective I₁ h0 S hS
  have h2 := modulatedExpToSchwartzQuotientMap_bijective I₂ (hI h0) S hS
  have hEq := modulatedExpToSchwartzQuotientMap_comp_expInclQuotientMap (G := G) hI h0 S
  constructor
  · intro x y hxy
    apply h2.1
    rw [← hEq]
    exact congrArg (modulatedExpToSchwartzQuotientMap I₁ h0 S) hxy
  · intro y
    obtain ⟨x, hx⟩ := h2.2 (modulatedExpToSchwartzQuotientMap I₁ h0 S y)
    refine ⟨x, h1.1 ?_⟩
    have hcomp : modulatedExpToSchwartzQuotientMap I₁ h0 S (modulatedExpInclQuotientMap hI S x) =
        modulatedExpToSchwartzQuotientMap I₂ (hI h0) S x :=
      DFunLike.congr_fun hEq x
    exact hcomp.trans hx

end ExactDiagram

end ModulatedBruhat
