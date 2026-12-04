/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LocallyConvex.PeriodicSchauder.Sec4_6_3.BruhatSpace
public import PaperLib.Analysis.HarmonicAnalysis.SchwartzBruhat.SecD_2_2.HardySobolev

/-!
# Global Shift-Difference Operators, Isotypic Projections, and Hardy–Sobolev Embeddings

Global continuous linear operators on `ModulatedExpSchwartz G I` (`S_I(G)`),
`ModulatedEntireSchwartz G` (`S_E(G)`), and `ModulatedSchwartz G` (`S(G)`): shift-difference
operators `P_γ`, left inverses `R_γ`, entire-valued projectors `Q_γ` (`1 < modReal γ`),
`G₁`-isotypic projections `Π_χ` with product injectivity, and Hardy–Sobolev embeddings.

## Main definitions

* `PaperLib.ModulatedBruhat.modulatedExpDiffOp`, `PaperLib.ModulatedBruhat.modulatedSchwartzDiffOp`,
  `PaperLib.ModulatedBruhat.modulatedExpLeftInv`,
  `PaperLib.ModulatedBruhat.modulatedSchwartzLeftInv`,
  `PaperLib.ModulatedBruhat.modulatedSchwartzProjToEntire`,
  `PaperLib.ModulatedBruhat.modulatedExpProjToEntire`,
  `PaperLib.ModulatedBruhat.modulatedExpProjOp`, `PaperLib.ModulatedBruhat.modulatedSchwartzProjOp`:
  shift-difference operators, left inverses, and complementary projectors.
* `PaperLib.ModulatedBruhat.modulatedSchwartzIsotypicProj`,
  `PaperLib.ModulatedBruhat.modulatedExpIsotypicProj`,
  `PaperLib.ModulatedBruhat.modulatedExpIsotypicProduct`,
  `PaperLib.ModulatedBruhat.modulatedSchwartzIsotypicProduct`: `G₁`-isotypic projections.
* `PaperLib.ModulatedBruhat.toSchwartzModulatedGroup`,
  `PaperLib.ModulatedBruhat.modulatedSchwartzToHardySobolev`,
  `PaperLib.ModulatedBruhat.modulatedExpToHardySobolev`: forgetful adapter and embeddings.

## Main results

* `PaperLib.ModulatedBruhat.modulatedSchwartzEval_diffOp`,
  `PaperLib.ModulatedBruhat.modulatedExpEval_diffOp`,
  `PaperLib.ModulatedBruhat.modulatedExpLeftInv_comp_diffOp`,
  `PaperLib.ModulatedBruhat.modulatedSchwartzLeftInv_comp_diffOp`,
  `PaperLib.ModulatedBruhat.modulatedExpDiffOp_comp_leftInv_add_proj`,
  `PaperLib.ModulatedBruhat.modulatedSchwartzDiffOp_comp_leftInv_add_proj`,
  `PaperLib.ModulatedBruhat.modulatedSchwartzProjToEntire_comp_diffOp`,
  `PaperLib.ModulatedBruhat.modulatedExpProjToEntire_comp_diffOp`,
  `PaperLib.ModulatedBruhat.modulatedExpDiffOp_comm`,
  `PaperLib.ModulatedBruhat.modulatedSchwartzDiffOp_comm`: evaluation, homotopy, and commutation.
* `PaperLib.ModulatedBruhat.modulatedSchwartzEval_isotypicProj`,
  `PaperLib.ModulatedBruhat.modulatedExpIsotypicProduct_injective`,
  `PaperLib.ModulatedBruhat.modulatedSchwartzIsotypicProduct_injective`: isotypic injectivity.
* `PaperLib.ModulatedBruhat.memLp_modulatedSchwartzEval_hardySobolev`,
  `PaperLib.ModulatedBruhat.coeFn_modulatedSchwartzToHardySobolev`,
  `PaperLib.ModulatedBruhat.modulatedSchwartzToHardySobolev_injective`,
  `PaperLib.ModulatedBruhat.memLp_modulatedExpEval_hardySobolev`,
  `PaperLib.ModulatedBruhat.coeFn_modulatedExpToHardySobolev`,
  `PaperLib.ModulatedBruhat.modulatedExpToHardySobolev_injective`: Hardy–Sobolev `L²` embeddings.

## References

* F. Bruhat, *Distributions sur un groupe localement compact et applications à l'étude des
  représentations des groupes p-adiques*, Bull. Soc. Math. France (1961), doi:10.24033/bsmf.1559.
* R. Meyer, *On a representation of the idele class group related to primes and zeros of
  L-functions*, Duke Math. J. (2005), doi:10.1215/s0012-7094-04-12734-4.
* G. B. Folland, *A Course in Abstract Harmonic Analysis*, CRC Press (2015), doi:10.1201/b19172.
* R. Meise and D. Vogt, *Introduction to Functional Analysis*, Oxford Univ. Press (1997),
  doi:10.1093/oso/9780198514855.001.0001.

## Tags

bruhat-schwartz space, modulated group, shift-difference operator, isotypic projection,
hardy-sobolev space
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped BigOperators ComplexOrder NNReal SchwartzMap

namespace PaperLib.ModulatedBruhat

open _root_.ModulatedBruhat

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] [ModulatedGroup G]

/-! ### Global shift-difference operators `P_γ`, left inverses `R_γ`, projectors `Q_γ` -/

section GlobalOperators

private def expDiagEndoLM (I : Set ℝ)
    (L : PontryaginDual (normOneSubgroup G) → ExpSchwartz I →L[ℂ] ExpSchwartz I)
    (hL : ∀ p : I × ℕ × ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∃ s : Finset (I × ℕ × ℕ),
      ∀ (χ : PontryaginDual (normOneSubgroup G)) (v : ExpSchwartz I),
        expSchwartzSeminorm I p (L χ v) ≤ C * s.sup (expSchwartzSeminorm I) v) :
    ModulatedExpSchwartz G I →ₗ[ℂ] ModulatedExpSchwartz G I where
  toFun φ :=
    ⟨fun χ ↦ L χ (φ.coeff χ), by
      obtain ⟨F, hsupp, hdec⟩ := φ.exists_step
      refine ⟨F, fun χ hχ ↦ by simp [hsupp χ hχ], ?_⟩
      let ψ : ModulatedExpStep G I F := ⟨fun χ ↦ φ.coeff χ.1, hdec⟩
      let fL : DualFinSubgroup G F → ExpSchwartz I →ₗ[ℂ] ExpSchwartz I :=
        fun χ ↦ (L χ.1).toLinearMap
      have hfL : ∀ p : I × ℕ × ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∃ s : Finset (I × ℕ × ℕ),
          ∀ (χ : DualFinSubgroup G F) (v : ExpSchwartz I),
            expSchwartzSeminorm I p (fL χ v) ≤ C * s.sup (expSchwartzSeminorm I) v := fun p ↦ by
        obtain ⟨C, hC, s, hle⟩ := hL p
        exact ⟨C, hC, s, fun χ v ↦ hle χ.1 v⟩
      let stepOp : ModulatedExpStep G I F →L[ℂ] ModulatedExpStep G I F :=
        rapidSeqDiagCLM fL hfL
      have hcoeff : (fun χ : DualFinSubgroup G F ↦ L χ.1 (φ.coeff χ.1)) = (stepOp ψ).coeff :=
        funext fun χ ↦ (rapidSeqDiagCLM_apply fL hfL ψ χ).symm
      rw [hcoeff]
      exact (stepOp ψ).rapid⟩
  map_add' _ _ := ModulatedExpSchwartz.ext <| funext fun _ ↦ map_add _ _ _
  map_smul' c φ := ModulatedExpSchwartz.ext <| funext fun χ ↦ by
    change L χ (c • φ.coeff χ) = c • L χ (φ.coeff χ)
    exact map_smul (L χ) c (φ.coeff χ)

private def expDiagEndo (I : Set ℝ)
    (L : PontryaginDual (normOneSubgroup G) → ExpSchwartz I →L[ℂ] ExpSchwartz I)
    (hL : ∀ p : I × ℕ × ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∃ s : Finset (I × ℕ × ℕ),
      ∀ (χ : PontryaginDual (normOneSubgroup G)) (v : ExpSchwartz I),
        expSchwartzSeminorm I p (L χ v) ≤ C * s.sup (expSchwartzSeminorm I) v)
    (w : I → ModulatedExpSchwartz G I →L[ℂ] ModulatedSchwartz G)
    (hw : ∀ (β : I) (φ : ModulatedExpSchwartz G I)
        (χ : PontryaginDual (normOneSubgroup G)),
      expSchwartzWeight (L χ (φ.coeff χ)) β = (w β φ).coeff χ) :
    ModulatedExpSchwartz G I →L[ℂ] ModulatedExpSchwartz G I where
  toLinearMap := expDiagEndoLM I L hL
  cont := by
    rw [(isInducing_modulatedExpWeightEmbedLM I).continuous_iff]
    refine continuous_pi fun β ↦ ?_
    have hEq : (fun φ : ModulatedExpSchwartz G I ↦
        modulatedExpWeightEmbedLM I (expDiagEndoLM I L hL φ) β) = w β :=
      funext fun φ ↦ ModulatedSchwartz.ext <| funext fun χ ↦ by
        rw [modulatedExpWeightEmbedLM_apply, modulatedExpWeightLM_coeff]
        exact hw β φ χ
    exact hEq ▸ (w β).continuous

private lemma expDiagEndo_coeff (I : Set ℝ)
    (L : PontryaginDual (normOneSubgroup G) → ExpSchwartz I →L[ℂ] ExpSchwartz I)
    (hL : ∀ p : I × ℕ × ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∃ s : Finset (I × ℕ × ℕ),
      ∀ (χ : PontryaginDual (normOneSubgroup G)) (v : ExpSchwartz I),
        expSchwartzSeminorm I p (L χ v) ≤ C * s.sup (expSchwartzSeminorm I) v)
    (w : I → ModulatedExpSchwartz G I →L[ℂ] ModulatedSchwartz G)
    (hw : ∀ (β : I) (φ : ModulatedExpSchwartz G I)
        (χ : PontryaginDual (normOneSubgroup G)),
      expSchwartzWeight (L χ (φ.coeff χ)) β = (w β φ).coeff χ)
    (φ : ModulatedExpSchwartz G I) (χ : PontryaginDual (normOneSubgroup G)) :
    (expDiagEndo I L hL w hw φ).coeff χ = L χ (φ.coeff χ) := by rfl

private def schwartzDiagEndoLM
    (L : PontryaginDual (normOneSubgroup G) → 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ))
    (hL : ∀ p : ℕ × ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∃ s : Finset (ℕ × ℕ),
      ∀ (χ : PontryaginDual (normOneSubgroup G)) (v : 𝓢(ℝ, ℂ)),
        SchwartzMap.seminorm ℂ p.1 p.2 (L χ v) ≤
          C * s.sup (fun q : ℕ × ℕ ↦ SchwartzMap.seminorm ℂ q.1 q.2) v) :
    ModulatedSchwartz G →ₗ[ℂ] ModulatedSchwartz G where
  toFun φ :=
    ⟨fun χ ↦ L χ (φ.coeff χ), by
      obtain ⟨F, hsupp, hdec⟩ := φ.exists_step
      refine ⟨F, fun χ hχ ↦ by simp [hsupp χ hχ], ?_⟩
      let ψ : ModulatedSchwartzStep G F := ⟨fun χ ↦ φ.coeff χ.1, hdec⟩
      let fL : DualFinSubgroup G F → 𝓢(ℝ, ℂ) →ₗ[ℂ] 𝓢(ℝ, ℂ) :=
        fun χ ↦ (L χ.1).toLinearMap
      have hfL : ∀ p : ℕ × ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∃ s : Finset (ℕ × ℕ),
          ∀ (χ : DualFinSubgroup G F) (v : 𝓢(ℝ, ℂ)),
            SchwartzMap.seminorm ℂ p.1 p.2 (fL χ v) ≤
              C * s.sup (fun q : ℕ × ℕ ↦ SchwartzMap.seminorm ℂ q.1 q.2) v := fun p ↦ by
        obtain ⟨C, hC, s, hle⟩ := hL p
        exact ⟨C, hC, s, fun χ v ↦ hle χ.1 v⟩
      let stepOp : ModulatedSchwartzStep G F →L[ℂ] ModulatedSchwartzStep G F :=
        rapidSeqDiagCLM fL hfL
      have hcoeff : (fun χ : DualFinSubgroup G F ↦ L χ.1 (φ.coeff χ.1)) = (stepOp ψ).coeff :=
        funext fun χ ↦ (rapidSeqDiagCLM_apply fL hfL ψ χ).symm
      rw [hcoeff]
      exact (stepOp ψ).rapid⟩
  map_add' _ _ := ModulatedSchwartz.ext <| funext fun _ ↦ map_add _ _ _
  map_smul' c φ := ModulatedSchwartz.ext <| funext fun χ ↦ by
    change L χ (c • φ.coeff χ) = c • L χ (φ.coeff χ)
    exact map_smul (L χ) c (φ.coeff χ)

private def schwartzDiagEndo
    (L : PontryaginDual (normOneSubgroup G) → 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ))
    (hL : ∀ p : ℕ × ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∃ s : Finset (ℕ × ℕ),
      ∀ (χ : PontryaginDual (normOneSubgroup G)) (v : 𝓢(ℝ, ℂ)),
        SchwartzMap.seminorm ℂ p.1 p.2 (L χ v) ≤
          C * s.sup (fun q : ℕ × ℕ ↦ SchwartzMap.seminorm ℂ q.1 q.2) v) :
    ModulatedSchwartz G →L[ℂ] ModulatedSchwartz G :=
  liftModulatedSchwartz (schwartzDiagEndoLM L hL) fun F ↦ by
    classical
    let stepOp : ModulatedSchwartzStep G F →L[ℂ] ModulatedSchwartzStep G F :=
      rapidSeqDiagCLM (fun χ : DualFinSubgroup G F ↦ (L χ.1).toLinearMap)
        (fun p ↦ by
          obtain ⟨C, hC, s, hle⟩ := hL p
          exact ⟨C, hC, s, fun χ v ↦ hle χ.1 v⟩)
    have hEq : (schwartzDiagEndoLM L hL ∘ schwartzStepInclLM F) =
        (schwartzStepIncl F).comp stepOp := funext fun φ ↦ by
      refine ModulatedSchwartz.ext <| funext fun χ ↦ ?_
      rw [Function.comp_apply, ContinuousLinearMap.comp_apply, schwartzStepIncl_apply]
      change L χ ((schwartzStepInclLM F φ).coeff χ) = (schwartzStepInclLM F (stepOp φ)).coeff χ
      rw [schwartzStepInclLM_coeff, schwartzStepInclLM_coeff]
      by_cases hχ : χ ∈ DualFinSubgroup G F <;> simp [hχ, stepOp]
    rw [hEq]
    exact ((schwartzStepIncl F).comp stepOp).continuous

private lemma schwartzDiagEndo_coeff
    (L : PontryaginDual (normOneSubgroup G) → 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ))
    (hL : ∀ p : ℕ × ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∃ s : Finset (ℕ × ℕ),
      ∀ (χ : PontryaginDual (normOneSubgroup G)) (v : 𝓢(ℝ, ℂ)),
        SchwartzMap.seminorm ℂ p.1 p.2 (L χ v) ≤
          C * s.sup (fun q : ℕ × ℕ ↦ SchwartzMap.seminorm ℂ q.1 q.2) v)
    (φ : ModulatedSchwartz G) (χ : PontryaginDual (normOneSubgroup G)) :
    (schwartzDiagEndo L hL φ).coeff χ = L χ (φ.coeff χ) := by
  rw [schwartzDiagEndo, liftModulatedSchwartz_apply]
  rfl

/-- Global shift-difference operator `P_γ : S_I(G) →L[ℂ] S_I(G)`, satisfying
`(P_γ φ)(g) = φ(g) - φ(γ * g)`. -/
def modulatedExpDiffOp (I : Set ℝ) (γ : G) :
    ModulatedExpSchwartz G I →L[ℂ] ModulatedExpSchwartz G I :=
  expDiagEndo I (fun χ ↦ expTwistedDiffOp I (logMod γ) (χ (unitPart γ)))
    (fun p ↦ by
      obtain ⟨C, hC, s, hle⟩ := exists_seminorm_expTwistedDiffOp_le I (logMod γ) p
      exact ⟨C, hC, s, fun χ v ↦ hle (χ (unitPart γ)) v⟩)
    (fun β ↦ (schwartzDiagEndo
      (fun χ ↦ weightedTwistedDiffOp β.1 (logMod γ) (χ (unitPart γ)))
      fun ⟨k, m⟩ ↦ by
        obtain ⟨C, hC, s, hle⟩ := exists_seminorm_weightedTwistedDiffOp_le β.1 (logMod γ) k m
        exact ⟨C, hC, s, fun χ v ↦ hle (χ (unitPart γ)) v⟩).comp (modulatedExpWeightCLM I β))
    (fun β φ χ ↦ by
      rw [ContinuousLinearMap.comp_apply, schwartzDiagEndo_coeff, modulatedExpWeightCLM_coeff,
        expSchwartzWeight_expTwistedDiffOp])

@[simp]
theorem modulatedExpDiffOp_coeff (I : Set ℝ) (γ : G) (φ : ModulatedExpSchwartz G I)
    (χ : PontryaginDual (normOneSubgroup G)) :
    (modulatedExpDiffOp I γ φ).coeff χ =
      expTwistedDiffOp I (logMod γ) (χ (unitPart γ)) (φ.coeff χ) :=
  expDiagEndo_coeff I _ _ _ _ φ χ

/-- Global shift-difference operator `P_γ : S(G) →L[ℂ] S(G)`, satisfying
`(P_γ φ)(g) = φ(g) - φ(γ * g)`. -/
def modulatedSchwartzDiffOp (γ : G) :
    ModulatedSchwartz G →L[ℂ] ModulatedSchwartz G :=
  schwartzDiagEndo (fun χ ↦ twistedDiffOp (logMod γ) (χ (unitPart γ))) fun ⟨k, m⟩ ↦ by
    obtain ⟨C, hC, s, hle⟩ := exists_seminorm_twistedDiffOp_le (logMod γ) k m
    exact ⟨C, hC, s, fun χ v ↦ hle (χ (unitPart γ)) v⟩

@[simp]
theorem modulatedSchwartzDiffOp_coeff (γ : G) (φ : ModulatedSchwartz G)
    (χ : PontryaginDual (normOneSubgroup G)) :
    (modulatedSchwartzDiffOp γ φ).coeff χ =
      twistedDiffOp (logMod γ) (χ (unitPart γ)) (φ.coeff χ) :=
  schwartzDiagEndo_coeff _ _ φ χ

/-- Pointwise evaluation formula: `(P_γ φ)(g) = φ(g) - φ(γ * g)` on `ModulatedSchwartz G`. -/
theorem modulatedSchwartzEval_diffOp (γ : G) (φ : ModulatedSchwartz G) (g : G) :
    modulatedSchwartzEval (modulatedSchwartzDiffOp γ φ) g =
      modulatedSchwartzEval φ g - modulatedSchwartzEval φ (γ * g) := by
  classical
  obtain ⟨F, ψ, rfl⟩ := exists_schwartzStepInclLM_eq φ
  have hEq : modulatedSchwartzDiffOp γ (schwartzStepInclLM F ψ) =
      schwartzStepInclLM F (schwartzStepDiffOp F γ ψ) := by
    refine ModulatedSchwartz.ext <| funext fun χ ↦ ?_
    rw [modulatedSchwartzDiffOp_coeff, schwartzStepInclLM_coeff, schwartzStepInclLM_coeff]
    by_cases hχ : χ ∈ DualFinSubgroup G F <;> simp [hχ]
  rw [hEq, modulatedSchwartzEval_stepIncl, modulatedSchwartzEval_stepIncl,
    modulatedSchwartzEval_stepIncl, schwartzStepEval_diffOp]

/-- Pointwise evaluation formula: `(P_γ φ)(g) = φ(g) - φ(γ * g)` on
`ModulatedExpSchwartz G I` whenever `I.Nonempty`. -/
theorem modulatedExpEval_diffOp {I : Set ℝ} (hI_ne : I.Nonempty) (γ : G)
    (φ : ModulatedExpSchwartz G I) (g : G) :
    modulatedExpEval (modulatedExpDiffOp I γ φ) g =
      modulatedExpEval φ g - modulatedExpEval φ (γ * g) := by
  classical
  obtain ⟨F, ψ, rfl⟩ := exists_expStepInclLM_eq φ
  have hEq : modulatedExpDiffOp I γ (expStepInclLM I F ψ) =
      expStepInclLM I F (expStepDiffOp I F γ ψ) := by
    refine ModulatedExpSchwartz.ext <| funext fun χ ↦ ?_
    rw [modulatedExpDiffOp_coeff, expStepInclLM_coeff, expStepInclLM_coeff]
    by_cases hχ : χ ∈ DualFinSubgroup G F <;> simp [hχ]
  rw [hEq, modulatedExpEval_stepIncl, modulatedExpEval_stepIncl, modulatedExpEval_stepIncl,
    expStepEval_diffOp hI_ne]

/-- `modulatedExpIncl` intertwines `modulatedExpDiffOp`. -/
theorem modulatedExpIncl_comp_diffOp {I₁ I₂ : Set ℝ} (h : I₁ ⊆ I₂) (γ : G) :
    (modulatedExpIncl h).comp (modulatedExpDiffOp I₂ γ) =
      (modulatedExpDiffOp I₁ γ).comp (modulatedExpIncl h) := by
  ext φ χ u
  simp

/-- `modulatedExpToSchwartz` intertwines `modulatedExpDiffOp` with `modulatedSchwartzDiffOp`. -/
theorem modulatedExpToSchwartz_comp_diffOp (I : Set ℝ) (h0 : (0 : ℝ) ∈ I) (γ : G) :
    (modulatedExpToSchwartz I h0).comp (modulatedExpDiffOp I γ) =
      (modulatedSchwartzDiffOp γ).comp (modulatedExpToSchwartz I h0) := by
  ext φ χ u
  simp

/-- Global continuous left inverse `R_γ : S_I(G) →L[ℂ] S_I(G)` of `P_γ` when `0 ∈ I` and
`1 < modReal γ`. -/
def modulatedExpLeftInv (I : Set ℝ) (h0 : (0 : ℝ) ∈ I) {γ : G} (hγ : 1 < modReal γ) :
    ModulatedExpSchwartz G I →L[ℂ] ModulatedExpSchwartz G I :=
  expDiagEndo I
    (fun χ ↦ expTwistedLeftInv I h0 (logMod_pos_of_one_lt hγ) (χ (unitPart γ)))
    (fun p ↦ by
      obtain ⟨C, hC, s, hle⟩ :=
        exists_seminorm_expTwistedLeftInv_le I h0 (logMod_pos_of_one_lt hγ) p
      exact ⟨C, hC, s, fun χ v ↦ hle (χ (unitPart γ)) v⟩)
    (fun β ↦
      (schwartzDiagEndo
        (fun χ ↦ (weightedTwistedLeftInv β.1 (logMod_pos_of_one_lt hγ) (χ (unitPart γ))).comp
          (ContinuousLinearMap.inl ℂ 𝓢(ℝ, ℂ) 𝓢(ℝ, ℂ)))
        fun ⟨k, m⟩ ↦ by
          obtain ⟨C, hC, s, hle⟩ :=
            exists_seminorm_weightedTwistedLeftInv_le β.1 (logMod_pos_of_one_lt hγ) k m
          exact ⟨C, hC, s, fun χ v ↦ by simpa using hle (χ (unitPart γ)) v 0⟩).comp
        (modulatedExpToSchwartz I h0) +
      (schwartzDiagEndo
        (fun χ ↦ (weightedTwistedLeftInv β.1 (logMod_pos_of_one_lt hγ) (χ (unitPart γ))).comp
          (ContinuousLinearMap.inr ℂ 𝓢(ℝ, ℂ) 𝓢(ℝ, ℂ)))
        fun ⟨k, m⟩ ↦ by
          obtain ⟨C, hC, s, hle⟩ :=
            exists_seminorm_weightedTwistedLeftInv_le β.1 (logMod_pos_of_one_lt hγ) k m
          exact ⟨C, hC, s, fun χ v ↦ by simpa using hle (χ (unitPart γ)) 0 v⟩).comp
        (modulatedExpWeightCLM I β))
    (fun β φ χ ↦ by
      rw [expSchwartzWeight_expTwistedLeftInv, add_apply,
        ModulatedSchwartz.coeff_add, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.comp_apply, schwartzDiagEndo_coeff, schwartzDiagEndo_coeff,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply,
        modulatedExpToSchwartz_coeff, modulatedExpWeightCLM_coeff, ← map_add, Prod.mk_add_mk,
        add_zero, zero_add])

@[simp]
theorem modulatedExpLeftInv_coeff (I : Set ℝ) (h0 : (0 : ℝ) ∈ I) {γ : G} (hγ : 1 < modReal γ)
    (φ : ModulatedExpSchwartz G I) (χ : PontryaginDual (normOneSubgroup G)) :
    (modulatedExpLeftInv I h0 hγ φ).coeff χ =
      expTwistedLeftInv I h0 (logMod_pos_of_one_lt hγ) (χ (unitPart γ)) (φ.coeff χ) :=
  expDiagEndo_coeff I _ _ _ _ φ χ

/-- Global continuous left inverse `R_γ : S(G) →L[ℂ] S(G)` of `P_γ` for `1 < modReal γ`. -/
def modulatedSchwartzLeftInv {γ : G} (hγ : 1 < modReal γ) :
    ModulatedSchwartz G →L[ℂ] ModulatedSchwartz G :=
  schwartzDiagEndo (fun χ ↦ twistedLeftInv (logMod_pos_of_one_lt hγ) (χ (unitPart γ)))
    fun ⟨k, m⟩ ↦ by
      obtain ⟨C, hC, s, hle⟩ :=
        exists_seminorm_twistedLeftInv_le (logMod_pos_of_one_lt hγ) k m
      exact ⟨C, hC, s, fun χ v ↦ hle (χ (unitPart γ)) v⟩

@[simp]
theorem modulatedSchwartzLeftInv_coeff {γ : G} (hγ : 1 < modReal γ)
    (φ : ModulatedSchwartz G) (χ : PontryaginDual (normOneSubgroup G)) :
    (modulatedSchwartzLeftInv hγ φ).coeff χ =
      twistedLeftInv (logMod_pos_of_one_lt hγ) (χ (unitPart γ)) (φ.coeff χ) :=
  schwartzDiagEndo_coeff _ _ φ χ

private def modulatedSchwartzProjToEntireLM {γ : G} (hγ : 1 < modReal γ) :
    ModulatedSchwartz G →ₗ[ℂ] ModulatedEntireSchwartz G where
  toFun φ :=
    ⟨fun χ ↦ twistedProjToEntire (logMod_pos_of_one_lt hγ) (χ (unitPart γ)) (φ.coeff χ), by
      obtain ⟨F, hsupp, hdec⟩ := φ.exists_step
      refine ⟨F, fun χ hχ ↦ by simp [hsupp χ hχ], ?_⟩
      let ψ : ModulatedSchwartzStep G F := ⟨fun χ ↦ φ.coeff χ.1, hdec⟩
      have hcoeff : (fun χ : DualFinSubgroup G F ↦
          twistedProjToEntire (logMod_pos_of_one_lt hγ) (χ.1 (unitPart γ)) (φ.coeff χ.1)) =
          (schwartzStepProjToEntire F hγ ψ).coeff :=
        funext fun χ ↦ (schwartzStepProjToEntire_apply F hγ ψ χ).symm
      rw [hcoeff]
      exact (schwartzStepProjToEntire F hγ ψ).rapid⟩
  map_add' _ _ := ModulatedExpSchwartz.ext <| funext fun _ ↦ map_add _ _ _
  map_smul' c φ := ModulatedExpSchwartz.ext <| funext fun χ ↦ by
    change twistedProjToEntire (logMod_pos_of_one_lt hγ) (χ (unitPart γ)) (c • φ.coeff χ) =
      c • twistedProjToEntire (logMod_pos_of_one_lt hγ) (χ (unitPart γ)) (φ.coeff χ)
    exact map_smul _ c (φ.coeff χ)

/-- Global complementary projector `Q_γ : S(G) →L[ℂ] S_E(G)` landing in entire-decay functions. -/
def modulatedSchwartzProjToEntire {γ : G} (hγ : 1 < modReal γ) :
    ModulatedSchwartz G →L[ℂ] ModulatedEntireSchwartz G :=
  liftModulatedSchwartz (modulatedSchwartzProjToEntireLM hγ) fun F ↦ by
    classical
    have hEq : (modulatedSchwartzProjToEntireLM hγ ∘ schwartzStepInclLM F) =
        (expStepIncl Set.univ F).comp (schwartzStepProjToEntire F hγ) := funext fun φ ↦ by
      refine ModulatedExpSchwartz.ext <| funext fun χ ↦ ?_
      rw [Function.comp_apply, ContinuousLinearMap.comp_apply, expStepIncl_apply]
      change twistedProjToEntire (logMod_pos_of_one_lt hγ) (χ (unitPart γ))
          ((schwartzStepInclLM F φ).coeff χ) =
        (expStepInclLM Set.univ F (schwartzStepProjToEntire F hγ φ)).coeff χ
      rw [schwartzStepInclLM_coeff, expStepInclLM_coeff]
      by_cases hχ : χ ∈ DualFinSubgroup G F <;> simp [hχ]
    rw [hEq]
    exact ((expStepIncl Set.univ F).comp (schwartzStepProjToEntire F hγ)).continuous

@[simp]
theorem modulatedSchwartzProjToEntire_coeff {γ : G} (hγ : 1 < modReal γ)
    (φ : ModulatedSchwartz G) (χ : PontryaginDual (normOneSubgroup G)) :
    (modulatedSchwartzProjToEntire hγ φ).coeff χ =
      twistedProjToEntire (logMod_pos_of_one_lt hγ) (χ (unitPart γ)) (φ.coeff χ) := by
  rw [modulatedSchwartzProjToEntire, liftModulatedSchwartz_apply]
  rfl

/-- Complementary projector `Q_γ : S_I(G) →L[ℂ] S_E(G)` when `0 ∈ I`. -/
def modulatedExpProjToEntire (I : Set ℝ) (h0 : (0 : ℝ) ∈ I) {γ : G} (hγ : 1 < modReal γ) :
    ModulatedExpSchwartz G I →L[ℂ] ModulatedEntireSchwartz G :=
  (modulatedSchwartzProjToEntire hγ).comp (modulatedExpToSchwartz I h0)

/-- Complementary projector `Q_γ : S_I(G) →L[ℂ] S_I(G)` factoring through `S_E(G)` when
`0 ∈ I`. -/
def modulatedExpProjOp (I : Set ℝ) (h0 : (0 : ℝ) ∈ I) {γ : G} (hγ : 1 < modReal γ) :
    ModulatedExpSchwartz G I →L[ℂ] ModulatedExpSchwartz G I :=
  (modulatedEntireToExp I).comp (modulatedExpProjToEntire I h0 hγ)

/-- Complementary projector `Q_γ : S(G) →L[ℂ] S(G)` factoring through `S_E(G)`. -/
def modulatedSchwartzProjOp {γ : G} (hγ : 1 < modReal γ) :
    ModulatedSchwartz G →L[ℂ] ModulatedSchwartz G :=
  modulatedEntireToSchwartz.comp (modulatedSchwartzProjToEntire hγ)

/-! ### Exact global splitting, commutation, and `G₁`-isotypic projection identities -/

/-- `R_γ ∘ P_γ = id` on `ModulatedExpSchwartz G I` when `0 ∈ I`. -/
theorem modulatedExpLeftInv_comp_diffOp (I : Set ℝ) (h0 : (0 : ℝ) ∈ I) {γ : G}
    (hγ : 1 < modReal γ) :
    (modulatedExpLeftInv (G := G) I h0 hγ).comp (modulatedExpDiffOp I γ) =
      ContinuousLinearMap.id ℂ (ModulatedExpSchwartz G I) := by
  ext φ χ u
  have h1 := congrArg (fun g : ExpSchwartz I ↦ g u)
    (DFunLike.congr_fun
      (expTwistedLeftInv_comp_diffOp I h0 (logMod_pos_of_one_lt hγ) (χ (unitPart γ))) (φ.coeff χ))
  simpa using h1

/-- `R_γ ∘ P_γ = id` on `ModulatedSchwartz G`. -/
theorem modulatedSchwartzLeftInv_comp_diffOp {γ : G} (hγ : 1 < modReal γ) :
    (modulatedSchwartzLeftInv (G := G) hγ).comp (modulatedSchwartzDiffOp γ) =
      ContinuousLinearMap.id ℂ (ModulatedSchwartz G) := by
  ext φ χ u
  have h1 := congrArg (fun g : 𝓢(ℝ, ℂ) ↦ g u)
    (DFunLike.congr_fun
      (twistedLeftInv_comp_twistedDiffOp (logMod_pos_of_one_lt hγ) (χ (unitPart γ))) (φ.coeff χ))
  simpa using h1

/-- Split homotopy `P_γ ∘ R_γ + i ∘ Q_γ = id` on `ModulatedExpSchwartz G I` when `0 ∈ I`. -/
theorem modulatedExpDiffOp_comp_leftInv_add_proj (I : Set ℝ) (h0 : (0 : ℝ) ∈ I) {γ : G}
    (hγ : 1 < modReal γ) :
    (modulatedExpDiffOp (G := G) I γ).comp (modulatedExpLeftInv I h0 hγ) +
        (modulatedEntireToExp I).comp (modulatedExpProjToEntire I h0 hγ) =
      ContinuousLinearMap.id ℂ (ModulatedExpSchwartz G I) := by
  ext φ χ u
  have hL :
      ((((modulatedExpDiffOp (G := G) I γ).comp (modulatedExpLeftInv I h0 hγ) +
          (modulatedEntireToExp I).comp (modulatedExpProjToEntire I h0 hγ)) φ).coeff χ) u =
      (((expTwistedDiffOp I (logMod γ) (χ (unitPart γ))).comp
          (expTwistedLeftInv I h0 (logMod_pos_of_one_lt hγ) (χ (unitPart γ))) +
        expTwistedProjOp I h0 (logMod_pos_of_one_lt hγ) (χ (unitPart γ)))
          (φ.coeff χ)) u := by
    simp [modulatedExpProjToEntire]
  have hEq := congrArg (fun g : ExpSchwartz I ↦ g u)
    (DFunLike.congr_fun
      (expTwistedDiffOp_comp_leftInv_add_proj I h0 (logMod_pos_of_one_lt hγ) (χ (unitPart γ)))
      (φ.coeff χ))
  exact hL.trans hEq

/-- Split homotopy `P_γ ∘ R_γ + i ∘ Q_γ = id` on `ModulatedSchwartz G`. -/
theorem modulatedSchwartzDiffOp_comp_leftInv_add_proj {γ : G} (hγ : 1 < modReal γ) :
    (modulatedSchwartzDiffOp (G := G) γ).comp (modulatedSchwartzLeftInv hγ) +
        modulatedEntireToSchwartz.comp (modulatedSchwartzProjToEntire hγ) =
      ContinuousLinearMap.id ℂ (ModulatedSchwartz G) := by
  ext φ χ u
  have hL :
      (((modulatedSchwartzDiffOp (G := G) γ).comp (modulatedSchwartzLeftInv hγ) +
          modulatedEntireToSchwartz.comp (modulatedSchwartzProjToEntire hγ)) φ).coeff χ =
      ((twistedDiffOp (logMod γ) (χ (unitPart γ))).comp
          (twistedLeftInv (logMod_pos_of_one_lt hγ) (χ (unitPart γ))) +
        twistedProjOp (logMod_pos_of_one_lt hγ) (χ (unitPart γ))) (φ.coeff χ) := by
    simp
  have hEq : (((modulatedSchwartzDiffOp (G := G) γ).comp (modulatedSchwartzLeftInv hγ) +
        modulatedEntireToSchwartz.comp (modulatedSchwartzProjToEntire hγ)) φ).coeff χ =
      φ.coeff χ := by
    rw [hL, twistedDiffOp_comp_twistedLeftInv_add_proj, ContinuousLinearMap.id_apply]
  exact congrArg (fun g : 𝓢(ℝ, ℂ) ↦ g u) hEq

/-- `Q_γ ∘ P_γ = 0` from `ModulatedSchwartz G` to `ModulatedEntireSchwartz G`. -/
theorem modulatedSchwartzProjToEntire_comp_diffOp {γ : G} (hγ : 1 < modReal γ) :
    (modulatedSchwartzProjToEntire (G := G) hγ).comp (modulatedSchwartzDiffOp γ) = 0 := by
  ext φ χ u
  have h1 := congrArg (fun g : EntireSchwartz ↦ g u)
    (DFunLike.congr_fun
      (twistedProjToEntire_comp_diffOp (logMod_pos_of_one_lt hγ) (χ (unitPart γ))) (φ.coeff χ))
  simpa using h1

/-- `Q_γ ∘ P_γ = 0` from `ModulatedExpSchwartz G I` to `ModulatedEntireSchwartz G` when `0 ∈ I`. -/
theorem modulatedExpProjToEntire_comp_diffOp (I : Set ℝ) (h0 : (0 : ℝ) ∈ I) {γ : G}
    (hγ : 1 < modReal γ) :
    (modulatedExpProjToEntire (G := G) I h0 hγ).comp (modulatedExpDiffOp I γ) = 0 := by
  rw [modulatedExpProjToEntire, ContinuousLinearMap.comp_assoc,
    modulatedExpToSchwartz_comp_diffOp, ← ContinuousLinearMap.comp_assoc,
    modulatedSchwartzProjToEntire_comp_diffOp, ContinuousLinearMap.zero_comp]

/-- Commutation `P_{γ₁} ∘ P_{γ₂} = P_{γ₂} ∘ P_{γ₁}` on `ModulatedExpSchwartz G I`. -/
theorem modulatedExpDiffOp_comm (I : Set ℝ) (γ₁ γ₂ : G) :
    (modulatedExpDiffOp (G := G) I γ₁).comp (modulatedExpDiffOp I γ₂) =
      (modulatedExpDiffOp I γ₂).comp (modulatedExpDiffOp I γ₁) := by
  ext φ χ u
  have h1 := congrArg (fun g : ExpSchwartz I ↦ g u)
    (DFunLike.congr_fun
      (expTwistedDiffOp_comm I (logMod γ₁) (logMod γ₂) (χ (unitPart γ₁)) (χ (unitPart γ₂)))
      (φ.coeff χ))
  simpa using h1

/-- Commutation `P_{γ₁} ∘ P_{γ₂} = P_{γ₂} ∘ P_{γ₁}` on `ModulatedSchwartz G`. -/
theorem modulatedSchwartzDiffOp_comm (γ₁ γ₂ : G) :
    (modulatedSchwartzDiffOp (G := G) γ₁).comp (modulatedSchwartzDiffOp γ₂) =
      (modulatedSchwartzDiffOp γ₂).comp (modulatedSchwartzDiffOp γ₁) := by
  ext φ χ u
  have h1 := congrArg (fun g : 𝓢(ℝ, ℂ) ↦ g u)
    (DFunLike.congr_fun
      (twistedDiffOp_comm (logMod γ₁) (logMod γ₂) (χ (unitPart γ₁)) (χ (unitPart γ₂)))
      (φ.coeff χ))
  simpa using h1

/-- `modulatedExpIncl` intertwines `modulatedExpLeftInv` when `0 ∈ I₁`. -/
theorem modulatedExpIncl_comp_leftInv {I₁ I₂ : Set ℝ} (h : I₁ ⊆ I₂) (h0 : (0 : ℝ) ∈ I₁)
    {γ : G} (hγ : 1 < modReal γ) :
    (modulatedExpIncl (G := G) h).comp (modulatedExpLeftInv I₂ (h h0) hγ) =
      (modulatedExpLeftInv I₁ h0 hγ).comp (modulatedExpIncl h) := by
  ext φ χ u
  have hEq :
      expSchwartzToSchwartz I₁ h0 (expSchwartzIncl h (φ.coeff χ)) =
        expSchwartzToSchwartz I₂ (h h0) (φ.coeff χ) := by
    ext v
    simp
  simp [hEq]

/-- `modulatedExpToSchwartz` intertwines `modulatedExpLeftInv` with `modulatedSchwartzLeftInv`. -/
theorem modulatedExpToSchwartz_comp_leftInv (I : Set ℝ) (h0 : (0 : ℝ) ∈ I) {γ : G}
    (hγ : 1 < modReal γ) :
    (modulatedExpToSchwartz (G := G) I h0).comp (modulatedExpLeftInv I h0 hγ) =
      (modulatedSchwartzLeftInv hγ).comp (modulatedExpToSchwartz I h0) := by
  ext φ χ u
  simp

/-- Global `G₁`-isotypic projection `Π_χ` on `ModulatedSchwartz G`. -/
def modulatedSchwartzIsotypicProj (χ : PontryaginDual (normOneSubgroup G)) :
    ModulatedSchwartz G →L[ℂ] ModulatedSchwartz G := by
  classical
  exact schwartzDiagEndo
    (fun η ↦ if η = χ then ContinuousLinearMap.id ℂ 𝓢(ℝ, ℂ) else 0)
    fun p ↦ ⟨1, zero_le_one, {p}, fun η v ↦ by by_cases h : η = χ <;> simp [h]⟩

@[simp]
theorem modulatedSchwartzIsotypicProj_coeff (χ η : PontryaginDual (normOneSubgroup G))
    (φ : ModulatedSchwartz G) [Decidable (η = χ)] :
    (modulatedSchwartzIsotypicProj χ φ).coeff η = if η = χ then φ.coeff η else 0 := by
  rw [modulatedSchwartzIsotypicProj, schwartzDiagEndo_coeff]
  by_cases h : η = χ <;> simp [h]

/-- Global `G₁`-isotypic projection `Π_χ` on `ModulatedExpSchwartz G I`. -/
def modulatedExpIsotypicProj (I : Set ℝ) (χ : PontryaginDual (normOneSubgroup G)) :
    ModulatedExpSchwartz G I →L[ℂ] ModulatedExpSchwartz G I := by
  classical
  exact expDiagEndo I
    (fun η ↦ if η = χ then ContinuousLinearMap.id ℂ (ExpSchwartz I) else 0)
    (fun p ↦ ⟨1, zero_le_one, {p}, fun η v ↦ by by_cases h : η = χ <;> simp [h]⟩)
    (fun β ↦ (modulatedSchwartzIsotypicProj χ).comp (modulatedExpWeightCLM I β))
    (fun β φ η ↦ by
      rw [ContinuousLinearMap.comp_apply, modulatedSchwartzIsotypicProj_coeff,
        modulatedExpWeightCLM_coeff]
      by_cases h : η = χ
      · simp [h]
      · simp [h, ← expSchwartzWeightLM_apply, map_zero])

@[simp]
theorem modulatedExpIsotypicProj_coeff (I : Set ℝ) (χ η : PontryaginDual (normOneSubgroup G))
    (φ : ModulatedExpSchwartz G I) [Decidable (η = χ)] :
    (modulatedExpIsotypicProj I χ φ).coeff η = if η = χ then φ.coeff η else 0 := by
  rw [modulatedExpIsotypicProj, expDiagEndo_coeff]
  by_cases h : η = χ <;> simp [h]

/-- Pointwise integral formula for the `G₁`-isotypic projection on `ModulatedSchwartz G`:
`(Π_χ φ)(g) = χ(unitPart g) * ∫_{G₁} star (χ h) * φ (h * sectionExp (logMod g)) dμ₁(h)`. -/
theorem modulatedSchwartzEval_isotypicProj (χ : PontryaginDual (normOneSubgroup G))
    (φ : ModulatedSchwartz G) (g : G) :
    modulatedSchwartzEval (modulatedSchwartzIsotypicProj χ φ) g =
      φ.coeff χ (logMod g) * (χ (unitPart g) : ℂ) := by
  classical
  rw [modulatedSchwartzEval_def]
  simp only [modulatedSchwartzIsotypicProj_coeff]
  rw [tsum_eq_single χ]
  · simp
  · intro η hη
    simp [hη]

/-- `modulatedExpIsotypicProj` is idempotent. -/
theorem modulatedExpIsotypicProj_idempotent (I : Set ℝ) (χ : PontryaginDual (normOneSubgroup G)) :
    (modulatedExpIsotypicProj (G := G) I χ).comp (modulatedExpIsotypicProj I χ) =
      modulatedExpIsotypicProj I χ := by
  classical
  ext φ η u
  by_cases h : η = χ <;> simp [h]

/-- `modulatedSchwartzIsotypicProj` is idempotent. -/
theorem modulatedSchwartzIsotypicProj_idempotent (χ : PontryaginDual (normOneSubgroup G)) :
    (modulatedSchwartzIsotypicProj (G := G) χ).comp (modulatedSchwartzIsotypicProj χ) =
      modulatedSchwartzIsotypicProj χ := by
  classical
  ext φ η u
  by_cases h : η = χ <;> simp [h]

/-- `modulatedExpIsotypicProj` commutes with `modulatedExpDiffOp`. -/
theorem modulatedExpIsotypicProj_comp_diffOp (I : Set ℝ) (χ : PontryaginDual (normOneSubgroup G))
    (γ : G) :
    (modulatedExpIsotypicProj (G := G) I χ).comp (modulatedExpDiffOp I γ) =
      (modulatedExpDiffOp I γ).comp (modulatedExpIsotypicProj I χ) := by
  classical
  ext φ η u
  by_cases h : η = χ <;> simp [h]

/-- `modulatedSchwartzIsotypicProj` commutes with `modulatedSchwartzDiffOp`. -/
theorem modulatedSchwartzIsotypicProj_comp_diffOp (χ : PontryaginDual (normOneSubgroup G))
    (γ : G) :
    (modulatedSchwartzIsotypicProj (G := G) χ).comp (modulatedSchwartzDiffOp γ) =
      (modulatedSchwartzDiffOp γ).comp (modulatedSchwartzIsotypicProj χ) := by
  classical
  ext φ η u
  by_cases h : η = χ <;> simp [h]

/-- `modulatedExpIncl` intertwines `modulatedExpIsotypicProj`. -/
theorem modulatedExpIncl_comp_isotypicProj {I₁ I₂ : Set ℝ} (h : I₁ ⊆ I₂)
    (χ : PontryaginDual (normOneSubgroup G)) :
    (modulatedExpIncl (G := G) h).comp (modulatedExpIsotypicProj I₂ χ) =
      (modulatedExpIsotypicProj I₁ χ).comp (modulatedExpIncl h) := by
  classical
  ext φ η u
  by_cases hη : η = χ <;> simp [hη]

/-- `modulatedExpToSchwartz` intertwines `modulatedExpIsotypicProj` with
`modulatedSchwartzIsotypicProj`. -/
theorem modulatedExpToSchwartz_comp_isotypicProj (I : Set ℝ) (h0 : (0 : ℝ) ∈ I)
    (χ : PontryaginDual (normOneSubgroup G)) :
    (modulatedExpToSchwartz (G := G) I h0).comp (modulatedExpIsotypicProj I χ) =
      (modulatedSchwartzIsotypicProj χ).comp (modulatedExpToSchwartz I h0) := by
  classical
  ext φ η u
  by_cases hη : η = χ <;> simp [hη]

/-- `modulatedExpIsotypicProj` commutes with `modulatedExpLeftInv` when `0 ∈ I`. -/
theorem modulatedExpIsotypicProj_comp_leftInv (I : Set ℝ) (h0 : (0 : ℝ) ∈ I)
    (χ : PontryaginDual (normOneSubgroup G)) {γ : G} (hγ : 1 < modReal γ) :
    (modulatedExpIsotypicProj (G := G) I χ).comp (modulatedExpLeftInv I h0 hγ) =
      (modulatedExpLeftInv I h0 hγ).comp (modulatedExpIsotypicProj I χ) := by
  classical
  ext φ η u
  by_cases hη : η = χ <;> simp [hη]

/-- `modulatedSchwartzIsotypicProj` commutes with `modulatedSchwartzLeftInv`. -/
theorem modulatedSchwartzIsotypicProj_comp_leftInv (χ : PontryaginDual (normOneSubgroup G))
    {γ : G} (hγ : 1 < modReal γ) :
    (modulatedSchwartzIsotypicProj (G := G) χ).comp (modulatedSchwartzLeftInv hγ) =
      (modulatedSchwartzLeftInv hγ).comp (modulatedSchwartzIsotypicProj χ) := by
  classical
  ext φ η u
  by_cases hη : η = χ <;> simp [hη]

/-- `modulatedSchwartzProjToEntire` intertwines `G₁`-isotypic projections. -/
theorem modulatedExpIsotypicProj_comp_projToEntire (χ : PontryaginDual (normOneSubgroup G))
    {γ : G} (hγ : 1 < modReal γ) :
    (modulatedExpIsotypicProj (G := G) Set.univ χ).comp (modulatedSchwartzProjToEntire hγ) =
      (modulatedSchwartzProjToEntire hγ).comp (modulatedSchwartzIsotypicProj χ) := by
  classical
  ext φ η u
  by_cases hη : η = χ <;> simp [hη]

/-- Canonical continuous linear product map `S_I(G) →L[ℂ] ∏ χ, range (Π_χ)` into the product of
`G₁`-isotypic components. -/
def modulatedExpIsotypicProduct (I : Set ℝ) :
    ModulatedExpSchwartz G I →L[ℂ]
      (∀ χ : PontryaginDual (normOneSubgroup G),
        LinearMap.range (modulatedExpIsotypicProj (G := G) I χ).toLinearMap) :=
  ContinuousLinearMap.pi fun χ ↦
    (modulatedExpIsotypicProj I χ).codRestrict _ fun φ ↦ ⟨φ, rfl⟩

@[simp]
theorem modulatedExpIsotypicProduct_apply (I : Set ℝ) (φ : ModulatedExpSchwartz G I)
    (χ : PontryaginDual (normOneSubgroup G)) :
    (modulatedExpIsotypicProduct (G := G) I φ χ).1 = modulatedExpIsotypicProj I χ φ := by rfl

/-- The canonical product map `S_I(G) → ∏ χ, S_I(G)(χ)` is injective (Fourier inversion on
`G₁`). -/
theorem modulatedExpIsotypicProduct_injective (I : Set ℝ) :
    Function.Injective (modulatedExpIsotypicProduct (G := G) I) := by
  classical
  intro φ ψ hEq
  refine ModulatedExpSchwartz.ext <| funext fun χ ↦ ?_
  have hχ := congrArg (fun f ↦ (f χ).1.coeff χ) hEq
  simpa [modulatedExpIsotypicProduct] using hχ

/-- Canonical continuous linear product map `S(G) →L[ℂ] ∏ χ, range (Π_χ)` into the product of
`G₁`-isotypic components. -/
def modulatedSchwartzIsotypicProduct :
    ModulatedSchwartz G →L[ℂ]
      (∀ χ : PontryaginDual (normOneSubgroup G),
        LinearMap.range (modulatedSchwartzIsotypicProj (G := G) χ).toLinearMap) :=
  ContinuousLinearMap.pi fun χ ↦
    (modulatedSchwartzIsotypicProj χ).codRestrict _ fun φ ↦ ⟨φ, rfl⟩

@[simp]
theorem modulatedSchwartzIsotypicProduct_apply (φ : ModulatedSchwartz G)
    (χ : PontryaginDual (normOneSubgroup G)) :
    (modulatedSchwartzIsotypicProduct (G := G) φ χ).1 = modulatedSchwartzIsotypicProj χ φ := by rfl

/-- The canonical product map `S(G) → ∏ χ, S(G)(χ)` is injective. -/
theorem modulatedSchwartzIsotypicProduct_injective :
    Function.Injective (modulatedSchwartzIsotypicProduct (G := G)) := by
  classical
  intro φ ψ hEq
  refine ModulatedSchwartz.ext <| funext fun χ ↦ ?_
  have hχ := congrArg (fun f ↦ (f χ).1.coeff χ) hEq
  simpa [modulatedSchwartzIsotypicProduct] using hχ

end GlobalOperators

/-! ### Continuous embeddings of `S(G)` and `S_I(G)` into Hardy–Sobolev spaces -/

section HardySobolevEmbedding

open PaperLib.SchwartzBruhat (HardySobolevSpace hardySobolevMeasure hardySobolevMeasure_def
  hardySobolevWeight hardySobolevWeight_def hardySobolevWeight_pos measurable_hardySobolevWeight
  exists_hardySobolev_eLpNorm_bound)

variable (G) in
/-- View a `ModulatedBruhat.ModulatedGroup G` instance as a
`SchwartzBruhat.ModulatedGroup G`. -/
@[expose]
def toSchwartzModulatedGroup :
    _root_.SchwartzBruhat.ModulatedGroup G where
  moduleHom := ModulatedGroup.modulus
  isProperMap_moduleHom := ModulatedGroup.isProperMap_modulus

/-- The underlying module homomorphism of `toSchwartzModulatedGroup G` is
`ModulatedGroup.modulus`. -/
@[simp]
theorem toSchwartzModulatedGroup_moduleHom :
    (toSchwartzModulatedGroup G).moduleHom = ModulatedGroup.modulus :=
  rfl

private lemma pow_one_add_sq_le (u : ℝ) (m : ℕ) :
    (1 + u ^ 2) ^ m ≤ (2 : ℝ) ^ m * (1 + |u| ^ (2 * m)) := by
  by_cases hu : |u| ≤ 1
  · have h1 : 1 + u ^ 2 ≤ 2 := by
      have hsq : u ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg u]
      linarith
    calc (1 + u ^ 2) ^ m ≤ (2 : ℝ) ^ m := by gcongr
      _ = (2 : ℝ) ^ m * 1 := (mul_one _).symm
      _ ≤ (2 : ℝ) ^ m * (1 + |u| ^ (2 * m)) := by
        gcongr; linarith [pow_nonneg (abs_nonneg u) (2 * m)]
  · push Not at hu
    have h1 : 1 + u ^ 2 ≤ 2 * u ^ 2 := by
      have hsq : 1 ≤ u ^ 2 := by rw [← sq_abs]; nlinarith
      linarith
    have hpow2 : (u ^ 2) ^ m = |u| ^ (2 * m) := by rw [← sq_abs, ← pow_mul]
    calc (1 + u ^ 2) ^ m ≤ (2 * u ^ 2) ^ m := by gcongr
      _ = (2 : ℝ) ^ m * |u| ^ (2 * m) := by rw [mul_pow, hpow2]
      _ ≤ (2 : ℝ) ^ m * (1 + |u| ^ (2 * m)) := by gcongr; linarith

private lemma schwartzStepEval_decay_bound {F : Finset (PontryaginDual (normOneSubgroup G))}
    (m : ℕ) (φ : ModulatedSchwartzStep G F) (g : G) :
    ‖schwartzStepEval φ g‖ * max (modReal g ^ (-(0 : ℝ))) (modReal g ^ (0 : ℝ)) *
        (1 + (logMod g) ^ 2) ^ m ≤
      (∑' χ : DualFinSubgroup G F, ((1 + (wordLength F χ : ℝ)) ^ (F.card + 1))⁻¹) *
        (2 : ℝ) ^ m *
        (schwartzStepSeminorm F (F.card + 1, (0, 0)) φ +
          schwartzStepSeminorm F (F.card + 1, (2 * m, 0)) φ) := by
  set u := logMod g
  have hpow_le : (1 + u ^ 2) ^ m ≤ (2 : ℝ) ^ m * (1 + |u| ^ (2 * m)) := pow_one_add_sq_le u m
  have hmax_one : max (modReal g ^ (-(0 : ℝ))) (modReal g ^ (0 : ℝ)) = 1 := by simp
  set C := (2 : ℝ) ^ m *
      (schwartzStepSeminorm F (F.card + 1, (0, 0)) φ +
        schwartzStepSeminorm F (F.card + 1, (2 * m, 0)) φ)
  have hterm : ∀ χ : DualFinSubgroup G F,
      ‖φ.coeff χ u * (χ.1 (unitPart g) : ℂ)‖ * (1 + u ^ 2) ^ m ≤
        ((1 + (wordLength F χ : ℝ)) ^ (F.card + 1))⁻¹ * C := fun χ ↦ by
    rw [norm_mul, Circle.norm_coe, mul_one]
    have hwpos : 0 < (1 + (wordLength F χ : ℝ)) ^ (F.card + 1) := by positivity
    have h0 : ‖φ.coeff χ u‖ ≤ SchwartzMap.seminorm ℂ 0 0 (φ.coeff χ) := by
      simpa using SchwartzMap.le_seminorm ℂ 0 0 (φ.coeff χ) u
    have h2m : |u| ^ (2 * m) * ‖φ.coeff χ u‖ ≤ SchwartzMap.seminorm ℂ (2 * m) 0 (φ.coeff χ) := by
      simpa [Real.norm_eq_abs] using SchwartzMap.le_seminorm ℂ (2 * m) 0 (φ.coeff χ) u
    have hsum_sem : (1 + |u| ^ (2 * m)) * ‖φ.coeff χ u‖ ≤
        SchwartzMap.seminorm ℂ 0 0 (φ.coeff χ) +
          SchwartzMap.seminorm ℂ (2 * m) 0 (φ.coeff χ) := by
      rw [add_mul, one_mul]; exact add_le_add h0 h2m
    have hstep0 := weight_mul_seminorm_le_rapidSeqSeminorm
      (w := wordLength F)
      (q := (fun p : ℕ × ℕ ↦ SchwartzMap.seminorm ℂ p.1 p.2 :
        SeminormFamily ℂ 𝓢(ℝ, ℂ) (ℕ × ℕ)))
      (F.card + 1) (0, 0) φ χ
    have hstep2m := weight_mul_seminorm_le_rapidSeqSeminorm
      (w := wordLength F)
      (q := (fun p : ℕ × ℕ ↦ SchwartzMap.seminorm ℂ p.1 p.2 :
        SeminormFamily ℂ 𝓢(ℝ, ℂ) (ℕ × ℕ)))
      (F.card + 1) (2 * m, 0) φ χ
    have hdiv : SchwartzMap.seminorm ℂ 0 0 (φ.coeff χ) +
          SchwartzMap.seminorm ℂ (2 * m) 0 (φ.coeff χ) ≤
        ((1 + (wordLength F χ : ℝ)) ^ (F.card + 1))⁻¹ *
          (schwartzStepSeminorm F (F.card + 1, (0, 0)) φ +
            schwartzStepSeminorm F (F.card + 1, (2 * m, 0)) φ) := by
      rw [inv_mul_eq_div, le_div_iff₀ hwpos, mul_comm, mul_add]; exact add_le_add hstep0 hstep2m
    calc ‖φ.coeff χ u‖ * (1 + u ^ 2) ^ m
        ≤ ‖φ.coeff χ u‖ * ((2 : ℝ) ^ m * (1 + |u| ^ (2 * m))) :=
          mul_le_mul_of_nonneg_left hpow_le (norm_nonneg _)
      _ = (2 : ℝ) ^ m * ((1 + |u| ^ (2 * m)) * ‖φ.coeff χ u‖) := by ring
      _ ≤ (2 : ℝ) ^ m * (((1 + (wordLength F χ : ℝ)) ^ (F.card + 1))⁻¹ *
            (schwartzStepSeminorm F (F.card + 1, (0, 0)) φ +
              schwartzStepSeminorm F (F.card + 1, (2 * m, 0)) φ)) :=
          mul_le_mul_of_nonneg_left (hsum_sem.trans hdiv) (by positivity)
      _ = ((1 + (wordLength F χ : ℝ)) ^ (F.card + 1))⁻¹ * C := by simp only [C]; ring
  have hsum_step : Summable fun χ : DualFinSubgroup G F ↦
      ‖φ.coeff χ u * (χ.1 (unitPart g) : ℂ)‖ := summable_schwartzStep_norm F φ g
  have hnorm_le : ‖schwartzStepEval φ g‖ ≤
      ∑' χ : DualFinSubgroup G F, ‖φ.coeff χ u * (χ.1 (unitPart g) : ℂ)‖ := by
    rw [schwartzStepEval_def]; exact norm_tsum_le_tsum_norm hsum_step
  have hsum_lhs : Summable fun χ : DualFinSubgroup G F ↦
      ‖φ.coeff χ u * (χ.1 (unitPart g) : ℂ)‖ * (1 + u ^ 2) ^ m :=
    hsum_step.mul_right ((1 + u ^ 2) ^ m)
  have hsum_rhs : Summable fun χ : DualFinSubgroup G F ↦
      ((1 + (wordLength F χ : ℝ)) ^ (F.card + 1))⁻¹ * C :=
    (summable_inv_one_add_wordLength_succ_card F).mul_right C
  rw [hmax_one, mul_one]
  calc ‖schwartzStepEval φ g‖ * (1 + u ^ 2) ^ m
      ≤ (∑' χ : DualFinSubgroup G F, ‖φ.coeff χ u * (χ.1 (unitPart g) : ℂ)‖) *
          (1 + u ^ 2) ^ m := mul_le_mul_of_nonneg_right hnorm_le (by positivity)
    _ = ∑' χ : DualFinSubgroup G F, ‖φ.coeff χ u * (χ.1 (unitPart g) : ℂ)‖ * (1 + u ^ 2) ^ m := by
        rw [← tsum_mul_right]
    _ ≤ ∑' χ : DualFinSubgroup G F, ((1 + (wordLength F χ : ℝ)) ^ (F.card + 1))⁻¹ * C :=
        hsum_lhs.tsum_le_tsum hterm hsum_rhs
    _ = (∑' χ : DualFinSubgroup G F, ((1 + (wordLength F χ : ℝ)) ^ (F.card + 1))⁻¹) * C :=
        tsum_mul_right
    _ = (∑' χ : DualFinSubgroup G F, ((1 + (wordLength F χ : ℝ)) ^ (F.card + 1))⁻¹) *
          (2 : ℝ) ^ m *
          (schwartzStepSeminorm F (F.card + 1, (0, 0)) φ +
            schwartzStepSeminorm F (F.card + 1, (2 * m, 0)) φ) := by simp only [C]; ring

/-- Every element `φ : ModulatedSchwartz G` defines a `MemLp` function in
`HardySobolevSpace (toSchwartzModulatedGroup G) μ 0 s`. -/
theorem memLp_modulatedSchwartzEval_hardySobolev [LocallyCompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] (s : ℝ) (φ : ModulatedSchwartz G) :
    MemLp (modulatedSchwartzEval φ) 2
      (hardySobolevMeasure (toSchwartzModulatedGroup G) μ 0 s) := by
  obtain ⟨F, ψ, rfl⟩ := exists_schwartzStepInclLM_eq φ
  let m : ℕ := Nat.ceil (max (s / 4 + 1) 0)
  have hm : s / 4 + 1 ≤ (m : ℝ) := (le_max_left _ _).trans (Nat.le_ceil _)
  obtain ⟨K, _, hK⟩ := exists_hardySobolev_eLpNorm_bound (toSchwartzModulatedGroup G)
    ModulatedGroup.sectionHom ModulatedGroup.modulus_sectionHom μ 0 s m hm
  have hEq : modulatedSchwartzEval (schwartzStepInclLM F ψ) = schwartzStepEval ψ :=
    funext (modulatedSchwartzEval_stepIncl F ψ)
  rw [hEq]
  set C := (∑' χ : DualFinSubgroup G F, ((1 + (wordLength F χ : ℝ)) ^ (F.card + 1))⁻¹) *
    (2 : ℝ) ^ m * (schwartzStepSeminorm F (F.card + 1, (0, 0)) ψ +
      schwartzStepSeminorm F (F.card + 1, (2 * m, 0)) ψ)
  refine (hK (schwartzStepEval ψ) (continuous_schwartzStepEval ψ) C ?_ fun g ↦ ?_).1
  · exact mul_nonneg (mul_nonneg (tsum_nonneg fun _ ↦ by positivity) (by positivity))
      (add_nonneg (apply_nonneg _ _) (apply_nonneg _ _))
  · rw [toSchwartzModulatedGroup_moduleHom, ← modReal_def, ← logMod_def]
    exact schwartzStepEval_decay_bound m ψ g

private def modulatedSchwartzToHardySobolevLM [LocallyCompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] (s : ℝ) :
    ModulatedSchwartz G →ₗ[ℂ] HardySobolevSpace (toSchwartzModulatedGroup G) μ 0 s where
  toFun φ := (memLp_modulatedSchwartzEval_hardySobolev μ s φ).toLp (modulatedSchwartzEval φ)
  map_add' φ ψ := by
    apply Lp.ext
    have hadd :
        modulatedSchwartzEval (φ + ψ) = modulatedSchwartzEval φ + modulatedSchwartzEval ψ := by
      obtain ⟨F₁, ψ₁, rfl⟩ := exists_schwartzStepInclLM_eq φ
      obtain ⟨F₂, ψ₂, rfl⟩ := exists_schwartzStepInclLM_eq ψ
      classical
      let F := F₁ ∪ F₂
      have hF1 : F₁ ⊆ F := Finset.subset_union_left
      have hF2 : F₂ ⊆ F := Finset.subset_union_right
      have h1 : schwartzStepInclLM F₁ ψ₁ =
          schwartzStepInclLM F (schwartzStepMonoF hF1 ψ₁) := by
        refine ModulatedSchwartz.ext <| funext fun χ ↦ ?_
        rw [schwartzStepInclLM_coeff, schwartzStepInclLM_coeff]
        by_cases hχ : χ ∈ DualFinSubgroup G F
        · simp only [hχ, ↓reduceDIte, schwartzStepMonoF_apply]
        · have hnot1 : χ ∉ DualFinSubgroup G F₁ := fun hm ↦ hχ (Subgroup.closure_mono hF1 hm)
          simp [hχ, hnot1]
      have h2 : schwartzStepInclLM F₂ ψ₂ =
          schwartzStepInclLM F (schwartzStepMonoF hF2 ψ₂) := by
        refine ModulatedSchwartz.ext <| funext fun χ ↦ ?_
        rw [schwartzStepInclLM_coeff, schwartzStepInclLM_coeff]
        by_cases hχ : χ ∈ DualFinSubgroup G F
        · simp only [hχ, ↓reduceDIte, schwartzStepMonoF_apply]
        · have hnot2 : χ ∉ DualFinSubgroup G F₂ := fun hm ↦ hχ (Subgroup.closure_mono hF2 hm)
          simp [hχ, hnot2]
      rw [h1, h2, ← map_add]
      funext g; simp only [Pi.add_apply]
      rw [modulatedSchwartzEval_stepIncl, modulatedSchwartzEval_stepIncl,
        modulatedSchwartzEval_stepIncl]
      simpa only [schwartzStepEvalLM_apply, Pi.add_apply] using
        congrFun (map_add (schwartzStepEvalLM F)
          (schwartzStepMonoF hF1 ψ₁) (schwartzStepMonoF hF2 ψ₂)) g
    let fφ : HardySobolevSpace (toSchwartzModulatedGroup G) μ 0 s :=
      (memLp_modulatedSchwartzEval_hardySobolev μ s φ).toLp (modulatedSchwartzEval φ)
    let fψ : HardySobolevSpace (toSchwartzModulatedGroup G) μ 0 s :=
      (memLp_modulatedSchwartzEval_hardySobolev μ s ψ).toLp (modulatedSchwartzEval ψ)
    filter_upwards [(memLp_modulatedSchwartzEval_hardySobolev μ s (φ + ψ)).coeFn_toLp,
      Lp.coeFn_add fφ fψ,
      (memLp_modulatedSchwartzEval_hardySobolev μ s φ).coeFn_toLp,
      (memLp_modulatedSchwartzEval_hardySobolev μ s ψ).coeFn_toLp] with g h1 h2 h3 h4
    change ((memLp_modulatedSchwartzEval_hardySobolev μ s (φ + ψ)).toLp
        (modulatedSchwartzEval (φ + ψ)) : G → ℂ) g =
      (fφ + fψ : HardySobolevSpace (toSchwartzModulatedGroup G) μ 0 s) g
    rw [h1, h2, Pi.add_apply, h3, h4, hadd, Pi.add_apply]
  map_smul' c φ := by
    apply Lp.ext
    have hsmul : modulatedSchwartzEval (c • φ) = c • modulatedSchwartzEval φ := by
      obtain ⟨F, ψ, rfl⟩ := exists_schwartzStepInclLM_eq φ
      rw [← map_smul]
      funext g; simp only [Pi.smul_apply]
      rw [modulatedSchwartzEval_stepIncl, modulatedSchwartzEval_stepIncl]
      simpa only [schwartzStepEvalLM_apply, Pi.smul_apply] using
        congrFun (map_smul (schwartzStepEvalLM F) c ψ) g
    let fφ : HardySobolevSpace (toSchwartzModulatedGroup G) μ 0 s :=
      (memLp_modulatedSchwartzEval_hardySobolev μ s φ).toLp (modulatedSchwartzEval φ)
    filter_upwards [(memLp_modulatedSchwartzEval_hardySobolev μ s (c • φ)).coeFn_toLp,
      Lp.coeFn_smul c fφ,
      (memLp_modulatedSchwartzEval_hardySobolev μ s φ).coeFn_toLp] with g h1 h2 h3
    change ((memLp_modulatedSchwartzEval_hardySobolev μ s (c • φ)).toLp
        (modulatedSchwartzEval (c • φ)) : G → ℂ) g =
      (c • fφ : HardySobolevSpace (toSchwartzModulatedGroup G) μ 0 s) g
    rw [h1, h2, Pi.smul_apply, h3, hsmul, Pi.smul_apply]

/-- Continuous linear embedding
`ModulatedSchwartz G →L[ℂ] HardySobolevSpace (toSchwartzModulatedGroup G) μ 0 s`. -/
def modulatedSchwartzToHardySobolev [LocallyCompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] (s : ℝ) :
    ModulatedSchwartz G →L[ℂ] HardySobolevSpace (toSchwartzModulatedGroup G) μ 0 s :=
  liftModulatedSchwartz (modulatedSchwartzToHardySobolevLM μ s) fun F ↦ by
    let m : ℕ := Nat.ceil (max (s / 4 + 1) 0)
    have hm : s / 4 + 1 ≤ (m : ℝ) := (le_max_left _ _).trans (Nat.le_ceil _)
    obtain ⟨K, hK0, hK⟩ := exists_hardySobolev_eLpNorm_bound (toSchwartzModulatedGroup G)
      ModulatedGroup.sectionHom ModulatedGroup.modulus_sectionHom μ 0 s m hm
    let toLM : ModulatedSchwartzStep G F →ₗ[ℂ]
        HardySobolevSpace (toSchwartzModulatedGroup G) μ 0 s :=
      (modulatedSchwartzToHardySobolevLM μ s).comp (schwartzStepInclLM F)
    change Continuous toLM
    refine WithSeminorms.continuous_of_isBounded
      (rapidSeqSpace_withSeminorms (wordLength F)
        (fun p : ℕ × ℕ ↦ SchwartzMap.seminorm ℂ p.1 p.2 : SeminormFamily ℂ 𝓢(ℝ, ℂ) (ℕ × ℕ)))
      (norm_withSeminorms ℂ (HardySobolevSpace (toSchwartzModulatedGroup G) μ 0 s)) toLM
      (Seminorm.IsBounded.of_real fun _ ↦ ?_)
    let p1 : ℕ × ℕ × ℕ := (F.card + 1, (0, 0))
    let p2 : ℕ × ℕ × ℕ := (F.card + 1, (2 * m, 0))
    let S : Finset (ℕ × ℕ × ℕ) := {p1, p2}
    let W : ℝ := ∑' χ : DualFinSubgroup G F, ((1 + (wordLength F χ : ℝ)) ^ (F.card + 1))⁻¹
    refine ⟨S, K * (W * (2 : ℝ) ^ m * 2), fun ψ ↦ ?_⟩
    change ‖toLM ψ‖ ≤ _
    have hEq : modulatedSchwartzEval (schwartzStepInclLM F ψ) = schwartzStepEval ψ :=
      funext (modulatedSchwartzEval_stepIncl F ψ)
    have hC0 : 0 ≤ W * (2 : ℝ) ^ m *
        (schwartzStepSeminorm F p1 ψ + schwartzStepSeminorm F p2 ψ) :=
      mul_nonneg (mul_nonneg (tsum_nonneg fun _ ↦ by positivity) (by positivity))
        (add_nonneg (apply_nonneg _ _) (apply_nonneg _ _))
    have hbound := (hK (schwartzStepEval ψ) (continuous_schwartzStepEval ψ) _ hC0 fun g ↦ by
      rw [toSchwartzModulatedGroup_moduleHom, ← modReal_def, ← logMod_def]
      exact schwartzStepEval_decay_bound m ψ g).2
    have hnorm : ‖toLM ψ‖ ≤ K * (W * (2 : ℝ) ^ m *
        (schwartzStepSeminorm F p1 ψ + schwartzStepSeminorm F p2 ψ)) := by
      change ‖(memLp_modulatedSchwartzEval_hardySobolev μ s (schwartzStepInclLM F ψ)).toLp
          (modulatedSchwartzEval (schwartzStepInclLM F ψ))‖ ≤ _
      rw [Lp.norm_toLp, hEq]
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound).trans
        (ENNReal.toReal_ofReal (mul_nonneg hK0 hC0)).le
    have hsup1 : schwartzStepSeminorm F p1 ψ ≤ S.sup (schwartzStepSeminorm F) ψ :=
      Seminorm.le_def.1 (Finset.le_sup (f := schwartzStepSeminorm F) (by simp [S])) ψ
    have hsup2 : schwartzStepSeminorm F p2 ψ ≤ S.sup (schwartzStepSeminorm F) ψ :=
      Seminorm.le_def.1 (Finset.le_sup (f := schwartzStepSeminorm F) (by simp [S])) ψ
    calc ‖toLM ψ‖ ≤ K * (W * (2 : ℝ) ^ m *
          (schwartzStepSeminorm F p1 ψ + schwartzStepSeminorm F p2 ψ)) := hnorm
      _ ≤ K * (W * (2 : ℝ) ^ m * (2 * S.sup (schwartzStepSeminorm F) ψ)) := by gcongr; linarith
      _ = K * (W * (2 : ℝ) ^ m * 2) * S.sup (schwartzStepSeminorm F) ψ := by ring

/-- Almost-everywhere representative characterization of `modulatedSchwartzToHardySobolev`. -/
theorem coeFn_modulatedSchwartzToHardySobolev [LocallyCompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] (s : ℝ) (φ : ModulatedSchwartz G) :
    (modulatedSchwartzToHardySobolev μ s φ : G → ℂ) =ᵐ[
        hardySobolevMeasure (toSchwartzModulatedGroup G) μ 0 s]
      modulatedSchwartzEval φ := by
  rw [modulatedSchwartzToHardySobolev, liftModulatedSchwartz_apply]
  exact (memLp_modulatedSchwartzEval_hardySobolev μ s φ).coeFn_toLp

/-- `modulatedSchwartzToHardySobolev μ s` is injective for every Haar measure `μ` and `s : ℝ`. -/
theorem modulatedSchwartzToHardySobolev_injective [LocallyCompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] (s : ℝ) :
    Function.Injective (modulatedSchwartzToHardySobolev (G := G) μ s) := by
  rw [injective_iff_map_eq_zero]
  intro φ hφ
  let M := toSchwartzModulatedGroup G
  have hae_meas : modulatedSchwartzEval φ =ᵐ[hardySobolevMeasure M μ 0 s] 0 := by
    filter_upwards [(coeFn_modulatedSchwartzToHardySobolev μ s φ).symm,
      show ((modulatedSchwartzToHardySobolev μ s φ : G → ℂ) =ᵐ[hardySobolevMeasure M μ 0 s] 0)
        from by rw [hφ]; exact Lp.coeFn_zero _ _ _] with g hg1 hg2
    exact hg1.trans hg2
  rw [hardySobolevMeasure_def] at hae_meas
  have hae_haar : modulatedSchwartzEval φ =ᵐ[μ] 0 := by
    have hw : Measurable fun g : G ↦ ENNReal.ofReal (hardySobolevWeight M 0 s g) :=
      (measurable_hardySobolevWeight M 0 s).ennreal_ofReal
    have hiff := (ae_withDensity_iff hw (p := fun g : G ↦ modulatedSchwartzEval φ g = 0)).1
      hae_meas
    filter_upwards [hiff] with g hg
    exact hg (ENNReal.ofReal_pos.mpr (hardySobolevWeight_pos M 0 s g)).ne'
  have hfun : modulatedSchwartzEval φ = modulatedSchwartzEval (0 : ModulatedSchwartz G) := by
    have h0 : modulatedSchwartzEval φ = 0 :=
      (continuous_modulatedSchwartzEval φ).ae_eq_iff_eq μ continuous_zero |>.1 hae_haar
    have hz : modulatedSchwartzEval (0 : ModulatedSchwartz G) = 0 := funext fun g ↦ by
      rw [modulatedSchwartzEval_def]; simp
    exact h0.trans hz.symm
  exact modulatedSchwartzEval_injective hfun

private lemma expStepEval_decay_bound {I : Set ℝ} {F : Finset (PontryaginDual (normOneSubgroup G))}
    {α : ℝ} (hpos : α ∈ I) (hneg : -α ∈ I) (m : ℕ) (φ : ModulatedExpStep G I F) (g : G) :
    ‖expStepEval φ g‖ * max (modReal g ^ (-α)) (modReal g ^ α) * (1 + (logMod g) ^ 2) ^ m ≤
      (∑' χ : DualFinSubgroup G F, ((1 + (wordLength F χ : ℝ)) ^ (F.card + 1))⁻¹) *
        (2 : ℝ) ^ m *
        (expStepSeminorm I F (F.card + 1, (⟨-α, hneg⟩, 0, 0)) φ +
          expStepSeminorm I F (F.card + 1, (⟨-α, hneg⟩, 2 * m, 0)) φ +
          expStepSeminorm I F (F.card + 1, (⟨α, hpos⟩, 0, 0)) φ +
          expStepSeminorm I F (F.card + 1, (⟨α, hpos⟩, 2 * m, 0)) φ) := by
  set u := logMod g
  have hpow_le : (1 + u ^ 2) ^ m ≤ (2 : ℝ) ^ m * (1 + |u| ^ (2 * m)) := pow_one_add_sq_le u m
  have hmod_neg : modReal g ^ (-α) = Real.exp ((-α) * u) := by
    rw [← exp_logMod g, ← Real.exp_mul, mul_comm]
  have hmod_pos : modReal g ^ α = Real.exp (α * u) := by
    rw [← exp_logMod g, ← Real.exp_mul, mul_comm]
  set C := (2 : ℝ) ^ m *
      (expStepSeminorm I F (F.card + 1, (⟨-α, hneg⟩, 0, 0)) φ +
        expStepSeminorm I F (F.card + 1, (⟨-α, hneg⟩, 2 * m, 0)) φ +
        expStepSeminorm I F (F.card + 1, (⟨α, hpos⟩, 0, 0)) φ +
        expStepSeminorm I F (F.card + 1, (⟨α, hpos⟩, 2 * m, 0)) φ)
  have hterm : ∀ χ : DualFinSubgroup G F,
      ‖φ.coeff χ u * (χ.1 (unitPart g) : ℂ)‖ *
        max (modReal g ^ (-α)) (modReal g ^ α) * (1 + u ^ 2) ^ m ≤
        ((1 + (wordLength F χ : ℝ)) ^ (F.card + 1))⁻¹ * C := fun χ ↦ by
    rw [norm_mul, Circle.norm_coe, mul_one]
    have hbranch : ∀ (β : I),
        ‖φ.coeff χ u‖ * Real.exp (β.1 * u) * (1 + u ^ 2) ^ m ≤
          ((1 + (wordLength F χ : ℝ)) ^ (F.card + 1))⁻¹ * (2 : ℝ) ^ m *
            (expStepSeminorm I F (F.card + 1, (β, 0, 0)) φ +
              expStepSeminorm I F (F.card + 1, (β, 2 * m, 0)) φ) := fun β ↦ by
      have hwpos : 0 < (1 + (wordLength F χ : ℝ)) ^ (F.card + 1) := by positivity
      have hprod : ‖φ.coeff χ u‖ * Real.exp (β.1 * u) =
          ‖expSchwartzWeight (φ.coeff χ) β u‖ := by
        rw [expSchwartzWeight_apply, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (Real.exp_pos _).le, mul_comm]
      have h0 : ‖expSchwartzWeight (φ.coeff χ) β u‖ ≤
          SchwartzMap.seminorm ℂ 0 0 (expSchwartzWeight (φ.coeff χ) β) := by
        simpa using SchwartzMap.le_seminorm ℂ 0 0 (expSchwartzWeight (φ.coeff χ) β) u
      have h2m : |u| ^ (2 * m) * ‖expSchwartzWeight (φ.coeff χ) β u‖ ≤
          SchwartzMap.seminorm ℂ (2 * m) 0 (expSchwartzWeight (φ.coeff χ) β) := by
        simpa [Real.norm_eq_abs] using
          SchwartzMap.le_seminorm ℂ (2 * m) 0 (expSchwartzWeight (φ.coeff χ) β) u
      have hsum_sem : (1 + |u| ^ (2 * m)) * ‖expSchwartzWeight (φ.coeff χ) β u‖ ≤
          expSchwartzSeminorm I (β, 0, 0) (φ.coeff χ) +
            expSchwartzSeminorm I (β, 2 * m, 0) (φ.coeff χ) := by
        rw [add_mul, one_mul, expSchwartzSeminorm_apply, expSchwartzSeminorm_apply]
        exact add_le_add h0 h2m
      have hstep0 := weight_mul_seminorm_le_rapidSeqSeminorm
        (w := wordLength F) (q := expSchwartzSeminorm I) (F.card + 1) (β, 0, 0) φ χ
      have hstep2m := weight_mul_seminorm_le_rapidSeqSeminorm
        (w := wordLength F) (q := expSchwartzSeminorm I) (F.card + 1) (β, 2 * m, 0) φ χ
      have hdiv : expSchwartzSeminorm I (β, 0, 0) (φ.coeff χ) +
            expSchwartzSeminorm I (β, 2 * m, 0) (φ.coeff χ) ≤
          ((1 + (wordLength F χ : ℝ)) ^ (F.card + 1))⁻¹ *
            (expStepSeminorm I F (F.card + 1, (β, 0, 0)) φ +
              expStepSeminorm I F (F.card + 1, (β, 2 * m, 0)) φ) := by
        rw [inv_mul_eq_div, le_div_iff₀ hwpos, mul_comm, mul_add]
        exact add_le_add hstep0 hstep2m
      calc ‖φ.coeff χ u‖ * Real.exp (β.1 * u) * (1 + u ^ 2) ^ m
          = ‖expSchwartzWeight (φ.coeff χ) β u‖ * (1 + u ^ 2) ^ m := by rw [hprod]
        _ ≤ ‖expSchwartzWeight (φ.coeff χ) β u‖ * ((2 : ℝ) ^ m * (1 + |u| ^ (2 * m))) :=
            mul_le_mul_of_nonneg_left hpow_le (norm_nonneg _)
        _ = (2 : ℝ) ^ m * ((1 + |u| ^ (2 * m)) * ‖expSchwartzWeight (φ.coeff χ) β u‖) := by ring
        _ ≤ (2 : ℝ) ^ m * (((1 + (wordLength F χ : ℝ)) ^ (F.card + 1))⁻¹ *
              (expStepSeminorm I F (F.card + 1, (β, 0, 0)) φ +
                expStepSeminorm I F (F.card + 1, (β, 2 * m, 0)) φ)) :=
            mul_le_mul_of_nonneg_left (hsum_sem.trans hdiv) (by positivity)
        _ = ((1 + (wordLength F χ : ℝ)) ^ (F.card + 1))⁻¹ * (2 : ℝ) ^ m *
              (expStepSeminorm I F (F.card + 1, (β, 0, 0)) φ +
                expStepSeminorm I F (F.card + 1, (β, 2 * m, 0)) φ) := by ring
    have hmax_le : max (modReal g ^ (-α)) (modReal g ^ α) ≤
        Real.exp ((-α) * u) + Real.exp (α * u) := by
      rw [hmod_neg, hmod_pos]
      exact max_le (le_add_of_nonneg_right (Real.exp_pos _).le)
        (le_add_of_nonneg_left (Real.exp_pos _).le)
    calc ‖φ.coeff χ u‖ * max (modReal g ^ (-α)) (modReal g ^ α) * (1 + u ^ 2) ^ m
        ≤ ‖φ.coeff χ u‖ * (Real.exp ((-α) * u) + Real.exp (α * u)) * (1 + u ^ 2) ^ m := by gcongr
      _ = ‖φ.coeff χ u‖ * Real.exp ((-α) * u) * (1 + u ^ 2) ^ m +
            ‖φ.coeff χ u‖ * Real.exp (α * u) * (1 + u ^ 2) ^ m := by ring
      _ ≤ ((1 + (wordLength F χ : ℝ)) ^ (F.card + 1))⁻¹ * (2 : ℝ) ^ m *
            (expStepSeminorm I F (F.card + 1, (⟨-α, hneg⟩, 0, 0)) φ +
              expStepSeminorm I F (F.card + 1, (⟨-α, hneg⟩, 2 * m, 0)) φ) +
          ((1 + (wordLength F χ : ℝ)) ^ (F.card + 1))⁻¹ * (2 : ℝ) ^ m *
            (expStepSeminorm I F (F.card + 1, (⟨α, hpos⟩, 0, 0)) φ +
              expStepSeminorm I F (F.card + 1, (⟨α, hpos⟩, 2 * m, 0)) φ) :=
          add_le_add (hbranch ⟨-α, hneg⟩) (hbranch ⟨α, hpos⟩)
      _ = ((1 + (wordLength F χ : ℝ)) ^ (F.card + 1))⁻¹ * C := by simp only [C]; ring
  have hsum_step : Summable fun χ : DualFinSubgroup G F ↦
      ‖φ.coeff χ u * (χ.1 (unitPart g) : ℂ)‖ :=
    summable_expStep_norm ⟨α, hpos⟩ F φ g
  have hfactor : 0 ≤ max (modReal g ^ (-α)) (modReal g ^ α) * (1 + u ^ 2) ^ m :=
    mul_nonneg (le_max_of_le_right (Real.rpow_pos_of_pos (modReal_pos g) α).le) (by positivity)
  have hnorm_le : ‖expStepEval φ g‖ ≤
      ∑' χ : DualFinSubgroup G F, ‖φ.coeff χ u * (χ.1 (unitPart g) : ℂ)‖ := by
    rw [expStepEval_def]; exact norm_tsum_le_tsum_norm hsum_step
  have hsum_lhs : Summable fun χ : DualFinSubgroup G F ↦
      ‖φ.coeff χ u * (χ.1 (unitPart g) : ℂ)‖ *
        max (modReal g ^ (-α)) (modReal g ^ α) * (1 + u ^ 2) ^ m :=
    (hsum_step.mul_right (max (modReal g ^ (-α)) (modReal g ^ α) * (1 + u ^ 2) ^ m)).congr
      fun _ ↦ by ring
  have hsum_rhs : Summable fun χ : DualFinSubgroup G F ↦
      ((1 + (wordLength F χ : ℝ)) ^ (F.card + 1))⁻¹ * C :=
    (summable_inv_one_add_wordLength_succ_card F).mul_right C
  calc ‖expStepEval φ g‖ * max (modReal g ^ (-α)) (modReal g ^ α) * (1 + u ^ 2) ^ m
      = ‖expStepEval φ g‖ * (max (modReal g ^ (-α)) (modReal g ^ α) * (1 + u ^ 2) ^ m) := by ring
    _ ≤ (∑' χ : DualFinSubgroup G F, ‖φ.coeff χ u * (χ.1 (unitPart g) : ℂ)‖) *
          (max (modReal g ^ (-α)) (modReal g ^ α) * (1 + u ^ 2) ^ m) :=
        mul_le_mul_of_nonneg_right hnorm_le hfactor
    _ = ∑' χ : DualFinSubgroup G F,
          ‖φ.coeff χ u * (χ.1 (unitPart g) : ℂ)‖ *
            max (modReal g ^ (-α)) (modReal g ^ α) * (1 + u ^ 2) ^ m := by
        rw [← tsum_mul_right]; exact tsum_congr fun _ ↦ by ring
    _ ≤ ∑' χ : DualFinSubgroup G F, ((1 + (wordLength F χ : ℝ)) ^ (F.card + 1))⁻¹ * C :=
        hsum_lhs.tsum_le_tsum hterm hsum_rhs
    _ = (∑' χ : DualFinSubgroup G F, ((1 + (wordLength F χ : ℝ)) ^ (F.card + 1))⁻¹) * C :=
        tsum_mul_right
    _ = (∑' χ : DualFinSubgroup G F, ((1 + (wordLength F χ : ℝ)) ^ (F.card + 1))⁻¹) *
          (2 : ℝ) ^ m *
          (expStepSeminorm I F (F.card + 1, (⟨-α, hneg⟩, 0, 0)) φ +
            expStepSeminorm I F (F.card + 1, (⟨-α, hneg⟩, 2 * m, 0)) φ +
            expStepSeminorm I F (F.card + 1, (⟨α, hpos⟩, 0, 0)) φ +
            expStepSeminorm I F (F.card + 1, (⟨α, hpos⟩, 2 * m, 0)) φ) := by
        simp only [C]; ring

/-- Every element `φ : ModulatedExpSchwartz G I` defines a `MemLp` function in
`HardySobolevSpace (toSchwartzModulatedGroup G) μ α s` whenever `α ∈ I` and `-α ∈ I`. -/
theorem memLp_modulatedExpEval_hardySobolev [LocallyCompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] {I : Set ℝ} {α : ℝ}
    (hpos : α ∈ I) (hneg : -α ∈ I) (s : ℝ) (φ : ModulatedExpSchwartz G I) :
    MemLp (modulatedExpEval φ) 2
      (hardySobolevMeasure (toSchwartzModulatedGroup G) μ α s) := by
  obtain ⟨F, ψ, rfl⟩ := exists_expStepInclLM_eq φ
  let m : ℕ := Nat.ceil (max (s / 4 + 1) 0)
  have hm : s / 4 + 1 ≤ (m : ℝ) := (le_max_left _ _).trans (Nat.le_ceil _)
  obtain ⟨K, _, hK⟩ := exists_hardySobolev_eLpNorm_bound (toSchwartzModulatedGroup G)
    ModulatedGroup.sectionHom ModulatedGroup.modulus_sectionHom μ α s m hm
  have hEq : modulatedExpEval (expStepInclLM I F ψ) = expStepEval ψ :=
    funext (modulatedExpEval_stepIncl I F ψ)
  rw [hEq]
  let C : ℝ := (∑' χ : DualFinSubgroup G F, ((1 + (wordLength F χ : ℝ)) ^ (F.card + 1))⁻¹) *
    (2 : ℝ) ^ m * (expStepSeminorm I F (F.card + 1, (⟨-α, hneg⟩, 0, 0)) ψ +
      expStepSeminorm I F (F.card + 1, (⟨-α, hneg⟩, 2 * m, 0)) ψ +
      expStepSeminorm I F (F.card + 1, (⟨α, hpos⟩, 0, 0)) ψ +
      expStepSeminorm I F (F.card + 1, (⟨α, hpos⟩, 2 * m, 0)) ψ)
  refine (hK (expStepEval ψ) (continuous_expStepEval ⟨α, hpos⟩ ψ) C ?_ fun g ↦ ?_).1
  · exact mul_nonneg (mul_nonneg (tsum_nonneg fun _ ↦ by positivity) (by positivity))
      (add_nonneg (add_nonneg (add_nonneg (apply_nonneg _ _) (apply_nonneg _ _))
        (apply_nonneg _ _)) (apply_nonneg _ _))
  · rw [toSchwartzModulatedGroup_moduleHom, ← modReal_def, ← logMod_def]
    exact expStepEval_decay_bound hpos hneg m ψ g

private def modulatedExpToHardySobolevLM [LocallyCompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] {I : Set ℝ} {α : ℝ}
    (hpos : α ∈ I) (hneg : -α ∈ I) (s : ℝ) :
    ModulatedExpSchwartz G I →ₗ[ℂ]
      HardySobolevSpace (toSchwartzModulatedGroup G) μ α s where
  toFun φ := (memLp_modulatedExpEval_hardySobolev μ hpos hneg s φ).toLp (modulatedExpEval φ)
  map_add' φ ψ := by
    apply Lp.ext
    have hadd : modulatedExpEval (φ + ψ) = modulatedExpEval φ + modulatedExpEval ψ := by
      obtain ⟨F₁, ψ₁, rfl⟩ := exists_expStepInclLM_eq φ
      obtain ⟨F₂, ψ₂, rfl⟩ := exists_expStepInclLM_eq ψ
      classical
      let F := F₁ ∪ F₂
      have hF1 : F₁ ⊆ F := Finset.subset_union_left
      have hF2 : F₂ ⊆ F := Finset.subset_union_right
      have h1 : expStepInclLM I F₁ ψ₁ =
          expStepInclLM I F (expStepMonoF I hF1 ψ₁) := by
        refine ModulatedExpSchwartz.ext <| funext fun χ ↦ ?_
        rw [expStepInclLM_coeff, expStepInclLM_coeff]
        by_cases hχ : χ ∈ DualFinSubgroup G F
        · simp only [hχ, ↓reduceDIte, expStepMonoF_apply]
        · have hnot1 : χ ∉ DualFinSubgroup G F₁ := fun hm ↦ hχ (Subgroup.closure_mono hF1 hm)
          simp [hχ, hnot1]
      have h2 : expStepInclLM I F₂ ψ₂ =
          expStepInclLM I F (expStepMonoF I hF2 ψ₂) := by
        refine ModulatedExpSchwartz.ext <| funext fun χ ↦ ?_
        rw [expStepInclLM_coeff, expStepInclLM_coeff]
        by_cases hχ : χ ∈ DualFinSubgroup G F
        · simp only [hχ, ↓reduceDIte, expStepMonoF_apply]
        · have hnot2 : χ ∉ DualFinSubgroup G F₂ := fun hm ↦ hχ (Subgroup.closure_mono hF2 hm)
          simp [hχ, hnot2]
      rw [h1, h2, ← map_add]
      funext g
      simp only [Pi.add_apply]
      rw [modulatedExpEval_stepIncl, modulatedExpEval_stepIncl, modulatedExpEval_stepIncl]
      let hI : I.Nonempty := ⟨α, hpos⟩
      have hmap := congrFun (map_add (expStepEvalLM hI F)
        (expStepMonoF I hF1 ψ₁) (expStepMonoF I hF2 ψ₂)) g
      rw [Pi.add_apply, expStepEvalLM_apply hI F, expStepEvalLM_apply hI F,
        expStepEvalLM_apply hI F] at hmap
      exact hmap
    let fφ : HardySobolevSpace (toSchwartzModulatedGroup G) μ α s :=
      (memLp_modulatedExpEval_hardySobolev μ hpos hneg s φ).toLp (modulatedExpEval φ)
    let fψ : HardySobolevSpace (toSchwartzModulatedGroup G) μ α s :=
      (memLp_modulatedExpEval_hardySobolev μ hpos hneg s ψ).toLp (modulatedExpEval ψ)
    filter_upwards [(memLp_modulatedExpEval_hardySobolev μ hpos hneg s (φ + ψ)).coeFn_toLp,
      Lp.coeFn_add fφ fψ,
      (memLp_modulatedExpEval_hardySobolev μ hpos hneg s φ).coeFn_toLp,
      (memLp_modulatedExpEval_hardySobolev μ hpos hneg s ψ).coeFn_toLp] with g h1 h2 h3 h4
    change ((memLp_modulatedExpEval_hardySobolev μ hpos hneg s (φ + ψ)).toLp
        (modulatedExpEval (φ + ψ)) : G → ℂ) g =
      (fφ + fψ : HardySobolevSpace (toSchwartzModulatedGroup G) μ α s) g
    rw [h1, h2, Pi.add_apply, h3, h4, hadd, Pi.add_apply]
  map_smul' c φ := by
    apply Lp.ext
    have hsmul : modulatedExpEval (c • φ) = c • modulatedExpEval φ := by
      obtain ⟨F, ψ, rfl⟩ := exists_expStepInclLM_eq φ
      rw [← map_smul]
      funext g
      simp only [Pi.smul_apply]
      rw [modulatedExpEval_stepIncl, modulatedExpEval_stepIncl]
      let hI : I.Nonempty := ⟨α, hpos⟩
      have hmap := congrFun (map_smul (expStepEvalLM hI F) c ψ) g
      rw [Pi.smul_apply, expStepEvalLM_apply hI F, expStepEvalLM_apply hI F] at hmap
      exact hmap
    let fφ : HardySobolevSpace (toSchwartzModulatedGroup G) μ α s :=
      (memLp_modulatedExpEval_hardySobolev μ hpos hneg s φ).toLp (modulatedExpEval φ)
    filter_upwards [(memLp_modulatedExpEval_hardySobolev μ hpos hneg s (c • φ)).coeFn_toLp,
      Lp.coeFn_smul c fφ,
      (memLp_modulatedExpEval_hardySobolev μ hpos hneg s φ).coeFn_toLp] with g h1 h2 h3
    change ((memLp_modulatedExpEval_hardySobolev μ hpos hneg s (c • φ)).toLp
        (modulatedExpEval (c • φ)) : G → ℂ) g =
      (c • fφ : HardySobolevSpace (toSchwartzModulatedGroup G) μ α s) g
    rw [h1, h2, Pi.smul_apply, h3, hsmul, Pi.smul_apply]

private lemma modulatedSchwartzEval_expWeight {I : Set ℝ} (β : I)
    (φ : ModulatedExpSchwartz G I) (g : G) :
    modulatedSchwartzEval (modulatedExpWeightCLM I β φ) g =
      (Real.exp (β.1 * logMod g) : ℂ) * modulatedExpEval φ g := by
  classical
  obtain ⟨F, ψ, rfl⟩ := exists_expStepInclLM_eq φ
  have hEq : modulatedExpWeightCLM I β (expStepInclLM I F ψ) =
      schwartzStepInclLM F (expStepWeightStep I β F ψ) := by
    refine ModulatedSchwartz.ext <| funext fun χ ↦ ?_
    rw [modulatedExpWeightCLM_coeff, expStepInclLM_coeff, schwartzStepInclLM_coeff]
    by_cases hχ : χ ∈ DualFinSubgroup G F
    · simp [hχ]
    · simp only [hχ, ↓reduceDIte, ← expSchwartzWeightLM_apply, map_zero]
  rw [hEq, modulatedSchwartzEval_stepIncl, modulatedExpEval_stepIncl,
    schwartzStepEval_def, expStepEval_def, ← tsum_mul_left]
  refine tsum_congr fun χ ↦ ?_
  rw [expStepWeightStep_apply, expSchwartzWeight_apply]
  ring

omit [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] [ModulatedGroup G] in
private lemma norm_toLp_two_eq_sqrt [MeasurableSpace G] {ν : Measure G} {u : G → ℂ}
    (hu : MemLp u 2 ν) :
    (∫⁻ g, ‖u g‖ₑ ^ (2 : ℝ) ∂ν) ≠ ⊤ ∧
      ‖hu.toLp u‖ = Real.sqrt (∫⁻ g, ‖u g‖ₑ ^ (2 : ℝ) ∂ν).toReal := by
  set I := ∫⁻ g, ‖u g‖ₑ ^ (2 : ℝ) ∂ν
  have he : eLpNorm u 2 ν = I ^ (1 / (2 : ℝ)) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hu.aestronglyMeasurable,
      ENNReal.toReal_ofNat]
  have hne : I ≠ ⊤ := by
    intro htop
    have hlt := hu.eLpNorm_lt_top
    rw [he, htop, ENNReal.top_rpow_of_pos (by positivity)] at hlt
    exact lt_irrefl ⊤ hlt
  refine ⟨hne, ?_⟩
  rw [Lp.norm_toLp, he, ← ENNReal.toReal_rpow, ← Real.sqrt_eq_rpow]

private lemma norm_modulatedExpToHardySobolevLM_le [LocallyCompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] {I : Set ℝ} {α : ℝ}
    (hpos : α ∈ I) (hneg : -α ∈ I) (s : ℝ) (φ : ModulatedExpSchwartz G I) :
    ‖modulatedExpToHardySobolevLM μ hpos hneg s φ‖ ≤
      ‖modulatedSchwartzToHardySobolev μ s (modulatedExpWeightCLM I ⟨-α, hneg⟩ φ)‖ +
        ‖modulatedSchwartzToHardySobolev μ s (modulatedExpWeightCLM I ⟨α, hpos⟩ φ)‖ := by
  let M := toSchwartzModulatedGroup G
  set φneg := modulatedExpWeightCLM I ⟨-α, hneg⟩ φ
  set φpos := modulatedExpWeightCLM I ⟨α, hpos⟩ φ
  have hmem := memLp_modulatedExpEval_hardySobolev μ hpos hneg s φ
  have hmem_neg := memLp_modulatedSchwartzEval_hardySobolev μ s φneg
  have hmem_pos := memLp_modulatedSchwartzEval_hardySobolev μ s φpos
  obtain ⟨_, hnorm_eq⟩ := norm_toLp_two_eq_sqrt hmem
  obtain ⟨hne_neg, hnorm_neg⟩ := norm_toLp_two_eq_sqrt hmem_neg
  obtain ⟨hne_pos, hnorm_pos⟩ := norm_toLp_two_eq_sqrt hmem_pos
  have hwt_sq : ∀ (β : ℝ) (g : G),
      ‖(Real.exp (β * logMod g) : ℂ)‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (modReal g ^ (2 * β)) := by
    intro β g
    have hexp : Real.exp (β * logMod g) ^ 2 = modReal g ^ (2 * β) := by
      rw [← Real.exp_nat_mul, ← exp_logMod g, ← Real.exp_mul]; congr 1; norm_num; ring
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) from by norm_num, ENNReal.rpow_natCast, ← ofReal_norm,
      Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
      ← ENNReal.ofReal_pow (Real.exp_pos _).le 2, hexp]
    norm_num
  have hpt : ∀ g : G,
      ENNReal.ofReal (hardySobolevWeight M α s g) * ‖modulatedExpEval φ g‖ₑ ^ (2 : ℝ) ≤
        ENNReal.ofReal (hardySobolevWeight M 0 s g) * ‖modulatedSchwartzEval φneg g‖ₑ ^ (2 : ℝ) +
          ENNReal.ofReal (hardySobolevWeight M 0 s g) *
            ‖modulatedSchwartzEval φpos g‖ₑ ^ (2 : ℝ) := by
    intro g
    have hneg_ev : ‖modulatedSchwartzEval φneg g‖ₑ ^ (2 : ℝ) =
        ENNReal.ofReal (modReal g ^ (-2 * α)) * ‖modulatedExpEval φ g‖ₑ ^ (2 : ℝ) := by
      rw [modulatedSchwartzEval_expWeight ⟨-α, hneg⟩ φ g, eNorm_mul,
        ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), hwt_sq]
      ring_nf
    have hpos_ev : ‖modulatedSchwartzEval φpos g‖ₑ ^ (2 : ℝ) =
        ENNReal.ofReal (modReal g ^ (2 * α)) * ‖modulatedExpEval φ g‖ₑ ^ (2 : ℝ) := by
      rw [modulatedSchwartzEval_expWeight ⟨α, hpos⟩ φ g, eNorm_mul,
        ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), hwt_sq]
    have hmax : hardySobolevWeight M α s g ≤
        (modReal g ^ (-2 * α) + modReal g ^ (2 * α)) * (1 + (logMod g) ^ 2) ^ (s / 2) := by
      rw [hardySobolevWeight_def]
      dsimp only [M]
      rw [toSchwartzModulatedGroup_moduleHom, ← modReal_def, ← logMod_def]
      exact mul_le_mul_of_nonneg_right
        (max_le (le_add_of_nonneg_right (Real.rpow_pos_of_pos (modReal_pos g) _).le)
          (le_add_of_nonneg_left (Real.rpow_pos_of_pos (modReal_pos g) _).le))
        (Real.rpow_pos_of_pos (by positivity) _).le
    have hsob0 : hardySobolevWeight M 0 s g = (1 + (logMod g) ^ 2) ^ (s / 2) := by
      rw [hardySobolevWeight_def]; dsimp only [M]
      rw [toSchwartzModulatedGroup_moduleHom, ← modReal_def, ← logMod_def]; simp
    have hnn1 : 0 ≤ modReal g ^ (-2 * α) := (Real.rpow_pos_of_pos (modReal_pos g) _).le
    have hnn2 : 0 ≤ modReal g ^ (2 * α) := (Real.rpow_pos_of_pos (modReal_pos g) _).le
    have hnn3 : 0 ≤ (1 + (logMod g) ^ 2) ^ (s / 2) := (Real.rpow_pos_of_pos (by positivity) _).le
    rw [hneg_ev, hpos_ev, hsob0]
    calc
      ENNReal.ofReal (hardySobolevWeight M α s g) * ‖modulatedExpEval φ g‖ₑ ^ (2 : ℝ)
          ≤ ENNReal.ofReal ((modReal g ^ (-2 * α) + modReal g ^ (2 * α)) *
              (1 + (logMod g) ^ 2) ^ (s / 2)) * ‖modulatedExpEval φ g‖ₑ ^ (2 : ℝ) := by
            gcongr
      _ = ENNReal.ofReal ((1 + (logMod g) ^ 2) ^ (s / 2)) *
            (ENNReal.ofReal (modReal g ^ (-2 * α)) + ENNReal.ofReal (modReal g ^ (2 * α))) *
            ‖modulatedExpEval φ g‖ₑ ^ (2 : ℝ) := by
            rw [mul_comm (_ + _), ENNReal.ofReal_mul hnn3, ENNReal.ofReal_add hnn1 hnn2]
      _ = ENNReal.ofReal ((1 + (logMod g) ^ 2) ^ (s / 2)) *
            (ENNReal.ofReal (modReal g ^ (-2 * α)) * ‖modulatedExpEval φ g‖ₑ ^ (2 : ℝ)) +
          ENNReal.ofReal ((1 + (logMod g) ^ 2) ^ (s / 2)) *
            (ENNReal.ofReal (modReal g ^ (2 * α)) * ‖modulatedExpEval φ g‖ₑ ^ (2 : ℝ)) := by
            ring
  have hwα : Measurable fun g : G ↦ ENNReal.ofReal (hardySobolevWeight M α s g) :=
    (measurable_hardySobolevWeight M α s).ennreal_ofReal
  have hw0 : Measurable fun g : G ↦ ENNReal.ofReal (hardySobolevWeight M 0 s g) :=
    (measurable_hardySobolevWeight M 0 s).ennreal_ofReal
  have hf : Measurable fun g : G ↦ ‖modulatedExpEval φ g‖ₑ ^ (2 : ℝ) :=
    ((continuous_modulatedExpEval ⟨α, hpos⟩ φ).eNorm.measurable).pow_const (2 : ℝ)
  have hf_neg : Measurable fun g : G ↦ ‖modulatedSchwartzEval φneg g‖ₑ ^ (2 : ℝ) :=
    ((continuous_modulatedSchwartzEval φneg).eNorm.measurable).pow_const (2 : ℝ)
  have hf_pos : Measurable fun g : G ↦ ‖modulatedSchwartzEval φpos g‖ₑ ^ (2 : ℝ) :=
    ((continuous_modulatedSchwartzEval φpos).eNorm.measurable).pow_const (2 : ℝ)
  have hlint :
      (∫⁻ g, ‖modulatedExpEval φ g‖ₑ ^ (2 : ℝ) ∂hardySobolevMeasure M μ α s) ≤
        (∫⁻ g, ‖modulatedSchwartzEval φneg g‖ₑ ^ (2 : ℝ) ∂hardySobolevMeasure M μ 0 s) +
          (∫⁻ g, ‖modulatedSchwartzEval φpos g‖ₑ ^ (2 : ℝ) ∂hardySobolevMeasure M μ 0 s) := by
    rw [hardySobolevMeasure_def, lintegral_withDensity_eq_lintegral_mul μ hwα hf,
      hardySobolevMeasure_def, lintegral_withDensity_eq_lintegral_mul μ hw0 hf_neg,
      lintegral_withDensity_eq_lintegral_mul μ hw0 hf_pos,
      ← lintegral_add_left (hw0.mul hf_neg)]
    exact lintegral_mono hpt
  have hreal :
      (∫⁻ g, ‖modulatedExpEval φ g‖ₑ ^ (2 : ℝ) ∂hardySobolevMeasure M μ α s).toReal ≤
        (∫⁻ g, ‖modulatedSchwartzEval φneg g‖ₑ ^ (2 : ℝ) ∂hardySobolevMeasure M μ 0 s).toReal +
          (∫⁻ g, ‖modulatedSchwartzEval φpos g‖ₑ ^ (2 : ℝ)
            ∂hardySobolevMeasure M μ 0 s).toReal := by
    rw [← ENNReal.toReal_add hne_neg hne_pos]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hne_neg, hne_pos⟩) hlint
  change ‖hmem.toLp (modulatedExpEval φ)‖ ≤
    ‖modulatedSchwartzToHardySobolev μ s φneg‖ + ‖modulatedSchwartzToHardySobolev μ s φpos‖
  have hT_neg : ‖modulatedSchwartzToHardySobolev μ s φneg‖ = Real.sqrt
      (∫⁻ g, ‖modulatedSchwartzEval φneg g‖ₑ ^ (2 : ℝ) ∂hardySobolevMeasure M μ 0 s).toReal := by
    rw [modulatedSchwartzToHardySobolev, liftModulatedSchwartz_apply]; exact hnorm_neg
  have hT_pos : ‖modulatedSchwartzToHardySobolev μ s φpos‖ = Real.sqrt
      (∫⁻ g, ‖modulatedSchwartzEval φpos g‖ₑ ^ (2 : ℝ) ∂hardySobolevMeasure M μ 0 s).toReal := by
    rw [modulatedSchwartzToHardySobolev, liftModulatedSchwartz_apply]; exact hnorm_pos
  rw [hnorm_eq, hT_neg, hT_pos]
  refine (Real.sqrt_le_sqrt hreal).trans ?_
  rw [Real.sqrt_le_iff]; refine ⟨by positivity, ?_⟩
  rw [add_sq, Real.sq_sqrt ENNReal.toReal_nonneg, Real.sq_sqrt ENNReal.toReal_nonneg]
  linarith [mul_nonneg
    (Real.sqrt_nonneg
      (∫⁻ g, ‖modulatedSchwartzEval φneg g‖ₑ ^ (2 : ℝ) ∂hardySobolevMeasure M μ 0 s).toReal)
    (Real.sqrt_nonneg
      (∫⁻ g, ‖modulatedSchwartzEval φpos g‖ₑ ^ (2 : ℝ) ∂hardySobolevMeasure M μ 0 s).toReal)]

/-- Continuous linear embedding
`ModulatedExpSchwartz G I →L[ℂ] HardySobolevSpace (toSchwartzModulatedGroup G) μ α s` whenever
`α ∈ I` and `-α ∈ I`, continuous with respect to the defining projective-limit topology `τ_proj`
on `ModulatedExpSchwartz G I`. -/
def modulatedExpToHardySobolev [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure] {I : Set ℝ} {α : ℝ}
    (hpos : α ∈ I) (hneg : -α ∈ I) (s : ℝ) :
    ModulatedExpSchwartz G I →L[ℂ] HardySobolevSpace (toSchwartzModulatedGroup G) μ α s where
  toLinearMap := modulatedExpToHardySobolevLM μ hpos hneg s
  cont := by
    let T₁ : ModulatedExpSchwartz G I →L[ℂ]
        HardySobolevSpace (toSchwartzModulatedGroup G) μ 0 s :=
      (modulatedSchwartzToHardySobolev μ s).comp (modulatedExpWeightCLM I ⟨-α, hneg⟩)
    let T₂ : ModulatedExpSchwartz G I →L[ℂ]
        HardySobolevSpace (toSchwartzModulatedGroup G) μ 0 s :=
      (modulatedSchwartzToHardySobolev μ s).comp (modulatedExpWeightCLM I ⟨α, hpos⟩)
    refine continuous_of_tendsto_nhds_zero
      (modulatedExpToHardySobolevLM μ hpos hneg s).toAddMonoidHom ?_
    rw [Metric.tendsto_nhds]
    intro ε hε
    have h1 : ∀ᶠ φ in 𝓝 (0 : ModulatedExpSchwartz G I), ‖T₁ φ‖ < ε / 2 := by
      have ht : Tendsto T₁ (𝓝 (0 : ModulatedExpSchwartz G I)) (𝓝 0) := by
        simpa only [map_zero] using (T₁.continuous.continuousAt (x := 0)).tendsto
      exact (Metric.tendsto_nhds.mp ht (ε / 2) (half_pos hε)).mono fun φ hφ ↦ by
        simpa only [dist_zero_right] using hφ
    have h2 : ∀ᶠ φ in 𝓝 (0 : ModulatedExpSchwartz G I), ‖T₂ φ‖ < ε / 2 := by
      have ht : Tendsto T₂ (𝓝 (0 : ModulatedExpSchwartz G I)) (𝓝 0) := by
        simpa only [map_zero] using (T₂.continuous.continuousAt (x := 0)).tendsto
      exact (Metric.tendsto_nhds.mp ht (ε / 2) (half_pos hε)).mono fun φ hφ ↦ by
        simpa only [dist_zero_right] using hφ
    filter_upwards [h1, h2] with φ hφ1 hφ2
    dsimp only [T₁, T₂, ContinuousLinearMap.comp_apply] at hφ1 hφ2
    rw [dist_zero_right]
    exact (norm_modulatedExpToHardySobolevLM_le μ hpos hneg s φ).trans_lt (by linarith)

/-- Almost-everywhere representative characterization of `modulatedExpToHardySobolev`. -/
theorem coeFn_modulatedExpToHardySobolev [LocallyCompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] {I : Set ℝ} {α : ℝ}
    (hpos : α ∈ I) (hneg : -α ∈ I) (s : ℝ) (φ : ModulatedExpSchwartz G I) :
    (modulatedExpToHardySobolev μ hpos hneg s φ : G → ℂ) =ᵐ[
        hardySobolevMeasure (toSchwartzModulatedGroup G) μ α s]
      modulatedExpEval φ :=
  (memLp_modulatedExpEval_hardySobolev μ hpos hneg s φ).coeFn_toLp

/-- `modulatedExpToHardySobolev μ hpos hneg s` is injective for every Haar measure `μ` and
`s : ℝ`. -/
theorem modulatedExpToHardySobolev_injective [LocallyCompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] {I : Set ℝ} {α : ℝ}
    (hpos : α ∈ I) (hneg : -α ∈ I) (s : ℝ) :
    Function.Injective (modulatedExpToHardySobolev (G := G) μ hpos hneg s) := by
  rw [injective_iff_map_eq_zero]
  intro φ hφ
  let M := toSchwartzModulatedGroup G
  have hae_meas : modulatedExpEval φ =ᵐ[hardySobolevMeasure M μ α s] 0 := by
    filter_upwards [(coeFn_modulatedExpToHardySobolev μ hpos hneg s φ).symm,
      show ((modulatedExpToHardySobolev μ hpos hneg s φ : G → ℂ) =ᵐ[hardySobolevMeasure M μ α s] 0)
        from by rw [hφ]; exact Lp.coeFn_zero _ _ _] with g hg1 hg2
    exact hg1.trans hg2
  rw [hardySobolevMeasure_def] at hae_meas
  have hae_haar : modulatedExpEval φ =ᵐ[μ] 0 := by
    have hw : Measurable fun g : G ↦ ENNReal.ofReal (hardySobolevWeight M α s g) :=
      (measurable_hardySobolevWeight M α s).ennreal_ofReal
    have hiff := (ae_withDensity_iff hw (p := fun g : G ↦ modulatedExpEval φ g = 0)).1
      hae_meas
    filter_upwards [hiff] with g hg
    exact hg (ENNReal.ofReal_pos.mpr (hardySobolevWeight_pos M α s g)).ne'
  have hfun : modulatedExpEval φ = modulatedExpEval (0 : ModulatedExpSchwartz G I) := by
    have h0 : modulatedExpEval φ = 0 :=
      (continuous_modulatedExpEval ⟨α, hpos⟩ φ).ae_eq_iff_eq μ continuous_zero |>.1 hae_haar
    have hz : modulatedExpEval (0 : ModulatedExpSchwartz G I) = 0 := funext fun g ↦ by
      rw [modulatedExpEval_def]; simp
    exact h0.trans hz.symm
  exact modulatedExpEval_injective ⟨α, hpos⟩ hfun

end HardySobolevEmbedding

end PaperLib.ModulatedBruhat
