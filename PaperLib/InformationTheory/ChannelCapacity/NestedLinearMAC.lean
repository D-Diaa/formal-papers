module

public import PaperLib.InformationTheory.ChannelCapacity.MultipleAccess
public import PaperLib.InformationTheory.Entropy.MixedConditional
public import Mathlib.Algebra.Field.Defs

import TauCeti.InformationTheory.KullbackLeibler.Finite

/-!
# Nested Linear Code Compute--Forward Multiple-Access Rate Regions

This module formalizes the rate regions (`cfmaRatePointA`, `cfmaRatePointB`,
`cfmaNestedLinearRegion`) for compute--forward multiple access (CFMA) with nested linear codes over
a finite field `F`, proves containment inside `macSingleLetterRegion` under independent discrete
inputs, characterizes exact dominant-face attainment and strict corner separation, establishes
impossibility of the naive marginal-entropy strict inequality
`H(X_k | Y) < H(S | Y) ≤ (1/2) H(X₁, X₂ | Y)`, and proves joint-law invariance of the CFMA corner
points.

## Main declarations

- `PaperLib.InformationTheory.cfmaRatePointA`, `PaperLib.InformationTheory.cfmaRatePointB`,
  `PaperLib.InformationTheory.cfmaNestedLinearRegion`: nested linear code CFMA corner points and
  rate region.
- `PaperLib.InformationTheory.cfmaRatePointA_mem_macSingleLetterRegion`,
  `PaperLib.InformationTheory.cfmaRatePointB_mem_macSingleLetterRegion`,
  `PaperLib.InformationTheory.cfmaNestedLinearRegion_subset_macSingleLetterRegion`: inclusion in
  the single-letter MAC region.
- `PaperLib.InformationTheory.isOnMACDominantFace_cfmaRatePointA_iff`,
  `PaperLib.InformationTheory.isOnMACDominantFace_cfmaRatePointB_iff`,
  `PaperLib.InformationTheory.cfmaRatePointA_isOnMACDominantFace_ne_cornerA_iff`,
  `PaperLib.InformationTheory.cfmaRatePointB_isOnMACDominantFace_ne_cornerB_iff`: exact
  dominant-face and corner-separation characterizations.
- `PaperLib.InformationTheory.not_condEntropyGivenRV_lt_and_le_half_left`,
  `PaperLib.InformationTheory.not_condEntropyGivenRV_lt_and_le_half_right`: unconditional
  impossibility of the marginal-entropy strict half-joint-entropy inequality.
- `PaperLib.InformationTheory.cfmaRatePointA_eq_of_map_eq`,
  `PaperLib.InformationTheory.cfmaRatePointB_eq_of_map_eq`: joint-law invariance of the CFMA
  corner points.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Set _root_.InformationTheory

namespace PaperLib.InformationTheory

private lemma log_two_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)

private lemma nonempty_of_isProbabilityMeasure {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] : Nonempty Ω := by
  by_contra h
  rw [not_nonempty_iff] at h
  have h0 : P Set.univ = 0 := by simp [Set.univ_eq_empty_iff.mpr h]
  exact zero_ne_one (h0.symm.trans measure_univ)

/-! ### Nested linear code CFMA rate points and region -/

section CFMARegions

variable {Ω α₁ α₂ β γ : Type*} [MeasurableSpace Ω]

/-- CFMA corner point `A'` (in bits), obtained by decoding `S` first and then `(X₁, X₂)` given
`S`. -/
@[expose] def cfmaRatePointA [Fintype α₁] [MeasurableSpace α₁] [Fintype α₂] [MeasurableSpace α₂]
    [Fintype γ] [MeasurableSpace γ] [MeasurableSpace β]
    (X₁ : Ω → α₁) (X₂ : Ω → α₂) (Y : Ω → β) (S : Ω → γ) (P : Measure Ω) : ℝ × ℝ :=
  (shannonEntropyRVReal X₁ P / Real.log 2 -
    max (condEntropyGivenRV S Y P) (condEntropyGivenRV (fun ω ↦ (X₁ ω, X₂ ω))
      (fun ω ↦ (Y ω, S ω)) P),
   shannonEntropyRVReal X₂ P / Real.log 2 - condEntropyGivenRV S Y P)

/-- Definitional unfolding of `cfmaRatePointA`. -/
lemma cfmaRatePointA_def [Fintype α₁] [MeasurableSpace α₁] [Fintype α₂] [MeasurableSpace α₂]
    [Fintype γ] [MeasurableSpace γ] [MeasurableSpace β]
    (X₁ : Ω → α₁) (X₂ : Ω → α₂) (Y : Ω → β) (S : Ω → γ) (P : Measure Ω) :
    cfmaRatePointA X₁ X₂ Y S P =
      (shannonEntropyRVReal X₁ P / Real.log 2 -
        max (condEntropyGivenRV S Y P) (condEntropyGivenRV (fun ω ↦ (X₁ ω, X₂ ω))
          (fun ω ↦ (Y ω, S ω)) P),
       shannonEntropyRVReal X₂ P / Real.log 2 - condEntropyGivenRV S Y P) := rfl

/-- First coordinate of `cfmaRatePointA`. -/
@[simp, grind =]
theorem cfmaRatePointA_fst [Fintype α₁] [MeasurableSpace α₁] [Fintype α₂] [MeasurableSpace α₂]
    [Fintype γ] [MeasurableSpace γ] [MeasurableSpace β]
    (X₁ : Ω → α₁) (X₂ : Ω → α₂) (Y : Ω → β) (S : Ω → γ) (P : Measure Ω) :
    (cfmaRatePointA X₁ X₂ Y S P).1 =
      shannonEntropyRVReal X₁ P / Real.log 2 -
        max (condEntropyGivenRV S Y P) (condEntropyGivenRV (fun ω ↦ (X₁ ω, X₂ ω))
          (fun ω ↦ (Y ω, S ω)) P) := rfl

/-- Second coordinate of `cfmaRatePointA`. -/
@[simp, grind =]
theorem cfmaRatePointA_snd [Fintype α₁] [MeasurableSpace α₁] [Fintype α₂] [MeasurableSpace α₂]
    [Fintype γ] [MeasurableSpace γ] [MeasurableSpace β]
    (X₁ : Ω → α₁) (X₂ : Ω → α₂) (Y : Ω → β) (S : Ω → γ) (P : Measure Ω) :
    (cfmaRatePointA X₁ X₂ Y S P).2 =
      shannonEntropyRVReal X₂ P / Real.log 2 - condEntropyGivenRV S Y P := rfl

/-- CFMA corner point `B'` (in bits), symmetric counterpart of `A'`. -/
@[expose] def cfmaRatePointB [Fintype α₁] [MeasurableSpace α₁] [Fintype α₂] [MeasurableSpace α₂]
    [Fintype γ] [MeasurableSpace γ] [MeasurableSpace β]
    (X₁ : Ω → α₁) (X₂ : Ω → α₂) (Y : Ω → β) (S : Ω → γ) (P : Measure Ω) : ℝ × ℝ :=
  (shannonEntropyRVReal X₁ P / Real.log 2 - condEntropyGivenRV S Y P,
   shannonEntropyRVReal X₂ P / Real.log 2 -
    max (condEntropyGivenRV S Y P) (condEntropyGivenRV (fun ω ↦ (X₁ ω, X₂ ω))
      (fun ω ↦ (Y ω, S ω)) P))

/-- Definitional unfolding of `cfmaRatePointB`. -/
lemma cfmaRatePointB_def [Fintype α₁] [MeasurableSpace α₁] [Fintype α₂] [MeasurableSpace α₂]
    [Fintype γ] [MeasurableSpace γ] [MeasurableSpace β]
    (X₁ : Ω → α₁) (X₂ : Ω → α₂) (Y : Ω → β) (S : Ω → γ) (P : Measure Ω) :
    cfmaRatePointB X₁ X₂ Y S P =
      (shannonEntropyRVReal X₁ P / Real.log 2 - condEntropyGivenRV S Y P,
       shannonEntropyRVReal X₂ P / Real.log 2 -
        max (condEntropyGivenRV S Y P) (condEntropyGivenRV (fun ω ↦ (X₁ ω, X₂ ω))
          (fun ω ↦ (Y ω, S ω)) P)) := rfl

/-- First coordinate of `cfmaRatePointB`. -/
@[simp, grind =]
theorem cfmaRatePointB_fst [Fintype α₁] [MeasurableSpace α₁] [Fintype α₂] [MeasurableSpace α₂]
    [Fintype γ] [MeasurableSpace γ] [MeasurableSpace β]
    (X₁ : Ω → α₁) (X₂ : Ω → α₂) (Y : Ω → β) (S : Ω → γ) (P : Measure Ω) :
    (cfmaRatePointB X₁ X₂ Y S P).1 =
      shannonEntropyRVReal X₁ P / Real.log 2 - condEntropyGivenRV S Y P := rfl

/-- Second coordinate of `cfmaRatePointB`. -/
@[simp, grind =]
theorem cfmaRatePointB_snd [Fintype α₁] [MeasurableSpace α₁] [Fintype α₂] [MeasurableSpace α₂]
    [Fintype γ] [MeasurableSpace γ] [MeasurableSpace β]
    (X₁ : Ω → α₁) (X₂ : Ω → α₂) (Y : Ω → β) (S : Ω → γ) (P : Measure Ω) :
    (cfmaRatePointB X₁ X₂ Y S P).2 =
      shannonEntropyRVReal X₂ P / Real.log 2 -
        max (condEntropyGivenRV S Y P) (condEntropyGivenRV (fun ω ↦ (X₁ ω, X₂ ω))
          (fun ω ↦ (Y ω, S ω)) P) := rfl

/-- Rate region (in bits) achievable by nested linear codes and CFMA decoding for finite field
`F`, bijections `φ₁ : α₁ ≃ F`, `φ₂ : α₂ ≃ F`, and coefficient pair `(a₁, a₂) : F × F` with
`S = a₁ • φ₁(X₁) + a₂ • φ₂(X₂)`. Branch `A'` requires `a₂ ≠ 0` and branch `B'` requires
`a₁ ≠ 0` so that the second user's message can be linearly reconstructed from `(S, X₁)` or
`(S, X₂)`. -/
@[expose] def cfmaNestedLinearRegion {F : Type*} [Field F] [Fintype F]
    [Fintype α₁] [MeasurableSpace α₁] [Fintype α₂] [MeasurableSpace α₂] [MeasurableSpace β]
    [MeasurableSpace F]
    (φ₁ : α₁ ≃ F) (φ₂ : α₂ ≃ F) (a₁ a₂ : F)
    (X₁ : Ω → α₁) (X₂ : Ω → α₂) (Y : Ω → β) (P : Measure Ω) : Set (ℝ × ℝ) :=
  let S : Ω → F := fun ω ↦ a₁ * φ₁ (X₁ ω) + a₂ * φ₂ (X₂ ω)
  {R | (a₂ ≠ 0 ∧ R.1 ≤ (cfmaRatePointA X₁ X₂ Y S P).1 ∧
          R.2 ≤ (cfmaRatePointA X₁ X₂ Y S P).2) ∨
       (a₁ ≠ 0 ∧ R.1 ≤ (cfmaRatePointB X₁ X₂ Y S P).1 ∧
          R.2 ≤ (cfmaRatePointB X₁ X₂ Y S P).2)}

/-- Membership characterization for `cfmaNestedLinearRegion`. -/
@[grind =]
theorem mem_cfmaNestedLinearRegion_iff {F : Type*} [Field F] [Fintype F]
    [Fintype α₁] [MeasurableSpace α₁] [Fintype α₂] [MeasurableSpace α₂] [MeasurableSpace β]
    [MeasurableSpace F]
    {φ₁ : α₁ ≃ F} {φ₂ : α₂ ≃ F} {a₁ a₂ : F}
    {X₁ : Ω → α₁} {X₂ : Ω → α₂} {Y : Ω → β} {P : Measure Ω} {R : ℝ × ℝ} :
    R ∈ cfmaNestedLinearRegion φ₁ φ₂ a₁ a₂ X₁ X₂ Y P ↔
      let S : Ω → F := fun ω ↦ a₁ * φ₁ (X₁ ω) + a₂ * φ₂ (X₂ ω)
      (a₂ ≠ 0 ∧ R.1 ≤ (cfmaRatePointA X₁ X₂ Y S P).1 ∧
          R.2 ≤ (cfmaRatePointA X₁ X₂ Y S P).2) ∨
      (a₁ ≠ 0 ∧ R.1 ≤ (cfmaRatePointB X₁ X₂ Y S P).1 ∧
          R.2 ≤ (cfmaRatePointB X₁ X₂ Y S P).2) := Iff.rfl

private lemma condEntropyGivenRV_of_linear [Fintype α₁] [MeasurableSpace α₁]
    [MeasurableSingletonClass α₁] [Fintype α₂] [MeasurableSpace α₂] [MeasurableSingletonClass α₂]
    [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β]
    {F : Type*} [Field F] [Fintype F] [MeasurableSpace F] [MeasurableSingletonClass F]
    (φ₁ : α₁ ≃ F) (φ₂ : α₂ ≃ F) (a₁ a₂ : F)
    {X₁ : Ω → α₁} {X₂ : Ω → α₂} {Y : Ω → β} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX₁ : AEMeasurable X₁ P) (hX₂ : AEMeasurable X₂ P) (hY : AEMeasurable Y P) :
    let S : Ω → F := fun ω ↦ a₁ * φ₁ (X₁ ω) + a₂ * φ₂ (X₂ ω)
    (a₂ ≠ 0 → condEntropyGivenRV X₂ (fun ω ↦ (Y ω, X₁ ω)) P ≤ condEntropyGivenRV S Y P) ∧
    (a₁ ≠ 0 → condEntropyGivenRV X₁ (fun ω ↦ (Y ω, X₂ ω)) P ≤ condEntropyGivenRV S Y P) := by
  obtain ⟨ω₀⟩ := nonempty_of_isProbabilityMeasure P
  have _ : Nonempty α₁ := ⟨X₁ ω₀⟩
  have _ : Nonempty α₂ := ⟨X₂ ω₀⟩
  have _ : Nonempty F := ⟨0⟩
  dsimp only
  set S : Ω → F := fun ω ↦ a₁ * φ₁ (X₁ ω) + a₂ * φ₂ (X₂ ω)
  have hS : AEMeasurable S P :=
    (Measurable.of_discrete (f := fun p : α₁ × α₂ ↦ a₁ * φ₁ p.1 + a₂ * φ₂ p.2)).comp_aemeasurable
      (hX₁.prodMk hX₂)
  constructor
  · intro ha₂
    let e₂ : (F × α₁) ≃ᵐ (α₁ × α₂) :=
      { toEquiv :=
          { toFun := fun p ↦ (p.2, φ₂.symm (a₂⁻¹ * (p.1 - a₁ * φ₁ p.2)))
            invFun := fun q ↦ (a₁ * φ₁ q.1 + a₂ * φ₂ q.2, q.1)
            left_inv := fun ⟨s, x₁⟩ ↦ by ext1 <;> [simp [mul_inv_cancel_left₀ ha₂]; rfl]
            right_inv := fun ⟨x₁, x₂⟩ ↦ by ext1 <;> [rfl; simp [inv_mul_cancel_left₀ ha₂]] }
        measurable_toFun := Measurable.of_discrete
        measurable_invFun := Measurable.of_discrete }
    have h12 :
        condEntropyGivenRVNats (fun ω ↦ (X₁ ω, X₂ ω)) Y P =
          condEntropyGivenRVNats S Y P + condEntropyGivenRVNats X₁ (fun ω ↦ (Y ω, S ω)) P := by
      have he : (fun ω ↦ (X₁ ω, X₂ ω)) = e₂ ∘ (fun ω ↦ (S ω, X₁ ω)) := by
        funext ω
        exact Prod.ext rfl (by simp [e₂, S, inv_mul_cancel_left₀ ha₂])
      rw [he, condEntropyGivenRVNats_comp_equiv_left e₂ (hS.prodMk hX₁) hY]
      exact condEntropyGivenRVNats_prod_eq_add hS hX₁ hY
    have h21 :
        condEntropyGivenRVNats (fun ω ↦ (X₁ ω, X₂ ω)) Y P =
          condEntropyGivenRVNats X₁ Y P + condEntropyGivenRVNats X₂ (fun ω ↦ (Y ω, X₁ ω)) P :=
      condEntropyGivenRVNats_prod_eq_add hX₁ hX₂ hY
    have hsub := condEntropyGivenRVNats_le_comp_right hX₁ hY hS
    rw [condEntropyGivenRV_def, condEntropyGivenRV_def]
    exact div_le_div_of_nonneg_right (by linarith) log_two_pos.le
  · intro ha₁
    let e₁ : (F × α₂) ≃ᵐ (α₁ × α₂) :=
      { toEquiv :=
          { toFun := fun p ↦ (φ₁.symm (a₁⁻¹ * (p.1 - a₂ * φ₂ p.2)), p.2)
            invFun := fun q ↦ (a₁ * φ₁ q.1 + a₂ * φ₂ q.2, q.2)
            left_inv := fun ⟨s, x₂⟩ ↦ by ext1 <;> [simp [mul_inv_cancel_left₀ ha₁]; rfl]
            right_inv := fun ⟨x₁, x₂⟩ ↦ by ext1 <;> [simp [inv_mul_cancel_left₀ ha₁]; rfl] }
        measurable_toFun := Measurable.of_discrete
        measurable_invFun := Measurable.of_discrete }
    have h12 :
        condEntropyGivenRVNats (fun ω ↦ (X₁ ω, X₂ ω)) Y P =
          condEntropyGivenRVNats S Y P + condEntropyGivenRVNats X₂ (fun ω ↦ (Y ω, S ω)) P := by
      have he : (fun ω ↦ (X₁ ω, X₂ ω)) = e₁ ∘ (fun ω ↦ (S ω, X₂ ω)) := by
        funext ω
        exact Prod.ext (by simp [e₁, S, inv_mul_cancel_left₀ ha₁]) rfl
      rw [he, condEntropyGivenRVNats_comp_equiv_left e₁ (hS.prodMk hX₂) hY]
      exact condEntropyGivenRVNats_prod_eq_add hS hX₂ hY
    have h21 :
        condEntropyGivenRVNats (fun ω ↦ (X₁ ω, X₂ ω)) Y P =
          condEntropyGivenRVNats X₂ Y P + condEntropyGivenRVNats X₁ (fun ω ↦ (Y ω, X₂ ω)) P := by
      have hcomp_swap :
          (⇑(MeasurableEquiv.prodComm : α₂ × α₁ ≃ᵐ α₁ × α₂) ∘ fun ω ↦ (X₂ ω, X₁ ω)) =
            fun ω ↦ (X₁ ω, X₂ ω) := by
        funext ω; rfl
      rw [← hcomp_swap,
        condEntropyGivenRVNats_comp_equiv_left MeasurableEquiv.prodComm (hX₂.prodMk hX₁) hY]
      exact condEntropyGivenRVNats_prod_eq_add hX₂ hX₁ hY
    have hsub := condEntropyGivenRVNats_le_comp_right hX₂ hY hS
    rw [condEntropyGivenRV_def, condEntropyGivenRV_def]
    exact div_le_div_of_nonneg_right (by linarith) log_two_pos.le

private lemma condMutualInfo_eq_sub_condEntropy_of_indep [Fintype α₁] [MeasurableSpace α₁]
    [MeasurableSingletonClass α₁] [Nonempty α₁] [MeasurableSpace α₂]
    [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β]
    {X₁ : Ω → α₁} {X₂ : Ω → α₂} {Y : Ω → β} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX₁ : AEMeasurable X₁ P) (hX₂ : AEMeasurable X₂ P)
    (hY : AEMeasurable Y P) (hind : X₁ ⟂ᵢ[P] X₂) :
    (condMutualInfoRV X₁ Y X₂ P).toReal / Real.log 2 =
      shannonEntropyRVReal X₁ P / Real.log 2 - condEntropyGivenRV X₁ (fun ω ↦ (Y ω, X₂ ω)) P := by
  have h0 : mutualInfoRV X₁ X₂ P = 0 := (mutualInfoRV_eq_zero_iff_indepFun hX₁ hX₂).2 hind
  have hchain := mutualInfoRV_prod_right_eq_add hX₁ hY hX₂
  rw [h0, zero_add] at hchain
  rw [condEntropyGivenRV_def, condEntropyGivenRVNats_def, ← hchain]
  ring

private lemma mutualInfo_prod_eq_sub_condEntropy_of_indep [Fintype α₁] [MeasurableSpace α₁]
    [MeasurableSingletonClass α₁] [Fintype α₂] [MeasurableSpace α₂] [MeasurableSingletonClass α₂]
    [MeasurableSpace β]
    {X₁ : Ω → α₁} {X₂ : Ω → α₂} (Y : Ω → β) {P : Measure Ω} [IsProbabilityMeasure P]
    (hX₁ : AEMeasurable X₁ P) (hX₂ : AEMeasurable X₂ P) (hind : X₁ ⟂ᵢ[P] X₂) :
    (mutualInfoRV (fun ω ↦ (X₁ ω, X₂ ω)) Y P).toReal / Real.log 2 =
      shannonEntropyRVReal X₁ P / Real.log 2 + shannonEntropyRVReal X₂ P / Real.log 2 -
        condEntropyGivenRV (fun ω ↦ (X₁ ω, X₂ ω)) Y P := by
  rw [condEntropyGivenRV_def, condEntropyGivenRVNats_def,
    shannonEntropyRVReal_prod_eq_left hX₁ hX₂,
    (condEntropyRVReal_eq_shannonEntropyRVReal_iff hX₂ hX₁).2 hind.symm]
  ring

/-- Every point `cfmaRatePointA` (with `a₂ ≠ 0` and `S = a₁ φ₁(X₁) + a₂ φ₂(X₂)`) lies in
`macSingleLetterRegion` when `X₁` and `X₂` are independent. -/
theorem cfmaRatePointA_mem_macSingleLetterRegion [Fintype α₁] [MeasurableSpace α₁]
    [MeasurableSingletonClass α₁] [Nonempty α₁] [Fintype α₂] [MeasurableSpace α₂]
    [MeasurableSingletonClass α₂] [Nonempty α₂] [MeasurableSpace β] [StandardBorelSpace β]
    [Nonempty β] {F : Type*} [Field F] [Fintype F] [MeasurableSpace F]
    [MeasurableSingletonClass F] (φ₁ : α₁ ≃ F) (φ₂ : α₂ ≃ F) (a₁ : F) {a₂ : F} (ha₂ : a₂ ≠ 0)
    {X₁ : Ω → α₁} {X₂ : Ω → α₂} {Y : Ω → β} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX₁ : AEMeasurable X₁ P) (hX₂ : AEMeasurable X₂ P) (hY : AEMeasurable Y P)
    (hind : X₁ ⟂ᵢ[P] X₂) :
    let S : Ω → F := fun ω ↦ a₁ * φ₁ (X₁ ω) + a₂ * φ₂ (X₂ ω)
    cfmaRatePointA X₁ X₂ Y S P ∈ macSingleLetterRegion X₁ X₂ Y P := by
  have _ : Nonempty F := ⟨0⟩
  dsimp only
  set S : Ω → F := fun ω ↦ a₁ * φ₁ (X₁ ω) + a₂ * φ₂ (X₂ ω)
  have hS : AEMeasurable S P :=
    (Measurable.of_discrete (f := fun p : α₁ × α₂ ↦ a₁ * φ₁ p.1 + a₂ * φ₂ p.2)).comp_aemeasurable
      (hX₁.prodMk hX₂)
  have hbound := (condEntropyGivenRV_of_linear φ₁ φ₂ a₁ a₂ hX₁ hX₂ hY).1 ha₂
  have hc1 := condMutualInfo_eq_sub_condEntropy_of_indep hX₁ hX₂ hY hind
  have hc2 := condMutualInfo_eq_sub_condEntropy_of_indep hX₂ hX₁ hY hind.symm
  have h12 := mutualInfo_prod_eq_sub_condEntropy_of_indep Y hX₁ hX₂ hind
  have hchainS := condEntropyGivenRV_prod_eq_sub
    (fun p : α₁ × α₂ ↦ a₁ * φ₁ p.1 + a₂ * φ₂ p.2) hX₁ hX₂ hY
  have h1_le_max :
      condEntropyGivenRV X₁ (fun ω ↦ (Y ω, X₂ ω)) P ≤
        max (condEntropyGivenRV S Y P)
          (condEntropyGivenRV (fun ω ↦ (X₁ ω, X₂ ω)) (fun ω ↦ (Y ω, S ω)) P) := by
    by_cases ha₁ : a₁ = 0
    · refine le_trans ?_ (le_max_right _ _)
      let g : F ≃ᵐ α₂ :=
        { toEquiv :=
            { toFun := fun f ↦ φ₂.symm (a₂⁻¹ * f)
              invFun := fun x₂ ↦ a₂ * φ₂ x₂
              left_inv := fun f ↦ by simp [mul_inv_cancel_left₀ ha₂]
              right_inv := fun x₂ ↦ by simp [inv_mul_cancel_left₀ ha₂] }
          measurable_toFun := Measurable.of_discrete
          measurable_invFun := Measurable.of_discrete }
      have hS_eq :
          condEntropyGivenRV (fun ω ↦ (X₁ ω, X₂ ω)) (fun ω ↦ (Y ω, S ω)) P =
            condEntropyGivenRV (fun ω ↦ (X₁ ω, X₂ ω)) (fun ω ↦ (Y ω, X₂ ω)) P := by
        have hcomp :
            (fun ω ↦ (Y ω, X₂ ω)) =
              ((MeasurableEquiv.refl β).prodCongr g) ∘ (fun ω ↦ (Y ω, S ω)) := by
          funext ω
          refine Prod.ext rfl ?_
          change X₂ ω = φ₂.symm (a₂⁻¹ * S ω)
          simp [S, ha₁, inv_mul_cancel_left₀ ha₂]
        rw [hcomp]
        exact (condEntropyGivenRV_comp_equiv_right ((MeasurableEquiv.refl β).prodCongr g)
          (hX₁.prodMk hX₂) (hY.prodMk hS)).symm
      rw [hS_eq]
      exact condEntropyGivenRV_le_prod_left hX₁ hX₂ (hY.prodMk hX₂)
    · exact le_trans ((condEntropyGivenRV_of_linear φ₁ φ₂ a₁ a₂ hX₁ hX₂ hY).2 ha₁)
        (le_max_left _ _)
  dsimp only at hchainS
  rw [mem_macSingleLetterRegion_iff, cfmaRatePointA_fst, cfmaRatePointA_snd, hc1, hc2, h12]
  refine ⟨sub_le_sub_left h1_le_max _, sub_le_sub_left hbound _, ?_⟩
  have hmax_le : condEntropyGivenRV (fun ω ↦ (X₁ ω, X₂ ω)) (fun ω ↦ (Y ω, S ω)) P ≤
      max (condEntropyGivenRV S Y P)
        (condEntropyGivenRV (fun ω ↦ (X₁ ω, X₂ ω)) (fun ω ↦ (Y ω, S ω)) P) :=
    le_max_right _ _
  linarith [hchainS, hmax_le]

/-- Symmetric counterpart of `cfmaRatePointA_mem_macSingleLetterRegion`: every point
`cfmaRatePointB` (with `a₁ ≠ 0`) lies in `macSingleLetterRegion` when `X₁ ⟂ᵢ[P] X₂`. -/
theorem cfmaRatePointB_mem_macSingleLetterRegion [Fintype α₁] [MeasurableSpace α₁]
    [MeasurableSingletonClass α₁] [Nonempty α₁] [Fintype α₂] [MeasurableSpace α₂]
    [MeasurableSingletonClass α₂] [Nonempty α₂] [MeasurableSpace β] [StandardBorelSpace β]
    [Nonempty β] {F : Type*} [Field F] [Fintype F] [MeasurableSpace F]
    [MeasurableSingletonClass F] (φ₁ : α₁ ≃ F) (φ₂ : α₂ ≃ F) {a₁ : F} (a₂ : F) (ha₁ : a₁ ≠ 0)
    {X₁ : Ω → α₁} {X₂ : Ω → α₂} {Y : Ω → β} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX₁ : AEMeasurable X₁ P) (hX₂ : AEMeasurable X₂ P) (hY : AEMeasurable Y P)
    (hind : X₁ ⟂ᵢ[P] X₂) :
    let S : Ω → F := fun ω ↦ a₁ * φ₁ (X₁ ω) + a₂ * φ₂ (X₂ ω)
    cfmaRatePointB X₁ X₂ Y S P ∈ macSingleLetterRegion X₁ X₂ Y P := by
  have _ : Nonempty F := ⟨0⟩
  dsimp only
  set S : Ω → F := fun ω ↦ a₁ * φ₁ (X₁ ω) + a₂ * φ₂ (X₂ ω)
  have hS_comm : (fun ω ↦ a₂ * φ₂ (X₂ ω) + a₁ * φ₁ (X₁ ω)) = S := by
    funext ω; exact add_comm _ _
  have hS : AEMeasurable S P :=
    (Measurable.of_discrete (f := fun p : α₁ × α₂ ↦ a₁ * φ₁ p.1 + a₂ * φ₂ p.2)).comp_aemeasurable
      (hX₁.prodMk hX₂)
  have hmemA := cfmaRatePointA_mem_macSingleLetterRegion φ₂ φ₁ a₂ ha₁ hX₂ hX₁ hY hind.symm
  dsimp only at hmemA
  rw [hS_comm] at hmemA
  have hcomp_swap :
      (⇑(MeasurableEquiv.prodComm : α₂ × α₁ ≃ᵐ α₁ × α₂) ∘ fun ω ↦ (X₂ ω, X₁ ω)) =
        fun ω ↦ (X₁ ω, X₂ ω) := by
    funext ω; rfl
  have hswap12 :
      condEntropyGivenRV (fun ω ↦ (X₂ ω, X₁ ω)) (fun ω ↦ (Y ω, S ω)) P =
        condEntropyGivenRV (fun ω ↦ (X₁ ω, X₂ ω)) (fun ω ↦ (Y ω, S ω)) P := by
    rw [← hcomp_swap]
    exact (condEntropyGivenRV_comp_equiv_left MeasurableEquiv.prodComm (hX₂.prodMk hX₁)
      (hY.prodMk hS)).symm
  have hmi12 :
      mutualInfoRV (fun ω ↦ (X₂ ω, X₁ ω)) Y P = mutualInfoRV (fun ω ↦ (X₁ ω, X₂ ω)) Y P := by
    rw [← hcomp_swap]
    exact (mutualInfoRV_comp_equiv_left MeasurableEquiv.prodComm (hX₂.prodMk hX₁) hY).symm
  rw [mem_macSingleLetterRegion_iff, cfmaRatePointA_fst, cfmaRatePointA_snd, hswap12, hmi12]
    at hmemA
  rw [mem_macSingleLetterRegion_iff, cfmaRatePointB_fst, cfmaRatePointB_snd]
  exact ⟨hmemA.2.1, hmemA.1, by linarith [hmemA.2.2]⟩

/-- Every rate pair in `cfmaNestedLinearRegion` lies inside the single-letter MAC rate region
`macSingleLetterRegion` whenever `X₁ ⟂ᵢ[P] X₂`. -/
theorem cfmaNestedLinearRegion_subset_macSingleLetterRegion [Fintype α₁] [MeasurableSpace α₁]
    [MeasurableSingletonClass α₁] [Nonempty α₁] [Fintype α₂] [MeasurableSpace α₂]
    [MeasurableSingletonClass α₂] [Nonempty α₂] [MeasurableSpace β] [StandardBorelSpace β]
    [Nonempty β] {F : Type*} [Field F] [Fintype F] [MeasurableSpace F]
    [MeasurableSingletonClass F] (φ₁ : α₁ ≃ F) (φ₂ : α₂ ≃ F) (a₁ a₂ : F)
    {X₁ : Ω → α₁} {X₂ : Ω → α₂} {Y : Ω → β} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX₁ : AEMeasurable X₁ P) (hX₂ : AEMeasurable X₂ P) (hY : AEMeasurable Y P)
    (hind : X₁ ⟂ᵢ[P] X₂) :
    cfmaNestedLinearRegion φ₁ φ₂ a₁ a₂ X₁ X₂ Y P ⊆ macSingleLetterRegion X₁ X₂ Y P := by
  intro R hR
  rw [mem_cfmaNestedLinearRegion_iff] at hR
  rcases hR with ⟨ha₂, h1, h2⟩ | ⟨ha₁, h1, h2⟩
  · exact mem_macSingleLetterRegion_of_le h1 h2
      (cfmaRatePointA_mem_macSingleLetterRegion φ₁ φ₂ a₁ ha₂ hX₁ hX₂ hY hind)
  · exact mem_macSingleLetterRegion_of_le h1 h2
      (cfmaRatePointB_mem_macSingleLetterRegion φ₁ φ₂ a₂ ha₁ hX₁ hX₂ hY hind)

/-- When `a₂ ≠ 0` and `X₁ ⟂ᵢ[P] X₂`, the CFMA corner `cfmaRatePointA` lies on the MAC dominant
face iff `H(S | Y) ≤ (1 / 2) * H(X₁, X₂ | Y)`. -/
theorem isOnMACDominantFace_cfmaRatePointA_iff [Fintype α₁] [MeasurableSpace α₁]
    [MeasurableSingletonClass α₁] [Nonempty α₁] [Fintype α₂] [MeasurableSpace α₂]
    [MeasurableSingletonClass α₂] [Nonempty α₂] [MeasurableSpace β] [StandardBorelSpace β]
    [Nonempty β] {F : Type*} [Field F] [Fintype F] [MeasurableSpace F]
    [MeasurableSingletonClass F] (φ₁ : α₁ ≃ F) (φ₂ : α₂ ≃ F) (a₁ : F) {a₂ : F} (ha₂ : a₂ ≠ 0)
    {X₁ : Ω → α₁} {X₂ : Ω → α₂} {Y : Ω → β} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX₁ : AEMeasurable X₁ P) (hX₂ : AEMeasurable X₂ P) (hY : AEMeasurable Y P)
    (hind : X₁ ⟂ᵢ[P] X₂) :
    let S : Ω → F := fun ω ↦ a₁ * φ₁ (X₁ ω) + a₂ * φ₂ (X₂ ω)
    IsOnMACDominantFace X₁ X₂ Y P (cfmaRatePointA X₁ X₂ Y S P) ↔
      condEntropyGivenRV S Y P ≤ (1 / 2 : ℝ) * condEntropyGivenRV (fun ω ↦ (X₁ ω, X₂ ω)) Y P := by
  have _ : Nonempty F := ⟨0⟩
  dsimp only
  set S : Ω → F := fun ω ↦ a₁ * φ₁ (X₁ ω) + a₂ * φ₂ (X₂ ω)
  have hmem := cfmaRatePointA_mem_macSingleLetterRegion φ₁ φ₂ a₁ ha₂ hX₁ hX₂ hY hind
  dsimp only at hmem
  have h12 := mutualInfo_prod_eq_sub_condEntropy_of_indep Y hX₁ hX₂ hind
  have hchainS : condEntropyGivenRV (fun ω ↦ (X₁ ω, X₂ ω)) (fun ω ↦ (Y ω, S ω)) P +
      condEntropyGivenRV S Y P = condEntropyGivenRV (fun ω ↦ (X₁ ω, X₂ ω)) Y P :=
    condEntropyGivenRV_prod_eq_sub (fun p : α₁ × α₂ ↦ a₁ * φ₁ p.1 + a₂ * φ₂ p.2) hX₁ hX₂ hY
  rw [isOnMACDominantFace_iff, and_iff_right hmem, cfmaRatePointA_fst, cfmaRatePointA_snd, h12]
  constructor <;> intro h
  · have hmax : condEntropyGivenRV S Y P ≤
        max (condEntropyGivenRV S Y P)
          (condEntropyGivenRV (fun ω ↦ (X₁ ω, X₂ ω)) (fun ω ↦ (Y ω, S ω)) P) :=
      le_max_left _ _
    linarith
  · have hcond : condEntropyGivenRV S Y P ≤
        condEntropyGivenRV (fun ω ↦ (X₁ ω, X₂ ω)) (fun ω ↦ (Y ω, S ω)) P := by linarith
    rw [max_eq_right hcond]
    linarith

/-- When `a₁ ≠ 0` and `X₁ ⟂ᵢ[P] X₂`, the CFMA corner `cfmaRatePointB` lies on the MAC dominant
face iff `H(S | Y) ≤ (1 / 2) * H(X₁, X₂ | Y)`. -/
theorem isOnMACDominantFace_cfmaRatePointB_iff [Fintype α₁] [MeasurableSpace α₁]
    [MeasurableSingletonClass α₁] [Nonempty α₁] [Fintype α₂] [MeasurableSpace α₂]
    [MeasurableSingletonClass α₂] [Nonempty α₂] [MeasurableSpace β] [StandardBorelSpace β]
    [Nonempty β] {F : Type*} [Field F] [Fintype F] [MeasurableSpace F]
    [MeasurableSingletonClass F] (φ₁ : α₁ ≃ F) (φ₂ : α₂ ≃ F) {a₁ : F} (a₂ : F) (ha₁ : a₁ ≠ 0)
    {X₁ : Ω → α₁} {X₂ : Ω → α₂} {Y : Ω → β} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX₁ : AEMeasurable X₁ P) (hX₂ : AEMeasurable X₂ P) (hY : AEMeasurable Y P)
    (hind : X₁ ⟂ᵢ[P] X₂) :
    let S : Ω → F := fun ω ↦ a₁ * φ₁ (X₁ ω) + a₂ * φ₂ (X₂ ω)
    IsOnMACDominantFace X₁ X₂ Y P (cfmaRatePointB X₁ X₂ Y S P) ↔
      condEntropyGivenRV S Y P ≤ (1 / 2 : ℝ) * condEntropyGivenRV (fun ω ↦ (X₁ ω, X₂ ω)) Y P := by
  have _ : Nonempty F := ⟨0⟩
  dsimp only
  set S : Ω → F := fun ω ↦ a₁ * φ₁ (X₁ ω) + a₂ * φ₂ (X₂ ω)
  have hmem := cfmaRatePointB_mem_macSingleLetterRegion φ₁ φ₂ a₂ ha₁ hX₁ hX₂ hY hind
  dsimp only at hmem
  have h12 := mutualInfo_prod_eq_sub_condEntropy_of_indep Y hX₁ hX₂ hind
  have hchainS : condEntropyGivenRV (fun ω ↦ (X₁ ω, X₂ ω)) (fun ω ↦ (Y ω, S ω)) P +
      condEntropyGivenRV S Y P = condEntropyGivenRV (fun ω ↦ (X₁ ω, X₂ ω)) Y P :=
    condEntropyGivenRV_prod_eq_sub (fun p : α₁ × α₂ ↦ a₁ * φ₁ p.1 + a₂ * φ₂ p.2) hX₁ hX₂ hY
  rw [isOnMACDominantFace_iff, and_iff_right hmem, cfmaRatePointB_fst, cfmaRatePointB_snd, h12]
  constructor <;> intro h
  · have hmax : condEntropyGivenRV S Y P ≤
        max (condEntropyGivenRV S Y P)
          (condEntropyGivenRV (fun ω ↦ (X₁ ω, X₂ ω)) (fun ω ↦ (Y ω, S ω)) P) :=
      le_max_left _ _
    linarith
  · have hcond : condEntropyGivenRV S Y P ≤
        condEntropyGivenRV (fun ω ↦ (X₁ ω, X₂ ω)) (fun ω ↦ (Y ω, S ω)) P := by linarith
    rw [max_eq_right hcond]
    linarith

/-- Exact dominant-face characterization for `cfmaRatePointA` distinct from `macCornerA`:
when `a₂ ≠ 0` and `X₁ ⟂ᵢ[P] X₂`, `cfmaRatePointA` lies on the dominant face and differs from
`macCornerA` iff `H(X₂ | Y, X₁) < H(S | Y) ≤ (1 / 2) * H(X₁, X₂ | Y)`. -/
theorem cfmaRatePointA_isOnMACDominantFace_ne_cornerA_iff [Fintype α₁] [MeasurableSpace α₁]
    [MeasurableSingletonClass α₁] [Nonempty α₁] [Fintype α₂] [MeasurableSpace α₂]
    [MeasurableSingletonClass α₂] [Nonempty α₂] [MeasurableSpace β] [StandardBorelSpace β]
    [Nonempty β] {F : Type*} [Field F] [Fintype F] [MeasurableSpace F]
    [MeasurableSingletonClass F] (φ₁ : α₁ ≃ F) (φ₂ : α₂ ≃ F) (a₁ : F) {a₂ : F} (ha₂ : a₂ ≠ 0)
    {X₁ : Ω → α₁} {X₂ : Ω → α₂} {Y : Ω → β} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX₁ : AEMeasurable X₁ P) (hX₂ : AEMeasurable X₂ P) (hY : AEMeasurable Y P)
    (hind : X₁ ⟂ᵢ[P] X₂) :
    let S : Ω → F := fun ω ↦ a₁ * φ₁ (X₁ ω) + a₂ * φ₂ (X₂ ω)
    (IsOnMACDominantFace X₁ X₂ Y P (cfmaRatePointA X₁ X₂ Y S P) ∧
        cfmaRatePointA X₁ X₂ Y S P ≠ macCornerA X₁ X₂ Y P) ↔
      condEntropyGivenRV X₂ (fun ω ↦ (Y ω, X₁ ω)) P < condEntropyGivenRV S Y P ∧
        condEntropyGivenRV S Y P ≤
          (1 / 2 : ℝ) * condEntropyGivenRV (fun ω ↦ (X₁ ω, X₂ ω)) Y P := by
  have _ : Nonempty F := ⟨0⟩
  dsimp only
  set S : Ω → F := fun ω ↦ a₁ * φ₁ (X₁ ω) + a₂ * φ₂ (X₂ ω)
  have hdf := isOnMACDominantFace_cfmaRatePointA_iff φ₁ φ₂ a₁ ha₂ hX₁ hX₂ hY hind
  dsimp only at hdf
  have hc2 := condMutualInfo_eq_sub_condEntropy_of_indep hX₂ hX₁ hY hind.symm
  have hle := (condEntropyGivenRV_of_linear φ₁ φ₂ a₁ a₂ hX₁ hX₂ hY).1 ha₂
  have hsumA := (macCornerA_isOnMACDominantFace hX₁ hX₂ hY hind).2
  rw [hdf]
  constructor
  · rintro ⟨hle_half, hne⟩
    refine ⟨lt_of_le_of_ne hle ?_, hle_half⟩
    intro heq
    apply hne
    have hsum_eq :
        (cfmaRatePointA X₁ X₂ Y S P).1 + (cfmaRatePointA X₁ X₂ Y S P).2 =
          (macCornerA X₁ X₂ Y P).1 + (macCornerA X₁ X₂ Y P).2 :=
      (hdf.2 hle_half).2.trans hsumA.symm
    have h2_eq : (cfmaRatePointA X₁ X₂ Y S P).2 = (macCornerA X₁ X₂ Y P).2 := by
      rw [cfmaRatePointA_snd, macCornerA_snd, hc2, heq]
    exact Prod.ext (by linarith) h2_eq
  · rintro ⟨hlt, hle_half⟩
    refine ⟨hle_half, fun heq ↦ ?_⟩
    have h2_eq := congrArg Prod.snd heq
    rw [cfmaRatePointA_snd, macCornerA_snd, hc2] at h2_eq
    linarith

/-- Exact dominant-face characterization for `cfmaRatePointB` distinct from `macCornerB`:
when `a₁ ≠ 0` and `X₁ ⟂ᵢ[P] X₂`, `cfmaRatePointB` lies on the dominant face and differs from
`macCornerB` iff `H(X₁ | Y, X₂) < H(S | Y) ≤ (1 / 2) * H(X₁, X₂ | Y)`. -/
theorem cfmaRatePointB_isOnMACDominantFace_ne_cornerB_iff [Fintype α₁] [MeasurableSpace α₁]
    [MeasurableSingletonClass α₁] [Nonempty α₁] [Fintype α₂] [MeasurableSpace α₂]
    [MeasurableSingletonClass α₂] [Nonempty α₂] [MeasurableSpace β] [StandardBorelSpace β]
    [Nonempty β] {F : Type*} [Field F] [Fintype F] [MeasurableSpace F]
    [MeasurableSingletonClass F] (φ₁ : α₁ ≃ F) (φ₂ : α₂ ≃ F) {a₁ : F} (a₂ : F) (ha₁ : a₁ ≠ 0)
    {X₁ : Ω → α₁} {X₂ : Ω → α₂} {Y : Ω → β} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX₁ : AEMeasurable X₁ P) (hX₂ : AEMeasurable X₂ P) (hY : AEMeasurable Y P)
    (hind : X₁ ⟂ᵢ[P] X₂) :
    let S : Ω → F := fun ω ↦ a₁ * φ₁ (X₁ ω) + a₂ * φ₂ (X₂ ω)
    (IsOnMACDominantFace X₁ X₂ Y P (cfmaRatePointB X₁ X₂ Y S P) ∧
        cfmaRatePointB X₁ X₂ Y S P ≠ macCornerB X₁ X₂ Y P) ↔
      condEntropyGivenRV X₁ (fun ω ↦ (Y ω, X₂ ω)) P < condEntropyGivenRV S Y P ∧
        condEntropyGivenRV S Y P ≤
          (1 / 2 : ℝ) * condEntropyGivenRV (fun ω ↦ (X₁ ω, X₂ ω)) Y P := by
  have _ : Nonempty F := ⟨0⟩
  dsimp only
  set S : Ω → F := fun ω ↦ a₁ * φ₁ (X₁ ω) + a₂ * φ₂ (X₂ ω)
  have hdf := isOnMACDominantFace_cfmaRatePointB_iff φ₁ φ₂ a₂ ha₁ hX₁ hX₂ hY hind
  dsimp only at hdf
  have hc1 := condMutualInfo_eq_sub_condEntropy_of_indep hX₁ hX₂ hY hind
  have hle := (condEntropyGivenRV_of_linear φ₁ φ₂ a₁ a₂ hX₁ hX₂ hY).2 ha₁
  have hsumB := (macCornerB_isOnMACDominantFace hX₁ hX₂ hY hind).2
  rw [hdf]
  constructor
  · rintro ⟨hle_half, hne⟩
    refine ⟨lt_of_le_of_ne hle ?_, hle_half⟩
    intro heq
    apply hne
    have hsum_eq :
        (cfmaRatePointB X₁ X₂ Y S P).1 + (cfmaRatePointB X₁ X₂ Y S P).2 =
          (macCornerB X₁ X₂ Y P).1 + (macCornerB X₁ X₂ Y P).2 :=
      (hdf.2 hle_half).2.trans hsumB.symm
    have h1_eq : (cfmaRatePointB X₁ X₂ Y S P).1 = (macCornerB X₁ X₂ Y P).1 := by
      rw [cfmaRatePointB_fst, macCornerB_fst, hc1, heq]
    exact Prod.ext h1_eq (by linarith)
  · rintro ⟨hlt, hle_half⟩
    refine ⟨hle_half, fun heq ↦ ?_⟩
    have h1_eq := congrArg Prod.fst heq
    rw [cfmaRatePointB_fst, macCornerB_fst, hc1] at h1_eq
    linarith

/-- Unconditional impossibility of `H(X₂ | Y) < H(S | Y) ≤ (1 / 2) * H(X₁, X₂ | Y)` for any
linear combination `S = a₁ φ₁(X₁) + a₂ φ₂(X₂)` over a finite field. -/
theorem not_condEntropyGivenRV_lt_and_le_half_left [Fintype α₁] [MeasurableSpace α₁]
    [MeasurableSingletonClass α₁] [Fintype α₂] [MeasurableSpace α₂] [MeasurableSingletonClass α₂]
    [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β]
    {F : Type*} [Field F] [Fintype F] [MeasurableSpace F] [MeasurableSingletonClass F]
    (φ₁ : α₁ ≃ F) (φ₂ : α₂ ≃ F) (a₁ a₂ : F)
    {X₁ : Ω → α₁} {X₂ : Ω → α₂} {Y : Ω → β} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX₁ : AEMeasurable X₁ P) (hX₂ : AEMeasurable X₂ P) (hY : AEMeasurable Y P) :
    let S : Ω → F := fun ω ↦ a₁ * φ₁ (X₁ ω) + a₂ * φ₂ (X₂ ω)
    ¬ (condEntropyGivenRV X₂ Y P < condEntropyGivenRV S Y P ∧
        condEntropyGivenRV S Y P ≤
          (1 / 2 : ℝ) * condEntropyGivenRV (fun ω ↦ (X₁ ω, X₂ ω)) Y P) := by
  obtain ⟨ω₀⟩ := nonempty_of_isProbabilityMeasure P
  have _ : Nonempty α₁ := ⟨X₁ ω₀⟩
  have _ : Nonempty α₂ := ⟨X₂ ω₀⟩
  have _ : Nonempty F := ⟨0⟩
  dsimp only
  rintro ⟨hlt, hhalf⟩
  by_cases ha₁ : a₁ = 0
  · by_cases ha₂ : a₂ = 0
    · have hS0 : (fun ω ↦ a₁ * φ₁ (X₁ ω) + a₂ * φ₂ (X₂ ω)) = fun _ ↦ (0 : F) := by
        funext ω; simp [ha₁, ha₂]
      rw [hS0, condEntropyGivenRV_const_left 0 Y P hY] at hlt
      exact absurd hlt (not_lt_of_ge (condEntropyGivenRV_nonneg hX₂ hY))
    · let g : α₂ ≃ᵐ F :=
        { toEquiv :=
            { toFun := fun x₂ ↦ a₂ * φ₂ x₂
              invFun := fun f ↦ φ₂.symm (a₂⁻¹ * f)
              left_inv := fun x₂ ↦ by simp [inv_mul_cancel_left₀ ha₂]
              right_inv := fun f ↦ by simp [mul_inv_cancel_left₀ ha₂] }
          measurable_toFun := Measurable.of_discrete
          measurable_invFun := Measurable.of_discrete }
      have hSg : (fun ω ↦ a₁ * φ₁ (X₁ ω) + a₂ * φ₂ (X₂ ω)) = g ∘ X₂ := by
        funext ω; simp [g, ha₁]
      rw [hSg, condEntropyGivenRV_comp_equiv_left g hX₂ hY] at hlt
      exact lt_irrefl _ hlt
  · have hbound := (condEntropyGivenRV_of_linear φ₁ φ₂ a₁ a₂ hX₁ hX₂ hY).2 ha₁
    have hcomp_swap :
        (⇑(MeasurableEquiv.prodComm : α₂ × α₁ ≃ᵐ α₁ × α₂) ∘ fun ω ↦ (X₂ ω, X₁ ω)) =
          fun ω ↦ (X₁ ω, X₂ ω) := by
      funext ω; rfl
    have hprod :
        condEntropyGivenRV (fun ω ↦ (X₁ ω, X₂ ω)) Y P =
          condEntropyGivenRV X₂ Y P + condEntropyGivenRV X₁ (fun ω ↦ (Y ω, X₂ ω)) P := by
      rw [← hcomp_swap,
        condEntropyGivenRV_comp_equiv_left MeasurableEquiv.prodComm (hX₂.prodMk hX₁) hY]
      exact condEntropyGivenRV_prod_eq_add hX₂ hX₁ hY
    linarith

/-- Unconditional impossibility of `H(X₁ | Y) < H(S | Y) ≤ (1 / 2) * H(X₁, X₂ | Y)` for any
linear combination `S = a₁ φ₁(X₁) + a₂ φ₂(X₂)` over a finite field. -/
theorem not_condEntropyGivenRV_lt_and_le_half_right [Fintype α₁] [MeasurableSpace α₁]
    [MeasurableSingletonClass α₁] [Fintype α₂] [MeasurableSpace α₂] [MeasurableSingletonClass α₂]
    [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β]
    {F : Type*} [Field F] [Fintype F] [MeasurableSpace F] [MeasurableSingletonClass F]
    (φ₁ : α₁ ≃ F) (φ₂ : α₂ ≃ F) (a₁ a₂ : F)
    {X₁ : Ω → α₁} {X₂ : Ω → α₂} {Y : Ω → β} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX₁ : AEMeasurable X₁ P) (hX₂ : AEMeasurable X₂ P) (hY : AEMeasurable Y P) :
    let S : Ω → F := fun ω ↦ a₁ * φ₁ (X₁ ω) + a₂ * φ₂ (X₂ ω)
    ¬ (condEntropyGivenRV X₁ Y P < condEntropyGivenRV S Y P ∧
        condEntropyGivenRV S Y P ≤
          (1 / 2 : ℝ) * condEntropyGivenRV (fun ω ↦ (X₁ ω, X₂ ω)) Y P) := by
  have h := not_condEntropyGivenRV_lt_and_le_half_left φ₂ φ₁ a₂ a₁ hX₂ hX₁ hY
  dsimp only at h ⊢
  have hS_comm :
      (fun ω ↦ a₂ * φ₂ (X₂ ω) + a₁ * φ₁ (X₁ ω)) =
        fun ω ↦ a₁ * φ₁ (X₁ ω) + a₂ * φ₂ (X₂ ω) := by
    funext ω; exact add_comm _ _
  have hcomp_swap :
      (⇑(MeasurableEquiv.prodComm : α₂ × α₁ ≃ᵐ α₁ × α₂) ∘ fun ω ↦ (X₂ ω, X₁ ω)) =
        fun ω ↦ (X₁ ω, X₂ ω) := by
    funext ω; rfl
  have hswap12 :
      condEntropyGivenRV (fun ω ↦ (X₂ ω, X₁ ω)) Y P =
        condEntropyGivenRV (fun ω ↦ (X₁ ω, X₂ ω)) Y P := by
    rw [← hcomp_swap]
    exact (condEntropyGivenRV_comp_equiv_left MeasurableEquiv.prodComm (hX₂.prodMk hX₁) hY).symm
  rw [hS_comm, hswap12] at h
  exact h

end CFMARegions

/-! ### Joint-law invariance of CFMA corner points -/

section CFMAInvariance

private lemma map_comp_eq_of_map_eq {Ω Ω' α γ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    [MeasurableSpace α] [MeasurableSpace γ] {P : Measure Ω} {P' : Measure Ω'}
    {Z : Ω → α} {Z' : Ω' → α} (hZ : AEMeasurable Z P) (hZ' : AEMeasurable Z' P')
    (hmap : P.map Z = P'.map Z') {f : α → γ} (hf : Measurable f) :
    P.map (f ∘ Z) = P'.map (f ∘ Z') := by
  rw [← AEMeasurable.map_map_of_aemeasurable hf.aemeasurable hZ, hmap,
    AEMeasurable.map_map_of_aemeasurable hf.aemeasurable hZ']

/-- `cfmaRatePointA` for deterministic functions `S = f(X₁, X₂)` depends only on the joint law
of `((X₁, X₂), Y)`. -/
theorem cfmaRatePointA_eq_of_map_eq {Ω Ω' α₁ α₂ β γ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω']
    [Fintype α₁] [MeasurableSpace α₁] [MeasurableSingletonClass α₁]
    [Fintype α₂] [MeasurableSpace α₂] [MeasurableSingletonClass α₂]
    [Fintype γ] [MeasurableSpace γ] [MeasurableSpace β]
    {X₁ : Ω → α₁} {X₂ : Ω → α₂} {Y : Ω → β} {P : Measure Ω}
    {X₁' : Ω' → α₁} {X₂' : Ω' → α₂} {Y' : Ω' → β} {P' : Measure Ω'}
    (f : α₁ × α₂ → γ)
    (hX₁ : AEMeasurable X₁ P) (hX₂ : AEMeasurable X₂ P) (hY : AEMeasurable Y P)
    (hX₁' : AEMeasurable X₁' P') (hX₂' : AEMeasurable X₂' P') (hY' : AEMeasurable Y' P')
    (hmap : P.map (fun ω ↦ ((X₁ ω, X₂ ω), Y ω)) = P'.map (fun ω' ↦ ((X₁' ω', X₂' ω'), Y' ω'))) :
    cfmaRatePointA X₁ X₂ Y (fun ω ↦ f (X₁ ω, X₂ ω)) P =
      cfmaRatePointA X₁' X₂' Y' (fun ω' ↦ f (X₁' ω', X₂' ω')) P' := by
  have hmZ : AEMeasurable (fun ω ↦ ((X₁ ω, X₂ ω), Y ω)) P := (hX₁.prodMk hX₂).prodMk hY
  have hmZ' : AEMeasurable (fun ω' ↦ ((X₁' ω', X₂' ω'), Y' ω')) P' :=
    (hX₁'.prodMk hX₂').prodMk hY'
  have hf : Measurable f := Measurable.of_discrete
  have hx1 : P.map X₁ = P'.map X₁' :=
    map_comp_eq_of_map_eq hmZ hmZ' hmap (measurable_fst.comp measurable_fst)
  have hx2 : P.map X₂ = P'.map X₂' :=
    map_comp_eq_of_map_eq hmZ hmZ' hmap (measurable_snd.comp measurable_fst)
  have hfs : P.map (fun ω ↦ f (X₁ ω, X₂ ω)) = P'.map (fun ω' ↦ f (X₁' ω', X₂' ω')) :=
    map_comp_eq_of_map_eq hmZ hmZ' hmap (hf.comp measurable_fst)
  have hsy : P.map (fun ω ↦ (f (X₁ ω, X₂ ω), Y ω)) =
      P'.map (fun ω' ↦ (f (X₁' ω', X₂' ω'), Y' ω')) :=
    map_comp_eq_of_map_eq hmZ hmZ' hmap ((hf.comp measurable_fst).prodMk measurable_snd)
  have h12 : P.map (fun ω ↦ (X₁ ω, X₂ ω)) = P'.map (fun ω' ↦ (X₁' ω', X₂' ω')) :=
    map_comp_eq_of_map_eq hmZ hmZ' hmap measurable_fst
  have h12ys : P.map (fun ω ↦ ((X₁ ω, X₂ ω), (Y ω, f (X₁ ω, X₂ ω)))) =
      P'.map (fun ω' ↦ ((X₁' ω', X₂' ω'), (Y' ω', f (X₁' ω', X₂' ω')))) :=
    map_comp_eq_of_map_eq hmZ hmZ' hmap
      (measurable_fst.prodMk (measurable_snd.prodMk (hf.comp measurable_fst)))
  simp only [cfmaRatePointA_def, condEntropyGivenRV_def, condEntropyGivenRVNats_def,
    shannonEntropyRVReal_def, mutualInfoRV_def, hx1, hx2, hfs, hsy, h12, h12ys]

/-- `cfmaRatePointB` for deterministic functions `S = f(X₁, X₂)` depends only on the joint law
of `((X₁, X₂), Y)`. -/
theorem cfmaRatePointB_eq_of_map_eq {Ω Ω' α₁ α₂ β γ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω']
    [Fintype α₁] [MeasurableSpace α₁] [MeasurableSingletonClass α₁]
    [Fintype α₂] [MeasurableSpace α₂] [MeasurableSingletonClass α₂]
    [Fintype γ] [MeasurableSpace γ] [MeasurableSpace β]
    {X₁ : Ω → α₁} {X₂ : Ω → α₂} {Y : Ω → β} {P : Measure Ω}
    {X₁' : Ω' → α₁} {X₂' : Ω' → α₂} {Y' : Ω' → β} {P' : Measure Ω'}
    (f : α₁ × α₂ → γ)
    (hX₁ : AEMeasurable X₁ P) (hX₂ : AEMeasurable X₂ P) (hY : AEMeasurable Y P)
    (hX₁' : AEMeasurable X₁' P') (hX₂' : AEMeasurable X₂' P') (hY' : AEMeasurable Y' P')
    (hmap : P.map (fun ω ↦ ((X₁ ω, X₂ ω), Y ω)) = P'.map (fun ω' ↦ ((X₁' ω', X₂' ω'), Y' ω'))) :
    cfmaRatePointB X₁ X₂ Y (fun ω ↦ f (X₁ ω, X₂ ω)) P =
      cfmaRatePointB X₁' X₂' Y' (fun ω' ↦ f (X₁' ω', X₂' ω')) P' := by
  have hmZ : AEMeasurable (fun ω ↦ ((X₁ ω, X₂ ω), Y ω)) P := (hX₁.prodMk hX₂).prodMk hY
  have hmZ' : AEMeasurable (fun ω' ↦ ((X₁' ω', X₂' ω'), Y' ω')) P' :=
    (hX₁'.prodMk hX₂').prodMk hY'
  have hf : Measurable f := Measurable.of_discrete
  have hx1 : P.map X₁ = P'.map X₁' :=
    map_comp_eq_of_map_eq hmZ hmZ' hmap (measurable_fst.comp measurable_fst)
  have hx2 : P.map X₂ = P'.map X₂' :=
    map_comp_eq_of_map_eq hmZ hmZ' hmap (measurable_snd.comp measurable_fst)
  have hfs : P.map (fun ω ↦ f (X₁ ω, X₂ ω)) = P'.map (fun ω' ↦ f (X₁' ω', X₂' ω')) :=
    map_comp_eq_of_map_eq hmZ hmZ' hmap (hf.comp measurable_fst)
  have hsy : P.map (fun ω ↦ (f (X₁ ω, X₂ ω), Y ω)) =
      P'.map (fun ω' ↦ (f (X₁' ω', X₂' ω'), Y' ω')) :=
    map_comp_eq_of_map_eq hmZ hmZ' hmap ((hf.comp measurable_fst).prodMk measurable_snd)
  have h12 : P.map (fun ω ↦ (X₁ ω, X₂ ω)) = P'.map (fun ω' ↦ (X₁' ω', X₂' ω')) :=
    map_comp_eq_of_map_eq hmZ hmZ' hmap measurable_fst
  have h12ys : P.map (fun ω ↦ ((X₁ ω, X₂ ω), (Y ω, f (X₁ ω, X₂ ω)))) =
      P'.map (fun ω' ↦ ((X₁' ω', X₂' ω'), (Y' ω', f (X₁' ω', X₂' ω')))) :=
    map_comp_eq_of_map_eq hmZ hmZ' hmap
      (measurable_fst.prodMk (measurable_snd.prodMk (hf.comp measurable_fst)))
  simp only [cfmaRatePointB_def, condEntropyGivenRV_def, condEntropyGivenRVNats_def,
    shannonEntropyRVReal_def, mutualInfoRV_def, hx1, hx2, hfs, hsy, h12, h12ys]

end CFMAInvariance

end PaperLib.InformationTheory
end
