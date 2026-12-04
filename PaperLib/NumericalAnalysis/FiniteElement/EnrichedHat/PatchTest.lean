module

public import PaperLib.NumericalAnalysis.FiniteElement.EnrichedHat.WeakResidual

import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Polyhedral Gauss–Green Interface Patch-Test Consistency for Enriched Simplices

This module establishes $d$-dimensional polyhedral Gauss–Green flux-balance and bimaterial
interface patch-test consistency for simplicial Möes hat enrichments on
`Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d`:

1. **Simplicial interface Gauss–Green flux balance**:
   `FiniteElement.simplexMoesHat_cutFlux_balance` across arbitrary hyperplane cuts
   `{dInterp T dVals = 0}`.
2. **Bimaterial interface patch-test consistency**:
   `FiniteElement.enrichedElem_bimaterial_patchTest_eq_zero` under normal flux jump continuity
   `ε₁ * ⟪∇LPos, ∇dInterp⟫ = ε₂ * ⟪∇LNeg, ∇dInterp⟫`, yielding exact vanishing of the elemental
   enrichment consistency residual `dotProduct (B - D) u + (KEnr - DEnr) * uStar = 0`.

## Main declarations

* `FiniteElement.simplexMoesHat_cutFlux_balance`,
  `FiniteElement.enrichedElem_bimaterial_patchTest_eq_zero`.
-/

@[expose] public section

namespace FiniteElement

open Bornology Filter Function Matrix MeasureTheory Metric Set
open scoped ContDiff ENNReal RealInnerProductSpace Topology

/-! ### 3. Polyhedral Gauss–Green Interface Patch-Test Consistency -/

section InterfacePatchTestConsistency

variable {d : ℕ}

private lemma affineMap_sum_eval {ι : Type*} (s : Finset ι)
    (f : ι → (EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ)) (x : EuclideanSpace ℝ (Fin d)) :
    (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma barycentricCoord_pos_iff_inner_lt [NeZero d]
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) (i : Fin (d + 1))
    (x : EuclideanSpace ℝ (Fin d)) :
    0 < barycentricCoord T i x ↔ ⟪x, simplexOutwardNormal T i⟫ < simplexFacetThreshold T i := by
  have hpos : 0 < ‖affineGrad (barycentricCoord T i)‖ :=
    norm_pos_iff.mpr (affineGrad_barycentricCoord_ne_zero T i)
  rw [barycentricCoord_apply_eq_norm_mul_sub, mul_pos_iff_of_pos_left hpos, sub_pos]

private lemma volume_hyperplane_eq_zero
    (n : EuclideanSpace ℝ (Fin d)) (hn : ‖n‖ = 1) (c : ℝ) :
    volume {x : EuclideanSpace ℝ (Fin d) | ⟪x, n⟫ = c} = 0 := by
  have hsub : {x : EuclideanSpace ℝ (Fin d) | ⟪x, n⟫ = c} ⊆
      (fun x : EuclideanSpace ℝ (Fin d) ↦ x + (-(c • n))) ⁻¹'
        ((ℝ ∙ n)ᗮ : Set (EuclideanSpace ℝ (Fin d))) := fun x hx ↦ by
    change x + (-(c • n)) ∈ (ℝ ∙ n)ᗮ
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left, inner_add_left, inner_neg_left,
      real_inner_smul_left, real_inner_self_eq_norm_sq, hn, hx.out]
    ring
  have hproper : (ℝ ∙ n)ᗮ ≠ (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin d))) := fun htop ↦ by
    have hmem : n ∈ (ℝ ∙ n)ᗮ := htop ▸ Submodule.mem_top
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left, real_inner_self_eq_norm_sq, hn] at hmem
    norm_num at hmem
  refine measure_mono_null hsub ?_
  rw [measure_preimage_add_right]
  exact Measure.addHaar_submodule volume (ℝ ∙ n)ᗮ hproper

private lemma hausdorffMeasure_simplexFace_lt_top (d : ℕ)
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) (k : Fin (d + 1)) :
    μHE[d - 1] (simplexFace T k) < (∞ : ℝ≥0∞) := by
  by_cases hd : d = 0
  · subst hd
    have hempty : simplexFace T k = ∅ := by
      refine eq_empty_of_forall_notMem fun x hx ↦ ?_
      have hsum := sum_barycentricCoord T x
      rw [Fin.sum_univ_one] at hsum
      have hk0 : k = 0 := Fin.eq_zero k
      rw [mem_simplexFace_iff, hk0] at hx
      linarith
    simp [hempty]
  · have : NeZero d := ⟨hd⟩
    exact euclideanHausdorffMeasure_simplexFace_lt_top T k

private lemma integrableOn_ite_dInterp_of_continuous
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) (dVals : Fin (d + 1) → ℝ)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} {K : Set (EuclideanSpace ℝ (Fin d))}
    (hK : IsCompact K) (hμ : μ K < (∞ : ℝ≥0∞))
    {g₁ g₂ : EuclideanSpace ℝ (Fin d) → ℝ} (hg₁ : Continuous g₁) (hg₂ : Continuous g₂) :
    IntegrableOn (fun x ↦ if 0 ≤ dInterp T dVals x then g₁ x else g₂ x) K μ := by
  have hmeas_set : MeasurableSet {x : EuclideanSpace ℝ (Fin d) | 0 ≤ dInterp T dVals x} :=
    (isClosed_le continuous_const (dInterp T dVals).continuous_of_finiteDimensional).measurableSet
  have hmeas : Measurable (fun x ↦ if 0 ≤ dInterp T dVals x then g₁ x else g₂ x) :=
    Measurable.ite hmeas_set hg₁.measurable hg₂.measurable
  obtain ⟨C₁, hC₁⟩ := hK.exists_bound_of_continuousOn hg₁.continuousOn
  obtain ⟨C₂, hC₂⟩ := hK.exists_bound_of_continuousOn hg₂.continuousOn
  have hbound : ∀ᵐ x ∂(μ.restrict K),
      ‖if 0 ≤ dInterp T dVals x then g₁ x else g₂ x‖ ≤ max C₁ C₂ := by
    rw [ae_restrict_iff' hK.measurableSet]
    refine Eventually.of_forall fun x hx ↦ ?_
    split_ifs
    · exact (hC₁ x hx).trans (le_max_left _ _)
    · exact (hC₂ x hx).trans (le_max_right _ _)
  have hfin : IsFiniteMeasure (μ.restrict K) := ⟨by simpa using hμ⟩
  refine ((integrable_const (1 : ℝ) (μ := μ.restrict K)).bdd_smul
    (max C₁ C₂) hmeas.aestronglyMeasurable hbound).congr (Eventually.of_forall fun x ↦ ?_)
  simp [smul_eq_mul]

private lemma integrableOn_finset_sum {ι : Type*} (s : Finset ι)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} {K : Set (EuclideanSpace ℝ (Fin d))}
    {f : ι → EuclideanSpace ℝ (Fin d) → ℝ} (hf : ∀ i ∈ s, IntegrableOn (f i) K μ) :
    IntegrableOn (fun x ↦ ∑ i ∈ s, f i x) K μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h1 := (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    refine h1.congr (Eventually.of_forall fun x ↦ ?_)
    simp [Finset.sum_insert ha]

private lemma integral_finset_sum {ι : Type*} (s : Finset ι)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} {K : Set (EuclideanSpace ℝ (Fin d))}
    {f : ι → EuclideanSpace ℝ (Fin d) → ℝ} (hf : ∀ i ∈ s, IntegrableOn (f i) K μ) :
    (∫ x in K, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫ x in K, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h_eq : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x; simp [Finset.sum_insert ha]
    rw [h_eq, integral_add (hf a (Finset.mem_insert_self a s))
      (integrableOn_finset_sum s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi), Finset.sum_insert ha]

private lemma integrableOn_ite_dInterp_closedInterior
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) (dVals : Fin (d + 1) → ℝ)
    {g₁ g₂ : EuclideanSpace ℝ (Fin d) → ℝ} (hg₁ : Continuous g₁) (hg₂ : Continuous g₂) :
    IntegrableOn (fun x ↦ if 0 ≤ dInterp T dVals x then g₁ x else g₂ x)
      T.closedInterior volume :=
  integrableOn_ite_dInterp_of_continuous T dVals (isCompact_closedInterior T)
    (isCompact_closedInterior T).measure_lt_top hg₁ hg₂

private lemma integrableOn_ite_dInterp_simplexFace
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) (dVals : Fin (d + 1) → ℝ)
    (k : Fin (d + 1)) {g₁ g₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg₁ : Continuous g₁) (hg₂ : Continuous g₂) :
    IntegrableOn (fun x ↦ if 0 ≤ dInterp T dVals x then g₁ x else g₂ x)
      (simplexFace T k) μHE[d - 1] :=
  integrableOn_ite_dInterp_of_continuous T dVals (isCompact_simplexFace T k)
    (hausdorffMeasure_simplexFace_lt_top d T k) hg₁ hg₂

private lemma integrableOn_enrichedElemB_entry
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (dVals : Fin (d + 1) → ℝ) (ε₁ ε₂ : ℝ) (i : Fin (d + 1)) :
    IntegrableOn
      (fun x ↦ simplexPermittivity T dVals ε₁ ε₂ x *
        ⟪simplexMoesHatGrad T dVals x, affineGrad (barycentricCoord T i)⟫)
      T.closedInterior volume := by
  have heq : (fun x ↦ simplexPermittivity T dVals ε₁ ε₂ x *
      ⟪simplexMoesHatGrad T dVals x, affineGrad (barycentricCoord T i)⟫) =
      fun x ↦ if 0 ≤ dInterp T dVals x
        then ε₁ * ⟪simplexMoesHatPosGrad T dVals, affineGrad (barycentricCoord T i)⟫
        else ε₂ * ⟪simplexMoesHatNegGrad T dVals, affineGrad (barycentricCoord T i)⟫ := by
    ext x; rw [simplexPermittivity_apply, simplexMoesHatGrad_apply]; split_ifs <;> rfl
  rw [heq]
  exact integrableOn_ite_dInterp_closedInterior T dVals continuous_const continuous_const

private lemma integrableOn_enrichedElemKEnr
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (dVals : Fin (d + 1) → ℝ) (ε₁ ε₂ : ℝ) :
    IntegrableOn
      (fun x ↦ simplexPermittivity T dVals ε₁ ε₂ x *
        ⟪simplexMoesHatGrad T dVals x, simplexMoesHatGrad T dVals x⟫)
      T.closedInterior volume := by
  have heq : (fun x ↦ simplexPermittivity T dVals ε₁ ε₂ x *
      ⟪simplexMoesHatGrad T dVals x, simplexMoesHatGrad T dVals x⟫) =
      fun x ↦ if 0 ≤ dInterp T dVals x
        then ε₁ * ⟪simplexMoesHatPosGrad T dVals, simplexMoesHatPosGrad T dVals⟫
        else ε₂ * ⟪simplexMoesHatNegGrad T dVals, simplexMoesHatNegGrad T dVals⟫ := by
    ext x; rw [simplexPermittivity_apply, simplexMoesHatGrad_apply]; split_ifs <;> rfl
  rw [heq]
  exact integrableOn_ite_dInterp_closedInterior T dVals continuous_const continuous_const

private lemma integrableOn_enrichedElemD_entry
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (dVals : Fin (d + 1) → ℝ) (ε₁ ε₂ : ℝ) (i k : Fin (d + 1)) :
    IntegrableOn
      (fun x ↦ simplexMoesHat T dVals x *
        (simplexPermittivity T dVals ε₁ ε₂ x *
          ⟪affineGrad (barycentricCoord T i), simplexOutwardNormal T k⟫))
      (simplexFace T k) μHE[d - 1] := by
  have heq : (fun x ↦ simplexMoesHat T dVals x *
      (simplexPermittivity T dVals ε₁ ε₂ x *
        ⟪affineGrad (barycentricCoord T i), simplexOutwardNormal T k⟫)) =
      fun x ↦ if 0 ≤ dInterp T dVals x
        then simplexMoesHat T dVals x *
          (ε₁ * ⟪affineGrad (barycentricCoord T i), simplexOutwardNormal T k⟫)
        else simplexMoesHat T dVals x *
          (ε₂ * ⟪affineGrad (barycentricCoord T i), simplexOutwardNormal T k⟫) := by
    ext x; rw [simplexPermittivity_apply]; split_ifs <;> rfl
  rw [heq]
  exact integrableOn_ite_dInterp_simplexFace T dVals k
    ((continuous_simplexMoesHat T dVals).mul continuous_const)
    ((continuous_simplexMoesHat T dVals).mul continuous_const)

private lemma integrableOn_enrichedElemDEnr_entry
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (dVals : Fin (d + 1) → ℝ) (ε₁ ε₂ : ℝ) (k : Fin (d + 1)) :
    IntegrableOn
      (fun x ↦ simplexMoesHat T dVals x *
        (simplexPermittivity T dVals ε₁ ε₂ x *
          ⟪simplexMoesHatGrad T dVals x, simplexOutwardNormal T k⟫))
      (simplexFace T k) μHE[d - 1] := by
  have heq : (fun x ↦ simplexMoesHat T dVals x *
      (simplexPermittivity T dVals ε₁ ε₂ x *
        ⟪simplexMoesHatGrad T dVals x, simplexOutwardNormal T k⟫)) =
      fun x ↦ if 0 ≤ dInterp T dVals x
        then simplexMoesHat T dVals x *
          (ε₁ * ⟪simplexMoesHatPosGrad T dVals, simplexOutwardNormal T k⟫)
        else simplexMoesHat T dVals x *
          (ε₂ * ⟪simplexMoesHatNegGrad T dVals, simplexOutwardNormal T k⟫) := by
    ext x; rw [simplexPermittivity_apply, simplexMoesHatGrad_apply]; split_ifs <;> rfl
  rw [heq]
  exact integrableOn_ite_dInterp_simplexFace T dVals k
    ((continuous_simplexMoesHat T dVals).mul continuous_const)
    ((continuous_simplexMoesHat T dVals).mul continuous_const)

private lemma setIntegral_enrichedApproxGrad_left_moesHat
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (dVals : Fin (d + 1) → ℝ) (ε₁ ε₂ : ℝ) (u : Fin (d + 1) → ℝ) (uStar : ℝ) :
    (∫ x in T.closedInterior,
        simplexPermittivity T dVals ε₁ ε₂ x *
          ⟪simplexMoesHatGrad T dVals x, enrichedApproxGrad T dVals u uStar x⟫) =
      dotProduct (enrichedElemB T dVals ε₁ ε₂) u +
        enrichedElemKEnr T dVals ε₁ ε₂ * uStar := by
  have hint_sum : ∀ i ∈ (Finset.univ : Finset (Fin (d + 1))),
      IntegrableOn (fun x ↦ u i * (simplexPermittivity T dVals ε₁ ε₂ x *
        ⟪simplexMoesHatGrad T dVals x, affineGrad (barycentricCoord T i)⟫))
        T.closedInterior volume := fun i _ ↦
    (integrableOn_enrichedElemB_entry T dVals ε₁ ε₂ i).const_mul _
  have hint_enr : IntegrableOn (fun x ↦ uStar * (simplexPermittivity T dVals ε₁ ε₂ x *
      ⟪simplexMoesHatGrad T dVals x, simplexMoesHatGrad T dVals x⟫))
      T.closedInterior volume :=
    (integrableOn_enrichedElemKEnr T dVals ε₁ ε₂).const_mul _
  have hpt : ∀ x : EuclideanSpace ℝ (Fin d),
      simplexPermittivity T dVals ε₁ ε₂ x *
        ⟪simplexMoesHatGrad T dVals x, enrichedApproxGrad T dVals u uStar x⟫ =
      (∑ i : Fin (d + 1), u i * (simplexPermittivity T dVals ε₁ ε₂ x *
        ⟪simplexMoesHatGrad T dVals x, affineGrad (barycentricCoord T i)⟫)) +
      uStar * (simplexPermittivity T dVals ε₁ ε₂ x *
        ⟪simplexMoesHatGrad T dVals x, simplexMoesHatGrad T dVals x⟫) := fun x ↦ by
    rw [enrichedApproxGrad_apply, inner_add_right, inner_sum, real_inner_smul_right]
    simp_rw [real_inner_smul_right]
    rw [mul_add, Finset.mul_sum]
    congr 1
    · exact Finset.sum_congr rfl fun i _ ↦ by ring
    · ring
  simp_rw [hpt]
  rw [integral_add (integrableOn_finset_sum Finset.univ hint_sum) hint_enr,
    integral_finset_sum Finset.univ hint_sum, integral_const_mul]
  simp only [dotProduct, enrichedElemB_apply, enrichedElemKEnr_def, integral_const_mul]
  congr 1
  · exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  · exact mul_comm _ _

private lemma sum_simplexFace_enrichedApproxGrad
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (dVals : Fin (d + 1) → ℝ) (ε₁ ε₂ : ℝ) (u : Fin (d + 1) → ℝ) (uStar : ℝ) :
    (∑ k : Fin (d + 1),
        ∫ x in simplexFace T k,
          simplexMoesHat T dVals x *
            (simplexPermittivity T dVals ε₁ ε₂ x *
              ⟪enrichedApproxGrad T dVals u uStar x, simplexOutwardNormal T k⟫) ∂μHE[d - 1]) =
      dotProduct (enrichedElemD T dVals ε₁ ε₂) u +
        enrichedElemDEnr T dVals ε₁ ε₂ * uStar := by
  have hface : ∀ k : Fin (d + 1),
      (∫ x in simplexFace T k,
          simplexMoesHat T dVals x *
            (simplexPermittivity T dVals ε₁ ε₂ x *
              ⟪enrichedApproxGrad T dVals u uStar x, simplexOutwardNormal T k⟫) ∂μHE[d - 1]) =
        (∑ i : Fin (d + 1), u i * ∫ x in simplexFace T k,
          simplexMoesHat T dVals x *
            (simplexPermittivity T dVals ε₁ ε₂ x *
              ⟪affineGrad (barycentricCoord T i), simplexOutwardNormal T k⟫) ∂μHE[d - 1]) +
        uStar * ∫ x in simplexFace T k,
          simplexMoesHat T dVals x *
            (simplexPermittivity T dVals ε₁ ε₂ x *
              ⟪simplexMoesHatGrad T dVals x, simplexOutwardNormal T k⟫) ∂μHE[d - 1] := by
    intro k
    have hint_sum : ∀ i ∈ (Finset.univ : Finset (Fin (d + 1))),
        IntegrableOn (fun x ↦ u i * (simplexMoesHat T dVals x *
          (simplexPermittivity T dVals ε₁ ε₂ x *
            ⟪affineGrad (barycentricCoord T i), simplexOutwardNormal T k⟫)))
          (simplexFace T k) μHE[d - 1] := fun i _ ↦
      (integrableOn_enrichedElemD_entry T dVals ε₁ ε₂ i k).const_mul _
    have hint_enr : IntegrableOn (fun x ↦ uStar * (simplexMoesHat T dVals x *
        (simplexPermittivity T dVals ε₁ ε₂ x *
          ⟪simplexMoesHatGrad T dVals x, simplexOutwardNormal T k⟫)))
        (simplexFace T k) μHE[d - 1] :=
      (integrableOn_enrichedElemDEnr_entry T dVals ε₁ ε₂ k).const_mul _
    have hpt : ∀ x : EuclideanSpace ℝ (Fin d),
        simplexMoesHat T dVals x *
          (simplexPermittivity T dVals ε₁ ε₂ x *
            ⟪enrichedApproxGrad T dVals u uStar x, simplexOutwardNormal T k⟫) =
        (∑ i : Fin (d + 1), u i * (simplexMoesHat T dVals x *
          (simplexPermittivity T dVals ε₁ ε₂ x *
            ⟪affineGrad (barycentricCoord T i), simplexOutwardNormal T k⟫))) +
        uStar * (simplexMoesHat T dVals x *
          (simplexPermittivity T dVals ε₁ ε₂ x *
            ⟪simplexMoesHatGrad T dVals x, simplexOutwardNormal T k⟫)) := fun x ↦ by
      rw [enrichedApproxGrad_apply, inner_add_left, sum_inner, real_inner_smul_left]
      simp_rw [real_inner_smul_left]
      rw [mul_add, mul_add, Finset.mul_sum, Finset.mul_sum]
      congr 1
      · exact Finset.sum_congr rfl fun i _ ↦ by ring
      · ring
    simp_rw [hpt]
    rw [integral_add (integrableOn_finset_sum Finset.univ hint_sum) hint_enr,
      integral_finset_sum Finset.univ hint_sum, integral_const_mul]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ integral_const_mul _ _
  simp_rw [hface, Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_comm]
    simp only [dotProduct, enrichedElemD_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  · rw [← Finset.mul_sum, enrichedElemDEnr_def, mul_comm]

private lemma affineMap_eq_innerSL_add (P : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ) :
    (P : EuclideanSpace ℝ (Fin d) → ℝ) = fun x ↦ innerSL ℝ (affineGrad P) x + P 0 := by
  ext x
  have hv := P.map_vadd 0 x
  simp only [vadd_eq_add, add_zero] at hv
  rw [hv, innerSL_apply_apply, inner_affineGrad, add_comm]

private lemma contDiff_affineMap (P : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ) :
    ContDiff ℝ 1 (P : EuclideanSpace ℝ (Fin d) → ℝ) := by
  rw [affineMap_eq_innerSL_add]
  exact (innerSL ℝ (affineGrad P)).contDiff.add contDiff_const

private lemma fderiv_affineMap_apply (P : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ)
    (x q : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (P : EuclideanSpace ℝ (Fin d) → ℝ) x q = ⟪affineGrad P, q⟫ := by
  have hfd : HasFDerivAt (P : EuclideanSpace ℝ (Fin d) → ℝ) (innerSL ℝ (affineGrad P)) x := by
    rw [affineMap_eq_innerSL_add]
    exact (innerSL ℝ (affineGrad P)).hasFDerivAt.add_const (P 0)
  rw [hfd.fderiv, innerSL_apply_apply]

private lemma affineGrad_eq_of_eqOn_open {A L : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ}
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (hne : U.Nonempty)
    (hEq : EqOn A L U) :
    affineGrad A = affineGrad L := by
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hU x₀ hx₀
  ext j
  let y : EuclideanSpace ℝ (Fin d) := x₀ + (δ / 2) • EuclideanSpace.single j (1 : ℝ)
  have hy_ball : y ∈ Metric.ball x₀ δ := by
    have hnorm : ‖EuclideanSpace.single j (1 : ℝ)‖ = 1 := by simp [EuclideanSpace.single]
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (by positivity), hnorm, mul_one]
    exact half_lt_self hδ
  have hy_eq : A y - A x₀ = L y - L x₀ := by rw [hEq (hball hy_ball), hEq hx₀]
  have hA := inner_affineGrad_sub A x₀ y
  have hL := inner_affineGrad_sub L x₀ y
  have hsub : y - x₀ = (δ / 2) • EuclideanSpace.single j (1 : ℝ) :=
    add_sub_cancel_left x₀ ((δ / 2) • EuclideanSpace.single j (1 : ℝ))
  rw [hsub, real_inner_smul_right, EuclideanSpace.inner_single_right, one_mul,
    RCLike.conj_to_real] at hA hL
  have hmul : (δ / 2) * (affineGrad A).ofLp j = (δ / 2) * (affineGrad L).ofLp j := by linarith
  exact mul_left_cancel₀ (by positivity) hmul

private lemma dInterp_neg (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (dVals : Fin (d + 1) → ℝ) :
    dInterp T (-dVals) = -dInterp T dVals := by
  ext x
  simp [dInterp_apply, Finset.sum_neg_distrib]

private lemma affineGrad_dInterp_neg (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (dVals : Fin (d + 1) → ℝ) :
    affineGrad (dInterp T (-dVals)) = -affineGrad (dInterp T dVals) := by
  ext j
  simp [affineGrad_ofLp, dInterp_neg]

private lemma exists_zero_on_closedInterior_of_cut
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) {dVals : Fin (d + 1) → ℝ}
    (hcut : ∃ i₀ i₁, dVals i₀ < 0 ∧ 0 < dVals i₁) :
    ∃ x₀ ∈ T.closedInterior, dInterp T dVals x₀ = 0 := by
  obtain ⟨i₀, i₁, hi₀, hi₁⟩ := hcut
  let t : ℝ := -dVals i₀ / (dVals i₁ - dVals i₀)
  have hden : dVals i₁ - dVals i₀ ≠ 0 := by linarith
  let x₀ : EuclideanSpace ℝ (Fin d) := AffineMap.lineMap (T.points i₀) (T.points i₁) t
  have hx₀_mem : x₀ ∈ T.closedInterior := by
    rw [mem_closedInterior_iff_barycentricCoord_nonneg]
    intro j
    dsimp only [x₀]
    rw [(barycentricCoord T j).apply_lineMap, barycentricCoord_apply_vertex,
      barycentricCoord_apply_vertex, AffineMap.lineMap_apply_ring]
    have ht0 : 0 ≤ t := div_nonneg (by linarith) (by linarith)
    have ht1 : t ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    split_ifs <;> nlinarith
  have hx₀_zero : dInterp T dVals x₀ = 0 := by
    dsimp only [x₀]
    rw [(dInterp T dVals).apply_lineMap, dInterp_apply_vertex, dInterp_apply_vertex,
      AffineMap.lineMap_apply_ring]
    dsimp only [t]; field_simp [hden]; ring
  exact ⟨x₀, hx₀_mem, hx₀_zero⟩

private lemma dInterp_eq_norm_mul_inner_sub
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) (dVals : Fin (d + 1) → ℝ)
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : dInterp T dVals x₀ = 0)
    (x : EuclideanSpace ℝ (Fin d)) :
    let g := affineGrad (dInterp T dVals)
    let n := (‖g‖)⁻¹ • g
    dInterp T dVals x = ‖g‖ * (⟪x, n⟫ - ⟪x₀, n⟫) := by
  intro g n
  by_cases hg : g = 0
  · have hdiff := inner_affineGrad_sub (dInterp T dVals) x₀ x
    rw [show affineGrad (dInterp T dVals) = g from rfl, hg, inner_zero_left, hx₀, sub_zero] at hdiff
    simp [g, hg, ← hdiff]
  · have hgn : ‖g‖ ≠ 0 := norm_ne_zero_iff.mpr hg
    have hdiff := inner_affineGrad_sub (dInterp T dVals) x₀ x
    rw [hx₀, sub_zero] at hdiff
    have hcomm : ⟪x - x₀, g⟫ = ⟪g, x - x₀⟫ := real_inner_comm _ _
    dsimp only [n]
    rw [← inner_sub_left, real_inner_smul_right, hcomm,
      show g = affineGrad (dInterp T dVals) from rfl, ← hdiff, ← mul_assoc,
      mul_inv_cancel₀ hgn, one_mul]

private lemma dInterp_neg_on_simplexFace_of_neg_normal_eq [NeZero d]
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) {dVals : Fin (d + 1) → ℝ}
    (hcut : ∃ i₀ i₁, dVals i₀ < 0 ∧ 0 < dVals i₁) {k₀ : Fin (d + 1)}
    (hk₀ : -((‖affineGrad (dInterp T dVals)‖)⁻¹ • affineGrad (dInterp T dVals)) =
      simplexOutwardNormal T k₀) :
    (∀ j : Fin (d + 1), j ≠ k₀ → dVals j < 0) ∧
      0 < dVals k₀ ∧
      ∀ x ∈ simplexFace T k₀, dInterp T dVals x < 0 := by
  obtain ⟨i₀, i₁, hi₀, hi₁⟩ := hcut
  let g := affineGrad (dInterp T dVals)
  have hg : g ≠ 0 := affineGrad_dInterp_ne_zero_of_cut T ⟨i₀, i₁, hi₀, hi₁⟩
  have hgn_pos : 0 < ‖g‖ := norm_pos_iff.mpr hg
  let α : ℝ := ‖g‖ * simplexAltitude T k₀
  have hα_pos : 0 < α := mul_pos hgn_pos (simplexAltitude_pos T k₀)
  have hg_eq : g = α • affineGrad (barycentricCoord T k₀) := by
    have h1 : (‖g‖)⁻¹ • g = simplexAltitude T k₀ • affineGrad (barycentricCoord T k₀) := by
      have hneg := congrArg Neg.neg hk₀
      rw [simplexOutwardNormal_def, neg_neg, neg_smul, neg_neg] at hneg
      exact hneg
    calc g = ‖g‖ • ((‖g‖)⁻¹ • g) := by rw [smul_smul, mul_inv_cancel₀ hgn_pos.ne', one_smul]
      _ = ‖g‖ • (simplexAltitude T k₀ • affineGrad (barycentricCoord T k₀)) := by rw [h1]
      _ = α • affineGrad (barycentricCoord T k₀) := by rw [smul_smul]
  have hstep : ∀ j : Fin (d + 1), j ≠ k₀ → dVals j = dVals k₀ - α := by
    intro j hjk
    have h1 := inner_affineGrad_sub (dInterp T dVals) (T.points k₀) (T.points j)
    have h2 := inner_affineGrad_sub (barycentricCoord T k₀) (T.points k₀) (T.points j)
    rw [dInterp_apply_vertex, dInterp_apply_vertex,
      show affineGrad (dInterp T dVals) = g from rfl, hg_eq, real_inner_smul_left] at h1
    simp only [barycentricCoord_apply_vertex, ite_true, hjk.symm, ite_false, zero_sub] at h2
    rw [h2] at h1
    linarith
  have hk₀_pos : 0 < dVals k₀ := by
    by_cases h1 : i₁ = k₀
    · rwa [← h1]
    · linarith [hstep i₁ h1]
  have hi₀_ne : i₀ ≠ k₀ := fun h ↦ by linarith [h ▸ hi₀]
  have hj_neg : ∀ j : Fin (d + 1), j ≠ k₀ → dVals j < 0 := fun j hjk ↦ by
    linarith [hstep j hjk, hstep i₀ hi₀_ne]
  refine ⟨hj_neg, hk₀_pos, fun x hx ↦ ?_⟩
  rw [mem_simplexFace_iff] at hx
  have hx_nn := (mem_closedInterior_iff_barycentricCoord_nonneg T x).mp hx.1
  have hsum := sum_barycentricCoord T x
  have hex : ∃ j₀ : Fin (d + 1), barycentricCoord T j₀ x ≠ 0 := by
    by_contra hall
    push Not at hall
    have h0 : ∑ j : Fin (d + 1), barycentricCoord T j x = 0 :=
      Finset.sum_eq_zero fun j _ ↦ hall j
    linarith
  obtain ⟨j₀, hj₀_ne⟩ := hex
  have hj₀_k₀ : j₀ ≠ k₀ := fun h ↦ hj₀_ne (h ▸ hx.2)
  have hj₀_pos : 0 < barycentricCoord T j₀ x := lt_of_le_of_ne (hx_nn j₀) hj₀_ne.symm
  rw [dInterp_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
  have hterm0 : dVals j₀ * barycentricCoord T j₀ x < 0 :=
    mul_neg_of_neg_of_pos (hj_neg j₀ hj₀_k₀) hj₀_pos
  have hrest : ∑ j ∈ Finset.univ.erase j₀, dVals j * barycentricCoord T j x ≤ 0 := by
    refine Finset.sum_nonpos fun j _ ↦ ?_
    by_cases hjk : j = k₀
    · rw [hjk, hx.2, mul_zero]
    · exact mul_nonpos_of_nonpos_of_nonneg (hj_neg j hjk).le (hx_nn j)
  linarith

private lemma cutHyperplaneUnitNormal_spec
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) {dVals : Fin (d + 1) → ℝ}
    (hcut : ∃ i₀ i₁, dVals i₀ < 0 ∧ 0 < dVals i₁) :
    let g := affineGrad (dInterp T dVals)
    let n := (‖g‖)⁻¹ • g
    g ≠ 0 ∧ ‖g‖ ≠ 0 ∧ ‖n‖ = 1 ∧
      volume {x : EuclideanSpace ℝ (Fin d) | dInterp T dVals x = 0} = 0 := by
  obtain ⟨i₀, i₁, hi₀, hi₁⟩ := hcut
  dsimp only
  have hg : affineGrad (dInterp T dVals) ≠ 0 :=
    affineGrad_dInterp_ne_zero_of_cut T ⟨i₀, i₁, hi₀, hi₁⟩
  have hgn : ‖affineGrad (dInterp T dVals)‖ ≠ 0 := norm_ne_zero_iff.mpr hg
  have hn : ‖(‖affineGrad (dInterp T dVals)‖)⁻¹ • affineGrad (dInterp T dVals)‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ hgn]
  obtain ⟨x₀, _, hx₀_zero⟩ := exists_zero_on_closedInterior_of_cut T ⟨i₀, i₁, hi₀, hi₁⟩
  refine ⟨hg, hgn, hn, ?_⟩
  have hsub : {x : EuclideanSpace ℝ (Fin d) | dInterp T dVals x = 0} ⊆
      {x : EuclideanSpace ℝ (Fin d) |
        ⟪x, (‖affineGrad (dInterp T dVals)‖)⁻¹ • affineGrad (dInterp T dVals)⟫ =
          ⟪x₀, (‖affineGrad (dInterp T dVals)‖)⁻¹ • affineGrad (dInterp T dVals)⟫} :=
    fun x hx ↦ by
      have heq := dInterp_eq_norm_mul_inner_sub T dVals hx₀_zero x
      rw [hx, eq_comm, mul_eq_zero, or_iff_right hgn, sub_eq_zero] at heq
      exact heq
  exact measure_mono_null hsub
    (volume_hyperplane_eq_zero _ hn
      ⟪x₀, (‖affineGrad (dInterp T dVals)‖)⁻¹ • affineGrad (dInterp T dVals)⟫)

private lemma euclideanHausdorffMeasure_simplexFace_inter_dInterp_eq_zero [NeZero d]
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) {dVals : Fin (d + 1) → ℝ}
    (hcut : ∃ i₀ i₁, dVals i₀ < 0 ∧ 0 < dVals i₁) (k : Fin (d + 1)) :
    μHE[d - 1] (simplexFace T k ∩ {x | dInterp T dVals x = 0}) = 0 := by
  obtain ⟨i₀, i₁, hi₀, hi₁⟩ := hcut
  let g := affineGrad (dInterp T dVals)
  let n := (‖g‖)⁻¹ • g
  obtain ⟨_, hgn, hn, _⟩ := cutHyperplaneUnitNormal_spec T ⟨i₀, i₁, hi₀, hi₁⟩
  obtain ⟨x₀, _, hx₀_zero⟩ := exists_zero_on_closedInterior_of_cut T ⟨i₀, i₁, hi₀, hi₁⟩
  by_cases hpos : n = simplexOutwardNormal T k
  · have hcutNeg : ∃ a b, (-dVals) a < 0 ∧ 0 < (-dVals) b :=
      ⟨i₁, i₀, neg_lt_zero.mpr hi₁, neg_pos.mpr hi₀⟩
    have hk_neg : -((‖affineGrad (dInterp T (-dVals))‖)⁻¹ •
        affineGrad (dInterp T (-dVals))) = simplexOutwardNormal T k := by
      rw [affineGrad_dInterp_neg, norm_neg, smul_neg, neg_neg]
      exact hpos
    have hlt := (dInterp_neg_on_simplexFace_of_neg_normal_eq T hcutNeg hk_neg).2.2
    have hempty : simplexFace T k ∩ {x | dInterp T dVals x = 0} = ∅ := by
      refine eq_empty_of_forall_notMem fun x ⟨hxF, hx0⟩ ↦ ?_
      have h1 := hlt x hxF
      have h2 : dInterp T (-dVals) x = -dInterp T dVals x :=
        DFunLike.congr_fun (dInterp_neg T dVals) x
      rw [h2, hx0, neg_zero] at h1
      exact lt_irrefl 0 h1
    simp only [hempty, measure_empty]
  · by_cases hneg : n = -simplexOutwardNormal T k
    · have hk_neg : -n = simplexOutwardNormal T k := by rw [hneg, neg_neg]
      have hlt := (dInterp_neg_on_simplexFace_of_neg_normal_eq T ⟨i₀, i₁, hi₀, hi₁⟩ hk_neg).2.2
      have hempty : simplexFace T k ∩ {x | dInterp T dVals x = 0} = ∅ :=
        eq_empty_of_forall_notMem fun x ⟨hxF, hx0⟩ ↦ (hlt x hxF).ne hx0
      simp only [hempty, measure_empty]
    · have hsub : simplexFace T k ∩ {x | dInterp T dVals x = 0} ⊆
          {x : EuclideanSpace ℝ (Fin d) | ⟪x, n⟫ = ⟪x₀, n⟫} ∩
            {x : EuclideanSpace ℝ (Fin d) |
              ⟪x, simplexOutwardNormal T k⟫ = simplexFacetThreshold T k} := by
        intro x ⟨hxF, hx0⟩
        refine ⟨?_, ?_⟩
        · have heq := dInterp_eq_norm_mul_inner_sub T dVals hx₀_zero x
          rw [hx0, eq_comm, mul_eq_zero, or_iff_right hgn, sub_eq_zero] at heq
          exact heq
        · rw [simplexFace_eq_polyhedronFacet, TauCeti.mem_polyhedronFacet_iff] at hxF
          exact hxF.2
      have hnull := TauCeti.euclideanHausdorffMeasure_inter_hyperplanes_eq_zero hn
        (norm_simplexOutwardNormal T k) hpos hneg ⟪x₀, n⟫ (simplexFacetThreshold T k)
      rw [finrank_euclideanSpace_fin] at hnull
      exact measure_mono_null hsub hnull

private lemma exists_cutSimplexPosPresentation [NeZero d]
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    {dVals : Fin (d + 1) → ℝ} (hcut : ∃ i₀ i₁, dVals i₀ < 0 ∧ 0 < dVals i₁) :
    let g := affineGrad (dInterp T dVals)
    let n := (‖g‖)⁻¹ • g
    ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι)
      (ν : ι → EuclideanSpace ℝ (Fin d)) (c : ι → ℝ) (i₀ : ι),
      (∀ i, ‖ν i‖ = 1) ∧
      (Pairwise fun i j ↦ ν i ≠ ν j) ∧
      IsBounded (TauCeti.openPolyhedron ν c) ∧
      TauCeti.openPolyhedron ν c = interior T.closedInterior ∩ {x | 0 < dInterp T dVals x} ∧
      ν i₀ = -n ∧
      TauCeti.polyhedronFacet ν c i₀ = T.closedInterior ∩ {x | dInterp T dVals x = 0} ∧
      ∀ (w : EuclideanSpace ℝ (Fin d) → ℝ) (q : EuclideanSpace ℝ (Fin d)),
        (∑ i ∈ Finset.univ.erase i₀, ⟪q, ν i⟫ *
          ∫ x in TauCeti.polyhedronFacet ν c i, w x ∂μHE[d - 1]) =
        ∑ k : Fin (d + 1), ∫ x in simplexFace T k ∩ {x | 0 ≤ dInterp T dVals x},
          w x * ⟪q, simplexOutwardNormal T k⟫ ∂μHE[d - 1] := by
  classical
  intro g n
  obtain ⟨ia, ib, hia, hib⟩ := hcut
  have hg : g ≠ 0 := affineGrad_dInterp_ne_zero_of_cut T ⟨ia, ib, hia, hib⟩
  have hgn_pos : 0 < ‖g‖ := norm_pos_iff.mpr hg
  have hn : ‖n‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ hgn_pos.ne']
  obtain ⟨x₀, hx₀_mem, hx₀_zero⟩ := exists_zero_on_closedInterior_of_cut T ⟨ia, ib, hia, hib⟩
  have hpos_iff : ∀ x, 0 < dInterp T dVals x ↔ ⟪x, -n⟫ < -⟪x₀, n⟫ := fun x ↦ by
    rw [dInterp_eq_norm_mul_inner_sub T dVals hx₀_zero x, mul_pos_iff_of_pos_left hgn_pos,
      inner_neg_right]
    constructor <;> intro h <;> linarith
  have hnn_iff : ∀ x, 0 ≤ dInterp T dVals x ↔ ⟪x, -n⟫ ≤ -⟪x₀, n⟫ := fun x ↦ by
    rw [dInterp_eq_norm_mul_inner_sub T dVals hx₀_zero x, mul_nonneg_iff_of_pos_left hgn_pos,
      inner_neg_right]
    constructor <;> intro h <;> linarith
  have hzero_iff : ∀ x, dInterp T dVals x = 0 ↔ ⟪x, -n⟫ = -⟪x₀, n⟫ := fun x ↦ by
    rw [dInterp_eq_norm_mul_inner_sub T dVals hx₀_zero x, mul_eq_zero, or_iff_right hgn_pos.ne',
      inner_neg_right]
    constructor <;> intro h <;> linarith
  have hne_open : (interior T.closedInterior ∩ {x | 0 < dInterp T dVals x}).Nonempty := by
    have hU_open : IsOpen {x : EuclideanSpace ℝ (Fin d) | 0 < dInterp T dVals x} :=
      isOpen_lt continuous_const (dInterp T dVals).continuous_of_finiteDimensional
    have hib_mem : T.points ib ∈ {x : EuclideanSpace ℝ (Fin d) | 0 < dInterp T dVals x} := by
      rw [mem_ofPred_eq, dInterp_apply_vertex]; exact hib
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hU_open (T.points ib) hib_mem
    have hpt_cl : T.points ib ∈ closure (interior T.closedInterior) := by
      rw [closure_interior_closedInterior, mem_closedInterior_iff_barycentricCoord_nonneg]
      intro j; rw [barycentricCoord_apply_vertex]; split_ifs <;> norm_num
    obtain ⟨y, hy_int, hy_dist⟩ := Metric.mem_closure_iff.mp hpt_cl δ hδ
    exact ⟨y, hy_int, hball (Metric.mem_ball.mpr (by simpa [dist_comm] using hy_dist))⟩
  by_cases hmem : ∃ k₀ : Fin (d + 1), simplexOutwardNormal T k₀ = -n
  · obtain ⟨k₀, hk₀⟩ := hmem
    let c : Fin (d + 1) → ℝ := fun k ↦ if k = k₀ then -⟪x₀, n⟫ else simplexFacetThreshold T k
    have hprops := dInterp_neg_on_simplexFace_of_neg_normal_eq T ⟨ia, ib, hia, hib⟩ hk₀.symm
    have hlt_thresh : -⟪x₀, n⟫ < simplexFacetThreshold T k₀ := by
      have hx₀_not_face : x₀ ∉ simplexFace T k₀ := fun h ↦ (hprops.2.2 x₀ h).ne hx₀_zero
      rw [mem_simplexFace_iff, not_and] at hx₀_not_face
      have hx₀_pos : 0 < barycentricCoord T k₀ x₀ :=
        lt_of_le_of_ne ((mem_closedInterior_iff_barycentricCoord_nonneg T x₀).mp hx₀_mem k₀)
          (Ne.symm (hx₀_not_face hx₀_mem))
      have hin := (barycentricCoord_pos_iff_inner_lt T k₀ x₀).mp hx₀_pos
      rwa [hk₀, inner_neg_right] at hin
    have hOpen : TauCeti.openPolyhedron (simplexOutwardNormal T) c =
        interior T.closedInterior ∩ {x | 0 < dInterp T dVals x} := by
      ext x
      rw [TauCeti.mem_openPolyhedron_iff, mem_inter_iff,
        interior_closedInterior_eq_openPolyhedron, TauCeti.mem_openPolyhedron_iff,
        mem_ofPred_eq, hpos_iff]
      constructor
      · intro hx
        refine ⟨fun k ↦ ?_, ?_⟩
        · by_cases hkk₀ : k = k₀
          · subst hkk₀
            have hxk : ⟪x, simplexOutwardNormal T k⟫ < -⟪x₀, n⟫ := by
              have h := hx k
              dsimp only [c] at h
              simpa only [ite_true] using h
            exact hxk.trans hlt_thresh
          · have h := hx k
            dsimp only [c] at h
            simpa only [hkk₀, ite_false] using h
        · rw [← hk₀]
          have h := hx k₀
          dsimp only [c] at h
          simpa only [ite_true] using h
      · rintro ⟨hxT, hxH⟩ k
        by_cases hkk₀ : k = k₀
        · subst hkk₀
          dsimp only [c]
          simp only [ite_true]
          rwa [hk₀]
        · dsimp only [c]
          simp only [hkk₀, ite_false]
          exact hxT k
    have hClosed : TauCeti.closedPolyhedron (simplexOutwardNormal T) c =
        T.closedInterior ∩ {x | 0 ≤ dInterp T dVals x} := by
      ext x
      rw [TauCeti.mem_closedPolyhedron_iff, mem_inter_iff, closedInterior_eq_closedPolyhedron,
        TauCeti.mem_closedPolyhedron_iff, mem_ofPred_eq, hnn_iff]
      constructor
      · intro hx
        refine ⟨fun k ↦ ?_, ?_⟩
        · by_cases hkk₀ : k = k₀
          · subst hkk₀
            have hxk : ⟪x, simplexOutwardNormal T k⟫ ≤ -⟪x₀, n⟫ := by
              have h := hx k
              dsimp only [c] at h
              simpa only [ite_true] using h
            exact hxk.trans hlt_thresh.le
          · have h := hx k
            dsimp only [c] at h
            simpa only [hkk₀, ite_false] using h
        · rw [← hk₀]
          have h := hx k₀
          dsimp only [c] at h
          simpa only [ite_true] using h
      · rintro ⟨hxT, hxH⟩ k
        by_cases hkk₀ : k = k₀
        · subst hkk₀
          dsimp only [c]
          simp only [ite_true]
          rwa [hk₀]
        · dsimp only [c]
          simp only [hkk₀, ite_false]
          exact hxT k
    have hne_poly : (TauCeti.openPolyhedron (simplexOutwardNormal T) c).Nonempty :=
      hOpen ▸ hne_open
    have hbdd : IsBounded (TauCeti.openPolyhedron (simplexOutwardNormal T) c) :=
      (isBounded_interior_closedInterior T).subset (hOpen ▸ inter_subset_left)
    have hFacet0 : TauCeti.polyhedronFacet (simplexOutwardNormal T) c k₀ =
        T.closedInterior ∩ {x | dInterp T dVals x = 0} := by
      rw [TauCeti.polyhedronFacet_eq_closedPolyhedron_inter hne_poly, hClosed]
      ext x
      simp only [mem_inter_iff, TauCeti.mem_polyhedronHyperplane_iff, mem_ofPred_eq,
        hzero_iff, hnn_iff, hk₀, c, ite_true]
      exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, le_of_eq h.2⟩, h.2⟩⟩
    refine ⟨Fin (d + 1), inferInstance, inferInstance, simplexOutwardNormal T, c, k₀,
      norm_simplexOutwardNormal T, pairwise_ne_simplexOutwardNormal T, hbdd, hOpen, hk₀, hFacet0,
      fun w q ↦ ?_⟩
    have hk₀_empty : simplexFace T k₀ ∩ {x | 0 ≤ dInterp T dVals x} = ∅ :=
      eq_empty_of_forall_notMem fun x ⟨hxF, hx_nn⟩ ↦ not_le.mpr (hprops.2.2 x hxF) hx_nn
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k₀), hk₀_empty,
      Measure.restrict_empty, integral_zero_measure, zero_add]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkk₀ : k ≠ k₀ := Finset.ne_of_mem_erase hk
    have hFacet_k : TauCeti.polyhedronFacet (simplexOutwardNormal T) c k =
        simplexFace T k ∩ {x | 0 ≤ dInterp T dVals x} := by
      rw [TauCeti.polyhedronFacet_eq_closedPolyhedron_inter hne_poly, hClosed,
        simplexFace_eq_polyhedronFacet,
        TauCeti.polyhedronFacet_eq_closedPolyhedron_inter
          (interior_closedInterior_eq_openPolyhedron T ▸ nonempty_interior_closedInterior T),
        ← closedInterior_eq_closedPolyhedron]
      ext x
      simp only [mem_inter_iff, TauCeti.mem_polyhedronHyperplane_iff, c, hkk₀, ite_false]
      tauto
    rw [hFacet_k, ← integral_const_mul]
    refine setIntegral_congr_fun
      ((measurableSet_simplexFace T k).inter
        (isClosed_le continuous_const
          (dInterp T dVals).continuous_of_finiteDimensional).measurableSet)
      fun x _ ↦ mul_comm _ _
  · let ν : Option (Fin (d + 1)) → EuclideanSpace ℝ (Fin d) :=
      fun o ↦ Option.elim o (-n) (simplexOutwardNormal T)
    let c : Option (Fin (d + 1)) → ℝ :=
      fun o ↦ Option.elim o (-⟪x₀, n⟫) (simplexFacetThreshold T)
    have hν : ∀ i, ‖ν i‖ = 1 := fun i ↦ by
      rcases i with _ | k
      · simp [ν, norm_neg, hn]
      · simp [ν, norm_simplexOutwardNormal]
    have hdist : Pairwise fun i j ↦ ν i ≠ ν j := by
      intro i j hij
      rcases i with _ | k₁ <;> rcases j with _ | k₂
      · exact absurd rfl hij
      · exact fun h ↦ hmem ⟨k₂, h.symm⟩
      · exact fun h ↦ hmem ⟨k₁, h⟩
      · exact pairwise_ne_simplexOutwardNormal T fun h ↦ hij (congrArg some h)
    have hOpen : TauCeti.openPolyhedron ν c =
        interior T.closedInterior ∩ {x | 0 < dInterp T dVals x} := by
      ext x
      rw [TauCeti.mem_openPolyhedron_iff, Option.forall, mem_inter_iff,
        interior_closedInterior_eq_openPolyhedron, TauCeti.mem_openPolyhedron_iff,
        mem_ofPred_eq, hpos_iff]
      simp only [ν, c, Option.elim_none, Option.elim_some]
      tauto
    have hClosed : TauCeti.closedPolyhedron ν c =
        T.closedInterior ∩ {x | 0 ≤ dInterp T dVals x} := by
      ext x
      rw [TauCeti.mem_closedPolyhedron_iff, Option.forall, mem_inter_iff,
        closedInterior_eq_closedPolyhedron, TauCeti.mem_closedPolyhedron_iff,
        mem_ofPred_eq, hnn_iff]
      simp only [ν, c, Option.elim_none, Option.elim_some]
      tauto
    have hne_poly : (TauCeti.openPolyhedron ν c).Nonempty := hOpen ▸ hne_open
    have hbdd : IsBounded (TauCeti.openPolyhedron ν c) :=
      (isBounded_interior_closedInterior T).subset (hOpen ▸ inter_subset_left)
    have hFacet0 : TauCeti.polyhedronFacet ν c none =
        T.closedInterior ∩ {x | dInterp T dVals x = 0} := by
      rw [TauCeti.polyhedronFacet_eq_closedPolyhedron_inter hne_poly, hClosed]
      ext x
      simp only [mem_inter_iff, TauCeti.mem_polyhedronHyperplane_iff, mem_ofPred_eq,
        hzero_iff, hnn_iff]
      dsimp only [ν, c]
      rw [Option.elim_none, Option.elim_none]
      exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, le_of_eq h.2⟩, h.2⟩⟩
    refine ⟨Option (Fin (d + 1)), inferInstance, inferInstance, ν, c, none,
      hν, hdist, hbdd, hOpen, rfl, hFacet0, fun w q ↦ ?_⟩
    have hsum_opt : (∑ i ∈ Finset.univ.erase (none : Option (Fin (d + 1))),
          ⟪q, ν i⟫ * ∫ x in TauCeti.polyhedronFacet ν c i, w x ∂μHE[d - 1]) =
        ∑ k : Fin (d + 1),
          ⟪q, simplexOutwardNormal T k⟫ *
            ∫ x in TauCeti.polyhedronFacet ν c (some k), w x ∂μHE[d - 1] := by
      have h1 := Finset.add_sum_erase Finset.univ
        (fun i : Option (Fin (d + 1)) ↦
          ⟪q, ν i⟫ * ∫ x in TauCeti.polyhedronFacet ν c i, w x ∂μHE[d - 1])
        (Finset.mem_univ (none : Option (Fin (d + 1))))
      rw [Fintype.sum_option] at h1
      exact add_left_cancel h1
    rw [hsum_opt]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hFacet_k : TauCeti.polyhedronFacet ν c (some k) =
        simplexFace T k ∩ {x | 0 ≤ dInterp T dVals x} := by
      rw [TauCeti.polyhedronFacet_eq_closedPolyhedron_inter hne_poly, hClosed,
        simplexFace_eq_polyhedronFacet,
        TauCeti.polyhedronFacet_eq_closedPolyhedron_inter
          (interior_closedInterior_eq_openPolyhedron T ▸ nonempty_interior_closedInterior T),
        ← closedInterior_eq_closedPolyhedron]
      ext x
      simp only [mem_inter_iff, TauCeti.mem_polyhedronHyperplane_iff, ν, c, Option.elim_some]
      tauto
    rw [hFacet_k, ← integral_const_mul]
    refine setIntegral_congr_fun
      ((measurableSet_simplexFace T k).inter
        (isClosed_le continuous_const
          (dInterp T dVals).continuous_of_finiteDimensional).measurableSet)
      fun x _ ↦ mul_comm _ _

/-- **Simplicial interface Gauss–Green flux-balance identity**: on any cut `d`-simplex `T`
(`d ≥ 1`), for any constant subdomain fluxes `(qPlus, qMinus)` with continuous normal component
across the zero-level-set hyperplane (`⟪qPlus - qMinus, affineGrad (dInterp T dVals)⟫ = 0`), the
sum of bulk inner products with `simplexMoesHatPosGrad` and `simplexMoesHatNegGrad` equals the
boundary facet integral of `simplexMoesHat` against the piecewise normal flux. -/
theorem simplexMoesHat_cutFlux_balance [NeZero d]
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    {dVals : Fin (d + 1) → ℝ} (hcut : ∃ i₀ i₁, dVals i₀ < 0 ∧ 0 < dVals i₁)
    {qPlus qMinus : EuclideanSpace ℝ (Fin d)}
    (hFlux : ⟪qPlus - qMinus, affineGrad (dInterp T dVals)⟫ = 0) :
    (∫ _x in {x ∈ T.closedInterior | 0 ≤ dInterp T dVals x},
        ⟪simplexMoesHatPosGrad T dVals, qPlus⟫) +
      (∫ _x in {x ∈ T.closedInterior | dInterp T dVals x ≤ 0},
        ⟪simplexMoesHatNegGrad T dVals, qMinus⟫) =
      ∑ k : Fin (d + 1), ∫ x in simplexFace T k,
        simplexMoesHat T dVals x *
          (if 0 ≤ dInterp T dVals x then ⟪qPlus, simplexOutwardNormal T k⟫
           else ⟪qMinus, simplexOutwardNormal T k⟫) ∂μHE[d - 1] := by
  obtain ⟨i₀, i₁, hi₀, hi₁⟩ := hcut
  let g := affineGrad (dInterp T dVals)
  have hg : g ≠ 0 := affineGrad_dInterp_ne_zero_of_cut T ⟨i₀, i₁, hi₀, hi₁⟩
  have hgn : ‖g‖ ≠ 0 := norm_ne_zero_iff.mpr hg
  let n := (‖g‖)⁻¹ • g
  have hn : ‖n‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ hgn]
  obtain ⟨x₀, _, hx₀_zero⟩ := exists_zero_on_closedInterior_of_cut T ⟨i₀, i₁, hi₀, hi₁⟩
  have hzero_null : volume {x : EuclideanSpace ℝ (Fin d) | dInterp T dVals x = 0} = 0 := by
    have hsub : {x : EuclideanSpace ℝ (Fin d) | dInterp T dVals x = 0} ⊆
        {x : EuclideanSpace ℝ (Fin d) | ⟪x, n⟫ = ⟪x₀, n⟫} := fun x hx ↦ by
      have heq := dInterp_eq_norm_mul_inner_sub T dVals hx₀_zero x
      rw [hx, eq_comm, mul_eq_zero, or_iff_right hgn, sub_eq_zero] at heq
      exact heq
    exact measure_mono_null hsub (volume_hyperplane_eq_zero n hn ⟪x₀, n⟫)
  obtain ⟨ιPlus, _, _, νPlus, cPlus, iPlus, hνPlus, hdistPlus, hbddPlus, hOpenPlus, hNormPlus,
    hFacetPlus, hSumPlus⟩ := exists_cutSimplexPosPresentation T ⟨i₀, i₁, hi₀, hi₁⟩
  have hcutNeg : ∃ a b, (-dVals) a < 0 ∧ 0 < (-dVals) b :=
    ⟨i₁, i₀, neg_lt_zero.mpr hi₁, neg_pos.mpr hi₀⟩
  obtain ⟨ιMinus, _, _, νMinus, cMinus, iMinus, hνMinus, hdistMinus, hbddMinus, hOpenMinus,
    hNormMinus, hFacetMinus, hSumMinus⟩ := exists_cutSimplexPosPresentation T hcutNeg
  have hggPlus := TauCeti.setIntegral_openPolyhedron_fderiv_apply hνPlus hdistPlus cPlus hbddPlus
    (contDiff_affineMap (simplexMoesHatPosAffine T dVals)) qPlus
  have hggMinus := TauCeti.setIntegral_openPolyhedron_fderiv_apply hνMinus hdistMinus cMinus
    hbddMinus (contDiff_affineMap (simplexMoesHatNegAffine T dVals)) qMinus
  rw [finrank_euclideanSpace_fin,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ iPlus), hSumPlus] at hggPlus
  rw [finrank_euclideanSpace_fin,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ iMinus), hSumMinus] at hggMinus
  have hbulkPlus : (∫ x in TauCeti.openPolyhedron νPlus cPlus,
        fderiv ℝ (simplexMoesHatPosAffine T dVals) x qPlus) =
      ∫ x in {x ∈ T.closedInterior | 0 ≤ dInterp T dVals x},
        ⟪simplexMoesHatPosGrad T dVals, qPlus⟫ := by
    have hae : TauCeti.openPolyhedron νPlus cPlus =ᵐ[volume]
        {x ∈ T.closedInterior | 0 ≤ dInterp T dVals x} := by
      rw [hOpenPlus, ae_eq_set]
      refine ⟨?_, ?_⟩
      · refine measure_mono_null (fun x ⟨hx1, hx2⟩ ↦ ?_) (measure_empty (μ := volume))
        have hx1_lt : 0 < dInterp T dVals x := mem_ofPred_eq.mp hx1.2
        exact absurd ⟨interior_subset hx1.1, hx1_lt.le⟩ hx2
      · refine measure_mono_null (fun x ⟨hx1, hx2⟩ ↦ ?_)
          (measure_union_null (volume_frontier_closedInterior_eq_zero T) hzero_null)
        by_cases hx_int : x ∈ interior T.closedInterior
        · have hx1_nn : 0 ≤ dInterp T dVals x := mem_ofPred_eq.mp hx1.2
          exact Or.inr (le_antisymm (not_lt.mp fun hlt ↦ hx2 ⟨hx_int, hlt⟩) hx1_nn)
        · exact Or.inl ⟨subset_closure hx1.1, hx_int⟩
    rw [setIntegral_congr_set hae]
    refine setIntegral_congr_fun
      ((isClosed_closedInterior T).measurableSet.inter
        (isClosed_le continuous_const
          (dInterp T dVals).continuous_of_finiteDimensional).measurableSet)
      fun x _ ↦ ?_
    rw [fderiv_affineMap_apply, simplexMoesHatPosGrad_def]
  have hbulkMinus : (∫ x in TauCeti.openPolyhedron νMinus cMinus,
        fderiv ℝ (simplexMoesHatNegAffine T dVals) x qMinus) =
      ∫ x in {x ∈ T.closedInterior | dInterp T dVals x ≤ 0},
        ⟪simplexMoesHatNegGrad T dVals, qMinus⟫ := by
    have hae : TauCeti.openPolyhedron νMinus cMinus =ᵐ[volume]
        {x ∈ T.closedInterior | dInterp T dVals x ≤ 0} := by
      rw [hOpenMinus, ae_eq_set]
      refine ⟨?_, ?_⟩
      · refine measure_mono_null (fun x ⟨hx1, hx2⟩ ↦ ?_) (measure_empty (μ := volume))
        have hlt : dInterp T dVals x < 0 := by
          have h := mem_ofPred_eq.mp hx1.2
          rw [DFunLike.congr_fun (dInterp_neg T dVals) x] at h
          exact neg_pos.mp h
        exact absurd ⟨interior_subset hx1.1, hlt.le⟩ hx2
      · refine measure_mono_null (fun x ⟨hx1, hx2⟩ ↦ ?_)
          (measure_union_null (volume_frontier_closedInterior_eq_zero T) hzero_null)
        by_cases hx_int : x ∈ interior T.closedInterior
        · have hx1_le : dInterp T dVals x ≤ 0 := mem_ofPred_eq.mp hx1.2
          refine Or.inr (le_antisymm hx1_le (not_lt.mp fun hlt ↦ hx2 ⟨hx_int, ?_⟩))
          rw [mem_ofPred_eq, DFunLike.congr_fun (dInterp_neg T dVals) x]
          exact neg_pos.mpr hlt
        · exact Or.inl ⟨subset_closure hx1.1, hx_int⟩
    rw [setIntegral_congr_set hae]
    refine setIntegral_congr_fun
      ((isClosed_closedInterior T).measurableSet.inter
        (isClosed_le (dInterp T dVals).continuous_of_finiteDimensional
          continuous_const).measurableSet)
      fun x _ ↦ ?_
    rw [fderiv_affineMap_apply, simplexMoesHatNegGrad_def]
  have hΓ_eq : (∫ x in TauCeti.polyhedronFacet νPlus cPlus iPlus,
        simplexMoesHatPosAffine T dVals x ∂μHE[d - 1]) =
      ∫ x in TauCeti.polyhedronFacet νMinus cMinus iMinus,
        simplexMoesHatNegAffine T dVals x ∂μHE[d - 1] := by
    have hF_eq : TauCeti.polyhedronFacet νMinus cMinus iMinus =
        TauCeti.polyhedronFacet νPlus cPlus iPlus := by
      rw [hFacetMinus, hFacetPlus]
      ext x
      simp only [mem_inter_iff, mem_ofPred_eq, DFunLike.congr_fun (dInterp_neg T dVals) x]
      exact and_congr_right fun _ ↦ neg_eq_zero
    rw [hF_eq]
    refine setIntegral_congr_fun (TauCeti.measurableSet_polyhedronFacet νPlus cPlus iPlus)
      fun x hx ↦ ?_
    rw [hFacetPlus] at hx
    have hx0 : dInterp T dVals x = 0 := hx.2
    rw [simplexMoesHatPosAffine_apply, simplexMoesHatNegAffine_apply, hx0, sub_zero, add_zero]
  have hΓ_cancel : ⟪qPlus, νPlus iPlus⟫ *
      (∫ x in TauCeti.polyhedronFacet νPlus cPlus iPlus,
        simplexMoesHatPosAffine T dVals x ∂μHE[d - 1]) +
      ⟪qMinus, νMinus iMinus⟫ *
      (∫ x in TauCeti.polyhedronFacet νMinus cMinus iMinus,
        simplexMoesHatNegAffine T dVals x ∂μHE[d - 1]) = 0 := by
    have hNormMinus' : νMinus iMinus = n := by
      rw [hNormMinus, affineGrad_dInterp_neg, norm_neg, smul_neg, neg_neg]
    have hqn : ⟪qPlus, n⟫ = ⟪qMinus, n⟫ := by
      have h1 : ⟪qPlus - qMinus, n⟫ = 0 := by
        dsimp only [n, g]
        rw [real_inner_smul_right, hFlux, mul_zero]
      rw [inner_sub_left, sub_eq_zero] at h1
      exact h1
    rw [← hΓ_eq, hNormPlus, hNormMinus', inner_neg_right, hqn]
    ring
  have hsum_combine :
      (∑ k : Fin (d + 1), ∫ x in simplexFace T k ∩ {x | 0 ≤ dInterp T dVals x},
          simplexMoesHatPosAffine T dVals x * ⟪qPlus, simplexOutwardNormal T k⟫ ∂μHE[d - 1]) +
        (∑ k : Fin (d + 1), ∫ x in simplexFace T k ∩ {x | 0 ≤ dInterp T (-dVals) x},
          simplexMoesHatNegAffine T dVals x * ⟪qMinus, simplexOutwardNormal T k⟫ ∂μHE[d - 1]) =
      ∑ k : Fin (d + 1), ∫ x in simplexFace T k,
        simplexMoesHat T dVals x *
          (if 0 ≤ dInterp T dVals x then ⟪qPlus, simplexOutwardNormal T k⟫
           else ⟪qMinus, simplexOutwardNormal T k⟫) ∂μHE[d - 1] := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hmeas_pos : MeasurableSet {x : EuclideanSpace ℝ (Fin d) | 0 ≤ dInterp T dVals x} :=
      (isClosed_le continuous_const
        (dInterp T dVals).continuous_of_finiteDimensional).measurableSet
    have hmeas_neg : MeasurableSet {x : EuclideanSpace ℝ (Fin d) | dInterp T dVals x < 0} :=
      (isOpen_lt (dInterp T dVals).continuous_of_finiteDimensional continuous_const).measurableSet
    have hp : (∫ x in simplexFace T k ∩ {x | 0 ≤ dInterp T dVals x},
          simplexMoesHatPosAffine T dVals x * ⟪qPlus, simplexOutwardNormal T k⟫ ∂μHE[d - 1]) =
        ∫ x in simplexFace T k ∩ {x | 0 ≤ dInterp T dVals x},
          simplexMoesHat T dVals x * ⟪qPlus, simplexOutwardNormal T k⟫ ∂μHE[d - 1] :=
      setIntegral_congr_fun ((measurableSet_simplexFace T k).inter hmeas_pos) fun x hx ↦ by
        rw [simplexMoesHat_eq_posAffine T dVals hx.2]
    have hm : (∫ x in simplexFace T k ∩ {x | 0 ≤ dInterp T (-dVals) x},
          simplexMoesHatNegAffine T dVals x * ⟪qMinus, simplexOutwardNormal T k⟫ ∂μHE[d - 1]) =
        ∫ x in simplexFace T k ∩ {x | dInterp T dVals x < 0},
          simplexMoesHat T dVals x * ⟪qMinus, simplexOutwardNormal T k⟫ ∂μHE[d - 1] := by
      have hset_eq : simplexFace T k ∩ {x | 0 ≤ dInterp T (-dVals) x} =
          simplexFace T k ∩ {x | dInterp T dVals x ≤ 0} := by
        ext x
        simp only [mem_inter_iff, mem_ofPred_eq, DFunLike.congr_fun (dInterp_neg T dVals) x]
        exact and_congr_right fun _ ↦ neg_nonneg
      have hcongr_neg : (∫ x in simplexFace T k ∩ {x | dInterp T dVals x ≤ 0},
            simplexMoesHatNegAffine T dVals x * ⟪qMinus, simplexOutwardNormal T k⟫ ∂μHE[d - 1]) =
          ∫ x in simplexFace T k ∩ {x | dInterp T dVals x ≤ 0},
            simplexMoesHat T dVals x * ⟪qMinus, simplexOutwardNormal T k⟫ ∂μHE[d - 1] :=
        setIntegral_congr_fun
          ((measurableSet_simplexFace T k).inter
            (isClosed_le (dInterp T dVals).continuous_of_finiteDimensional
              continuous_const).measurableSet)
          fun x hx ↦ by rw [simplexMoesHat_eq_negAffine T dVals hx.2]
      have hnull_k := euclideanHausdorffMeasure_simplexFace_inter_dInterp_eq_zero T
        ⟨i₀, i₁, hi₀, hi₁⟩ k
      have hae_k : (simplexFace T k ∩ {x | dInterp T dVals x ≤ 0}) =ᵐ[μHE[d - 1]]
          (simplexFace T k ∩ {x | dInterp T dVals x < 0}) := by
        rw [ae_eq_set]
        refine ⟨?_, ?_⟩
        · refine measure_mono_null (fun x ⟨hx1, hx2⟩ ↦ ?_) hnull_k
          exact ⟨hx1.1, le_antisymm hx1.2 (not_lt.mp fun hlt ↦ hx2 ⟨hx1.1, hlt⟩)⟩
        · exact measure_mono_null
            (fun x ⟨hx1, hx2⟩ ↦ absurd ⟨hx1.1, (mem_ofPred_eq.mp hx1.2).le⟩ hx2)
            (measure_empty (μ := μHE[d - 1]))
      rw [hset_eq, hcongr_neg, setIntegral_congr_set hae_k]
    rw [hp, hm]
    let F : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦
      simplexMoesHat T dVals x *
        (if 0 ≤ dInterp T dVals x then ⟪qPlus, simplexOutwardNormal T k⟫
         else ⟪qMinus, simplexOutwardNormal T k⟫)
    have hF_int : IntegrableOn F (simplexFace T k) μHE[d - 1] := by
      have heq : F = fun x ↦ if 0 ≤ dInterp T dVals x
          then simplexMoesHat T dVals x * ⟪qPlus, simplexOutwardNormal T k⟫
          else simplexMoesHat T dVals x * ⟪qMinus, simplexOutwardNormal T k⟫ := by
        ext x; dsimp only [F]; split_ifs <;> rfl
      rw [heq]
      exact integrableOn_ite_dInterp_simplexFace T dVals k
        ((continuous_simplexMoesHat T dVals).mul continuous_const)
        ((continuous_simplexMoesHat T dVals).mul continuous_const)
    have hsplit_set : simplexFace T k =
        (simplexFace T k ∩ {x | 0 ≤ dInterp T dVals x}) ∪
          (simplexFace T k ∩ {x | dInterp T dVals x < 0}) := by
      ext x
      simp only [mem_union, mem_inter_iff, mem_ofPred_eq]
      rcases le_or_gt 0 (dInterp T dVals x) with h | h <;> tauto
    have hdisj : Disjoint (simplexFace T k ∩ {x | 0 ≤ dInterp T dVals x})
        (simplexFace T k ∩ {x | dInterp T dVals x < 0}) :=
      Set.disjoint_left.mpr fun x hx1 hx2 ↦
        not_lt.mpr (mem_ofPred_eq.mp hx1.2) (mem_ofPred_eq.mp hx2.2)
    have hp' : (∫ x in simplexFace T k ∩ {x | 0 ≤ dInterp T dVals x},
          simplexMoesHat T dVals x * ⟪qPlus, simplexOutwardNormal T k⟫ ∂μHE[d - 1]) =
        ∫ x in simplexFace T k ∩ {x | 0 ≤ dInterp T dVals x}, F x ∂μHE[d - 1] :=
      setIntegral_congr_fun ((measurableSet_simplexFace T k).inter hmeas_pos) fun x hx ↦ by
        have hx_nn : 0 ≤ dInterp T dVals x := mem_ofPred_eq.mp hx.2
        simp only [F, hx_nn, ite_true]
    have hm' : (∫ x in simplexFace T k ∩ {x | dInterp T dVals x < 0},
          simplexMoesHat T dVals x * ⟪qMinus, simplexOutwardNormal T k⟫ ∂μHE[d - 1]) =
        ∫ x in simplexFace T k ∩ {x | dInterp T dVals x < 0}, F x ∂μHE[d - 1] :=
      setIntegral_congr_fun ((measurableSet_simplexFace T k).inter hmeas_neg) fun x hx ↦ by
        have hx_lt : dInterp T dVals x < 0 := mem_ofPred_eq.mp hx.2
        simp only [F, not_le.mpr hx_lt, ite_false]
    rw [hp', hm', ← setIntegral_union hdisj ((measurableSet_simplexFace T k).inter hmeas_neg)
      (hF_int.mono_set inter_subset_left) (hF_int.mono_set inter_subset_left), ← hsplit_set]
  calc (∫ x in {x ∈ T.closedInterior | 0 ≤ dInterp T dVals x},
          ⟪simplexMoesHatPosGrad T dVals, qPlus⟫) +
        (∫ x in {x ∈ T.closedInterior | dInterp T dVals x ≤ 0},
          ⟪simplexMoesHatNegGrad T dVals, qMinus⟫)
      = (∫ x in TauCeti.openPolyhedron νPlus cPlus,
          fderiv ℝ (simplexMoesHatPosAffine T dVals) x qPlus) +
        (∫ x in TauCeti.openPolyhedron νMinus cMinus,
          fderiv ℝ (simplexMoesHatNegAffine T dVals) x qMinus) := by
          rw [hbulkPlus, hbulkMinus]
    _ = (⟪qPlus, νPlus iPlus⟫ *
          (∫ x in TauCeti.polyhedronFacet νPlus cPlus iPlus,
            simplexMoesHatPosAffine T dVals x ∂μHE[d - 1]) +
          ⟪qMinus, νMinus iMinus⟫ *
          (∫ x in TauCeti.polyhedronFacet νMinus cMinus iMinus,
            simplexMoesHatNegAffine T dVals x ∂μHE[d - 1])) +
        ((∑ k : Fin (d + 1), ∫ x in simplexFace T k ∩ {x | 0 ≤ dInterp T dVals x},
            simplexMoesHatPosAffine T dVals x * ⟪qPlus, simplexOutwardNormal T k⟫ ∂μHE[d - 1]) +
          (∑ k : Fin (d + 1), ∫ x in simplexFace T k ∩ {x | 0 ≤ dInterp T (-dVals) x},
            simplexMoesHatNegAffine T dVals x *
              ⟪qMinus, simplexOutwardNormal T k⟫ ∂μHE[d - 1])) := by
          rw [hggPlus, hggMinus]; ring
    _ = ∑ k : Fin (d + 1), ∫ x in simplexFace T k,
          simplexMoesHat T dVals x *
            (if 0 ≤ dInterp T dVals x then ⟪qPlus, simplexOutwardNormal T k⟫
             else ⟪qMinus, simplexOutwardNormal T k⟫) ∂μHE[d - 1] := by
          rw [hΓ_cancel, zero_add, hsum_combine]

/-- **Bimaterial interface patch-test consistency**: on any cut `d`-simplex `T` (`d ≥ 1`), if
`LPos` and `LNeg` are affine potentials with matching normal fluxes
(`ε₁ * ⟪∇LPos, ∇dInterp⟫ = ε₂ * ⟪∇LNeg, ∇dInterp⟫`) and `(u, uStar)` represents the piecewise
potential `if 0 ≤ dInterp T dVals x then LPos x else LNeg x`, then `(u, uStar)` satisfies the
enriched consistency equation `dotProduct (B - D) u + (KEnr - DEnr) * uStar = 0`. -/
theorem enrichedElem_bimaterial_patchTest_eq_zero [NeZero d]
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    {dVals : Fin (d + 1) → ℝ} (hcut : ∃ i₀ i₁, dVals i₀ < 0 ∧ 0 < dVals i₁)
    (ε₁ ε₂ : ℝ) (LPos LNeg : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ)
    (hFlux : ε₁ * ⟪affineGrad LPos, affineGrad (dInterp T dVals)⟫ =
      ε₂ * ⟪affineGrad LNeg, affineGrad (dInterp T dVals)⟫)
    (uStar : ℝ)
    (huStar : ∀ x,
      (if 0 ≤ dInterp T dVals x then LPos x else LNeg x) =
        (∑ i : Fin (d + 1),
          (if 0 ≤ dInterp T dVals (T.points i) then LPos (T.points i) else LNeg (T.points i)) *
            barycentricCoord T i x) +
          uStar * simplexMoesHat T dVals x) :
    let u : Fin (d + 1) → ℝ := fun i ↦
      if 0 ≤ dInterp T dVals (T.points i) then LPos (T.points i) else LNeg (T.points i)
    dotProduct (enrichedElemB T dVals ε₁ ε₂ - enrichedElemD T dVals ε₁ ε₂) u +
      (enrichedElemKEnr T dVals ε₁ ε₂ - enrichedElemDEnr T dVals ε₁ ε₂) * uStar = 0 := by
  intro u
  obtain ⟨i₀, i₁, hi₀, hi₁⟩ := hcut
  let APos : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ :=
    (∑ i : Fin (d + 1), u i • barycentricCoord T i) +
      uStar • simplexMoesHatPosAffine T dVals
  let ANeg : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ :=
    (∑ i : Fin (d + 1), u i • barycentricCoord T i) +
      uStar • simplexMoesHatNegAffine T dVals
  have hGradPos : affineGrad LPos =
      (∑ i : Fin (d + 1), u i • affineGrad (barycentricCoord T i)) +
        uStar • simplexMoesHatPosGrad T dVals := by
    have hU : IsOpen {x : EuclideanSpace ℝ (Fin d) | 0 < dInterp T dVals x} :=
      isOpen_lt continuous_const (dInterp T dVals).continuous_of_finiteDimensional
    have hne : {x : EuclideanSpace ℝ (Fin d) | 0 < dInterp T dVals x}.Nonempty :=
      ⟨T.points i₁, by rw [mem_ofPred_eq, dInterp_apply_vertex]; exact hi₁⟩
    have hEq : EqOn APos LPos {x | 0 < dInterp T dVals x} := fun x hx ↦ by
      have hx_nn : 0 ≤ dInterp T dVals x := (mem_ofPred_eq.mp hx).le
      have h1 := huStar x
      simp only [hx_nn, ite_true] at h1
      rw [simplexMoesHat_eq_posAffine T dVals hx_nn] at h1
      dsimp only [APos]
      rw [FunLike.coe_add, Pi.add_apply, affineMap_sum_eval, FunLike.coe_smul, Pi.smul_apply,
        smul_eq_mul]
      simpa only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul] using h1.symm
    have hga := affineGrad_eq_of_eqOn_open hU hne hEq
    rw [← hga]
    simp only [APos, affineGrad_add, affineGrad_sum, affineGrad_smul, simplexMoesHatPosGrad_def]
  have hGradNeg : affineGrad LNeg =
      (∑ i : Fin (d + 1), u i • affineGrad (barycentricCoord T i)) +
        uStar • simplexMoesHatNegGrad T dVals := by
    have hU : IsOpen {x : EuclideanSpace ℝ (Fin d) | dInterp T dVals x < 0} :=
      isOpen_lt (dInterp T dVals).continuous_of_finiteDimensional continuous_const
    have hne : {x : EuclideanSpace ℝ (Fin d) | dInterp T dVals x < 0}.Nonempty :=
      ⟨T.points i₀, by rw [mem_ofPred_eq, dInterp_apply_vertex]; exact hi₀⟩
    have hEq : EqOn ANeg LNeg {x | dInterp T dVals x < 0} := fun x hx ↦ by
      have hx_lt : dInterp T dVals x < 0 := mem_ofPred_eq.mp hx
      have h1 := huStar x
      simp only [not_le.mpr hx_lt, ite_false] at h1
      rw [simplexMoesHat_eq_negAffine T dVals hx_lt.le] at h1
      dsimp only [ANeg]
      rw [FunLike.coe_add, Pi.add_apply, affineMap_sum_eval, FunLike.coe_smul, Pi.smul_apply,
        smul_eq_mul]
      simpa only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul] using h1.symm
    have hga := affineGrad_eq_of_eqOn_open hU hne hEq
    rw [← hga]
    simp only [ANeg, affineGrad_add, affineGrad_sum, affineGrad_smul, simplexMoesHatNegGrad_def]
  let qPlus : EuclideanSpace ℝ (Fin d) := ε₁ • affineGrad LPos
  let qMinus : EuclideanSpace ℝ (Fin d) := ε₂ • affineGrad LNeg
  have hFlux_q : ⟪qPlus - qMinus, affineGrad (dInterp T dVals)⟫ = 0 := by
    dsimp only [qPlus, qMinus]
    rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left, hFlux, sub_self]
  have hgg := simplexMoesHat_cutFlux_balance T ⟨i₀, i₁, hi₀, hi₁⟩ hFlux_q
  obtain ⟨_, _, _, hzero_null⟩ := cutHyperplaneUnitNormal_spec T ⟨i₀, i₁, hi₀, hi₁⟩
  have hbulk_eq : dotProduct (enrichedElemB T dVals ε₁ ε₂) u +
      enrichedElemKEnr T dVals ε₁ ε₂ * uStar =
      (∫ x in {x ∈ T.closedInterior | 0 ≤ dInterp T dVals x},
        ⟪simplexMoesHatPosGrad T dVals, qPlus⟫) +
      (∫ x in {x ∈ T.closedInterior | dInterp T dVals x ≤ 0},
        ⟪simplexMoesHatNegGrad T dVals, qMinus⟫) := by
    rw [← setIntegral_enrichedApproxGrad_left_moesHat]
    have hmeas_nn : MeasurableSet {x : EuclideanSpace ℝ (Fin d) | 0 ≤ dInterp T dVals x} :=
      (isClosed_le continuous_const
        (dInterp T dVals).continuous_of_finiteDimensional).measurableSet
    have hmeas_lt : MeasurableSet {x : EuclideanSpace ℝ (Fin d) | dInterp T dVals x < 0} :=
      (isOpen_lt (dInterp T dVals).continuous_of_finiteDimensional continuous_const).measurableSet
    have hint : IntegrableOn
        (fun x ↦ simplexPermittivity T dVals ε₁ ε₂ x *
          ⟪simplexMoesHatGrad T dVals x, enrichedApproxGrad T dVals u uStar x⟫)
        T.closedInterior volume := by
      let uGrad := ∑ i : Fin (d + 1), u i • affineGrad (barycentricCoord T i)
      have heq : (fun x ↦ simplexPermittivity T dVals ε₁ ε₂ x *
          ⟪simplexMoesHatGrad T dVals x, enrichedApproxGrad T dVals u uStar x⟫) =
          fun x ↦ if 0 ≤ dInterp T dVals x
            then ε₁ * ⟪simplexMoesHatPosGrad T dVals,
              uGrad + uStar • simplexMoesHatPosGrad T dVals⟫
            else ε₂ * ⟪simplexMoesHatNegGrad T dVals,
              uGrad + uStar • simplexMoesHatNegGrad T dVals⟫ := by
        ext x
        rw [simplexPermittivity_apply, enrichedApproxGrad_apply, simplexMoesHatGrad_apply]
        split_ifs <;> rfl
      rw [heq]
      exact integrableOn_ite_dInterp_closedInterior T dVals continuous_const continuous_const
    have hsplit : T.closedInterior =
        (T.closedInterior ∩ {x | 0 ≤ dInterp T dVals x}) ∪
          (T.closedInterior ∩ {x | dInterp T dVals x < 0}) := by
      ext x
      simp only [mem_union, mem_inter_iff, mem_ofPred_eq]
      rcases le_or_gt 0 (dInterp T dVals x) with h | h <;> tauto
    have hdisj : Disjoint (T.closedInterior ∩ {x | 0 ≤ dInterp T dVals x})
        (T.closedInterior ∩ {x | dInterp T dVals x < 0}) :=
      Set.disjoint_left.mpr fun x hx1 hx2 ↦
        not_lt.mpr (mem_ofPred_eq.mp hx1.2) (mem_ofPred_eq.mp hx2.2)
    conv_lhs =>
      rw [hsplit, setIntegral_union hdisj ((isClosed_closedInterior T).measurableSet.inter hmeas_lt)
        (hint.mono_set inter_subset_left) (hint.mono_set inter_subset_left)]
    congr 1
    · refine setIntegral_congr_fun ((isClosed_closedInterior T).measurableSet.inter hmeas_nn)
        fun x hx ↦ ?_
      rw [simplexPermittivity_of_nonneg T dVals ε₁ ε₂ hx.2,
        enrichedApproxGrad_apply, simplexMoesHatGrad_of_nonneg T dVals hx.2, ← hGradPos]
      simp [qPlus, real_inner_smul_right]
    · have hae : (T.closedInterior ∩ {x | dInterp T dVals x < 0}) =ᵐ[volume]
          {x ∈ T.closedInterior | dInterp T dVals x ≤ 0} := by
        rw [ae_eq_set]
        refine ⟨measure_mono_null
          (fun x ⟨hx1, hx2⟩ ↦ absurd ⟨hx1.1, (mem_ofPred_eq.mp hx1.2).le⟩ hx2)
          (measure_empty (μ := volume)), ?_⟩
        refine measure_mono_null (fun x ⟨hx1, hx2⟩ ↦ ?_) hzero_null
        exact le_antisymm (mem_ofPred_eq.mp hx1.2)
          (not_lt.mp fun hlt ↦ hx2 ⟨hx1.1, hlt⟩)
      rw [← setIntegral_congr_set hae]
      refine setIntegral_congr_fun ((isClosed_closedInterior T).measurableSet.inter hmeas_lt)
        fun x hx ↦ ?_
      rw [simplexPermittivity_of_neg T dVals ε₁ ε₂ hx.2,
        enrichedApproxGrad_apply, simplexMoesHatGrad_of_neg T dVals hx.2, ← hGradNeg]
      simp [qMinus, real_inner_smul_right]
  have hface_eq : dotProduct (enrichedElemD T dVals ε₁ ε₂) u +
      enrichedElemDEnr T dVals ε₁ ε₂ * uStar =
      ∑ k : Fin (d + 1), ∫ x in simplexFace T k,
        simplexMoesHat T dVals x *
          (if 0 ≤ dInterp T dVals x then ⟪qPlus, simplexOutwardNormal T k⟫
           else ⟪qMinus, simplexOutwardNormal T k⟫) ∂μHE[d - 1] := by
    rw [← sum_simplexFace_enrichedApproxGrad]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    refine setIntegral_congr_fun (measurableSet_simplexFace T k) fun x _ ↦ ?_
    congr 1
    by_cases hx : 0 ≤ dInterp T dVals x
    · simp only [hx, ite_true]
      rw [simplexPermittivity_of_nonneg T dVals ε₁ ε₂ hx,
        enrichedApproxGrad_apply, simplexMoesHatGrad_of_nonneg T dVals hx, ← hGradPos]
      dsimp only [qPlus]
      rw [real_inner_smul_left, inner_affineGrad]
    · have hx_lt : dInterp T dVals x < 0 := not_le.mp hx
      simp only [hx, ite_false]
      rw [simplexPermittivity_of_neg T dVals ε₁ ε₂ hx_lt,
        enrichedApproxGrad_apply, simplexMoesHatGrad_of_neg T dVals hx_lt, ← hGradNeg]
      dsimp only [qMinus]
      rw [real_inner_smul_left, inner_affineGrad]
  have hsub_eq : dotProduct (enrichedElemB T dVals ε₁ ε₂ - enrichedElemD T dVals ε₁ ε₂) u +
      (enrichedElemKEnr T dVals ε₁ ε₂ - enrichedElemDEnr T dVals ε₁ ε₂) * uStar =
      (dotProduct (enrichedElemB T dVals ε₁ ε₂) u + enrichedElemKEnr T dVals ε₁ ε₂ * uStar) -
        (dotProduct (enrichedElemD T dVals ε₁ ε₂) u +
          enrichedElemDEnr T dVals ε₁ ε₂ * uStar) := by
    simp only [dotProduct, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
    ring
  rw [hsub_eq, hbulk_eq, hgg, hface_eq, sub_self]

end InterfacePatchTestConsistency

end FiniteElement
