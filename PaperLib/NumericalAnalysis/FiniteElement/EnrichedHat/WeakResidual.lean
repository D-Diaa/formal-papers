module

public import PaperLib.NumericalAnalysis.FiniteElement.EnrichedHat.Basic
public import PaperLib.NumericalAnalysis.FiniteElement.EnrichedHat.StaticCondensation

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Elemental Enriched Finite Element Operators and Weak-Residual Equivalence

This module develops elemental enriched finite element integral operators and weak-residual
block-system equivalence for simplicial Möes hat enrichments on
`Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d`:

1. **Elemental subdomain permittivity, piecewise gradients, and enriched integral operators**:
   Piecewise-constant subdomain permittivity `FiniteElement.simplexPermittivity`, piecewise-constant
   enrichment gradient `FiniteElement.simplexMoesHatGrad`, elemental stiffness matrix
   `FiniteElement.enrichedElemK`, bulk coupling vector `FiniteElement.enrichedElemB`, enrichment
   bulk stiffness `FiniteElement.enrichedElemKEnr`, boundary interface consistency vector
   `FiniteElement.enrichedElemD`, and enrichment consistency scalar
   `FiniteElement.enrichedElemDEnr`, together with symmetry (`isSymm_enrichedElemK`), positive
   semidefiniteness (`posSemidef_enrichedElemK`, `enrichedElemKEnr_nonneg`), and automatic
   vanishing on uncut simplices (`enrichedElemD_eq_zero_of_uncut_nonneg`,
   `enrichedElemD_eq_zero_of_uncut_nonpos`, `enrichedElemDEnr_eq_zero_of_uncut_nonneg`,
   `enrichedElemDEnr_eq_zero_of_uncut_nonpos`, `enrichedElemB_eq_zero_of_uncut_nonneg`,
   `enrichedElemB_eq_zero_of_uncut_nonpos`).
2. **Elemental weak-residual equivalence**:
   Enriched discrete gradient `FiniteElement.enrichedApproxGrad` and unsymmetric stabilized weak
   residual `FiniteElement.enrichedElemResidual`, Lebesgue/Hausdorff integrability on
   `T.closedInterior` and `simplexFace T k`, exact algebraic identity
   `FiniteElement.enrichedElemResidual_eq_blockPairing`, and equivalence with the unsymmetric
   $2 \times 2$ block system (`FiniteElement.enrichedElemResidual_forall_iff_blockSystem`) and
   statically condensed system (`FiniteElement.enrichedElemResidual_forall_iff_condensed`).

## Main declarations

* `FiniteElement.simplexPermittivity`, `FiniteElement.simplexPermittivity_def`,
  `FiniteElement.simplexPermittivity_apply`, `FiniteElement.simplexMoesHatGrad`,
  `FiniteElement.simplexMoesHatGrad_def`, `FiniteElement.simplexMoesHatGrad_apply`.
* `FiniteElement.enrichedElemK`, `FiniteElement.enrichedElemK_def`,
  `FiniteElement.enrichedElemK_apply`, `FiniteElement.enrichedElemB`,
  `FiniteElement.enrichedElemB_def`, `FiniteElement.enrichedElemB_apply`,
  `FiniteElement.enrichedElemKEnr`, `FiniteElement.enrichedElemKEnr_def`,
  `FiniteElement.enrichedElemD`, `FiniteElement.enrichedElemD_def`,
  `FiniteElement.enrichedElemD_apply`, `FiniteElement.enrichedElemDEnr`,
  `FiniteElement.enrichedElemDEnr_def`.
* `FiniteElement.isSymm_enrichedElemK`, `FiniteElement.posSemidef_enrichedElemK`,
  `FiniteElement.enrichedElemKEnr_nonneg`, `FiniteElement.enrichedElemD_eq_zero_of_uncut_nonneg`,
  `FiniteElement.enrichedElemD_eq_zero_of_uncut_nonpos`,
  `FiniteElement.enrichedElemDEnr_eq_zero_of_uncut_nonneg`,
  `FiniteElement.enrichedElemDEnr_eq_zero_of_uncut_nonpos`,
  `FiniteElement.enrichedElemB_eq_zero_of_uncut_nonneg`,
  `FiniteElement.enrichedElemB_eq_zero_of_uncut_nonpos`.
* `FiniteElement.enrichedApproxGrad`, `FiniteElement.enrichedApproxGrad_def`,
  `FiniteElement.enrichedApproxGrad_apply`, `FiniteElement.enrichedElemResidual`,
  `FiniteElement.enrichedElemResidual_def`, `FiniteElement.enrichedElemResidual_apply`,
  `FiniteElement.enrichedElemResidual_eq_blockPairing`,
  `FiniteElement.enrichedElemResidual_forall_iff_blockSystem`,
  `FiniteElement.enrichedElemResidual_forall_iff_condensed`.
-/

@[expose] public section

namespace FiniteElement

open Bornology Filter Function Matrix MeasureTheory Metric Set
open scoped ContDiff ENNReal RealInnerProductSpace Topology

/-! ### 1. Elemental Subdomain Permittivity, Piecewise Gradients, and Integral Operators -/

section ElementalOperators

variable {d : ℕ}

private lemma affineMap_sum_eval {ι : Type*} (s : Finset ι)
    (f : ι → (EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ)) (x : EuclideanSpace ℝ (Fin d)) :
    (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma affineMap_eq_sum_barycentricCoord
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (P : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    P x = ∑ i : Fin (d + 1), P (T.points i) * barycentricCoord T i x := by
  have hx := (simplexAffineBasis T).affineCombination_coord_eq_self x
  have hw := (simplexAffineBasis T).sum_coord_apply_eq_one x
  have hmap := Finset.univ.map_affineCombination (simplexAffineBasis T)
    (fun i ↦ (simplexAffineBasis T).coord i x) hw P
  rw [hx, Finset.affineCombination_eq_linear_combination _ _ _ hw] at hmap
  rw [hmap]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Function.comp_apply, simplexAffineBasis_apply, barycentricCoord_def, smul_eq_mul,
    mul_comm]

/-- Piecewise-constant subdomain permittivity on `T`: equal to `ε₁` on `{0 ≤ dInterp T dVals}`
and `ε₂` on `{dInterp T dVals < 0}`. -/
noncomputable def simplexPermittivity (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (dVals : Fin (d + 1) → ℝ) (ε₁ ε₂ : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  if 0 ≤ dInterp T dVals x then ε₁ else ε₂

/-- Definitional unfolding of `FiniteElement.simplexPermittivity`. -/
theorem simplexPermittivity_def (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (dVals : Fin (d + 1) → ℝ) (ε₁ ε₂ : ℝ) :
    simplexPermittivity T dVals ε₁ ε₂ = fun x ↦ if 0 ≤ dInterp T dVals x then ε₁ else ε₂ := rfl

/-- Pointwise evaluation of `FiniteElement.simplexPermittivity`. -/
@[simp, grind =]
theorem simplexPermittivity_apply (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (dVals : Fin (d + 1) → ℝ) (ε₁ ε₂ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    simplexPermittivity T dVals ε₁ ε₂ x = if 0 ≤ dInterp T dVals x then ε₁ else ε₂ := rfl

theorem simplexPermittivity_of_nonneg (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (dVals : Fin (d + 1) → ℝ) (ε₁ ε₂ : ℝ) {x : EuclideanSpace ℝ (Fin d)}
    (hx : 0 ≤ dInterp T dVals x) :
    simplexPermittivity T dVals ε₁ ε₂ x = ε₁ := by
  simp only [simplexPermittivity_apply, hx, ite_true]

theorem simplexPermittivity_of_neg (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (dVals : Fin (d + 1) → ℝ) (ε₁ ε₂ : ℝ) {x : EuclideanSpace ℝ (Fin d)}
    (hx : dInterp T dVals x < 0) :
    simplexPermittivity T dVals ε₁ ε₂ x = ε₂ := by
  simp only [simplexPermittivity_apply, not_le.mpr hx, ite_false]

theorem simplexPermittivity_nonneg (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (dVals : Fin (d + 1) → ℝ) {ε₁ ε₂ : ℝ} (h1 : 0 ≤ ε₁) (h2 : 0 ≤ ε₂)
    (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ simplexPermittivity T dVals ε₁ ε₂ x := by
  rw [simplexPermittivity_apply]
  split_ifs <;> assumption

theorem simplexPermittivity_const (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (dVals : Fin (d + 1) → ℝ) (ε : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    simplexPermittivity T dVals ε ε x = ε := by
  rw [simplexPermittivity_apply, ite_self]

/-- Piecewise-constant Euclidean gradient of `simplexMoesHat T dVals`, equal to
`simplexMoesHatPosGrad T dVals` on `{0 ≤ dInterp T dVals}` and `simplexMoesHatNegGrad T dVals` on
`{dInterp T dVals < 0}`. -/
noncomputable def simplexMoesHatGrad (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (dVals : Fin (d + 1) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  if 0 ≤ dInterp T dVals x then simplexMoesHatPosGrad T dVals else simplexMoesHatNegGrad T dVals

/-- Definitional unfolding of `FiniteElement.simplexMoesHatGrad`. -/
theorem simplexMoesHatGrad_def (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (dVals : Fin (d + 1) → ℝ) :
    simplexMoesHatGrad T dVals =
      fun x ↦ if 0 ≤ dInterp T dVals x then simplexMoesHatPosGrad T dVals
        else simplexMoesHatNegGrad T dVals := rfl

/-- Pointwise evaluation of `FiniteElement.simplexMoesHatGrad`. -/
@[simp, grind =]
theorem simplexMoesHatGrad_apply (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (dVals : Fin (d + 1) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    simplexMoesHatGrad T dVals x =
      if 0 ≤ dInterp T dVals x then simplexMoesHatPosGrad T dVals
      else simplexMoesHatNegGrad T dVals := rfl

theorem simplexMoesHatGrad_of_nonneg (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (dVals : Fin (d + 1) → ℝ) {x : EuclideanSpace ℝ (Fin d)} (hx : 0 ≤ dInterp T dVals x) :
    simplexMoesHatGrad T dVals x = simplexMoesHatPosGrad T dVals := by
  simp only [simplexMoesHatGrad_apply, hx, ite_true]

theorem simplexMoesHatGrad_of_neg (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (dVals : Fin (d + 1) → ℝ) {x : EuclideanSpace ℝ (Fin d)} (hx : dInterp T dVals x < 0) :
    simplexMoesHatGrad T dVals x = simplexMoesHatNegGrad T dVals := by
  simp only [simplexMoesHatGrad_apply, not_le.mpr hx, ite_false]

/-- Elemental standard `P_1` stiffness matrix on `T` with piecewise permittivity `(ε₁, ε₂)`. -/
noncomputable def enrichedElemK (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (dVals : Fin (d + 1) → ℝ) (ε₁ ε₂ : ℝ) : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
  Matrix.of fun i j ↦
    ∫ x in T.closedInterior,
      simplexPermittivity T dVals ε₁ ε₂ x *
        ⟪affineGrad (barycentricCoord T j), affineGrad (barycentricCoord T i)⟫

/-- Definitional unfolding of `FiniteElement.enrichedElemK`. -/
theorem enrichedElemK_def (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (dVals : Fin (d + 1) → ℝ) (ε₁ ε₂ : ℝ) :
    enrichedElemK T dVals ε₁ ε₂ =
      Matrix.of fun i j ↦
        ∫ x in T.closedInterior,
          simplexPermittivity T dVals ε₁ ε₂ x *
            ⟪affineGrad (barycentricCoord T j), affineGrad (barycentricCoord T i)⟫ := rfl

/-- Entrywise formula for `FiniteElement.enrichedElemK`. -/
@[simp, grind =]
theorem enrichedElemK_apply (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (dVals : Fin (d + 1) → ℝ) (ε₁ ε₂ : ℝ) (i j : Fin (d + 1)) :
    enrichedElemK T dVals ε₁ ε₂ i j =
      ∫ x in T.closedInterior,
        simplexPermittivity T dVals ε₁ ε₂ x *
          ⟪affineGrad (barycentricCoord T j), affineGrad (barycentricCoord T i)⟫ := rfl

/-- Elemental bulk coupling vector between standard `P_1` nodal basis functions and
`simplexMoesHat T dVals`. -/
noncomputable def enrichedElemB (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (dVals : Fin (d + 1) → ℝ) (ε₁ ε₂ : ℝ) : Fin (d + 1) → ℝ :=
  fun i ↦
    ∫ x in T.closedInterior,
      simplexPermittivity T dVals ε₁ ε₂ x *
        ⟪simplexMoesHatGrad T dVals x, affineGrad (barycentricCoord T i)⟫

/-- Definitional unfolding of `FiniteElement.enrichedElemB`. -/
theorem enrichedElemB_def (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (dVals : Fin (d + 1) → ℝ) (ε₁ ε₂ : ℝ) :
    enrichedElemB T dVals ε₁ ε₂ =
      fun i ↦
        ∫ x in T.closedInterior,
          simplexPermittivity T dVals ε₁ ε₂ x *
            ⟪simplexMoesHatGrad T dVals x, affineGrad (barycentricCoord T i)⟫ := rfl

/-- Entrywise formula for `FiniteElement.enrichedElemB`. -/
@[simp, grind =]
theorem enrichedElemB_apply (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (dVals : Fin (d + 1) → ℝ) (ε₁ ε₂ : ℝ) (i : Fin (d + 1)) :
    enrichedElemB T dVals ε₁ ε₂ i =
      ∫ x in T.closedInterior,
        simplexPermittivity T dVals ε₁ ε₂ x *
          ⟪simplexMoesHatGrad T dVals x, affineGrad (barycentricCoord T i)⟫ := rfl

/-- Elemental enrichment bulk stiffness `∫_T ε(x) ‖∇ψ_T(x)‖^2 dx`. -/
noncomputable def enrichedElemKEnr (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (dVals : Fin (d + 1) → ℝ) (ε₁ ε₂ : ℝ) : ℝ :=
  ∫ x in T.closedInterior,
    simplexPermittivity T dVals ε₁ ε₂ x *
      ⟪simplexMoesHatGrad T dVals x, simplexMoesHatGrad T dVals x⟫

/-- Definitional unfolding of `FiniteElement.enrichedElemKEnr`. -/
theorem enrichedElemKEnr_def (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (dVals : Fin (d + 1) → ℝ) (ε₁ ε₂ : ℝ) :
    enrichedElemKEnr T dVals ε₁ ε₂ =
      ∫ x in T.closedInterior,
        simplexPermittivity T dVals ε₁ ε₂ x *
          ⟪simplexMoesHatGrad T dVals x, simplexMoesHatGrad T dVals x⟫ := rfl

/-- Elemental boundary consistency vector
`D_i = ∑_k ∫_{F_k} ψ_T(x) ε(x) ⟪∇λ_i, ν_k⟫ dμHE[d - 1]` restoring patch-test consistency. -/
noncomputable def enrichedElemD (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (dVals : Fin (d + 1) → ℝ) (ε₁ ε₂ : ℝ) : Fin (d + 1) → ℝ :=
  fun i ↦ ∑ k : Fin (d + 1),
    ∫ x in simplexFace T k,
      simplexMoesHat T dVals x *
        (simplexPermittivity T dVals ε₁ ε₂ x *
          ⟪affineGrad (barycentricCoord T i), simplexOutwardNormal T k⟫) ∂μHE[d - 1]

/-- Definitional unfolding of `FiniteElement.enrichedElemD`. -/
theorem enrichedElemD_def (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (dVals : Fin (d + 1) → ℝ) (ε₁ ε₂ : ℝ) :
    enrichedElemD T dVals ε₁ ε₂ =
      fun i ↦ ∑ k : Fin (d + 1),
        ∫ x in simplexFace T k,
          simplexMoesHat T dVals x *
            (simplexPermittivity T dVals ε₁ ε₂ x *
              ⟪affineGrad (barycentricCoord T i), simplexOutwardNormal T k⟫) ∂μHE[d - 1] := rfl

/-- Entrywise formula for `FiniteElement.enrichedElemD`. -/
@[simp, grind =]
theorem enrichedElemD_apply (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (dVals : Fin (d + 1) → ℝ) (ε₁ ε₂ : ℝ) (i : Fin (d + 1)) :
    enrichedElemD T dVals ε₁ ε₂ i =
      ∑ k : Fin (d + 1),
        ∫ x in simplexFace T k,
          simplexMoesHat T dVals x *
            (simplexPermittivity T dVals ε₁ ε₂ x *
              ⟪affineGrad (barycentricCoord T i), simplexOutwardNormal T k⟫) ∂μHE[d - 1] := rfl

/-- Elemental enrichment boundary consistency scalar
`D_enr = ∑_k ∫_{F_k} ψ_T(x) ε(x) ⟪∇ψ_T(x), ν_k⟫ dμHE[d - 1]`. -/
noncomputable def enrichedElemDEnr (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (dVals : Fin (d + 1) → ℝ) (ε₁ ε₂ : ℝ) : ℝ :=
  ∑ k : Fin (d + 1),
    ∫ x in simplexFace T k,
      simplexMoesHat T dVals x *
        (simplexPermittivity T dVals ε₁ ε₂ x *
          ⟪simplexMoesHatGrad T dVals x, simplexOutwardNormal T k⟫) ∂μHE[d - 1]

/-- Definitional unfolding of `FiniteElement.enrichedElemDEnr`. -/
theorem enrichedElemDEnr_def (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (dVals : Fin (d + 1) → ℝ) (ε₁ ε₂ : ℝ) :
    enrichedElemDEnr T dVals ε₁ ε₂ =
      ∑ k : Fin (d + 1),
        ∫ x in simplexFace T k,
          simplexMoesHat T dVals x *
            (simplexPermittivity T dVals ε₁ ε₂ x *
              ⟪simplexMoesHatGrad T dVals x, simplexOutwardNormal T k⟫) ∂μHE[d - 1] := rfl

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

private lemma integrableOn_enrichedElemK_entry
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (dVals : Fin (d + 1) → ℝ) (ε₁ ε₂ : ℝ) (i j : Fin (d + 1)) :
    IntegrableOn
      (fun x ↦ simplexPermittivity T dVals ε₁ ε₂ x *
        ⟪affineGrad (barycentricCoord T j), affineGrad (barycentricCoord T i)⟫)
      T.closedInterior volume := by
  have heq : (fun x ↦ simplexPermittivity T dVals ε₁ ε₂ x *
      ⟪affineGrad (barycentricCoord T j), affineGrad (barycentricCoord T i)⟫) =
      fun x ↦ if 0 ≤ dInterp T dVals x
        then ε₁ * ⟪affineGrad (barycentricCoord T j), affineGrad (barycentricCoord T i)⟫
        else ε₂ * ⟪affineGrad (barycentricCoord T j), affineGrad (barycentricCoord T i)⟫ := by
    ext x; rw [simplexPermittivity_apply]; split_ifs <;> rfl
  rw [heq]
  exact integrableOn_ite_dInterp_closedInterior T dVals continuous_const continuous_const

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

/-- Symmetry of the elemental stiffness matrix `enrichedElemK T dVals ε₁ ε₂`. -/
theorem isSymm_enrichedElemK (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (dVals : Fin (d + 1) → ℝ) (ε₁ ε₂ : ℝ) :
    (enrichedElemK T dVals ε₁ ε₂).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, enrichedElemK_apply,
    real_inner_comm (affineGrad (barycentricCoord T i))]

/-- Bilinear energy identity for `enrichedElemK T dVals ε₁ ε₂`. -/
theorem dotProduct_enrichedElemK_mulVec (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (dVals : Fin (d + 1) → ℝ) (ε₁ ε₂ : ℝ) (u w : Fin (d + 1) → ℝ) :
    dotProduct w (enrichedElemK T dVals ε₁ ε₂ *ᵥ u) =
      ∫ x in T.closedInterior,
        simplexPermittivity T dVals ε₁ ε₂ x *
          ⟪∑ j : Fin (d + 1), u j • affineGrad (barycentricCoord T j),
           ∑ i : Fin (d + 1), w i • affineGrad (barycentricCoord T i)⟫ := by
  simp only [dotProduct, mulVec, enrichedElemK_apply, Finset.mul_sum]
  have hrow : ∀ i : Fin (d + 1),
      (∑ j : Fin (d + 1), w i * ((∫ x in T.closedInterior,
          simplexPermittivity T dVals ε₁ ε₂ x *
            ⟪affineGrad (barycentricCoord T j), affineGrad (barycentricCoord T i)⟫) * u j)) =
        ∫ x in T.closedInterior,
          ∑ j : Fin (d + 1), w i * (u j * (simplexPermittivity T dVals ε₁ ε₂ x *
            ⟪affineGrad (barycentricCoord T j), affineGrad (barycentricCoord T i)⟫)) := by
    intro i
    have hint : ∀ j ∈ (Finset.univ : Finset (Fin (d + 1))),
        IntegrableOn (fun x ↦ w i * (u j * (simplexPermittivity T dVals ε₁ ε₂ x *
          ⟪affineGrad (barycentricCoord T j), affineGrad (barycentricCoord T i)⟫)))
          T.closedInterior volume := fun j _ ↦
      (integrableOn_enrichedElemK_entry T dVals ε₁ ε₂ i j).const_mul _ |>.const_mul _
    rw [integral_finset_sum Finset.univ hint]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_const_mul, integral_const_mul]
    ring
  simp_rw [hrow]
  have hint_outer : ∀ i ∈ (Finset.univ : Finset (Fin (d + 1))),
      IntegrableOn (fun x ↦ ∑ j : Fin (d + 1), w i * (u j *
        (simplexPermittivity T dVals ε₁ ε₂ x *
          ⟪affineGrad (barycentricCoord T j), affineGrad (barycentricCoord T i)⟫)))
        T.closedInterior volume := fun i _ ↦
    integrableOn_finset_sum Finset.univ fun j _ ↦
      ((integrableOn_enrichedElemK_entry T dVals ε₁ ε₂ i j).const_mul _).const_mul _
  rw [← integral_finset_sum Finset.univ hint_outer]
  refine setIntegral_congr_fun (isClosed_closedInterior T).measurableSet fun x _ ↦ ?_
  simp only [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Positive semidefiniteness of `enrichedElemK T dVals ε₁ ε₂` whenever `0 ≤ ε₁` and `0 ≤ ε₂`. -/
theorem posSemidef_enrichedElemK (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (dVals : Fin (d + 1) → ℝ) {ε₁ ε₂ : ℝ} (h1 : 0 ≤ ε₁) (h2 : 0 ≤ ε₂) :
    (enrichedElemK T dVals ε₁ ε₂).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun u ↦ ?_
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact isSymm_enrichedElemK T dVals ε₁ ε₂
  · rw [dotProduct_enrichedElemK_mulVec]
    exact setIntegral_nonneg (isClosed_closedInterior T).measurableSet fun x _ ↦
      mul_nonneg (simplexPermittivity_nonneg T dVals h1 h2 x) real_inner_self_nonneg

/-- Nonnegativity of `enrichedElemKEnr T dVals ε₁ ε₂` whenever `0 ≤ ε₁` and `0 ≤ ε₂`. -/
theorem enrichedElemKEnr_nonneg (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (dVals : Fin (d + 1) → ℝ) {ε₁ ε₂ : ℝ} (h1 : 0 ≤ ε₁) (h2 : 0 ≤ ε₂) :
    0 ≤ enrichedElemKEnr T dVals ε₁ ε₂ := by
  rw [enrichedElemKEnr_def]
  exact setIntegral_nonneg (isClosed_closedInterior T).measurableSet fun x _ ↦
    mul_nonneg (simplexPermittivity_nonneg T dVals h1 h2 x) real_inner_self_nonneg

/-- On an uncut simplex with `∀ i, 0 ≤ dVals i`, `enrichedElemD T dVals ε₁ ε₂` vanishes. -/
theorem enrichedElemD_eq_zero_of_uncut_nonneg
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) {dVals : Fin (d + 1) → ℝ}
    (hd : ∀ i, 0 ≤ dVals i) (ε₁ ε₂ : ℝ) :
    enrichedElemD T dVals ε₁ ε₂ = 0 := by
  ext i
  rw [enrichedElemD_apply, Pi.zero_apply]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
  rw [simplexMoesHat_eq_zero_of_uncut_nonneg T hx.1 hd, zero_mul]

/-- On an uncut simplex with `∀ i, dVals i ≤ 0`, `enrichedElemD T dVals ε₁ ε₂` vanishes. -/
theorem enrichedElemD_eq_zero_of_uncut_nonpos
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) {dVals : Fin (d + 1) → ℝ}
    (hd : ∀ i, dVals i ≤ 0) (ε₁ ε₂ : ℝ) :
    enrichedElemD T dVals ε₁ ε₂ = 0 := by
  ext i
  rw [enrichedElemD_apply, Pi.zero_apply]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
  rw [simplexMoesHat_eq_zero_of_uncut_nonpos T hx.1 hd, zero_mul]

/-- On an uncut simplex with `∀ i, 0 ≤ dVals i`, `enrichedElemDEnr T dVals ε₁ ε₂` vanishes. -/
theorem enrichedElemDEnr_eq_zero_of_uncut_nonneg
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) {dVals : Fin (d + 1) → ℝ}
    (hd : ∀ i, 0 ≤ dVals i) (ε₁ ε₂ : ℝ) :
    enrichedElemDEnr T dVals ε₁ ε₂ = 0 := by
  rw [enrichedElemDEnr_def]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
  rw [simplexMoesHat_eq_zero_of_uncut_nonneg T hx.1 hd, zero_mul]

/-- On an uncut simplex with `∀ i, dVals i ≤ 0`, `enrichedElemDEnr T dVals ε₁ ε₂` vanishes. -/
theorem enrichedElemDEnr_eq_zero_of_uncut_nonpos
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) {dVals : Fin (d + 1) → ℝ}
    (hd : ∀ i, dVals i ≤ 0) (ε₁ ε₂ : ℝ) :
    enrichedElemDEnr T dVals ε₁ ε₂ = 0 := by
  rw [enrichedElemDEnr_def]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
  rw [simplexMoesHat_eq_zero_of_uncut_nonpos T hx.1 hd, zero_mul]

private lemma simplexMoesHatPosGrad_eq_zero_of_uncut_nonneg
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) {dVals : Fin (d + 1) → ℝ}
    (hd : ∀ i, 0 ≤ dVals i) :
    simplexMoesHatPosGrad T dVals = 0 := by
  have haff : simplexMoesHatPosAffine T dVals = 0 := by
    ext x
    rw [simplexMoesHatPosAffine_apply, dAbsInterp_apply, dInterp_apply, FunLike.coe_zero,
      Pi.zero_apply, sub_eq_zero]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [abs_of_nonneg (hd i)]
  rw [simplexMoesHatPosGrad_def, haff, affineGrad_zero]

private lemma simplexMoesHatNegGrad_eq_zero_of_uncut_nonpos
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) {dVals : Fin (d + 1) → ℝ}
    (hd : ∀ i, dVals i ≤ 0) :
    simplexMoesHatNegGrad T dVals = 0 := by
  have haff : simplexMoesHatNegAffine T dVals = 0 := by
    ext x
    rw [simplexMoesHatNegAffine_apply, dAbsInterp_apply, dInterp_apply, FunLike.coe_zero,
      Pi.zero_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [abs_of_nonpos (hd i)]
    ring
  rw [simplexMoesHatNegGrad_def, haff, affineGrad_zero]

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

private lemma simplexMoesHatGrad_ae_eq_zero_of_uncut_nonpos
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) {dVals : Fin (d + 1) → ℝ}
    (hd : ∀ i, dVals i ≤ 0) :
    ∀ᵐ x ∂(volume.restrict T.closedInterior), simplexMoesHatGrad T dVals x = 0 := by
  have hneg : simplexMoesHatNegGrad T dVals = 0 :=
    simplexMoesHatNegGrad_eq_zero_of_uncut_nonpos T hd
  by_cases hall0 : ∀ i : Fin (d + 1), dVals i = 0
  · have hpos : simplexMoesHatPosGrad T dVals = 0 :=
      simplexMoesHatPosGrad_eq_zero_of_uncut_nonneg T fun i ↦ (hall0 i).ge
    refine Eventually.of_forall fun x ↦ ?_
    rw [simplexMoesHatGrad_apply, hpos, hneg, ite_self]
  · push Not at hall0
    obtain ⟨i₀, hi₀_ne⟩ := hall0
    have hi₀_lt : dVals i₀ < 0 := lt_of_le_of_ne (hd i₀) hi₀_ne
    by_cases hconst : ∀ i : Fin (d + 1), dVals i = dVals i₀
    · rw [ae_restrict_iff' (isClosed_closedInterior T).measurableSet]
      refine Eventually.of_forall fun x hx ↦ ?_
      have hd_neg : dInterp T dVals x < 0 := by
        rw [dInterp_apply]
        have heq : ∑ i : Fin (d + 1), dVals i * barycentricCoord T i x =
            dVals i₀ * ∑ i : Fin (d + 1), barycentricCoord T i x := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by rw [hconst i]
        rw [heq, sum_barycentricCoord, mul_one]
        exact hi₀_lt
      rw [simplexMoesHatGrad_of_neg T dVals hd_neg, hneg]
    · push Not at hconst
      obtain ⟨i₁, hi₁_ne⟩ := hconst
      have hi₁0 : i₁ ≠ i₀ := fun h ↦ hi₁_ne (by rw [h])
      have hd_pos : 0 < d := Nat.pos_of_ne_zero fun hd0 ↦ by
        subst hd0; fin_cases i₁; fin_cases i₀; contradiction
      have hne_zero : NeZero d := ⟨hd_pos.ne'⟩
      let g := affineGrad (dInterp T dVals)
      have hg : g ≠ 0 := by
        intro h0
        have hdiff := inner_affineGrad_sub (dInterp T dVals) (T.points i₀) (T.points i₁)
        rw [show affineGrad (dInterp T dVals) = g from rfl, h0, inner_zero_left,
          dInterp_apply_vertex, dInterp_apply_vertex] at hdiff
        exact hi₁_ne (sub_eq_zero.mp hdiff.symm)
      have hgn : ‖g‖ ≠ 0 := norm_ne_zero_iff.mpr hg
      let n := (‖g‖)⁻¹ • g
      have hn : ‖n‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ hgn]
      let c := -(dInterp T dVals 0) / ‖g‖
      have hzero_sub : {x : EuclideanSpace ℝ (Fin d) | dInterp T dVals x = 0} ⊆
          {x : EuclideanSpace ℝ (Fin d) | ⟪x, n⟫ = c} := fun x hx ↦ by
        have hdiff := inner_affineGrad_sub (dInterp T dVals) 0 x
        rw [sub_zero, Set.mem_ofPred_eq.mp hx, zero_sub] at hdiff
        rw [Set.mem_ofPred_eq]
        dsimp only [n, c]
        rw [real_inner_smul_right, real_inner_comm, hdiff]
        field_simp [hgn]
      have hnull : volume {x : EuclideanSpace ℝ (Fin d) | dInterp T dVals x = 0} = 0 :=
        measure_mono_null hzero_sub (volume_hyperplane_eq_zero n hn c)
      rw [ae_restrict_iff' (isClosed_closedInterior T).measurableSet]
      filter_upwards [measure_eq_zero_iff_ae_notMem.mp hnull] with x hx_ne hx_mem
      have hd_le : dInterp T dVals x ≤ 0 := by
        rw [dInterp_apply]
        exact Finset.sum_nonpos fun i _ ↦ mul_nonpos_of_nonpos_of_nonneg (hd i)
          ((mem_closedInterior_iff_barycentricCoord_nonneg T x).mp hx_mem i)
      have hd_lt : dInterp T dVals x < 0 := lt_of_le_of_ne hd_le hx_ne
      rw [simplexMoesHatGrad_of_neg T dVals hd_lt, hneg]

/-- On an uncut simplex with `∀ i, 0 ≤ dVals i`, `enrichedElemB T dVals ε₁ ε₂` vanishes. -/
theorem enrichedElemB_eq_zero_of_uncut_nonneg
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) {dVals : Fin (d + 1) → ℝ}
    (hd : ∀ i, 0 ≤ dVals i) (ε₁ ε₂ : ℝ) :
    enrichedElemB T dVals ε₁ ε₂ = 0 := by
  ext i
  rw [enrichedElemB_apply, Pi.zero_apply]
  refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
  have hd_nn : 0 ≤ dInterp T dVals x := by
    rw [dInterp_apply]
    exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (hd j)
      ((mem_closedInterior_iff_barycentricCoord_nonneg T x).mp hx j)
  rw [simplexMoesHatGrad_of_nonneg T dVals hd_nn,
    simplexMoesHatPosGrad_eq_zero_of_uncut_nonneg T hd, inner_zero_left, mul_zero]

/-- On an uncut simplex with `∀ i, dVals i ≤ 0`, `enrichedElemB T dVals ε₁ ε₂` vanishes. -/
theorem enrichedElemB_eq_zero_of_uncut_nonpos
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) {dVals : Fin (d + 1) → ℝ}
    (hd : ∀ i, dVals i ≤ 0) (ε₁ ε₂ : ℝ) :
    enrichedElemB T dVals ε₁ ε₂ = 0 := by
  ext i
  rw [enrichedElemB_apply, Pi.zero_apply]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [simplexMoesHatGrad_ae_eq_zero_of_uncut_nonpos T hd] with x hx
  rw [hx, inner_zero_left, mul_zero]
  rfl

end ElementalOperators

/-! ### 2. Elemental Weak-Residual Equivalence -/

section WeakResidualEquivalence

variable {d : ℕ}

/-- Piecewise-constant gradient of an enriched `P_1 + ℝ · ψ_T` approximation with nodal values
`u : Fin (d + 1) → ℝ` and enrichment amplitude `uStar : ℝ`. -/
noncomputable def enrichedApproxGrad (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (dVals u : Fin (d + 1) → ℝ) (uStar : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  (∑ i : Fin (d + 1), u i • affineGrad (barycentricCoord T i)) +
    uStar • simplexMoesHatGrad T dVals x

/-- Definitional unfolding of `FiniteElement.enrichedApproxGrad`. -/
theorem enrichedApproxGrad_def (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (dVals u : Fin (d + 1) → ℝ) (uStar : ℝ) :
    enrichedApproxGrad T dVals u uStar =
      fun x ↦ (∑ i : Fin (d + 1), u i • affineGrad (barycentricCoord T i)) +
        uStar • simplexMoesHatGrad T dVals x := rfl

/-- Pointwise evaluation of `FiniteElement.enrichedApproxGrad`. -/
@[simp, grind =]
theorem enrichedApproxGrad_apply (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (dVals u : Fin (d + 1) → ℝ) (uStar : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    enrichedApproxGrad T dVals u uStar x =
      (∑ i : Fin (d + 1), u i • affineGrad (barycentricCoord T i)) +
        uStar • simplexMoesHatGrad T dVals x := rfl

/-- Unsymmetric elemental weak residual pairing trial `(u, uStar)` with test `(w, wStar)`,
integrating the boundary consistency term `wStar * ψ_T(x) * ε(x) ⟪∇_h u_h(x), ν_k⟫` over all
simplex facets `F_k(T)`. -/
noncomputable def enrichedElemResidual (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (dVals : Fin (d + 1) → ℝ) (ε₁ ε₂ : ℝ) (u : Fin (d + 1) → ℝ) (uStar : ℝ)
    (w : Fin (d + 1) → ℝ) (wStar : ℝ) : ℝ :=
  (∫ x in T.closedInterior,
      simplexPermittivity T dVals ε₁ ε₂ x *
        ⟪enrichedApproxGrad T dVals u uStar x, enrichedApproxGrad T dVals w wStar x⟫) -
    ∑ k : Fin (d + 1),
      ∫ x in simplexFace T k,
        (wStar * simplexMoesHat T dVals x) *
          (simplexPermittivity T dVals ε₁ ε₂ x *
            ⟪enrichedApproxGrad T dVals u uStar x, simplexOutwardNormal T k⟫) ∂μHE[d - 1]

/-- Definitional unfolding of `FiniteElement.enrichedElemResidual`. -/
theorem enrichedElemResidual_def (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (dVals : Fin (d + 1) → ℝ) (ε₁ ε₂ : ℝ) (u : Fin (d + 1) → ℝ) (uStar : ℝ)
    (w : Fin (d + 1) → ℝ) (wStar : ℝ) :
    enrichedElemResidual T dVals ε₁ ε₂ u uStar w wStar =
      (∫ x in T.closedInterior,
          simplexPermittivity T dVals ε₁ ε₂ x *
            ⟪enrichedApproxGrad T dVals u uStar x, enrichedApproxGrad T dVals w wStar x⟫) -
        ∑ k : Fin (d + 1),
          ∫ x in simplexFace T k,
            (wStar * simplexMoesHat T dVals x) *
              (simplexPermittivity T dVals ε₁ ε₂ x *
                ⟪enrichedApproxGrad T dVals u uStar x, simplexOutwardNormal T k⟫)
            ∂μHE[d - 1] := rfl

/-- Pointwise evaluation of `FiniteElement.enrichedElemResidual`. -/
@[simp, grind =]
theorem enrichedElemResidual_apply (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (dVals : Fin (d + 1) → ℝ) (ε₁ ε₂ : ℝ) (u : Fin (d + 1) → ℝ) (uStar : ℝ)
    (w : Fin (d + 1) → ℝ) (wStar : ℝ) :
    enrichedElemResidual T dVals ε₁ ε₂ u uStar w wStar =
      (∫ x in T.closedInterior,
          simplexPermittivity T dVals ε₁ ε₂ x *
            ⟪enrichedApproxGrad T dVals u uStar x, enrichedApproxGrad T dVals w wStar x⟫) -
        ∑ k : Fin (d + 1),
          ∫ x in simplexFace T k,
            (wStar * simplexMoesHat T dVals x) *
              (simplexPermittivity T dVals ε₁ ε₂ x *
                ⟪enrichedApproxGrad T dVals u uStar x, simplexOutwardNormal T k⟫)
            ∂μHE[d - 1] := rfl

/-- Volume integrability of the enriched bilinear integrand over `T.closedInterior`. -/
theorem integrableOn_enrichedElemResidual_volume
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) (dVals : Fin (d + 1) → ℝ)
    (ε₁ ε₂ : ℝ) (u : Fin (d + 1) → ℝ) (uStar : ℝ) (w : Fin (d + 1) → ℝ) (wStar : ℝ) :
    IntegrableOn
      (fun x ↦ simplexPermittivity T dVals ε₁ ε₂ x *
        ⟪enrichedApproxGrad T dVals u uStar x, enrichedApproxGrad T dVals w wStar x⟫)
      T.closedInterior volume := by
  let uGrad := ∑ i : Fin (d + 1), u i • affineGrad (barycentricCoord T i)
  let wGrad := ∑ i : Fin (d + 1), w i • affineGrad (barycentricCoord T i)
  have heq : (fun x ↦ simplexPermittivity T dVals ε₁ ε₂ x *
      ⟪enrichedApproxGrad T dVals u uStar x, enrichedApproxGrad T dVals w wStar x⟫) =
      fun x ↦ if 0 ≤ dInterp T dVals x
        then ε₁ * ⟪uGrad + uStar • simplexMoesHatPosGrad T dVals,
          wGrad + wStar • simplexMoesHatPosGrad T dVals⟫
        else ε₂ * ⟪uGrad + uStar • simplexMoesHatNegGrad T dVals,
          wGrad + wStar • simplexMoesHatNegGrad T dVals⟫ := by
    ext x
    rw [simplexPermittivity_apply, enrichedApproxGrad_apply, enrichedApproxGrad_apply,
      simplexMoesHatGrad_apply]
    split_ifs <;> rfl
  rw [heq]
  exact integrableOn_ite_dInterp_closedInterior T dVals continuous_const continuous_const

/-- Facet integrability of the enriched consistency integrand over `simplexFace T k`. -/
theorem integrableOn_enrichedElemResidual_face
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) (dVals : Fin (d + 1) → ℝ)
    (ε₁ ε₂ : ℝ) (u : Fin (d + 1) → ℝ) (uStar : ℝ) (wStar : ℝ) (k : Fin (d + 1)) :
    IntegrableOn
      (fun x ↦ (wStar * simplexMoesHat T dVals x) *
        (simplexPermittivity T dVals ε₁ ε₂ x *
          ⟪enrichedApproxGrad T dVals u uStar x, simplexOutwardNormal T k⟫))
      (simplexFace T k) μHE[d - 1] := by
  let uGrad := ∑ i : Fin (d + 1), u i • affineGrad (barycentricCoord T i)
  have heq : (fun x ↦ (wStar * simplexMoesHat T dVals x) *
      (simplexPermittivity T dVals ε₁ ε₂ x *
        ⟪enrichedApproxGrad T dVals u uStar x, simplexOutwardNormal T k⟫)) =
      fun x ↦ if 0 ≤ dInterp T dVals x
        then (wStar * simplexMoesHat T dVals x) *
          (ε₁ * ⟪uGrad + uStar • simplexMoesHatPosGrad T dVals, simplexOutwardNormal T k⟫)
        else (wStar * simplexMoesHat T dVals x) *
          (ε₂ * ⟪uGrad + uStar • simplexMoesHatNegGrad T dVals, simplexOutwardNormal T k⟫) := by
    ext x
    rw [simplexPermittivity_apply, enrichedApproxGrad_apply, simplexMoesHatGrad_apply]
    split_ifs <;> rfl
  rw [heq]
  exact integrableOn_ite_dInterp_simplexFace T dVals k
    ((continuous_const.mul (continuous_simplexMoesHat T dVals)).mul continuous_const)
    ((continuous_const.mul (continuous_simplexMoesHat T dVals)).mul continuous_const)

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

/-- **Elemental weak-residual block pairing identity**: the unsymmetric elemental weak residual
equals the $2 \times 2$ block pairing with `(K, B, Bᵀ - D, KEnr - DEnr)`. -/
theorem enrichedElemResidual_eq_blockPairing
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (dVals : Fin (d + 1) → ℝ) (ε₁ ε₂ : ℝ)
    (u : Fin (d + 1) → ℝ) (uStar : ℝ) (w : Fin (d + 1) → ℝ) (wStar : ℝ) :
    enrichedElemResidual T dVals ε₁ ε₂ u uStar w wStar =
      dotProduct w (enrichedElemK T dVals ε₁ ε₂ *ᵥ u + uStar • enrichedElemB T dVals ε₁ ε₂) +
        wStar * (dotProduct (enrichedElemB T dVals ε₁ ε₂ - enrichedElemD T dVals ε₁ ε₂) u +
          (enrichedElemKEnr T dVals ε₁ ε₂ - enrichedElemDEnr T dVals ε₁ ε₂) * uStar) := by
  let uGrad := ∑ i : Fin (d + 1), u i • affineGrad (barycentricCoord T i)
  let wGrad := ∑ i : Fin (d + 1), w i • affineGrad (barycentricCoord T i)
  have hint_uu : IntegrableOn (fun x ↦ simplexPermittivity T dVals ε₁ ε₂ x * ⟪uGrad, wGrad⟫)
      T.closedInterior volume := by
    have heq : (fun x ↦ simplexPermittivity T dVals ε₁ ε₂ x * ⟪uGrad, wGrad⟫) =
        fun x ↦ if 0 ≤ dInterp T dVals x then ε₁ * ⟪uGrad, wGrad⟫ else ε₂ * ⟪uGrad, wGrad⟫ := by
      ext x; rw [simplexPermittivity_apply]; split_ifs <;> rfl
    rw [heq]
    exact integrableOn_ite_dInterp_closedInterior T dVals continuous_const continuous_const
  have hint_pu : IntegrableOn
      (fun x ↦ uStar * (simplexPermittivity T dVals ε₁ ε₂ x *
        ⟪simplexMoesHatGrad T dVals x, wGrad⟫))
      T.closedInterior volume := by
    have heq : (fun x ↦ uStar * (simplexPermittivity T dVals ε₁ ε₂ x *
        ⟪simplexMoesHatGrad T dVals x, wGrad⟫)) =
        fun x ↦ if 0 ≤ dInterp T dVals x
          then uStar * (ε₁ * ⟪simplexMoesHatPosGrad T dVals, wGrad⟫)
          else uStar * (ε₂ * ⟪simplexMoesHatNegGrad T dVals, wGrad⟫) := by
      ext x; rw [simplexPermittivity_apply, simplexMoesHatGrad_apply]; split_ifs <;> rfl
    rw [heq]
    exact integrableOn_ite_dInterp_closedInterior T dVals continuous_const continuous_const
  have hint_up : IntegrableOn
      (fun x ↦ wStar * (simplexPermittivity T dVals ε₁ ε₂ x *
        ⟪simplexMoesHatGrad T dVals x, enrichedApproxGrad T dVals u uStar x⟫))
      T.closedInterior volume := by
    have heq : (fun x ↦ wStar * (simplexPermittivity T dVals ε₁ ε₂ x *
        ⟪simplexMoesHatGrad T dVals x, enrichedApproxGrad T dVals u uStar x⟫)) =
        fun x ↦ if 0 ≤ dInterp T dVals x
          then wStar * (ε₁ * ⟪simplexMoesHatPosGrad T dVals,
            uGrad + uStar • simplexMoesHatPosGrad T dVals⟫)
          else wStar * (ε₂ * ⟪simplexMoesHatNegGrad T dVals,
            uGrad + uStar • simplexMoesHatNegGrad T dVals⟫) := by
      ext x; rw [simplexPermittivity_apply, enrichedApproxGrad_apply, simplexMoesHatGrad_apply]
      split_ifs <;> rfl
    rw [heq]
    exact integrableOn_ite_dInterp_closedInterior T dVals continuous_const continuous_const
  have hvol : (∫ x in T.closedInterior,
        simplexPermittivity T dVals ε₁ ε₂ x *
          ⟪enrichedApproxGrad T dVals u uStar x, enrichedApproxGrad T dVals w wStar x⟫) =
      (∫ x in T.closedInterior, simplexPermittivity T dVals ε₁ ε₂ x * ⟪uGrad, wGrad⟫) +
        uStar * (∫ x in T.closedInterior,
          simplexPermittivity T dVals ε₁ ε₂ x * ⟪simplexMoesHatGrad T dVals x, wGrad⟫) +
        wStar * (∫ x in T.closedInterior,
          simplexPermittivity T dVals ε₁ ε₂ x *
            ⟪simplexMoesHatGrad T dVals x, enrichedApproxGrad T dVals u uStar x⟫) := by
    have hpt : ∀ x : EuclideanSpace ℝ (Fin d),
        simplexPermittivity T dVals ε₁ ε₂ x *
          ⟪enrichedApproxGrad T dVals u uStar x, enrichedApproxGrad T dVals w wStar x⟫ =
        (simplexPermittivity T dVals ε₁ ε₂ x * ⟪uGrad, wGrad⟫ +
          uStar * (simplexPermittivity T dVals ε₁ ε₂ x * ⟪simplexMoesHatGrad T dVals x, wGrad⟫)) +
        wStar * (simplexPermittivity T dVals ε₁ ε₂ x *
          ⟪simplexMoesHatGrad T dVals x, enrichedApproxGrad T dVals u uStar x⟫) := fun x ↦ by
      have hcomm : ⟪enrichedApproxGrad T dVals u uStar x, simplexMoesHatGrad T dVals x⟫ =
          ⟪simplexMoesHatGrad T dVals x, enrichedApproxGrad T dVals u uStar x⟫ :=
        real_inner_comm _ _
      rw [enrichedApproxGrad_apply T dVals w wStar x, inner_add_right, real_inner_smul_right,
        hcomm]
      conv_lhs =>
        arg 2; arg 1
        rw [enrichedApproxGrad_apply T dVals u uStar x, inner_add_left, real_inner_smul_left]
      ring
    simp_rw [hpt]
    have h1 := integral_add (hint_uu.add hint_pu) hint_up
    have h2 := integral_add hint_uu hint_pu
    simp only [Pi.add_apply] at h1 h2
    rw [h1, h2, integral_const_mul, integral_const_mul]
  have hpu_dot : (∫ x in T.closedInterior,
        simplexPermittivity T dVals ε₁ ε₂ x * ⟪simplexMoesHatGrad T dVals x, wGrad⟫) =
      dotProduct w (enrichedElemB T dVals ε₁ ε₂) := by
    have hint_sum : ∀ i ∈ (Finset.univ : Finset (Fin (d + 1))),
        IntegrableOn (fun x ↦ w i * (simplexPermittivity T dVals ε₁ ε₂ x *
          ⟪simplexMoesHatGrad T dVals x, affineGrad (barycentricCoord T i)⟫))
          T.closedInterior volume := fun i _ ↦
      (integrableOn_enrichedElemB_entry T dVals ε₁ ε₂ i).const_mul _
    have hpt : ∀ x : EuclideanSpace ℝ (Fin d),
        simplexPermittivity T dVals ε₁ ε₂ x * ⟪simplexMoesHatGrad T dVals x, wGrad⟫ =
        ∑ i : Fin (d + 1), w i * (simplexPermittivity T dVals ε₁ ε₂ x *
          ⟪simplexMoesHatGrad T dVals x, affineGrad (barycentricCoord T i)⟫) := fun x ↦ by
      simp only [wGrad, inner_sum, real_inner_smul_right, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    simp_rw [hpt]
    rw [integral_finset_sum Finset.univ hint_sum]
    simp only [dotProduct, enrichedElemB_apply, integral_const_mul]
  have hface_w : (∑ k : Fin (d + 1),
        ∫ x in simplexFace T k,
          (wStar * simplexMoesHat T dVals x) *
            (simplexPermittivity T dVals ε₁ ε₂ x *
              ⟪enrichedApproxGrad T dVals u uStar x, simplexOutwardNormal T k⟫) ∂μHE[d - 1]) =
      wStar * (dotProduct (enrichedElemD T dVals ε₁ ε₂) u +
        enrichedElemDEnr T dVals ε₁ ε₂ * uStar) := by
    rw [← sum_simplexFace_enrichedApproxGrad, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← integral_const_mul]
    refine setIntegral_congr_fun (measurableSet_simplexFace T k) fun x _ ↦ ?_
    ring
  rw [enrichedElemResidual_apply, hvol, hface_w, ← dotProduct_enrichedElemK_mulVec, hpu_dot,
    setIntegral_enrichedApproxGrad_left_moesHat]
  simp only [dotProduct, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_add, mul_sub,
    sub_mul, Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  ring

/-- **Block-system equivalence of the elemental weak residual**: `(u, uStar)` satisfies
`enrichedElemResidual T dVals ε₁ ε₂ u uStar w wStar = 0` for all test functions `(w, wStar)` if
and only if `(u, uStar)` solves the unsymmetric $2 \times 2$ elemental block system. -/
theorem enrichedElemResidual_forall_iff_blockSystem
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (dVals : Fin (d + 1) → ℝ) (ε₁ ε₂ : ℝ) (u : Fin (d + 1) → ℝ) (uStar : ℝ) :
    (∀ w wStar, enrichedElemResidual T dVals ε₁ ε₂ u uStar w wStar = 0) ↔
      (enrichedElemK T dVals ε₁ ε₂ *ᵥ u + uStar • enrichedElemB T dVals ε₁ ε₂ = 0 ∧
        dotProduct (enrichedElemB T dVals ε₁ ε₂ - enrichedElemD T dVals ε₁ ε₂) u +
          (enrichedElemKEnr T dVals ε₁ ε₂ - enrichedElemDEnr T dVals ε₁ ε₂) * uStar = 0) := by
  simp_rw [enrichedElemResidual_eq_blockPairing]
  set r₁ := enrichedElemK T dVals ε₁ ε₂ *ᵥ u + uStar • enrichedElemB T dVals ε₁ ε₂
  set r₂ := dotProduct (enrichedElemB T dVals ε₁ ε₂ - enrichedElemD T dVals ε₁ ε₂) u +
    (enrichedElemKEnr T dVals ε₁ ε₂ - enrichedElemDEnr T dVals ε₁ ε₂) * uStar
  constructor
  · intro h
    have hr₂ : r₂ = 0 := by simpa using h 0 1
    have hdot : dotProduct r₁ r₁ = 0 := by simpa using h r₁ 0
    have hr₁ : r₁ = 0 := by
      ext i
      have hsq : r₁ i * r₁ i = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ mul_self_nonneg (r₁ j)).mp
          hdot i (Finset.mem_univ i)
      exact mul_self_eq_zero.mp hsq
    exact ⟨hr₁, hr₂⟩
  · rintro ⟨hr₁, hr₂⟩ w wStar
    rw [hr₁, hr₂]
    simp

/-- **Statically condensed equivalence of the elemental weak residual**: when
`enrichedElemKEnr - enrichedElemDEnr ≠ 0`, vanishing of `enrichedElemResidual` for all `(w, wStar)`
is equivalent to solving the condensed system for `u` and recovering `uStar` via
`scalarRecoverEnrichedDof`. -/
theorem enrichedElemResidual_forall_iff_condensed
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (dVals : Fin (d + 1) → ℝ) (ε₁ ε₂ : ℝ)
    (hkd : enrichedElemKEnr T dVals ε₁ ε₂ - enrichedElemDEnr T dVals ε₁ ε₂ ≠ 0)
    (u : Fin (d + 1) → ℝ) (uStar : ℝ) :
    (∀ w wStar, enrichedElemResidual T dVals ε₁ ε₂ u uStar w wStar = 0) ↔
      (scalarCondensedStiffness (enrichedElemK T dVals ε₁ ε₂) (enrichedElemB T dVals ε₁ ε₂)
          (enrichedElemD T dVals ε₁ ε₂) (enrichedElemKEnr T dVals ε₁ ε₂)
          (enrichedElemDEnr T dVals ε₁ ε₂) *ᵥ u = 0 ∧
        uStar = scalarRecoverEnrichedDof (enrichedElemB T dVals ε₁ ε₂)
          (enrichedElemD T dVals ε₁ ε₂) (enrichedElemKEnr T dVals ε₁ ε₂)
          (enrichedElemDEnr T dVals ε₁ ε₂) u) := by
  rw [enrichedElemResidual_forall_iff_blockSystem]
  exact scalarCondensedStiffness_mulVec_zero_iff (enrichedElemK T dVals ε₁ ε₂)
    (enrichedElemB T dVals ε₁ ε₂) (enrichedElemD T dVals ε₁ ε₂)
    (enrichedElemKEnr T dVals ε₁ ε₂) (enrichedElemDEnr T dVals ε₁ ε₂) hkd u uStar

end WeakResidualEquivalence

end FiniteElement
