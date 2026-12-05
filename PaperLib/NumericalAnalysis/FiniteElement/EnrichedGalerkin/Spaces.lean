module

public import PaperLib.NumericalAnalysis.FiniteElement.EnrichedGalerkin.SimplicialMesh

import Mathlib.Analysis.Real.Sqrt

/-!
# Broken Spaces, Facet Operators, and Enriched Galerkin Subspaces

Reusable broken finite element spaces, facet jump/average operators, mesh-dependent inner products
and norms, and the Enriched Galerkin (EG) velocity and pressure subspaces:

1. **Broken spaces, facet operators, and mesh-dependent norms**: `BrokenVelocity`,
   `BrokenPressure`, facet averages `facetAvg` and jumps `facetJump`, pressure averages
   `pressureFacetAvg`, facet jump inner product `facetInner` and norm `facetNorm`, broken `L^2`
   and `H^1` inner products/norms (`brokenVecInner`, `brokenVecNorm`, `brokenGradInner`,
   `brokenGradNorm`, `brokenDivInner`), and broken energy norm (`energyNormSq`, `energyNorm`).
2. **Enriched Galerkin subspaces and direct sum decomposition**: continuous piecewise linear
   subspace `conformingP1Submodule` ($\mathbf{C}_h$), centroid-centered piecewise linear
   enrichment basis `centroidEnrichmentBasis` ($\mathbf{\Phi}_K(x) = x - x_K$), enrichment
   subspace `enrichmentSubmodule` ($\mathbf{D}_h$) with linear isomorphism `enrichmentOfCoeff`,
   EG velocity space `egVelocitySubmodule` ($\mathbf{V}_h = \mathbf{C}_h \oplus \mathbf{D}_h$),
   direct sum disjointness `disjoint_conformingP1_enrichment` and canonical projections `splitC`
   and `splitD` under `HasBoundaryPropagatingMesh`, and zero-mean pressure space
   `egPressureSubmodule` ($\mathbf{Q}_h$).

## Main declarations

* `FiniteElement.EnrichedGalerkin.BrokenVelocity`,
  `FiniteElement.EnrichedGalerkin.BrokenPressure`,
  `FiniteElement.EnrichedGalerkin.facetAvg`,
  `FiniteElement.EnrichedGalerkin.facetJump`,
  `FiniteElement.EnrichedGalerkin.pressureFacetAvg`,
  `FiniteElement.EnrichedGalerkin.facetInner`,
  `FiniteElement.EnrichedGalerkin.facetNorm`,
  `FiniteElement.EnrichedGalerkin.brokenVecInner`,
  `FiniteElement.EnrichedGalerkin.brokenVecNorm`,
  `FiniteElement.EnrichedGalerkin.brokenGradInner`,
  `FiniteElement.EnrichedGalerkin.brokenGradNorm`,
  `FiniteElement.EnrichedGalerkin.brokenDivInner`,
  `FiniteElement.EnrichedGalerkin.energyNormSq`,
  `FiniteElement.EnrichedGalerkin.energyNorm`.
* `FiniteElement.EnrichedGalerkin.conformingP1Submodule`,
  `FiniteElement.EnrichedGalerkin.centroidEnrichmentBasis`,
  `FiniteElement.EnrichedGalerkin.enrichmentCoeffMap`,
  `FiniteElement.EnrichedGalerkin.enrichmentSubmodule`,
  `FiniteElement.EnrichedGalerkin.enrichmentOfCoeff`,
  `FiniteElement.EnrichedGalerkin.egVelocitySubmodule`,
  `FiniteElement.EnrichedGalerkin.BoundaryReachable`,
  `FiniteElement.EnrichedGalerkin.HasBoundaryPropagatingMesh`,
  `FiniteElement.EnrichedGalerkin.disjoint_conformingP1_enrichment`,
  `FiniteElement.EnrichedGalerkin.splitC`,
  `FiniteElement.EnrichedGalerkin.splitD`,
  `FiniteElement.EnrichedGalerkin.egPressureSubmodule`.
-/

public section

namespace FiniteElement.EnrichedGalerkin

open scoped InnerProductSpace Matrix.Norms.Frobenius

universe u₁ u₂ u₃

/-! ### 1. Broken Spaces, Facet Averages/Jumps, and Mesh-Dependent Norms -/

section BrokenSpaces

variable {d : ℕ} [NeZero d] {Elem : Type u₁} {IntFacet : Type u₂} {BdryFacet : Type u₃}

/-- Broken `[P_1(\mathcal{T}_h)]^d` velocity space `Elem → LocalAffineVec d`. -/
abbrev BrokenVelocity (_M : SimplicialMesh d Elem IntFacet BdryFacet) :=
  Elem → LocalAffineVec d

/-- Broken piecewise constant pressure space `P_0(\mathcal{T}_h) = Elem → ℝ`. -/
abbrev BrokenPressure (_M : SimplicialMesh d Elem IntFacet BdryFacet) :=
  Elem → ℝ

/-- Facet average `{v}_e`: `(1/2) • (v_{K_e^+} + v_{K_e^-})` on interior facets `Sum.inl e`,
and `v_{K_e}` on boundary facets `Sum.inr e`. -/
noncomputable def facetAvg (M : SimplicialMesh d Elem IntFacet BdryFacet)
    (v : BrokenVelocity M) : IntFacet ⊕ BdryFacet → LocalAffineVec d
  | Sum.inl e => ((1 / 2 : ℝ)) • (v (M.intElemPos e) + v (M.intElemNeg e))
  | Sum.inr e => v (M.bdryElem e)

@[simp, grind =] theorem facetAvg_inl (M : SimplicialMesh d Elem IntFacet BdryFacet)
    (v : BrokenVelocity M) (e : IntFacet) :
    facetAvg M v (Sum.inl e) = ((1 / 2 : ℝ)) • (v (M.intElemPos e) + v (M.intElemNeg e)) := by
  unfold facetAvg; rfl

@[simp, grind =] theorem facetAvg_inr (M : SimplicialMesh d Elem IntFacet BdryFacet)
    (v : BrokenVelocity M) (e : BdryFacet) :
    facetAvg M v (Sum.inr e) = v (M.bdryElem e) := by unfold facetAvg; rfl

@[simp] theorem facetAvg_zero (M : SimplicialMesh d Elem IntFacet BdryFacet) :
    facetAvg M (0 : BrokenVelocity M) = 0 := by
  ext e; cases e <;> simp

@[simp] theorem facetAvg_add (M : SimplicialMesh d Elem IntFacet BdryFacet)
    (u v : BrokenVelocity M) : facetAvg M (u + v) = facetAvg M u + facetAvg M v := by
  ext e x; cases e <;> simp [smul_add]; abel

@[simp] theorem facetAvg_smul (M : SimplicialMesh d Elem IntFacet BdryFacet)
    (c : ℝ) (v : BrokenVelocity M) : facetAvg M (c • v) = c • facetAvg M v := by
  ext e x; cases e <;> simp [smul_add]; ring

@[simp] theorem facetAvg_sub (M : SimplicialMesh d Elem IntFacet BdryFacet)
    (u v : BrokenVelocity M) : facetAvg M (u - v) = facetAvg M u - facetAvg M v := by
  ext e x; cases e <;> simp [smul_sub]; ring

/-- Facet jump `⟦v⟧_e`: `v_{K_e^+} - v_{K_e^-}` on interior facets `Sum.inl e`,
and `v_{K_e}` on boundary facets `Sum.inr e`. -/
noncomputable def facetJump (M : SimplicialMesh d Elem IntFacet BdryFacet)
    (v : BrokenVelocity M) : IntFacet ⊕ BdryFacet → LocalAffineVec d
  | Sum.inl e => v (M.intElemPos e) - v (M.intElemNeg e)
  | Sum.inr e => v (M.bdryElem e)

@[simp, grind =] theorem facetJump_inl (M : SimplicialMesh d Elem IntFacet BdryFacet)
    (v : BrokenVelocity M) (e : IntFacet) :
    facetJump M v (Sum.inl e) = v (M.intElemPos e) - v (M.intElemNeg e) := by
  unfold facetJump; rfl

@[simp, grind =] theorem facetJump_inr (M : SimplicialMesh d Elem IntFacet BdryFacet)
    (v : BrokenVelocity M) (e : BdryFacet) :
    facetJump M v (Sum.inr e) = v (M.bdryElem e) := by unfold facetJump; rfl

@[simp] theorem facetJump_zero (M : SimplicialMesh d Elem IntFacet BdryFacet) :
    facetJump M (0 : BrokenVelocity M) = 0 := by
  ext e; cases e <;> simp

@[simp] theorem facetJump_add (M : SimplicialMesh d Elem IntFacet BdryFacet)
    (u v : BrokenVelocity M) : facetJump M (u + v) = facetJump M u + facetJump M v := by
  ext e x; cases e <;> simp; abel

@[simp] theorem facetJump_smul (M : SimplicialMesh d Elem IntFacet BdryFacet)
    (c : ℝ) (v : BrokenVelocity M) : facetJump M (c • v) = c • facetJump M v := by
  ext e x; cases e <;> simp [smul_sub]

@[simp] theorem facetJump_sub (M : SimplicialMesh d Elem IntFacet BdryFacet)
    (u v : BrokenVelocity M) : facetJump M (u - v) = facetJump M u - facetJump M v := by
  ext e x; cases e <;> simp; abel

/-- Piecewise constant pressure facet average `{q}_e`: `(1/2) * (q_{K_e^+} + q_{K_e^-})` on
interior facets and `q_{K_e}` on boundary facets. -/
noncomputable def pressureFacetAvg (M : SimplicialMesh d Elem IntFacet BdryFacet)
    (q : BrokenPressure M) : IntFacet ⊕ BdryFacet → ℝ
  | Sum.inl e => (1 / 2 : ℝ) * (q (M.intElemPos e) + q (M.intElemNeg e))
  | Sum.inr e => q (M.bdryElem e)

@[simp, grind =] theorem pressureFacetAvg_inl (M : SimplicialMesh d Elem IntFacet BdryFacet)
    (q : BrokenPressure M) (e : IntFacet) :
    pressureFacetAvg M q (Sum.inl e) =
      (1 / 2 : ℝ) * (q (M.intElemPos e) + q (M.intElemNeg e)) := by
  unfold pressureFacetAvg; rfl

@[simp, grind =] theorem pressureFacetAvg_inr (M : SimplicialMesh d Elem IntFacet BdryFacet)
    (q : BrokenPressure M) (e : BdryFacet) :
    pressureFacetAvg M q (Sum.inr e) = q (M.bdryElem e) := by unfold pressureFacetAvg; rfl

section FiniteElemNorms

variable [Fintype Elem]

/-- Broken $L^2(\Omega)$ inner product `∑_K localVecInner (simplex K) |K| (u K) (v K)`. -/
noncomputable def brokenVecInner (M : SimplicialMesh d Elem IntFacet BdryFacet)
    (u v : BrokenVelocity M) : ℝ :=
  ∑ K : Elem, localVecInner (M.simplex K) (M.elemMeasure K) (u K) (v K)

theorem brokenVecInner_def (M : SimplicialMesh d Elem IntFacet BdryFacet)
    (u v : BrokenVelocity M) :
    brokenVecInner M u v =
      ∑ K : Elem, localVecInner (M.simplex K) (M.elemMeasure K) (u K) (v K) := by
  unfold brokenVecInner; rfl

theorem brokenVecInner_symm (M : SimplicialMesh d Elem IntFacet BdryFacet)
    (u v : BrokenVelocity M) : brokenVecInner M u v = brokenVecInner M v u :=
  Finset.sum_congr rfl fun _ _ ↦ localVecInner_symm _ _ _ _

theorem brokenVecInner_self_nonneg (M : SimplicialMesh d Elem IntFacet BdryFacet)
    (u : BrokenVelocity M) : 0 ≤ brokenVecInner M u u :=
  Finset.sum_nonneg fun K _ ↦ localVecInner_self_nonneg _ (M.elemMeasure_pos K).le _

/-- Broken $L^2(\Omega)$ norm `(brokenVecInner M u u)^{1/2}`. -/
noncomputable def brokenVecNorm (M : SimplicialMesh d Elem IntFacet BdryFacet)
    (u : BrokenVelocity M) : ℝ :=
  Real.sqrt (brokenVecInner M u u)

theorem brokenVecNorm_def (M : SimplicialMesh d Elem IntFacet BdryFacet)
    (u : BrokenVelocity M) : brokenVecNorm M u = Real.sqrt (brokenVecInner M u u) := by
  unfold brokenVecNorm; rfl

theorem brokenVecNorm_nonneg (M : SimplicialMesh d Elem IntFacet BdryFacet)
    (u : BrokenVelocity M) : 0 ≤ brokenVecNorm M u := Real.sqrt_nonneg _

@[simp] theorem brokenVecNorm_sq (M : SimplicialMesh d Elem IntFacet BdryFacet)
    (u : BrokenVelocity M) : brokenVecNorm M u ^ 2 = brokenVecInner M u u :=
  Real.sq_sqrt (brokenVecInner_self_nonneg M u)

/-- Broken $H^1(\Omega)$ gradient inner product `∑_K |K| · (∇u_K : ∇v_K)`. -/
noncomputable def brokenGradInner (M : SimplicialMesh d Elem IntFacet BdryFacet)
    (u v : BrokenVelocity M) : ℝ :=
  ∑ K : Elem, localGradInner (M.elemMeasure K) (u K) (v K)

theorem brokenGradInner_def (M : SimplicialMesh d Elem IntFacet BdryFacet)
    (u v : BrokenVelocity M) :
    brokenGradInner M u v = ∑ K : Elem, localGradInner (M.elemMeasure K) (u K) (v K) := by
  unfold brokenGradInner; rfl

theorem brokenGradInner_symm (M : SimplicialMesh d Elem IntFacet BdryFacet)
    (u v : BrokenVelocity M) : brokenGradInner M u v = brokenGradInner M v u :=
  Finset.sum_congr rfl fun _ _ ↦ localGradInner_symm _ _ _

theorem brokenGradInner_self_nonneg (M : SimplicialMesh d Elem IntFacet BdryFacet)
    (u : BrokenVelocity M) : 0 ≤ brokenGradInner M u u :=
  Finset.sum_nonneg fun K _ ↦ localGradInner_self_nonneg (M.elemMeasure_pos K).le _

/-- Broken $H^1(\Omega)$ gradient seminorm `(brokenGradInner M u u)^{1/2}`. -/
noncomputable def brokenGradNorm (M : SimplicialMesh d Elem IntFacet BdryFacet)
    (u : BrokenVelocity M) : ℝ :=
  Real.sqrt (brokenGradInner M u u)

theorem brokenGradNorm_def (M : SimplicialMesh d Elem IntFacet BdryFacet)
    (u : BrokenVelocity M) : brokenGradNorm M u = Real.sqrt (brokenGradInner M u u) := by
  unfold brokenGradNorm; rfl

theorem brokenGradNorm_nonneg (M : SimplicialMesh d Elem IntFacet BdryFacet)
    (u : BrokenVelocity M) : 0 ≤ brokenGradNorm M u := Real.sqrt_nonneg _

@[simp] theorem brokenGradNorm_sq (M : SimplicialMesh d Elem IntFacet BdryFacet)
    (u : BrokenVelocity M) : brokenGradNorm M u ^ 2 = brokenGradInner M u u :=
  Real.sq_sqrt (brokenGradInner_self_nonneg M u)

/-- Cauchy–Schwarz inequality for `brokenGradInner`. -/
theorem brokenGradInner_le_brokenGradNorm_mul_brokenGradNorm
    (M : SimplicialMesh d Elem IntFacet BdryFacet) (u v : BrokenVelocity M) :
    |brokenGradInner M u v| ≤ brokenGradNorm M u * brokenGradNorm M v := by
  have hsq : brokenGradInner M u v ^ 2 ≤ brokenGradInner M u u * brokenGradInner M v v := by
    let a : Elem → ℝ := fun K ↦ Real.sqrt (M.elemMeasure K) * ‖localAffineGrad (u K)‖
    let b : Elem → ℝ := fun K ↦ Real.sqrt (M.elemMeasure K) * ‖localAffineGrad (v K)‖
    have hsum : |brokenGradInner M u v| ≤ ∑ K : Elem, a K * b K := by
      calc
        |brokenGradInner M u v| ≤ ∑ K : Elem, |localGradInner (M.elemMeasure K) (u K) (v K)| :=
          Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ K : Elem, a K * b K := by
          refine Finset.sum_le_sum fun K _ ↦ ?_
          rw [localGradInner_eq_frobenius, abs_mul, abs_of_nonneg (M.elemMeasure_pos K).le]
          calc
            M.elemMeasure K * |⟪localAffineGrad (u K), localAffineGrad (v K)⟫_ℝ|
              ≤ M.elemMeasure K * (‖localAffineGrad (u K)‖ * ‖localAffineGrad (v K)‖) :=
                mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (M.elemMeasure_pos K).le
            _ = a K * b K := by
              simp only [a, b]
              calc
                M.elemMeasure K * (‖localAffineGrad (u K)‖ * ‖localAffineGrad (v K)‖)
                  = Real.sqrt (M.elemMeasure K) ^ 2 *
                      (‖localAffineGrad (u K)‖ * ‖localAffineGrad (v K)‖) := by
                    rw [Real.sq_sqrt (M.elemMeasure_pos K).le]
                _ = (Real.sqrt (M.elemMeasure K) * ‖localAffineGrad (u K)‖) *
                      (Real.sqrt (M.elemMeasure K) * ‖localAffineGrad (v K)‖) := by ring
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset Elem) a b
    have ha2 : ∑ K : Elem, a K ^ 2 = brokenGradInner M u u := by
      refine Finset.sum_congr rfl fun K _ ↦ ?_
      simp only [a, mul_pow, Real.sq_sqrt (M.elemMeasure_pos K).le,
        localGradInner_self_eq_norm_sq]
    have hb2 : ∑ K : Elem, b K ^ 2 = brokenGradInner M v v := by
      refine Finset.sum_congr rfl fun K _ ↦ ?_
      simp only [b, mul_pow, Real.sq_sqrt (M.elemMeasure_pos K).le,
        localGradInner_self_eq_norm_sq]
    rw [ha2, hb2] at hcs
    calc
      brokenGradInner M u v ^ 2 = |brokenGradInner M u v| ^ 2 := (sq_abs _).symm
      _ ≤ (∑ K : Elem, a K * b K) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hsum 2
      _ ≤ brokenGradInner M u u * brokenGradInner M v v := hcs
  calc
    |brokenGradInner M u v| = Real.sqrt (brokenGradInner M u v ^ 2) := (Real.sqrt_sq_eq_abs _).symm
    _ ≤ Real.sqrt (brokenGradInner M u u * brokenGradInner M v v) := Real.sqrt_le_sqrt hsq
    _ = brokenGradNorm M u * brokenGradNorm M v :=
      Real.sqrt_mul (brokenGradInner_self_nonneg M u) _

/-- Broken divergence-pressure $L^2(\Omega)$ pairing `∑_K |K| · div(v_K) · q_K`. -/
noncomputable def brokenDivInner (M : SimplicialMesh d Elem IntFacet BdryFacet)
    (v : BrokenVelocity M) (q : BrokenPressure M) : ℝ :=
  ∑ K : Elem, M.elemMeasure K * localAffineDiv (v K) * q K

theorem brokenDivInner_def (M : SimplicialMesh d Elem IntFacet BdryFacet)
    (v : BrokenVelocity M) (q : BrokenPressure M) :
    brokenDivInner M v q = ∑ K : Elem, M.elemMeasure K * localAffineDiv (v K) * q K := by
  unfold brokenDivInner; rfl

end FiniteElemNorms

section FiniteFacetNorms

variable [Fintype IntFacet] [Fintype BdryFacet]

/-- Penalty-scaled facet inner product `∑_e (|e| / h_e) · ⟪w₁ e m_e, w₂ e m_e⟫_ℝ` across all
interior and boundary facets. -/
noncomputable def facetInner (M : SimplicialMesh d Elem IntFacet BdryFacet)
    (w₁ w₂ : IntFacet ⊕ BdryFacet → LocalAffineVec d) : ℝ :=
  ∑ e : IntFacet ⊕ BdryFacet,
    (M.facetMeasure e / M.facetSize e) * ⟪w₁ e (M.facetCentroid e), w₂ e (M.facetCentroid e)⟫_ℝ

theorem facetInner_def (M : SimplicialMesh d Elem IntFacet BdryFacet)
    (w₁ w₂ : IntFacet ⊕ BdryFacet → LocalAffineVec d) :
    facetInner M w₁ w₂ =
      ∑ e : IntFacet ⊕ BdryFacet,
        (M.facetMeasure e / M.facetSize e) *
          ⟪w₁ e (M.facetCentroid e), w₂ e (M.facetCentroid e)⟫_ℝ := by unfold facetInner; rfl

theorem facetInner_symm (M : SimplicialMesh d Elem IntFacet BdryFacet)
    (w₁ w₂ : IntFacet ⊕ BdryFacet → LocalAffineVec d) :
    facetInner M w₁ w₂ = facetInner M w₂ w₁ := by
  simp only [facetInner_def]
  exact Finset.sum_congr rfl fun e _ ↦ by rw [real_inner_comm]

theorem facetInner_self_nonneg (M : SimplicialMesh d Elem IntFacet BdryFacet)
    (w : IntFacet ⊕ BdryFacet → LocalAffineVec d) :
    0 ≤ facetInner M w w := by
  refine Finset.sum_nonneg fun e _ ↦ mul_nonneg ?_ real_inner_self_nonneg
  exact div_nonneg (M.facetMeasure_pos e).le (M.facetSize_pos e).le

/-- Penalty-scaled facet norm `(facetInner M w w)^{1/2}`. -/
noncomputable def facetNorm (M : SimplicialMesh d Elem IntFacet BdryFacet)
    (w : IntFacet ⊕ BdryFacet → LocalAffineVec d) : ℝ :=
  Real.sqrt (facetInner M w w)

theorem facetNorm_def (M : SimplicialMesh d Elem IntFacet BdryFacet)
    (w : IntFacet ⊕ BdryFacet → LocalAffineVec d) :
    facetNorm M w = Real.sqrt (facetInner M w w) := by unfold facetNorm; rfl

theorem facetNorm_nonneg (M : SimplicialMesh d Elem IntFacet BdryFacet)
    (w : IntFacet ⊕ BdryFacet → LocalAffineVec d) : 0 ≤ facetNorm M w :=
  Real.sqrt_nonneg _

@[simp] theorem facetNorm_sq (M : SimplicialMesh d Elem IntFacet BdryFacet)
    (w : IntFacet ⊕ BdryFacet → LocalAffineVec d) :
    facetNorm M w ^ 2 = facetInner M w w :=
  Real.sq_sqrt (facetInner_self_nonneg M w)

/-- Cauchy–Schwarz inequality for `facetInner`. -/
theorem facetInner_le_facetNorm_mul_facetNorm (M : SimplicialMesh d Elem IntFacet BdryFacet)
    (w₁ w₂ : IntFacet ⊕ BdryFacet → LocalAffineVec d) :
    |facetInner M w₁ w₂| ≤ facetNorm M w₁ * facetNorm M w₂ := by
  have hsq : facetInner M w₁ w₂ ^ 2 ≤ facetInner M w₁ w₁ * facetInner M w₂ w₂ := by
    let a : IntFacet ⊕ BdryFacet → ℝ := fun e ↦
      Real.sqrt (M.facetMeasure e / M.facetSize e) * ‖w₁ e (M.facetCentroid e)‖
    let b : IntFacet ⊕ BdryFacet → ℝ := fun e ↦
      Real.sqrt (M.facetMeasure e / M.facetSize e) * ‖w₂ e (M.facetCentroid e)‖
    have hsum : |facetInner M w₁ w₂| ≤ ∑ e : IntFacet ⊕ BdryFacet, a e * b e := by
      calc
        |facetInner M w₁ w₂| ≤ ∑ e : IntFacet ⊕ BdryFacet,
            |(M.facetMeasure e / M.facetSize e) *
              ⟪w₁ e (M.facetCentroid e), w₂ e (M.facetCentroid e)⟫_ℝ| :=
          Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ e : IntFacet ⊕ BdryFacet, a e * b e := by
          refine Finset.sum_le_sum fun e _ ↦ ?_
          have hpos : 0 ≤ M.facetMeasure e / M.facetSize e :=
            div_nonneg (M.facetMeasure_pos e).le (M.facetSize_pos e).le
          rw [abs_mul, abs_of_nonneg hpos]
          calc
            (M.facetMeasure e / M.facetSize e) *
                |⟪w₁ e (M.facetCentroid e), w₂ e (M.facetCentroid e)⟫_ℝ|
              ≤ (M.facetMeasure e / M.facetSize e) *
                  (‖w₁ e (M.facetCentroid e)‖ * ‖w₂ e (M.facetCentroid e)‖) :=
                mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) hpos
            _ = a e * b e := by
              simp only [a, b]
              have hsqe : Real.sqrt (M.facetMeasure e / M.facetSize e) ^ 2 =
                  M.facetMeasure e / M.facetSize e := Real.sq_sqrt hpos
              calc
                (M.facetMeasure e / M.facetSize e) *
                    (‖w₁ e (M.facetCentroid e)‖ * ‖w₂ e (M.facetCentroid e)‖)
                  = Real.sqrt (M.facetMeasure e / M.facetSize e) ^ 2 *
                      (‖w₁ e (M.facetCentroid e)‖ * ‖w₂ e (M.facetCentroid e)‖) := by
                    rw [hsqe]
                _ = (Real.sqrt (M.facetMeasure e / M.facetSize e) * ‖w₁ e (M.facetCentroid e)‖) *
                      (Real.sqrt (M.facetMeasure e / M.facetSize e) *
                        ‖w₂ e (M.facetCentroid e)‖) := by ring
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (IntFacet ⊕ BdryFacet)) a b
    have ha2 : ∑ e : IntFacet ⊕ BdryFacet, a e ^ 2 = facetInner M w₁ w₁ := by
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      have hpos : 0 ≤ M.facetMeasure e / M.facetSize e :=
        div_nonneg (M.facetMeasure_pos e).le (M.facetSize_pos e).le
      simp only [a, mul_pow, Real.sq_sqrt hpos, real_inner_self_eq_norm_sq]
    have hb2 : ∑ e : IntFacet ⊕ BdryFacet, b e ^ 2 = facetInner M w₂ w₂ := by
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      have hpos : 0 ≤ M.facetMeasure e / M.facetSize e :=
        div_nonneg (M.facetMeasure_pos e).le (M.facetSize_pos e).le
      simp only [b, mul_pow, Real.sq_sqrt hpos, real_inner_self_eq_norm_sq]
    rw [ha2, hb2] at hcs
    calc
      facetInner M w₁ w₂ ^ 2 = |facetInner M w₁ w₂| ^ 2 := (sq_abs _).symm
      _ ≤ (∑ e : IntFacet ⊕ BdryFacet, a e * b e) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) hsum 2
      _ ≤ facetInner M w₁ w₁ * facetInner M w₂ w₂ := hcs
  calc
    |facetInner M w₁ w₂| = Real.sqrt (facetInner M w₁ w₂ ^ 2) := (Real.sqrt_sq_eq_abs _).symm
    _ ≤ Real.sqrt (facetInner M w₁ w₁ * facetInner M w₂ w₂) := Real.sqrt_le_sqrt hsq
    _ = facetNorm M w₁ * facetNorm M w₂ :=
      Real.sqrt_mul (facetInner_self_nonneg M w₁) _

section FiniteEnergyNorms

variable [Fintype Elem]

/-- Squared mesh-dependent broken $H^1$ energy norm
`‖v‖_{1,h}^2 = brokenGradInner M v v + facetInner M (facetJump M v) (facetJump M v)`. -/
noncomputable def energyNormSq (M : SimplicialMesh d Elem IntFacet BdryFacet)
    (v : BrokenVelocity M) : ℝ :=
  brokenGradInner M v v + facetInner M (facetJump M v) (facetJump M v)

theorem energyNormSq_def (M : SimplicialMesh d Elem IntFacet BdryFacet)
    (v : BrokenVelocity M) :
    energyNormSq M v =
      brokenGradInner M v v + facetInner M (facetJump M v) (facetJump M v) := by
  unfold energyNormSq; rfl

theorem energyNormSq_nonneg (M : SimplicialMesh d Elem IntFacet BdryFacet)
    (v : BrokenVelocity M) : 0 ≤ energyNormSq M v :=
  add_nonneg (brokenGradInner_self_nonneg M v) (facetInner_self_nonneg M _)

/-- Mesh-dependent broken $H^1$ energy norm `(energyNormSq M v)^{1/2}`. -/
noncomputable def energyNorm (M : SimplicialMesh d Elem IntFacet BdryFacet)
    (v : BrokenVelocity M) : ℝ :=
  Real.sqrt (energyNormSq M v)

theorem energyNorm_def (M : SimplicialMesh d Elem IntFacet BdryFacet)
    (v : BrokenVelocity M) : energyNorm M v = Real.sqrt (energyNormSq M v) := by
  unfold energyNorm; rfl

theorem energyNorm_nonneg (M : SimplicialMesh d Elem IntFacet BdryFacet)
    (v : BrokenVelocity M) : 0 ≤ energyNorm M v := Real.sqrt_nonneg _

@[simp] theorem energyNorm_sq (M : SimplicialMesh d Elem IntFacet BdryFacet)
    (v : BrokenVelocity M) : energyNorm M v ^ 2 = energyNormSq M v :=
  Real.sq_sqrt (energyNormSq_nonneg M v)

theorem brokenGradNorm_le_energyNorm (M : SimplicialMesh d Elem IntFacet BdryFacet)
    (v : BrokenVelocity M) : brokenGradNorm M v ≤ energyNorm M v :=
  Real.sqrt_le_sqrt (le_add_of_nonneg_right (facetInner_self_nonneg M _))

theorem facetNorm_facetJump_le_energyNorm (M : SimplicialMesh d Elem IntFacet BdryFacet)
    (v : BrokenVelocity M) : facetNorm M (facetJump M v) ≤ energyNorm M v :=
  Real.sqrt_le_sqrt (le_add_of_nonneg_left (brokenGradInner_self_nonneg M v))

end FiniteEnergyNorms

end FiniteFacetNorms

end BrokenSpaces

/-! ### 2. Enriched Galerkin Subspaces and Direct Sum Decomposition -/

section Subspaces

variable {d : ℕ} [NeZero d] {Elem : Type u₁} {IntFacet : Type u₂} {BdryFacet : Type u₃}

/-- Continuous piecewise linear conforming velocity subspace `\mathbf{C}_h ⊂ BrokenVelocity M`
with homogeneous Dirichlet boundary condition: on every interior and boundary facet `e`, the jump
`facetJump M v e` vanishes at the facet centroid `M.facetCentroid e` and along all vectors
orthogonal to `M.facetNormal e` (hence identically on the facet hyperplane). -/
def conformingP1Submodule (M : SimplicialMesh d Elem IntFacet BdryFacet) :
    Submodule ℝ (BrokenVelocity M) where
  carrier := { v | ∀ e : IntFacet ⊕ BdryFacet,
    facetJump M v e (M.facetCentroid e) = 0 ∧
    ∀ τ : EuclideanSpace ℝ (Fin d), ⟪τ, M.facetNormal e⟫_ℝ = 0 →
      (facetJump M v e).linear τ = 0 }
  zero_mem' e := by simp
  add_mem' {u v} hu hv e := by
    refine ⟨?_, ?_⟩
    · simp [(hu e).1, (hv e).1]
    · intro τ hτ; simp [(hu e).2 τ hτ, (hv e).2 τ hτ]
  smul_mem' c {v} hv e := by
    refine ⟨?_, ?_⟩
    · simp [(hv e).1]
    · intro τ hτ; simp [(hv e).2 τ hτ]

theorem mem_conformingP1Submodule_iff (M : SimplicialMesh d Elem IntFacet BdryFacet)
    (v : BrokenVelocity M) :
    v ∈ conformingP1Submodule M ↔
      ∀ e : IntFacet ⊕ BdryFacet,
        facetJump M v e (M.facetCentroid e) = 0 ∧
        ∀ τ : EuclideanSpace ℝ (Fin d), ⟪τ, M.facetNormal e⟫_ℝ = 0 →
          (facetJump M v e).linear τ = 0 := by unfold conformingP1Submodule; rfl

theorem facetJump_centroid_eq_zero_of_mem_conformingP1
    {M : SimplicialMesh d Elem IntFacet BdryFacet} {v : BrokenVelocity M}
    (hv : v ∈ conformingP1Submodule M) (e : IntFacet ⊕ BdryFacet) :
    facetJump M v e (M.facetCentroid e) = 0 :=
  (hv e).1

/-- Elementwise centroid-centered linear enrichment basis function `\mathbf{\Phi}_K(x) = x - x_K`
on element `K`. -/
noncomputable def centroidEnrichmentBasis (M : SimplicialMesh d Elem IntFacet BdryFacet)
    (K : Elem) : LocalAffineVec d :=
  AffineMap.id ℝ (EuclideanSpace ℝ (Fin d)) -
    AffineMap.const ℝ (EuclideanSpace ℝ (Fin d)) (FiniteElement.simplexBarycenter (M.simplex K))

theorem centroidEnrichmentBasis_def (M : SimplicialMesh d Elem IntFacet BdryFacet) (K : Elem) :
    centroidEnrichmentBasis M K =
      AffineMap.id ℝ (EuclideanSpace ℝ (Fin d)) -
        AffineMap.const ℝ (EuclideanSpace ℝ (Fin d))
          (FiniteElement.simplexBarycenter (M.simplex K)) := by
  unfold centroidEnrichmentBasis; rfl

@[simp, grind =] theorem centroidEnrichmentBasis_apply
    (M : SimplicialMesh d Elem IntFacet BdryFacet) (K : Elem) (x : EuclideanSpace ℝ (Fin d)) :
    centroidEnrichmentBasis M K x = x - FiniteElement.simplexBarycenter (M.simplex K) := by
  unfold centroidEnrichmentBasis; rfl

theorem centroidEnrichmentBasis_apply_barycenter
    (M : SimplicialMesh d Elem IntFacet BdryFacet) (K : Elem) :
    centroidEnrichmentBasis M K (FiniteElement.simplexBarycenter (M.simplex K)) = 0 := by
  rw [centroidEnrichmentBasis_apply, sub_self]

@[simp] theorem localAffineGrad_centroidEnrichmentBasis
    (M : SimplicialMesh d Elem IntFacet BdryFacet) (K : Elem) :
    localAffineGrad (centroidEnrichmentBasis M K) = 1 := by
  ext r c
  simp only [localAffineGrad_apply, centroidEnrichmentBasis_def, AffineMap.sub_linear,
    AffineMap.id_linear, AffineMap.const_linear, LinearMap.id_apply, sub_zero,
    Matrix.one_apply, PiLp.single_apply]

@[simp] theorem localAffineDiv_centroidEnrichmentBasis
    (M : SimplicialMesh d Elem IntFacet BdryFacet) (K : Elem) :
    localAffineDiv (centroidEnrichmentBasis M K) = (d : ℝ) := by
  simp [localAffineDiv_def]

/-- Linear map sending elementwise scalar coefficients `c : Elem → ℝ` to the broken velocity
`K ↦ c K • \mathbf{\Phi}_K`. -/
noncomputable def enrichmentCoeffMap (M : SimplicialMesh d Elem IntFacet BdryFacet) :
    (Elem → ℝ) →ₗ[ℝ] BrokenVelocity M where
  toFun c K := c K • centroidEnrichmentBasis M K
  map_add' c₁ c₂ := by ext K x; simp [add_smul]
  map_smul' a c := by ext K x; simp [smul_smul]

theorem enrichmentCoeffMap_def (M : SimplicialMesh d Elem IntFacet BdryFacet) (c : Elem → ℝ) :
    enrichmentCoeffMap M c = fun K ↦ c K • centroidEnrichmentBasis M K := by
  unfold enrichmentCoeffMap; rfl

@[simp, grind =] theorem enrichmentCoeffMap_apply (M : SimplicialMesh d Elem IntFacet BdryFacet)
    (c : Elem → ℝ) (K : Elem) :
    enrichmentCoeffMap M c K = c K • centroidEnrichmentBasis M K := by
  unfold enrichmentCoeffMap; rfl

/-- Injectivity of `enrichmentCoeffMap M`: since `div(\mathbf{\Phi}_K) = d ≠ 0`,
`c K • \mathbf{\Phi}_K = 0` implies `c K = 0`. -/
theorem enrichmentCoeffMap_injective (M : SimplicialMesh d Elem IntFacet BdryFacet) :
    Function.Injective (enrichmentCoeffMap M) := by
  intro c₁ c₂ h
  ext K
  have hK : c₁ K • centroidEnrichmentBasis M K = c₂ K • centroidEnrichmentBasis M K :=
    congrFun h K
  have hdiv := congrArg localAffineDiv hK
  simp only [localAffineDiv_smul, localAffineDiv_centroidEnrichmentBasis] at hdiv
  have hd : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  exact mul_right_cancel₀ hd hdiv

/-- Discontinuous piecewise linear enrichment subspace
`\mathbf{D}_h = \mathrm{span}\{\mathbf{\Phi}_K\}` of `BrokenVelocity M`. -/
noncomputable def enrichmentSubmodule (M : SimplicialMesh d Elem IntFacet BdryFacet) :
    Submodule ℝ (BrokenVelocity M) :=
  LinearMap.range (enrichmentCoeffMap M)

theorem mem_enrichmentSubmodule_iff (M : SimplicialMesh d Elem IntFacet BdryFacet)
    (v : BrokenVelocity M) :
    v ∈ enrichmentSubmodule M ↔
      ∃ c : Elem → ℝ, ∀ K : Elem, v K = c K • centroidEnrichmentBasis M K := by
  unfold enrichmentSubmodule
  simp only [LinearMap.mem_range, enrichmentCoeffMap_def, funext_iff]
  constructor
  · rintro ⟨c, hc⟩; exact ⟨c, fun K ↦ (hc K).symm⟩
  · rintro ⟨c, hc⟩; exact ⟨c, fun K ↦ (hc K).symm⟩

/-- Linear isomorphism `(Elem → ℝ) ≃ₗ[ℝ] enrichmentSubmodule M` identifying elementwise scalar
enrichment coefficients with `\mathbf{D}_h`. -/
noncomputable def enrichmentOfCoeff (M : SimplicialMesh d Elem IntFacet BdryFacet) :
    (Elem → ℝ) ≃ₗ[ℝ] enrichmentSubmodule M :=
  LinearEquiv.ofInjective (enrichmentCoeffMap M) (enrichmentCoeffMap_injective M)

@[simp, grind =] theorem enrichmentOfCoeff_apply (M : SimplicialMesh d Elem IntFacet BdryFacet)
    (c : Elem → ℝ) :
    (enrichmentOfCoeff M c : BrokenVelocity M) = enrichmentCoeffMap M c := by
  unfold enrichmentOfCoeff; rfl

theorem enrichmentOfCoeff_symm_apply_spec (M : SimplicialMesh d Elem IntFacet BdryFacet)
    (v : enrichmentSubmodule M) (K : Elem) :
    (v : BrokenVelocity M) K = (enrichmentOfCoeff M).symm v K • centroidEnrichmentBasis M K := by
  have h := congrFun (congrArg Subtype.val ((enrichmentOfCoeff M).apply_symm_apply v)) K
  simpa only [enrichmentOfCoeff_apply, enrichmentCoeffMap_apply] using h.symm

/-- Enriched Galerkin velocity space `\mathbf{V}_h = \mathbf{C}_h + \mathbf{D}_h`. -/
noncomputable def egVelocitySubmodule (M : SimplicialMesh d Elem IntFacet BdryFacet) :
    Submodule ℝ (BrokenVelocity M) :=
  conformingP1Submodule M ⊔ enrichmentSubmodule M

/-- Inductive reachability of an element `K` from boundary facets across interior facets. -/
inductive BoundaryReachable (M : SimplicialMesh d Elem IntFacet BdryFacet) : Elem → Prop where
  | of_bdry (e : BdryFacet) : BoundaryReachable M (M.bdryElem e)
  | of_int_pos (e : IntFacet) :
      BoundaryReachable M (M.intElemPos e) → BoundaryReachable M (M.intElemNeg e)
  | of_int_neg (e : IntFacet) :
      BoundaryReachable M (M.intElemNeg e) → BoundaryReachable M (M.intElemPos e)

/-- Geometric non-degeneracy and boundary-connectivity hypothesis on a simplicial mesh:
facet centroids do not coincide with incident element barycenters, and every element is
reachable from a boundary facet across interior facets. -/
@[expose] def HasBoundaryPropagatingMesh (M : SimplicialMesh d Elem IntFacet BdryFacet) : Prop :=
  (∀ e : BdryFacet,
    M.bdryFacetCentroid e ≠ FiniteElement.simplexBarycenter (M.simplex (M.bdryElem e))) ∧
  (∀ e : IntFacet,
    M.intFacetCentroid e ≠ FiniteElement.simplexBarycenter (M.simplex (M.intElemPos e))) ∧
  (∀ e : IntFacet,
    M.intFacetCentroid e ≠ FiniteElement.simplexBarycenter (M.simplex (M.intElemNeg e))) ∧
  (∀ K : Elem, BoundaryReachable M K)

/-- Direct-sum disjointness `\mathbf{C}_h \cap \mathbf{D}_h = \{0\}` on any boundary-propagating
simplicial mesh. -/
theorem disjoint_conformingP1_enrichment {M : SimplicialMesh d Elem IntFacet BdryFacet}
    (hprop : HasBoundaryPropagatingMesh M) :
    Disjoint (conformingP1Submodule M) (enrichmentSubmodule M) := by
  rw [Submodule.disjoint_def]
  intro v hvC hvD
  obtain ⟨c, hc⟩ := (mem_enrichmentSubmodule_iff M v).mp hvD
  obtain ⟨hbdry_ne, hint_pos_ne, hint_neg_ne, hreach⟩ := hprop
  have hc_zero : ∀ K : Elem, c K = 0 := by
    intro K
    induction hreach K with
    | of_bdry e =>
      have hj := facetJump_centroid_eq_zero_of_mem_conformingP1 hvC (Sum.inr e)
      rw [facetJump_inr, SimplicialMesh.facetCentroid_inr, hc, FunLike.coe_smul, Pi.smul_apply,
        centroidEnrichmentBasis_apply, smul_eq_zero] at hj
      exact hj.resolve_right (sub_ne_zero.mpr (hbdry_ne e))
    | of_int_pos e _ ih =>
      have hj := facetJump_centroid_eq_zero_of_mem_conformingP1 hvC (Sum.inl e)
      rw [facetJump_inl, SimplicialMesh.facetCentroid_inl, FunLike.coe_sub, Pi.sub_apply, hc, hc,
        ih, zero_smul, FunLike.coe_zero, Pi.zero_apply, zero_sub, neg_eq_zero,
        FunLike.coe_smul, Pi.smul_apply, centroidEnrichmentBasis_apply, smul_eq_zero] at hj
      exact hj.resolve_right (sub_ne_zero.mpr (hint_neg_ne e))
    | of_int_neg e _ ih =>
      have hj := facetJump_centroid_eq_zero_of_mem_conformingP1 hvC (Sum.inl e)
      rw [facetJump_inl, SimplicialMesh.facetCentroid_inl, FunLike.coe_sub, Pi.sub_apply, hc, hc,
        ih, zero_smul, FunLike.coe_zero, Pi.zero_apply, sub_zero,
        FunLike.coe_smul, Pi.smul_apply, centroidEnrichmentBasis_apply, smul_eq_zero] at hj
      exact hj.resolve_right (sub_ne_zero.mpr (hint_pos_ne e))
  ext K x
  rw [hc K, hc_zero K, zero_smul]; rfl

private noncomputable def egSumMap (M : SimplicialMesh d Elem IntFacet BdryFacet) :
    (conformingP1Submodule M × enrichmentSubmodule M) →ₗ[ℝ] egVelocitySubmodule M where
  toFun p := ⟨(p.1 : BrokenVelocity M) + (p.2 : BrokenVelocity M),
    Submodule.add_mem_sup p.1.2 p.2.2⟩
  map_add' p q := by ext K x; simp; abel
  map_smul' c p := by ext K x; simp [smul_add]

private noncomputable def egProdEquiv {M : SimplicialMesh d Elem IntFacet BdryFacet}
    (hprop : HasBoundaryPropagatingMesh M) :
    (conformingP1Submodule M × enrichmentSubmodule M) ≃ₗ[ℝ] egVelocitySubmodule M :=
  LinearEquiv.ofBijective (egSumMap M)
    ⟨by
      intro p q hpq
      have hval : (p.1 : BrokenVelocity M) + (p.2 : BrokenVelocity M) =
          (q.1 : BrokenVelocity M) + (q.2 : BrokenVelocity M) := congrArg Subtype.val hpq
      have hdiff : (p.1 : BrokenVelocity M) - (q.1 : BrokenVelocity M) =
          (q.2 : BrokenVelocity M) - (p.2 : BrokenVelocity M) := by
        ext K x i
        have hk := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v.ofLp i)
          (DFunLike.congr_fun (congrFun hval K) x)
        simp only [Pi.add_apply, FunLike.coe_add, PiLp.add_apply] at hk
        simp only [Pi.sub_apply, FunLike.coe_sub, PiLp.sub_apply]
        linarith
      have hmemC : (p.1 : BrokenVelocity M) - (q.1 : BrokenVelocity M) ∈ conformingP1Submodule M :=
        Submodule.sub_mem _ p.1.2 q.1.2
      have hmemD : (p.1 : BrokenVelocity M) - (q.1 : BrokenVelocity M) ∈ enrichmentSubmodule M := by
        rw [hdiff]; exact Submodule.sub_mem _ q.2.2 p.2.2
      have hzero : (p.1 : BrokenVelocity M) - (q.1 : BrokenVelocity M) = 0 :=
        Submodule.disjoint_def.mp (disjoint_conformingP1_enrichment hprop) _ hmemC hmemD
      have hp1 : p.1 = q.1 := Subtype.ext (sub_eq_zero.mp hzero)
      have hp2 : p.2 = q.2 := by
        rw [hzero] at hdiff
        exact Subtype.ext (sub_eq_zero.mp hdiff.symm).symm
      exact Prod.ext hp1 hp2,
     by
      rintro ⟨v, hv⟩
      rw [egVelocitySubmodule, Submodule.mem_sup] at hv
      obtain ⟨vC, hvC, vD, hvD, rfl⟩ := hv
      exact ⟨(⟨vC, hvC⟩, ⟨vD, hvD⟩), rfl⟩⟩

/-- Canonical conforming `\mathbf{C}_h` projection of an EG velocity `v ∈ \mathbf{V}_h`. -/
noncomputable def splitC (M : SimplicialMesh d Elem IntFacet BdryFacet)
    (hprop : HasBoundaryPropagatingMesh M) :
    egVelocitySubmodule M →ₗ[ℝ] conformingP1Submodule M :=
  (LinearMap.fst ℝ (conformingP1Submodule M) (enrichmentSubmodule M)).comp
    (egProdEquiv hprop).symm.toLinearMap

/-- Canonical discontinuous enrichment `\mathbf{D}_h` projection of an EG velocity
`v ∈ \mathbf{V}_h`. -/
noncomputable def splitD (M : SimplicialMesh d Elem IntFacet BdryFacet)
    (hprop : HasBoundaryPropagatingMesh M) :
    egVelocitySubmodule M →ₗ[ℝ] enrichmentSubmodule M :=
  (LinearMap.snd ℝ (conformingP1Submodule M) (enrichmentSubmodule M)).comp
    (egProdEquiv hprop).symm.toLinearMap

/-- Every `v ∈ \mathbf{V}_h` decomposes as `v = splitC v + splitD v`. -/
theorem eq_splitC_add_splitD (M : SimplicialMesh d Elem IntFacet BdryFacet)
    (hprop : HasBoundaryPropagatingMesh M) (v : egVelocitySubmodule M) :
    (v : BrokenVelocity M) =
      (splitC M hprop v : BrokenVelocity M) + (splitD M hprop v : BrokenVelocity M) := by
  have h := congrArg Subtype.val ((egProdEquiv hprop).apply_symm_apply v)
  exact h.symm

/-- Uniqueness of the `\mathbf{V}_h = \mathbf{C}_h \oplus \mathbf{D}_h` decomposition. -/
theorem splitC_splitD_unique (M : SimplicialMesh d Elem IntFacet BdryFacet)
    (hprop : HasBoundaryPropagatingMesh M) (v : egVelocitySubmodule M)
    (vC : conformingP1Submodule M) (vD : enrichmentSubmodule M)
    (hv : (v : BrokenVelocity M) = (vC : BrokenVelocity M) + (vD : BrokenVelocity M)) :
    splitC M hprop v = vC ∧ splitD M hprop v = vD := by
  have hpair : egProdEquiv hprop (vC, vD) = v := Subtype.ext hv.symm
  have hsymm := congrArg (egProdEquiv hprop).symm hpair
  rw [(egProdEquiv hprop).symm_apply_apply] at hsymm
  exact ⟨(congrArg Prod.fst hsymm).symm, (congrArg Prod.snd hsymm).symm⟩

/-- Global volume-weighted pressure mean `q ↦ ∑_K |K| · q_K`. -/
noncomputable def globalPressureMean (M : SimplicialMesh d Elem IntFacet BdryFacet)
    [Fintype Elem] : BrokenPressure M →ₗ[ℝ] ℝ where
  toFun q := ∑ K : Elem, M.elemMeasure K * q K
  map_add' q₁ q₂ := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' c q := by simp [mul_left_comm, ← Finset.mul_sum]

/-- Zero-mean piecewise constant EG pressure subspace
`\mathbf{Q}_h = \{q ∈ P_0(\mathcal{T}_h) : ∑_K |K| q_K = 0\}`. -/
noncomputable def egPressureSubmodule (M : SimplicialMesh d Elem IntFacet BdryFacet)
    [Fintype Elem] : Submodule ℝ (BrokenPressure M) :=
  LinearMap.ker (globalPressureMean M)

theorem mem_egPressureSubmodule_iff (M : SimplicialMesh d Elem IntFacet BdryFacet)
    [Fintype Elem] (q : BrokenPressure M) :
    q ∈ egPressureSubmodule M ↔ ∑ K : Elem, M.elemMeasure K * q K = 0 := by
  unfold egPressureSubmodule globalPressureMean; rfl

end Subspaces

end FiniteElement.EnrichedGalerkin
