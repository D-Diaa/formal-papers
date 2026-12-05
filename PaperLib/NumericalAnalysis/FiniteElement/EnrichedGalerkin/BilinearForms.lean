module

public import PaperLib.NumericalAnalysis.FiniteElement.EnrichedGalerkin.Spaces

import Mathlib.Analysis.Real.Sqrt

/-!
# IPDG Bilinear Forms, Coercivity, Continuity, and Spectral Equivalence

Reusable symmetric interior-penalty discontinuous Galerkin (IPDG) bilinear forms, velocity-pressure
divergence coupling, coercivity and boundedness theorems, and diagonal enrichment spectral
equivalence for Enriched Galerkin (EG) methods:

1. **Bilinear forms**: normal trace of average gradient `avgGradNormal`, symmetric IPDG form
   `ipdgBilin` ($\mathbf{a}$), velocity-pressure coupling `divPressureBilin` ($\mathbf{b}$) with
   Galerkin consistency `divPressureBilin_of_mem_conformingP1`, energy form `energyBilin`
   ($\mathbf{a}_{\mathcal{E}}$), and element-diagonal preconditioner form `diagEnergyBilin`
   ($\mathbf{d}_{\mathcal{E}}$).
2. **Stability and spectral equivalence**: discrete gradient-trace bound `HasGradTraceBound`,
   coercivity (`ipdgBilin_coercive`) and continuity (`ipdgBilin_continuous`), local facet inverse
   bound `HasLocalFacetInverseBound`, and two-sided spectral equivalence
   (`energyBilin_le_diagEnergyBilin`, `diagEnergyBilin_le_energyBilin`) on $\mathbf{D}_h$.

## Main declarations

* `FiniteElement.EnrichedGalerkin.avgGradNormal`,
  `FiniteElement.EnrichedGalerkin.ipdgBilin`,
  `FiniteElement.EnrichedGalerkin.divPressureBilin`,
  `FiniteElement.EnrichedGalerkin.divPressureBilin_of_mem_conformingP1`,
  `FiniteElement.EnrichedGalerkin.energyBilin`,
  `FiniteElement.EnrichedGalerkin.diagEnergyBilin`.
* `FiniteElement.EnrichedGalerkin.HasGradTraceBound`,
  `FiniteElement.EnrichedGalerkin.ipdgBilin_coercive`,
  `FiniteElement.EnrichedGalerkin.ipdgBilin_continuous`,
  `FiniteElement.EnrichedGalerkin.HasLocalFacetInverseBound`,
  `FiniteElement.EnrichedGalerkin.energyBilin_le_diagEnergyBilin`,
  `FiniteElement.EnrichedGalerkin.diagEnergyBilin_le_energyBilin`.
-/

public section

namespace FiniteElement.EnrichedGalerkin

open scoped InnerProductSpace Matrix.Norms.Frobenius

universe u₁ u₂ u₃

/-! ### 1. IPDG and Pressure-Divergence Bilinear Forms, Stability, and Spectral Equivalence -/

section BilinearForms

variable {d : ℕ} [NeZero d] {Elem : Type u₁} {IntFacet : Type u₂} {BdryFacet : Type u₃}

omit [NeZero d] in
/-- Euclidean vector product `A * v` for a `d × d` real matrix `A` and
`v : EuclideanSpace ℝ (Fin d)`. -/
noncomputable def matMulVecEuclidean (A : Matrix (Fin d) (Fin d) ℝ)
    (n : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (A.mulVec n.ofLp)

omit [NeZero d] in
theorem matMulVecEuclidean_def (A : Matrix (Fin d) (Fin d) ℝ)
    (n : EuclideanSpace ℝ (Fin d)) :
    matMulVecEuclidean A n = WithLp.toLp 2 (A.mulVec n.ofLp) := by
  unfold matMulVecEuclidean; rfl

/-- Normal trace of the average gradient `\{\nabla u\}_e n_e` on interior and boundary facets. -/
noncomputable def avgGradNormal (M : SimplicialMesh d Elem IntFacet BdryFacet)
    (u : BrokenVelocity M) : IntFacet ⊕ BdryFacet → EuclideanSpace ℝ (Fin d)
  | Sum.inl e => ((1 / 2 : ℝ)) •
      (matMulVecEuclidean (localAffineGrad (u (M.intElemPos e))) (M.intNormal e) +
       matMulVecEuclidean (localAffineGrad (u (M.intElemNeg e))) (M.intNormal e))
  | Sum.inr e => matMulVecEuclidean (localAffineGrad (u (M.bdryElem e))) (M.bdryNormal e)

@[simp, grind =] theorem avgGradNormal_inl (M : SimplicialMesh d Elem IntFacet BdryFacet)
    (u : BrokenVelocity M) (e : IntFacet) :
    avgGradNormal M u (Sum.inl e) = ((1 / 2 : ℝ)) •
      (matMulVecEuclidean (localAffineGrad (u (M.intElemPos e))) (M.intNormal e) +
       matMulVecEuclidean (localAffineGrad (u (M.intElemNeg e))) (M.intNormal e)) := by
  unfold avgGradNormal; rfl

@[simp, grind =] theorem avgGradNormal_inr (M : SimplicialMesh d Elem IntFacet BdryFacet)
    (u : BrokenVelocity M) (e : BdryFacet) :
    avgGradNormal M u (Sum.inr e) =
      matMulVecEuclidean (localAffineGrad (u (M.bdryElem e))) (M.bdryNormal e) := by
  unfold avgGradNormal; rfl

section FiniteMeshBilinear

variable [Fintype Elem] [Fintype IntFacet] [Fintype BdryFacet]

/-- Symmetric interior-penalty discontinuous Galerkin (IPDG) bilinear form `\mathbf{a}(u, v)`:
`ν · (∇_h u, ∇_h v) - ν ∑_e |e| ⟪{∇u}_e n_e, ⟦v⟧_e(m_e)⟫ - ν ∑_e |e| ⟪{∇v}_e n_e, ⟦u⟧_e(m_e)⟫`
`+ ν ρ · facetInner M ⟦u⟧ ⟦v⟧`. -/
noncomputable def ipdgBilin (M : SimplicialMesh d Elem IntFacet BdryFacet)
    (ν ρ : ℝ) (u v : BrokenVelocity M) : ℝ :=
  ν * brokenGradInner M u v -
    ν * ∑ e : IntFacet ⊕ BdryFacet,
      M.facetMeasure e * ⟪avgGradNormal M u e, facetJump M v e (M.facetCentroid e)⟫_ℝ -
    ν * ∑ e : IntFacet ⊕ BdryFacet,
      M.facetMeasure e * ⟪avgGradNormal M v e, facetJump M u e (M.facetCentroid e)⟫_ℝ +
    ν * ρ * facetInner M (facetJump M u) (facetJump M v)

theorem ipdgBilin_def (M : SimplicialMesh d Elem IntFacet BdryFacet)
    (ν ρ : ℝ) (u v : BrokenVelocity M) :
    ipdgBilin M ν ρ u v =
      ν * brokenGradInner M u v -
        ν * ∑ e : IntFacet ⊕ BdryFacet,
          M.facetMeasure e * ⟪avgGradNormal M u e, facetJump M v e (M.facetCentroid e)⟫_ℝ -
        ν * ∑ e : IntFacet ⊕ BdryFacet,
          M.facetMeasure e * ⟪avgGradNormal M v e, facetJump M u e (M.facetCentroid e)⟫_ℝ +
        ν * ρ * facetInner M (facetJump M u) (facetJump M v) := by unfold ipdgBilin; rfl

theorem ipdgBilin_symm (M : SimplicialMesh d Elem IntFacet BdryFacet)
    (ν ρ : ℝ) (u v : BrokenVelocity M) :
    ipdgBilin M ν ρ u v = ipdgBilin M ν ρ v u := by
  simp only [ipdgBilin_def]
  rw [brokenGradInner_symm M u v, facetInner_symm M (facetJump M u) (facetJump M v)]
  ring

/-- Velocity-pressure coupling bilinear form `\mathbf{b}(v, q)`:
`-brokenDivInner M v q + ∑_e |e| · ⟪⟦v⟧_e(m_e), n_e⟫_ℝ · {q}_e`. -/
noncomputable def divPressureBilin (M : SimplicialMesh d Elem IntFacet BdryFacet)
    (v : BrokenVelocity M) (q : BrokenPressure M) : ℝ :=
  -brokenDivInner M v q +
    ∑ e : IntFacet ⊕ BdryFacet,
      M.facetMeasure e * ⟪facetJump M v e (M.facetCentroid e), M.facetNormal e⟫_ℝ *
        pressureFacetAvg M q e

theorem divPressureBilin_def (M : SimplicialMesh d Elem IntFacet BdryFacet)
    (v : BrokenVelocity M) (q : BrokenPressure M) :
    divPressureBilin M v q =
      -brokenDivInner M v q +
        ∑ e : IntFacet ⊕ BdryFacet,
          M.facetMeasure e * ⟪facetJump M v e (M.facetCentroid e), M.facetNormal e⟫_ℝ *
            pressureFacetAvg M q e := by unfold divPressureBilin; rfl

/-- Galerkin consistency of `divPressureBilin` on `\mathbf{C}_h`: jump terms vanish. -/
theorem divPressureBilin_of_mem_conformingP1 {M : SimplicialMesh d Elem IntFacet BdryFacet}
    {v : BrokenVelocity M} (hv : v ∈ conformingP1Submodule M) (q : BrokenPressure M) :
    divPressureBilin M v q = -brokenDivInner M v q := by
  rw [divPressureBilin_def]
  have hsum : ∑ e : IntFacet ⊕ BdryFacet,
      M.facetMeasure e * ⟪facetJump M v e (M.facetCentroid e), M.facetNormal e⟫_ℝ *
        pressureFacetAvg M q e = 0 := by
    refine Finset.sum_eq_zero fun e _ ↦ ?_
    rw [facetJump_centroid_eq_zero_of_mem_conformingP1 hv e, inner_zero_left, mul_zero, zero_mul]
  rw [hsum, add_zero]

/-- Positive-definite broken energy bilinear form `\mathbf{a}_{\mathcal{E}}(u, v)`:
`ν · brokenGradInner M u v + ν ρ · facetInner M (facetJump M u) (facetJump M v)`. -/
noncomputable def energyBilin (M : SimplicialMesh d Elem IntFacet BdryFacet)
    (ν ρ : ℝ) (u v : BrokenVelocity M) : ℝ :=
  ν * brokenGradInner M u v + ν * ρ * facetInner M (facetJump M u) (facetJump M v)

theorem energyBilin_def (M : SimplicialMesh d Elem IntFacet BdryFacet)
    (ν ρ : ℝ) (u v : BrokenVelocity M) :
    energyBilin M ν ρ u v =
      ν * brokenGradInner M u v + ν * ρ * facetInner M (facetJump M u) (facetJump M v) := by
  unfold energyBilin; rfl

theorem energyBilin_symm (M : SimplicialMesh d Elem IntFacet BdryFacet)
    (ν ρ : ℝ) (u v : BrokenVelocity M) :
    energyBilin M ν ρ u v = energyBilin M ν ρ v u := by
  simp only [energyBilin_def]
  rw [brokenGradInner_symm M u v, facetInner_symm M (facetJump M u) (facetJump M v)]

/-- Element-diagonal energy bilinear form `\mathbf{d}_{\mathcal{E}}(u, v)` decoupling interior
facet cross-terms into elementwise diagonal contributions. -/
noncomputable def diagEnergyBilin (M : SimplicialMesh d Elem IntFacet BdryFacet)
    (ν ρ : ℝ) (u v : BrokenVelocity M) : ℝ :=
  ν * brokenGradInner M u v +
    ν * ρ * (∑ e : IntFacet, (M.intFacetMeasure e / M.intFacetSize e) *
      (⟪u (M.intElemPos e) (M.intFacetCentroid e), v (M.intElemPos e) (M.intFacetCentroid e)⟫_ℝ +
       ⟪u (M.intElemNeg e) (M.intFacetCentroid e), v (M.intElemNeg e) (M.intFacetCentroid e)⟫_ℝ)) +
    ν * ρ * (∑ e : BdryFacet, (M.bdryFacetMeasure e / M.bdryFacetSize e) *
      ⟪u (M.bdryElem e) (M.bdryFacetCentroid e), v (M.bdryElem e) (M.bdryFacetCentroid e)⟫_ℝ)

theorem diagEnergyBilin_def (M : SimplicialMesh d Elem IntFacet BdryFacet)
    (ν ρ : ℝ) (u v : BrokenVelocity M) :
    diagEnergyBilin M ν ρ u v =
      ν * brokenGradInner M u v +
        ν * ρ * (∑ e : IntFacet, (M.intFacetMeasure e / M.intFacetSize e) *
          (⟪u (M.intElemPos e) (M.intFacetCentroid e),
              v (M.intElemPos e) (M.intFacetCentroid e)⟫_ℝ +
           ⟪u (M.intElemNeg e) (M.intFacetCentroid e),
              v (M.intElemNeg e) (M.intFacetCentroid e)⟫_ℝ)) +
        ν * ρ * (∑ e : BdryFacet, (M.bdryFacetMeasure e / M.bdryFacetSize e) *
          ⟪u (M.bdryElem e) (M.bdryFacetCentroid e),
            v (M.bdryElem e) (M.bdryFacetCentroid e)⟫_ℝ) := by
  unfold diagEnergyBilin; rfl

theorem diagEnergyBilin_self_nonneg (M : SimplicialMesh d Elem IntFacet BdryFacet)
    {ν ρ : ℝ} (hν : 0 ≤ ν) (hρ : 0 ≤ ρ) (u : BrokenVelocity M) :
    0 ≤ diagEnergyBilin M ν ρ u u := by
  rw [diagEnergyBilin_def]
  refine add_nonneg (add_nonneg (mul_nonneg hν (brokenGradInner_self_nonneg M u)) ?_) ?_
  · refine mul_nonneg (mul_nonneg hν hρ) (Finset.sum_nonneg fun e _ ↦ mul_nonneg ?_ ?_)
    · exact div_nonneg (M.intFacetMeasure_pos e).le (M.intFacetSize_pos e).le
    · exact add_nonneg real_inner_self_nonneg real_inner_self_nonneg
  · refine mul_nonneg (mul_nonneg hν hρ) (Finset.sum_nonneg fun e _ ↦ mul_nonneg ?_ ?_)
    · exact div_nonneg (M.bdryFacetMeasure_pos e).le (M.bdryFacetSize_pos e).le
    · exact real_inner_self_nonneg

/-- Discrete gradient-trace inequality on `BrokenVelocity M`:
`∑_e |e| h_e · ‖{∇u}_e n_e‖^2 ≤ C_tr · brokenGradInner M u u`. -/
@[expose] def HasGradTraceBound (M : SimplicialMesh d Elem IntFacet BdryFacet) (C_tr : ℝ) : Prop :=
  0 ≤ C_tr ∧ ∀ u : BrokenVelocity M,
    ∑ e : IntFacet ⊕ BdryFacet,
      M.facetMeasure e * M.facetSize e * ‖avgGradNormal M u e‖ ^ 2 ≤
        C_tr * brokenGradInner M u u

private lemma consistency_term_bound (M : SimplicialMesh d Elem IntFacet BdryFacet)
    {C_tr : ℝ} (htr : HasGradTraceBound M C_tr) (u v : BrokenVelocity M) :
    |∑ e : IntFacet ⊕ BdryFacet,
      M.facetMeasure e * ⟪avgGradNormal M u e, facetJump M v e (M.facetCentroid e)⟫_ℝ| ≤
      Real.sqrt C_tr * brokenGradNorm M u * facetNorm M (facetJump M v) := by
  let a : IntFacet ⊕ BdryFacet → ℝ := fun e ↦
    Real.sqrt (M.facetMeasure e * M.facetSize e) * ‖avgGradNormal M u e‖
  let b : IntFacet ⊕ BdryFacet → ℝ := fun e ↦
    Real.sqrt (M.facetMeasure e / M.facetSize e) * ‖facetJump M v e (M.facetCentroid e)‖
  have hsum : |∑ e : IntFacet ⊕ BdryFacet,
      M.facetMeasure e * ⟪avgGradNormal M u e, facetJump M v e (M.facetCentroid e)⟫_ℝ| ≤
      ∑ e : IntFacet ⊕ BdryFacet, a e * b e := by
    calc
      |∑ e : IntFacet ⊕ BdryFacet,
          M.facetMeasure e * ⟪avgGradNormal M u e, facetJump M v e (M.facetCentroid e)⟫_ℝ|
        ≤ ∑ e : IntFacet ⊕ BdryFacet,
            |M.facetMeasure e * ⟪avgGradNormal M u e, facetJump M v e (M.facetCentroid e)⟫_ℝ| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ e : IntFacet ⊕ BdryFacet, a e * b e := by
        refine Finset.sum_le_sum fun e _ ↦ ?_
        have hm : 0 ≤ M.facetMeasure e := (M.facetMeasure_pos e).le
        have hs : 0 < M.facetSize e := M.facetSize_pos e
        rw [abs_mul, abs_of_nonneg hm]
        calc
          M.facetMeasure e * |⟪avgGradNormal M u e, facetJump M v e (M.facetCentroid e)⟫_ℝ|
            ≤ M.facetMeasure e *
                (‖avgGradNormal M u e‖ * ‖facetJump M v e (M.facetCentroid e)‖) :=
              mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) hm
          _ = a e * b e := by
            simp only [a, b]
            have h1 : Real.sqrt (M.facetMeasure e * M.facetSize e) *
                Real.sqrt (M.facetMeasure e / M.facetSize e) = M.facetMeasure e := by
              rw [← Real.sqrt_mul (mul_nonneg hm hs.le)]
              have hprod : M.facetMeasure e * M.facetSize e * (M.facetMeasure e / M.facetSize e) =
                  M.facetMeasure e ^ 2 := by field_simp [hs.ne']
              rw [hprod, Real.sqrt_sq hm]
            calc
              M.facetMeasure e * (‖avgGradNormal M u e‖ * ‖facetJump M v e (M.facetCentroid e)‖)
                = (Real.sqrt (M.facetMeasure e * M.facetSize e) *
                    Real.sqrt (M.facetMeasure e / M.facetSize e)) *
                    (‖avgGradNormal M u e‖ * ‖facetJump M v e (M.facetCentroid e)‖) := by rw [h1]
              _ = (Real.sqrt (M.facetMeasure e * M.facetSize e) * ‖avgGradNormal M u e‖) *
                    (Real.sqrt (M.facetMeasure e / M.facetSize e) *
                      ‖facetJump M v e (M.facetCentroid e)‖) := by ring
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (IntFacet ⊕ BdryFacet)) a b
  have ha2 : ∑ e : IntFacet ⊕ BdryFacet, a e ^ 2 ≤ C_tr * brokenGradInner M u u := by
    have heq : ∑ e : IntFacet ⊕ BdryFacet, a e ^ 2 =
        ∑ e : IntFacet ⊕ BdryFacet,
          M.facetMeasure e * M.facetSize e * ‖avgGradNormal M u e‖ ^ 2 := by
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      have hpos : 0 ≤ M.facetMeasure e * M.facetSize e :=
        mul_nonneg (M.facetMeasure_pos e).le (M.facetSize_pos e).le
      simp only [a, mul_pow, Real.sq_sqrt hpos]
    rw [heq]; exact htr.2 u
  have hb2 :
      ∑ e : IntFacet ⊕ BdryFacet, b e ^ 2 = facetInner M (facetJump M v) (facetJump M v) := by
    rw [facetInner_def]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    have hpos : 0 ≤ M.facetMeasure e / M.facetSize e :=
      div_nonneg (M.facetMeasure_pos e).le (M.facetSize_pos e).le
    simp only [b, mul_pow, Real.sq_sqrt hpos, real_inner_self_eq_norm_sq]
  rw [hb2] at hcs
  have hprod_nonneg : 0 ≤ C_tr * brokenGradInner M u u :=
    mul_nonneg htr.1 (brokenGradInner_self_nonneg M u)
  have hsq : |∑ e : IntFacet ⊕ BdryFacet,
      M.facetMeasure e * ⟪avgGradNormal M u e, facetJump M v e (M.facetCentroid e)⟫_ℝ| ^ 2 ≤
      (Real.sqrt C_tr * brokenGradNorm M u * facetNorm M (facetJump M v)) ^ 2 := by
    calc
      |∑ e : IntFacet ⊕ BdryFacet,
          M.facetMeasure e * ⟪avgGradNormal M u e, facetJump M v e (M.facetCentroid e)⟫_ℝ| ^ 2
        ≤ (∑ e : IntFacet ⊕ BdryFacet, a e * b e) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) hsum 2
      _ ≤ (∑ e : IntFacet ⊕ BdryFacet, a e ^ 2) *
            facetInner M (facetJump M v) (facetJump M v) := hcs
      _ ≤ (C_tr * brokenGradInner M u u) * facetInner M (facetJump M v) (facetJump M v) :=
          mul_le_mul_of_nonneg_right ha2 (facetInner_self_nonneg M _)
      _ = (Real.sqrt C_tr * brokenGradNorm M u * facetNorm M (facetJump M v)) ^ 2 := by
          simp only [mul_pow, Real.sq_sqrt htr.1, brokenGradNorm_sq, facetNorm_sq]
  have hrhs_nonneg : 0 ≤ Real.sqrt C_tr * brokenGradNorm M u * facetNorm M (facetJump M v) :=
    mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (brokenGradNorm_nonneg M u)) (facetNorm_nonneg M _)
  calc
    |∑ e : IntFacet ⊕ BdryFacet,
        M.facetMeasure e * ⟪avgGradNormal M u e, facetJump M v e (M.facetCentroid e)⟫_ℝ|
      = Real.sqrt (|∑ e : IntFacet ⊕ BdryFacet,
          M.facetMeasure e * ⟪avgGradNormal M u e, facetJump M v e (M.facetCentroid e)⟫_ℝ| ^ 2) :=
        (Real.sqrt_sq (abs_nonneg _)).symm
    _ ≤ Real.sqrt ((Real.sqrt C_tr * brokenGradNorm M u * facetNorm M (facetJump M v)) ^ 2) :=
        Real.sqrt_le_sqrt hsq
    _ = Real.sqrt C_tr * brokenGradNorm M u * facetNorm M (facetJump M v) :=
        Real.sqrt_sq hrhs_nonneg

/-- **Coercivity of the symmetric IPDG bilinear form**: for `ν > 0` and penalty
`ρ ≥ 2 * C_tr + 1 / 2`, `\mathbf{a}(u, u) ≥ (ν / 2) · energyNormSq M u`. -/
theorem ipdgBilin_coercive (M : SimplicialMesh d Elem IntFacet BdryFacet)
    {C_tr ν ρ : ℝ} (htr : HasGradTraceBound M C_tr) (hν : 0 < ν) (hρ : 2 * C_tr + 1 / 2 ≤ ρ)
    (u : BrokenVelocity M) :
    (ν / 2) * energyNormSq M u ≤ ipdgBilin M ν ρ u u := by
  have hcons := consistency_term_bound M htr u u
  have habs := le_abs_self (∑ e : IntFacet ⊕ BdryFacet,
    M.facetMeasure e * ⟪avgGradNormal M u e, facetJump M u e (M.facetCentroid e)⟫_ℝ)
  have hcross : ∑ e : IntFacet ⊕ BdryFacet,
      M.facetMeasure e * ⟪avgGradNormal M u e, facetJump M u e (M.facetCentroid e)⟫_ℝ ≤
      Real.sqrt C_tr * brokenGradNorm M u * facetNorm M (facetJump M u) :=
    le_trans habs hcons
  have hyoung : 2 * (Real.sqrt C_tr * brokenGradNorm M u * facetNorm M (facetJump M u)) ≤
      (1 / 2 : ℝ) * brokenGradInner M u u +
        2 * C_tr * facetInner M (facetJump M u) (facetJump M u) := by
    have hsq : 0 ≤ ((1 / Real.sqrt 2) * brokenGradNorm M u -
        Real.sqrt 2 * Real.sqrt C_tr * facetNorm M (facetJump M u)) ^ 2 := sq_nonneg _
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have h2ne : Real.sqrt 2 ≠ 0 := by positivity
    have hctr : Real.sqrt C_tr ^ 2 = C_tr := Real.sq_sqrt htr.1
    have hgn : brokenGradNorm M u ^ 2 = brokenGradInner M u u := brokenGradNorm_sq M u
    have hfn : facetNorm M (facetJump M u) ^ 2 = facetInner M (facetJump M u) (facetJump M u) :=
      facetNorm_sq M (facetJump M u)
    have hexp : ((1 / Real.sqrt 2) * brokenGradNorm M u -
        Real.sqrt 2 * Real.sqrt C_tr * facetNorm M (facetJump M u)) ^ 2 =
        (1 / 2 : ℝ) * brokenGradInner M u u +
          2 * C_tr * facetInner M (facetJump M u) (facetJump M u) -
          2 * (Real.sqrt C_tr * brokenGradNorm M u * facetNorm M (facetJump M u)) := by
      calc
        ((1 / Real.sqrt 2) * brokenGradNorm M u -
            Real.sqrt 2 * Real.sqrt C_tr * facetNorm M (facetJump M u)) ^ 2
          = (1 / Real.sqrt 2 ^ 2) * brokenGradNorm M u ^ 2 +
              (Real.sqrt 2 ^ 2) * (Real.sqrt C_tr ^ 2) * facetNorm M (facetJump M u) ^ 2 -
              2 * ((1 / Real.sqrt 2) * Real.sqrt 2) *
                (Real.sqrt C_tr * brokenGradNorm M u * facetNorm M (facetJump M u)) := by ring
        _ = (1 / 2 : ℝ) * brokenGradInner M u u +
              2 * C_tr * facetInner M (facetJump M u) (facetJump M u) -
              2 * (Real.sqrt C_tr * brokenGradNorm M u * facetNorm M (facetJump M u)) := by
          rw [h2, hctr, hgn, hfn, one_div_mul_cancel h2ne]; ring
    linarith
  have hpen : (2 * C_tr + 1 / 2) * facetInner M (facetJump M u) (facetJump M u) ≤
      ρ * facetInner M (facetJump M u) (facetJump M u) :=
    mul_le_mul_of_nonneg_right hρ (facetInner_self_nonneg M _)
  rw [ipdgBilin_def, energyNormSq_def]
  have hinner :
      (1 / 2 : ℝ) * (brokenGradInner M u u + facetInner M (facetJump M u) (facetJump M u)) ≤
      brokenGradInner M u u -
        2 * ∑ e : IntFacet ⊕ BdryFacet,
          M.facetMeasure e * ⟪avgGradNormal M u e, facetJump M u e (M.facetCentroid e)⟫_ℝ +
        ρ * facetInner M (facetJump M u) (facetJump M u) := by
    linarith
  calc
    (ν / 2) * (brokenGradInner M u u + facetInner M (facetJump M u) (facetJump M u))
      = ν * ((1 / 2 : ℝ) *
          (brokenGradInner M u u + facetInner M (facetJump M u) (facetJump M u))) := by
        ring
    _ ≤ ν * (brokenGradInner M u u -
          2 * ∑ e : IntFacet ⊕ BdryFacet,
            M.facetMeasure e * ⟪avgGradNormal M u e, facetJump M u e (M.facetCentroid e)⟫_ℝ +
          ρ * facetInner M (facetJump M u) (facetJump M u)) :=
        mul_le_mul_of_nonneg_left hinner hν.le
    _ = ipdgBilin M ν ρ u u := by rw [ipdgBilin_def]; ring

/-- **Continuity of the symmetric IPDG bilinear form**: for `ν ≥ 0`,
`|\mathbf{a}(u, v)| ≤ ν * (1 + 2 * √C_tr + |ρ|) * energyNorm M u * energyNorm M v`. -/
theorem ipdgBilin_continuous (M : SimplicialMesh d Elem IntFacet BdryFacet)
    {C_tr ν ρ : ℝ} (htr : HasGradTraceBound M C_tr) (hν : 0 ≤ ν)
    (u v : BrokenVelocity M) :
    |ipdgBilin M ν ρ u v| ≤
      ν * (1 + 2 * Real.sqrt C_tr + |ρ|) * energyNorm M u * energyNorm M v := by
  have hg := brokenGradInner_le_brokenGradNorm_mul_brokenGradNorm M u v
  have hc1 := consistency_term_bound M htr u v
  have hc2 := consistency_term_bound M htr v u
  have hf := facetInner_le_facetNorm_mul_facetNorm M (facetJump M u) (facetJump M v)
  have hgu := brokenGradNorm_le_energyNorm M u
  have hgv := brokenGradNorm_le_energyNorm M v
  have hfu := facetNorm_facetJump_le_energyNorm M u
  have hfv := facetNorm_facetJump_le_energyNorm M v
  have heu := energyNorm_nonneg M u
  have hev := energyNorm_nonneg M v
  have h1 : |brokenGradInner M u v| ≤ energyNorm M u * energyNorm M v :=
    le_trans hg (mul_le_mul hgu hgv (brokenGradNorm_nonneg M v) heu)
  have h2 : |∑ e : IntFacet ⊕ BdryFacet,
      M.facetMeasure e * ⟪avgGradNormal M u e, facetJump M v e (M.facetCentroid e)⟫_ℝ| ≤
      Real.sqrt C_tr * (energyNorm M u * energyNorm M v) := by
    calc
      |∑ e : IntFacet ⊕ BdryFacet,
          M.facetMeasure e * ⟪avgGradNormal M u e, facetJump M v e (M.facetCentroid e)⟫_ℝ|
        ≤ Real.sqrt C_tr * (brokenGradNorm M u * facetNorm M (facetJump M v)) := by
          simpa only [mul_assoc] using hc1
      _ ≤ Real.sqrt C_tr * (energyNorm M u * energyNorm M v) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hgu hfv (facetNorm_nonneg M _) heu) (Real.sqrt_nonneg _)
  have h3 : |∑ e : IntFacet ⊕ BdryFacet,
      M.facetMeasure e * ⟪avgGradNormal M v e, facetJump M u e (M.facetCentroid e)⟫_ℝ| ≤
      Real.sqrt C_tr * (energyNorm M u * energyNorm M v) := by
    calc
      |∑ e : IntFacet ⊕ BdryFacet,
          M.facetMeasure e * ⟪avgGradNormal M v e, facetJump M u e (M.facetCentroid e)⟫_ℝ|
        ≤ Real.sqrt C_tr * (brokenGradNorm M v * facetNorm M (facetJump M u)) := by
          simpa only [mul_assoc] using hc2
      _ ≤ Real.sqrt C_tr * (energyNorm M v * energyNorm M u) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hgv hfu (facetNorm_nonneg M _) hev) (Real.sqrt_nonneg _)
      _ = Real.sqrt C_tr * (energyNorm M u * energyNorm M v) := by ring
  have h4 : |facetInner M (facetJump M u) (facetJump M v)| ≤ energyNorm M u * energyNorm M v :=
    le_trans hf (mul_le_mul hfu hfv (facetNorm_nonneg M _) heu)
  rw [ipdgBilin_def]
  calc
    |ν * brokenGradInner M u v -
        ν * ∑ e : IntFacet ⊕ BdryFacet,
          M.facetMeasure e * ⟪avgGradNormal M u e, facetJump M v e (M.facetCentroid e)⟫_ℝ -
        ν * ∑ e : IntFacet ⊕ BdryFacet,
          M.facetMeasure e * ⟪avgGradNormal M v e, facetJump M u e (M.facetCentroid e)⟫_ℝ +
        ν * ρ * facetInner M (facetJump M u) (facetJump M v)|
      ≤ |ν * brokenGradInner M u v| +
          |ν * ∑ e : IntFacet ⊕ BdryFacet,
            M.facetMeasure e * ⟪avgGradNormal M u e, facetJump M v e (M.facetCentroid e)⟫_ℝ| +
          |ν * ∑ e : IntFacet ⊕ BdryFacet,
            M.facetMeasure e * ⟪avgGradNormal M v e, facetJump M u e (M.facetCentroid e)⟫_ℝ| +
          |ν * ρ * facetInner M (facetJump M u) (facetJump M v)| := by
        have ht1 := abs_add_le
          (ν * brokenGradInner M u v -
            ν * ∑ e : IntFacet ⊕ BdryFacet,
              M.facetMeasure e * ⟪avgGradNormal M u e, facetJump M v e (M.facetCentroid e)⟫_ℝ -
            ν * ∑ e : IntFacet ⊕ BdryFacet,
              M.facetMeasure e * ⟪avgGradNormal M v e, facetJump M u e (M.facetCentroid e)⟫_ℝ)
          (ν * ρ * facetInner M (facetJump M u) (facetJump M v))
        have ht2 : |ν * brokenGradInner M u v -
            ν * ∑ e : IntFacet ⊕ BdryFacet,
              M.facetMeasure e * ⟪avgGradNormal M u e, facetJump M v e (M.facetCentroid e)⟫_ℝ -
            ν * ∑ e : IntFacet ⊕ BdryFacet,
              M.facetMeasure e * ⟪avgGradNormal M v e, facetJump M u e (M.facetCentroid e)⟫_ℝ| ≤
            |ν * brokenGradInner M u v -
              ν * ∑ e : IntFacet ⊕ BdryFacet,
                M.facetMeasure e * ⟪avgGradNormal M u e, facetJump M v e (M.facetCentroid e)⟫_ℝ| +
            |ν * ∑ e : IntFacet ⊕ BdryFacet,
              M.facetMeasure e * ⟪avgGradNormal M v e, facetJump M u e (M.facetCentroid e)⟫_ℝ| := by
          simpa using abs_sub_le
            (ν * brokenGradInner M u v -
              ν * ∑ e : IntFacet ⊕ BdryFacet,
                M.facetMeasure e * ⟪avgGradNormal M u e, facetJump M v e (M.facetCentroid e)⟫_ℝ) 0
            (ν * ∑ e : IntFacet ⊕ BdryFacet,
              M.facetMeasure e * ⟪avgGradNormal M v e, facetJump M u e (M.facetCentroid e)⟫_ℝ)
        have ht3 : |ν * brokenGradInner M u v -
            ν * ∑ e : IntFacet ⊕ BdryFacet,
              M.facetMeasure e * ⟪avgGradNormal M u e, facetJump M v e (M.facetCentroid e)⟫_ℝ| ≤
            |ν * brokenGradInner M u v| +
            |ν * ∑ e : IntFacet ⊕ BdryFacet,
              M.facetMeasure e * ⟪avgGradNormal M u e, facetJump M v e (M.facetCentroid e)⟫_ℝ| := by
          simpa using abs_sub_le (ν * brokenGradInner M u v) 0
            (ν * ∑ e : IntFacet ⊕ BdryFacet,
              M.facetMeasure e * ⟪avgGradNormal M u e, facetJump M v e (M.facetCentroid e)⟫_ℝ)
        linarith
    _ = ν * |brokenGradInner M u v| +
          ν * |∑ e : IntFacet ⊕ BdryFacet,
            M.facetMeasure e * ⟪avgGradNormal M u e, facetJump M v e (M.facetCentroid e)⟫_ℝ| +
          ν * |∑ e : IntFacet ⊕ BdryFacet,
            M.facetMeasure e * ⟪avgGradNormal M v e, facetJump M u e (M.facetCentroid e)⟫_ℝ| +
          ν * |ρ| * |facetInner M (facetJump M u) (facetJump M v)| := by
        simp only [abs_mul, abs_of_nonneg hν]
    _ ≤ ν * (energyNorm M u * energyNorm M v) +
          ν * (Real.sqrt C_tr * (energyNorm M u * energyNorm M v)) +
          ν * (Real.sqrt C_tr * (energyNorm M u * energyNorm M v)) +
          ν * |ρ| * (energyNorm M u * energyNorm M v) := by
        gcongr
    _ = ν * (1 + 2 * Real.sqrt C_tr + |ρ|) * energyNorm M u * energyNorm M v := by ring

/-- Upper spectral bound `\mathbf{a}_{\mathcal{E}}(u, u) ≤ 2 · \mathbf{d}_{\mathcal{E}}(u, u)`
valid across the entire broken velocity space `BrokenVelocity M` for `ν ≥ 0`, `ρ ≥ 0`. -/
theorem energyBilin_le_diagEnergyBilin (M : SimplicialMesh d Elem IntFacet BdryFacet)
    {ν ρ : ℝ} (hν : 0 ≤ ν) (hρ : 0 ≤ ρ) (u : BrokenVelocity M) :
    energyBilin M ν ρ u u ≤ 2 * diagEnergyBilin M ν ρ u u := by
  have hfacet_split : facetInner M (facetJump M u) (facetJump M u) =
      (∑ e : IntFacet, (M.intFacetMeasure e / M.intFacetSize e) *
        ⟪u (M.intElemPos e) (M.intFacetCentroid e) - u (M.intElemNeg e) (M.intFacetCentroid e),
          u (M.intElemPos e) (M.intFacetCentroid e) -
            u (M.intElemNeg e) (M.intFacetCentroid e)⟫_ℝ) +
      (∑ e : BdryFacet, (M.bdryFacetMeasure e / M.bdryFacetSize e) *
        ⟪u (M.bdryElem e) (M.bdryFacetCentroid e),
          u (M.bdryElem e) (M.bdryFacetCentroid e)⟫_ℝ) := by
    rw [facetInner_def, Fintype.sum_sum_type]
    refine congrArg₂ (· + ·) ?_ ?_
    · refine Finset.sum_congr rfl fun e _ ↦ by simp
    · refine Finset.sum_congr rfl fun e _ ↦ by simp
  have hint_le : ∀ e : IntFacet,
      ⟪u (M.intElemPos e) (M.intFacetCentroid e) - u (M.intElemNeg e) (M.intFacetCentroid e),
        u (M.intElemPos e) (M.intFacetCentroid e) - u (M.intElemNeg e) (M.intFacetCentroid e)⟫_ℝ ≤
      2 * (⟪u (M.intElemPos e) (M.intFacetCentroid e),
              u (M.intElemPos e) (M.intFacetCentroid e)⟫_ℝ +
           ⟪u (M.intElemNeg e) (M.intFacetCentroid e),
              u (M.intElemNeg e) (M.intFacetCentroid e)⟫_ℝ) := by
    intro e
    set a := u (M.intElemPos e) (M.intFacetCentroid e)
    set b := u (M.intElemNeg e) (M.intFacetCentroid e)
    have hnn : 0 ≤ ⟪a + b, a + b⟫_ℝ := real_inner_self_nonneg
    have h1 : ⟪a - b, a - b⟫_ℝ = ⟪a, a⟫_ℝ - 2 * ⟪a, b⟫_ℝ + ⟪b, b⟫_ℝ := by
      rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_comm b a]; ring
    have h2 : ⟪a + b, a + b⟫_ℝ = ⟪a, a⟫_ℝ + 2 * ⟪a, b⟫_ℝ + ⟪b, b⟫_ℝ := by
      rw [inner_add_left, inner_add_right, inner_add_right, real_inner_comm b a]; ring
    linarith
  have hsum_int :
      ∑ e : IntFacet, (M.intFacetMeasure e / M.intFacetSize e) *
        ⟪u (M.intElemPos e) (M.intFacetCentroid e) - u (M.intElemNeg e) (M.intFacetCentroid e),
          u (M.intElemPos e) (M.intFacetCentroid e) - u (M.intElemNeg e) (M.intFacetCentroid e)⟫_ℝ ≤
      2 * ∑ e : IntFacet, (M.intFacetMeasure e / M.intFacetSize e) *
        (⟪u (M.intElemPos e) (M.intFacetCentroid e),
            u (M.intElemPos e) (M.intFacetCentroid e)⟫_ℝ +
         ⟪u (M.intElemNeg e) (M.intFacetCentroid e),
            u (M.intElemNeg e) (M.intFacetCentroid e)⟫_ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun e _ ↦ ?_
    have hpos : 0 ≤ M.intFacetMeasure e / M.intFacetSize e :=
      div_nonneg (M.intFacetMeasure_pos e).le (M.intFacetSize_pos e).le
    calc
      (M.intFacetMeasure e / M.intFacetSize e) *
          ⟪u (M.intElemPos e) (M.intFacetCentroid e) - u (M.intElemNeg e) (M.intFacetCentroid e),
            u (M.intElemPos e) (M.intFacetCentroid e) - u (M.intElemNeg e) (M.intFacetCentroid e)⟫_ℝ
        ≤ (M.intFacetMeasure e / M.intFacetSize e) *
            (2 * (⟪u (M.intElemPos e) (M.intFacetCentroid e),
                    u (M.intElemPos e) (M.intFacetCentroid e)⟫_ℝ +
                  ⟪u (M.intElemNeg e) (M.intFacetCentroid e),
                    u (M.intElemNeg e) (M.intFacetCentroid e)⟫_ℝ)) :=
          mul_le_mul_of_nonneg_left (hint_le e) hpos
      _ = 2 * ((M.intFacetMeasure e / M.intFacetSize e) *
            (⟪u (M.intElemPos e) (M.intFacetCentroid e),
                u (M.intElemPos e) (M.intFacetCentroid e)⟫_ℝ +
             ⟪u (M.intElemNeg e) (M.intFacetCentroid e),
                u (M.intElemNeg e) (M.intFacetCentroid e)⟫_ℝ)) := by
          ring
  have hgrad_nn : 0 ≤ ν * brokenGradInner M u u :=
    mul_nonneg hν (brokenGradInner_self_nonneg M u)
  have hbdry_nn : 0 ≤ ν * ρ * ∑ e : BdryFacet, (M.bdryFacetMeasure e / M.bdryFacetSize e) *
      ⟪u (M.bdryElem e) (M.bdryFacetCentroid e), u (M.bdryElem e) (M.bdryFacetCentroid e)⟫_ℝ :=
    mul_nonneg (mul_nonneg hν hρ) (Finset.sum_nonneg fun e _ ↦
      mul_nonneg (div_nonneg (M.bdryFacetMeasure_pos e).le (M.bdryFacetSize_pos e).le)
        real_inner_self_nonneg)
  rw [energyBilin_def, diagEnergyBilin_def, hfacet_split]
  have hmul := mul_le_mul_of_nonneg_left hsum_int (mul_nonneg hν hρ)
  linarith

/-- Shape-regular local facet-to-volume inverse bound for enrichment functions:
for every element `K`, the sum over all incident facets of `(|e| / h_e) · ‖m_e - x_K‖^2` is
bounded by `C_inv * d * |K|`. -/
@[expose] def HasLocalFacetInverseBound [DecidableEq Elem]
    (M : SimplicialMesh d Elem IntFacet BdryFacet) (C_inv : ℝ) : Prop :=
  0 ≤ C_inv ∧ ∀ K : Elem,
    (∑ e : IntFacet, if M.intElemPos e = K then
      (M.intFacetMeasure e / M.intFacetSize e) *
        ‖M.intFacetCentroid e - FiniteElement.simplexBarycenter (M.simplex K)‖ ^ 2 else 0) +
    (∑ e : IntFacet, if M.intElemNeg e = K then
      (M.intFacetMeasure e / M.intFacetSize e) *
        ‖M.intFacetCentroid e - FiniteElement.simplexBarycenter (M.simplex K)‖ ^ 2 else 0) +
    (∑ e : BdryFacet, if M.bdryElem e = K then
      (M.bdryFacetMeasure e / M.bdryFacetSize e) *
        ‖M.bdryFacetCentroid e - FiniteElement.simplexBarycenter (M.simplex K)‖ ^ 2 else 0) ≤
      C_inv * (d : ℝ) * M.elemMeasure K

/-- **Lower spectral equivalence on `\mathbf{D}_h`**: for every `u ∈ enrichmentSubmodule M`,
`\mathbf{d}_{\mathcal{E}}(u, u) ≤ (1 + ρ · C_inv) · \mathbf{a}_{\mathcal{E}}(u, u)`. -/
theorem diagEnergyBilin_le_energyBilin [DecidableEq Elem]
    (M : SimplicialMesh d Elem IntFacet BdryFacet)
    {C_inv ν ρ : ℝ} (hinv : HasLocalFacetInverseBound M C_inv) (hν : 0 ≤ ν) (hρ : 0 ≤ ρ)
    {u : BrokenVelocity M} (hu : u ∈ enrichmentSubmodule M) :
    diagEnergyBilin M ν ρ u u ≤ (1 + ρ * C_inv) * energyBilin M ν ρ u u := by
  obtain ⟨c, hc⟩ := (mem_enrichmentSubmodule_iff M u).mp hu
  have hgrad_id : brokenGradInner M u u = ∑ K : Elem, M.elemMeasure K * (d : ℝ) * c K ^ 2 := by
    rw [brokenGradInner_def]
    refine Finset.sum_congr rfl fun K _ ↦ ?_
    rw [hc K, localGradInner_smul_left, localGradInner_symm, localGradInner_smul_left,
      localGradInner_self_eq_norm_sq, localAffineGrad_centroidEnrichmentBasis]
    have hnorm1 : ‖(1 : Matrix (Fin d) (Fin d) ℝ)‖ ^ 2 = (d : ℝ) := by
      rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
      simp [Matrix.one_apply]
    rw [hnorm1]; ring
  have hdiag_facet :
      (∑ e : IntFacet, (M.intFacetMeasure e / M.intFacetSize e) *
        (⟪u (M.intElemPos e) (M.intFacetCentroid e),
            u (M.intElemPos e) (M.intFacetCentroid e)⟫_ℝ +
         ⟪u (M.intElemNeg e) (M.intFacetCentroid e),
            u (M.intElemNeg e) (M.intFacetCentroid e)⟫_ℝ)) +
      (∑ e : BdryFacet, (M.bdryFacetMeasure e / M.bdryFacetSize e) *
        ⟪u (M.bdryElem e) (M.bdryFacetCentroid e), u (M.bdryElem e) (M.bdryFacetCentroid e)⟫_ℝ) =
      ∑ K : Elem, c K ^ 2 *
        ((∑ e : IntFacet, if M.intElemPos e = K then
          (M.intFacetMeasure e / M.intFacetSize e) *
            ‖M.intFacetCentroid e - FiniteElement.simplexBarycenter (M.simplex K)‖ ^ 2 else 0) +
        (∑ e : IntFacet, if M.intElemNeg e = K then
          (M.intFacetMeasure e / M.intFacetSize e) *
            ‖M.intFacetCentroid e - FiniteElement.simplexBarycenter (M.simplex K)‖ ^ 2 else 0) +
        (∑ e : BdryFacet, if M.bdryElem e = K then
          (M.bdryFacetMeasure e / M.bdryFacetSize e) *
            ‖M.bdryFacetCentroid e -
              FiniteElement.simplexBarycenter (M.simplex K)‖ ^ 2 else 0)) := by
    have hpos_sum :
        ∑ e : IntFacet, (M.intFacetMeasure e / M.intFacetSize e) *
          ⟪u (M.intElemPos e) (M.intFacetCentroid e),
            u (M.intElemPos e) (M.intFacetCentroid e)⟫_ℝ =
        ∑ K : Elem, c K ^ 2 * ∑ e : IntFacet, if M.intElemPos e = K then
          (M.intFacetMeasure e / M.intFacetSize e) *
            ‖M.intFacetCentroid e -
              FiniteElement.simplexBarycenter (M.simplex K)‖ ^ 2 else 0 := by
      have hterm : ∀ e : IntFacet,
          (M.intFacetMeasure e / M.intFacetSize e) *
            ⟪u (M.intElemPos e) (M.intFacetCentroid e),
              u (M.intElemPos e) (M.intFacetCentroid e)⟫_ℝ =
          ∑ K : Elem, if M.intElemPos e = K then
            c K ^ 2 * ((M.intFacetMeasure e / M.intFacetSize e) *
              ‖M.intFacetCentroid e -
                FiniteElement.simplexBarycenter (M.simplex K)‖ ^ 2) else 0 := by
        intro e
        rw [Finset.sum_ite_eq Finset.univ (M.intElemPos e)]
        simp only [Finset.mem_univ, ↓reduceIte, hc, FunLike.coe_smul, Pi.smul_apply,
          centroidEnrichmentBasis_apply, inner_smul_left, inner_smul_right, conj_trivial,
          real_inner_self_eq_norm_sq]
        ring
      simp_rw [hterm, Finset.mul_sum, mul_ite, mul_zero]
      rw [Finset.sum_comm]
    have hneg_sum :
        ∑ e : IntFacet, (M.intFacetMeasure e / M.intFacetSize e) *
          ⟪u (M.intElemNeg e) (M.intFacetCentroid e),
            u (M.intElemNeg e) (M.intFacetCentroid e)⟫_ℝ =
        ∑ K : Elem, c K ^ 2 * ∑ e : IntFacet, if M.intElemNeg e = K then
          (M.intFacetMeasure e / M.intFacetSize e) *
            ‖M.intFacetCentroid e -
              FiniteElement.simplexBarycenter (M.simplex K)‖ ^ 2 else 0 := by
      have hterm : ∀ e : IntFacet,
          (M.intFacetMeasure e / M.intFacetSize e) *
            ⟪u (M.intElemNeg e) (M.intFacetCentroid e),
              u (M.intElemNeg e) (M.intFacetCentroid e)⟫_ℝ =
          ∑ K : Elem, if M.intElemNeg e = K then
            c K ^ 2 * ((M.intFacetMeasure e / M.intFacetSize e) *
              ‖M.intFacetCentroid e -
                FiniteElement.simplexBarycenter (M.simplex K)‖ ^ 2) else 0 := by
        intro e
        rw [Finset.sum_ite_eq Finset.univ (M.intElemNeg e)]
        simp only [Finset.mem_univ, ↓reduceIte, hc, FunLike.coe_smul, Pi.smul_apply,
          centroidEnrichmentBasis_apply, inner_smul_left, inner_smul_right, conj_trivial,
          real_inner_self_eq_norm_sq]
        ring
      simp_rw [hterm, Finset.mul_sum, mul_ite, mul_zero]
      rw [Finset.sum_comm]
    have hbdry_sum :
        ∑ e : BdryFacet, (M.bdryFacetMeasure e / M.bdryFacetSize e) *
          ⟪u (M.bdryElem e) (M.bdryFacetCentroid e), u (M.bdryElem e) (M.bdryFacetCentroid e)⟫_ℝ =
        ∑ K : Elem, c K ^ 2 * ∑ e : BdryFacet, if M.bdryElem e = K then
          (M.bdryFacetMeasure e / M.bdryFacetSize e) *
            ‖M.bdryFacetCentroid e -
              FiniteElement.simplexBarycenter (M.simplex K)‖ ^ 2 else 0 := by
      have hterm : ∀ e : BdryFacet,
          (M.bdryFacetMeasure e / M.bdryFacetSize e) *
            ⟪u (M.bdryElem e) (M.bdryFacetCentroid e), u (M.bdryElem e) (M.bdryFacetCentroid e)⟫_ℝ =
          ∑ K : Elem, if M.bdryElem e = K then
            c K ^ 2 * ((M.bdryFacetMeasure e / M.bdryFacetSize e) *
              ‖M.bdryFacetCentroid e -
                FiniteElement.simplexBarycenter (M.simplex K)‖ ^ 2) else 0 := by
        intro e
        rw [Finset.sum_ite_eq Finset.univ (M.bdryElem e)]
        simp only [Finset.mem_univ, ↓reduceIte, hc, FunLike.coe_smul, Pi.smul_apply,
          centroidEnrichmentBasis_apply, inner_smul_left, inner_smul_right, conj_trivial,
          real_inner_self_eq_norm_sq]
        ring
      simp_rw [hterm, Finset.mul_sum, mul_ite, mul_zero]
      rw [Finset.sum_comm]
    simp_rw [mul_add, Finset.sum_add_distrib]
    rw [hpos_sum, hneg_sum, hbdry_sum]
  have hfacet_bound :
      (∑ e : IntFacet, (M.intFacetMeasure e / M.intFacetSize e) *
        (⟪u (M.intElemPos e) (M.intFacetCentroid e),
            u (M.intElemPos e) (M.intFacetCentroid e)⟫_ℝ +
         ⟪u (M.intElemNeg e) (M.intFacetCentroid e),
            u (M.intElemNeg e) (M.intFacetCentroid e)⟫_ℝ)) +
      (∑ e : BdryFacet, (M.bdryFacetMeasure e / M.bdryFacetSize e) *
        ⟪u (M.bdryElem e) (M.bdryFacetCentroid e), u (M.bdryElem e) (M.bdryFacetCentroid e)⟫_ℝ) ≤
      C_inv * brokenGradInner M u u := by
    rw [hdiag_facet, hgrad_id, Finset.mul_sum]
    refine Finset.sum_le_sum fun K _ ↦ ?_
    calc
      c K ^ 2 * _ ≤ c K ^ 2 * (C_inv * (d : ℝ) * M.elemMeasure K) :=
        mul_le_mul_of_nonneg_left (hinv.2 K) (sq_nonneg _)
      _ = C_inv * (M.elemMeasure K * (d : ℝ) * c K ^ 2) := by ring
  have hgrad_le_energy : ν * brokenGradInner M u u ≤ energyBilin M ν ρ u u := by
    rw [energyBilin_def]
    exact le_add_of_nonneg_right (mul_nonneg (mul_nonneg hν hρ) (facetInner_self_nonneg M _))
  calc
    diagEnergyBilin M ν ρ u u
      = ν * brokenGradInner M u u +
          ν * ρ * ((∑ e : IntFacet, (M.intFacetMeasure e / M.intFacetSize e) *
            (⟪u (M.intElemPos e) (M.intFacetCentroid e),
                u (M.intElemPos e) (M.intFacetCentroid e)⟫_ℝ +
             ⟪u (M.intElemNeg e) (M.intFacetCentroid e),
                u (M.intElemNeg e) (M.intFacetCentroid e)⟫_ℝ)) +
          (∑ e : BdryFacet, (M.bdryFacetMeasure e / M.bdryFacetSize e) *
            ⟪u (M.bdryElem e) (M.bdryFacetCentroid e),
              u (M.bdryElem e) (M.bdryFacetCentroid e)⟫_ℝ)) := by
        rw [diagEnergyBilin_def]; ring
    _ ≤ ν * brokenGradInner M u u + ν * ρ * (C_inv * brokenGradInner M u u) :=
        add_le_add_right (mul_le_mul_of_nonneg_left hfacet_bound (mul_nonneg hν hρ)) _
    _ = (1 + ρ * C_inv) * (ν * brokenGradInner M u u) := by ring
    _ ≤ (1 + ρ * C_inv) * energyBilin M ν ρ u u :=
        mul_le_mul_of_nonneg_left hgrad_le_energy (add_nonneg zero_le_one (mul_nonneg hρ hinv.1))

end FiniteMeshBilinear

end BilinearForms

end FiniteElement.EnrichedGalerkin
