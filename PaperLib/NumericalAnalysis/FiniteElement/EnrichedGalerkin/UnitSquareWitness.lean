module

public import PaperLib.NumericalAnalysis.FiniteElement.EnrichedGalerkin.BilinearForms

import Mathlib.Analysis.Real.Sqrt

/-!
# Two-Triangle Unit Square Mesh Witness for Enriched Galerkin Methods

Concrete 2D two-triangle simplicial mesh witness `unitSquareTwoTriangleMesh` partitioning
$(0, 1)^2$ along its anti-diagonal $x + y = 1$, together with verified boundary propagation,
discrete gradient-trace bound ($C_{\mathrm{tr}} = 6$), local facet inverse bound
($C_{\mathrm{inv}} = 1/3$), coercivity/continuity and spectral-equivalence non-vacuity witnesses,
and a sharpness witness showing failure of coercivity at zero penalty ($\rho = 0$).

## Main declarations

* `FiniteElement.EnrichedGalerkin.unitSquareTwoTriangleMesh`,
  `FiniteElement.EnrichedGalerkin.hasBoundaryPropagatingMesh_unitSquareTwoTriangleMesh`,
  `FiniteElement.EnrichedGalerkin.hasGradTraceBound_unitSquareTwoTriangleMesh`,
  `FiniteElement.EnrichedGalerkin.hasLocalFacetInverseBound_unitSquareTwoTriangleMesh`,
  `FiniteElement.EnrichedGalerkin.unitSquareTwoTriangleMesh_ipdg_coercive_witness`,
  `FiniteElement.EnrichedGalerkin.unitSquareTwoTriangleMesh_zero_penalty_not_coercive`,
  `FiniteElement.EnrichedGalerkin.unitSquareTwoTriangleMesh_spectral_equiv_witness`.
-/

public section

namespace FiniteElement.EnrichedGalerkin

open scoped InnerProductSpace Matrix.Norms.Frobenius

/-! ### Concrete 2D Two-Triangle Unit Square Mesh Witness -/

section UnitSquareWitness

private lemma norm_matMulVecEuclidean_sq_le (A : Matrix (Fin 2) (Fin 2) ℝ)
    (n : EuclideanSpace ℝ (Fin 2)) (hn : ‖n‖ = 1) :
    ‖matMulVecEuclidean A n‖ ^ 2 ≤ ‖A‖ ^ 2 := by
  rw [matMulVecEuclidean_def]
  have h1 : ‖(WithLp.toLp 2 (A.mulVec n.ofLp) : EuclideanSpace ℝ (Fin 2))‖ ^ 2 =
      ∑ r : Fin 2, (A.mulVec n.ofLp r) ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp [sq_abs]
  have hn1 : ∑ c : Fin 2, (n.ofLp c) ^ 2 = 1 := by
    have hnsq : ‖n‖ ^ 2 = 1 := by rw [hn, one_pow]
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at hnsq
    simpa only [Real.norm_eq_abs, sq_abs] using hnsq
  have hrow : ∀ r : Fin 2, (A.mulVec n.ofLp r) ^ 2 ≤ ∑ c : Fin 2, (A r c) ^ 2 := by
    intro r
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 2))
      (fun c ↦ A r c) (fun c ↦ n.ofLp c)
    rw [hn1, mul_one] at hcs
    exact hcs
  have hfrob : ‖A‖ ^ 2 = ∑ r : Fin 2, ∑ c : Fin 2, (A r c) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
    exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun c _ ↦ (sq _).symm
  rw [h1, hfrob]
  exact Finset.sum_le_sum fun r _ ↦ hrow r

private def upperRightTriangle2DPoints : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
  ![WithLp.toLp 2 ![1, 1], WithLp.toLp 2 ![0, 1], WithLp.toLp 2 ![1, 0]]

private noncomputable def upperRightTriangle2D :
    Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2 where
  points := upperRightTriangle2DPoints
  independent := by
    rw [affineIndependent_iff_linearIndependent_vsub ℝ upperRightTriangle2DPoints 0,
      Fintype.linearIndependent_iff]
    intro c hc i
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) hc
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 1) hc
    let i1 : {x : Fin 3 // x ≠ 0} := ⟨1, by decide⟩
    let i2 : {x : Fin 3 // x ≠ 0} := ⟨2, by decide⟩
    have huniv : (Finset.univ : Finset {x : Fin 3 // x ≠ 0}) = {i1, i2} := by
      ext ⟨x, hx⟩; fin_cases x <;> simp [i1, i2] at hx ⊢
    rw [huniv, Finset.sum_pair (by decide : i1 ≠ i2)] at h0 h1
    simp only [WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_zero, WithLp.ofLp_sub,
      Pi.add_apply, Pi.smul_apply, Pi.zero_apply, Pi.sub_apply, smul_eq_mul, vsub_eq_sub,
      upperRightTriangle2DPoints, i1, i2, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at h0 h1
    have hi : i = i1 ∨ i = i2 := by
      rcases i with ⟨x, hx⟩; fin_cases x
      · exact (hx rfl).elim
      · exact Or.inl rfl
      · exact Or.inr rfl
    rcases hi with rfl | rfl <;> linarith

private noncomputable def upperRightTriangle2DNormal : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
  ![WithLp.toLp 2 ![-(1 / Real.sqrt 2), -(1 / Real.sqrt 2)],
    WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![0, 1]]

private lemma affineMap_ext_on_upperRightTriangle2D
    {f g : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ}
    (h0 : f (upperRightTriangle2D.points 0) = g (upperRightTriangle2D.points 0))
    (h1 : f (upperRightTriangle2D.points 1) = g (upperRightTriangle2D.points 1))
    (h2 : f (upperRightTriangle2D.points 2) = g (upperRightTriangle2D.points 2)) :
    f = g := by
  ext x
  have hsum : ∑ i : Fin 3, ![x.ofLp 0 + x.ofLp 1 - 1, 1 - x.ofLp 0, 1 - x.ofLp 1] i = 1 := by
    simp [Fin.sum_univ_three]
  have hcomb : x = Finset.univ.affineCombination ℝ upperRightTriangle2D.points
      ![x.ofLp 0 + x.ofLp 1 - 1, 1 - x.ofLp 0, 1 - x.ofLp 1] := by
    rw [Finset.affineCombination_eq_linear_combination _ _ _ hsum, Fin.sum_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    ext j; fin_cases j <;> simp [upperRightTriangle2D, upperRightTriangle2DPoints]
  rw [hcomb, Finset.univ.map_affineCombination _ _ hsum f,
    Finset.univ.map_affineCombination _ _ hsum g,
    Finset.affineCombination_eq_linear_combination _ _ _ hsum,
    Finset.affineCombination_eq_linear_combination _ _ _ hsum,
    Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, h0, h1, h2]

private lemma hasAffineDivergenceIdentity_upperRightTriangle2D :
    FiniteElement.HasAffineDivergenceIdentity upperRightTriangle2D (1 / 2 : ℝ)
      FiniteElement.refTriangle2DFaceArea upperRightTriangle2DNormal := by
  rw [FiniteElement.hasAffineDivergenceIdentity_iff]
  intro i
  have hdiff : ∀ (j : Fin 3) (c : Fin 2),
      (FiniteElement.affineGrad (FiniteElement.crBasis upperRightTriangle2D j)).ofLp c =
        FiniteElement.crBasis upperRightTriangle2D j (EuclideanSpace.single c (1 : ℝ)) -
          FiniteElement.crBasis upperRightTriangle2D j 0 := by
    intro j c
    have h := FiniteElement.inner_affineGrad_sub (FiniteElement.crBasis upperRightTriangle2D j)
      0 (EuclideanSpace.single c (1 : ℝ))
    rw [sub_zero, EuclideanSpace.inner_single_right] at h
    simpa only [one_mul, RCLike.conj_to_real] using h
  have hb0 : FiniteElement.barycentricCoord upperRightTriangle2D 0 =
      AffineMap.const ℝ (EuclideanSpace ℝ (Fin 2)) (-1 : ℝ) +
        (EuclideanSpace.projₗ (0 : Fin 2)).toAffineMap +
        (EuclideanSpace.projₗ (1 : Fin 2)).toAffineMap := by
    refine affineMap_ext_on_upperRightTriangle2D ?_ ?_ ?_ <;>
      rw [FiniteElement.barycentricCoord_apply_vertex] <;>
      simp [upperRightTriangle2D, upperRightTriangle2DPoints]
  have hb1 : FiniteElement.barycentricCoord upperRightTriangle2D 1 =
      AffineMap.const ℝ (EuclideanSpace ℝ (Fin 2)) (1 : ℝ) -
        (EuclideanSpace.projₗ (0 : Fin 2)).toAffineMap := by
    refine affineMap_ext_on_upperRightTriangle2D ?_ ?_ ?_ <;>
      rw [FiniteElement.barycentricCoord_apply_vertex] <;>
      simp [upperRightTriangle2D, upperRightTriangle2DPoints]
  have hb2 : FiniteElement.barycentricCoord upperRightTriangle2D 2 =
      AffineMap.const ℝ (EuclideanSpace ℝ (Fin 2)) (1 : ℝ) -
        (EuclideanSpace.projₗ (1 : Fin 2)).toAffineMap := by
    refine affineMap_ext_on_upperRightTriangle2D ?_ ?_ ?_ <;>
      rw [FiniteElement.barycentricCoord_apply_vertex] <;>
      simp [upperRightTriangle2D, upperRightTriangle2DPoints]
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
  rcases hi with rfl | rfl | rfl
  · ext c; rw [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, hdiff 0 c,
      FiniteElement.crBasis_apply, FiniteElement.crBasis_apply, hb0]
    fin_cases c <;> simp [FiniteElement.refTriangle2DFaceArea, upperRightTriangle2DNormal]
  · ext c; rw [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, hdiff 1 c,
      FiniteElement.crBasis_apply, FiniteElement.crBasis_apply, hb1]
    fin_cases c <;> simp [FiniteElement.refTriangle2DFaceArea, upperRightTriangle2DNormal]
  · ext c; rw [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, hdiff 2 c,
      FiniteElement.crBasis_apply, FiniteElement.crBasis_apply, hb2]
    fin_cases c <;> simp [FiniteElement.refTriangle2DFaceArea, upperRightTriangle2DNormal]

private noncomputable def unitSquareBdryNormal : Fin 4 → EuclideanSpace ℝ (Fin 2) :=
  ![WithLp.toLp 2 ![0, -1], WithLp.toLp 2 ![-1, 0],
    WithLp.toLp 2 ![0, 1], WithLp.toLp 2 ![1, 0]]

private noncomputable def unitSquareBdryCentroid : Fin 4 → EuclideanSpace ℝ (Fin 2) :=
  ![WithLp.toLp 2 ![1 / 2, 0], WithLp.toLp 2 ![0, 1 / 2],
    WithLp.toLp 2 ![1 / 2, 1], WithLp.toLp 2 ![1, 1 / 2]]

private lemma norm_diagUnit2D :
    ‖(WithLp.toLp 2 ![1 / Real.sqrt 2, 1 / Real.sqrt 2] : EuclideanSpace ℝ (Fin 2))‖ = 1 :=
  FiniteElement.norm_refTriangle2DNormal 0

private lemma norm_unitSquareBdryNormal (e : Fin 4) : ‖unitSquareBdryNormal e‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  fin_cases e <;> simp [unitSquareBdryNormal, Fin.sum_univ_two]

/-- Concrete 2D two-triangle simplicial mesh partitioning the unit square `(0, 1)^2` along its
anti-diagonal `x + y = 1` into `false` (`conv{(0,0), (1,0), (0,1)}`) and `true`
(`conv{(1,1), (0,1), (1,0)}`). -/
noncomputable def unitSquareTwoTriangleMesh : SimplicialMesh 2 Bool Unit (Fin 4) where
  simplex b := bif b then upperRightTriangle2D else FiniteElement.refTriangle2D
  elemDiam _ := Real.sqrt 2
  elemDiam_pos _ := by positivity
  elemMeasure _ := 1 / 2
  elemMeasure_pos _ := by norm_num
  elemFaceArea _ := FiniteElement.refTriangle2DFaceArea
  elemOutwardNormal b :=
    bif b then upperRightTriangle2DNormal else FiniteElement.refTriangle2DNormal
  hasAffineDiv b := by
    cases b
    · exact FiniteElement.hasAffineDivergenceIdentity_refTriangle2D
    · exact hasAffineDivergenceIdentity_upperRightTriangle2D
  intElemPos _ := false
  intElemNeg _ := true
  intNormal _ := WithLp.toLp 2 ![1 / Real.sqrt 2, 1 / Real.sqrt 2]
  norm_intNormal _ := norm_diagUnit2D
  intFacetSize _ := Real.sqrt 2
  intFacetSize_pos _ := by positivity
  intFacetMeasure _ := Real.sqrt 2
  intFacetMeasure_pos _ := by positivity
  intFacetCentroid _ := WithLp.toLp 2 ![1 / 2, 1 / 2]
  bdryElem e := decide (2 ≤ e.val)
  bdryNormal := unitSquareBdryNormal
  norm_bdryNormal := norm_unitSquareBdryNormal
  bdryFacetSize _ := 1
  bdryFacetSize_pos _ := zero_lt_one
  bdryFacetMeasure _ := 1
  bdryFacetMeasure_pos _ := zero_lt_one
  bdryFacetCentroid := unitSquareBdryCentroid

private lemma simplexBarycenter_upperRightTriangle2D :
    FiniteElement.simplexBarycenter upperRightTriangle2D = WithLp.toLp 2 ![(2 / 3 : ℝ), 2 / 3] := by
  rw [FiniteElement.simplexBarycenter_eq_sum, Fin.sum_univ_three]
  ext j; fin_cases j <;> simp [upperRightTriangle2D, upperRightTriangle2DPoints] <;> norm_num

/-- `unitSquareTwoTriangleMesh` satisfies `HasBoundaryPropagatingMesh`, hence admits the direct
sum decomposition `\mathbf{V}_h = \mathbf{C}_h \oplus \mathbf{D}_h`. -/
theorem hasBoundaryPropagatingMesh_unitSquareTwoTriangleMesh :
    HasBoundaryPropagatingMesh unitSquareTwoTriangleMesh := by
  rw [HasBoundaryPropagatingMesh]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro e h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) h
    fin_cases e <;>
      simp [unitSquareTwoTriangleMesh, unitSquareBdryCentroid,
        FiniteElement.simplexBarycenter_refTriangle2D,
        simplexBarycenter_upperRightTriangle2D] at h0 <;> norm_num at h0
  · intro e h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) h
    simp [unitSquareTwoTriangleMesh, FiniteElement.simplexBarycenter_refTriangle2D] at h0
  · intro e h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) h
    simp [unitSquareTwoTriangleMesh, simplexBarycenter_upperRightTriangle2D] at h0
    norm_num at h0
  · intro K
    cases K
    · exact BoundaryReachable.of_bdry 0
    · exact BoundaryReachable.of_bdry 2

/-- Discrete gradient-trace bound `HasGradTraceBound unitSquareTwoTriangleMesh 6`. -/
theorem hasGradTraceBound_unitSquareTwoTriangleMesh :
    HasGradTraceBound unitSquareTwoTriangleMesh 6 := by
  rw [HasGradTraceBound]
  refine ⟨by norm_num, fun u ↦ ?_⟩
  rw [Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton, Fin.sum_univ_four]
  have hsqrt : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hint :
      unitSquareTwoTriangleMesh.facetMeasure (Sum.inl ()) *
        unitSquareTwoTriangleMesh.facetSize (Sum.inl ()) *
        ‖avgGradNormal unitSquareTwoTriangleMesh u (Sum.inl ())‖ ^ 2 ≤
      ‖localAffineGrad (u false)‖ ^ 2 + ‖localAffineGrad (u true)‖ ^ 2 := by
    have hfac : unitSquareTwoTriangleMesh.facetMeasure (Sum.inl ()) *
        unitSquareTwoTriangleMesh.facetSize (Sum.inl ()) = 2 := by
      simp [unitSquareTwoTriangleMesh, ← sq, hsqrt]
    rw [hfac, avgGradNormal_inl, norm_smul, Real.norm_of_nonneg (by norm_num)]
    set x := matMulVecEuclidean (localAffineGrad (u false))
      (unitSquareTwoTriangleMesh.intNormal ())
    set y := matMulVecEuclidean (localAffineGrad (u true))
      (unitSquareTwoTriangleMesh.intNormal ())
    have hxy : ‖x + y‖ ^ 2 ≤ 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
      have hsub : 0 ≤ ‖x - y‖ ^ 2 := sq_nonneg _
      have h1 : ‖x + y‖ ^ 2 = ‖x‖ ^ 2 + 2 * ⟪x, y⟫_ℝ + ‖y‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
          ← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
          real_inner_comm y x]; ring
      have h2 : ‖x - y‖ ^ 2 = ‖x‖ ^ 2 - 2 * ⟪x, y⟫_ℝ + ‖y‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
          ← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
          real_inner_comm y x]; ring
      linarith
    have hx : ‖x‖ ^ 2 ≤ ‖localAffineGrad (u false)‖ ^ 2 :=
      norm_matMulVecEuclidean_sq_le _ _ norm_diagUnit2D
    have hy : ‖y‖ ^ 2 ≤ ‖localAffineGrad (u true)‖ ^ 2 :=
      norm_matMulVecEuclidean_sq_le _ _ norm_diagUnit2D
    calc
      2 * ((1 / 2 : ℝ) * ‖x + y‖) ^ 2 = (1 / 2 : ℝ) * ‖x + y‖ ^ 2 := by ring
      _ ≤ ‖x‖ ^ 2 + ‖y‖ ^ 2 := by linarith
      _ ≤ ‖localAffineGrad (u false)‖ ^ 2 + ‖localAffineGrad (u true)‖ ^ 2 := add_le_add hx hy
  have hb0 :
      unitSquareTwoTriangleMesh.facetMeasure (Sum.inr 0) *
        unitSquareTwoTriangleMesh.facetSize (Sum.inr 0) *
        ‖avgGradNormal unitSquareTwoTriangleMesh u (Sum.inr 0)‖ ^ 2 ≤
      ‖localAffineGrad (u false)‖ ^ 2 := by
    simpa [unitSquareTwoTriangleMesh] using
      norm_matMulVecEuclidean_sq_le (localAffineGrad (u false)) (unitSquareBdryNormal 0)
        (norm_unitSquareBdryNormal 0)
  have hb1 :
      unitSquareTwoTriangleMesh.facetMeasure (Sum.inr 1) *
        unitSquareTwoTriangleMesh.facetSize (Sum.inr 1) *
        ‖avgGradNormal unitSquareTwoTriangleMesh u (Sum.inr 1)‖ ^ 2 ≤
      ‖localAffineGrad (u false)‖ ^ 2 := by
    simpa [unitSquareTwoTriangleMesh] using
      norm_matMulVecEuclidean_sq_le (localAffineGrad (u false)) (unitSquareBdryNormal 1)
        (norm_unitSquareBdryNormal 1)
  have hb2 :
      unitSquareTwoTriangleMesh.facetMeasure (Sum.inr 2) *
        unitSquareTwoTriangleMesh.facetSize (Sum.inr 2) *
        ‖avgGradNormal unitSquareTwoTriangleMesh u (Sum.inr 2)‖ ^ 2 ≤
      ‖localAffineGrad (u true)‖ ^ 2 := by
    simpa [unitSquareTwoTriangleMesh] using
      norm_matMulVecEuclidean_sq_le (localAffineGrad (u true)) (unitSquareBdryNormal 2)
        (norm_unitSquareBdryNormal 2)
  have hb3 :
      unitSquareTwoTriangleMesh.facetMeasure (Sum.inr 3) *
        unitSquareTwoTriangleMesh.facetSize (Sum.inr 3) *
        ‖avgGradNormal unitSquareTwoTriangleMesh u (Sum.inr 3)‖ ^ 2 ≤
      ‖localAffineGrad (u true)‖ ^ 2 := by
    simpa [unitSquareTwoTriangleMesh] using
      norm_matMulVecEuclidean_sq_le (localAffineGrad (u true)) (unitSquareBdryNormal 3)
        (norm_unitSquareBdryNormal 3)
  have hgrad : 6 * brokenGradInner unitSquareTwoTriangleMesh u u =
      3 * (‖localAffineGrad (u false)‖ ^ 2 + ‖localAffineGrad (u true)‖ ^ 2) := by
    rw [brokenGradInner_def, Fintype.sum_bool, localGradInner_self_eq_norm_sq,
      localGradInner_self_eq_norm_sq]
    simp only [unitSquareTwoTriangleMesh]; ring
  linarith

/-- Local facet-to-volume inverse bound
`HasLocalFacetInverseBound unitSquareTwoTriangleMesh (1 / 3)`. -/
theorem hasLocalFacetInverseBound_unitSquareTwoTriangleMesh :
    HasLocalFacetInverseBound unitSquareTwoTriangleMesh (1 / 3) := by
  rw [HasLocalFacetInverseBound]
  refine ⟨by norm_num, fun K ↦ ?_⟩
  have hsqrt : Real.sqrt 2 ≠ 0 := by positivity
  have hnorm_sq : ∀ v : EuclideanSpace ℝ (Fin 2), ‖v‖ ^ 2 = v.ofLp 0 ^ 2 + v.ofLp 1 ^ 2 := by
    intro v
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
      Fin.sum_univ_two]
    simp [sq_abs]
  rw [Fin.sum_univ_four, Finset.univ_unique, Finset.sum_singleton, Finset.sum_singleton]
  cases K
  · simp only [unitSquareTwoTriangleMesh, Bool.cond_false, ↓reduceIte,
      div_self hsqrt, one_mul, div_one, unitSquareBdryCentroid,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, Nat.cast_ofNat]
    rw [hnorm_sq, hnorm_sq, hnorm_sq, FiniteElement.simplexBarycenter_refTriangle2D]
    simp only [WithLp.ofLp_sub, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  · simp only [unitSquareTwoTriangleMesh, Bool.cond_true, ↓reduceIte,
      div_self hsqrt, one_mul, div_one, unitSquareBdryCentroid,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, Nat.cast_ofNat]
    rw [simplexBarycenter_upperRightTriangle2D]
    simp_rw [hnorm_sq]
    simp only [WithLp.ofLp_sub, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num

/-- Non-vacuity witness: on `unitSquareTwoTriangleMesh` with `ν = 1` and `ρ = 13`, `ipdgBilin` is
coercive (`(1/2) * energyNormSq ≤ ipdgBilin`) and continuous
(`|ipdgBilin| ≤ (14 + 2√6) * ‖u‖ * ‖v‖`). -/
theorem unitSquareTwoTriangleMesh_ipdg_coercive_witness
    (u v : BrokenVelocity unitSquareTwoTriangleMesh) :
    (1 / 2 : ℝ) * energyNormSq unitSquareTwoTriangleMesh u ≤
      ipdgBilin unitSquareTwoTriangleMesh 1 13 u u ∧
    |ipdgBilin unitSquareTwoTriangleMesh 1 13 u v| ≤
      1 * (1 + 2 * Real.sqrt 6 + |(13 : ℝ)|) *
        energyNorm unitSquareTwoTriangleMesh u * energyNorm unitSquareTwoTriangleMesh v :=
  ⟨ipdgBilin_coercive unitSquareTwoTriangleMesh hasGradTraceBound_unitSquareTwoTriangleMesh
      zero_lt_one (by norm_num) u,
   ipdgBilin_continuous unitSquareTwoTriangleMesh hasGradTraceBound_unitSquareTwoTriangleMesh
      zero_le_one u v⟩

/-- Sharpness witness: at zero penalty (`ρ = 0`, `ν = 1`), `ipdgBilin` fails coercivity on the
uniform centroid-enrichment field `u_K = \mathbf{\Phi}_K`, yielding `ipdgBilin = -2 < 0`. -/
theorem unitSquareTwoTriangleMesh_zero_penalty_not_coercive :
    let u : BrokenVelocity unitSquareTwoTriangleMesh :=
      enrichmentCoeffMap unitSquareTwoTriangleMesh (fun _ ↦ 1)
    ipdgBilin unitSquareTwoTriangleMesh 1 0 u u = -2 ∧
      0 < energyNormSq unitSquareTwoTriangleMesh u := by
  dsimp only
  set u := enrichmentCoeffMap unitSquareTwoTriangleMesh (fun _ ↦ 1)
  have hu : ∀ K : Bool, u K = centroidEnrichmentBasis unitSquareTwoTriangleMesh K := fun K ↦ by
    simp [u]
  have hgrad : brokenGradInner unitSquareTwoTriangleMesh u u = 2 := by
    rw [brokenGradInner_def, Fintype.sum_bool, localGradInner_self_eq_norm_sq,
      localGradInner_self_eq_norm_sq, hu false, hu true,
      localAffineGrad_centroidEnrichmentBasis, localAffineGrad_centroidEnrichmentBasis]
    have hn1 : ‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖ ^ 2 = 2 := by
      rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
      simp [Matrix.one_apply]
    rw [hn1]; simp [unitSquareTwoTriangleMesh]; norm_num
  have hsqrt : Real.sqrt 2 ≠ 0 := by positivity
  have hcons :
      ∑ e : Unit ⊕ Fin 4,
        unitSquareTwoTriangleMesh.facetMeasure e *
          ⟪avgGradNormal unitSquareTwoTriangleMesh u e,
            facetJump unitSquareTwoTriangleMesh u e
              (unitSquareTwoTriangleMesh.facetCentroid e)⟫_ℝ = 2 := by
    rw [Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton, Fin.sum_univ_four]
    dsimp only [u]
    simp only [unitSquareTwoTriangleMesh, avgGradNormal_inl, avgGradNormal_inr,
      facetJump_inl, facetJump_inr, SimplicialMesh.facetCentroid_inl,
      SimplicialMesh.facetCentroid_inr, SimplicialMesh.facetMeasure_inl,
      SimplicialMesh.facetMeasure_inr, unitSquareBdryCentroid, enrichmentCoeffMap_apply,
      one_smul, localAffineGrad_centroidEnrichmentBasis, FunLike.coe_sub, Pi.sub_apply,
      centroidEnrichmentBasis_apply, Matrix.one_mulVec,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, matMulVecEuclidean_def,
      PiLp.inner_apply, WithLp.ofLp_smul, WithLp.ofLp_add, WithLp.ofLp_sub,
      Pi.smul_apply, Pi.add_apply, smul_eq_mul, Fin.sum_univ_two,
      RCLike.inner_apply, conj_trivial, unitSquareBdryNormal,
      Bool.cond_true, Bool.cond_false]
    simp [FiniteElement.simplexBarycenter_refTriangle2D,
      simplexBarycenter_upperRightTriangle2D]
    field_simp [hsqrt]; ring
  refine ⟨?_, ?_⟩
  · rw [ipdgBilin_def, hgrad, hcons]; ring
  · rw [energyNormSq_def, hgrad]
    have hnn :=
      facetInner_self_nonneg unitSquareTwoTriangleMesh (facetJump unitSquareTwoTriangleMesh u)
    linarith

/-- Non-vacuity witness for two-sided spectral equivalence of `energyBilin` and `diagEnergyBilin`
on `\mathbf{D}_h` over `unitSquareTwoTriangleMesh` (`ν = 1`, `ρ = 3`):
`diagEnergyBilin ≤ 2 * energyBilin` and `energyBilin ≤ 2 * diagEnergyBilin`. -/
theorem unitSquareTwoTriangleMesh_spectral_equiv_witness
    {u : BrokenVelocity unitSquareTwoTriangleMesh}
    (hu : u ∈ enrichmentSubmodule unitSquareTwoTriangleMesh) :
    diagEnergyBilin unitSquareTwoTriangleMesh 1 3 u u ≤
      2 * energyBilin unitSquareTwoTriangleMesh 1 3 u u ∧
    energyBilin unitSquareTwoTriangleMesh 1 3 u u ≤
      2 * diagEnergyBilin unitSquareTwoTriangleMesh 1 3 u u := by
  refine ⟨?_, energyBilin_le_diagEnergyBilin (ν := 1) (ρ := 3)
    unitSquareTwoTriangleMesh zero_le_one (by norm_num) u⟩
  have h := diagEnergyBilin_le_energyBilin (C_inv := 1 / 3) (ν := 1) (ρ := 3)
    unitSquareTwoTriangleMesh
    hasLocalFacetInverseBound_unitSquareTwoTriangleMesh zero_le_one (by norm_num) hu
  norm_num at h
  exact h

end UnitSquareWitness

end FiniteElement.EnrichedGalerkin
