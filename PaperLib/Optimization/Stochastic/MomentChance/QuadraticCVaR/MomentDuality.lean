module

public import PaperLib.Optimization.Conic.SemidefiniteCone
public import PaperLib.Optimization.Conic.YakubovichSLemma
public import PaperLib.Optimization.Stochastic.MomentChance.MeanCovariance
public import PaperLib.Probability.Decision.RiskMeasure

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import PaperLib.Optimization.Conic.Duality
import PaperLib.Optimization.DistributionallyRobust.WassersteinTailRisk

/-!
# Quadratic Worst-Case CVaR Moment Matrices and Semidefinite Duality

This module develops second-order moment matrix representations, weak duality, spectral atomic
lifting, and conic Slater strong duality (with primal and dual attainment) for worst-case
Conditional Value-at-Risk ($\mathrm{CVaR}$) of inhomogeneous quadratic functions over
mean–covariance ambiguity sets `PaperLib.ChanceConstrained.meanCovAmbiguitySet m S` on
`EuclideanSpace ℝ ι`:

1. **Second-order moment matrix and quadratic expectations**:
   `PaperLib.ChanceConstrained.momentAugMatrix m S` representing the homogeneous `(ι ⊕ Unit)`
   second-moment matrix with `(1 / 2) • (S + Sᵀ) + m mᵀ`, `m`, `mᵀ`, and `1`; positive
   semidefiniteness under `S.PosSemidef`, strict positive definiteness under `S.PosDef`, `L¹`
   integrability of inhomogeneous quadratics under every `P ∈ meanCovAmbiguitySet m S`, and exact
   expectation identity `∫ ξ, (ξ ⊕ᵥ 1) ⬝ᵥ N *ᵥ (ξ ⊕ᵥ 1) ∂P = inner ℝ (momentAugMatrix m S) N`.
2. **Quadratic CVaR SDP feasibility and weak duality**:
   `PaperLib.ChanceConstrained.quadShiftMat`, `PaperLib.ChanceConstrained.IsQuadCVaRSDPFeasible`,
   and weak duality `PaperLib.ChanceConstrained.rvExpectedShortfall_quad_le_sdp`.
3. **Spectral atomic lifting**:
   `PaperLib.ChanceConstrained.sumLiftVec`,
   `PaperLib.ChanceConstrained.exists_finset_atomic_eq_of_posSemidef`, and
   `PaperLib.ChanceConstrained.exists_discrete_measure_of_atomic_decomp` converting positive
   semidefinite `(ι ⊕ Unit)` moment matrices into finitely supported probability measures in
   `meanCovAmbiguitySet m S`.
4. **Worst-case quadratic CVaR strong SDP duality and attainment**:
   under `S.PosDef`, symmetric `Q`, and `ρ ∈ Set.Ioo 0 1`, exact conic Slater duality and attainment
   (`PaperLib.ChanceConstrained.exists_worstCase_measure_and_sdp_opt`,
   `PaperLib.ChanceConstrained.sSup_rvExpectedShortfall_quad_eq_sdp`).

## Main declarations

- `PaperLib.ChanceConstrained.momentAugMatrix`,
  `PaperLib.ChanceConstrained.momentAugMatrix_def`,
  `PaperLib.ChanceConstrained.toMatrix_momentAugMatrix`,
  `PaperLib.ChanceConstrained.posSemidef_momentAugMatrix`,
  `PaperLib.ChanceConstrained.posDef_momentAugMatrix`,
  `PaperLib.ChanceConstrained.integrable_inhomogQuad_of_mem_meanCovAmbiguitySet`,
  `PaperLib.ChanceConstrained.integral_sumElim_dotProduct_mulVec_of_mem_meanCovAmbiguitySet`.
- `PaperLib.ChanceConstrained.quadShiftMat`, `PaperLib.ChanceConstrained.quadShiftMat_def`,
  `PaperLib.ChanceConstrained.toMatrix_quadShiftMat`,
  `PaperLib.ChanceConstrained.IsQuadCVaRSDPFeasible`,
  `PaperLib.ChanceConstrained.rvExpectedShortfall_quad_le_sdp`.
- `PaperLib.ChanceConstrained.sumLiftVec`,
  `PaperLib.ChanceConstrained.exists_finset_atomic_eq_of_posSemidef`,
  `PaperLib.ChanceConstrained.exists_discrete_measure_of_atomic_decomp`.
- `PaperLib.ChanceConstrained.exists_worstCase_measure_and_sdp_opt`,
  `PaperLib.ChanceConstrained.sSup_rvExpectedShortfall_quad_eq_sdp`.

## References

- S. Zymler, D. Kuhn, and B. Rustem, "Distributionally robust joint chance constraints with
  second-order moment information", *Mathematical Programming*, 2011,
  DOI `10.1007/s10107-011-0494-7`.
- D. Bertsimas and I. Popescu, "Optimal Inequalities in Probability Theory: A Convex Optimization
  Approach", *SIAM Journal on Optimization*, 2005, DOI `10.1137/s1052623401399903`.
- A. Shapiro, D. Dentcheva, and A. Ruszczyński, *Lectures on Stochastic Programming*, SIAM, 2009,
  DOI `10.1137/1.9780898718751`.
- S. Boyd and L. Vandenberghe, *Convex Optimization*, Cambridge University Press, 2004,
  DOI `10.1017/cbo9780511804441`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set ChanceConstrained
open scoped ENNReal Matrix MatrixOrder NNReal ProbabilityTheory RealInnerProductSpace Topology

namespace PaperLib.ChanceConstrained

/-! ### Second-order moment matrix and quadratic expectations -/

section MomentMatrix

variable {ι : Type*}

private lemma half_add_transpose_eq_self {A : Matrix ι ι ℝ} (hA : A.IsSymm) :
    (1 / 2 : ℝ) • (A + Aᵀ) = A := by
  ext i j
  have hij : A j i = A i j := hA.apply i j
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply, smul_eq_mul, hij]
  ring

/-- The homogeneous `(ι ⊕ Unit)` second-order moment matrix `Ω` associated with mean `m` and
covariance `S`, having top-left block `(1 / 2 : ℝ) • (S + Sᵀ) + m mᵀ`, borders `m`, and
corner `1`. -/
@[expose]
noncomputable def momentAugMatrix (m : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) :
    Matrix.SymmFrobenius (ι ⊕ Unit) :=
  Matrix.SymmFrobenius.ofIsSymm
    (Matrix.homogQuadMatrix ((1 / 2 : ℝ) • (S + Sᵀ) + Matrix.vecMulVec m.ofLp m.ofLp) m.ofLp 1)
    (Matrix.IsSymm.homogQuadMatrix
      (by
        ext i j
        simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.transpose_apply,
          Matrix.vecMulVec_apply, smul_eq_mul]
        ring)
      m.ofLp 1)

/-- Definitional formula for `PaperLib.ChanceConstrained.momentAugMatrix`. -/
theorem momentAugMatrix_def (m : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) :
    momentAugMatrix m S =
      Matrix.SymmFrobenius.ofIsSymm
        (Matrix.homogQuadMatrix ((1 / 2 : ℝ) • (S + Sᵀ) + Matrix.vecMulVec m.ofLp m.ofLp) m.ofLp 1)
        (Matrix.IsSymm.homogQuadMatrix
          (by
            ext i j
            simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.transpose_apply,
              Matrix.vecMulVec_apply, smul_eq_mul]
            ring)
          m.ofLp 1) :=
  rfl

/-- When `S` is symmetric, `(momentAugMatrix m S).toMatrix` equals
`Matrix.homogQuadMatrix (S + Matrix.vecMulVec m.ofLp m.ofLp) m.ofLp 1`. -/
@[simp]
theorem toMatrix_momentAugMatrix (m : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.IsSymm) :
    (momentAugMatrix m S).toMatrix =
      Matrix.homogQuadMatrix (S + Matrix.vecMulVec m.ofLp m.ofLp) m.ofLp 1 := by
  rw [momentAugMatrix_def, Matrix.SymmFrobenius.toMatrix_ofIsSymm, half_add_transpose_eq_self hS]

/-- Entry `(inl i, inr ())` of `(momentAugMatrix m S).toMatrix` equals `m.ofLp i`. -/
@[simp, grind =]
theorem toMatrix_momentAugMatrix_inl_inr (m : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) (i : ι) :
    (momentAugMatrix m S).toMatrix (.inl i) (.inr ()) = m.ofLp i := by
  rw [momentAugMatrix_def, Matrix.SymmFrobenius.toMatrix_ofIsSymm,
    Matrix.homogQuadMatrix_inl_inr]

/-- Entry `(inr (), inl j)` of `(momentAugMatrix m S).toMatrix` equals `m.ofLp j`. -/
@[simp, grind =]
theorem toMatrix_momentAugMatrix_inr_inl (m : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) (j : ι) :
    (momentAugMatrix m S).toMatrix (.inr ()) (.inl j) = m.ofLp j := by
  rw [momentAugMatrix_def, Matrix.SymmFrobenius.toMatrix_ofIsSymm,
    Matrix.homogQuadMatrix_inr_inl]

/-- Bottom-right corner `(inr (), inr ())` of `(momentAugMatrix m S).toMatrix` equals `1`. -/
@[simp, grind =]
theorem toMatrix_momentAugMatrix_inr_inr (m : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) :
    (momentAugMatrix m S).toMatrix (.inr ()) (.inr ()) = 1 := by
  rw [momentAugMatrix_def, Matrix.SymmFrobenius.toMatrix_ofIsSymm,
    Matrix.homogQuadMatrix_inr_inr]

/-- Quadratic form expansion of `momentAugMatrix m S` at `x ⊕ᵥ fun _ : Unit ↦ t`:
`x ⬝ᵥ S *ᵥ x + (m.ofLp ⬝ᵥ x + t) ^ 2` for symmetric `S`. -/
theorem sumElim_dotProduct_momentAugMatrix_mulVec [Fintype ι] (m : EuclideanSpace ℝ ι)
    {S : Matrix ι ι ℝ} (hS : S.IsSymm) (x : ι → ℝ) (t : ℝ) :
    (x ⊕ᵥ fun _ : Unit ↦ t) ⬝ᵥ (momentAugMatrix m S).toMatrix *ᵥ (x ⊕ᵥ fun _ : Unit ↦ t) =
      x ⬝ᵥ S *ᵥ x + (m.ofLp ⬝ᵥ x + t) ^ 2 := by
  rw [toMatrix_momentAugMatrix m hS, Matrix.sumElim_dotProduct_homogQuadMatrix_mulVec,
    Matrix.add_mulVec, dotProduct_add, dotProduct_comm m.ofLp x]
  have hquad : x ⬝ᵥ Matrix.vecMulVec m.ofLp m.ofLp *ᵥ x = (m.ofLp ⬝ᵥ x) ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, Finset.mul_sum, sq,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hcomm : m.ofLp ⬝ᵥ x = x ⬝ᵥ m.ofLp := dotProduct_comm _ _
  rw [hquad, hcomm]
  generalize x ⬝ᵥ S *ᵥ x = a
  generalize x ⬝ᵥ m.ofLp = b
  ring

/-- Block-matrix decomposition of `N.toMatrix` for `N : Matrix.SymmFrobenius (ι ⊕ Unit)`. -/
theorem toMatrix_eq_homogQuadMatrix (N : Matrix.SymmFrobenius (ι ⊕ Unit)) :
    N.toMatrix = Matrix.homogQuadMatrix
      (fun i j ↦ N.toMatrix (.inl i) (.inl j))
      (fun i ↦ N.toMatrix (.inl i) (.inr ()))
      (N.toMatrix (.inr ()) (.inr ())) := by
  let Q : Matrix ι ι ℝ := fun i j ↦ N.toMatrix (.inl i) (.inl j)
  let b : ι → ℝ := fun i ↦ N.toMatrix (.inl i) (.inr ())
  let c : ℝ := N.toMatrix (.inr ()) (.inr ())
  ext x y
  rcases x with i | ⟨⟩ <;> rcases y with j | ⟨⟩
  · exact (Matrix.homogQuadMatrix_inl_inl Q b c i j).symm
  · exact (Matrix.homogQuadMatrix_inl_inr Q b c i ()).symm
  · exact (N.toMatrix_apply_comm (.inr ()) (.inl j)).trans
      (Matrix.homogQuadMatrix_inr_inl Q b c () j).symm
  · exact (Matrix.homogQuadMatrix_inr_inr Q b c () ()).symm

/-- When `S` is positive semidefinite, `momentAugMatrix m S` belongs to
`ProperCone.psdCone (ι ⊕ Unit)`. -/
theorem posSemidef_momentAugMatrix [Fintype ι] (m : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ}
    (hS : S.PosSemidef) :
    momentAugMatrix m S ∈ ProperCone.psdCone (ι ⊕ Unit) := by
  rw [ProperCone.mem_psdCone_iff]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (momentAugMatrix m S).isHermitian_toMatrix fun z ↦ ?_
  let x : ι → ℝ := z ∘ Sum.inl
  let t : ℝ := z (.inr ())
  have hz : z = x ⊕ᵥ fun _ : Unit ↦ t := by
    ext a
    rcases a with i | ⟨⟩ <;> rfl
  rw [hz, star_trivial, sumElim_dotProduct_momentAugMatrix_mulVec m
    (Matrix.isHermitian_iff_isSymm.mp hS.isHermitian)]
  have hxS : 0 ≤ x ⬝ᵥ S *ᵥ x := by simpa only [star_trivial] using hS.dotProduct_mulVec_nonneg x
  exact add_nonneg hxS (sq_nonneg _)

/-- When `S` is positive definite, `momentAugMatrix m S` lies in the topological interior of
`ProperCone.psdCone (ι ⊕ Unit)`. -/
theorem posDef_momentAugMatrix [Fintype ι] (m : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ}
    (hS : S.PosDef) :
    momentAugMatrix m S ∈ interior (ProperCone.psdCone (ι ⊕ Unit) : Set _) := by
  rw [ProperCone.mem_interior_psdCone_iff]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (momentAugMatrix m S).isHermitian_toMatrix fun z hz0 ↦ ?_
  let x : ι → ℝ := z ∘ Sum.inl
  let t : ℝ := z (.inr ())
  have hz : z = x ⊕ᵥ fun _ : Unit ↦ t := by
    ext a
    rcases a with i | ⟨⟩ <;> rfl
  rw [hz, star_trivial, sumElim_dotProduct_momentAugMatrix_mulVec m
    (Matrix.isHermitian_iff_isSymm.mp hS.isHermitian)]
  by_cases hx : x = 0
  · have ht : t ≠ 0 := by
      intro ht0
      apply hz0
      ext a
      rcases a with i | ⟨⟩
      · exact congrFun hx i
      · exact ht0
    rw [hx, Matrix.mulVec_zero, dotProduct_zero, dotProduct_zero, zero_add, zero_add]
    exact sq_pos_of_ne_zero ht
  · have hxS : 0 < x ⬝ᵥ S *ᵥ x := by simpa only [star_trivial] using hS.dotProduct_mulVec_pos hx
    exact add_pos_of_pos_of_nonneg hxS (sq_nonneg _)

end MomentMatrix

section MomentExpectations

variable {ι : Type*} [Fintype ι]

private lemma memLp_coord_of_mem_meanCovAmbiguitySet {m : EuclideanSpace ℝ ι}
    {S : Matrix ι ι ℝ} {P : Measure (EuclideanSpace ℝ ι)} (hP : P ∈ meanCovAmbiguitySet m S)
    (i : ι) :
    MemLp (fun ξ : EuclideanSpace ℝ ι ↦ ξ.ofLp i) 2 P :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' (mem_meanCovAmbiguitySet_iff.mp hP).2.1

private lemma integral_coord_of_mem_meanCovAmbiguitySet {m : EuclideanSpace ℝ ι}
    {S : Matrix ι ι ℝ} {P : Measure (EuclideanSpace ℝ ι)} (hP : P ∈ meanCovAmbiguitySet m S)
    (i : ι) :
    (∫ ξ : EuclideanSpace ℝ ι, ξ.ofLp i ∂P) = m.ofLp i := by
  have hprob : IsProbabilityMeasure P := (mem_meanCovAmbiguitySet_iff.mp hP).1
  have hLp := (mem_meanCovAmbiguitySet_iff.mp hP).2.1
  have hmean := (mem_meanCovAmbiguitySet_iff.mp hP).2.2.1
  have hint := (EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm (hLp.integrable one_le_two)
  simpa [hmean] using hint

private lemma integrable_mul_coord_of_mem_meanCovAmbiguitySet {m : EuclideanSpace ℝ ι}
    {S : Matrix ι ι ℝ} {P : Measure (EuclideanSpace ℝ ι)} (hP : P ∈ meanCovAmbiguitySet m S)
    (i j : ι) :
    Integrable (fun ξ : EuclideanSpace ℝ ι ↦ ξ.ofLp i * ξ.ofLp j) P :=
  (memLp_coord_of_mem_meanCovAmbiguitySet hP i).integrable_mul
    (memLp_coord_of_mem_meanCovAmbiguitySet hP j)

private lemma integral_mul_coord_of_mem_meanCovAmbiguitySet {m : EuclideanSpace ℝ ι}
    {S : Matrix ι ι ℝ} {P : Measure (EuclideanSpace ℝ ι)} (hP : P ∈ meanCovAmbiguitySet m S)
    (i j : ι) :
    (∫ ξ : EuclideanSpace ℝ ι, ξ.ofLp i * ξ.ofLp j ∂P) = S i j + m.ofLp i * m.ofLp j := by
  classical
  have hprob : IsProbabilityMeasure P := (mem_meanCovAmbiguitySet_iff.mp hP).1
  have hcov : TauCeti.covMatrix P i j = S i j := by
    rw [(mem_meanCovAmbiguitySet_iff.mp hP).2.2.2]
  rw [TauCeti.covMatrix_apply, covariance, integral_coord_of_mem_meanCovAmbiguitySet hP i,
    integral_coord_of_mem_meanCovAmbiguitySet hP j] at hcov
  have hi : Integrable (fun ξ : EuclideanSpace ℝ ι ↦ ξ.ofLp i) P :=
    (memLp_coord_of_mem_meanCovAmbiguitySet hP i).integrable one_le_two
  have hj : Integrable (fun ξ : EuclideanSpace ℝ ι ↦ ξ.ofLp j) P :=
    (memLp_coord_of_mem_meanCovAmbiguitySet hP j).integrable one_le_two
  have hij : Integrable (fun ξ : EuclideanSpace ℝ ι ↦ ξ.ofLp i * ξ.ofLp j) P :=
    integrable_mul_coord_of_mem_meanCovAmbiguitySet hP i j
  have hsub1 : (∫ ξ : EuclideanSpace ℝ ι, ξ.ofLp i * ξ.ofLp j - m.ofLp i * ξ.ofLp j ∂P) =
      (∫ ξ : EuclideanSpace ℝ ι, ξ.ofLp i * ξ.ofLp j ∂P) - m.ofLp i * m.ofLp j := by
    rw [integral_sub hij (hj.const_mul (m.ofLp i)), integral_const_mul,
      integral_coord_of_mem_meanCovAmbiguitySet hP j]
  have hsub2 : (∫ ξ : EuclideanSpace ℝ ι, ξ.ofLp i * m.ofLp j - m.ofLp i * m.ofLp j ∂P) = 0 := by
    rw [integral_sub (hi.mul_const (m.ofLp j)) (integrable_const (m.ofLp i * m.ofLp j)),
      integral_mul_const, integral_coord_of_mem_meanCovAmbiguitySet hP i, integral_const,
      probReal_univ, one_smul, sub_self]
  have hf1 : Integrable (fun ξ : EuclideanSpace ℝ ι ↦ ξ.ofLp i * ξ.ofLp j - m.ofLp i * ξ.ofLp j)
      P := hij.sub (hj.const_mul (m.ofLp i))
  have hf2 : Integrable (fun ξ : EuclideanSpace ℝ ι ↦ ξ.ofLp i * m.ofLp j - m.ofLp i * m.ofLp j)
      P := (hi.mul_const (m.ofLp j)).sub (integrable_const (m.ofLp i * m.ofLp j))
  have hfun : (fun ξ : EuclideanSpace ℝ ι ↦ (ξ.ofLp i - m.ofLp i) * (ξ.ofLp j - m.ofLp j)) =
      (fun ξ : EuclideanSpace ℝ ι ↦
        (ξ.ofLp i * ξ.ofLp j - m.ofLp i * ξ.ofLp j) -
          (ξ.ofLp i * m.ofLp j - m.ofLp i * m.ofLp j)) := by
    ext ξ; ring
  have hexp : (∫ ξ : EuclideanSpace ℝ ι,
      (ξ.ofLp i - m.ofLp i) * (ξ.ofLp j - m.ofLp j) ∂P) =
      (∫ ξ : EuclideanSpace ℝ ι, ξ.ofLp i * ξ.ofLp j ∂P) - m.ofLp i * m.ofLp j := by
    rw [hfun, integral_sub hf1 hf2, hsub1, hsub2, sub_zero]
  linarith

/-- Every inhomogeneous quadratic function `ξ ↦ Matrix.inhomogQuad Q b c ξ.ofLp` is integrable
under every measure `P ∈ meanCovAmbiguitySet m S`. -/
theorem integrable_inhomogQuad_of_mem_meanCovAmbiguitySet {m : EuclideanSpace ℝ ι}
    {S : Matrix ι ι ℝ} {P : Measure (EuclideanSpace ℝ ι)} (hP : P ∈ meanCovAmbiguitySet m S)
    (Q : Matrix ι ι ℝ) (b : ι → ℝ) (c : ℝ) :
    Integrable (fun ξ : EuclideanSpace ℝ ι ↦ Matrix.inhomogQuad Q b c ξ.ofLp) P := by
  have hprob : IsProbabilityMeasure P := (mem_meanCovAmbiguitySet_iff.mp hP).1
  have hfun : (fun ξ : EuclideanSpace ℝ ι ↦ Matrix.inhomogQuad Q b c ξ.ofLp) =
      fun ξ ↦ (∑ i : ι, ∑ j : ι, Q i j * (ξ.ofLp i * ξ.ofLp j)) +
        (2 * ∑ i : ι, b i * ξ.ofLp i) + c := by
    ext ξ
    simp only [Matrix.inhomogQuad_apply, Matrix.mulVec, dotProduct, Finset.mul_sum]
    congr 1
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hfun]
  refine ((integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
    (integrable_mul_coord_of_mem_meanCovAmbiguitySet hP i j).const_mul _).add
    ((integrable_finsetSum _ fun i _ ↦
      ((memLp_coord_of_mem_meanCovAmbiguitySet hP i).integrable one_le_two).const_mul _).const_mul
      _)).add (integrable_const _)

/-- Exact expectation formula for any symmetric matrix `N : Matrix.SymmFrobenius (ι ⊕ Unit)`
under `P ∈ meanCovAmbiguitySet m S`:
`∫ ξ, (ξ.ofLp ⊕ᵥ 1) ⬝ᵥ N.toMatrix *ᵥ (ξ.ofLp ⊕ᵥ 1) ∂P = inner ℝ (momentAugMatrix m S) N`. -/
theorem integral_sumElim_dotProduct_mulVec_of_mem_meanCovAmbiguitySet {m : EuclideanSpace ℝ ι}
    {S : Matrix ι ι ℝ} (hS : S.IsSymm) {P : Measure (EuclideanSpace ℝ ι)}
    (hP : P ∈ meanCovAmbiguitySet m S) (N : Matrix.SymmFrobenius (ι ⊕ Unit)) :
    (∫ ξ : EuclideanSpace ℝ ι,
        (ξ.ofLp ⊕ᵥ fun _ : Unit ↦ (1 : ℝ)) ⬝ᵥ N.toMatrix *ᵥ
          (ξ.ofLp ⊕ᵥ fun _ : Unit ↦ (1 : ℝ)) ∂P) =
      inner ℝ (momentAugMatrix m S) N := by
  have hprob : IsProbabilityMeasure P := (mem_meanCovAmbiguitySet_iff.mp hP).1
  let Q : Matrix ι ι ℝ := fun i j ↦ N.toMatrix (.inl i) (.inl j)
  let b : ι → ℝ := fun i ↦ N.toMatrix (.inl i) (.inr ())
  let c : ℝ := N.toMatrix (.inr ()) (.inr ())
  have hN_eq : N.toMatrix = Matrix.homogQuadMatrix Q b c := toMatrix_eq_homogQuadMatrix N
  have hfun : (fun ξ : EuclideanSpace ℝ ι ↦
      (ξ.ofLp ⊕ᵥ fun _ : Unit ↦ (1 : ℝ)) ⬝ᵥ N.toMatrix *ᵥ
        (ξ.ofLp ⊕ᵥ fun _ : Unit ↦ (1 : ℝ))) =
      fun ξ ↦ (∑ i : ι, ∑ j : ι, Q i j * (ξ.ofLp i * ξ.ofLp j)) +
        (2 * ∑ i : ι, b i * ξ.ofLp i) + c := by
    ext ξ
    rw [hN_eq, Matrix.sumElim_one_dotProduct_homogQuadMatrix_mulVec]
    simp only [Matrix.inhomogQuad_apply, Matrix.mulVec, dotProduct, Finset.mul_sum]
    congr 1
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hquad_int : Integrable (fun ξ : EuclideanSpace ℝ ι ↦
      (∑ i : ι, ∑ j : ι, Q i j * (ξ.ofLp i * ξ.ofLp j)) + (2 * ∑ i : ι, b i * ξ.ofLp i)) P :=
    (integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
      (integrable_mul_coord_of_mem_meanCovAmbiguitySet hP i j).const_mul _).add
      ((integrable_finsetSum _ fun i _ ↦
        ((memLp_coord_of_mem_meanCovAmbiguitySet hP i).integrable one_le_two).const_mul _
        ).const_mul _)
  have hint_lhs :
      (∫ ξ : EuclideanSpace ℝ ι,
          (ξ.ofLp ⊕ᵥ fun _ : Unit ↦ (1 : ℝ)) ⬝ᵥ N.toMatrix *ᵥ
            (ξ.ofLp ⊕ᵥ fun _ : Unit ↦ (1 : ℝ)) ∂P) =
        (∑ i : ι, ∑ j : ι, Q i j * (S i j + m.ofLp i * m.ofLp j)) +
          2 * (∑ i : ι, b i * m.ofLp i) + c := by
    rw [hfun, integral_add hquad_int (integrable_const c), integral_const, probReal_univ, one_smul,
      integral_add
        (integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
          (integrable_mul_coord_of_mem_meanCovAmbiguitySet hP i j).const_mul _)
        ((integrable_finsetSum _ fun i _ ↦
          ((memLp_coord_of_mem_meanCovAmbiguitySet hP i).integrable one_le_two).const_mul _
          ).const_mul _)]
    congr 1
    congr 1
    · rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
        (integrable_mul_coord_of_mem_meanCovAmbiguitySet hP i j).const_mul _]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [integral_finsetSum _ fun j _ ↦
        (integrable_mul_coord_of_mem_meanCovAmbiguitySet hP i j).const_mul _]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [integral_const_mul, integral_mul_coord_of_mem_meanCovAmbiguitySet hP i j]
    · rw [integral_const_mul, integral_finsetSum _ fun i _ ↦
        ((memLp_coord_of_mem_meanCovAmbiguitySet hP i).integrable one_le_two).const_mul _]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [integral_const_mul, integral_coord_of_mem_meanCovAmbiguitySet hP i]
  rw [hint_lhs, Matrix.SymmFrobenius.inner_eq_sum]
  simp only [Fintype.sum_sum_type, Finset.univ_unique, PUnit.default_eq_unit,
    Finset.sum_singleton, toMatrix_momentAugMatrix m hS, hN_eq,
    Matrix.homogQuadMatrix_inl_inl, Matrix.homogQuadMatrix_inl_inr,
    Matrix.homogQuadMatrix_inr_inl, Matrix.homogQuadMatrix_inr_inr, Matrix.add_apply,
    Matrix.vecMulVec_apply, one_mul]
  have hcross : (∑ i : ι, m.ofLp i * b i) + (∑ j : ι, m.ofLp j * b j) =
      2 * ∑ i : ι, b i * m.ofLp i := by
    rw [two_mul, Finset.sum_congr rfl fun i _ ↦ mul_comm (b i) (m.ofLp i)]
  have hquad_sum :
      (∑ i : ι, ∑ j : ι, (S i j + m.ofLp i * m.ofLp j) * Q i j) =
        ∑ i : ι, ∑ j : ι, Q i j * (S i j + m.ofLp i * m.ofLp j) :=
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  simp_rw [Finset.sum_add_distrib]
  rw [hquad_sum, ← hcross]
  ring

end MomentExpectations

/-! ### Quadratic CVaR SDP feasibility and weak duality -/

section QuadCVaRSDP

variable {ι : Type*}

/-- Symmetric `(ι ⊕ Unit)` matrix representing `ξ ↦ ξ ⬝ᵥ Q *ᵥ ξ + q ⬝ᵥ ξ + q₀ - β`. -/
@[expose]
noncomputable def quadShiftMat (Q : Matrix ι ι ℝ) (q : EuclideanSpace ℝ ι) (q₀ β : ℝ) :
    Matrix.SymmFrobenius (ι ⊕ Unit) :=
  Matrix.SymmFrobenius.ofIsSymm
    (Matrix.homogQuadMatrix ((1 / 2 : ℝ) • (Q + Qᵀ)) ((1 / 2 : ℝ) • q.ofLp) (q₀ - β))
    (Matrix.IsSymm.homogQuadMatrix
      (by
        ext i j
        simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply, smul_eq_mul]
        ring)
      ((1 / 2 : ℝ) • q.ofLp) (q₀ - β))

/-- Definitional formula for `PaperLib.ChanceConstrained.quadShiftMat`. -/
theorem quadShiftMat_def (Q : Matrix ι ι ℝ) (q : EuclideanSpace ℝ ι) (q₀ β : ℝ) :
    quadShiftMat Q q q₀ β =
      Matrix.SymmFrobenius.ofIsSymm
        (Matrix.homogQuadMatrix ((1 / 2 : ℝ) • (Q + Qᵀ)) ((1 / 2 : ℝ) • q.ofLp) (q₀ - β))
        (Matrix.IsSymm.homogQuadMatrix
          (by
            ext i j
            simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply, smul_eq_mul]
            ring)
          ((1 / 2 : ℝ) • q.ofLp) (q₀ - β)) :=
  rfl

/-- Underlying matrix of `quadShiftMat Q q q₀ β` when `Q` is symmetric. -/
@[simp]
theorem toMatrix_quadShiftMat {Q : Matrix ι ι ℝ} (hQ : Q.IsSymm) (q : EuclideanSpace ℝ ι)
    (q₀ β : ℝ) :
    (quadShiftMat Q q q₀ β).toMatrix =
      Matrix.homogQuadMatrix Q ((1 / 2 : ℝ) • q.ofLp) (q₀ - β) := by
  rw [quadShiftMat_def, Matrix.SymmFrobenius.toMatrix_ofIsSymm, half_add_transpose_eq_self hQ]

/-- Quadratic form identity for `quadShiftMat Q q q₀ β` at `ξ ⊕ᵥ 1`. -/
theorem sumElim_one_dotProduct_quadShiftMat_mulVec [Fintype ι] {Q : Matrix ι ι ℝ} (hQ : Q.IsSymm)
    (q : EuclideanSpace ℝ ι) (q₀ β : ℝ) (ξ : EuclideanSpace ℝ ι) :
    (ξ.ofLp ⊕ᵥ fun _ : Unit ↦ (1 : ℝ)) ⬝ᵥ (quadShiftMat Q q q₀ β).toMatrix *ᵥ
        (ξ.ofLp ⊕ᵥ fun _ : Unit ↦ (1 : ℝ)) =
      (ξ.ofLp ⬝ᵥ Q *ᵥ ξ.ofLp + q.ofLp ⬝ᵥ ξ.ofLp + q₀) - β := by
  rw [toMatrix_quadShiftMat hQ, Matrix.sumElim_one_dotProduct_homogQuadMatrix_mulVec,
    Matrix.inhomogQuad_apply, smul_dotProduct, smul_eq_mul]
  ring

/-- Dual SDP feasibility predicate for the quadratic worst-case CVaR reformulation:
`M ⪰ 0` and `M - quadShiftMat Q q q₀ β ⪰ 0`. -/
@[expose]
def IsQuadCVaRSDPFeasible [Fintype ι] (Q : Matrix ι ι ℝ) (q : EuclideanSpace ℝ ι) (q₀ β : ℝ)
    (M : Matrix.SymmFrobenius (ι ⊕ Unit)) : Prop :=
  M ∈ ProperCone.psdCone (ι ⊕ Unit) ∧ M - quadShiftMat Q q q₀ β ∈ ProperCone.psdCone (ι ⊕ Unit)

/-- Definitional unfolding of `PaperLib.ChanceConstrained.IsQuadCVaRSDPFeasible`. -/
theorem isQuadCVaRSDPFeasible_def [Fintype ι] (Q : Matrix ι ι ℝ) (q : EuclideanSpace ℝ ι)
    (q₀ β : ℝ) (M : Matrix.SymmFrobenius (ι ⊕ Unit)) :
    IsQuadCVaRSDPFeasible Q q q₀ β M ↔
      M ∈ ProperCone.psdCone (ι ⊕ Unit) ∧
        M - quadShiftMat Q q q₀ β ∈ ProperCone.psdCone (ι ⊕ Unit) :=
  Iff.rfl

/-- Characterization of `PaperLib.ChanceConstrained.IsQuadCVaRSDPFeasible`. -/
@[simp, grind =]
theorem isQuadCVaRSDPFeasible_iff [Fintype ι] {Q : Matrix ι ι ℝ} {q : EuclideanSpace ℝ ι}
    {q₀ β : ℝ} {M : Matrix.SymmFrobenius (ι ⊕ Unit)} :
    IsQuadCVaRSDPFeasible Q q q₀ β M ↔
      M ∈ ProperCone.psdCone (ι ⊕ Unit) ∧
        M - quadShiftMat Q q q₀ β ∈ ProperCone.psdCone (ι ⊕ Unit) :=
  Iff.rfl

/-- **Weak SDP duality for quadratic worst-case CVaR**: for every `P ∈ meanCovAmbiguitySet m S`
and every SDP-feasible pair `(β, M)`,
`rvExpectedShortfall P (1 - ρ) L ≤ β + ρ⁻¹ * inner ℝ (momentAugMatrix m S) M`. -/
theorem rvExpectedShortfall_quad_le_sdp [Fintype ι] {m : EuclideanSpace ℝ ι}
    {S : Matrix ι ι ℝ} (hS : S.IsSymm) {P : Measure (EuclideanSpace ℝ ι)}
    (hP : P ∈ meanCovAmbiguitySet m S) {Q : Matrix ι ι ℝ} (hQ : Q.IsSymm)
    (q : EuclideanSpace ℝ ι) (q₀ : ℝ) {ρ : ℝ} (hρ : ρ ∈ Set.Ioo 0 1) {β : ℝ}
    {M : Matrix.SymmFrobenius (ι ⊕ Unit)} (hM : IsQuadCVaRSDPFeasible Q q q₀ β M) :
    ProbabilityTheory.rvExpectedShortfall P (1 - ρ)
        (fun ξ : EuclideanSpace ℝ ι ↦ ξ.ofLp ⬝ᵥ Q *ᵥ ξ.ofLp + q.ofLp ⬝ᵥ ξ.ofLp + q₀) ≤
      β + ρ⁻¹ * inner ℝ (momentAugMatrix m S) M := by
  have hprob : IsProbabilityMeasure P := (mem_meanCovAmbiguitySet_iff.mp hP).1
  let L : EuclideanSpace ℝ ι → ℝ := fun ξ ↦ ξ.ofLp ⬝ᵥ Q *ᵥ ξ.ofLp + q.ofLp ⬝ᵥ ξ.ofLp + q₀
  let fM : EuclideanSpace ℝ ι → ℝ := fun ξ ↦
    (ξ.ofLp ⊕ᵥ fun _ : Unit ↦ (1 : ℝ)) ⬝ᵥ M.toMatrix *ᵥ
      (ξ.ofLp ⊕ᵥ fun _ : Unit ↦ (1 : ℝ))
  have hL_eq : L = fun ξ ↦ Matrix.inhomogQuad Q ((1 / 2 : ℝ) • q.ofLp) q₀ ξ.ofLp := by
    ext ξ
    simp only [L, Matrix.inhomogQuad_apply, smul_dotProduct, smul_eq_mul]
    ring
  have hL_int : Integrable L P := by
    rw [hL_eq]
    exact integrable_inhomogQuad_of_mem_meanCovAmbiguitySet hP Q ((1 / 2 : ℝ) • q.ofLp) q₀
  let Q_M : Matrix ι ι ℝ := fun i j ↦ M.toMatrix (.inl i) (.inl j)
  let b_M : ι → ℝ := fun i ↦ M.toMatrix (.inl i) (.inr ())
  let c_M : ℝ := M.toMatrix (.inr ()) (.inr ())
  have hM_block : M.toMatrix = Matrix.homogQuadMatrix Q_M b_M c_M :=
    toMatrix_eq_homogQuadMatrix M
  have hfM_eq : fM = fun ξ ↦ Matrix.inhomogQuad Q_M b_M c_M ξ.ofLp := by
    ext ξ
    dsimp [fM]
    rw [hM_block, Matrix.sumElim_one_dotProduct_homogQuadMatrix_mulVec]
  have hfM_int : Integrable fM P := by
    rw [hfM_eq]
    exact integrable_inhomogQuad_of_mem_meanCovAmbiguitySet hP Q_M b_M c_M
  have hhinge_le : ∀ ξ : EuclideanSpace ℝ ι, max (L ξ - β) 0 ≤ fM ξ := fun ξ ↦ by
    let z : ι ⊕ Unit → ℝ := ξ.ofLp ⊕ᵥ fun _ : Unit ↦ (1 : ℝ)
    have h1 : 0 ≤ fM ξ := by
      simpa only [fM, z, star_trivial] using
        (ProperCone.mem_psdCone_iff.mp hM.1).dotProduct_mulVec_nonneg z
    have h2 : L ξ - β ≤ fM ξ := by
      have hsub := (ProperCone.mem_psdCone_iff.mp hM.2).dotProduct_mulVec_nonneg z
      rw [star_trivial, map_sub, Matrix.sub_mulVec, dotProduct_sub,
        sumElim_one_dotProduct_quadShiftMat_mulVec hQ q q₀ β ξ] at hsub
      exact sub_nonneg.mp hsub
    exact max_le h2 h1
  have hhinge_int : Integrable (fun ξ : EuclideanSpace ℝ ι ↦ max (L ξ - β) 0) P :=
    (hL_int.sub (integrable_const β)).sup (integrable_const 0)
  have hint_le : (∫ ξ : EuclideanSpace ℝ ι, max (L ξ - β) 0 ∂P) ≤
      inner ℝ (momentAugMatrix m S) M := by
    calc (∫ ξ : EuclideanSpace ℝ ι, max (L ξ - β) 0 ∂P)
      _ ≤ ∫ ξ : EuclideanSpace ℝ ι, fM ξ ∂P :=
          integral_mono hhinge_int hfM_int hhinge_le
      _ = inner ℝ (momentAugMatrix m S) M :=
          integral_sumElim_dotProduct_mulVec_of_mem_meanCovAmbiguitySet hS hP M
  have hES_le : ProbabilityTheory.rvExpectedShortfall P (1 - ρ) L ≤
      cvarShiftObj P L ρ (-β) :=
    rvExpectedShortfall_le_cvarShiftObj hL_int hρ (-β)
  have hshift_le :
      cvarShiftObj P L ρ (-β) ≤ β + ρ⁻¹ * inner ℝ (momentAugMatrix m S) M := by
    rw [cvarShiftObj_apply]
    simp only [sub_neg_eq_add]
    have hmul : ρ⁻¹ * (∫ ξ : EuclideanSpace ℝ ι, max (L ξ - β) 0 ∂P) ≤
        ρ⁻¹ * inner ℝ (momentAugMatrix m S) M :=
      mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr hρ.1.le)
    have hsub_add : (∫ ω : EuclideanSpace ℝ ι, max (L ω + -β) 0 ∂P) =
        ∫ ω : EuclideanSpace ℝ ι, max (L ω - β) 0 ∂P := by
      simp_rw [← sub_eq_add_neg]
    rw [hsub_add]
    linarith
  exact hES_le.trans hshift_le

end QuadCVaRSDP

/-! ### Spectral atomic lifting of positive semidefinite moment matrices -/

section SpectralAtomicLift

variable {ι : Type*}

/-- Homogenized lift `(x ⊕ᵥ 1) : EuclideanSpace ℝ (ι ⊕ Unit)` of a vector
`x : EuclideanSpace ℝ ι`. -/
@[expose]
def sumLiftVec (x : EuclideanSpace ℝ ι) : EuclideanSpace ℝ (ι ⊕ Unit) :=
  WithLp.toLp 2 (Sum.elim x.ofLp (fun _ ↦ 1))

@[simp]
lemma sumLiftVec_apply_inl (x : EuclideanSpace ℝ ι) (i : ι) :
    (sumLiftVec x).ofLp (.inl i) = x.ofLp i :=
  rfl

@[simp]
lemma sumLiftVec_apply_inr (x : EuclideanSpace ℝ ι) (u : Unit) :
    (sumLiftVec x).ofLp (.inr u) = 1 :=
  rfl

/-- Frobenius inner product of `N : Matrix.SymmFrobenius (ι ⊕ Unit)` with
`outerSelf (sumLiftVec x)` equals the quadratic form `(x ⊕ᵥ 1) ⬝ᵥ N.toMatrix *ᵥ (x ⊕ᵥ 1)`. -/
theorem inner_outerSelf_sumLiftVec [Fintype ι] (N : Matrix.SymmFrobenius (ι ⊕ Unit))
    (x : EuclideanSpace ℝ ι) :
    inner ℝ N (Matrix.SymmFrobenius.outerSelf (sumLiftVec x)) =
      (x.ofLp ⊕ᵥ fun _ : Unit ↦ (1 : ℝ)) ⬝ᵥ N.toMatrix *ᵥ
        (x.ofLp ⊕ᵥ fun _ : Unit ↦ (1 : ℝ)) := by
  let Q0 : Matrix ι ι ℝ := fun i j ↦ N.toMatrix (.inl i) (.inl j)
  let b0 : ι → ℝ := fun i ↦ N.toMatrix (.inl i) (.inr ())
  let c0 : ℝ := N.toMatrix (.inr ()) (.inr ())
  have hN : N.toMatrix = Matrix.homogQuadMatrix Q0 b0 c0 := toMatrix_eq_homogQuadMatrix N
  rw [hN, Matrix.sumElim_one_dotProduct_homogQuadMatrix_mulVec,
    Matrix.inhomogQuad_apply, Matrix.SymmFrobenius.inner_eq_sum]
  simp only [Matrix.SymmFrobenius.toMatrix_outerSelf_apply, sumLiftVec_apply_inl,
    sumLiftVec_apply_inr, Fintype.sum_sum_type, Finset.univ_unique, PUnit.default_eq_unit,
    Finset.sum_singleton, dotProduct, Matrix.mulVec, Finset.mul_sum, mul_one, one_mul]
  have h1 : (∑ i : ι, ∑ j : ι, N.toMatrix (.inl i) (.inl j) * (x.ofLp i * x.ofLp j)) =
      ∑ i : ι, ∑ j : ι, x.ofLp i * (N.toMatrix (.inl i) (.inl j) * x.ofLp j) :=
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have h2 : (∑ i : ι, N.toMatrix (.inl i) (.inr ()) * x.ofLp i) +
      (∑ j : ι, N.toMatrix (.inr ()) (.inl j) * x.ofLp j) =
      2 * ∑ i : ι, N.toMatrix (.inl i) (.inr ()) * x.ofLp i := by
    have hsymm : (∑ j : ι, N.toMatrix (.inr ()) (.inl j) * x.ofLp j) =
        ∑ i : ι, N.toMatrix (.inl i) (.inr ()) * x.ofLp i :=
      Finset.sum_congr rfl fun i _ ↦ by rw [N.toMatrix_apply_comm (.inr ()) (.inl i)]
    rw [hsymm, two_mul]
  rw [Finset.sum_add_distrib, h1]
  dsimp [Q0, b0, c0]
  have h3 : (∑ i : ι, 2 * (N.toMatrix (.inl i) (.inr ()) * x.ofLp i)) =
      2 * ∑ i : ι, N.toMatrix (.inl i) (.inr ()) * x.ofLp i :=
    (Finset.mul_sum _ _ _).symm
  rw [h3, ← h2]
  ring

private def sumInlVec (u : EuclideanSpace ℝ ι) : EuclideanSpace ℝ (ι ⊕ Unit) :=
  WithLp.toLp 2 (Sum.elim u.ofLp (fun _ ↦ 0))

private def sumInlProj (v : EuclideanSpace ℝ (ι ⊕ Unit)) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 (fun i ↦ v.ofLp (.inl i))

private lemma sumLiftVec_add_add_sumLiftVec_sub (x₀ u : EuclideanSpace ℝ ι) (δ lam : ℝ)
    (hδ : 0 < δ) (hlam : 0 ≤ lam) :
    let r : ℝ := Real.sqrt (lam / δ)
    (δ / 2) • Matrix.SymmFrobenius.outerSelf (sumLiftVec (x₀ + r • u)) +
        (δ / 2) • Matrix.SymmFrobenius.outerSelf (sumLiftVec (x₀ - r • u)) =
      δ • Matrix.SymmFrobenius.outerSelf (sumLiftVec x₀) +
        lam • Matrix.SymmFrobenius.outerSelf (sumInlVec u) := by
  intro r
  have hr_sq : r ^ 2 = lam / δ := Real.sq_sqrt (div_nonneg hlam hδ.le)
  have hδ_mul : δ * r ^ 2 = lam := by
    rw [hr_sq]
    exact mul_div_cancel₀ lam hδ.ne'
  ext a b
  rcases a with i | ⟨⟩ <;> rcases b with j | ⟨⟩
  · simp only [map_add, map_smul, Matrix.add_apply, Matrix.smul_apply,
      Matrix.SymmFrobenius.toMatrix_outerSelf_apply, sumLiftVec, sumInlVec,
      Sum.elim_inl, WithLp.ofLp_add, WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.add_apply,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    calc (δ / 2) * ((x₀.ofLp i + r * u.ofLp i) * (x₀.ofLp j + r * u.ofLp j)) +
          (δ / 2) * ((x₀.ofLp i - r * u.ofLp i) * (x₀.ofLp j - r * u.ofLp j))
      _ = δ * (x₀.ofLp i * x₀.ofLp j) + (δ * r ^ 2) * (u.ofLp i * u.ofLp j) := by ring
      _ = δ * (x₀.ofLp i * x₀.ofLp j) + lam * (u.ofLp i * u.ofLp j) := by rw [hδ_mul]
  · simp only [map_add, map_smul, Matrix.add_apply, Matrix.smul_apply,
      Matrix.SymmFrobenius.toMatrix_outerSelf_apply, sumLiftVec, sumInlVec,
      Sum.elim_inl, Sum.elim_inr, WithLp.ofLp_add, WithLp.ofLp_sub, WithLp.ofLp_smul,
      Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_one, mul_zero, add_zero]
    ring
  · simp only [map_add, map_smul, Matrix.add_apply, Matrix.smul_apply,
      Matrix.SymmFrobenius.toMatrix_outerSelf_apply, sumLiftVec, sumInlVec,
      Sum.elim_inl, Sum.elim_inr, WithLp.ofLp_add, WithLp.ofLp_sub, WithLp.ofLp_smul,
      Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, one_mul, zero_mul]
    ring
  · simp only [map_add, map_smul, Matrix.add_apply, Matrix.smul_apply,
      Matrix.SymmFrobenius.toMatrix_outerSelf_apply, sumLiftVec, sumInlVec,
      Sum.elim_inr, smul_eq_mul, mul_one, mul_zero, add_zero]
    ring

private lemma spectral_outerSelf_decomp [Fintype ι] [DecidableEq ι]
    (W : Matrix.SymmFrobenius (ι ⊕ Unit)) :
    let hW := W.isHermitian_toMatrix
    W = ∑ k : ι ⊕ Unit,
      (hW.eigenvalues k) • Matrix.SymmFrobenius.outerSelf (hW.eigenvectorBasis k) := by
  intro hW
  ext a b
  have hspec := congrFun (congrFun hW.spectral_theorem a) b
  rw [Unitary.conjStarAlgAut_apply, Matrix.mul_assoc, Matrix.mul_apply] at hspec
  simp only [map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply,
    Matrix.SymmFrobenius.toMatrix_outerSelf_apply, smul_eq_mul]
  rw [hspec]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.mul_apply]
  have hcol : ∀ x, (hW.eigenvectorUnitary : Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℝ) x k =
      (hW.eigenvectorBasis k).ofLp x := fun _ ↦ rfl
  have hstar : ∀ x y,
      (star (hW.eigenvectorUnitary : Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℝ)) x y =
        (hW.eigenvectorUnitary : Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℝ) y x := fun _ _ ↦ rfl
  simp only [Matrix.diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    ↓reduceIte, Function.comp_apply, RCLike.ofReal_real_eq_id, id_eq, hcol, hstar]
  ring

/-- Spectral atomic representation of any positive semidefinite `(ι ⊕ Unit)` symmetric matrix `W`
with positive bottom-right corner `0 < W (.inr ()) (.inr ())` as a nonnegative conical combination
of rank-one lifted outer products `outerSelf (sumLiftVec (ξ k))`. -/
theorem exists_finset_atomic_eq_of_posSemidef [Finite ι]
    {W : Matrix.SymmFrobenius (ι ⊕ Unit)} (hW : W.toMatrix.PosSemidef)
    (hrr : 0 < W.toMatrix (.inr ()) (.inr ())) :
    ∃ (n : ℕ) (w : Fin n → ℝ) (ξ : Fin n → EuclideanSpace ℝ ι),
      (∀ k, 0 ≤ w k) ∧
      (∑ k, w k = W.toMatrix (.inr ()) (.inr ())) ∧
      (W = ∑ k, w k • Matrix.SymmFrobenius.outerSelf (sumLiftVec (ξ k))) := by
  have : Fintype ι := Fintype.ofFinite ι
  classical
  let N := ι ⊕ Unit
  let hHerm := W.isHermitian_toMatrix
  let lam : N → ℝ := hHerm.eigenvalues
  let v : N → EuclideanSpace ℝ N := fun k ↦ hHerm.eigenvectorBasis k
  have hlam : ∀ k, 0 ≤ lam k := fun k ↦ hW.eigenvalues_nonneg k
  have hW_eq : W = ∑ k : N, lam k • Matrix.SymmFrobenius.outerSelf (v k) :=
    spectral_outerSelf_decomp W
  let Spos : Finset N := Finset.univ.filter fun k ↦ 0 < lam k * (v k).ofLp (.inr ()) ^ 2
  let Szl : Finset N := Finset.univ.filter fun k ↦ 0 < lam k ∧ (v k).ofLp (.inr ()) = 0
  have hrr_sum : W.toMatrix (.inr ()) (.inr ()) =
      ∑ k ∈ Spos, lam k * (v k).ofLp (.inr ()) ^ 2 := by
    have h1 := congrFun (congrFun (congrArg Matrix.SymmFrobenius.toMatrix hW_eq) (.inr ()))
      (.inr ())
    simp only [map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply,
      Matrix.SymmFrobenius.toMatrix_outerSelf_apply, smul_eq_mul] at h1
    rw [h1, ← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun k : N ↦ 0 < lam k * (v k).ofLp (.inr ()) ^ 2)]
    have hzero : (∑ k ∈ Finset.univ.filter (fun k : N ↦
        ¬ 0 < lam k * (v k).ofLp (.inr ()) ^ 2), lam k * ((v k).ofLp (.inr ()) *
        (v k).ofLp (.inr ()))) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      rw [Finset.mem_filter] at hk
      have hnn : 0 ≤ lam k * (v k).ofLp (.inr ()) ^ 2 := mul_nonneg (hlam k) (sq_nonneg _)
      linarith [le_antisymm (not_lt.mp hk.2) hnn,
        show (v k).ofLp (.inr ()) * (v k).ofLp (.inr ()) = (v k).ofLp (.inr ()) ^ 2 by ring]
    rw [hzero, add_zero]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hSpos_ne : Spos.Nonempty := by
    by_contra! hEmpty
    rw [hEmpty, Finset.sum_empty] at hrr_sum
    linarith
  obtain ⟨k₀, hk₀⟩ := hSpos_ne
  have hk₀_pos : 0 < lam k₀ * (v k₀).ofLp (.inr ()) ^ 2 := (Finset.mem_filter.mp hk₀).2
  have hv_lift : ∀ k ∈ Spos,
      lam k • Matrix.SymmFrobenius.outerSelf (v k) =
        (lam k * (v k).ofLp (.inr ()) ^ 2) •
          Matrix.SymmFrobenius.outerSelf
            (sumLiftVec (((v k).ofLp (.inr ()))⁻¹ • sumInlProj (v k))) := fun k hk ↦ by
    have hk_pos : 0 < lam k * (v k).ofLp (.inr ()) ^ 2 := (Finset.mem_filter.mp hk).2
    have ht_ne : (v k).ofLp (.inr ()) ≠ 0 := by
      intro ht0
      rw [ht0] at hk_pos
      simp at hk_pos
    have hv_eq : v k = (v k).ofLp (.inr ()) •
        sumLiftVec (((v k).ofLp (.inr ()))⁻¹ • sumInlProj (v k)) := by
      ext a
      rcases a with i | ⟨⟩
      · simp only [sumLiftVec, sumInlProj, WithLp.ofLp_smul, Pi.smul_apply,
          Sum.elim_inl, smul_eq_mul]
        field_simp [ht_ne]
      · simp only [sumLiftVec, WithLp.ofLp_smul, Pi.smul_apply, Sum.elim_inr,
          smul_eq_mul, mul_one]
    nth_rw 1 [hv_eq]
    rw [Matrix.SymmFrobenius.outerSelf_smul, smul_smul]
  have hdecomp_parts :
      W = (∑ k ∈ Spos, lam k • Matrix.SymmFrobenius.outerSelf (v k)) +
        ∑ k ∈ Szl, lam k • Matrix.SymmFrobenius.outerSelf (v k) := by
    rw [hW_eq]
    have hdisj : Disjoint Spos Szl := by
      rw [Finset.disjoint_filter]
      rintro k _ h1 ⟨_, h2⟩
      rw [h2] at h1
      simp at h1
    have hunion : Spos ∪ Szl = Finset.univ.filter (fun k : N ↦ 0 < lam k) := by
      ext k
      simp only [Spos, Szl, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro (h | h)
        · by_contra! hle
          have h0 : lam k = 0 := le_antisymm hle (hlam k)
          rw [h0, zero_mul] at h
          exact lt_irrefl 0 h
        · exact h.1
      · intro hpos
        by_cases ht : (v k).ofLp (.inr ()) = 0
        · exact Or.inr ⟨hpos, ht⟩
        · exact Or.inl (mul_pos hpos (sq_pos_of_ne_zero ht))
    rw [← Finset.sum_union hdisj, hunion, ← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun k : N ↦ 0 < lam k)]
    have hzero : (∑ k ∈ Finset.univ.filter (fun k : N ↦ ¬ 0 < lam k),
        lam k • Matrix.SymmFrobenius.outerSelf (v k)) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      rw [Finset.mem_filter] at hk
      have h0 : lam k = 0 := le_antisymm (not_lt.mp hk.2) (hlam k)
      rw [h0, zero_smul]
    rw [hzero, add_zero]
  let x₀ : EuclideanSpace ℝ ι := ((v k₀).ofLp (.inr ()))⁻¹ • sumInlProj (v k₀)
  let w₀ : ℝ := lam k₀ * (v k₀).ofLp (.inr ()) ^ 2
  by_cases hSzl : Szl = ∅
  · let e := Fintype.equivFin ↥Spos
    refine ⟨Fintype.card ↥Spos,
      fun k ↦ lam (e.symm k).1 * (v (e.symm k).1).ofLp (.inr ()) ^ 2,
      fun k ↦ ((v (e.symm k).1).ofLp (.inr ()))⁻¹ • sumInlProj (v (e.symm k).1),
      fun k ↦ mul_nonneg (hlam (e.symm k).1) (sq_nonneg _), ?_, ?_⟩
    · rw [Fintype.sum_equiv e.symm _ (fun k : ↥Spos ↦ lam k.1 * (v k.1).ofLp (.inr ()) ^ 2)
        (fun _ ↦ rfl), Finset.univ_eq_attach,
        Finset.sum_attach Spos (fun k ↦ lam k * (v k).ofLp (.inr ()) ^ 2), hrr_sum]
    · rw [Fintype.sum_equiv e.symm _ (fun k : ↥Spos ↦ (lam k.1 * (v k.1).ofLp (.inr ()) ^ 2) •
        Matrix.SymmFrobenius.outerSelf
          (sumLiftVec (((v k.1).ofLp (.inr ()))⁻¹ • sumInlProj (v k.1)))) (fun _ ↦ rfl),
        hdecomp_parts, hSzl, Finset.sum_empty, add_zero, Finset.univ_eq_attach,
        Finset.sum_attach Spos (fun k ↦ (lam k * (v k).ofLp (.inr ()) ^ 2) •
          Matrix.SymmFrobenius.outerSelf
            (sumLiftVec (((v k).ofLp (.inr ()))⁻¹ • sumInlProj (v k))))]
      exact Finset.sum_congr rfl fun k hk ↦ hv_lift k hk
  · have hSzl_ne : Szl.Nonempty := Finset.nonempty_iff_ne_empty.mpr hSzl
    have hm_pos : (0 : ℝ) < Szl.card := Nat.cast_pos.mpr hSzl_ne.card_pos
    let δ : ℝ := w₀ / (Szl.card : ℝ)
    have hδ_pos : 0 < δ := div_pos hk₀_pos hm_pos
    let SposRest : Finset N := Spos.erase k₀
    let κ := ↥SposRest ⊕ (↥Szl × Bool)
    let wκ : κ → ℝ := Sum.elim (fun k ↦ lam k.1 * (v k.1).ofLp (.inr ()) ^ 2) (fun _ ↦ δ / 2)
    let ξκ : κ → EuclideanSpace ℝ ι :=
      Sum.elim (fun k ↦ ((v k.1).ofLp (.inr ()))⁻¹ • sumInlProj (v k.1))
        (fun kb ↦ x₀ + (if kb.2 then Real.sqrt (lam kb.1.1 / δ)
          else -Real.sqrt (lam kb.1.1 / δ)) • sumInlProj (v kb.1.1))
    have hwκ : ∀ k, 0 ≤ wκ k := by
      rintro (k | ⟨_, _⟩)
      · exact mul_nonneg (hlam k.1) (sq_nonneg _)
      · exact div_nonneg hδ_pos.le (by norm_num)
    have hsumκ : ∑ k, wκ k = W.toMatrix (.inr ()) (.inr ()) := by
      rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
      simp only [wκ, Sum.elim_inl, Sum.elim_inr, Fintype.sum_bool, add_halves]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
      have hcard_mul : (Szl.card : ℝ) * δ = w₀ := mul_div_cancel₀ w₀ hm_pos.ne'
      rw [hcard_mul, Finset.univ_eq_attach, Finset.sum_attach SposRest
        (fun k ↦ lam k * (v k).ofLp (.inr ()) ^ 2),
        Finset.sum_erase_add Spos (fun k ↦ lam k * (v k).ofLp (.inr ()) ^ 2) hk₀, hrr_sum]
    have hdecompκ : W = ∑ k, wκ k • Matrix.SymmFrobenius.outerSelf (sumLiftVec (ξκ k)) := by
      rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
      simp only [wκ, ξκ, Sum.elim_inl, Sum.elim_inr, Fintype.sum_bool, ↓reduceIte,
        Bool.false_eq_true]
      have hrest : (∑ k : ↥SposRest,
          (lam k.1 * (v k.1).ofLp (.inr ()) ^ 2) •
            Matrix.SymmFrobenius.outerSelf
              (sumLiftVec (((v k.1).ofLp (.inr ()))⁻¹ • sumInlProj (v k.1)))) =
          ∑ k ∈ SposRest, lam k • Matrix.SymmFrobenius.outerSelf (v k) := by
        rw [Finset.univ_eq_attach, Finset.sum_attach SposRest (fun k ↦
          (lam k * (v k).ofLp (.inr ()) ^ 2) •
            Matrix.SymmFrobenius.outerSelf
              (sumLiftVec (((v k).ofLp (.inr ()))⁻¹ • sumInlProj (v k))))]
        refine Finset.sum_congr rfl fun k hk ↦ (hv_lift k (Finset.mem_of_mem_erase hk)).symm
      have hpair : ∀ k : ↥Szl,
          (δ / 2) • Matrix.SymmFrobenius.outerSelf
              (sumLiftVec (x₀ + Real.sqrt (lam k.1 / δ) • sumInlProj (v k.1))) +
            (δ / 2) • Matrix.SymmFrobenius.outerSelf
              (sumLiftVec (x₀ + (-Real.sqrt (lam k.1 / δ)) • sumInlProj (v k.1))) =
            δ • Matrix.SymmFrobenius.outerSelf (sumLiftVec x₀) +
              lam k.1 • Matrix.SymmFrobenius.outerSelf (v k.1) := fun k ↦ by
        rw [neg_smul, ← sub_eq_add_neg,
          sumLiftVec_add_add_sumLiftVec_sub x₀ (sumInlProj (v k.1)) δ (lam k.1) hδ_pos
            (hlam k.1)]
        have hvk_inl : sumInlVec (sumInlProj (v k.1)) = v k.1 := by
          ext a
          rcases a with i | ⟨⟩
          · rfl
          · exact (Finset.mem_filter.mp k.2).2.2.symm
        rw [hvk_inl]
      have hcard_smul : Szl.card • (δ • Matrix.SymmFrobenius.outerSelf (sumLiftVec x₀)) =
          w₀ • Matrix.SymmFrobenius.outerSelf (sumLiftVec x₀) := by
        rw [← smul_assoc, nsmul_eq_mul, mul_div_cancel₀ w₀ hm_pos.ne']
      rw [hrest, Finset.sum_congr rfl fun k _ ↦ hpair k, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_coe, hcard_smul,
        ← hv_lift k₀ hk₀, Finset.univ_eq_attach,
        Finset.sum_attach Szl (fun k ↦ lam k • Matrix.SymmFrobenius.outerSelf (v k)),
        ← add_assoc, Finset.sum_erase_add Spos
          (fun k ↦ lam k • Matrix.SymmFrobenius.outerSelf (v k)) hk₀,
        ← hdecomp_parts]
    let e := Fintype.equivFin κ
    refine ⟨Fintype.card κ, wκ ∘ e.symm, ξκ ∘ e.symm, fun k ↦ hwκ (e.symm k), ?_, ?_⟩
    · rw [Fintype.sum_equiv e.symm (wκ ∘ e.symm) wκ (fun _ ↦ rfl), hsumκ]
    · rw [Fintype.sum_equiv e.symm
        (fun k ↦ (wκ ∘ e.symm) k • Matrix.SymmFrobenius.outerSelf (sumLiftVec ((ξκ ∘ e.symm) k)))
        (fun k ↦ wκ k • Matrix.SymmFrobenius.outerSelf (sumLiftVec (ξκ k))) (fun _ ↦ rfl),
        ← hdecompκ]

private lemma integrable_and_integral_finset_dirac {ι κ E : Type*} [Finite ι] [Fintype κ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (w : κ → ℝ) (hw : ∀ k, 0 ≤ w k) (ξ : κ → EuclideanSpace ℝ ι)
    (f : EuclideanSpace ℝ ι → E) (hf : StronglyMeasurable f) :
    let P : Measure (EuclideanSpace ℝ ι) := ∑ k : κ, ENNReal.ofReal (w k) • Measure.dirac (ξ k)
    Integrable f P ∧ ∫ x, f x ∂P = ∑ k : κ, w k • f (ξ k) := by
  intro P
  have hint : Integrable f P := by
    rw [integrable_finsetSum_measure]
    intro k _
    exact (integrable_dirac' hf (by simp)).smul_measure ENNReal.ofReal_ne_top
  refine ⟨hint, ?_⟩
  rw [integral_finsetSum_measure (fun k _ ↦ (integrable_dirac' hf (by simp)).smul_measure
    ENNReal.ofReal_ne_top)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hw k)]

/-- Any finitely supported conical combination of `outerSelf (sumLiftVec (ξ k))` summing to
`momentAugMatrix m S` induces a finitely supported probability measure `P ∈ meanCovAmbiguitySet m S`
whose expectation is the weighted sum `∑ k, w k * f (ξ k)`. -/
theorem exists_discrete_measure_of_atomic_decomp [Fintype ι]
    (m : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.IsSymm)
    {κ : Type*} [Fintype κ] (w : κ → ℝ) (ξ : κ → EuclideanSpace ℝ ι)
    (hw : ∀ k, 0 ≤ w k)
    (hmom : (∑ k : κ, w k • Matrix.SymmFrobenius.outerSelf (sumLiftVec (ξ k))) =
      momentAugMatrix m S) :
    ∃ P : Measure (EuclideanSpace ℝ ι),
      P ∈ meanCovAmbiguitySet m S ∧
      (∀ f : EuclideanSpace ℝ ι → ℝ, Measurable f →
        Integrable f P ∧ ∫ x, f x ∂P = ∑ k : κ, w k * f (ξ k)) := by
  classical
  let P : Measure (EuclideanSpace ℝ ι) := ∑ k : κ, ENNReal.ofReal (w k) • Measure.dirac (ξ k)
  have hsum_one : ∑ k : κ, w k = 1 := by
    have h := congrFun (congrFun (congrArg Matrix.SymmFrobenius.toMatrix hmom) (.inr ())) (.inr ())
    simp only [map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply,
      Matrix.SymmFrobenius.toMatrix_outerSelf_apply, sumLiftVec_apply_inr,
      smul_eq_mul, mul_one, toMatrix_momentAugMatrix_inr_inr] at h
    exact h
  have hprob : IsProbabilityMeasure P := by
    refine ⟨?_⟩
    have hP_univ : P Set.univ = ∑ k : κ, ENNReal.ofReal (w k) := by
      dsimp [P]
      induction (Finset.univ : Finset κ) using Finset.induction_on with
      | empty => simp
      | @insert k s hk ih =>
        rw [Finset.sum_insert hk, add_apply, smul_apply,
          Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one, ih,
          Finset.sum_insert hk]
    rw [hP_univ, ← ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ hw k), hsum_one, ENNReal.ofReal_one]
  have hLp : MemLp id 2 P := by
    let wnn : κ → ℝ≥0 := fun k ↦ ⟨w k, hw k⟩
    have hP_nn : P = ∑ k : κ, (wnn k : ℝ≥0∞) • Measure.dirac (ξ k) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [ENNReal.ofReal_eq_coe_nnreal (hw k)]
      rfl
    rw [hP_nn]
    clear hP_nn
    induction (Finset.univ : Finset κ) using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty]
      exact memLp_measure_zero
    | @insert k s hk ih =>
      rw [Finset.sum_insert hk, memLp_add_measure]
      exact ⟨(memLp_dirac (by simp)).smul_measure ENNReal.coe_ne_top, ih⟩
  have hmean_coord : ∀ i : ι, (∑ k : κ, w k * (ξ k).ofLp i) = m.ofLp i := fun i ↦ by
    have h := congrFun (congrFun (congrArg Matrix.SymmFrobenius.toMatrix hmom) (.inl i)) (.inr ())
    simp only [map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply,
      Matrix.SymmFrobenius.toMatrix_outerSelf_apply, sumLiftVec_apply_inl, sumLiftVec_apply_inr,
      smul_eq_mul, mul_one, toMatrix_momentAugMatrix_inl_inr] at h
    exact h
  have hmean : (∫ x, x ∂P) = m := by
    have hint : (∫ x : EuclideanSpace ℝ ι, x ∂P) = ∑ k : κ, w k • ξ k :=
      (integrable_and_integral_finset_dirac w hw ξ
        (fun x : EuclideanSpace ℝ ι ↦ x) stronglyMeasurable_id).2
    rw [hint]
    ext i
    simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      hmean_coord i]
  have hcov : TauCeti.covMatrix P = S := by
    ext i j
    rw [TauCeti.covMatrix_apply, covariance]
    have hi : (∫ x : EuclideanSpace ℝ ι, x.ofLp i ∂P) = m.ofLp i := by
      have hint : (∫ x : EuclideanSpace ℝ ι, x.ofLp i ∂P) = ∑ k : κ, w k • (ξ k).ofLp i :=
        (integrable_and_integral_finset_dirac w hw ξ
          (fun x : EuclideanSpace ℝ ι ↦ x.ofLp i)
          (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.stronglyMeasurable).2
      simpa only [hint, smul_eq_mul] using hmean_coord i
    have hj : (∫ x : EuclideanSpace ℝ ι, x.ofLp j ∂P) = m.ofLp j := by
      have hint : (∫ x : EuclideanSpace ℝ ι, x.ofLp j ∂P) = ∑ k : κ, w k • (ξ k).ofLp j :=
        (integrable_and_integral_finset_dirac w hw ξ
          (fun x : EuclideanSpace ℝ ι ↦ x.ofLp j)
          (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.stronglyMeasurable).2
      simpa only [hint, smul_eq_mul] using hmean_coord j
    have hprod_int :
        (∫ x : EuclideanSpace ℝ ι, (x.ofLp i - m.ofLp i) * (x.ofLp j - m.ofLp j) ∂P) =
          ∑ k : κ, w k • (((ξ k).ofLp i - m.ofLp i) * ((ξ k).ofLp j - m.ofLp j)) :=
      (integrable_and_integral_finset_dirac w hw ξ
        (fun x : EuclideanSpace ℝ ι ↦ (x.ofLp i - m.ofLp i) * (x.ofLp j - m.ofLp j))
        (by fun_prop)).2
    rw [hi, hj, hprod_int]
    have hij := congrFun (congrFun (congrArg Matrix.SymmFrobenius.toMatrix hmom) (.inl i)) (.inl j)
    simp only [map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply,
      Matrix.SymmFrobenius.toMatrix_outerSelf_apply, sumLiftVec_apply_inl,
      smul_eq_mul, toMatrix_momentAugMatrix m hS, Matrix.homogQuadMatrix_inl_inl,
      Matrix.add_apply, Matrix.vecMulVec_apply] at hij
    have hexp : ∀ k : κ, w k • (((ξ k).ofLp i - m.ofLp i) * ((ξ k).ofLp j - m.ofLp j)) =
        w k * ((ξ k).ofLp i * (ξ k).ofLp j) - m.ofLp i * (w k * (ξ k).ofLp j) -
          (w k * (ξ k).ofLp i) * m.ofLp j + w k * (m.ofLp i * m.ofLp j) := fun k ↦ by
      rw [smul_eq_mul]; ring
    calc (∑ k : κ, w k • (((ξ k).ofLp i - m.ofLp i) * ((ξ k).ofLp j - m.ofLp j)))
      _ = (∑ k : κ, w k * ((ξ k).ofLp i * (ξ k).ofLp j)) -
            m.ofLp i * (∑ k : κ, w k * (ξ k).ofLp j) -
            (∑ k : κ, w k * (ξ k).ofLp i) * m.ofLp j +
            (∑ k : κ, w k) * (m.ofLp i * m.ofLp j) := by
          simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
            ← Finset.sum_mul]
      _ = (S i j + m.ofLp i * m.ofLp j) - m.ofLp i * m.ofLp j - m.ofLp i * m.ofLp j +
            1 * (m.ofLp i * m.ofLp j) := by
          rw [hij, hmean_coord i, hmean_coord j, hsum_one]
      _ = S i j := by ring
  refine ⟨P, ⟨hprob, hLp, hmean, hcov⟩, fun f hf ↦ ?_⟩
  simpa only [smul_eq_mul] using
    integrable_and_integral_finset_dirac w hw ξ f hf.stronglyMeasurable

end SpectralAtomicLift

/-! ### Conic Slater strong duality and attainment for quadratic worst-case CVaR -/

section QuadCVaRStrongDuality

variable {ι : Type*} [Fintype ι]

private noncomputable def momentSplitCLM :
    WithLp 2 (Matrix.SymmFrobenius (ι ⊕ Unit) × Matrix.SymmFrobenius (ι ⊕ Unit)) →L[ℝ]
      WithLp 2 (Matrix.SymmFrobenius (ι ⊕ Unit) × ℝ) :=
  let L :
      WithLp 2 (Matrix.SymmFrobenius (ι ⊕ Unit) × Matrix.SymmFrobenius (ι ⊕ Unit)) →ₗ[ℝ]
        WithLp 2 (Matrix.SymmFrobenius (ι ⊕ Unit) × ℝ) :=
    { toFun z := WithLp.toLp 2 (z.fst + z.snd, z.snd.toMatrix (.inr ()) (.inr ()))
      map_add' z₁ z₂ := by
        apply (WithLp.equiv 2 _).injective
        refine Prod.ext ?_ ?_
        · simp [add_add_add_comm]
        · simp [add_add_add_comm]
      map_smul' r z := by
        apply (WithLp.equiv 2 _).injective
        refine Prod.ext ?_ ?_
        · simp [smul_add]
        · simp }
  { toLinearMap := L
    cont := L.continuous_of_finiteDimensional }

@[simp]
private lemma momentSplitCLM_apply (W₁ W₂ : Matrix.SymmFrobenius (ι ⊕ Unit)) :
    (momentSplitCLM (ι := ι)) (WithLp.toLp 2 (W₁, W₂)) =
      WithLp.toLp 2 (W₁ + W₂, W₂.toMatrix (.inr ()) (.inr ())) :=
  rfl

private lemma adjoint_momentSplitCLM
    (M : Matrix.SymmFrobenius (ι ⊕ Unit)) (γ : ℝ) :
    (momentSplitCLM (ι := ι)).adjoint (WithLp.toLp 2 (M, γ)) =
      WithLp.toLp 2 (M, M + γ • Matrix.SymmFrobenius.symmSingle (.inr ()) (.inr ())) := by
  classical
  apply ext_inner_left ℝ
  intro w
  rw [ContinuousLinearMap.adjoint_inner_right]
  have hid :
      w.snd.toMatrix (.inr ()) (.inr ()) =
        inner ℝ w.snd (Matrix.SymmFrobenius.symmSingle (.inr ()) (.inr ())) := by
    rw [Matrix.SymmFrobenius.inner_eq_sum]
    simp only [Fintype.sum_sum_type, Finset.univ_unique, PUnit.default_eq_unit,
      Finset.sum_singleton, Matrix.SymmFrobenius.toMatrix_symmSingle_apply]
    simp
  have hw : w = WithLp.toLp 2 (w.fst, w.snd) := rfl
  rw [hw, momentSplitCLM_apply]
  simp only [WithLp.prod_inner_apply, RCLike.inner_apply, conj_trivial, inner_add_left,
    inner_add_right, inner_smul_right]
  rw [hid]
  ring

/-- **Worst-case quadratic CVaR attainment and SDP strong duality (Lemma 2)**: when `S` is
positive definite, `Q` is symmetric, and `ρ ∈ Set.Ioo 0 1`, there exist a worst-case distribution
`P* ∈ meanCovAmbiguitySet m S` and an SDP-feasible pair `(β*, M*)` attaining equality
`rvExpectedShortfall P* (1 - ρ) L = β* + ρ⁻¹ * inner ℝ (momentAugMatrix m S) M*`. -/
theorem exists_worstCase_measure_and_sdp_opt (m : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ}
    (hS : S.PosDef) {Q : Matrix ι ι ℝ} (hQ : Q.IsSymm) (q : EuclideanSpace ℝ ι) (q₀ : ℝ)
    {ρ : ℝ} (hρ : ρ ∈ Set.Ioo 0 1) :
    ∃ (P : Measure (EuclideanSpace ℝ ι)) (β : ℝ) (M : Matrix.SymmFrobenius (ι ⊕ Unit)),
      P ∈ meanCovAmbiguitySet m S ∧ IsQuadCVaRSDPFeasible Q q q₀ β M ∧
      ProbabilityTheory.rvExpectedShortfall P (1 - ρ)
          (fun ξ : EuclideanSpace ℝ ι ↦ ξ.ofLp ⬝ᵥ Q *ᵥ ξ.ofLp + q.ofLp ⬝ᵥ ξ.ofLp + q₀) =
        β + ρ⁻¹ * inner ℝ (momentAugMatrix m S) M := by
  classical
  have hS_symm : S.IsSymm := Matrix.isHermitian_iff_isSymm.mp hS.isHermitian
  let N := ι ⊕ Unit
  let Kpsd := ProperCone.psdCone N
  let K := Kpsd.prodLp Kpsd
  let A := momentSplitCLM (ι := ι)
  let Ω := momentAugMatrix m S
  let b : WithLp 2 (Matrix.SymmFrobenius N × ℝ) := WithLp.toLp 2 (Ω, ρ)
  let Qlift := quadShiftMat Q q q₀ 0
  let c : WithLp 2 (Matrix.SymmFrobenius N × Matrix.SymmFrobenius N) := WithLp.toLp 2 (0, -Qlift)
  have hΩ_int : Ω ∈ interior (Kpsd : Set (Matrix.SymmFrobenius N)) :=
    posDef_momentAugMatrix m hS
  have hP_slater : K.HasPrimalSlater A b := by
    refine ⟨WithLp.toLp 2 ((1 - ρ) • Ω, ρ • Ω), ?_, ?_⟩
    · rw [ProperCone.mem_interior_prodLp_iff]
      have hsmul : ∀ {t : ℝ}, 0 < t → t • Ω ∈ interior (Kpsd : Set (Matrix.SymmFrobenius N)) :=
        fun {t} ht ↦ by
          rw [ProperCone.mem_interior_psdCone_iff, map_smul]
          exact (ProperCone.mem_interior_psdCone_iff.mp hΩ_int).smul ht
      exact ⟨hsmul (sub_pos.mpr hρ.2), hsmul hρ.1⟩
    · dsimp [A, b]
      rw [momentSplitCLM_apply]
      apply (WithLp.equiv 2 (Matrix.SymmFrobenius N × ℝ)).injective
      refine Prod.ext ?_ ?_
      · simp [← add_smul]
      · simp [Ω]
  have hK_selfDual : ProperCone.innerDual (K : Set _) = K :=
    (ProperCone.isSelfDual_prodLp_iff.mpr ⟨ProperCone.isSelfDual_psdCone N,
      ProperCone.isSelfDual_psdCone N⟩).innerDual_eq
  have hD_slater : K.HasDualSlater A c := by
    let C : ℝ := ‖Qlift‖ + 1
    have hC_pos : 0 < C := by positivity
    let idMat : Matrix.SymmFrobenius N :=
      Matrix.SymmFrobenius.ofIsSymm (1 : Matrix N N ℝ) Matrix.isSymm_one
    have hid_pos : idMat.toMatrix.PosDef := by
      simpa [idMat] using (Matrix.PosDef.one : (1 : Matrix N N ℝ).PosDef)
    refine ⟨WithLp.toLp 2 (-(C • idMat), (0 : ℝ)), ?_⟩
    rw [hK_selfDual, ProperCone.mem_interior_prodLp_iff, adjoint_momentSplitCLM, zero_smul,
      add_zero]
    have h1 : (c - WithLp.toLp 2 (-(C • idMat), -(C • idMat))).fst = C • idMat := by
      simp [c]
    have h2 : (c - WithLp.toLp 2 (-(C • idMat), -(C • idMat))).snd = C • idMat - Qlift := by
      simp [c, sub_eq_add_neg, add_comm]
    rw [h1, h2, ProperCone.mem_interior_psdCone_iff, ProperCone.mem_interior_psdCone_iff, map_smul]
    refine ⟨hid_pos.smul hC_pos, ?_⟩
    refine Matrix.PosDef.of_dotProduct_mulVec_pos (C • idMat - Qlift).isHermitian_toMatrix
      fun z hz0 ↦ ?_
    let u : EuclideanSpace ℝ N := WithLp.toLp 2 z
    have hz_eucl : u ≠ 0 := fun h0 ↦ hz0 (congrArg WithLp.ofLp h0)
    have hnorm_sq : 0 < ‖u‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hz_eucl)
    have hid_quad : star z ⬝ᵥ (C • idMat).toMatrix.mulVec z = C * ‖u‖ ^ 2 := by
      simp only [idMat, u, map_smul, Matrix.SymmFrobenius.toMatrix_ofIsSymm, Matrix.smul_mulVec,
        Matrix.one_mulVec, dotProduct_smul, star_trivial, smul_eq_mul,
        EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
      simp [dotProduct, sq]
    have hQ_quad : |star z ⬝ᵥ Qlift.toMatrix.mulVec z| ≤ ‖Qlift‖ * ‖u‖ ^ 2 := by
      have heq : star z ⬝ᵥ Qlift.toMatrix.mulVec z =
          inner ℝ (Matrix.SymmFrobenius.outerSelf u) Qlift := by
        rw [Matrix.SymmFrobenius.inner_eq_sum]
        simp only [u, Matrix.SymmFrobenius.toMatrix_outerSelf_apply,
          star_trivial, dotProduct, Matrix.mulVec, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        ring
      rw [heq]
      calc |inner ℝ (Matrix.SymmFrobenius.outerSelf u) Qlift|
        _ ≤ ‖Matrix.SymmFrobenius.outerSelf u‖ * ‖Qlift‖ := abs_real_inner_le_norm _ _
        _ = ‖Qlift‖ * ‖Matrix.SymmFrobenius.outerSelf u‖ := mul_comm _ _
        _ = ‖Qlift‖ * ‖u‖ ^ 2 := by
            congr 1
            rw [← sq_eq_sq₀ (norm_nonneg _) (sq_nonneg _),
              Matrix.SymmFrobenius.norm_sq_eq_sum_sq, EuclideanSpace.norm_sq_eq]
            simp only [Matrix.SymmFrobenius.toMatrix_outerSelf_apply, Real.norm_eq_abs, sq_abs]
            have hsq_sum : (∑ i : N, u.ofLp i ^ 2) ^ 2 =
                ∑ i : N, ∑ j : N, (u.ofLp i * u.ofLp j) ^ 2 := by
              rw [sq, Finset.sum_mul]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ ↦ by ring
            rw [hsq_sum]
    have hhigh : star z ⬝ᵥ Qlift.toMatrix.mulVec z ≤ ‖Qlift‖ * ‖u‖ ^ 2 :=
      (abs_le.mp hQ_quad).2
    have hsub_pos : 0 < star z ⬝ᵥ (C • idMat).toMatrix.mulVec z -
        star z ⬝ᵥ Qlift.toMatrix.mulVec z := by
      calc (0 : ℝ) < ‖u‖ ^ 2 := hnorm_sq
        _ = C * ‖u‖ ^ 2 - ‖Qlift‖ * ‖u‖ ^ 2 := by dsimp [C]; ring
        _ = star z ⬝ᵥ (C • idMat).toMatrix.mulVec z - ‖Qlift‖ * ‖u‖ ^ 2 := by rw [hid_quad]
        _ ≤ star z ⬝ᵥ (C • idMat).toMatrix.mulVec z -
              star z ⬝ᵥ Qlift.toMatrix.mulVec z := sub_le_sub_left hhigh _
    rw [map_sub, Matrix.sub_mulVec, dotProduct_sub]
    exact hsub_pos
  obtain ⟨_, hgap, _, xStar, yStar, hxOpt, hyOpt, _⟩ :=
    ProperCone.exists_kkt_of_hasPrimalSlater_of_hasDualSlater hP_slater hD_slater
  let W₁ := xStar.fst
  let W₂ := xStar.snd
  let Mstar := yStar.fst
  let γstar := yStar.snd
  have hxStar : xStar = WithLp.toLp 2 (W₁, W₂) := rfl
  have hyStar : yStar = WithLp.toLp 2 (Mstar, γstar) := rfl
  have hx_feas := hxOpt.1
  have hy_feas := hyOpt.1
  rw [ProperCone.mem_primalFeasible_iff, hxStar, ProperCone.mem_prodLp_iff] at hx_feas
  rcases hx_feas with ⟨⟨hW₁_psd, hW₂_psd⟩, hAx⟩
  dsimp only [WithLp.toLp_fst, WithLp.toLp_snd] at hW₁_psd hW₂_psd
  dsimp [A, b] at hAx
  rw [momentSplitCLM_apply] at hAx
  have hAx' : (W₁ + W₂, W₂.toMatrix (.inr ()) (.inr ())) = (Ω, ρ) := congrArg WithLp.ofLp hAx
  have hW_sum : W₁ + W₂ = Ω := congrArg Prod.fst hAx'
  have hW₂_rr : W₂.toMatrix (.inr ()) (.inr ()) = ρ := congrArg Prod.snd hAx'
  have hW₁_rr : W₁.toMatrix (.inr ()) (.inr ()) = 1 - ρ := by
    have h :=
      congrFun (congrFun (congrArg Matrix.SymmFrobenius.toMatrix hW_sum) (.inr ())) (.inr ())
    simp only [map_add, Matrix.add_apply, hW₂_rr, Ω] at h
    rw [toMatrix_momentAugMatrix_inr_inr] at h
    linarith
  rw [ProperCone.mem_dualFeasible_iff, hyStar, hK_selfDual, ProperCone.mem_prodLp_iff,
    adjoint_momentSplitCLM] at hy_feas
  let M : Matrix.SymmFrobenius N := -Mstar
  let β : ℝ := -γstar
  have hM_feasible : IsQuadCVaRSDPFeasible Q q q₀ β M := by
    refine ⟨?_, ?_⟩
    · have h1 := hy_feas.1
      have heq1 : (c - WithLp.toLp 2 (Mstar, Mstar +
          γstar • Matrix.SymmFrobenius.symmSingle (Sum.inr ()) (Sum.inr ()))).fst = M := by
        simp [c, M]
      rwa [heq1] at h1
    · have h2 := hy_feas.2
      have hshift_eq : quadShiftMat Q q q₀ 0 +
          γstar • Matrix.SymmFrobenius.symmSingle (Sum.inr ()) (Sum.inr ()) =
          quadShiftMat Q q q₀ β := by
        ext a b
        rcases a with i | ⟨⟩ <;> rcases b with j | ⟨⟩
        · simp [quadShiftMat_def, Matrix.SymmFrobenius.toMatrix_symmSingle_apply]
        · simp [quadShiftMat_def, Matrix.SymmFrobenius.toMatrix_symmSingle_apply]
        · simp [quadShiftMat_def, Matrix.SymmFrobenius.toMatrix_symmSingle_apply]
        · simp only [map_add, map_smul, Matrix.add_apply, Matrix.smul_apply, quadShiftMat_def,
            Matrix.SymmFrobenius.toMatrix_ofIsSymm, Matrix.homogQuadMatrix_inr_inr,
            Matrix.SymmFrobenius.toMatrix_symmSingle_apply, smul_eq_mul, β]
          simp
      have heq : (c - WithLp.toLp 2 (Mstar, Mstar +
          γstar • Matrix.SymmFrobenius.symmSingle (Sum.inr ()) (Sum.inr ()))).snd =
          M - quadShiftMat Q q q₀ β := by
        calc (c - WithLp.toLp 2 (Mstar, Mstar +
            γstar • Matrix.SymmFrobenius.symmSingle (Sum.inr ()) (Sum.inr ()))).snd
          _ = -Qlift - (Mstar +
                γstar • Matrix.SymmFrobenius.symmSingle (Sum.inr ()) (Sum.inr ())) := rfl
          _ = -Mstar - (quadShiftMat Q q q₀ 0 +
                γstar • Matrix.SymmFrobenius.symmSingle (Sum.inr ()) (Sum.inr ())) := by
              dsimp [Qlift]; abel
          _ = M - quadShiftMat Q q q₀ β := by rw [hshift_eq]
      rwa [heq] at h2
  have hval_eq : inner ℝ Qlift W₂ = ρ * (β + ρ⁻¹ * inner ℝ Ω M) := by
    have hp := (ProperCone.isPrimalOptimal_iff_primalOptVal_eq.mp hxOpt).2
    have hd := (ProperCone.isDualOptimal_iff_dualOptVal_eq.mp hyOpt).2
    rw [hxStar] at hp
    rw [hyStar] at hd
    have hreal : inner ℝ c (WithLp.toLp 2 (W₁, W₂)) =
        inner ℝ b (WithLp.toLp 2 (Mstar, γstar)) :=
      EReal.coe_eq_coe_iff.mp (hp.symm.trans (hgap.symm.trans hd))
    simp only [c, b, WithLp.prod_inner_apply, inner_zero_left, inner_neg_left,
      zero_add, RCLike.inner_apply, conj_trivial] at hreal
    have hM_neg : inner ℝ Ω Mstar = -inner ℝ Ω M := by
      rw [show Mstar = -M by simp [M], inner_neg_right]
    rw [hM_neg] at hreal
    have hρ_ne : ρ ≠ 0 := hρ.1.ne'
    field_simp [hρ_ne]
    linarith
  obtain ⟨n₁, w₁, ξ₁, hw₁, _, hW₁_decomp⟩ :=
    exists_finset_atomic_eq_of_posSemidef (ProperCone.mem_psdCone_iff.mp hW₁_psd)
      (by rw [hW₁_rr]; exact sub_pos.mpr hρ.2)
  obtain ⟨n₂, w₂, ξ₂, hw₂, hw₂_sum, hW₂_decomp⟩ :=
    exists_finset_atomic_eq_of_posSemidef (ProperCone.mem_psdCone_iff.mp hW₂_psd)
      (by rw [hW₂_rr]; exact hρ.1)
  have hmom_tot :
      (∑ k : Fin n₁ ⊕ Fin n₂, (Sum.elim w₁ w₂ k) •
          Matrix.SymmFrobenius.outerSelf (sumLiftVec (Sum.elim ξ₁ ξ₂ k))) = Ω := by
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr]
    rw [← hW₁_decomp, ← hW₂_decomp, hW_sum]
  obtain ⟨P, hP_mem, hP_int⟩ := exists_discrete_measure_of_atomic_decomp m hS_symm
    (Sum.elim w₁ w₂) (Sum.elim ξ₁ ξ₂)
    (fun k ↦ by rcases k with k | k <;> [exact hw₁ k; exact hw₂ k])
    hmom_tot
  refine ⟨P, β, M, hP_mem, hM_feasible, ?_⟩
  let L : EuclideanSpace ℝ ι → ℝ := fun ξ ↦ ξ.ofLp ⬝ᵥ Q *ᵥ ξ.ofLp + q.ofLp ⬝ᵥ ξ.ofLp + q₀
  have hL_meas : Measurable L := by fun_prop
  have hL_int : Integrable L P := (hP_int L hL_meas).1
  have hprob : IsProbabilityMeasure P := (mem_meanCovAmbiguitySet_iff.mp hP_mem).1
  refine le_antisymm (rvExpectedShortfall_quad_le_sdp hS_symm hP_mem hQ q q₀ hρ hM_feasible) ?_
  rw [← cvarShiftObj_neg_rvValueAtRisk hL_int hρ]
  let t := ProbabilityTheory.rvValueAtRisk P (1 - ρ) L
  rw [cvarShiftObj_apply]
  simp only [sub_neg_eq_add]
  have hmax_meas : Measurable (fun ξ : EuclideanSpace ℝ ι ↦ max (L ξ + -t) 0) := by fun_prop
  rw [(hP_int _ hmax_meas).2, Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr]
  have h1_nn : 0 ≤ ∑ k : Fin n₁, w₁ k * max (L (ξ₁ k) + -t) 0 :=
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (hw₁ k) (le_max_right _ _)
  have h2_ge : ∑ k : Fin n₂, w₂ k * (L (ξ₂ k) - t) ≤
      ∑ k : Fin n₂, w₂ k * max (L (ξ₂ k) + -t) 0 := by
    refine Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left ?_ (hw₂ k)
    rw [← sub_eq_add_neg]
    exact le_max_left (L (ξ₂ k) - t) 0
  have hL_lift : ∀ x : EuclideanSpace ℝ ι,
      L x = inner ℝ Qlift (Matrix.SymmFrobenius.outerSelf (sumLiftVec x)) := fun x ↦ by
    rw [inner_outerSelf_sumLiftVec]
    simpa [L, Qlift] using (sumElim_one_dotProduct_quadShiftMat_mulVec hQ q q₀ 0 x).symm
  have hsum_L : (∑ k : Fin n₂, w₂ k * L (ξ₂ k)) = inner ℝ Qlift W₂ := by
    calc (∑ k : Fin n₂, w₂ k * L (ξ₂ k))
      _ = ∑ k : Fin n₂,
            inner ℝ Qlift (w₂ k • Matrix.SymmFrobenius.outerSelf (sumLiftVec (ξ₂ k))) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [hL_lift, inner_smul_right]
      _ = inner ℝ Qlift
            (∑ k : Fin n₂, w₂ k • Matrix.SymmFrobenius.outerSelf (sumLiftVec (ξ₂ k))) :=
          (inner_sum _ _ _).symm
      _ = inner ℝ Qlift W₂ := by rw [← hW₂_decomp]
  have h2_eq : (∑ k : Fin n₂, w₂ k * (L (ξ₂ k) - t)) = inner ℝ Qlift W₂ - t * ρ := by
    calc (∑ k : Fin n₂, w₂ k * (L (ξ₂ k) - t))
      _ = (∑ k : Fin n₂, w₂ k * L (ξ₂ k)) - (∑ k : Fin n₂, w₂ k) * t := by
          simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
      _ = inner ℝ Qlift W₂ - t * ρ := by
          rw [hsum_L, hw₂_sum, hW₂_rr, mul_comm]
  have hmul_inv : ρ⁻¹ * (inner ℝ Qlift W₂ - t * ρ) =
      (β + ρ⁻¹ * inner ℝ Ω M) - t := by
    rw [hval_eq]
    have hρ_ne : ρ ≠ 0 := hρ.1.ne'
    field_simp [hρ_ne]
  have hinv_le : ρ⁻¹ * (inner ℝ Qlift W₂ - t * ρ) ≤
      ρ⁻¹ * ((∑ k : Fin n₁, w₁ k * max (L (ξ₁ k) + -t) 0) +
        ∑ k : Fin n₂, w₂ k * max (L (ξ₂ k) + -t) 0) :=
    mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hρ.1.le)
  linarith

/-- **Worst-case quadratic CVaR SDP strong duality in supremum form (Lemma 2)**: when `S` is
positive definite, `Q` is symmetric, and `ρ ∈ Set.Ioo 0 1`, the supremum of
`rvExpectedShortfall P (1 - ρ) L` over `P ∈ meanCovAmbiguitySet m S` equals the minimum of
`β + ρ⁻¹ * inner ℝ (momentAugMatrix m S) M` over SDP-feasible pairs `(β, M)`. -/
theorem sSup_rvExpectedShortfall_quad_eq_sdp (m : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ}
    (hS : S.PosDef) {Q : Matrix ι ι ℝ} (hQ : Q.IsSymm) (q : EuclideanSpace ℝ ι) (q₀ : ℝ)
    {ρ : ℝ} (hρ : ρ ∈ Set.Ioo 0 1) :
    sSup {v : ℝ | ∃ P ∈ meanCovAmbiguitySet m S,
        v = ProbabilityTheory.rvExpectedShortfall P (1 - ρ)
          (fun ξ : EuclideanSpace ℝ ι ↦ ξ.ofLp ⬝ᵥ Q *ᵥ ξ.ofLp + q.ofLp ⬝ᵥ ξ.ofLp + q₀)} =
      sInf {v : ℝ | ∃ (β : ℝ) (M : Matrix.SymmFrobenius (ι ⊕ Unit)),
        IsQuadCVaRSDPFeasible Q q q₀ β M ∧ v = β + ρ⁻¹ * inner ℝ (momentAugMatrix m S) M} := by
  have hS_symm : S.IsSymm := Matrix.isHermitian_iff_isSymm.mp hS.isHermitian
  obtain ⟨Pstar, βstar, Mstar, hPstar, hMstar, heq⟩ :=
    exists_worstCase_measure_and_sdp_opt m hS hQ q q₀ hρ
  let L : EuclideanSpace ℝ ι → ℝ := fun ξ ↦ ξ.ofLp ⬝ᵥ Q *ᵥ ξ.ofLp + q.ofLp ⬝ᵥ ξ.ofLp + q₀
  let val : ℝ := βstar + ρ⁻¹ * inner ℝ (momentAugMatrix m S) Mstar
  have hSup : IsGreatest {v : ℝ | ∃ P ∈ meanCovAmbiguitySet m S,
      v = ProbabilityTheory.rvExpectedShortfall P (1 - ρ) L} val := by
    refine ⟨⟨Pstar, hPstar, heq.symm⟩, ?_⟩
    rintro _ ⟨P, hP, rfl⟩
    exact rvExpectedShortfall_quad_le_sdp hS_symm hP hQ q q₀ hρ hMstar
  have hInf : IsLeast {v : ℝ | ∃ (β : ℝ) (M : Matrix.SymmFrobenius (ι ⊕ Unit)),
      IsQuadCVaRSDPFeasible Q q q₀ β M ∧ v = β + ρ⁻¹ * inner ℝ (momentAugMatrix m S) M} val := by
    refine ⟨⟨βstar, Mstar, hMstar, rfl⟩, ?_⟩
    rintro _ ⟨β, M, hM, rfl⟩
    dsimp [val]
    rw [← heq]
    exact rvExpectedShortfall_quad_le_sdp hS_symm hPstar hQ q q₀ hρ hM
  exact hSup.csSup_eq.trans hInf.csInf_eq.symm

end QuadCVaRStrongDuality

end PaperLib.ChanceConstrained
