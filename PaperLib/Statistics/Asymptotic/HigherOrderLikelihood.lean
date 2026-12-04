module

public import PaperLib.Statistics.Estimation.ProfileLikelihood.Basic
public import Mathlib.Data.Matrix.ColumnRowPartitioned

import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp

/-!
# Block Observed Information, Determinant-Area Invariance, and Saddlepoint Curvature

This module develops reusable algebraic and analytical primitives for higher-order likelihood
inference:

1. **Block observed information and Schur complements**: `blockObservedInfo`, determinant
   factorization `det_blockObservedInfo_eq_mul_schur`, bridge to
   `PaperLib.ProbabilityTheory.partialFisherInfo`
   (`det_blockObservedInfo_eq_mul_partialFisherInfo`), and the profile observed information identity
   (`profileObsInfo_eq_det_blockObservedInfo_div`).
2. **Exponential-family determinant-area identity and reparametrization invariance**: exact normal
   projection factorization (`det_fromCols_replicateCol_sq`, `abs_det_fromCols_replicateCol`),
   affine nuisance reparametrization invariance (`abs_det_fromCols_div_sqrt_det_invariant`), and
   Wald-type vs. determinant-ratio equivalence (`abs_dotProduct_firstRow_inv_div_norm_eq`).
3. **Andrews–Fraser–Wong curvature polynomial and canonical array expectations**:
   `afwCurvaturePoly`, exact Gaussian half-line integral vanishing
   (`integral_Iic_zero_gaussianPDFReal_mul_afwCurvaturePoly`), and exact vanishing of the
   $O(n^{-1/2})$ and $O(n^{-1})$ Gaussian expectations (`afwDeltaOne`, `afwDeltaTwo`,
   `afwLogPerturb`, `integral_afwDeltaOne_gaussianReal`,
   `integral_afwDeltaTwo_add_half_sq_gaussianReal`,
   `integral_afwDensityApprox_sub_one_isBigO`).

## Main declarations

* `PaperLib.ProbabilityTheory.blockObservedInfo`,
  `PaperLib.ProbabilityTheory.det_blockObservedInfo_eq_mul_schur`,
  `PaperLib.ProbabilityTheory.det_blockObservedInfo_eq_mul_partialFisherInfo`,
  `PaperLib.ProbabilityTheory.partialFisherInfo_eq_det_blockObservedInfo_div`,
  `PaperLib.ProbabilityTheory.profileObsInfo_eq_det_blockObservedInfo_div`.
* `PaperLib.ProbabilityTheory.det_transpose_mul_self_nonneg`,
  `PaperLib.ProbabilityTheory.det_fromCols_replicateCol_sq`,
  `PaperLib.ProbabilityTheory.abs_det_fromCols_replicateCol`,
  `PaperLib.ProbabilityTheory.det_transpose_mul_self_mul`,
  `PaperLib.ProbabilityTheory.det_fromCols_add_mulVec_mul`,
  `PaperLib.ProbabilityTheory.abs_det_fromCols_div_sqrt_det_invariant`,
  `PaperLib.ProbabilityTheory.abs_dotProduct_firstRow_inv_div_norm_eq`.
* `PaperLib.ProbabilityTheory.afwCurvaturePoly`,
  `PaperLib.ProbabilityTheory.hasDerivAt_gaussianPDFReal_mul_afwAntideriv`,
  `PaperLib.ProbabilityTheory.integral_Iic_zero_gaussianPDFReal_mul_afwCurvaturePoly`,
  `PaperLib.ProbabilityTheory.integral_gaussianPDFReal_mul_afwCurvaturePoly`,
  `PaperLib.ProbabilityTheory.afwDeltaOne`, `PaperLib.ProbabilityTheory.afwDeltaTwo`,
  `PaperLib.ProbabilityTheory.afwLogPerturb`,
  `PaperLib.ProbabilityTheory.integral_afwDeltaOne_gaussianReal`,
  `PaperLib.ProbabilityTheory.integral_afwDeltaTwo_add_half_sq_gaussianReal`,
  `PaperLib.ProbabilityTheory.integral_afwDensityApprox_sub_one_isBigO`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Real Matrix Asymptotics
open scoped Topology NNReal Matrix ProbabilityTheory RealInnerProductSpace

namespace PaperLib.ProbabilityTheory

/-! ### 1. Block Observed Information Schur Complement -/

section BlockObservedInfo

variable {ι : Type*}

/-- The **partitioned $(1 + |\iota|) \times (1 + |\iota|)$ observed information matrix**
$$J = \begin{pmatrix} j_{\psi\psi} & j_{\psi\lambda}^\top \\ j_{\psi\lambda} & j_{\lambda\lambda}
\end{pmatrix}$$
indexed on `Unit ⊕ ι`. -/
def blockObservedInfo (jΨΨ : ℝ) (jΨΛ : ι → ℝ) (jΛΛ : Matrix ι ι ℝ) :
    Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℝ :=
  Matrix.fromBlocks (Matrix.of fun _ _ ↦ jΨΨ) (Matrix.replicateRow Unit jΨΛ)
    (Matrix.replicateCol Unit jΨΛ) jΛΛ

theorem blockObservedInfo_def (jΨΨ : ℝ) (jΨΛ : ι → ℝ) (jΛΛ : Matrix ι ι ℝ) :
    blockObservedInfo jΨΨ jΨΛ jΛΛ =
      Matrix.fromBlocks (Matrix.of fun _ _ ↦ jΨΨ) (Matrix.replicateRow Unit jΨΛ)
        (Matrix.replicateCol Unit jΨΛ) jΛΛ := by
  unfold blockObservedInfo; rfl

@[simp, grind =]
theorem blockObservedInfo_inl_inl (jΨΨ : ℝ) (jΨΛ : ι → ℝ) (jΛΛ : Matrix ι ι ℝ) (u v : Unit) :
    blockObservedInfo jΨΨ jΨΛ jΛΛ (Sum.inl u) (Sum.inl v) = jΨΨ := by
  unfold blockObservedInfo; rfl

@[simp, grind =]
theorem blockObservedInfo_inl_inr (jΨΨ : ℝ) (jΨΛ : ι → ℝ) (jΛΛ : Matrix ι ι ℝ) (u : Unit)
    (i : ι) : blockObservedInfo jΨΨ jΨΛ jΛΛ (Sum.inl u) (Sum.inr i) = jΨΛ i := by
  unfold blockObservedInfo; rfl

@[simp, grind =]
theorem blockObservedInfo_inr_inl (jΨΨ : ℝ) (jΨΛ : ι → ℝ) (jΛΛ : Matrix ι ι ℝ) (i : ι)
    (u : Unit) : blockObservedInfo jΨΨ jΨΛ jΛΛ (Sum.inr i) (Sum.inl u) = jΨΛ i := by
  unfold blockObservedInfo; rfl

@[simp, grind =]
theorem blockObservedInfo_inr_inr (jΨΨ : ℝ) (jΨΛ : ι → ℝ) (jΛΛ : Matrix ι ι ℝ) (i k : ι) :
    blockObservedInfo jΨΨ jΨΛ jΛΛ (Sum.inr i) (Sum.inr k) = jΛΛ i k := by
  unfold blockObservedInfo; rfl

section SchurDet

variable [Fintype ι] [DecidableEq ι]

/-- **Schur-complement determinant factorization** for `blockObservedInfo`: when
$j_{\lambda\lambda}$ has unit determinant, $\det J = \det(j_{\lambda\lambda})(j_{\psi\psi} -
j_{\psi\lambda} \cdot j_{\lambda\lambda}^{-1} j_{\psi\lambda})$. -/
theorem det_blockObservedInfo_eq_mul_schur (jΨΨ : ℝ) (jΨΛ : ι → ℝ) {jΛΛ : Matrix ι ι ℝ}
    (hDet : IsUnit jΛΛ.det) :
    (blockObservedInfo jΨΨ jΨΛ jΛΛ).det =
      jΛΛ.det * (jΨΨ - dotProduct jΨΛ (jΛΛ⁻¹ *ᵥ jΨΛ)) := by
  let _ := Matrix.invertibleOfIsUnitDet jΛΛ hDet
  rw [blockObservedInfo_def, Matrix.det_fromBlocks₂₂]
  simp only [invOf_eq_nonsing_inv]
  rw [Matrix.det_unique (A := (Matrix.of fun _ _ ↦ jΨΨ) -
      Matrix.replicateRow Unit jΨΛ * jΛΛ⁻¹ * Matrix.replicateCol Unit jΨΛ)]
  congr 1
  simp only [default, Matrix.sub_apply, Matrix.of_apply, Matrix.mul_apply,
    Matrix.replicateRow_apply, Matrix.replicateCol_apply]
  congr 1
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun l _ ↦ mul_assoc _ _ _

private lemma inner_inv_toEuclideanLin_self_eq_dotProduct (jΛΛ : Matrix ι ι ℝ)
    (jΨΛ : EuclideanSpace ℝ ι) :
    ⟪jΨΛ, jΛΛ⁻¹.toEuclideanLin jΨΛ⟫ = dotProduct jΨΛ.ofLp (jΛΛ⁻¹ *ᵥ jΨΛ.ofLp) := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; ring

/-- **Determinant identity via `partialFisherInfo`**: $\det J = \det(j_{\lambda\lambda}) \cdot
i_{\psi\psi\cdot\lambda}$ when $\det j_{\lambda\lambda}$ is a unit. -/
theorem det_blockObservedInfo_eq_mul_partialFisherInfo (jΨΨ : ℝ) (jΨΛ : EuclideanSpace ℝ ι)
    {jΛΛ : Matrix ι ι ℝ} (hDet : IsUnit jΛΛ.det) :
    (blockObservedInfo jΨΨ jΨΛ.ofLp jΛΛ).det = jΛΛ.det * partialFisherInfo jΨΨ jΨΛ jΛΛ := by
  rw [det_blockObservedInfo_eq_mul_schur jΨΨ jΨΛ.ofLp hDet, partialFisherInfo_def,
    mahalanobisForm_def, inner_inv_toEuclideanLin_self_eq_dotProduct]

/-- **Quotient formula for partial Fisher information**: when $\det j_{\lambda\lambda} \neq 0$,
`partialFisherInfo jΨΨ jΨΛ jΛΛ = (blockObservedInfo jΨΨ jΨΛ.ofLp jΛΛ).det / jΛΛ.det`. -/
theorem partialFisherInfo_eq_det_blockObservedInfo_div (jΨΨ : ℝ) (jΨΛ : EuclideanSpace ℝ ι)
    {jΛΛ : Matrix ι ι ℝ} (hDet : jΛΛ.det ≠ 0) :
    partialFisherInfo jΨΨ jΨΛ jΛΛ = (blockObservedInfo jΨΨ jΨΛ.ofLp jΛΛ).det / jΛΛ.det := by
  rw [det_blockObservedInfo_eq_mul_partialFisherInfo jΨΨ jΨΛ (Ne.isUnit hDet),
    mul_div_cancel_left₀ _ hDet]

/-- **Profile observed information via block observed information**: along a differentiable
constrained nuisance curve $\hat{\lambda}(\psi)$ satisfying the nuisance score equation
$U_\lambda(\psi', \hat{\lambda}(\psi')) = 0$ near $\psi$, the profile observed information
`profileObsInfo l lamHat ψ` equals the Schur complement `partialFisherInfo jΨΨ jΨΛ jΛΛ` and the
determinant ratio `(blockObservedInfo jΨΨ jΨΛ.ofLp jΛΛ).det / jΛΛ.det`. -/
theorem profileObsInfo_eq_det_blockObservedInfo_div {l : ℝ → EuclideanSpace ℝ ι → ℝ}
    {lamHat : ℝ → EuclideanSpace ℝ ι} {ψ jΨΨ : ℝ} {jΨΛ : EuclideanSpace ℝ ι}
    {jΛΛ : Matrix ι ι ℝ} (hDet : jΛΛ.det ≠ 0)
    (hLam : DifferentiableAt ℝ lamHat ψ)
    (hStat : ∀ᶠ p in 𝓝 ψ, nuisanceScore l p (lamHat p) = 0)
    {LΨ : ℝ × EuclideanSpace ℝ ι →L[ℝ] ℝ}
    (hDerivΨ : HasFDerivAt (fun x : ℝ × EuclideanSpace ℝ ι ↦ interestScore l x.1 x.2)
      LΨ (ψ, lamHat ψ))
    (hLΨ_psi : LΨ (1, 0) = -jΨΨ)
    (hLΨ_lam : ∀ v : EuclideanSpace ℝ ι, LΨ (0, v) = -⟪jΨΛ, v⟫)
    {LΛ : ℝ × EuclideanSpace ℝ ι →L[ℝ] (ι → ℝ)}
    (hDerivΛ : HasFDerivAt
      (fun x : ℝ × EuclideanSpace ℝ ι ↦ fun i : ι ↦
        nuisanceScore l x.1 x.2 (EuclideanSpace.single i 1))
      LΛ (ψ, lamHat ψ))
    (hLΛ_psi : LΛ (1, 0) = -jΨΛ.ofLp)
    (hLΛ_lam : ∀ v : EuclideanSpace ℝ ι, LΛ (0, v) = -(jΛΛ *ᵥ v.ofLp)) :
    profileObsInfo l lamHat ψ = partialFisherInfo jΨΨ jΨΛ jΛΛ ∧
      profileObsInfo l lamHat ψ = (blockObservedInfo jΨΨ jΨΛ.ofLp jΛΛ).det / jΛΛ.det := by
  have hCurve : HasDerivAt (fun p ↦ (p, lamHat p)) (1, deriv lamHat ψ) ψ :=
    (hasDerivAt_id' ψ).prodMk hLam.hasDerivAt
  have hNuis_zero : (fun p ↦ fun i : ι ↦ nuisanceScore l p (lamHat p) (EuclideanSpace.single i 1))
      =ᶠ[𝓝 ψ] 0 :=
    hStat.mono fun p hp ↦ by ext i; simp [hp]
  have hNuis_deriv : HasDerivAt
      (fun p ↦ fun i : ι ↦ nuisanceScore l p (lamHat p) (EuclideanSpace.single i 1))
      (LΛ (1, deriv lamHat ψ)) ψ := by
    simpa [Function.comp_def] using hDerivΛ.comp_hasDerivAt ψ hCurve
  have hLΛ_zero : LΛ (1, deriv lamHat ψ) = 0 :=
    (hNuis_deriv.congr_of_eventuallyEq hNuis_zero.symm).deriv.symm.trans (by simp)
  have hLΛ_eq : LΛ (1, deriv lamHat ψ) = -jΨΛ.ofLp - jΛΛ *ᵥ (deriv lamHat ψ).ofLp := by
    rw [show ((1 : ℝ), deriv lamHat ψ) = (1, 0) + (0, deriv lamHat ψ) by simp, LΛ.map_add,
      hLΛ_psi, hLΛ_lam, sub_eq_add_neg]
  have hmul : jΛΛ *ᵥ (deriv lamHat ψ).ofLp = -jΨΛ.ofLp := by
    have : -jΨΛ.ofLp - jΛΛ *ᵥ (deriv lamHat ψ).ofLp = 0 := hLΛ_eq.symm.trans hLΛ_zero
    ext i
    have hi := congr_fun this i
    simp only [Pi.sub_apply, Pi.neg_apply, Pi.zero_apply] at hi
    simp only [Pi.neg_apply]; linarith
  have hdLam : (deriv lamHat ψ).ofLp = -(jΛΛ⁻¹ *ᵥ jΨΛ.ofLp) := by
    have hinv := congr_arg (jΛΛ⁻¹ *ᵥ ·) hmul
    rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (Ne.isUnit hDet), Matrix.one_mulVec,
      Matrix.mulVec_neg] at hinv
  have hProf_deriv : HasDerivAt (profileScore l lamHat) (LΨ (1, deriv lamHat ψ)) ψ := by
    rw [profileScore_def]
    simpa [Function.comp_def] using hDerivΨ.comp_hasDerivAt ψ hCurve
  have hProf_eq : LΨ (1, deriv lamHat ψ) = -partialFisherInfo jΨΨ jΨΛ jΛΛ := by
    rw [show ((1 : ℝ), deriv lamHat ψ) = (1, 0) + (0, deriv lamHat ψ) by simp, LΨ.map_add,
      hLΨ_psi, hLΨ_lam]
    have hinner : ⟪jΨΛ, deriv lamHat ψ⟫ = -dotProduct jΨΛ.ofLp (jΛΛ⁻¹ *ᵥ jΨΛ.ofLp) := by
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, hdLam, Pi.neg_apply,
        dotProduct]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
    rw [hinner, partialFisherInfo_def, mahalanobisForm_def,
      inner_inv_toEuclideanLin_self_eq_dotProduct]
    ring
  have h1 : profileObsInfo l lamHat ψ = partialFisherInfo jΨΨ jΨΛ jΛΛ := by
    rw [profileObsInfo_apply, hProf_deriv.deriv, hProf_eq, neg_neg]
  exact ⟨h1, h1.trans (partialFisherInfo_eq_det_blockObservedInfo_div jΨΨ jΨΛ hDet)⟩

end SchurDet

end BlockObservedInfo

/-! ### 2. Exponential-Family Determinant-Area Identity and Reparametrization Invariance -/

section DeterminantArea

variable {ι : Type*} [Fintype ι]

private lemma transpose_fromCols_replicateCol_mul_fromCols (u Δφ : (Unit ⊕ ι) → ℝ)
    (M : Matrix (Unit ⊕ ι) ι ℝ) :
    (Matrix.fromCols (Matrix.replicateCol Unit u) M)ᵀ *
        Matrix.fromCols (Matrix.replicateCol Unit Δφ) M =
      Matrix.fromBlocks (Matrix.of fun _ _ ↦ u ⬝ᵥ Δφ)
        (Matrix.replicateRow Unit (fun j ↦ u ⬝ᵥ (fun i ↦ M i j)))
        (Matrix.replicateCol Unit (Mᵀ *ᵥ Δφ)) (Mᵀ * M) := by
  rw [Matrix.transpose_fromCols, Matrix.fromRows_mul_fromCols]
  congr 1

/-- The Gram determinant $\det(M^\top M)$ is always nonnegative for any real matrix $M \in
\mathbb{R}^{m \times |\iota|}$. -/
theorem det_transpose_mul_self_nonneg {m : Type*} [Fintype m] [DecidableEq ι]
    (M : Matrix m ι ℝ) : 0 ≤ (Mᵀ * M).det := by
  classical
  have hB : (Mᵀ * M).PosSemidef := by
    simpa using (Matrix.PosSemidef.one (R := ℝ) (n := m)).conjTranspose_mul_mul_same M
  exact hB.det_nonneg

section SquareArea

variable [DecidableEq ι]

/-- **Exact determinant-area identity**: for any $\Delta\varphi \in \mathbb{R}^{1 + |\iota|}$,
$M \in \mathbb{R}^{(1 + |\iota|) \times |\iota|}$, and unit normal $u \in \mathbb{R}^{1 + |\iota|}$
orthogonal to all columns of $M$,
$$(\det(\Delta\varphi \mid M))^2 = (u \cdot \Delta\varphi)^2 \det(M^\top M).$$ -/
theorem det_fromCols_replicateCol_sq (Δφ : (Unit ⊕ ι) → ℝ) (M : Matrix (Unit ⊕ ι) ι ℝ)
    (u : (Unit ⊕ ι) → ℝ) (hu_norm : u ⬝ᵥ u = 1)
    (hu_orth : ∀ j : ι, u ⬝ᵥ (fun i ↦ M i j) = 0) :
    (Matrix.fromCols (Matrix.replicateCol Unit Δφ) M).det ^ 2 =
      (u ⬝ᵥ Δφ) ^ 2 * (Mᵀ * M).det := by
  let A : Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℝ := Matrix.fromCols (Matrix.replicateCol Unit Δφ) M
  let Q : Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℝ := Matrix.fromCols (Matrix.replicateCol Unit u) M
  have hQ_gram : Qᵀ * Q = Matrix.fromBlocks (1 : Matrix Unit Unit ℝ) 0
      (Matrix.replicateCol Unit (Mᵀ *ᵥ u)) (Mᵀ * M) := by
    rw [transpose_fromCols_replicateCol_mul_fromCols, hu_norm]
    have hzero : Matrix.replicateRow Unit (fun j ↦ u ⬝ᵥ fun i ↦ M i j) = 0 := by
      ext _ j; simp [hu_orth j]
    rw [hzero]
    congr 1
  have hQ_sq : Q.det ^ 2 = (Mᵀ * M).det := by
    calc Q.det ^ 2 = Q.det * Q.det := sq _
      _ = Qᵀ.det * Q.det := by rw [Matrix.det_transpose]
      _ = (Qᵀ * Q).det := (Matrix.det_mul _ _).symm
      _ = (Matrix.fromBlocks (1 : Matrix Unit Unit ℝ) 0
          (Matrix.replicateCol Unit (Mᵀ *ᵥ u)) (Mᵀ * M)).det := by rw [hQ_gram]
      _ = (1 : Matrix Unit Unit ℝ).det * (Mᵀ * M).det := Matrix.det_fromBlocks_zero₁₂ _ _ _
      _ = (Mᵀ * M).det := by simp
  have hQA_mul : Qᵀ * A = Matrix.fromBlocks (Matrix.of fun _ _ ↦ u ⬝ᵥ Δφ) 0
      (Matrix.replicateCol Unit (Mᵀ *ᵥ Δφ)) (Mᵀ * M) := by
    rw [transpose_fromCols_replicateCol_mul_fromCols]
    have hzero : Matrix.replicateRow Unit (fun j ↦ u ⬝ᵥ fun i ↦ M i j) = 0 := by
      ext _ j; simp [hu_orth j]
    rw [hzero]
  have hQA_det : (Qᵀ * A).det = (u ⬝ᵥ Δφ) * (Mᵀ * M).det := by
    rw [hQA_mul, Matrix.det_fromBlocks_zero₁₂, Matrix.det_unique]; simp
  by_cases hG : (Mᵀ * M).det = 0
  · rw [hG, mul_zero]
    obtain ⟨v, hv_ne, hv_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hG
    have hMv_norm : (M *ᵥ v) ⬝ᵥ (M *ᵥ v) = 0 := by
      calc (M *ᵥ v) ⬝ᵥ (M *ᵥ v) = v ⬝ᵥ (Mᵀ *ᵥ (M *ᵥ v)) :=
            (Matrix.dotProduct_transpose_mulVec M v (M *ᵥ v)).symm
        _ = v ⬝ᵥ ((Mᵀ * M) *ᵥ v) := by rw [Matrix.mulVec_mulVec]
        _ = v ⬝ᵥ 0 := by rw [hv_ker]
        _ = 0 := dotProduct_zero _
    have hMv : M *ᵥ v = 0 := by
      ext i
      have hsum : ∑ k : Unit ⊕ ι, (M *ᵥ v) k ^ 2 = 0 := by
        simpa [dotProduct, sq] using hMv_norm
      exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
        sq_nonneg ((M *ᵥ v) k)).mp hsum i (Finset.mem_univ i))
    let w : Unit ⊕ ι → ℝ := Sum.elim 0 v
    have hw_ne : w ≠ 0 := fun h0 ↦ hv_ne (by ext i; exact congr_fun h0 (Sum.inr i))
    have hAw : A *ᵥ w = 0 := by
      rw [Matrix.fromCols_mulVec_sumElim, hMv, add_zero]
      ext i; simp [Matrix.mulVec, dotProduct]
    have hAdet : A.det = 0 := Matrix.exists_mulVec_eq_zero_iff.mp ⟨w, hw_ne, hAw⟩
    rw [hAdet]; ring
  · have hmul : (Mᵀ * M).det * A.det ^ 2 = (Mᵀ * M).det * ((u ⬝ᵥ Δφ) ^ 2 * (Mᵀ * M).det) := by
      calc (Mᵀ * M).det * A.det ^ 2 = Q.det ^ 2 * A.det ^ 2 := by rw [hQ_sq]
        _ = (Qᵀ.det * A.det) ^ 2 := by rw [Matrix.det_transpose]; ring
        _ = ((Qᵀ * A).det) ^ 2 := by rw [← Matrix.det_mul]
        _ = ((u ⬝ᵥ Δφ) * (Mᵀ * M).det) ^ 2 := by rw [hQA_det]
        _ = (Mᵀ * M).det * ((u ⬝ᵥ Δφ) ^ 2 * (Mᵀ * M).det) := by ring
    exact mul_left_cancel₀ hG hmul

/-- **Unsigned determinant-area formula**: $|\det(\Delta\varphi \mid M)| = |u \cdot \Delta\varphi|
\sqrt{\det(M^\top M)}$ for every unit normal $u$ orthogonal to all columns of $M$. -/
theorem abs_det_fromCols_replicateCol (Δφ : (Unit ⊕ ι) → ℝ) (M : Matrix (Unit ⊕ ι) ι ℝ)
    (u : (Unit ⊕ ι) → ℝ) (hu_norm : u ⬝ᵥ u = 1)
    (hu_orth : ∀ j : ι, u ⬝ᵥ (fun i ↦ M i j) = 0) :
    |(Matrix.fromCols (Matrix.replicateCol Unit Δφ) M).det| =
      |u ⬝ᵥ Δφ| * √((Mᵀ * M).det) := by
  have hsq := det_fromCols_replicateCol_sq Δφ M u hu_norm hu_orth
  calc |(Matrix.fromCols (Matrix.replicateCol Unit Δφ) M).det|
      = √((Matrix.fromCols (Matrix.replicateCol Unit Δφ) M).det ^ 2) := (Real.sqrt_sq_eq_abs _).symm
    _ = √((u ⬝ᵥ Δφ) ^ 2 * (Mᵀ * M).det) := by rw [hsq]
    _ = √((u ⬝ᵥ Δφ) ^ 2) * √((Mᵀ * M).det) := Real.sqrt_mul (sq_nonneg _) _
    _ = |u ⬝ᵥ Δφ| * √((Mᵀ * M).det) := by rw [Real.sqrt_sq_eq_abs]

/-- **Gram determinant transformation under right multiplication**: $\det((MB)^\top (MB)) =
(\det B)^2 \det(M^\top M)$ for any $M \in \mathbb{R}^{m \times |\iota|}$ and square matrix
$B \in \mathbb{R}^{|\iota| \times |\iota|}$. -/
theorem det_transpose_mul_self_mul {m : Type*} [Fintype m] (M : Matrix m ι ℝ)
    (B : Matrix ι ι ℝ) : ((M * B)ᵀ * (M * B)).det = B.det ^ 2 * (Mᵀ * M).det := by
  rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Mᵀ M B, Matrix.det_mul,
    Matrix.det_mul, Matrix.det_transpose]
  ring

/-- **Block shear determinant identity**: adding any linear combination $Mc$ of the nuisance columns
to $\Delta\varphi$ and transforming $M \mapsto M B$ multiplies $\det(\Delta\varphi \mid M)$ by
$\det B$. -/
theorem det_fromCols_add_mulVec_mul (Δφ : (Unit ⊕ ι) → ℝ) (M : Matrix (Unit ⊕ ι) ι ℝ)
    (c : ι → ℝ) (B : Matrix ι ι ℝ) :
    (Matrix.fromCols (Matrix.replicateCol Unit (Δφ + M *ᵥ c)) (M * B)).det =
      (Matrix.fromCols (Matrix.replicateCol Unit Δφ) M).det * B.det := by
  have hfac : Matrix.fromCols (Matrix.replicateCol Unit (Δφ + M *ᵥ c)) (M * B) =
      Matrix.fromCols (Matrix.replicateCol Unit Δφ) M *
        Matrix.fromBlocks (1 : Matrix Unit Unit ℝ) 0 (Matrix.replicateCol Unit c) B := by
    rw [Matrix.fromCols_mul_fromBlocks]
    congr 1
    · ext i _
      simp only [Matrix.add_apply, Matrix.mul_one, Matrix.replicateCol_apply, Matrix.mul_apply,
        Matrix.mulVec, dotProduct, Pi.add_apply]
    · simp only [Matrix.mul_zero, zero_add]
  rw [hfac, Matrix.det_mul, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul]

/-- **Reparametrization invariance of the determinant ratio**: for every invertible nuisance
transformation $B$ ($\det B \neq 0$) and shift vector $c$,
$$\frac{|\det(\Delta\varphi + M c \mid M B)|}{\sqrt{\det((MB)^\top (MB))}} =
  \frac{|\det(\Delta\varphi \mid M)|}{\sqrt{\det(M^\top M)}}.$$ -/
theorem abs_det_fromCols_div_sqrt_det_invariant (Δφ : (Unit ⊕ ι) → ℝ) (M : Matrix (Unit ⊕ ι) ι ℝ)
    (c : ι → ℝ) {B : Matrix ι ι ℝ} (hB : B.det ≠ 0) :
    |(Matrix.fromCols (Matrix.replicateCol Unit (Δφ + M *ᵥ c)) (M * B)).det| /
        √(((M * B)ᵀ * (M * B)).det) =
      |(Matrix.fromCols (Matrix.replicateCol Unit Δφ) M).det| / √((Mᵀ * M).det) := by
  rw [det_fromCols_add_mulVec_mul, det_transpose_mul_self_mul, abs_mul,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs, mul_comm |B.det|,
    mul_div_mul_right _ _ (abs_ne_zero.mpr hB)]

/-- **Wald-type vs. determinant-ratio equivalence**: given an invertible Jacobian
$P = (\varphi_\psi \mid M) \in \mathbb{R}^{(1+|\iota|) \times (1+|\iota|)}$ with first row
$w$ of $P^{-1}$ ($w_i = P^{-1}_{\mathrm{inl}\,(), i}$), one has $w \cdot w \neq 0$,
$$((P^\top P)^{-1})_{\mathrm{inl}\,(), \mathrm{inl}\,()} = w \cdot w =
  \frac{\det(M^\top M)}{(\det P)^2},$$
and for every $\Delta\varphi \in \mathbb{R}^{1 + |\iota|}$,
$$\frac{|w \cdot \Delta\varphi|}{\sqrt{w \cdot w}} =
  \frac{|\det(\Delta\varphi \mid M)|}{\sqrt{\det(M^\top M)}}.$$ -/
theorem abs_dotProduct_firstRow_inv_div_norm_eq (φΨ Δφ : (Unit ⊕ ι) → ℝ)
    (M : Matrix (Unit ⊕ ι) ι ℝ)
    (hP : IsUnit (Matrix.fromCols (Matrix.replicateCol Unit φΨ) M).det) :
    let P := Matrix.fromCols (Matrix.replicateCol Unit φΨ) M
    let w : (Unit ⊕ ι) → ℝ := fun i ↦ P⁻¹ (Sum.inl ()) i
    w ⬝ᵥ w ≠ 0 ∧
      (Pᵀ * P)⁻¹ (Sum.inl ()) (Sum.inl ()) = w ⬝ᵥ w ∧
      w ⬝ᵥ w = (Mᵀ * M).det / P.det ^ 2 ∧
      |w ⬝ᵥ Δφ| / √(w ⬝ᵥ w) =
        |(Matrix.fromCols (Matrix.replicateCol Unit Δφ) M).det| / √((Mᵀ * M).det) := by
  intro P w
  have hmul_one : P⁻¹ * P = 1 := Matrix.nonsing_inv_mul P hP
  have hw_φΨ : w ⬝ᵥ φΨ = 1 := by
    have h := congr_fun (congr_fun hmul_one (Sum.inl ())) (Sum.inl ())
    simpa only [Matrix.mul_apply, w, P, Matrix.fromCols_apply_inl, Matrix.replicateCol_apply,
      Matrix.one_apply_eq, dotProduct] using h
  have hw_orth : ∀ j : ι, w ⬝ᵥ (fun i ↦ M i j) = 0 := fun j ↦ by
    have h := congr_fun (congr_fun hmul_one (Sum.inl ())) (Sum.inr j)
    simpa only [Matrix.mul_apply, w, P, Matrix.fromCols_apply_inr,
      Matrix.one_apply_ne (Sum.inl_ne_inr), dotProduct] using h
  have hw_ne : w ≠ 0 := fun h0 ↦ by
    have : w ⬝ᵥ φΨ = 0 := by rw [h0, zero_dotProduct]
    linarith [hw_φΨ]
  have hw_norm_pos : 0 < w ⬝ᵥ w := by
    simpa only [star_trivial] using Matrix.dotProduct_star_self_pos_iff.mpr hw_ne
  let nrm := √(w ⬝ᵥ w)
  have hnrm_pos : 0 < nrm := Real.sqrt_pos.mpr hw_norm_pos
  let u : (Unit ⊕ ι) → ℝ := fun i ↦ w i / nrm
  have hu_norm : u ⬝ᵥ u = 1 := by
    have hsum : u ⬝ᵥ u = (w ⬝ᵥ w) / nrm ^ 2 := by
      simp only [dotProduct, u, div_mul_div_comm, ← Finset.sum_div, sq]
    rw [hsum, Real.sq_sqrt hw_norm_pos.le, div_self hw_norm_pos.ne']
  have hu_orth : ∀ j : ι, u ⬝ᵥ (fun i ↦ M i j) = 0 := fun j ↦ by
    have : u ⬝ᵥ (fun i ↦ M i j) = (w ⬝ᵥ (fun i ↦ M i j)) / nrm := by
      simp only [dotProduct, u, div_mul_eq_mul_div, ← Finset.sum_div]
    rw [this, hw_orth j, zero_div]
  have hu_φΨ : u ⬝ᵥ φΨ = 1 / nrm := by
    have : u ⬝ᵥ φΨ = (w ⬝ᵥ φΨ) / nrm := by
      simp only [dotProduct, u, div_mul_eq_mul_div, ← Finset.sum_div]
    rw [this, hw_φΨ]
  have hP_sq : P.det ^ 2 = (Mᵀ * M).det / (w ⬝ᵥ w) := by
    have hsq := det_fromCols_replicateCol_sq φΨ M u hu_norm hu_orth
    rw [hu_φΨ, one_div, inv_pow, Real.sq_sqrt hw_norm_pos.le] at hsq
    simpa only [P, inv_mul_eq_div] using hsq
  have hG_pos : 0 < (Mᵀ * M).det := by
    have hP_pos : 0 < P.det ^ 2 := sq_pos_of_ne_zero hP.ne_zero
    rw [hP_sq] at hP_pos
    exact (div_pos_iff_of_pos_right hw_norm_pos).mp hP_pos
  have h_ww : w ⬝ᵥ w = (Mᵀ * M).det / P.det ^ 2 := by
    rw [hP_sq, div_div_eq_mul_div, mul_div_cancel_left₀ _ hG_pos.ne']
  have hPtP_entry : (Pᵀ * P)⁻¹ (Sum.inl ()) (Sum.inl ()) = w ⬝ᵥ w := by
    rw [Matrix.mul_inv_rev Pᵀ P, ← Matrix.transpose_nonsing_inv, Matrix.mul_apply]
    simp only [Matrix.transpose_apply, w, dotProduct]
  have hΔ_abs := abs_det_fromCols_replicateCol Δφ M u hu_norm hu_orth
  have hu_Δφ : u ⬝ᵥ Δφ = (w ⬝ᵥ Δφ) / nrm := by
    simp only [dotProduct, u, div_mul_eq_mul_div, ← Finset.sum_div]
  have hratio : |w ⬝ᵥ Δφ| / nrm =
      |(Matrix.fromCols (Matrix.replicateCol Unit Δφ) M).det| / √((Mᵀ * M).det) := by
    rw [hΔ_abs, mul_div_cancel_right₀ _ (Real.sqrt_pos.mpr hG_pos).ne', hu_Δφ, abs_div,
      abs_of_pos hnrm_pos]
  exact ⟨hw_norm_pos.ne', hPtP_entry, h_ww, hratio⟩

end SquareArea

end DeterminantArea

/-! ### 3. Andrews–Fraser–Wong Curvature Polynomial and Gaussian Expectation Identity -/

section AndrewsFraserWong

/-- The **Andrews–Fraser–Wong curvature polynomial**
$$Q(\mu, x) = \frac{1}{4}\bigl(x^2 \mu^2 - x^4 + 5 x^2 - 2\bigr).$$ -/
def afwCurvaturePoly (μ x : ℝ) : ℝ := (x ^ 2 * μ ^ 2 - x ^ 4 + 5 * x ^ 2 - 2) / 4

theorem afwCurvaturePoly_def :
    afwCurvaturePoly = fun μ x ↦ (x ^ 2 * μ ^ 2 - x ^ 4 + 5 * x ^ 2 - 2) / 4 := by
  ext μ x; unfold afwCurvaturePoly; rfl

theorem afwCurvaturePoly_apply (μ x : ℝ) :
    afwCurvaturePoly μ x = (x ^ 2 * μ ^ 2 - x ^ 4 + 5 * x ^ 2 - 2) / 4 := by
  unfold afwCurvaturePoly; rfl

theorem afwCurvaturePoly_zero_right (μ : ℝ) :
    afwCurvaturePoly μ 0 = -1 / 2 := by simp [afwCurvaturePoly_apply]; ring

theorem afwCurvaturePoly_neg_left (μ x : ℝ) :
    afwCurvaturePoly (-μ) x = afwCurvaturePoly μ x := by simp [afwCurvaturePoly_apply]

theorem afwCurvaturePoly_neg_right (μ x : ℝ) :
    afwCurvaturePoly μ (-x) = afwCurvaturePoly μ x := by
  simp only [afwCurvaturePoly_apply, even_two, Even.neg_pow]; ring

/-- **Exact antiderivative identity for the Andrews–Fraser–Wong curvature polynomial**:
$$\frac{d}{dx}\Bigl(\phi(x - \mu)\,(x^3 + \mu x^2 - 2x)\Bigr) =
  4\,\phi(x - \mu)\,Q(\mu, x).$$ -/
theorem hasDerivAt_gaussianPDFReal_mul_afwAntideriv (μ x : ℝ) :
    HasDerivAt (fun t ↦ gaussianPDFReal μ 1 t * (t ^ 3 + μ * t ^ 2 - 2 * t))
      (4 * gaussianPDFReal μ 1 x * afwCurvaturePoly μ x) x := by
  have hpdf : HasDerivAt (gaussianPDFReal μ 1) (-(x - μ) * gaussianPDFReal μ 1 x) x := by
    simpa using TauCeti.Probability.hasDerivAt_gaussianPDFReal μ 1 x
  have hpoly : HasDerivAt (fun t : ℝ ↦ t ^ 3 + μ * t ^ 2 - 2 * t)
      (3 * x ^ 2 + 2 * μ * x - 2) x := by
    convert ((hasDerivAt_pow 3 x).add ((hasDerivAt_pow 2 x).const_mul μ)).sub
      ((hasDerivAt_id' x).const_mul (2 : ℝ)) using 1; ring
  convert hpdf.mul hpoly using 1
  rw [afwCurvaturePoly_apply]; ring

private lemma tendsto_gaussianPDFReal_mul_poly_along {μ : ℝ} {l : Filter ℝ}
    (hl : Tendsto (fun x : ℝ ↦ (x - μ) ^ 2 / 2) l atTop) :
    Tendsto (fun x : ℝ ↦ gaussianPDFReal μ 1 x * (x ^ 3 + μ * x ^ 2 - 2 * x)) l (𝓝 0) := by
  have ht2 : Tendsto (fun x : ℝ ↦ ((x - μ) ^ 2 / 2) ^ 2 * Real.exp (-((x - μ) ^ 2 / 2)))
      l (𝓝 0) := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp hl
  have ht0 : Tendsto (fun x : ℝ ↦ Real.exp (-((x - μ) ^ 2 / 2))) l (𝓝 0) := by
    have h0 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 0
    simp only [pow_zero, one_mul] at h0
    exact h0.comp hl
  have hdom : Tendsto (fun x : ℝ ↦
      (4 * ((x - μ) ^ 2 / 2) ^ 2 + 1) * Real.exp (-((x - μ) ^ 2 / 2))) l (𝓝 0) := by
    simpa [add_mul, mul_assoc] using (ht2.const_mul 4).add ht0
  let C : ℝ := (√(2 * π))⁻¹ * (1 + 4 * |μ| + 5 * μ ^ 2 + 2 * |μ| ^ 3 + 2 * |μ| + 2)
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _) (fun x ↦ ?_)
    (by simpa using hdom.const_mul C))
  let y : ℝ := x - μ
  have h4 : 4 * (y ^ 2 / 2) ^ 2 + 1 = y ^ 4 + 1 := by ring
  have hy4 : 1 ≤ y ^ 4 + 1 := le_add_of_nonneg_left (by positivity)
  have hy4_eq : |y| ^ 4 = y ^ 4 := by
    calc |y| ^ 4 = (|y| ^ 2) ^ 2 := by ring
      _ = (y ^ 2) ^ 2 := by rw [sq_abs]
      _ = y ^ 4 := by ring
  have hy3 : |y| ^ 3 ≤ y ^ 4 + 1 := by
    rcases le_total |y| 1 with h | h
    · exact (pow_le_one₀ (abs_nonneg y) h).trans hy4
    · exact ((pow_le_pow_right₀ h (by decide)).trans_eq hy4_eq).trans
        (le_add_of_nonneg_right zero_le_one)
  have hy2 : |y| ^ 2 ≤ y ^ 4 + 1 := by
    rcases le_total |y| 1 with h | h
    · exact (pow_le_one₀ (abs_nonneg y) h).trans hy4
    · exact ((pow_le_pow_right₀ h (by decide)).trans_eq hy4_eq).trans
        (le_add_of_nonneg_right zero_le_one)
  have hy1 : |y| ≤ y ^ 4 + 1 := by
    rcases le_total |y| 1 with h | h
    · exact h.trans hy4
    · exact ((le_self_pow₀ h (by decide)).trans_eq hy4_eq).trans
        (le_add_of_nonneg_right zero_le_one)
  have hpoly : |x ^ 3 + μ * x ^ 2 - 2 * x| ≤
      (1 + 4 * |μ| + 5 * μ ^ 2 + 2 * |μ| ^ 3 + 2 * |μ| + 2) * (y ^ 4 + 1) := by
    have hx_expand : x ^ 3 + μ * x ^ 2 - 2 * x =
        y ^ 3 + 4 * μ * y ^ 2 + (5 * μ ^ 2 - 2) * y + 2 * (μ ^ 3 - μ) := by simp only [y]; ring
    have htri : |x ^ 3 + μ * x ^ 2 - 2 * x| ≤
        |y| ^ 3 + 4 * |μ| * |y| ^ 2 + (5 * μ ^ 2 + 2) * |y| + 2 * (|μ| ^ 3 + |μ|) := by
      rw [hx_expand]
      calc |y ^ 3 + 4 * μ * y ^ 2 + (5 * μ ^ 2 - 2) * y + 2 * (μ ^ 3 - μ)|
          ≤ |y ^ 3 + 4 * μ * y ^ 2 + (5 * μ ^ 2 - 2) * y| + |2 * (μ ^ 3 - μ)| := abs_add_le _ _
        _ ≤ |y ^ 3 + 4 * μ * y ^ 2| + |(5 * μ ^ 2 - 2) * y| + |2 * (μ ^ 3 - μ)| := by
            gcongr; exact abs_add_le _ _
        _ ≤ |y ^ 3| + |4 * μ * y ^ 2| + |(5 * μ ^ 2 - 2) * y| + |2 * (μ ^ 3 - μ)| := by
            gcongr; exact abs_add_le _ _
        _ ≤ |y| ^ 3 + 4 * |μ| * |y| ^ 2 + (5 * μ ^ 2 + 2) * |y| + 2 * (|μ| ^ 3 + |μ|) := by
            simp only [abs_mul, abs_pow, Nat.abs_ofNat]
            have hA : |5 * μ ^ 2 - 2| ≤ 5 * μ ^ 2 + 2 := by
              calc |5 * μ ^ 2 - 2| ≤ |5 * μ ^ 2| + |(-2 : ℝ)| := abs_add_le _ _
                _ = 5 * μ ^ 2 + 2 := by rw [abs_of_nonneg (by positivity)]; norm_num
            have hB : |μ ^ 3 - μ| ≤ |μ| ^ 3 + |μ| := by
              calc |μ ^ 3 - μ| ≤ |μ ^ 3| + |μ| := abs_sub _ _
                _ = |μ| ^ 3 + |μ| := by rw [abs_pow]
            gcongr
    have hA1 : 4 * |μ| * |y| ^ 2 ≤ 4 * |μ| * (y ^ 4 + 1) := by gcongr
    have hA2 : (5 * μ ^ 2 + 2) * |y| ≤ (5 * μ ^ 2 + 2) * (y ^ 4 + 1) := by gcongr
    have hA3 : 2 * (|μ| ^ 3 + |μ|) ≤ 2 * (|μ| ^ 3 + |μ|) * (y ^ 4 + 1) :=
      le_mul_of_one_le_right (by positivity) hy4
    linarith
  have hpdf : gaussianPDFReal μ 1 x = (√(2 * π))⁻¹ * Real.exp (-(y ^ 2 / 2)) := by
    rw [gaussianPDFReal_def]
    simp only [NNReal.coe_one, mul_one]
    congr 2
    simp only [y]; ring
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussianPDFReal_nonneg μ 1 x), hpdf, h4]
  calc (√(2 * π))⁻¹ * Real.exp (-(y ^ 2 / 2)) * |x ^ 3 + μ * x ^ 2 - 2 * x|
      ≤ (√(2 * π))⁻¹ * Real.exp (-(y ^ 2 / 2)) *
          ((1 + 4 * |μ| + 5 * μ ^ 2 + 2 * |μ| ^ 3 + 2 * |μ| + 2) * (y ^ 4 + 1)) := by
        gcongr
    _ = C * ((y ^ 4 + 1) * Real.exp (-(y ^ 2 / 2))) := by simp only [C]; ring

private lemma integrable_gaussianPDFReal_mul_pow (μ : ℝ) (k : ℕ) :
    Integrable (fun x : ℝ ↦ gaussianPDFReal μ 1 x * x ^ k) := by
  simpa [smul_eq_mul] using
    (TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul
      (μ := μ) (v := 1) one_ne_zero (g := fun x : ℝ ↦ x ^ k)).mp
      (TauCeti.integrable_pow_gaussianReal μ 1 k)

private lemma integrable_gaussianPDFReal_mul_afwCurvaturePoly (μ : ℝ) :
    Integrable (fun x : ℝ ↦ gaussianPDFReal μ 1 x * afwCurvaturePoly μ x) := by
  have heq : (fun x : ℝ ↦ gaussianPDFReal μ 1 x * afwCurvaturePoly μ x) =
      fun x : ℝ ↦ ((μ ^ 2 + 5) / 4) * (gaussianPDFReal μ 1 x * x ^ 2) -
        (1 / 4) * (gaussianPDFReal μ 1 x * x ^ 4) -
        (1 / 2) * (gaussianPDFReal μ 1 x * x ^ 0) := by
    ext x; simp only [afwCurvaturePoly_apply]; ring
  rw [heq]
  exact (((integrable_gaussianPDFReal_mul_pow μ 2).const_mul _).sub
    ((integrable_gaussianPDFReal_mul_pow μ 4).const_mul _)).sub
    ((integrable_gaussianPDFReal_mul_pow μ 0).const_mul _)

/-- **Andrews–Fraser–Wong half-line curvature integral vanishing**: for every mean $\mu \in
\mathbb{R}$,
$$\int_{-\infty}^{0} \phi(x - \mu)\,Q(\mu, x)\,dx = 0.$$ -/
theorem integral_Iic_zero_gaussianPDFReal_mul_afwCurvaturePoly (μ : ℝ) :
    ∫ x in Set.Iic (0 : ℝ), gaussianPDFReal μ 1 x * afwCurvaturePoly μ x = 0 := by
  have hsq : Tendsto (fun x : ℝ ↦ (x - μ) ^ 2 / 2) atBot atTop := by
    have h1 : Tendsto (fun x : ℝ ↦ |x - μ|) atBot atTop :=
      tendsto_abs_atBot_atTop.comp (tendsto_atBot_add_const_right _ (-μ) tendsto_id)
    have h2 : Tendsto (fun x : ℝ ↦ (x - μ) ^ 2) atBot atTop := by
      simpa [Function.comp_def, sq_abs] using (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp h1
    exact Tendsto.atTop_div_const zero_lt_two h2
  have hlim := tendsto_gaussianPDFReal_mul_poly_along (μ := μ) hsq
  have hint : IntegrableOn (fun x : ℝ ↦ 4 * gaussianPDFReal μ 1 x * afwCurvaturePoly μ x)
      (Set.Iic 0) :=
    (((integrable_gaussianPDFReal_mul_afwCurvaturePoly μ).const_mul 4).congr
      (ae_of_all _ fun x ↦ by ring)).integrableOn
  have hftc := MeasureTheory.integral_Iic_of_hasDerivAt_of_tendsto'
    (fun x _ ↦ hasDerivAt_gaussianPDFReal_mul_afwAntideriv μ x) hint hlim
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero,
    sub_self] at hftc
  have h4 : (∫ x in Set.Iic (0 : ℝ), 4 * gaussianPDFReal μ 1 x * afwCurvaturePoly μ x) =
      4 * ∫ x in Set.Iic (0 : ℝ), gaussianPDFReal μ 1 x * afwCurvaturePoly μ x := by
    rw [← MeasureTheory.integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Iic fun x _ ↦ by ring
  linarith

/-- **Full-line vanishing of the Andrews–Fraser–Wong curvature integral**:
$$\int_{-\infty}^{\infty} \phi(x - \mu)\,Q(\mu, x)\,dx = 0.$$ -/
theorem integral_gaussianPDFReal_mul_afwCurvaturePoly (μ : ℝ) :
    ∫ x : ℝ, gaussianPDFReal μ 1 x * afwCurvaturePoly μ x = 0 := by
  have hBridge : ∫ x : ℝ, gaussianPDFReal μ 1 x * afwCurvaturePoly μ x =
      ∫ x : ℝ, afwCurvaturePoly μ x ∂gaussianReal μ 1 := by
    simpa [smul_eq_mul] using
      (integral_gaussianReal_eq_integral_smul (μ := μ) (v := 1) one_ne_zero
        (f := afwCurvaturePoly μ)).symm
  rw [hBridge]
  have hMem : MemLp (fun x : ℝ ↦ x - μ) 2 (gaussianReal μ 1) :=
    (memLp_id_gaussianReal' 2 (by simp)).sub (memLp_const μ)
  have h1 : Integrable (fun x : ℝ ↦ (x - μ) ^ 2) (gaussianReal μ 1) :=
    (hMem.integrable_mul hMem).congr (ae_of_all _ fun x ↦ by simp [sq])
  have h2 : Integrable (fun x : ℝ ↦ (x - μ) ^ 4) (gaussianReal μ 1) :=
    ((TauCeti.memLp_two_eval_gaussianReal μ 1 ((Polynomial.X - Polynomial.C μ) ^ 4)).integrable
      one_le_two).congr (ae_of_all _ fun x ↦ by simp)
  have h3 : Integrable (fun x : ℝ ↦ (x - μ) ^ 3) (gaussianReal μ 1) :=
    ((TauCeti.memLp_two_eval_gaussianReal μ 1 ((Polynomial.X - Polynomial.C μ) ^ 3)).integrable
      one_le_two).congr (ae_of_all _ fun x ↦ by simp)
  have h4 : Integrable (fun x : ℝ ↦ x - μ) (gaussianReal μ 1) := hMem.integrable one_le_two
  have heq : afwCurvaturePoly μ = fun x : ℝ ↦
      (-(1 / 4 : ℝ)) * (x - μ) ^ 4 + (-μ) * (x - μ) ^ 3 +
        ((5 - 5 * μ ^ 2) / 4) * (x - μ) ^ 2 + ((5 * μ - μ ^ 3) / 2) * (x - μ) +
        ((5 * μ ^ 2 - 2) / 4) := by
    ext x; simp only [afwCurvaturePoly_apply]; ring
  rw [heq]
  have i4 := h2.const_mul (-(1 / 4 : ℝ))
  have i3 := h3.const_mul (-μ)
  have i2 := h1.const_mul ((5 - 5 * μ ^ 2) / 4)
  have i1 := h4.const_mul ((5 * μ - μ ^ 3) / 2)
  have i0 : Integrable (fun _ : ℝ ↦ ((5 * μ ^ 2 - 2) / 4)) (gaussianReal μ 1) := integrable_const _
  rw [integral_add (f := fun x ↦ (-(1 / 4 : ℝ)) * (x - μ) ^ 4 + (-μ) * (x - μ) ^ 3 +
        ((5 - 5 * μ ^ 2) / 4) * (x - μ) ^ 2 + ((5 * μ - μ ^ 3) / 2) * (x - μ))
      (g := fun _ ↦ ((5 * μ ^ 2 - 2) / 4)) (((i4.add i3).add i2).add i1) i0,
    integral_add (f := fun x ↦ (-(1 / 4 : ℝ)) * (x - μ) ^ 4 + (-μ) * (x - μ) ^ 3 +
        ((5 - 5 * μ ^ 2) / 4) * (x - μ) ^ 2)
      (g := fun x ↦ ((5 * μ - μ ^ 3) / 2) * (x - μ)) ((i4.add i3).add i2) i1,
    integral_add (f := fun x ↦ (-(1 / 4 : ℝ)) * (x - μ) ^ 4 + (-μ) * (x - μ) ^ 3)
      (g := fun x ↦ ((5 - 5 * μ ^ 2) / 4) * (x - μ) ^ 2) (i4.add i3) i2,
    integral_add (f := fun x ↦ (-(1 / 4 : ℝ)) * (x - μ) ^ 4)
      (g := fun x ↦ (-μ) * (x - μ) ^ 3) i4 i3]
  simp only [integral_const_mul, integral_const, smul_eq_mul, probReal_univ, one_mul]
  have hm2 : ∫ x : ℝ, (x - μ) ^ 2 ∂gaussianReal μ 1 = 1 := by
    simpa using TauCeti.Probability.integral_sub_pow_two_mul_gaussianReal μ 1 1
  have hm4 : ∫ x : ℝ, (x - μ) ^ 4 ∂gaussianReal μ 1 = 3 := by
    have h := TauCeti.Probability.integral_sub_pow_two_mul_gaussianReal μ 1 2
    simp only [NNReal.coe_one, one_pow, one_mul] at h
    exact h.trans (by norm_num [Nat.doubleFactorial])
  have hm1 : ∫ x : ℝ, (x - μ) ∂gaussianReal μ 1 = 0 := by
    have h := TauCeti.Probability.centralMoment_id_two_mul_add_one_gaussianReal μ 1 0
    simpa [centralMoment, integral_id_gaussianReal] using h
  have hm3 : ∫ x : ℝ, (x - μ) ^ 3 ∂gaussianReal μ 1 = 0 := by
    have h := TauCeti.Probability.centralMoment_id_two_mul_add_one_gaussianReal μ 1 1
    simpa [centralMoment, integral_id_gaussianReal] using h
  rw [hm4, hm3, hm2, hm1]; ring

/-- First-order ($O(n^{-1/2})$) canonical Andrews–Fraser–Wong log-density adjustment
$\Delta_1(\varphi, \alpha_3, y) = \frac{\alpha_3}{6}(y^3 - 3 y - \varphi^3)$. -/
def afwDeltaOne (φ α₃ y : ℝ) : ℝ := α₃ / 6 * (y ^ 3 - 3 * y - φ ^ 3)

theorem afwDeltaOne_def :
    afwDeltaOne = fun φ α₃ y ↦ α₃ / 6 * (y ^ 3 - 3 * y - φ ^ 3) := by
  ext φ α₃ y; unfold afwDeltaOne; rfl

theorem afwDeltaOne_apply (φ α₃ y : ℝ) :
    afwDeltaOne φ α₃ y = α₃ / 6 * (y ^ 3 - 3 * y - φ ^ 3) := by
  unfold afwDeltaOne; rfl

/-- Second-order ($O(n^{-1})$) canonical Andrews–Fraser–Wong log-density adjustment built from
the array coefficients $c_0 = 3\alpha_4 - 5\alpha_3^2 - 12\gamma$,
$c_2 = \alpha_4 - 2\alpha_3^2 - 5\gamma$, $c_4 = \alpha_4 - 3\alpha_3^2 - 6\gamma$. -/
def afwDeltaTwo (φ α₃ α₄ γ y : ℝ) : ℝ :=
  let c₀ := 3 * α₄ - 5 * α₃ ^ 2 - 12 * γ
  let c₂ := α₄ - 2 * α₃ ^ 2 - 5 * γ
  let c₄ := α₄ - 3 * α₃ ^ 2 - 6 * γ
  (c₀ - 6 * c₂ * y ^ 2 + c₄ * y ^ 4 + 6 * γ * φ ^ 2 * y ^ 2 - α₄ * φ ^ 4) / 24

theorem afwDeltaTwo_def :
    afwDeltaTwo = fun φ α₃ α₄ γ y ↦
      ((3 * α₄ - 5 * α₃ ^ 2 - 12 * γ) - 6 * (α₄ - 2 * α₃ ^ 2 - 5 * γ) * y ^ 2 +
        (α₄ - 3 * α₃ ^ 2 - 6 * γ) * y ^ 4 + 6 * γ * φ ^ 2 * y ^ 2 - α₄ * φ ^ 4) / 24 := by
  ext φ α₃ α₄ γ y; unfold afwDeltaTwo; rfl

theorem afwDeltaTwo_apply (φ α₃ α₄ γ y : ℝ) :
    afwDeltaTwo φ α₃ α₄ γ y =
      ((3 * α₄ - 5 * α₃ ^ 2 - 12 * γ) - 6 * (α₄ - 2 * α₃ ^ 2 - 5 * γ) * y ^ 2 +
        (α₄ - 3 * α₃ ^ 2 - 6 * γ) * y ^ 4 + 6 * γ * φ ^ 2 * y ^ 2 - α₄ * φ ^ 4) / 24 := by
  unfold afwDeltaTwo; rfl

/-- Combined canonical Andrews–Fraser–Wong log-density perturbation
$\Delta_n(\varphi, \alpha_3, \alpha_4, \gamma, y) = n^{-1/2}\Delta_1 + n^{-1}\Delta_2$. -/
def afwLogPerturb (n : ℕ) (φ α₃ α₄ γ y : ℝ) : ℝ :=
  (n : ℝ) ^ (-(1 / 2 : ℝ)) * afwDeltaOne φ α₃ y + (n : ℝ)⁻¹ * afwDeltaTwo φ α₃ α₄ γ y

theorem afwLogPerturb_def :
    afwLogPerturb = fun (n : ℕ) φ α₃ α₄ γ y ↦
      (n : ℝ) ^ (-(1 / 2 : ℝ)) * afwDeltaOne φ α₃ y + (n : ℝ)⁻¹ * afwDeltaTwo φ α₃ α₄ γ y := by
  ext n φ α₃ α₄ γ y; unfold afwLogPerturb; rfl

theorem afwLogPerturb_apply (n : ℕ) (φ α₃ α₄ γ y : ℝ) :
    afwLogPerturb n φ α₃ α₄ γ y =
      (n : ℝ) ^ (-(1 / 2 : ℝ)) * afwDeltaOne φ α₃ y + (n : ℝ)⁻¹ * afwDeltaTwo φ α₃ α₄ γ y := by
  unfold afwLogPerturb; rfl

private lemma integral_pow_gaussianReal_zero_one (k : ℕ) :
    ∫ z : ℝ, z ^ k ∂gaussianReal 0 1 =
      if Even k then (Nat.doubleFactorial (k - 1) : ℝ) else 0 := by
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have h := TauCeti.Probability.integral_sub_pow_two_mul_gaussianReal 0 1 m
    simp only [sub_zero, NNReal.coe_one, one_pow, one_mul, show Even (m + m) from ⟨m, rfl⟩,
      ↓reduceIte, show 2 * m = m + m from by omega] at h ⊢
    exact h
  · have h := TauCeti.Probability.centralMoment_id_two_mul_add_one_gaussianReal 0 1 m
    have hnot : ¬Even (2 * m + 1) := by intro ⟨r, hr⟩; omega
    simp only [centralMoment, Pi.sub_apply, Pi.pow_apply, id_eq, integral_id_gaussianReal,
      sub_zero, hnot, ↓reduceIte] at h ⊢
    exact h

private lemma integral_poly6_gaussianReal_zero_one (a₀ a₁ a₂ a₃ a₄ a₅ a₆ : ℝ) :
    ∫ z : ℝ, (a₀ + a₁ * z + a₂ * z ^ 2 + a₃ * z ^ 3 + a₄ * z ^ 4 + a₅ * z ^ 5 +
        a₆ * z ^ 6) ∂gaussianReal 0 1 =
      a₀ + a₂ + 3 * a₄ + 15 * a₆ := by
  have hint : ∀ k : ℕ, Integrable (fun z : ℝ ↦ z ^ k) (gaussianReal 0 1) :=
    TauCeti.integrable_pow_gaussianReal 0 1
  have hi (c : ℝ) (k : ℕ) : Integrable (fun z : ℝ ↦ c * z ^ k) (gaussianReal 0 1) :=
    (hint k).const_mul c
  have hpow (c : ℝ) (k : ℕ) : ∫ z : ℝ, c * z ^ k ∂gaussianReal 0 1 =
      c * ∫ z : ℝ, z ^ k ∂gaussianReal 0 1 := integral_const_mul c _
  have heq : (fun z : ℝ ↦ a₀ + a₁ * z + a₂ * z ^ 2 + a₃ * z ^ 3 + a₄ * z ^ 4 + a₅ * z ^ 5 +
      a₆ * z ^ 6) =
      fun z : ℝ ↦ a₀ * z ^ 0 + a₁ * z ^ 1 + a₂ * z ^ 2 + a₃ * z ^ 3 + a₄ * z ^ 4 +
        a₅ * z ^ 5 + a₆ * z ^ 6 := by ext z; simp
  rw [heq]
  rw [integral_add (f := fun z ↦ a₀ * z ^ 0 + a₁ * z ^ 1 + a₂ * z ^ 2 + a₃ * z ^ 3 +
        a₄ * z ^ 4 + a₅ * z ^ 5) (g := fun z ↦ a₆ * z ^ 6)
      ((((((hi a₀ 0).add (hi a₁ 1)).add (hi a₂ 2)).add (hi a₃ 3)).add (hi a₄ 4)).add (hi a₅ 5))
      (hi a₆ 6),
    integral_add (f := fun z ↦ a₀ * z ^ 0 + a₁ * z ^ 1 + a₂ * z ^ 2 + a₃ * z ^ 3 + a₄ * z ^ 4)
      (g := fun z ↦ a₅ * z ^ 5)
      (((((hi a₀ 0).add (hi a₁ 1)).add (hi a₂ 2)).add (hi a₃ 3)).add (hi a₄ 4)) (hi a₅ 5),
    integral_add (f := fun z ↦ a₀ * z ^ 0 + a₁ * z ^ 1 + a₂ * z ^ 2 + a₃ * z ^ 3)
      (g := fun z ↦ a₄ * z ^ 4)
      ((((hi a₀ 0).add (hi a₁ 1)).add (hi a₂ 2)).add (hi a₃ 3)) (hi a₄ 4),
    integral_add (f := fun z ↦ a₀ * z ^ 0 + a₁ * z ^ 1 + a₂ * z ^ 2)
      (g := fun z ↦ a₃ * z ^ 3)
      (((hi a₀ 0).add (hi a₁ 1)).add (hi a₂ 2)) (hi a₃ 3),
    integral_add (f := fun z ↦ a₀ * z ^ 0 + a₁ * z ^ 1)
      (g := fun z ↦ a₂ * z ^ 2)
      ((hi a₀ 0).add (hi a₁ 1)) (hi a₂ 2),
    integral_add (f := fun z ↦ a₀ * z ^ 0) (g := fun z ↦ a₁ * z ^ 1) (hi a₀ 0) (hi a₁ 1)]
  simp only [hpow, integral_pow_gaussianReal_zero_one, show Even 0 by decide,
    show ¬Even 1 by decide, show Even 2 by decide, show ¬Even 3 by decide,
    show Even 4 by decide, show ¬Even 5 by decide, show Even 6 by decide, ↓reduceIte]
  norm_num [Nat.doubleFactorial]
  ring

/-- **Exact vanishing of the $O(n^{-1/2})$ Andrews–Fraser–Wong Gaussian expectation**:
for every $\varphi, \alpha_3 \in \mathbb{R}$,
$$\mathbb{E}_{Z \sim \mathcal{N}(0, 1)}\bigl[\Delta_1(\varphi, \alpha_3, Z + \varphi)\bigr] = 0.$$
-/
theorem integral_afwDeltaOne_gaussianReal (φ α₃ : ℝ) :
    ∫ z : ℝ, afwDeltaOne φ α₃ (z + φ) ∂gaussianReal 0 1 = 0 := by
  have heq : (fun z : ℝ ↦ afwDeltaOne φ α₃ (z + φ)) =
      fun z : ℝ ↦ -(α₃ * φ / 2) + (α₃ / 6 * (3 * φ ^ 2 - 3)) * z +
        (α₃ / 6 * (3 * φ)) * z ^ 2 + (α₃ / 6) * z ^ 3 + 0 * z ^ 4 + 0 * z ^ 5 + 0 * z ^ 6 := by
    ext z; simp only [afwDeltaOne_apply]; ring
  rw [heq, integral_poly6_gaussianReal_zero_one]; ring

/-- **Exact vanishing of the $O(n^{-1})$ Andrews–Fraser–Wong Gaussian expectation**:
for every $\varphi, \alpha_3, \alpha_4, \gamma \in \mathbb{R}$,
$$\mathbb{E}_{Z \sim \mathcal{N}(0, 1)}\Bigl[\Delta_2(\varphi, \alpha_3, \alpha_4, \gamma,
  Z + \varphi) + \frac{1}{2}\Delta_1(\varphi, \alpha_3, Z + \varphi)^2\Bigr] = 0.$$ -/
theorem integral_afwDeltaTwo_add_half_sq_gaussianReal (φ α₃ α₄ γ : ℝ) :
    ∫ z : ℝ, (afwDeltaTwo φ α₃ α₄ γ (z + φ) + afwDeltaOne φ α₃ (z + φ) ^ 2 / 2)
      ∂gaussianReal 0 1 = 0 := by
  let c₀ := 3 * α₄ - 5 * α₃ ^ 2 - 12 * γ
  let c₂ := α₄ - 2 * α₃ ^ 2 - 5 * γ
  let c₄ := α₄ - 3 * α₃ ^ 2 - 6 * γ
  have heq : (fun z : ℝ ↦ afwDeltaTwo φ α₃ α₄ γ (z + φ) + afwDeltaOne φ α₃ (z + φ) ^ 2 / 2) =
      fun z : ℝ ↦
        ((c₀ - 6 * c₂ * φ ^ 2 + c₄ * φ ^ 4 + 6 * γ * φ ^ 4 - α₄ * φ ^ 4) / 24 +
          α₃ ^ 2 / 8 * φ ^ 2) +
        ((-12 * c₂ * φ + 4 * c₄ * φ ^ 3 + 12 * γ * φ ^ 3) / 24 +
          α₃ ^ 2 / 4 * φ * (1 - φ ^ 2)) * z +
        ((-6 * c₂ + 6 * c₄ * φ ^ 2 + 6 * γ * φ ^ 2) / 24 +
          α₃ ^ 2 / 8 * (φ ^ 4 - 4 * φ ^ 2 + 1)) * z ^ 2 +
        (4 * c₄ * φ / 24 + α₃ ^ 2 / 12 * φ * (3 * φ ^ 2 - 4)) * z ^ 3 +
        (c₄ / 24 + α₃ ^ 2 / 24 * (5 * φ ^ 2 - 2)) * z ^ 4 +
        (α₃ ^ 2 / 12 * φ) * z ^ 5 +
        (α₃ ^ 2 / 72) * z ^ 6 := by
    ext z; simp only [afwDeltaTwo_apply, afwDeltaOne_apply, c₀, c₂, c₄]; ring
  rw [heq, integral_poly6_gaussianReal_zero_one]
  simp only [c₀, c₂, c₄]; ring

private lemma memLp_two_poly4_gaussianReal_zero_one (b₀ b₁ b₂ b₃ b₄ : ℝ) :
    MemLp (fun z : ℝ ↦ b₀ + b₁ * z + b₂ * z ^ 2 + b₃ * z ^ 3 + b₄ * z ^ 4) 2
      (gaussianReal 0 1) := by
  let q : Polynomial ℝ :=
    Polynomial.C b₀ + Polynomial.C b₁ * Polynomial.X + Polynomial.C b₂ * Polynomial.X ^ 2 +
      Polynomial.C b₃ * Polynomial.X ^ 3 + Polynomial.C b₄ * Polynomial.X ^ 4
  have hq : (fun z : ℝ ↦ b₀ + b₁ * z + b₂ * z ^ 2 + b₃ * z ^ 3 + b₄ * z ^ 4) =
      fun z : ℝ ↦ q.eval z := by
    ext z; simp [q, add_assoc]
  rw [hq]
  exact TauCeti.memLp_two_eval_gaussianReal 0 1 q

private lemma rpow_neg_half_sq_eventually (n : ℕ) (hn : 1 ≤ n) :
    ((n : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 = (n : ℝ)⁻¹ := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le, ← Real.rpow_neg_one]
  congr 1; norm_num

private lemma isBigO_inv_sq_rpow_neg_three_halves :
    (fun n : ℕ ↦ ((n : ℝ)⁻¹) ^ 2) =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ (-(3 / 2 : ℝ)) := by
  rw [isBigO_iff]
  refine ⟨1, ?_⟩
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul,
    abs_of_nonneg (sq_nonneg _), abs_of_nonneg (Real.rpow_nonneg hn0.le _)]
  have h1 : ((n : ℝ)⁻¹) ^ 2 = (n : ℝ) ^ (-2 : ℝ) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_natCast, ← Real.rpow_mul hn0.le]
    congr 1; norm_num
  rw [h1]
  exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)

/-- **Order-$O(n^{-3/2})$ total-mass property of the Andrews–Fraser–Wong quadratic expansion**:
$$\mathbb{E}_{Z \sim \mathcal{N}(0, 1)}\Bigl[1 + \Delta_n + \frac{1}{2}\Delta_n^2\Bigr] - 1 =
  O(n^{-3/2}).$$ -/
theorem integral_afwDensityApprox_sub_one_isBigO (φ α₃ α₄ γ : ℝ) :
    (fun n : ℕ ↦ (∫ z : ℝ, (1 + afwLogPerturb n φ α₃ α₄ γ (z + φ) +
        afwLogPerturb n φ α₃ α₄ γ (z + φ) ^ 2 / 2) ∂gaussianReal 0 1) - 1) =O[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ (-(3 / 2 : ℝ)) := by
  let D1 : ℝ → ℝ := fun z ↦ afwDeltaOne φ α₃ (z + φ)
  let D2 : ℝ → ℝ := fun z ↦ afwDeltaTwo φ α₃ α₄ γ (z + φ)
  let c₀ := 3 * α₄ - 5 * α₃ ^ 2 - 12 * γ
  let c₂ := α₄ - 2 * α₃ ^ 2 - 5 * γ
  let c₄ := α₄ - 3 * α₃ ^ 2 - 6 * γ
  have hMemD1 : MemLp D1 2 (gaussianReal 0 1) := by
    have heq : D1 = fun z : ℝ ↦ -(α₃ * φ / 2) +
        (α₃ / 6 * (3 * φ ^ 2 - 3)) * z + (α₃ / 6 * (3 * φ)) * z ^ 2 +
        (α₃ / 6) * z ^ 3 + 0 * z ^ 4 := by
      ext z; simp only [D1, afwDeltaOne_apply]; ring
    rw [heq]; exact memLp_two_poly4_gaussianReal_zero_one _ _ _ _ _
  have hMemD2 : MemLp D2 2 (gaussianReal 0 1) := by
    have heq : D2 = fun z : ℝ ↦
        ((c₀ - 6 * c₂ * φ ^ 2 + c₄ * φ ^ 4 + 6 * γ * φ ^ 4 - α₄ * φ ^ 4) / 24) +
        ((-12 * c₂ * φ + 4 * c₄ * φ ^ 3 + 12 * γ * φ ^ 3) / 24) * z +
        ((-6 * c₂ + 6 * c₄ * φ ^ 2 + 6 * γ * φ ^ 2) / 24) * z ^ 2 +
        (4 * c₄ * φ / 24) * z ^ 3 + (c₄ / 24) * z ^ 4 := by
      ext z; simp only [D2, afwDeltaTwo_apply, c₀, c₂, c₄]; ring
    rw [heq]; exact memLp_two_poly4_gaussianReal_zero_one _ _ _ _ _
  have hInt1 : Integrable (fun _ : ℝ ↦ (1 : ℝ)) (gaussianReal 0 1) := integrable_const 1
  have hIntD1 : Integrable D1 (gaussianReal 0 1) := hMemD1.integrable one_le_two
  have hIntD2 : Integrable D2 (gaussianReal 0 1) := hMemD2.integrable one_le_two
  have hIntD1sq : Integrable (fun z ↦ D1 z ^ 2 / 2) (gaussianReal 0 1) := by
    simpa [sq] using (hMemD1.integrable_mul hMemD1).div_const 2
  have hIntD2sq : Integrable (fun z ↦ D2 z + D1 z ^ 2 / 2) (gaussianReal 0 1) :=
    hIntD2.add hIntD1sq
  have hIntD1D2 : Integrable (fun z ↦ D1 z * D2 z) (gaussianReal 0 1) :=
    hMemD1.integrable_mul hMemD2
  have hIntD2sq' : Integrable (fun z ↦ D2 z ^ 2 / 2) (gaussianReal 0 1) := by
    simpa [sq] using (hMemD2.integrable_mul hMemD2).div_const 2
  let I12 := ∫ z : ℝ, D1 z * D2 z ∂gaussianReal 0 1
  let I22 := ∫ z : ℝ, D2 z ^ 2 / 2 ∂gaussianReal 0 1
  have hterm1 : (fun n : ℕ ↦ (n : ℝ) ^ (-(3 / 2 : ℝ)) * I12) =O[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ (-(3 / 2 : ℝ)) := by
    simpa [mul_comm] using isBigO_const_mul_self I12 (fun n : ℕ ↦ (n : ℝ) ^ (-(3 / 2 : ℝ))) atTop
  have hterm2 : (fun n : ℕ ↦ ((n : ℝ)⁻¹) ^ 2 * I22) =O[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ (-(3 / 2 : ℝ)) :=
    (isBigO_inv_sq_rpow_neg_three_halves.const_mul_left I22).congr'
      (Eventually.of_forall fun n ↦ by ring) (Eventually.of_forall fun _ ↦ rfl)
  refine (hterm1.add hterm2).congr' ?_ (Eventually.of_forall fun _ ↦ rfl)
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hsq := rpow_neg_half_sq_eventually n hn
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hcube : (n : ℝ) ^ (-(1 / 2 : ℝ)) * (n : ℝ)⁻¹ = (n : ℝ) ^ (-(3 / 2 : ℝ)) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hn0]; norm_num
  have hdecomp : (fun z : ℝ ↦ 1 + afwLogPerturb n φ α₃ α₄ γ (z + φ) +
      afwLogPerturb n φ α₃ α₄ γ (z + φ) ^ 2 / 2) =
      fun z : ℝ ↦ (1 : ℝ) + (n : ℝ) ^ (-(1 / 2 : ℝ)) * D1 z +
        (n : ℝ)⁻¹ * (D2 z + D1 z ^ 2 / 2) + (n : ℝ) ^ (-(3 / 2 : ℝ)) * (D1 z * D2 z) +
        ((n : ℝ)⁻¹) ^ 2 * (D2 z ^ 2 / 2) := by
    ext z
    simp only [afwLogPerturb_apply, D1, D2]
    calc 1 + ((n : ℝ) ^ (-(1 / 2 : ℝ)) * afwDeltaOne φ α₃ (z + φ) +
          (n : ℝ)⁻¹ * afwDeltaTwo φ α₃ α₄ γ (z + φ)) +
          ((n : ℝ) ^ (-(1 / 2 : ℝ)) * afwDeltaOne φ α₃ (z + φ) +
          (n : ℝ)⁻¹ * afwDeltaTwo φ α₃ α₄ γ (z + φ)) ^ 2 / 2
        = 1 + (n : ℝ) ^ (-(1 / 2 : ℝ)) * afwDeltaOne φ α₃ (z + φ) +
          (n : ℝ)⁻¹ * afwDeltaTwo φ α₃ α₄ γ (z + φ) +
          ((n : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 * (afwDeltaOne φ α₃ (z + φ) ^ 2 / 2) +
          ((n : ℝ) ^ (-(1 / 2 : ℝ)) * (n : ℝ)⁻¹) *
            (afwDeltaOne φ α₃ (z + φ) * afwDeltaTwo φ α₃ α₄ γ (z + φ)) +
          ((n : ℝ)⁻¹) ^ 2 * (afwDeltaTwo φ α₃ α₄ γ (z + φ) ^ 2 / 2) := by ring
      _ = _ := by rw [hsq, hcube]; ring
  have i1 := hIntD1.const_mul ((n : ℝ) ^ (-(1 / 2 : ℝ)))
  have i2 := hIntD2sq.const_mul ((n : ℝ)⁻¹)
  have i3 := hIntD1D2.const_mul ((n : ℝ) ^ (-(3 / 2 : ℝ)))
  have i4 := hIntD2sq'.const_mul (((n : ℝ)⁻¹) ^ 2)
  symm
  rw [hdecomp]
  rw [integral_add (f := fun z ↦ (1 : ℝ) + (n : ℝ) ^ (-(1 / 2 : ℝ)) * D1 z +
        (n : ℝ)⁻¹ * (D2 z + D1 z ^ 2 / 2) + (n : ℝ) ^ (-(3 / 2 : ℝ)) * (D1 z * D2 z))
      (g := fun z ↦ ((n : ℝ)⁻¹) ^ 2 * (D2 z ^ 2 / 2)) (((hInt1.add i1).add i2).add i3) i4,
    integral_add (f := fun z ↦ (1 : ℝ) + (n : ℝ) ^ (-(1 / 2 : ℝ)) * D1 z +
        (n : ℝ)⁻¹ * (D2 z + D1 z ^ 2 / 2))
      (g := fun z ↦ (n : ℝ) ^ (-(3 / 2 : ℝ)) * (D1 z * D2 z)) ((hInt1.add i1).add i2) i3,
    integral_add (f := fun z ↦ (1 : ℝ) + (n : ℝ) ^ (-(1 / 2 : ℝ)) * D1 z)
      (g := fun z ↦ (n : ℝ)⁻¹ * (D2 z + D1 z ^ 2 / 2)) (hInt1.add i1) i2,
    integral_add (f := fun _ : ℝ ↦ (1 : ℝ)) (g := fun z ↦ (n : ℝ) ^ (-(1 / 2 : ℝ)) * D1 z)
      hInt1 i1]
  simp only [integral_const, smul_eq_mul, probReal_univ, one_mul, integral_const_mul]
  rw [show ∫ z : ℝ, D1 z ∂gaussianReal 0 1 = 0 from integral_afwDeltaOne_gaussianReal φ α₃,
    show ∫ z : ℝ, (D2 z + D1 z ^ 2 / 2) ∂gaussianReal 0 1 = 0 from
      integral_afwDeltaTwo_add_half_sq_gaussianReal φ α₃ α₄ γ]
  simp only [I12, I22, mul_zero, add_zero]; ring

end AndrewsFraserWong

end PaperLib.ProbabilityTheory

end
