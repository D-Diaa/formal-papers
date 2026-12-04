module

public import PaperLib.Probability.Gaussian.Product.MultivariateGamma
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Probability.Moments.MGFAnalytic
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic
import TauCeti.Analysis.Matrix.PosSemidef.Determinant

/-!
# Block-Partition Interpolation and Laplace Transform for Multivariate Gamma Laws

This module provides block-partition interpolation (`Matrix.blockInterpOn`), the global Laplace
transform (`ProbabilityTheory.HasMultivariateGammaLaw.laplace_eq`), and principal-minor
derivatives (`ProbabilityTheory.blockInterpMinorDeriv`) for multivariate gamma laws under standard
Lean axioms.

## Main declarations

- `Matrix.blockInterpOn`, `Matrix.blockInterpOn_def`, `Matrix.blockInterpOn_apply`,
  `Matrix.PosSemidef.blockInterpOn`, `Matrix.PosDef.blockInterpOn`
- `ProbabilityTheory.det_one_add_diag_pos`, `ProbabilityTheory.HasMultivariateGammaLaw.laplace_eq`
- `ProbabilityTheory.blockInterpMinorDeriv`, `ProbabilityTheory.blockInterpMinorDeriv_def`,
  `ProbabilityTheory.blockInterpMinorDeriv_apply`,
  `ProbabilityTheory.continuous_blockInterpMinorDeriv`,
  `ProbabilityTheory.blockInterpMinorDeriv_nonneg`
- `ProbabilityTheory.hasDerivAt_det_one_add_diag_blockInterpOn_rpow_neg`,
  `ProbabilityTheory.continuousOn_det_one_add_diag_blockInterpOn_rpow`,
  `ProbabilityTheory.det_one_add_diag_blockInterpOn_zero`
-/

public section

noncomputable section

open MeasureTheory PaperLib.ProbabilityTheory Set Filter
open scoped Matrix MatrixOrder Topology

/-! ### Block-Partition Interpolation -/

namespace Matrix

/-- Block-partition interpolation of a square real matrix `A` across `(I, Iᶜ)` with cross-block
scaling parameter `τ`: entries with both indices in `I` or both in `Iᶜ` are preserved, while
cross-block entries are multiplied by `τ`. -/
def blockInterpOn {ι : Type*} (A : Matrix ι ι ℝ) (I : Set ι) (τ : ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ @ite ℝ (i ∈ I ↔ j ∈ I) (Classical.propDecidable _) (A i j) (τ * A i j)

/-- Entrywise evaluation of `Matrix.blockInterpOn`. -/
@[simp, grind =]
theorem blockInterpOn_apply {ι : Type*} (A : Matrix ι ι ℝ) (I : Set ι) (τ : ℝ) (i j : ι)
    [Decidable (i ∈ I ↔ j ∈ I)] :
    A.blockInterpOn I τ i j = if (i ∈ I ↔ j ∈ I) then A i j else τ * A i j := by
  change @ite ℝ (i ∈ I ↔ j ∈ I) (Classical.propDecidable _) (A i j) (τ * A i j) = _
  split_ifs <;> rfl

/-- Definitional unfolding of `Matrix.blockInterpOn`. -/
theorem blockInterpOn_def {ι : Type*} (A : Matrix ι ι ℝ) (I : Set ι) (τ : ℝ)
    [DecidablePred (· ∈ I)] :
    A.blockInterpOn I τ =
      Matrix.of fun i j ↦ if (i ∈ I ↔ j ∈ I) then A i j else τ * A i j := by
  ext i j
  exact blockInterpOn_apply A I τ i j

private def signFlipVec {ι : Type*} (I : Set ι) (x : ι →₀ ℝ) : ι →₀ ℝ where
  support := x.support
  toFun k := (@ite ℝ (k ∈ I) (Classical.propDecidable _) 1 (-1)) * x k
  mem_support_toFun k := by
    classical
    simp only [Finsupp.mem_support_iff, ne_eq, mul_eq_zero]
    by_cases hk : k ∈ I <;> simp [hk]

private lemma signFlip_quad_eq {ι : Type*} (A : Matrix ι ι ℝ) (I : Set ι) (x : ι →₀ ℝ) :
    (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * A.blockInterpOn I (-1) i j * xj) =
      ((signFlipVec I x).sum fun i xi ↦ (signFlipVec I x).sum fun j xj ↦
        star xi * A i j * xj) := by
  classical
  simp only [Finsupp.sum, signFlipVec, Finsupp.coe_mk, star_trivial, blockInterpOn_apply]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hi : i ∈ I <;> by_cases hj : j ∈ I <;> simp [hi, hj]

private lemma posSemidef_blockInterpOn_neg_one {ι : Type*} {A : Matrix ι ι ℝ} (hA : A.PosSemidef)
    (I : Set ι) : (A.blockInterpOn I (-1)).PosSemidef := by
  classical
  refine ⟨?_, fun x ↦ by rw [signFlip_quad_eq]; exact hA.2 (signFlipVec I x)⟩
  ext i j
  have hij := congrFun (congrFun hA.isHermitian.eq i) j
  simp only [Matrix.conjTranspose_apply, star_trivial, blockInterpOn_apply] at hij ⊢
  by_cases hi : i ∈ I <;> by_cases hj : j ∈ I <;> simp [hi, hj, hij]

private lemma posDef_blockInterpOn_neg_one {ι : Type*} {A : Matrix ι ι ℝ} (hA : A.PosDef)
    (I : Set ι) : (A.blockInterpOn I (-1)).PosDef := by
  classical
  refine ⟨(posSemidef_blockInterpOn_neg_one hA.posSemidef I).1, fun x hx ↦ ?_⟩
  rw [signFlip_quad_eq]
  refine hA.2 fun h0 ↦ hx (Finsupp.ext fun k ↦ ?_)
  have hk := congrFun (congrArg DFunLike.coe h0) k
  by_cases hkI : k ∈ I <;> simpa [signFlipVec, hkI] using hk

private lemma blockInterpOn_eq_convex_comb {ι : Type*} (A : Matrix ι ι ℝ) (I : Set ι) (τ : ℝ) :
    A.blockInterpOn I τ =
      ((1 + τ) / 2) • A + ((1 - τ) / 2) • A.blockInterpOn I (-1) := by
  classical
  ext i j
  simp only [blockInterpOn_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  by_cases hi : i ∈ I <;> by_cases hj : j ∈ I <;> simp [hi, hj] <;> ring

/-- Block-partition interpolation across `(I, Iᶜ)` preserves positive semidefiniteness for every
`τ ∈ [-1, 1]`. -/
theorem PosSemidef.blockInterpOn {ι : Type*} {A : Matrix ι ι ℝ} (hA : A.PosSemidef)
    (I : Set ι) {τ : ℝ} (hτ₀ : -1 ≤ τ) (hτ₁ : τ ≤ 1) : (A.blockInterpOn I τ).PosSemidef := by
  rw [blockInterpOn_eq_convex_comb]
  exact (hA.smul (by linarith)).add ((posSemidef_blockInterpOn_neg_one hA I).smul (by linarith))

/-- Block-partition interpolation across `(I, Iᶜ)` preserves positive definiteness for every
`τ ∈ [-1, 1]`. -/
theorem PosDef.blockInterpOn {ι : Type*} {A : Matrix ι ι ℝ} (hA : A.PosDef)
    (I : Set ι) {τ : ℝ} (hτ₀ : -1 ≤ τ) (hτ₁ : τ ≤ 1) : (A.blockInterpOn I τ).PosDef := by
  rw [blockInterpOn_eq_convex_comb]
  rcases hτ₀.eq_or_lt with rfl | hlt
  · simpa [show (1 + (-1 : ℝ)) / 2 = 0 by norm_num,
      show (1 - (-1 : ℝ)) / 2 = 1 by norm_num] using posDef_blockInterpOn_neg_one hA I
  · exact (hA.smul (by linarith)).add_posSemidef
      ((posDef_blockInterpOn_neg_one hA I).posSemidef.smul (by linarith))

end Matrix

/-! ### Global Laplace Transform of Multivariate Gamma Laws -/

namespace ProbabilityTheory

/-- For any positive-semidefinite real matrix `B` and nonnegative diagonal weights `mu`,
the matrix `1 + Matrix.diagonal mu * B` has strictly positive determinant. -/
theorem det_one_add_diag_pos {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B : Matrix ι ι ℝ} (hB : B.PosSemidef) {mu : ι → ℝ} (hmu : ∀ i, 0 ≤ mu i) :
    0 < (1 + Matrix.diagonal mu * B).det := by
  let R := Matrix.diagonal fun i ↦ Real.sqrt (mu i)
  have hR_tr : Rᵀ = R := Matrix.diagonal_transpose _
  have hR_sq : R * R = Matrix.diagonal mu := by
    ext i j
    simp only [R, Matrix.diagonal_mul_diagonal]
    by_cases hij : i = j
    · subst hij; simp [Real.mul_self_sqrt (hmu i)]
    · simp [hij]
  rw [show Matrix.diagonal mu * B = R * (R * B) by rw [← Matrix.mul_assoc, hR_sq],
    Matrix.det_one_add_mul_comm]
  exact (Matrix.PosDef.one.add_posSemidef
    (by simpa [hR_tr] using hB.mul_mul_conjTranspose_same R)).det_pos

private lemma analyticOnNhd_det_one_add_smul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) : AnalyticOnNhd ℝ (fun s : ℝ ↦ (1 + s • M).det) Set.univ := by
  intro s _
  have hfun : (fun t : ℝ ↦ (1 + t • M).det) =
      ∑ σ : Equiv.Perm ι, (fun _ : ℝ ↦ ((Equiv.Perm.sign σ : ℤ) : ℝ)) *
        ∏ j : ι, ((fun _ : ℝ ↦ (1 : Matrix ι ι ℝ) (σ j) j) +
          id * fun _ : ℝ ↦ M (σ j) j) := by
    ext t
    simp only [Finset.sum_apply, Pi.mul_apply, Finset.prod_apply, Pi.add_apply, id_eq]
    rw [Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [Units.smul_def, zsmul_eq_mul]
    exact congrArg _ (Finset.prod_congr rfl fun j _ ↦ by simp)
  rw [hfun]
  exact Finset.analyticAt_sum _ fun σ _ ↦ analyticAt_const.mul
    (Finset.analyticAt_prod _ fun j _ ↦ analyticAt_const.add (analyticAt_id.mul analyticAt_const))

/-- **Global Laplace transform of a multivariate gamma law**: for any `HasMultivariateGammaLaw`
random vector `X` with shape `α ≥ 0` and positive-semidefinite matrix `A`, and any nonnegative
vector `lam : ι → ℝ`,
`∫ ω, Real.exp (- ∑ i, lam i * X i ω) ∂P = (1 + Matrix.diagonal lam * A).det ^ (-α)`. -/
theorem HasMultivariateGammaLaw.laplace_eq {ι Ω : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace Ω] {X : ι → Ω → ℝ} {α : ℝ} {A : Matrix ι ι ℝ} {P : Measure Ω}
    (hX : HasMultivariateGammaLaw X α A P) (lam : ι → ℝ) (hlam : ∀ i, 0 ≤ lam i) :
    ∫ ω, Real.exp (- ∑ i, lam i * X i ω) ∂P = (1 + Matrix.diagonal lam * A).det ^ (-α) := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  let Y : Ω → ℝ := fun ω ↦ ∑ i, lam i * X i ω
  have hY_meas : AEMeasurable Y P := by
    have hsum : Y = ∑ i : ι, fun ω ↦ lam i * X i ω := by ext ω; simp [Y]
    rw [hsum]
    exact Finset.aemeasurable_sum _ fun i _ ↦ (hX.aemeasurable i).const_mul (lam i)
  have hY_nn : ∀ᵐ ω ∂P, 0 ≤ Y ω := by
    filter_upwards [ae_all_iff.mpr hX.ae_nonneg] with ω hω
    exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hlam i) (hω i)
  obtain ⟨ε, hε, hmgf⟩ := hX.exists_mgf_eq
  let M : ℝ := ∑ i, lam i
  have hM_nn : 0 ≤ M := Finset.sum_nonneg fun i _ ↦ hlam i
  let r : ℝ := ε / (M + 1)
  have hr_pos : 0 < r := div_pos hε (by linarith)
  have hscale : ∀ t : ℝ, |t| < r → ∀ i, |t * lam i| < ε := fun t ht i ↦ by
    rw [abs_mul, abs_of_nonneg (hlam i)]
    have hle : lam i ≤ M := Finset.single_le_sum (fun j _ ↦ hlam j) (Finset.mem_univ i)
    calc
      |t| * lam i ≤ |t| * (M + 1) := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg t)
      _ < r * (M + 1) := mul_lt_mul_of_pos_right ht (by linarith)
      _ = ε := div_mul_cancel₀ ε (by linarith)
  have hsub_interior : Set.Iio r ⊆ interior (integrableExpSet Y P) := by
    refine interior_maximal (fun t ht ↦ ?_) isOpen_Iio
    rw [integrableExpSet, Set.mem_ofPred_eq]
    by_cases ht0 : t ≤ 0
    · refine Integrable.of_bound
        (Real.continuous_exp.measurable.comp_aemeasurable
          (hY_meas.const_mul t)).aestronglyMeasurable 1 ?_
      filter_upwards [hY_nn] with ω hω
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg ht0 hω)
    · push Not at ht0
      have hfun : (fun ω ↦ Real.exp (t * Y ω)) =
          fun ω ↦ Real.exp (∑ i, (t * lam i) * X i ω) := by
        ext ω; simp only [Y, Finset.mul_sum]
        exact congrArg Real.exp (Finset.sum_congr rfl fun i _ ↦ by ring)
      rw [hfun]
      exact (hmgf (fun i ↦ t * lam i) (hscale t (by rw [abs_of_pos ht0]; exact ht))).1
  let D : ℝ → ℝ := fun s ↦ (1 + s • (Matrix.diagonal lam * A)).det
  have hD_an : AnalyticOnNhd ℝ D Set.univ := analyticOnNhd_det_one_add_smul _
  have hD_cont : Continuous D := continuousOn_univ.mp hD_an.continuousOn
  obtain ⟨δ₀, hδ₀_pos, hδ₀_ball⟩ := Metric.eventually_nhds_iff.mp
    (hD_cont.continuousAt.eventually (Ioi_mem_nhds (by simp [D] : (0 : ℝ) < D 0)))
  let δ : ℝ := min (δ₀ / 2) (r / 2)
  have hδ_pos : 0 < δ := lt_min (by linarith) (by linarith)
  have hδ_lt_r : δ < r := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hD_pos_Ioi : ∀ s ∈ Set.Ioi (-δ), 0 < D s := fun s hs ↦ by
    by_cases hs0 : 0 ≤ s
    · rw [show D s = (1 + Matrix.diagonal (fun i ↦ s * lam i) * A).det by
        dsimp [D]; congr 2; ext i j; simp [Matrix.diagonal_mul, mul_assoc]]
      exact det_one_add_diag_pos hX.posSemidef fun i ↦ mul_nonneg hs0 (hlam i)
    · push Not at hs0
      refine hδ₀_ball ?_
      rw [Real.dist_eq, sub_zero, abs_of_neg hs0]
      exact lt_of_lt_of_le (by linarith [Set.mem_Ioi.mp hs])
        (le_trans (min_le_left _ _) (by linarith))
  let f : ℝ → ℝ := fun s ↦ mgf Y P (-s)
  let g : ℝ → ℝ := fun s ↦ D s ^ (-α)
  have hf_an : AnalyticOnNhd ℝ f (Set.Ioi (-δ)) := fun s hs ↦
    (analyticAt_mgf (hsub_interior (Set.mem_Iio.mpr (by linarith [Set.mem_Ioi.mp hs,
      hδ_lt_r])))).comp analyticAt_id.neg
  have hg_an : AnalyticOnNhd ℝ g (Set.Ioi (-δ)) := fun s hs ↦ by
    have hDs_pos : 0 < D s := hD_pos_Ioi s hs
    have heq : g =ᶠ[𝓝 s] fun t ↦ Real.exp (Real.log (D t) * (-α)) := by
      filter_upwards [hD_cont.continuousAt.eventually (Ioi_mem_nhds hDs_pos)] with t ht
      exact Real.rpow_def_of_pos ht (-α)
    exact ((((hD_an s trivial).log hDs_pos).mul analyticAt_const).rexp).congr heq.symm
  have hfg_ev : f =ᶠ[𝓝 (0 : ℝ)] g := by
    filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr hδ_pos) hδ_pos] with s hs
    have hs_abs : |-s| < r := by
      rw [abs_neg, abs_lt]
      exact ⟨by linarith [hs.1, hδ_lt_r], by linarith [hs.2, hδ_lt_r]⟩
    have hfun : (fun ω ↦ Real.exp (-s * Y ω)) =
        fun ω ↦ Real.exp (∑ i, (-s * lam i) * X i ω) := by
      ext ω; simp only [Y, Finset.mul_sum]
      exact congrArg Real.exp (Finset.sum_congr rfl fun i _ ↦ by ring)
    have hdet : (1 - A * Matrix.diagonal (fun i ↦ -s * lam i)).det = D s := by
      rw [show 1 - A * Matrix.diagonal (fun i ↦ -s * lam i) =
          1 + A * (s • Matrix.diagonal lam) by ext i j; simp [Matrix.mul_diagonal]; ring,
        Matrix.det_one_add_mul_comm, Matrix.smul_mul]
    dsimp [f, g, mgf]
    rw [hfun, (hmgf (fun i ↦ -s * lam i) (hscale (-s) hs_abs)).2, hdet]
  have h1 := (hf_an.eqOn_of_preconnected_of_eventuallyEq hg_an isPreconnected_Ioi
    (Set.mem_Ioi.mpr (by linarith)) hfg_ev)
    (Set.mem_Ioi.mpr (by linarith) : (1 : ℝ) ∈ Set.Ioi (-δ))
  dsimp [f, g, D, mgf, Y] at h1
  simpa only [neg_one_mul, one_smul] using h1

/-! ### Principal-Minor Monotonicity under Block-Partition Interpolation -/

private lemma det_one_add_diagonal_mul_eq_sum_minors {ι : Type*} [Fintype ι] [DecidableEq ι]
    (lam : ι → ℝ) (M : Matrix ι ι ℝ) :
    (1 + Matrix.diagonal lam * M).det =
      ∑ J : Finset ι, (∏ j ∈ J, lam j) *
        (M.submatrix (Subtype.val : J → ι) (Subtype.val : J → ι)).det := by
  let D := (Matrix.detRowAlternating : (ι → ℝ) [⋀^ι]→ₗ[ℝ] ℝ)
  have h1 : (1 + Matrix.diagonal lam * M).det =
      D ((fun i ↦ (Matrix.diagonal lam * M) i) + fun i ↦ (1 : Matrix ι ι ℝ) i) := by
    rw [add_comm]; rfl
  rw [h1, D.map_add_univ]
  refine Finset.sum_congr rfl fun J _ ↦ ?_
  have h_smul : J.piecewise (fun i ↦ (Matrix.diagonal lam * M) i)
      (fun i ↦ (1 : Matrix ι ι ℝ) i) =
      fun i ↦ (if i ∈ J then lam i else 1) •
        J.piecewise M.row (1 : Matrix ι ι ℝ).row i := by
    funext i j; simp only [Finset.piecewise, Pi.smul_apply, smul_eq_mul]; split_ifs <;> simp
  change D (J.piecewise (fun i ↦ (Matrix.diagonal lam * M) i) (fun i ↦ (1 : Matrix ι ι ℝ) i)) = _
  rw [h_smul, D.map_smul_univ]
  change (∏ i, if i ∈ J then lam i else 1) •
    (Matrix.of (J.piecewise M.row (1 : Matrix ι ι ℝ).row)).det = _
  rw [Matrix.det_piecewise_one_eq_submatrix_det M J, smul_eq_mul]
  simp [Finset.prod_ite_mem]

private def blockInterp {ι₁ ι₂ : Type*} (S : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) ℝ) (τ : ℝ) :
    Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) ℝ :=
  Matrix.fromBlocks S.toBlocks₁₁ (τ • S.toBlocks₁₂) (τ • S.toBlocks₂₁) S.toBlocks₂₂

private lemma deriv_det_blockInterp_nonpos {κ₁ κ₂ : Type*} [Fintype κ₁] [Fintype κ₂]
    [DecidableEq κ₁] [DecidableEq κ₂] {T : Matrix (κ₁ ⊕ κ₂) (κ₁ ⊕ κ₂) ℝ} (hT : T.PosDef)
    {τ : ℝ} (hτ₀ : 0 ≤ τ) (hτ₁ : τ ≤ 1) :
    ∃ d ≤ 0, HasDerivAt (fun t ↦ (blockInterp T t).det) d τ := by
  have hA_pd : T.toBlocks₁₁.PosDef := hT.submatrix Sum.inl_injective
  cases hA_pd.isUnit.nonempty_invertible
  let N : Matrix κ₂ κ₂ ℝ := T.toBlocks₂₁ * T.toBlocks₁₁⁻¹ * T.toBlocks₁₂
  have hT_herm : T.toBlocks₂₁ = T.toBlocks₁₂.conjTranspose := by
    ext j i
    simpa [Matrix.toBlocks₂₁, Matrix.toBlocks₁₂] using
      (congrFun (congrFun hT.isHermitian.eq (Sum.inr j)) (Sum.inl i)).symm
  have hN_psd : N.PosSemidef := by
    dsimp [N]; rw [hT_herm]; exact hA_pd.posSemidef.inv.conjTranspose_mul_mul_same T.toBlocks₁₂
  have hdet_eq : ∀ t : ℝ,
      (blockInterp T t).det = T.toBlocks₁₁.det * (T.toBlocks₂₂ - t ^ 2 • N).det := fun t ↦ by
    dsimp [blockInterp]; rw [Matrix.det_fromBlocks₁₁, Matrix.invOf_eq_nonsing_inv]
    congr 2; simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, sq, N, Matrix.mul_assoc]
  have hB_pd : (blockInterp T τ).PosDef := by
    have heq : blockInterp T τ = T.blockInterpOn (Set.range Sum.inl) τ := by
      classical
      ext (i | i) (j | j) <;> simp [blockInterp, Matrix.toBlocks₁₁, Matrix.toBlocks₁₂,
        Matrix.toBlocks₂₁, Matrix.toBlocks₂₂]
    rw [heq]; exact hT.blockInterpOn _ (by linarith) hτ₁
  let S₂ := T.toBlocks₂₂ - τ ^ 2 • N
  have hschur_pd : S₂.PosDef := by
    have hB_psd := hB_pd.posSemidef
    rw [show blockInterp T τ = Matrix.fromBlocks T.toBlocks₁₁ (τ • T.toBlocks₁₂)
      (τ • T.toBlocks₁₂).conjTranspose T.toBlocks₂₂ by simp [blockInterp, hT_herm]] at hB_psd
    have hsch_psd : S₂.PosSemidef := by
      have hsch := hB_psd.schur_complement₁₁ hA_pd.posSemidef.inv.isHermitian (by simp)
      rwa [show T.toBlocks₂₂ - (τ • T.toBlocks₁₂).conjTranspose * T.toBlocks₁₁⁻¹ *
        (τ • T.toBlocks₁₂) = S₂ by
        simp only [S₂, Matrix.conjTranspose_smul, star_trivial, ← hT_herm, Matrix.smul_mul,
          Matrix.mul_smul, smul_smul, sq, N, Matrix.mul_assoc]] at hsch
    refine hsch_psd.posDef_iff_det_ne_zero.mpr fun h0 ↦ ?_
    have hB_det := hB_pd.det_pos.ne'
    rw [hdet_eq τ, show (T.toBlocks₂₂ - τ ^ 2 • N).det = 0 from h0, mul_zero] at hB_det
    exact hB_det rfl
  have hS₂_unit : IsUnit S₂.det := isUnit_iff_ne_zero.mpr hschur_pd.det_pos.ne'
  have hpoly : HasDerivAt (fun t : ℝ ↦ τ ^ 2 - t ^ 2) (-(2 * τ)) τ := by
    simpa [Nat.cast_ofNat, pow_one] using (hasDerivAt_pow 2 τ).const_sub (τ ^ 2)
  have hdet2 := (((Matrix.hasDerivAt_det_one_add_smul (S₂⁻¹ * N)).comp_of_eq τ hpoly
    (by ring)).const_mul S₂.det).const_mul T.toBlocks₁₁.det
  simp only [Function.comp_def] at hdet2
  have hfun : (fun t : ℝ ↦ T.toBlocks₁₁.det *
      (S₂.det * (1 + (τ ^ 2 - t ^ 2) • (S₂⁻¹ * N)).det)) = fun t ↦ (blockInterp T t).det := by
    ext t
    rw [hdet_eq t, ← Matrix.det_mul]
    congr 2
    rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv S₂ hS₂_unit, Matrix.one_mul]
    ext j₁ j₂; simp only [S₂, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [hfun] at hdet2
  have htr_nonneg : 0 ≤ Matrix.trace (S₂⁻¹ * N) := by
    let Q := CFC.sqrt S₂⁻¹
    have hQ_tr : Qᵀ = Q := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
        (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S₂⁻¹)).isHermitian.eq
    rw [show Matrix.trace (S₂⁻¹ * N) = Matrix.trace (Q * N * Q) by
      rw [← CFC.sqrt_mul_sqrt_self S₂⁻¹ hschur_pd.posSemidef.inv.nonneg, Matrix.mul_assoc,
        Matrix.trace_mul_comm Q (Q * N), ← Matrix.mul_assoc]]
    have hQNQ : (Q * N * Q).PosSemidef := by
      simpa [hQ_tr] using hN_psd.mul_mul_conjTranspose_same Q
    exact hQNQ.trace_nonneg
  refine ⟨T.toBlocks₁₁.det * (S₂.det * (Matrix.trace (S₂⁻¹ * N) * -(2 * τ))), ?_, hdet2⟩
  have hprod : 0 ≤ T.toBlocks₁₁.det * (S₂.det * (Matrix.trace (S₂⁻¹ * N) * (2 * τ))) :=
    mul_nonneg hA_pd.det_pos.le
      (mul_nonneg hschur_pd.det_pos.le (mul_nonneg htr_nonneg (by linarith)))
  linarith

private lemma deriv_principalMinor_blockInterpOn_nonpos {ι : Type*} [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.PosDef) (I : Set ι) (J : Finset ι) {τ : ℝ}
    (hτ₀ : 0 ≤ τ) (hτ₁ : τ ≤ 1) :
    ∃ d ≤ 0, HasDerivAt
      (fun t ↦ ((A.blockInterpOn I t).submatrix (Subtype.val : J → ι) Subtype.val).det) d τ := by
  classical
  let eJ : {x : J // (x : ι) ∈ I} ⊕ {x : J // (x : ι) ∉ I} ≃ J :=
    Equiv.sumCompl fun x : J ↦ (x : ι) ∈ I
  let emb : {x : J // (x : ι) ∈ I} ⊕ {x : J // (x : ι) ∉ I} → ι := fun s ↦ (eJ s : ι)
  have hsub_eq : ∀ t : ℝ,
      ((A.blockInterpOn I t).submatrix (Subtype.val : J → ι) Subtype.val).det =
        (blockInterp (A.submatrix emb emb) t).det := fun t ↦ by
    rw [← Matrix.det_submatrix_equiv_self eJ]
    congr 1
    ext (r | r) (c | c) <;>
      simp [eJ, emb, blockInterp, Matrix.toBlocks₁₁, Matrix.toBlocks₁₂, Matrix.toBlocks₂₁,
        Matrix.toBlocks₂₂, r.2, c.2]
  simp_rw [hsub_eq]
  exact deriv_det_blockInterp_nonpos
    (hA.submatrix (Subtype.val_injective.comp eJ.injective)) hτ₀ hτ₁

private lemma contDiff_principalMinor_blockInterpOn {ι : Type*} [DecidableEq ι]
    (A : Matrix ι ι ℝ) (I : Set ι) (J : Finset ι) :
    ContDiff ℝ ⊤
      (fun t ↦ ((A.blockInterpOn I t).submatrix (Subtype.val : J → ι) Subtype.val).det) := by
  classical
  have hfun : (fun t ↦ ((A.blockInterpOn I t).submatrix (Subtype.val : J → ι) Subtype.val).det) =
      fun t ↦ ∑ σ : Equiv.Perm J, ((Equiv.Perm.sign σ : ℤ) : ℝ) *
        ∏ j : J, (A.blockInterpOn I 0 (σ j).1 j.1 +
          t * (if ((σ j).1 ∈ I ↔ j.1 ∈ I) then 0 else A (σ j).1 j.1)) := by
    ext t
    rw [Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [Units.smul_def, zsmul_eq_mul]
    refine congrArg _ (Finset.prod_congr rfl fun j _ ↦ ?_)
    simp only [Matrix.submatrix_apply, Matrix.blockInterpOn_apply]; split_ifs <;> ring
  rw [hfun]
  exact ContDiff.sum fun σ _ ↦ contDiff_const.mul
    (contDiff_prod fun j _ ↦ contDiff_const.add (contDiff_id.mul contDiff_const))

/-- Negated derivative of the `J`-principal minor of `A.blockInterpOn I s` at `t`. -/
def blockInterpMinorDeriv {ι : Type*} [DecidableEq ι] (A : Matrix ι ι ℝ) (I : Set ι)
    (J : Finset ι) (t : ℝ) : ℝ :=
  - deriv (fun s ↦ ((A.blockInterpOn I s).submatrix (Subtype.val : J → ι) Subtype.val).det) t

/-- Definitional unfolding of `ProbabilityTheory.blockInterpMinorDeriv`. -/
theorem blockInterpMinorDeriv_def {ι : Type*} [DecidableEq ι] (A : Matrix ι ι ℝ) (I : Set ι)
    (J : Finset ι) :
    blockInterpMinorDeriv A I J = fun t ↦
      - deriv (fun s ↦
        ((A.blockInterpOn I s).submatrix (Subtype.val : J → ι) Subtype.val).det) t := by rfl

/-- Evaluation of `ProbabilityTheory.blockInterpMinorDeriv`. -/
@[simp]
theorem blockInterpMinorDeriv_apply {ι : Type*} [DecidableEq ι] (A : Matrix ι ι ℝ) (I : Set ι)
    (J : Finset ι) (t : ℝ) :
    blockInterpMinorDeriv A I J t =
      - deriv (fun s ↦
        ((A.blockInterpOn I s).submatrix (Subtype.val : J → ι) Subtype.val).det) t := by rfl

/-- `ProbabilityTheory.blockInterpMinorDeriv A I J` is continuous in the interpolation parameter. -/
theorem continuous_blockInterpMinorDeriv {ι : Type*} [DecidableEq ι] (A : Matrix ι ι ℝ)
    (I : Set ι) (J : Finset ι) : Continuous (blockInterpMinorDeriv A I J) :=
  ((contDiff_principalMinor_blockInterpOn A I J).continuous_deriv (by simp)).neg

/-- For positive definite `A` and `t ∈ [0, 1]`, the negated derivative
`ProbabilityTheory.blockInterpMinorDeriv A I J t` is nonnegative. -/
theorem blockInterpMinorDeriv_nonneg {ι : Type*} [DecidableEq ι] {A : Matrix ι ι ℝ}
    (hA : A.PosDef) (I : Set ι) (J : Finset ι) {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    0 ≤ blockInterpMinorDeriv A I J t := by
  obtain ⟨d, hd, hderiv⟩ := deriv_principalMinor_blockInterpOn_nonpos hA I J ht₀ ht₁
  rw [blockInterpMinorDeriv_apply, hderiv.deriv]; linarith

/-- Derivative of `(1 + Matrix.diagonal mu * A.blockInterpOn I s).det ^ (-α)` with respect to the
block-interpolation parameter `s` at `t ∈ [0, 1]`. -/
theorem hasDerivAt_det_one_add_diag_blockInterpOn_rpow_neg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.PosDef) (I : Set ι) (α : ℝ)
    {mu : ι → ℝ} (hmu : ∀ i, 0 ≤ mu i) {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    HasDerivAt
      (fun s ↦ (1 + Matrix.diagonal mu * A.blockInterpOn I s).det ^ (-α))
      ((1 + Matrix.diagonal mu * A.blockInterpOn I t).det ^ (-(α + 1)) *
        ∑ J : Finset ι, (α * blockInterpMinorDeriv A I J t) * ∏ j ∈ J, mu j) t := by
  have hdet_deriv : HasDerivAt
      (fun s ↦ (1 + Matrix.diagonal mu * A.blockInterpOn I s).det)
      (∑ J : Finset ι, (∏ j ∈ J, mu j) *
        deriv (fun s ↦ ((A.blockInterpOn I s).submatrix (Subtype.val : J → ι)
          Subtype.val).det) t) t := by
    rw [show (fun s ↦ (1 + Matrix.diagonal mu * A.blockInterpOn I s).det) =
      fun s ↦ ∑ J : Finset ι, (∏ j ∈ J, mu j) *
        ((A.blockInterpOn I s).submatrix (Subtype.val : J → ι) Subtype.val).det from
      funext fun s ↦ det_one_add_diagonal_mul_eq_sum_minors mu (A.blockInterpOn I s)]
    exact HasDerivAt.fun_sum fun J _ ↦
      ((contDiff_principalMinor_blockInterpOn A I J).differentiable
        (by simp) t).hasDerivAt.const_mul _
  have hdet_pos := det_one_add_diag_pos (hA.posSemidef.blockInterpOn I (by linarith) ht₁) hmu
  refine (hdet_deriv.rpow_const (p := -α) (Or.inl hdet_pos.ne')).congr_deriv ?_
  rw [show -α - 1 = -(α + 1) by ring, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun J _ ↦ by simp only [blockInterpMinorDeriv_apply]; ring

/-- Continuity on `[0, 1]` of `t ↦ (1 + Matrix.diagonal mu * A.blockInterpOn I t).det ^ p` for
positive definite `A` and nonnegative weights `mu`. -/
theorem continuousOn_det_one_add_diag_blockInterpOn_rpow {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.PosDef) (I : Set ι) (p : ℝ)
    {mu : ι → ℝ} (hmu : ∀ i, 0 ≤ mu i) :
    ContinuousOn (fun t : ℝ ↦ (1 + Matrix.diagonal mu * A.blockInterpOn I t).det ^ p)
      (Set.Icc 0 1) := by
  have hcont_det :
      Continuous (fun t : ℝ ↦ (1 + Matrix.diagonal mu * A.blockInterpOn I t).det) := by
    rw [show (fun t : ℝ ↦ (1 + Matrix.diagonal mu * A.blockInterpOn I t).det) =
      fun t ↦ ∑ K : Finset ι, (∏ j ∈ K, mu j) *
        ((A.blockInterpOn I t).submatrix (Subtype.val : K → ι) Subtype.val).det from
      funext fun t ↦ det_one_add_diagonal_mul_eq_sum_minors mu (A.blockInterpOn I t)]
    exact continuous_finsetSum _ fun K _ ↦
      continuous_const.mul (contDiff_principalMinor_blockInterpOn A I K).continuous
  intro t ht
  exact hcont_det.continuousWithinAt.rpow_const
    (Or.inl (det_one_add_diag_pos
      (hA.posSemidef.blockInterpOn I (by linarith [ht.1]) ht.2) hmu).ne')

/-- At `τ = 0`, the cross-block entries of `A.blockInterpOn I 0` vanish, so
`(1 + Matrix.diagonal lam * A.blockInterpOn I 0).det` factors into the product of the determinants
associated with the restrictions of `lam` to `I` and `Iᶜ`. -/
theorem det_one_add_diag_blockInterpOn_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (I : Set ι) [DecidablePred (· ∈ I)] (lam : ι → ℝ) :
    (1 + Matrix.diagonal lam * A.blockInterpOn I 0).det =
      (1 + Matrix.diagonal (fun i ↦ if i ∈ I then lam i else 0) * A).det *
        (1 + Matrix.diagonal (fun i ↦ if i ∈ I then 0 else lam i) * A).det := by
  let e : {i // i ∈ I} ⊕ {i // i ∉ I} ≃ ι := Equiv.sumCompl (· ∈ I)
  let M0 := 1 + Matrix.diagonal lam * A.blockInterpOn I 0
  let M1 := 1 + Matrix.diagonal (fun i ↦ if i ∈ I then lam i else 0) * A
  let M2 := 1 + Matrix.diagonal (fun i ↦ if i ∈ I then 0 else lam i) * A
  let B1 : Matrix {i // i ∈ I} {i // i ∈ I} ℝ := M0.submatrix Subtype.val Subtype.val
  let B2 : Matrix {i // i ∉ I} {i // i ∉ I} ℝ := M0.submatrix Subtype.val Subtype.val
  have hM0 : M0.submatrix e e = Matrix.fromBlocks B1 0 0 B2 := by
    ext (i | i) (j | j)
    · rfl
    · simp [M0, e, Matrix.one_apply_ne (fun h : (i : ι) = (j : ι) ↦ j.2 (h ▸ i.2)),
        Matrix.diagonal_mul, i.2, j.2]
    · simp [M0, e, Matrix.one_apply_ne (fun h : (i : ι) = (j : ι) ↦ i.2 (h.symm ▸ j.2)),
        Matrix.diagonal_mul, i.2, j.2]
    · rfl
  have hM1 : M1.submatrix e e =
      Matrix.fromBlocks B1 (M1.submatrix Subtype.val Subtype.val) 0 1 := by
    ext (i | i) (j | j)
    · simp [M1, B1, M0, e, Matrix.one_apply, Matrix.diagonal_mul, i.2, j.2]
    · rfl
    · simp [M1, e, Matrix.one_apply_ne (fun h : (i : ι) = (j : ι) ↦ i.2 (h.symm ▸ j.2)),
        Matrix.diagonal_mul, i.2]
    · simp [M1, e, Matrix.one_apply, Subtype.ext_iff, Matrix.diagonal_mul, i.2]
  have hM2 : M2.submatrix e e =
      Matrix.fromBlocks 1 0 (M2.submatrix Subtype.val Subtype.val) B2 := by
    ext (i | i) (j | j)
    · simp [M2, e, Matrix.one_apply, Subtype.ext_iff, Matrix.diagonal_mul, i.2]
    · simp [M2, e, Matrix.one_apply_ne (fun h : (i : ι) = (j : ι) ↦ j.2 (h ▸ i.2)),
        Matrix.diagonal_mul, i.2]
    · rfl
    · simp [M2, B2, M0, e, Matrix.one_apply, Matrix.diagonal_mul, i.2, j.2]
  rw [← Matrix.det_submatrix_equiv_self e M0, hM0, Matrix.det_fromBlocks_zero₁₂,
    ← Matrix.det_submatrix_equiv_self e M1, hM1, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one,
    mul_one, ← Matrix.det_submatrix_equiv_self e M2, hM2, Matrix.det_fromBlocks_zero₁₂,
    Matrix.det_one, one_mul]

end ProbabilityTheory
