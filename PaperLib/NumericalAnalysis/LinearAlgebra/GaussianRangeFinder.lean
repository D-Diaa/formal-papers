module

public import PaperLib.LinearAlgebra.Matrix.PseudoinverseProj
public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
public import PaperLib.Probability.RandomMatrix.GaussianComparison
public import TauCeti.Analysis.Matrix.Frobenius

import PaperLib.Analysis.Matrix.CompactSVD
import PaperLib.LinearAlgebra.Matrix.PseudoinverseComplement
import PaperLib.Probability.LogSobolev.Gaussian
import PaperLib.Probability.RandomMatrix.WishartHouseholderChart
import PaperLib.Probability.RandomMatrix.WishartInverseTrace
import PaperLib.Probability.RandomMatrix.WishartSpectralTail
import Mathlib.Analysis.Matrix.Order
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.MeasurableSpace
import TauCeti.LinearAlgebra.Matrix.Rank
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Measure.SymmetricMatrix.Inv
import TauCeti.MeasureTheory.Measure.SymmetricMatrix.PosDef
import TauCeti.Probability.Distributions.Wishart.Agreement
import TauCeti.Probability.Distributions.Wishart.Inverse.Moments

/-!
# Gaussian Randomized Range-Finder Rank, Expectation, and Split Tail Bounds

Almost-sure rank preservation for real Gaussian sketches, Halko–Martinsson–Tropp expected Frobenius
approximation error bounds, and split Frobenius deviation tail bounds for
`(1 - (A * Ω).pinvProjLeft) * A` with `Ω ~ stdGaussianMatrix n (k + p)`:

1. **Almost-sure sketch rank**: for `l ≤ A.rank`, `A * Ω` a.s. has injective `mulVec` and rank `l`;
   for PSD `G` and `l ≤ G.rank`, `Ωᵀ * G * Ω` is a.s. positive definite and
   `((G * Ω).pinvProjLeft * G * (G * Ω).pinvProjLeft).rank = l`.
2. **Measurability & contraction**: `‖(1 - (A * Ω).pinvProjLeft) * A‖ ≤ ‖A‖` deterministically,
   giving Borel measurability and unconditional integrability of the residual and its square.
3. **HMT Frobenius expectation bounds**: for all `k : ℕ`, `2 ≤ p`,
   `𝔼[‖(I - P_{A Ω}) A‖_F ^ 2] ≤ (1 + k / (p - 1)) * ‖A - A_k‖_F ^ 2` and first-moment bound.
4. **HMT split Frobenius tail bounds**: for all `k : ℕ`, `4 ≤ p`, `1 ≤ t`, `0 ≤ u`,
   `P(‖(I - P_{A Ω}) A‖_F > (1 + t √(3k / (p + 1))) ‖A - A_k‖_F + u t (e √(k + p) / (p + 1)) σ_k)
   ≤ 2 t ^ (-p) + exp (-u ^ 2 / 2)` plus complementary lower bound.
5. **Non-vacuity witness**: concrete `Fin 2` witness on `Matrix.diagonal ![2, 1]`.

## Main declarations

- `Matrix.ae_mulVec_injective_mul_stdGaussianMatrix`,
  `Matrix.PosSemidef.ae_posDef_transpose_mul_mul_stdGaussianMatrix`.
- `Matrix.frobenius_one_sub_pinvProjLeft_mul_le`,
  `Matrix.measurable_frobenius_one_sub_pinvProjLeft_mul`,
  `Matrix.integrable_frobenius_one_sub_pinvProjLeft_mul` / `_sq`.
- `Matrix.integral_frobenius_one_sub_pinvProjLeft_mul_sq_le_hmt` / `_le_hmt`.
- `Matrix.measureReal_frobenius_one_sub_pinvProjLeft_mul_gt_le_hmt_split` / `_le_ge_hmt_split`.
- `Matrix.exists_gaussianRangeFinder_witness_fin_two`.

## Source correspondence (`GaussianRangeFinder.tex`)

- `\label{sec:nla_gaussian_range_finder}` / `\label{prop:nla_gaussian_sketch_rank}`:
  `Matrix.ae_mulVec_injective_mul_stdGaussianMatrix`,
  `Matrix.PosSemidef.ae_posDef_transpose_mul_mul_stdGaussianMatrix`.
- `\label{thm:nla_hmt_expectation_frobenius}`: `frobenius_one_sub_pinvProjLeft_mul_le`,
  `measurable_frobenius_one_sub_pinvProjLeft_mul`,
  `integrable_frobenius_one_sub_pinvProjLeft_mul`,
  `integrable_frobenius_one_sub_pinvProjLeft_mul_sq`,
  `integral_frobenius_one_sub_pinvProjLeft_mul_sq_le_hmt`,
  `integral_frobenius_one_sub_pinvProjLeft_mul_le_hmt`.
- `\label{thm:nla_hmt_split_tail_frobenius}`:
  `measureReal_frobenius_one_sub_pinvProjLeft_mul_gt_le_hmt_split`,
  `measureReal_frobenius_one_sub_pinvProjLeft_mul_le_ge_hmt_split`.
- `\label{prop:nla_gaussian_range_finder_witness}`: `exists_gaussianRangeFinder_witness_fin_two`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti TauCeti.Probability
open scoped BigOperators ENNReal Matrix MatrixOrder NNReal RealInnerProductSpace

namespace Matrix

/-! ### 0. Private Wishart and Gaussian Sketch Helpers -/

section WishartAndGaussianHelpers

open scoped Matrix.Norms.Frobenius in
private lemma frob_sq_eq_trace_transpose_mul_self {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) : ‖A‖ ^ 2 = (Aᵀ * A).trace := by
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    conjTranspose_eq_transpose_of_trivial]

private def gramSym' {k n : ℕ} (A : Matrix (Fin k) (Fin n) ℝ) :
    selfAdjoint.submodule ℝ (Matrix (Fin k) (Fin k) ℝ) :=
  wishartGram fun r : Fin n ↦ WithLp.toLp 2 fun i : Fin k ↦ A i r

private lemma coe_gramSym' {k n : ℕ} (A : Matrix (Fin k) (Fin n) ℝ) :
    (gramSym' A : Matrix (Fin k) (Fin k) ℝ) = A * Aᵀ := by
  ext i j
  simp [gramSym', coe_wishartGram, Matrix.mul_apply, Matrix.sum_apply, Matrix.vecMulVec_apply]

private lemma measurable_gramSym' (k n : ℕ) : Measurable (gramSym' (k := k) (n := n)) :=
  measurable_wishartGram.comp (measurable_pi_iff.mpr fun _ ↦
    (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.mpr fun _ ↦ Matrix.measurable_apply))

private lemma map_gramSym'_stdGaussianMatrix_eq_nonsingularWishartMeasure {k n : ℕ} (hkn : k ≤ n) :
    (stdGaussianMatrix k n).map (gramSym' (k := k) (n := n)) =
      nonsingularWishartMeasure (p := k) (n : ℝ) (1 : Matrix (Fin k) (Fin k) ℝ) := by
  let cols : Matrix (Fin k) (Fin n) ℝ → (Fin n → EuclideanSpace ℝ (Fin k)) :=
    fun A r ↦ WithLp.toLp 2 fun i : Fin k ↦ A i r
  let e : (Σ _ : Fin n, Fin k) ≃ Fin k × Fin n :=
    (Equiv.sigmaEquivProd (Fin n) (Fin k)).trans (Equiv.prodComm (Fin n) (Fin k))
  have h1 := measurePreserving_entry_stdGaussianMatrix k n
  have h2 := (measurePreserving_piCongrLeft (fun _ : Fin k × Fin n ↦ gaussianReal 0 1) e).symm
    (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) e)
  have h3 := TauCeti.measurePreserving_piCurry (fun (_ : Fin n) (_ : Fin k) ↦ gaussianReal 0 1)
  have h4 : MeasurePreserving
      (fun (f : Fin n → Fin k → ℝ) (r : Fin n) ↦ WithLp.toLp 2 (f r))
      (Measure.pi fun _ : Fin n ↦ Measure.pi fun _ : Fin k ↦ gaussianReal 0 1)
      (Measure.pi fun _ : Fin n ↦ multivariateGaussian 0 (1 : Matrix (Fin k) (Fin k) ℝ)) :=
    MeasureTheory.measurePreserving_pi _ _ fun _ ↦ ⟨WithLp.measurable_toLp 2 _,
      map_pi_eq_stdGaussian.trans multivariateGaussian_zero_one.symm⟩
  have hcols_mp : MeasurePreserving cols (stdGaussianMatrix k n)
      (Measure.pi fun _ : Fin n ↦ multivariateGaussian 0 (1 : Matrix (Fin k) (Fin k) ℝ)) := by
    convert (h4.comp (h3.comp (h2.comp h1))) using 1
    funext A r; apply congrArg (WithLp.toLp 2); funext i
    simp [MeasurableEquiv.piCurry, MeasurableEquiv.piCongrLeft, Sigma.curry,
      Equiv.piCongrLeft_symm_apply, e]
  have hgram_eq : gramSym' (k := k) (n := n) = wishartGram ∘ cols := rfl
  rw [hgram_eq, ← Measure.map_map measurable_wishartGram hcols_mp.measurable, hcols_mp.map_eq,
    ← wishartGramMeasure_eq_map_pi, wishartGramMeasure_eq_nonsingularWishartMeasure
      Matrix.PosDef.one hkn]

private lemma ae_posDef_mul_transpose_stdGaussianMatrix' {k n : ℕ} (hkn : k ≤ n) :
    ∀ᵐ A ∂stdGaussianMatrix k n, (A * Aᵀ).PosDef := by
  have hae : ∀ᵐ (W : selfAdjoint.submodule ℝ (Matrix (Fin k) (Fin k) ℝ))
      ∂((stdGaussianMatrix k n).map (gramSym' (k := k) (n := n))),
      (W : Matrix (Fin k) (Fin k) ℝ).PosDef := by
    rw [map_gramSym'_stdGaussianMatrix_eq_nonsingularWishartMeasure hkn]
    exact ae_posDef_nonsingularWishartMeasure (n : ℝ) (1 : Matrix (Fin k) (Fin k) ℝ)
  exact ((ae_map_iff (p := fun W : selfAdjoint.submodule ℝ (Matrix (Fin k) (Fin k) ℝ) ↦
        (W : Matrix (Fin k) (Fin k) ℝ).PosDef)
      (measurable_gramSym' k n).aemeasurable (isOpen_posDefMatrix k).measurableSet).mp hae).mono
    fun _ hA ↦ by simpa only [coe_gramSym'] using hA

private lemma map_mul_mul_pinv_stdGaussianMatrix_eq_map_mul_mul_cfcSqrt' {m r k n : ℕ}
    (T : Matrix (Fin m) (Fin r) ℝ) {Ω₁ : Matrix (Fin k) (Fin n) ℝ}
    (hΩ₁ : (Ω₁ * Ω₁ᵀ).PosDef) :
    (stdGaussianMatrix r n).map (fun Ω₂ ↦ T * Ω₂ * Ω₁.pinv) =
      (stdGaussianMatrix r k).map (fun G ↦ T * G * CFC.sqrt (Ω₁ * Ω₁ᵀ)⁻¹) := by
  let S : Matrix (Fin k) (Fin k) ℝ := CFC.sqrt (Ω₁ * Ω₁ᵀ)⁻¹
  have hS_symm : Sᵀ = S := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (Ω₁ * Ω₁ᵀ)⁻¹)).isHermitian.eq
  have hSS : Sᵀ * S = (Ω₁ * Ω₁ᵀ)⁻¹ := by
    rw [hS_symm, CFC.sqrt_mul_sqrt_self _ hΩ₁.inv.posSemidef.nonneg]
  have hΩ₁' : (Ω₁ * Ω₁ᴴ).PosDef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using hΩ₁
  have hpinv : Ω₁.pinvᵀ * Ω₁.pinv = (Ω₁ * Ω₁ᵀ)⁻¹ := by
    have h := (pinv_eq_of_posDef_mul_conjTranspose hΩ₁').2.2.2
    rwa [conjTranspose_eq_transpose_of_trivial, conjTranspose_eq_transpose_of_trivial] at h
  have hnorm {d : ℕ} (M : Matrix (Fin d) (Fin k) ℝ) (hM : Mᵀ * M = (Ω₁ * Ω₁ᵀ)⁻¹) :
      (stdGaussianMatrix r d).map (fun X ↦ T * X * M) =
        matrixNormalMeasure 0 (T * Tᵀ) (Ω₁ * Ω₁ᵀ)⁻¹ := by
    rw [show (fun X : Matrix (Fin r) (Fin d) ℝ ↦ T * X * M) =
        fun X ↦ T * X * M + 0 from funext fun _ ↦ (add_zero _).symm,
      stdGaussianMatrix_def,
      map_mul_mul_add_matrixNormalMeasure 0 Matrix.PosSemidef.one Matrix.PosSemidef.one T M 0]
    simp only [Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul, add_zero, hM]
  exact (hnorm Ω₁.pinv hpinv).trans (hnorm S hSS).symm

open scoped Matrix.Norms.L2Operator in
private lemma l2_opNorm_cfcSqrt_inv_le' {k : ℕ} (hk : 1 ≤ k)
    {W : selfAdjoint.submodule ℝ (Matrix (Fin k) (Fin k) ℝ)}
    (hW : (W : Matrix (Fin k) (Fin k) ℝ).PosDef) :
    ‖(CFC.sqrt (W : Matrix (Fin k) (Fin k) ℝ)⁻¹).toEuclideanLin.toContinuousLinearMap‖ ≤
      (Real.sqrt (wishartMinEigenvalue W))⁻¹ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  let M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := (W : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
  let S : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := CFC.sqrt M⁻¹
  have hS_symm : Sᵀ = S := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg M⁻¹)).isHermitian.eq
  have hSS : Sᴴ * S = M⁻¹ := by
    rw [conjTranspose_eq_transpose_of_trivial, hS_symm,
      CFC.sqrt_mul_sqrt_self _ hW.inv.posSemidef.nonneg]
  have hMin_pos : 0 < wishartMinEigenvalue W := wishartMinEigenvalue_pos hW
  have hM_unit : IsUnit M.det := (isUnit_iff_isUnit_det M).mp hW.isUnit
  have hMinv_norm : ‖M⁻¹.toEuclideanLin.toContinuousLinearMap‖ ≤ (wishartMinEigenvalue W)⁻¹ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hMin_pos.le) fun x ↦ ?_
    let y : EuclideanSpace ℝ (Fin (m + 1)) := M⁻¹.toEuclideanLin x
    have hMy : M.toEuclideanLin y = x := by
      change (M.toEuclideanLin ∘ₗ M⁻¹.toEuclideanLin) x = x
      rw [← toLpLin_mul_same, mul_nonsing_inv M hM_unit, toLpLin_one, LinearMap.id_apply]
    have hray : wishartMinEigenvalue W * ‖y‖ ^ 2 ≤ ⟪y, x⟫ := by
      rw [EuclideanSpace.real_norm_sq_eq,
        show (∑ i, y.ofLp i ^ 2) = y.ofLp ⬝ᵥ y.ofLp from by simp [dotProduct, sq]]
      exact (wishartMinEigenvalue_mul_dotProduct_le W y.ofLp).trans_eq
        (by rw [← hMy, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]; rfl)
    have hcs : ⟪y, x⟫ ≤ ‖y‖ * ‖x‖ := real_inner_le_norm y x
    rcases eq_or_ne y 0 with hy0 | hyne
    · change ‖y‖ ≤ _; rw [hy0, norm_zero]; positivity
    · have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hyne
      have hmul : wishartMinEigenvalue W * ‖y‖ ≤ ‖x‖ :=
        le_of_mul_le_mul_right (by nlinarith : wishartMinEigenvalue W * ‖y‖ * ‖y‖ ≤ ‖x‖ * ‖y‖)
          hy_pos
      change ‖y‖ ≤ (wishartMinEigenvalue W)⁻¹ * ‖x‖
      calc ‖y‖ = (wishartMinEigenvalue W)⁻¹ * (wishartMinEigenvalue W * ‖y‖) := by
            field_simp [hMin_pos.ne']
        _ ≤ (wishartMinEigenvalue W)⁻¹ * ‖x‖ :=
            mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hMin_pos.le)
  have hnorm_sq : ‖S.toEuclideanLin.toContinuousLinearMap‖ ^ 2 ≤ (wishartMinEigenvalue W)⁻¹ := by
    have hcs : ‖Sᴴ * S‖ = ‖S‖ * ‖S‖ := Matrix.l2_opNorm_conjTranspose_mul_self S
    change ‖(Sᴴ * S).toEuclideanLin.toContinuousLinearMap‖ =
      ‖S.toEuclideanLin.toContinuousLinearMap‖ * ‖S.toEuclideanLin.toContinuousLinearMap‖ at hcs
    rw [hSS] at hcs; rw [sq, ← hcs]; exact hMinv_norm
  have hsq := Real.sqrt_le_sqrt hnorm_sq
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_inv] at hsq

end WishartAndGaussianHelpers

/-! ### 1. Almost-Sure Rank and Injectivity of Real Gaussian Sketches -/

section AlmostSureRank

/-- For any real matrix `A : Matrix (Fin m) (Fin n) ℝ` and any `l ≤ A.rank`, the sketched
matrix `A * Ω` almost surely has injective `mulVec` and rank `l` under `stdGaussianMatrix n l`. -/
theorem ae_mulVec_injective_mul_stdGaussianMatrix {m n l : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (hl : l ≤ A.rank) :
    ∀ᵐ Ω ∂stdGaussianMatrix n l, Function.Injective (A * Ω).mulVec ∧ (A * Ω).rank = l := by
  by_cases hl0 : l = 0
  · subst hl0
    refine ae_of_all _ fun Ω ↦ ⟨fun _ _ _ ↦ funext fun i ↦ Fin.elim0 i, ?_⟩
    have hle := (A * Ω).rank_le_card_width; rw [Fintype.card_fin] at hle; omega
  have hl_m : l ≤ m := hl.trans (by simpa only [Fintype.card_fin] using A.rank_le_card_height)
  have hl_n : l ≤ n := hl.trans (by simpa only [Fintype.card_fin] using A.rank_le_card_width)
  let D := canonicalFullSVD A
  have hD : D.IsFullSVD A := isFullSVD_canonicalFullSVD A
  let P₁ : Matrix (Fin l) (Fin m) ℝ := (D.U.submatrix id (Fin.castLE hl_m))ᵀ
  let V₁ : Matrix (Fin n) (Fin l) ℝ := D.V.submatrix id (Fin.castLE hl_n)
  let S₁ : Matrix (Fin l) (Fin l) ℝ := Matrix.diagonal fun i : Fin l ↦
    D.s ⟨i.1, Nat.lt_min.mpr ⟨lt_of_lt_of_le i.2 hl_m, lt_of_lt_of_le i.2 hl_n⟩⟩
  have hV₁ : V₁ᵀ * V₁ = 1 := by
    have hVtV := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hD.2.1
    ext a b; simpa [V₁, Matrix.mul_apply, Matrix.one_apply, Fin.ext_iff] using
      congrFun (congrFun hVtV (Fin.castLE hl_n a)) (Fin.castLE hl_n b)
  have hS₁_unit : IsUnit S₁ := (Matrix.isUnit_iff_isUnit_det S₁).mpr <| by
    rw [Matrix.det_diagonal]; exact Ne.isUnit (Finset.prod_ne_zero_iff.mpr fun i _ ↦
      ((hD.toOrderedThinSVD.singularValues_pos_iff_lt_rank
        ⟨i.1, Nat.lt_min.mpr ⟨lt_of_lt_of_le i.2 hl_m, lt_of_lt_of_le i.2 hl_n⟩⟩).mpr
        (lt_of_lt_of_le i.2 hl)).ne')
  have hP₁A : P₁ * A = S₁ * V₁ᵀ := by
    have hUtU := (Matrix.mem_orthogonalGroup_iff' (Fin m) ℝ).mp hD.1
    have hP₁U : P₁ * D.U = Matrix.of fun (i : Fin l) (a : Fin m) ↦
        if (i : ℕ) = (a : ℕ) then 1 else 0 := by
      ext i a; simpa [P₁, Matrix.mul_apply, Matrix.one_apply, Fin.ext_iff] using
        congrFun (congrFun hUtU (Fin.castLE hl_m i)) a
    have hP₁US : P₁ * D.U * D.sigmaMatrix = Matrix.of fun (i : Fin l) (c : Fin n) ↦
        if (i : ℕ) = (c : ℕ) then
          D.s ⟨i.1, Nat.lt_min.mpr ⟨lt_of_lt_of_le i.2 hl_m, lt_of_lt_of_le i.2 hl_n⟩⟩ else 0 := by
      ext i c; rw [Matrix.mul_apply, hP₁U, Finset.sum_eq_single (Fin.castLE hl_m i) (fun a _ ha ↦ by
          simp [show (i : ℕ) ≠ (a : ℕ) from fun h ↦ ha (Fin.ext h.symm)])
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      simp only [Matrix.of_apply, Fin.val_castLE, ↓reduceIte, one_mul, FullSVD.sigmaMatrix_apply]
      split_ifs <;> rfl
    rw [hD.2.2.2.2, FullSVD.eval_def, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hP₁US]
    ext i b; rw [Matrix.mul_apply, Finset.sum_eq_single (Fin.castLE hl_n i) (fun c _ hc ↦ by
        simp [show (i : ℕ) ≠ (c : ℕ) from fun h ↦ hc (Fin.ext h.symm)])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp [S₁, V₁, Matrix.diagonal_mul]
  filter_upwards [(measurePreserving_transpose_mul_stdGaussianMatrix (n := l)
    hV₁).quasiMeasurePreserving.ae (ae_posDef_mul_transpose_stdGaussianMatrix' (k := l) le_rfl)]
    with Ω hΩ
  have hZ_unit : IsUnit (V₁ᵀ * Ω) := (Matrix.isUnit_iff_isUnit_det _).mpr <| by
    have hdet_pos : 0 < ((V₁ᵀ * Ω) * (V₁ᵀ * Ω)ᵀ).det := hΩ.det_pos
    rw [Matrix.det_mul, Matrix.det_transpose, ← sq] at hdet_pos
    exact Ne.isUnit (fun h0 ↦ by rw [h0, sq, mul_zero] at hdet_pos; exact lt_irrefl 0 hdet_pos)
  have hprod_unit : IsUnit (P₁ * (A * Ω)) := by
    rw [← Matrix.mul_assoc, hP₁A, Matrix.mul_assoc]; exact hS₁_unit.mul hZ_unit
  have hinj : Function.Injective (A * Ω).mulVec := fun x y hxy ↦
    (Matrix.mulVec_injective_iff_isUnit.mpr hprod_unit)
      (by simpa [Matrix.mulVec_mulVec] using congrArg (P₁ *ᵥ ·) hxy)
  exact ⟨hinj, by simpa [Fintype.card_fin] using
    ((A * Ω).rank_eq_card_iff_mulVec_injective).mpr hinj⟩

/-- For any positive semidefinite matrix `G : Matrix (Fin n) (Fin n) ℝ` and any `l ≤ G.rank`, under
`Ω ~ stdGaussianMatrix n l`, almost surely `Ωᵀ * G * Ω` is positive definite, `(G * Ω).mulVec` is
injective with `(G * Ω).rank = l`, and
`((G * Ω).pinvProjLeft * G * (G * Ω).pinvProjLeft).rank = l`. -/
theorem PosSemidef.ae_posDef_transpose_mul_mul_stdGaussianMatrix {n l : ℕ}
    {G : Matrix (Fin n) (Fin n) ℝ} (hG : G.PosSemidef) (hl : l ≤ G.rank) :
    ∀ᵐ Ω ∂stdGaussianMatrix n l,
      (Ωᵀ * G * Ω).PosDef ∧ Function.Injective (G * Ω).mulVec ∧
      (G * Ω).rank = l ∧ ((G * Ω).pinvProjLeft * G * (G * Ω).pinvProjLeft).rank = l := by
  let R : Matrix (Fin n) (Fin n) ℝ := CFC.sqrt G
  have hR_symm : Rᵀ = R := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg G)).isHermitian.eq
  have hRR : R * R = G := CFC.sqrt_mul_sqrt_self G hG.nonneg
  have hR_rk : l ≤ R.rank := by
    rw [← Matrix.rank_conjTranspose_mul_self R,
      show Rᴴ * R = G from by simpa only [conjTranspose_eq_transpose_of_trivial, hR_symm] using hRR]
    exact hl
  have hsq_zero (v : Fin n → ℝ) (hv : R *ᵥ (R *ᵥ v) = 0) : R *ᵥ v = 0 := by
    have hdot : (R *ᵥ v) ⬝ᵥ (R *ᵥ v) = 0 := by
      have h1 := congrArg (dotProduct v) hv
      rwa [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hR_symm, dotProduct_zero] at h1
    by_contra hne
    have hpos := (Matrix.dotProduct_self_star_pos_iff (v := R *ᵥ v)).mpr hne
    rw [star_trivial] at hpos; linarith
  filter_upwards [ae_mulVec_injective_mul_stdGaussianMatrix R hR_rk] with Ω ⟨hRΩ_inj, _⟩
  have hΩGΩ_pd : (Ωᵀ * G * Ω).PosDef := by
    rw [show Ωᵀ * G * Ω = (R * Ω)ᵀ * (R * Ω) by
      rw [Matrix.transpose_mul, ← hRR, Matrix.mul_assoc, Matrix.mul_assoc, hR_symm,
        ← Matrix.mul_assoc Ωᵀ]]
    refine PosDef.of_dotProduct_mulVec_pos (by
      simpa only [conjTranspose_eq_transpose_of_trivial] using
        (posSemidef_conjTranspose_mul_self (R * Ω)).isHermitian) fun x hx ↦ ?_
    rw [star_trivial, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    simpa only [star_trivial] using (Matrix.dotProduct_self_star_pos_iff (v := (R * Ω) *ᵥ x)).mpr
      fun h0 ↦ hx (hRΩ_inj (by simpa [Matrix.mulVec_zero] using h0))
  have hGΩ_inj : Function.Injective (G * Ω).mulVec := fun x y hxy ↦
    (Matrix.mulVec_injective_iff_isUnit.mpr hΩGΩ_pd.isUnit)
      (by simpa only [Matrix.mul_assoc, Matrix.mulVec_mulVec] using congrArg (Ωᵀ *ᵥ ·) hxy)
  have hGΩ_rk : (G * Ω).rank = l := by
    simpa [Fintype.card_fin] using ((G * Ω).rank_eq_card_iff_mulVec_injective).mpr hGΩ_inj
  let P : Matrix (Fin n) (Fin n) ℝ := (G * Ω).pinvProjLeft
  have hP_GΩ : P * (G * Ω) = G * Ω := pinvProjLeft_mul (G * Ω)
  have hGΩ_P : (G * Ω)ᵀ * P = (G * Ω)ᵀ := by
    simpa [Matrix.transpose_mul] using
      congrArg Matrix.transpose (show Pᵀ * (G * Ω) = G * Ω by rw [transpose_pinvProjLeft, hP_GΩ])
  let M : Matrix (Fin l) (Fin l) ℝ := (G * Ω)ᵀ * (P * G * P) * (G * Ω)
  have hM_inj : Function.Injective M.mulVec := by
    rw [← coe_mulVecLin, injective_iff_map_eq_zero]; intro x hx
    have hx1 : (G * Ω)ᵀ *ᵥ (G *ᵥ ((G * Ω) *ᵥ x)) = 0 := by
      rw [mulVecLin_apply, show M = (G * Ω)ᵀ * G * (G * Ω) from by
        calc M = ((G * Ω)ᵀ * P) * G * (P * (G * Ω)) := by simp only [M, Matrix.mul_assoc]
          _ = (G * Ω)ᵀ * G * (G * Ω) := by rw [hGΩ_P, hP_GΩ]] at hx
      simpa only [← Matrix.mulVec_mulVec] using hx
    have hx_dot : ((G * Ω) *ᵥ x) ⬝ᵥ (R *ᵥ (R *ᵥ ((G * Ω) *ᵥ x))) = 0 := by
      have h1 := congrArg (dotProduct x) hx1
      rwa [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_zero,
        show G *ᵥ ((G * Ω) *ᵥ x) = R *ᵥ (R *ᵥ ((G * Ω) *ᵥ x)) from by
          rw [← hRR, ← Matrix.mulVec_mulVec]] at h1
    have hRGΩ : R *ᵥ ((G * Ω) *ᵥ x) = 0 := by
      have hsq0 : (R *ᵥ ((G * Ω) *ᵥ x)) ⬝ᵥ (R *ᵥ ((G * Ω) *ᵥ x)) = 0 := by
        rwa [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hR_symm] at hx_dot
      by_contra hne
      have hpos := (Matrix.dotProduct_self_star_pos_iff (v := R *ᵥ ((G * Ω) *ᵥ x))).mpr hne
      rw [star_trivial] at hpos; linarith
    have hRΩx : (R * Ω) *ᵥ x = 0 := by
      have h1 : R *ᵥ (R *ᵥ (Ω *ᵥ x)) = (G * Ω) *ᵥ x := calc
        R *ᵥ (R *ᵥ (Ω *ᵥ x)) = (R * R) *ᵥ (Ω *ᵥ x) := Matrix.mulVec_mulVec _ _ _
        _ = G *ᵥ (Ω *ᵥ x) := by rw [hRR]
        _ = (G * Ω) *ᵥ x := Matrix.mulVec_mulVec _ _ _
      have hRRR : R *ᵥ (R *ᵥ (R *ᵥ (Ω *ᵥ x))) = 0 := by rw [h1]; exact hRGΩ
      simpa only [Matrix.mulVec_mulVec] using hsq_zero _ (hsq_zero _ hRRR)
    exact hRΩ_inj (hRΩx.trans (Matrix.mulVec_zero _).symm)
  have hM_rk : M.rank = l := by
    simpa [Fintype.card_fin] using (M.rank_eq_card_iff_mulVec_injective).mpr hM_inj
  have hPGP_rk : (P * G * P).rank = l := le_antisymm
    ((Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_mul_le_left _ _).trans
      ((by dsimp only [P]; rw [pinvProjLeft_def]; exact Matrix.rank_mul_le_left _ _ :
        P.rank ≤ (G * Ω).rank).trans_eq hGΩ_rk)))
    (hM_rk ▸ (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _))
  exact ⟨hΩGΩ_pd, hGΩ_inj, hGΩ_rk, hPGP_rk⟩

end AlmostSureRank

/-! ### 2. Measurability, Contraction, and Deterministic SVD Fiber Reduction -/

section DeterministicAndMeasurability

open scoped Matrix.Norms.Frobenius in
private lemma continuous_frobenius_norm {m n : Type*} [Fintype m] [Fintype n] :
    Continuous (fun M : Matrix m n ℝ ↦ ‖M‖) := by
  rw [show (fun M : Matrix m n ℝ ↦ ‖M‖) = fun M ↦ Real.sqrt (∑ i : m, ∑ j : n, ‖M i j‖ ^ 2)
    from funext fun M ↦ by rw [frobenius_norm_def, ← Real.sqrt_eq_rpow]; simp]
  fun_prop

open scoped Matrix.Norms.Frobenius in
private lemma frobenius_norm_mul_le_l2_opNorm_mul {s r k : Type*} [Fintype s] [Fintype r]
    [DecidableEq r] [Fintype k] (A : Matrix s r ℝ) (B : Matrix r k ℝ) :
    ‖A * B‖ ≤ (open scoped Matrix.Norms.L2Operator in ‖A‖) * ‖B‖ := by
  let opA : ℝ := open scoped Matrix.Norms.L2Operator in ‖A‖
  have hopA : 0 ≤ opA := norm_nonneg A.toEuclideanLin.toContinuousLinearMap
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hopA (norm_nonneg _))).mp ?_
  have hcol (j : k) : ∑ i : s, (A * B) i j ^ 2 ≤ opA ^ 2 * ∑ a : r, B a j ^ 2 := by
    let v : EuclideanSpace ℝ r := WithLp.toLp 2 fun a ↦ B a j
    have hv_sq : ‖v‖ ^ 2 = ∑ a : r, B a j ^ 2 := by rw [EuclideanSpace.norm_sq_eq]; simp [v]
    have hAv_sq : ‖A.toEuclideanLin v‖ ^ 2 = ∑ i : s, (A * B) i j ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Real.norm_eq_abs, sq_abs, toLpLin_apply, v, Matrix.mul_apply, mulVec, dotProduct]
    rw [← hAv_sq, ← hv_sq, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (A.toEuclideanLin.toContinuousLinearMap.le_opNorm v) 2
  rw [mul_pow, ← real_inner_self_eq_norm_sq (A * B), Matrix.frobenius_real_inner_eq_sum_mul,
    ← real_inner_self_eq_norm_sq B, Matrix.frobenius_real_inner_eq_sum_mul]
  simp_rw [← sq]
  rw [Finset.sum_comm, Finset.mul_sum]
  calc ∑ j : k, ∑ i : s, (A * B) i j ^ 2
      ≤ ∑ j : k, opA ^ 2 * ∑ a : r, B a j ^ 2 := Finset.sum_le_sum fun j _ ↦ hcol j
    _ = ∑ a : r, opA ^ 2 * ∑ j : k, B a j ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_comm, Finset.mul_sum]

open scoped Matrix.Norms.Frobenius in
private lemma frobenius_norm_mul_le_mul_l2_opNorm {s r k : Type*} [Fintype s]
    [Fintype r] [Fintype k] [DecidableEq k] (A : Matrix s r ℝ) (B : Matrix r k ℝ) :
    ‖A * B‖ ≤ ‖A‖ * (open scoped Matrix.Norms.L2Operator in ‖B‖) := by
  classical
  have hB_tr : (open scoped Matrix.Norms.L2Operator in ‖Bᵀ‖) =
      (open scoped Matrix.Norms.L2Operator in ‖B‖) := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using Matrix.l2_opNorm_conjTranspose B
  rw [← Matrix.frobenius_norm_transpose (A * B), Matrix.transpose_mul,
    ← Matrix.frobenius_norm_transpose A, ← hB_tr, mul_comm ‖Aᵀ‖]
  exact frobenius_norm_mul_le_l2_opNorm_mul Bᵀ Aᵀ

open scoped Matrix.Norms.Frobenius in
/-- Deterministic Frobenius contraction of the complementary orthogonal range projection:
`‖(1 - (A * Ω).pinvProjLeft) * A‖ ≤ ‖A‖` for all matrices `A` and `Ω`. -/
theorem frobenius_one_sub_pinvProjLeft_mul_le {m n l : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (Ω : Matrix (Fin n) (Fin l) ℝ) :
    ‖(1 - (A * Ω).pinvProjLeft) * A‖ ≤ ‖A‖ := by
  let Q := 1 - (A * Ω).pinvProjLeft
  change ‖Q * A‖ ≤ ‖A‖
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [frob_sq_eq_trace_transpose_mul_self, frob_sq_eq_trace_transpose_mul_self]
  have htr := (show (Aᵀ * (1 - Q) * A).PosSemidef from by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      (Matrix.le_iff.mp (one_sub_pinvProjLeft_le_one (A * Ω))).conjTranspose_mul_mul_same
        A).trace_nonneg
  have hQ_sq : Qᵀ * Q = Q := by
    rw [transpose_one_sub_pinvProjLeft, one_sub_pinvProjLeft_mul_self]
  have h1Q : Aᵀ * A - (Q * A)ᵀ * (Q * A) = Aᵀ * (1 - Q) * A := by
    rw [show (Q * A)ᵀ * (Q * A) = Aᵀ * Q * A from by
        rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc Qᵀ, hQ_sq],
      show Aᵀ * (1 - Q) * A = Aᵀ * A - Aᵀ * Q * A from by
        rw [Matrix.mul_sub Aᵀ 1 Q, Matrix.mul_one, Matrix.sub_mul Aᵀ (Aᵀ * Q) A]]
  rwa [← h1Q, Matrix.trace_sub, sub_nonneg] at htr

open scoped Matrix.Norms.Frobenius in
/-- Borel measurability of `Ω ↦ ‖(1 - (A * Ω).pinvProjLeft) * A‖`. -/
theorem measurable_frobenius_one_sub_pinvProjLeft_mul {m n l : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) :
    Measurable fun Ω : Matrix (Fin n) (Fin l) ℝ ↦ ‖(1 - (A * Ω).pinvProjLeft) * A‖ :=
  (continuous_frobenius_norm (m := Fin m) (n := Fin n)).measurable.comp
    (TauCeti.measurable_matrix_mul.comp
      ((Matrix.measurable_one_sub_pinvProjLeft.comp
        (continuous_const.matrix_mul continuous_id).measurable).prodMk measurable_const))

open scoped Matrix.Norms.Frobenius in
/-- Unconditional Bochner integrability of `‖(1 - (A * Ω).pinvProjLeft) * A‖` under
`stdGaussianMatrix n l`. -/
theorem integrable_frobenius_one_sub_pinvProjLeft_mul {m n l : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) :
    Integrable (fun Ω : Matrix (Fin n) (Fin l) ℝ ↦ ‖(1 - (A * Ω).pinvProjLeft) * A‖)
      (stdGaussianMatrix n l) :=
  Integrable.of_bound (measurable_frobenius_one_sub_pinvProjLeft_mul A).aestronglyMeasurable ‖A‖
    (ae_of_all _ fun Ω ↦ by
      rw [Real.norm_of_nonneg (norm_nonneg _)]; exact frobenius_one_sub_pinvProjLeft_mul_le A Ω)

open scoped Matrix.Norms.Frobenius in
/-- Unconditional Bochner integrability of `‖(1 - (A * Ω).pinvProjLeft) * A‖ ^ 2` under
`stdGaussianMatrix n l`. -/
theorem integrable_frobenius_one_sub_pinvProjLeft_mul_sq {m n l : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) :
    Integrable (fun Ω : Matrix (Fin n) (Fin l) ℝ ↦ ‖(1 - (A * Ω).pinvProjLeft) * A‖ ^ 2)
      (stdGaussianMatrix n l) :=
  Integrable.of_bound
    ((measurable_frobenius_one_sub_pinvProjLeft_mul A).pow_const 2).aestronglyMeasurable (‖A‖ ^ 2)
    (ae_of_all _ fun Ω ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (frobenius_one_sub_pinvProjLeft_mul_le A Ω) 2)

private lemma measurePreserving_svd_splitRows {k r l : ℕ}
    {V : Matrix (Fin (k + r)) (Fin (k + r)) ℝ} (hV : V ∈ Matrix.orthogonalGroup (Fin (k + r)) ℝ) :
    MeasurePreserving (fun Ω : Matrix (Fin (k + r)) (Fin l) ℝ ↦
        ((Vᵀ * Ω).submatrix (Fin.castAdd r) id, (Vᵀ * Ω).submatrix (Fin.natAdd k) id))
      (stdGaussianMatrix (k + r) l) ((stdGaussianMatrix k l).prod (stdGaussianMatrix r l)) :=
  (measurePreserving_splitRows_stdGaussianMatrix k r l).comp
    (measurePreserving_transpose_mul_stdGaussianMatrix
      ((Matrix.mem_orthogonalGroup_iff' (Fin (k + r)) ℝ).mp hV))

private lemma finSumFinEquiv_symm_of_lt {k s : ℕ} {x : Fin (k + s)} (hx : (x : ℕ) < k) :
    finSumFinEquiv.symm x = Sum.inl ⟨x, hx⟩ :=
  finSumFinEquiv.symm_apply_eq.mpr (by ext; simp [finSumFinEquiv])

private lemma finSumFinEquiv_symm_of_not_lt {k s : ℕ} {x : Fin (k + s)} (hx : ¬ (x : ℕ) < k) :
    finSumFinEquiv.symm x = Sum.inr ⟨(x : ℕ) - k, by omega⟩ :=
  finSumFinEquiv.symm_apply_eq.mpr (by ext; simp [finSumFinEquiv]; omega)

private lemma fromRows_split_submatrix {k r l : ℕ} (M : Matrix (Fin (k + r)) (Fin l) ℝ) :
    M = (fromRows (M.submatrix (Fin.castAdd r) id)
      (M.submatrix (Fin.natAdd k) id)).submatrix finSumFinEquiv.symm id := by
  ext i j; simp only [Matrix.submatrix_apply, id_eq]; by_cases hi : (i : ℕ) < k
  · rw [finSumFinEquiv_symm_of_lt hi]; rfl
  · rw [finSumFinEquiv_symm_of_not_lt hi, fromRows_apply_inr]
    exact congrArg (fun idx ↦ M idx j) (Fin.ext (by dsimp; omega))

private lemma one_sub_pinvProjLeft_mul_sigma_eq_zero_of_tail_zero {m r k l : ℕ}
    (S_mat : Matrix (Fin m) (Fin (k + r)) ℝ)
    (hzero : ∀ (j : Fin m) (i : Fin (k + r)), k ≤ (i : ℕ) → S_mat j i = 0)
    {Ω₁ : Matrix (Fin k) (Fin l) ℝ} (hΩ₁ : (Ω₁ * Ω₁ᵀ).PosDef) (Ω₂ : Matrix (Fin r) (Fin l) ℝ) :
    (1 - (S_mat * (fromRows Ω₁ Ω₂).submatrix finSumFinEquiv.symm id).pinvProjLeft) *
      S_mat = 0 := by
  let S₁ : Matrix (Fin m) (Fin k) ℝ := S_mat.submatrix id (Fin.castAdd r)
  have hprod : S_mat * (fromRows Ω₁ Ω₂).submatrix finSumFinEquiv.symm id = S₁ * Ω₁ := by
    ext j c; simp only [Matrix.mul_apply, S₁, Matrix.submatrix_apply, id_eq]
    rw [← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
    have hR : ∑ i : Fin r, S_mat j (finSumFinEquiv (Sum.inr i)) *
        fromRows Ω₁ Ω₂ (finSumFinEquiv.symm (finSumFinEquiv (Sum.inr i))) c = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by rw [hzero j _ (by simp [finSumFinEquiv]), zero_mul]
    rw [hR, add_zero]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [Equiv.symm_apply_apply, fromRows_apply_inl]; rfl
  have hproj : (S_mat * (fromRows Ω₁ Ω₂).submatrix finSumFinEquiv.symm id).pinvProjLeft =
      S₁.pinvProjLeft := by
    rw [hprod]; exact pinvProjLeft_mul_eq_of_vecMul_injective S₁
      (pinv_eq_of_posDef_mul_conjTranspose (by
        simpa only [conjTranspose_eq_transpose_of_trivial] using hΩ₁)).1
  rw [hproj]; ext j i; rw [Matrix.mul_apply]; by_cases hi : (i : ℕ) < k
  · simpa [S₁, Matrix.mul_apply] using
      congrFun (congrFun (one_sub_pinvProjLeft_mul S₁) j) ⟨i, hi⟩
  · exact Finset.sum_eq_zero fun a _ ↦ by rw [hzero a i (not_lt.mp hi), mul_zero]

open scoped Matrix.Norms.Frobenius in
private lemma svd_norm_eq_sigma {m r k l : ℕ} (A : Matrix (Fin m) (Fin (k + r)) ℝ)
    {D : FullSVD m (k + r)} (hD : D.IsFullSVD A) (Ω : Matrix (Fin (k + r)) (Fin l) ℝ) :
    ‖(1 - (A * Ω).pinvProjLeft) * A‖ =
      ‖(1 - (D.sigmaMatrix * (D.Vᵀ * Ω)).pinvProjLeft) * D.sigmaMatrix‖ := by
  rcases hD with ⟨hU, hV, _, _, hA_eq⟩
  have hUtU : D.Uᵀ * D.U = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin m) ℝ).mp hU
  have hUtU' : D.Uᴴ * D.U = 1 := by simpa only [conjTranspose_eq_transpose_of_trivial] using hUtU
  have hUU' : D.U * D.Uᴴ = 1 := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      (Matrix.mem_orthogonalGroup_iff (Fin m) ℝ).mp hU
  have hVtV' : D.Vᴴ * D.V = 1 := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      (Matrix.mem_orthogonalGroup_iff' (Fin (k + r)) ℝ).mp hV
  rw [show A * Ω = D.U * (D.sigmaMatrix * (D.Vᵀ * Ω)) by
      rw [hA_eq, FullSVD.eval_def]; simp only [Matrix.mul_assoc],
    one_sub_pinvProjLeft_unitary_mul_left hUtU' hUU', hA_eq, FullSVD.eval_def,
    conjTranspose_eq_transpose_of_trivial]
  calc ‖(D.U * (1 - (D.sigmaMatrix * (D.Vᵀ * Ω)).pinvProjLeft) * D.Uᵀ) *
          (D.U * D.sigmaMatrix * D.Vᵀ)‖
      = ‖D.U * ((1 - (D.sigmaMatrix * (D.Vᵀ * Ω)).pinvProjLeft) * D.sigmaMatrix) * D.Vᴴ‖ := by
        congr 1; simp only [conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc]
        rw [← Matrix.mul_assoc D.Uᵀ, hUtU, Matrix.one_mul]
    _ = ‖(1 - (D.sigmaMatrix * (D.Vᵀ * Ω)).pinvProjLeft) * D.sigmaMatrix‖ :=
        frobenius_norm_unitary_mul_left_right hUtU' hVtV' _

open scoped Matrix.Norms.Frobenius in
private lemma ae_frobenius_one_sub_pinvProjLeft_mul_eq_zero_of_rank_le {m n k l : ℕ}
    (hkl : k ≤ l) (A : Matrix (Fin m) (Fin n) ℝ) (hrk : A.rank ≤ k) :
    ∀ᵐ Ω ∂stdGaussianMatrix n l, ‖(1 - (A * Ω).pinvProjLeft) * A‖ = 0 := by
  by_cases hnk : n ≤ k
  · filter_upwards [ae_posDef_mul_transpose_stdGaussianMatrix' (k := n) (n := l) (hnk.trans hkl)]
      with Ω hΩ
    rw [pinvProjLeft_mul_eq_of_vecMul_injective A (pinv_eq_of_posDef_mul_conjTranspose (by
      simpa only [conjTranspose_eq_transpose_of_trivial] using hΩ)).1,
      one_sub_pinvProjLeft_mul, norm_zero]
  · push Not at hnk; obtain ⟨r, rfl⟩ : ∃ r, n = k + r := ⟨n - k, (Nat.add_sub_of_le hnk.le).symm⟩
    let D := canonicalFullSVD A
    have hD : D.IsFullSVD A := isFullSVD_canonicalFullSVD A
    have hS_zero (j : Fin m) (i : Fin (k + r)) (hi : k ≤ (i : ℕ)) : D.sigmaMatrix j i = 0 := by
      simp only [FullSVD.sigmaMatrix_apply]; split_ifs with hji
      · let idx : Fin (min m (k + r)) := ⟨j.1, Nat.lt_min.mpr ⟨j.2, by omega⟩⟩
        have hnot : ¬ 0 < D.s idx := by
          rw [← congrFun (FullSVD.toThin_s D) idx,
            hD.toOrderedThinSVD.singularValues_pos_iff_lt_rank idx]
          dsimp [idx]; omega
        exact le_antisymm (not_lt.mp hnot) (hD.2.2.1 idx)
      · rfl
    have hae_pd : ∀ᵐ Ω ∂stdGaussianMatrix (k + r) l,
        (((D.Vᵀ * Ω).submatrix (Fin.castAdd r) id) *
          ((D.Vᵀ * Ω).submatrix (Fin.castAdd r) id)ᵀ).PosDef :=
      (measurePreserving_fst.comp (measurePreserving_svd_splitRows (l := l)
        hD.2.1)).quasiMeasurePreserving.ae (ae_posDef_mul_transpose_stdGaussianMatrix' hkl)
    filter_upwards [hae_pd] with Ω hΩ
    rw [svd_norm_eq_sigma A hD Ω, fromRows_split_submatrix (D.Vᵀ * Ω),
      one_sub_pinvProjLeft_mul_sigma_eq_zero_of_tail_zero D.sigmaMatrix hS_zero hΩ _, norm_zero]

open scoped Matrix.Norms.Frobenius in
private lemma frobenius_norm_sq_one_sub_pinvProjLeft_mul_sigma_le {k s r l : ℕ}
    (D₁ : Matrix (Fin k) (Fin k) ℝ) (hD₁_symm : D₁ᵀ = D₁) (hD₁_unit : IsUnit D₁)
    (D₂ : Matrix (Fin s) (Fin r) ℝ)
    {Ω₁ : Matrix (Fin k) (Fin l) ℝ} (hΩ₁ : (Ω₁ * Ω₁ᵀ).PosDef)
    (Ω₂ : Matrix (Fin r) (Fin l) ℝ) :
    let S_mat : Matrix (Fin (k + s)) (Fin (k + r)) ℝ :=
      (fromBlocks D₁ 0 0 D₂).submatrix finSumFinEquiv.symm finSumFinEquiv.symm
    let Ω' : Matrix (Fin (k + r)) (Fin l) ℝ :=
      (fromRows Ω₁ Ω₂).submatrix finSumFinEquiv.symm id
    ‖(1 - (S_mat * Ω').pinvProjLeft) * S_mat‖ ^ 2 ≤ ‖D₂‖ ^ 2 + ‖D₂ * Ω₂ * Ω₁.pinv‖ ^ 2 := by
  intro S_mat Ω'
  let S_blk : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin r) ℝ := fromBlocks D₁ 0 0 D₂
  let Ω_blk : Matrix (Fin k ⊕ Fin r) (Fin l) ℝ := fromRows Ω₁ Ω₂
  let F : Matrix (Fin s) (Fin k) ℝ := D₂ * Ω₂ * Ω₁.pinv * D₁⁻¹
  have hD₁_det : IsUnit D₁.det := (isUnit_iff_isUnit_det D₁).mp hD₁_unit
  let permU (d₁ d₂ : ℕ) : Matrix (Fin (d₁ + d₂)) (Fin d₁ ⊕ Fin d₂) ℝ :=
    Matrix.of fun i j ↦ if finSumFinEquiv.symm i = j then 1 else 0
  have hUtU (d₁ d₂ : ℕ) : (permU d₁ d₂)ᵀ * permU d₁ d₂ = 1 := by
    ext a b; rw [Matrix.mul_apply, Fintype.sum_eq_single (finSumFinEquiv a) fun i hi ↦ by
      simp [permU, show finSumFinEquiv.symm i ≠ a from fun h ↦ hi (by rw [← h]; simp)]]
    by_cases hab : a = b <;> simp [permU, hab, Matrix.one_apply]
  have hUU (d₁ d₂ : ℕ) : permU d₁ d₂ * (permU d₁ d₂)ᵀ = 1 := by
    ext i j; rw [Matrix.mul_apply, Fintype.sum_eq_single (finSumFinEquiv.symm i) fun a ha ↦ by
      simp [permU, ha.symm]]
    by_cases hij : i = j
    · subst hij; simp [permU]
    · simp [permU, hij, show finSumFinEquiv.symm j ≠ finSumFinEquiv.symm i from
        fun h ↦ hij (finSumFinEquiv.symm.injective h.symm)]
  have hS_eq : S_mat = permU k s * S_blk * (permU k r)ᵀ := by
    ext i j; rw [Matrix.mul_apply, Fintype.sum_eq_single (finSumFinEquiv.symm j) fun b hb ↦ by
        simp [permU, hb.symm],
      Matrix.mul_apply, Fintype.sum_eq_single (finSumFinEquiv.symm i) fun a ha ↦ by
        simp [permU, ha.symm]]
    simp [permU, S_mat, S_blk]
  have hΩ_eq : Ω' = permU k r * Ω_blk := by
    ext i c; rw [Matrix.mul_apply, Fintype.sum_eq_single (finSumFinEquiv.symm i) fun j hj ↦ by
      simp [permU, hj.symm]]
    simp [permU, Ω', Ω_blk]
  have hlhs_eq : ‖(1 - (S_mat * Ω').pinvProjLeft) * S_mat‖ ^ 2 =
      (S_blkᵀ * (1 - (S_blk * Ω_blk).pinvProjLeft) * S_blk).trace := by
    have hprod : S_mat * Ω' = permU k s * (S_blk * Ω_blk) := by
      rw [hS_eq, hΩ_eq, Matrix.mul_assoc (permU k s * S_blk), ← Matrix.mul_assoc (permU k r)ᵀ,
        hUtU k r, Matrix.one_mul, Matrix.mul_assoc]
    have hUtU' (d₁ d₂ : ℕ) : (permU d₁ d₂)ᴴ * permU d₁ d₂ = 1 := by
      simpa only [conjTranspose_eq_transpose_of_trivial] using hUtU d₁ d₂
    have hUU' (d₁ d₂ : ℕ) : permU d₁ d₂ * (permU d₁ d₂)ᴴ = 1 := by
      simpa only [conjTranspose_eq_transpose_of_trivial] using hUU d₁ d₂
    rw [show (1 - (S_mat * Ω').pinvProjLeft) * S_mat =
        permU k s * ((1 - (S_blk * Ω_blk).pinvProjLeft) * S_blk) * (permU k r)ᴴ from by
      rw [hprod, one_sub_pinvProjLeft_unitary_mul_left (hUtU' k s) (hUU' k s), hS_eq]
      simp only [conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (permU k s)ᵀ, hUtU k s, Matrix.one_mul],
      frobenius_norm_unitary_mul_left_right (hUtU' k s) (hUtU' k r),
      frob_sq_eq_trace_transpose_mul_self, transpose_mul, transpose_one_sub_pinvProjLeft,
      Matrix.mul_assoc S_blkᵀ, ← Matrix.mul_assoc (1 - (S_blk * Ω_blk).pinvProjLeft),
      one_sub_pinvProjLeft_mul_self, Matrix.mul_assoc]
  have hΩ₁_conj : (Ω₁ * Ω₁ᴴ).PosDef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using hΩ₁
  have hZ : (S_blk * Ω_blk) * (Ω₁.pinv * D₁⁻¹) = fromRows (1 : Matrix (Fin k) (Fin k) ℝ) F := by
    rw [show S_blk * Ω_blk = fromRows (D₁ * Ω₁) (D₂ * Ω₂) from by
        rw [fromBlocks_mul_fromRows]; simp, fromRows_mul]
    exact congrArg₂ fromRows (by rw [Matrix.mul_assoc D₁ Ω₁, ← Matrix.mul_assoc Ω₁,
      ← pinvProjLeft_def Ω₁, (pinv_eq_of_posDef_mul_conjTranspose hΩ₁_conj).2.2.1,
      Matrix.one_mul, mul_nonsing_inv D₁ hD₁_det]) (by simp only [F, Matrix.mul_assoc])
  have hsub_tr : (S_blkᵀ * (1 - (S_blk * Ω_blk).pinvProjLeft) * S_blk).trace ≤
      (S_blkᵀ * fromBlocks (Fᵀ * F) (-Fᵀ) (-F) 1 * S_blk).trace := by
    have hP_le : 1 - (S_blk * Ω_blk).pinvProjLeft ≤
        fromBlocks (Fᵀ * F) (-Fᵀ) (-F) (1 : Matrix (Fin s) (Fin s) ℝ) :=
      (one_sub_pinvProjLeft_le_mul (S_blk * Ω_blk) (Ω₁.pinv * D₁⁻¹)).trans
        (by simpa only [conjTranspose_eq_transpose_of_trivial] using
          hZ ▸ one_sub_pinvProjLeft_fromRows_one_le F)
    have htr := (show (S_blkᵀ * (fromBlocks (Fᵀ * F) (-Fᵀ) (-F) 1 -
        (1 - (S_blk * Ω_blk).pinvProjLeft)) * S_blk).PosSemidef from by
      simpa [conjTranspose_eq_transpose_of_trivial] using
        (Matrix.le_iff.mp hP_le).conjTranspose_mul_mul_same S_blk).trace_nonneg
    rwa [Matrix.mul_sub S_blkᵀ (fromBlocks (Fᵀ * F) (-Fᵀ) (-F) 1) _,
      Matrix.sub_mul _ _ S_blk, Matrix.trace_sub, sub_nonneg] at htr
  have hrhs_tr : (S_blkᵀ * fromBlocks (Fᵀ * F) (-Fᵀ) (-F) 1 * S_blk).trace =
      ‖D₂‖ ^ 2 + ‖D₂ * Ω₂ * Ω₁.pinv‖ ^ 2 := by
    have hFD : F * D₁ = D₂ * Ω₂ * Ω₁.pinv := by
      simp only [F, Matrix.mul_assoc, nonsing_inv_mul D₁ hD₁_det, Matrix.mul_one]
    rw [show S_blkᵀ = fromBlocks D₁ 0 0 D₂ᵀ by
        simp only [S_blk, fromBlocks_transpose, transpose_zero, hD₁_symm],
      fromBlocks_multiply, fromBlocks_multiply]
    simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, Matrix.mul_one]
    rw [show ∀ (A : Matrix (Fin k) (Fin k) ℝ) B C (E : Matrix (Fin r) (Fin r) ℝ),
        (fromBlocks A B C E).trace = A.trace + E.trace from fun _ _ _ _ ↦ by
      simp [Matrix.trace, Matrix.diag],
      show (D₁ * (Fᵀ * F) * D₁).trace = ‖D₂ * Ω₂ * Ω₁.pinv‖ ^ 2 from by
        calc (D₁ * (Fᵀ * F) * D₁).trace = ((F * D₁)ᵀ * (F * D₁)).trace := by
              rw [transpose_mul (M := F) (N := D₁), hD₁_symm]; simp only [Matrix.mul_assoc]
          _ = ‖D₂ * Ω₂ * Ω₁.pinv‖ ^ 2 := by rw [hFD, frob_sq_eq_trace_transpose_mul_self],
      ← frob_sq_eq_trace_transpose_mul_self D₂, add_comm]
  exact hlhs_eq ▸ hsub_tr.trans_eq hrhs_tr

open scoped Matrix.Norms.Frobenius in
private lemma svd_tail_block_decomp {k s r : ℕ} (A : Matrix (Fin (k + s)) (Fin (k + r)) ℝ)
    (hrk : k < A.rank) :
    ∃ (D : FullSVD (k + s) (k + r)) (D₁ : Matrix (Fin k) (Fin k) ℝ) (D₂ : Matrix (Fin s) (Fin r) ℝ),
      D.IsFullSVD A ∧ D₁ᵀ = D₁ ∧ IsUnit D₁ ∧
      D.sigmaMatrix = (fromBlocks D₁ 0 0 D₂).submatrix finSumFinEquiv.symm finSumFinEquiv.symm ∧
      (‖D₂‖ ^ 2 = ‖A - A.truncatedSVD k‖ ^ 2) ∧
      ‖D₂.toEuclideanLin.toContinuousLinearMap‖ ≤ (toEuclideanLin A).singularValues k := by
  let D := canonicalFullSVD A
  have hD_full : D.IsFullSVD A := isFullSVD_canonicalFullSVD A
  have hkm : k < k + s := hrk.trans_le (by simpa [Fintype.card_fin] using A.rank_le_card_height)
  have hkn : k < k + r := hrk.trans_le (by simpa [Fintype.card_fin] using A.rank_le_card_width)
  let i₀ : Fin (min (k + s) (k + r)) := ⟨k, Nat.lt_min.mpr ⟨hkm, hkn⟩⟩
  have hi₀_ne : D.s i₀ ≠ 0 := by
    change D.toThin.s i₀ ≠ 0
    exact ((hD_full.toOrderedThinSVD.singularValues_pos_iff_lt_rank i₀).mpr hrk).ne'
  have hD₁_pos (a : Fin k) : 0 < D.s ⟨a.1, Nat.lt_min.mpr ⟨by omega, by omega⟩⟩ :=
    lt_of_lt_of_le (lt_of_le_of_ne (hD_full.2.2.1 i₀) (Ne.symm hi₀_ne))
      (hD_full.2.2.2.1 (Fin.le_def.mpr a.2.le))
  let D₁ : Matrix (Fin k) (Fin k) ℝ :=
    Matrix.diagonal fun a ↦ D.s ⟨a.1, Nat.lt_min.mpr ⟨by omega, by omega⟩⟩
  let D₂ : Matrix (Fin s) (Fin r) ℝ := Matrix.of fun a b ↦ if hab : (a : ℕ) = (b : ℕ) then
    D.s ⟨k + a.1, Nat.lt_min.mpr ⟨by omega, Nat.add_lt_add_left (hab ▸ b.2) k⟩⟩ else 0
  have hD₁_unit : IsUnit D₁ := isUnit_iff_exists_inv.mpr ⟨Matrix.diagonal fun a ↦
      (D.s ⟨a.1, Nat.lt_min.mpr ⟨by omega, by omega⟩⟩)⁻¹, by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    exact congrArg Matrix.diagonal (funext fun a ↦ mul_inv_cancel₀ (hD₁_pos a).ne')⟩
  have hS_eq : D.sigmaMatrix = (fromBlocks D₁ 0 0 D₂).submatrix
      finSumFinEquiv.symm finSumFinEquiv.symm := by
    ext x y; simp only [FullSVD.sigmaMatrix_apply, Matrix.submatrix_apply]
    by_cases hx : (x : ℕ) < k <;> by_cases hy : (y : ℕ) < k
    · rw [finSumFinEquiv_symm_of_lt hx, finSumFinEquiv_symm_of_lt hy]
      simp only [fromBlocks_apply₁₁, D₁, Matrix.diagonal_apply, Fin.ext_iff]
      by_cases hxy : (x : ℕ) = (y : ℕ) <;> simp [hxy]
    · rw [finSumFinEquiv_symm_of_lt hx, finSumFinEquiv_symm_of_not_lt hy]
      simp only [fromBlocks_apply₁₂, Matrix.zero_apply, dite_eq_right_iff]; omega
    · rw [finSumFinEquiv_symm_of_not_lt hx, finSumFinEquiv_symm_of_lt hy]
      simp only [fromBlocks_apply₂₁, Matrix.zero_apply, dite_eq_right_iff]; omega
    · rw [finSumFinEquiv_symm_of_not_lt hx, finSumFinEquiv_symm_of_not_lt hy]
      simp only [fromBlocks_apply₂₂, D₂, Matrix.of_apply]
      by_cases hxy : (x : ℕ) = (y : ℕ)
      · rw [dite_eq_left hxy, dite_eq_left (by omega : (x : ℕ) - k = (y : ℕ) - k)]
        congr 1; ext; dsimp; omega
      · rw [dite_eq_right hxy, dite_eq_right (by omega : (x : ℕ) - k ≠ (y : ℕ) - k)]
  have hD₂_frob : ‖D₂‖ ^ 2 = ‖A - A.truncatedSVD k‖ ^ 2 := by
    rw [frobenius_norm_sub_truncatedSVD_sq, ← real_inner_self_eq_norm_sq,
      Matrix.frobenius_real_inner_eq_sum_mul]
    simp_rw [show ∀ a : Fin s, ∑ b : Fin r, D₂ a b * D₂ a b =
        if (a : ℕ) < r then (toEuclideanLin A).singularValues (k + a.1) ^ 2 else 0 from fun a ↦ by
      split_ifs with ha
      · rw [Finset.sum_eq_single ⟨a.1, ha⟩ (fun b _ hb ↦ by
            simp [D₂, show (a : ℕ) ≠ (b : ℕ) from fun h ↦ hb (Fin.ext h.symm)])
          (fun h ↦ absurd (Finset.mem_univ _) h)]
        simp [D₂, sq, hD_full.singularValues_eq ⟨k + a.1, Nat.lt_min.mpr ⟨by omega, by omega⟩⟩]
      · exact Finset.sum_eq_zero fun b _ ↦ by simp [D₂, show (a : ℕ) ≠ (b : ℕ) from by omega],
      ← Finset.sum_filter]
    refine Finset.sum_bij (fun a ha ↦ ⟨k + a.1, by
        have := (Finset.mem_filter.mp ha).2; simp only [Fintype.card_fin]; omega⟩)
      (fun a _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩)
      (fun _ _ _ _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
      (fun j hj ↦ ⟨⟨j.1 - k, by
          have := lt_of_lt_of_le j.2 (min_le_right _ _)
          have := (Finset.mem_filter.mp hj).2; simp only [Fintype.card_fin] at *; omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          have := lt_of_lt_of_le j.2 (min_le_left _ _)
          have := (Finset.mem_filter.mp hj).2; simp only [Fintype.card_fin] at *; omega⟩,
        Fin.ext (by have := (Finset.mem_filter.mp hj).2; dsimp; omega)⟩) (fun _ _ ↦ rfl)
  have hD₂_op :
      ‖D₂.toEuclideanLin.toContinuousLinearMap‖ ≤ (toEuclideanLin A).singularValues k := by
    refine ContinuousLinearMap.opNorm_le_bound _ ((toEuclideanLin A).singularValues_nonneg k)
      fun v ↦ (sq_le_sq₀ (norm_nonneg _)
        (mul_nonneg ((toEuclideanLin A).singularValues_nonneg k) (norm_nonneg v))).mp ?_
    rw [EuclideanSpace.real_norm_sq_eq, mul_pow, EuclideanSpace.real_norm_sq_eq]
    change ∑ a : Fin s, (D₂.toEuclideanLin v a) ^ 2 ≤ _
    let c : ℝ := (toEuclideanLin A).singularValues k
    have hrow (a : Fin s) : (D₂.toEuclideanLin v a) ^ 2 ≤
        if h : (a : ℕ) < r then c ^ 2 * v.ofLp ⟨a.1, h⟩ ^ 2 else 0 := by
      change (∑ b : Fin r, D₂ a b * v.ofLp b) ^ 2 ≤ _
      by_cases ha : (a : ℕ) < r
      · rw [dite_eq_left ha, Finset.sum_eq_single ⟨a.1, ha⟩ (fun b _ hb ↦ by
            simp [D₂, show (a : ℕ) ≠ (b : ℕ) from fun h ↦ hb (Fin.ext h.symm)])
            (fun h ↦ absurd (Finset.mem_univ _) h),
          show D₂ a ⟨a.1, ha⟩ = (toEuclideanLin A).singularValues (k + a.1) from by
            simpa [D₂] using hD_full.singularValues_eq
              ⟨k + a.1, Nat.lt_min.mpr ⟨by omega, by omega⟩⟩, mul_pow]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀
          ((toEuclideanLin A).singularValues_nonneg _)
          ((toEuclideanLin A).singularValues_antitone (Nat.le_add_right k a.1)) 2) (sq_nonneg _)
      · rw [dite_eq_right ha, Finset.sum_eq_zero fun b _ ↦ by
          simp [D₂, show (a : ℕ) ≠ (b : ℕ) from by omega], zero_pow two_ne_zero]
    have hsum2 : (∑ a : Fin s, if h : (a : ℕ) < r then c ^ 2 * v.ofLp ⟨a.1, h⟩ ^ 2 else 0) ≤
        ∑ b : Fin r, c ^ 2 * v.ofLp b ^ 2 := by
      calc (∑ a : Fin s, if h : (a : ℕ) < r then c ^ 2 * v.ofLp ⟨a.1, h⟩ ^ 2 else 0)
          = ∑ a ∈ Finset.univ.filter (fun a : Fin s ↦ (a : ℕ) < r),
              if h : (a : ℕ) < r then c ^ 2 * v.ofLp ⟨a.1, h⟩ ^ 2 else 0 :=
            (Finset.sum_filter_of_ne fun a _ hne ↦ by by_contra h; exact hne (dite_eq_right h)).symm
        _ = ∑ b ∈ Finset.univ.filter (fun b : Fin r ↦ (b : ℕ) < s), c ^ 2 * v.ofLp b ^ 2 :=
            Finset.sum_bij (fun a ha ↦ ⟨a.1, (Finset.mem_filter.mp ha).2⟩)
              (fun a ha ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.2⟩)
              (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
              (fun b hb ↦ ⟨⟨b.1, (Finset.mem_filter.mp hb).2⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.2⟩, Fin.ext rfl⟩)
              (fun a ha ↦ by simp [(Finset.mem_filter.mp ha).2])
        _ ≤ ∑ b : Fin r, c ^ 2 * v.ofLp b ^ 2 := Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.filter_subset _ _) fun _ _ _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)
    exact ((Finset.sum_le_sum fun a _ ↦ hrow a).trans hsum2).trans_eq (Finset.mul_sum _ _ _).symm
  exact ⟨D, D₁, D₂, hD_full, diagonal_transpose _, hD₁_unit, hS_eq, hD₂_frob, hD₂_op⟩

end DeterministicAndMeasurability

/-! ### 3. Halko–Martinsson–Tropp Expected Frobenius Approximation Error Bounds -/

section ExpectationBounds

private lemma measurable_trace_inv_sym (k : ℕ) :
    Measurable fun W : selfAdjoint.submodule ℝ (Matrix (Fin k) (Fin k) ℝ) ↦
      (W : Matrix (Fin k) (Fin k) ℝ)⁻¹.trace := by
  have h1 : Measurable fun B : selfAdjoint.submodule ℝ (Matrix (Fin k) (Fin k) ℝ) ↦
      (B : Matrix (Fin k) (Fin k) ℝ).trace :=
    Finset.measurable_sum _ fun i _ ↦ selfAdjoint.measurable_coe_apply i i
  simpa [Function.comp_def, coe_symmetricInv] using h1.comp measurable_symmetricInv

private lemma map_gramSym'_k_add_p (k p : ℕ) :
    (stdGaussianMatrix k (k + p)).map (gramSym' (k := k) (n := k + p)) =
      nonsingularWishartMeasure (p := k) ((k : ℝ) + p) (1 : Matrix (Fin k) (Fin k) ℝ) := by
  have h := map_gramSym'_stdGaussianMatrix_eq_nonsingularWishartMeasure (k := k) (n := k + p)
    (Nat.le_add_right k p)
  rwa [show ((k + p : ℕ) : ℝ) = (k : ℝ) + p by push_cast; ring] at h

private lemma integrable_trace_inv_gramSym' {k p : ℕ} (hp : 2 ≤ p) :
    Integrable (fun Ω₁ : Matrix (Fin k) (Fin (k + p)) ℝ ↦ ((Ω₁ * Ω₁ᵀ)⁻¹).trace)
      (stdGaussianMatrix k (k + p)) := by
  let SymMat := selfAdjoint.submodule ℝ (Matrix (Fin k) (Fin k) ℝ)
  have hpR : (2 : ℝ) ≤ p := by exact_mod_cast hp
  let trL : SymMat →L[ℝ] ℝ :=
    (Matrix.traceLinearMap (Fin k) ℝ ℝ ∘ₗ SymMat.subtype).toContinuousLinearMap
  have hi := trL.integrable_comp (integrable_id_inverseWishartMeasure (p := k)
    (n := (k : ℝ) + p) Matrix.PosDef.one (by linarith))
  rw [inverseWishartMeasure_def, inv_one, integrable_map_measure trL.continuous.aestronglyMeasurable
    measurable_symmetricInv.aemeasurable] at hi
  have htr_w : Integrable (fun W : SymMat ↦ (W : Matrix (Fin k) (Fin k) ℝ)⁻¹.trace)
      ((stdGaussianMatrix k (k + p)).map (gramSym' (k := k) (n := k + p))) := by
    rw [map_gramSym'_k_add_p k p]
    exact hi.congr (ae_of_all _ fun W ↦ by simp [trL, coe_symmetricInv])
  exact ((integrable_map_measure (measurable_trace_inv_sym k).aestronglyMeasurable
    (measurable_gramSym' k (k + p)).aemeasurable).mp htr_w).congr
    (ae_of_all _ fun Ω₁ ↦ by simp [coe_gramSym'])

open scoped Matrix.Norms.Frobenius in
private lemma integrable_and_integral_frobenius_mul_mul_sq_stdGaussianMatrix
    {s r k l : ℕ} (T : Matrix (Fin s) (Fin r) ℝ) (S : Matrix (Fin k) (Fin l) ℝ) :
    Integrable (fun G : Matrix (Fin r) (Fin k) ℝ ↦ ‖T * G * S‖ ^ 2)
      (stdGaussianMatrix r k) ∧
    ∫ G : Matrix (Fin r) (Fin k) ℝ, ‖T * G * S‖ ^ 2 ∂(stdGaussianMatrix r k) =
      ‖T‖ ^ 2 * (Sᵀ * S).trace := by
  have htr_exp (G : Matrix (Fin r) (Fin k) ℝ) : ‖T * G * S‖ ^ 2 = ∑ i : Fin s, ∑ j : Fin l,
      (∑ p : Fin r × Fin k, (T i p.1 * S p.2 j) * G p.1 p.2) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← sq]; congr 1; simp only [Fintype.sum_prod_type, Matrix.mul_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hmem (a : Fin r) (b : Fin k) :
      MemLp (fun G : Matrix (Fin r) (Fin k) ℝ ↦ G a b) 2 (stdGaussianMatrix r k) := by
    simpa [stdGaussianMatrix_def] using
      memLp_apply_matrixNormalMeasure (0 : Matrix (Fin r) (Fin k) ℝ) 1 1 a b 2
  have hint_prod (p q : Fin r × Fin k) :
      Integrable (fun G : Matrix (Fin r) (Fin k) ℝ ↦ G p.1 p.2 * G q.1 q.2)
        (stdGaussianMatrix r k) := (hmem p.1 p.2).integrable_mul (hmem q.1 q.2)
  have hcov (p q : Fin r × Fin k) :
      ∫ G : Matrix (Fin r) (Fin k) ℝ, G p.1 p.2 * G q.1 q.2 ∂(stdGaussianMatrix r k) =
        if p = q then 1 else 0 := by
    have hc := covariance_matrixNormalMeasure (0 : Matrix (Fin r) (Fin k) ℝ)
      Matrix.PosSemidef.one Matrix.PosSemidef.one p.1 q.1 p.2 q.2
    rw [← stdGaussianMatrix_def, covariance_eq_sub (hmem p.1 p.2) (hmem q.1 q.2),
      stdGaussianMatrix_def, integral_apply_matrixNormalMeasure, integral_apply_matrixNormalMeasure]
      at hc
    dsimp only [Pi.mul_apply] at hc; rw [← stdGaussianMatrix_def] at hc
    simp only [Matrix.zero_apply, sub_zero, mul_zero] at hc; rw [hc]
    by_cases hpq : p = q
    · subst hpq; simp
    · simp only [hpq, ↓reduceIte, Matrix.one_apply]
      rcases not_and_or.mp fun ⟨h1, h2⟩ ↦ hpq (Prod.ext h1 h2) with h | h <;> simp [h]
  have hint_lin (i : Fin s) (j : Fin l) :=
    (memLp_finsetSum Finset.univ fun p : Fin r × Fin k ↦ fun _ ↦
      (hmem p.1 p.2).const_mul (T i p.1 * S p.2 j)).integrable_sq
  have hent_int (i : Fin s) (j : Fin l) :
      ∫ G, (∑ p : Fin r × Fin k, (T i p.1 * S p.2 j) * G p.1 p.2) ^ 2 ∂(stdGaussianMatrix r k) =
        (∑ a : Fin r, (T i a) ^ 2) * ∑ b : Fin k, (S b j) ^ 2 := by
    simp_rw [show ∀ G : Matrix (Fin r) (Fin k) ℝ,
        (∑ p : Fin r × Fin k, (T i p.1 * S p.2 j) * G p.1 p.2) ^ 2 =
        ∑ p : Fin r × Fin k, ∑ q : Fin r × Fin k,
          (T i p.1 * S p.2 j) * (T i q.1 * S q.2 j) * (G p.1 p.2 * G q.1 q.2) from fun G ↦ by
      rw [sq, Finset.sum_mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ by ring]
    rw [integral_finsetSum Finset.univ fun p _ ↦ integrable_finsetSum Finset.univ fun q _ ↦
      (hint_prod p q).const_mul _]
    simp_rw [show ∀ p : Fin r × Fin k, ∫ G, (∑ q : Fin r × Fin k, (T i p.1 * S p.2 j) *
          (T i q.1 * S q.2 j) * (G p.1 p.2 * G q.1 q.2)) ∂(stdGaussianMatrix r k) =
        (T i p.1 * S p.2 j) ^ 2 from fun p ↦ by
      rw [integral_finsetSum Finset.univ fun q _ ↦ (hint_prod p q).const_mul _,
        ← Finset.sum_congr rfl fun q _ ↦ by rw [integral_const_mul, hcov],
        Finset.sum_eq_single p (fun q _ hqp ↦ by simp [Ne.symm hqp])
          (fun hp ↦ absurd (Finset.mem_univ p) hp)]
      simp [sq], Fintype.sum_prod_type, mul_pow, ← Finset.mul_sum, ← Finset.sum_mul]
  refine ⟨by simp_rw [htr_exp]; exact integrable_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦ hint_lin i j, ?_⟩
  simp_rw [htr_exp]
  rw [integral_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦
    hint_lin i j]
  simp_rw [integral_finsetSum Finset.univ fun j _ ↦ hint_lin _ j, hent_int, ← Finset.mul_sum,
    ← Finset.sum_mul, frob_sq_eq_trace_transpose_mul_self]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, sq]
  rw [Finset.sum_comm]

open scoped Matrix.Norms.Frobenius in
private lemma integrable_and_integral_frobenius_mul_pinv_sq_fiber {s r k p : ℕ}
    (T : Matrix (Fin s) (Fin r) ℝ) {Ω₁ : Matrix (Fin k) (Fin (k + p)) ℝ}
    (hΩ₁ : (Ω₁ * Ω₁ᵀ).PosDef) :
    Integrable (fun Ω₂ : Matrix (Fin r) (Fin (k + p)) ℝ ↦ ‖T * Ω₂ * Ω₁.pinv‖ ^ 2)
      (stdGaussianMatrix r (k + p)) ∧
    ∫ Ω₂ : Matrix (Fin r) (Fin (k + p)) ℝ, ‖T * Ω₂ * Ω₁.pinv‖ ^ 2
        ∂(stdGaussianMatrix r (k + p)) = ‖T‖ ^ 2 * ((Ω₁ * Ω₁ᵀ)⁻¹).trace := by
  let S : Matrix (Fin k) (Fin k) ℝ := CFC.sqrt (Ω₁ * Ω₁ᵀ)⁻¹
  have hS_symm : Sᵀ = S := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (Ω₁ * Ω₁ᵀ)⁻¹)).isHermitian.eq
  have hmap := map_mul_mul_pinv_stdGaussianMatrix_eq_map_mul_mul_cfcSqrt' T hΩ₁
  have hm {d : ℕ} (M : Matrix (Fin d) (Fin k) ℝ) :
      Measurable (fun X : Matrix (Fin r) (Fin d) ℝ ↦ T * X * M) :=
    ((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const).measurable
  have hφ : Continuous (fun M : Matrix (Fin s) (Fin k) ℝ ↦ ‖M‖ ^ 2) :=
    (continuous_frobenius_norm (m := Fin s) (n := Fin k)).pow 2
  obtain ⟨hint_G, heq_G⟩ := integrable_and_integral_frobenius_mul_mul_sq_stdGaussianMatrix T S
  refine ⟨?_, ?_⟩
  · have hint2 : Integrable ((fun M : Matrix (Fin s) (Fin k) ℝ ↦ ‖M‖ ^ 2) ∘
        fun G : Matrix (Fin r) (Fin k) ℝ ↦ T * G * S) (stdGaussianMatrix r k) := hint_G
    rw [← integrable_map_measure hφ.aestronglyMeasurable (hm S).aemeasurable, ← hmap] at hint2
    exact (integrable_map_measure hφ.aestronglyMeasurable (hm Ω₁.pinv).aemeasurable).mp hint2
  · rw [← integral_map (hm Ω₁.pinv).aemeasurable hφ.aestronglyMeasurable, hmap,
      integral_map (hm S).aemeasurable hφ.aestronglyMeasurable]
    exact heq_G.trans (by rw [hS_symm, CFC.sqrt_mul_sqrt_self _ hΩ₁.inv.posSemidef.nonneg])

open scoped Matrix.Norms.Frobenius in
private lemma measurable_frobenius_mul_pinv_sq {s r k p : ℕ} (T : Matrix (Fin s) (Fin r) ℝ) :
    Measurable fun q : Matrix (Fin k) (Fin (k + p)) ℝ × Matrix (Fin r) (Fin (k + p)) ℝ ↦
      ‖T * q.2 * q.1.pinv‖ ^ 2 :=
  ((continuous_frobenius_norm (m := Fin s) (n := Fin k)).pow 2).measurable.comp
    (TauCeti.measurable_matrix_mul.comp
      (((continuous_const.matrix_mul continuous_id).measurable.comp measurable_snd).prodMk
        (Matrix.measurable_pinv_real.comp measurable_fst)))

open scoped Matrix.Norms.Frobenius in
private lemma integrable_and_integral_frobenius_mul_pinv_sq_prod {s r k p : ℕ} (hp : 2 ≤ p)
    (T : Matrix (Fin s) (Fin r) ℝ) :
    Integrable (fun q : Matrix (Fin k) (Fin (k + p)) ℝ × Matrix (Fin r) (Fin (k + p)) ℝ ↦
        ‖T * q.2 * q.1.pinv‖ ^ 2)
      ((stdGaussianMatrix k (k + p)).prod (stdGaussianMatrix r (k + p))) ∧
    ∫ q : Matrix (Fin k) (Fin (k + p)) ℝ × Matrix (Fin r) (Fin (k + p)) ℝ,
        ‖T * q.2 * q.1.pinv‖ ^ 2
        ∂((stdGaussianMatrix k (k + p)).prod (stdGaussianMatrix r (k + p))) =
      ‖T‖ ^ 2 * ((k : ℝ) / ((p : ℝ) - 1)) := by
  let μ₁ := stdGaussianMatrix k (k + p); let μ₂ := stdGaussianMatrix r (k + p)
  have hm_prod := measurable_frobenius_mul_pinv_sq (k := k) (p := p) T
  have hae_pd := ae_posDef_mul_transpose_stdGaussianMatrix' (k := k) (n := k + p)
    (Nat.le_add_right k p)
  have hint_prod : Integrable (fun q : Matrix (Fin k) (Fin (k + p)) ℝ ×
      Matrix (Fin r) (Fin (k + p)) ℝ ↦ ‖T * q.2 * q.1.pinv‖ ^ 2) (μ₁.prod μ₂) := by
    refine (integrable_prod_iff hm_prod.aestronglyMeasurable).mpr
      ⟨hae_pd.mono fun _ h ↦ (integrable_and_integral_frobenius_mul_pinv_sq_fiber T h).1, ?_⟩
    refine ((integrable_trace_inv_gramSym' hp).const_mul (‖T‖ ^ 2)).mono'
      (hm_prod.norm.stronglyMeasurable.integral_prod_right').aestronglyMeasurable ?_
    filter_upwards [hae_pd] with Ω₁ hΩ₁
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _),
      show (∫ Ω₂, ‖‖T * Ω₂ * Ω₁.pinv‖ ^ 2‖ ∂μ₂) = ∫ Ω₂, ‖T * Ω₂ * Ω₁.pinv‖ ^ 2 ∂μ₂ from
        integral_congr_ae (ae_of_all _ fun _ ↦ Real.norm_of_nonneg (sq_nonneg _)),
      (integrable_and_integral_frobenius_mul_pinv_sq_fiber T hΩ₁).2]
  refine ⟨hint_prod, ?_⟩
  rw [integral_prod _ hint_prod, integral_congr_ae (hae_pd.mono fun _ h ↦
    (integrable_and_integral_frobenius_mul_pinv_sq_fiber T h).2), integral_const_mul]
  let SymMat := selfAdjoint.submodule ℝ (Matrix (Fin k) (Fin k) ℝ)
  have hmap_int := integral_map (μ := μ₁)
    (f := fun W : SymMat ↦ (W : Matrix (Fin k) (Fin k) ℝ)⁻¹.trace)
    (measurable_gramSym' k (k + p)).aemeasurable (measurable_trace_inv_sym k).aestronglyMeasurable
  rw [map_gramSym'_k_add_p k p] at hmap_int
  calc ‖T‖ ^ 2 * ∫ Ω₁, ((Ω₁ * Ω₁ᵀ)⁻¹).trace ∂μ₁
      = ‖T‖ ^ 2 * ∫ Ω₁, ((gramSym' Ω₁ : Matrix (Fin k) (Fin k) ℝ)⁻¹).trace ∂μ₁ := by
          simp only [coe_gramSym']
    _ = ‖T‖ ^ 2 * ((k : ℝ) / ((p : ℝ) - 1)) := by
          rw [← hmap_int, integral_trace_inv_nonsingularWishartMeasure_one k hp]

open scoped Matrix.Norms.Frobenius in
/-- **Halko–Martinsson–Tropp squared Frobenius expectation bound**: for all `k : ℕ`, `2 ≤ p`, and
every `A : Matrix (Fin m) (Fin n) ℝ`, under `Ω ~ stdGaussianMatrix n (k + p)`,
`∫ Ω, ‖(1 - (A * Ω).pinvProjLeft) * A‖ ^ 2 ≤ (1 + k / (p - 1)) * ‖A - A.truncatedSVD k‖ ^ 2`. -/
theorem integral_frobenius_one_sub_pinvProjLeft_mul_sq_le_hmt {m n k p : ℕ} (hp : 2 ≤ p)
    (A : Matrix (Fin m) (Fin n) ℝ) :
    ∫ Ω : Matrix (Fin n) (Fin (k + p)) ℝ, ‖(1 - (A * Ω).pinvProjLeft) * A‖ ^ 2
        ∂(stdGaussianMatrix n (k + p)) ≤
      (1 + (k : ℝ) / ((p : ℝ) - 1)) * ‖A - A.truncatedSVD k‖ ^ 2 := by
  have hpR : (2 : ℝ) ≤ p := by exact_mod_cast hp
  by_cases hk0 : k = 0
  · subst hk0
    simpa [truncatedSVD_zero] using integral_mono
      (integrable_frobenius_one_sub_pinvProjLeft_mul_sq A) (integrable_const (‖A‖ ^ 2)) fun Ω ↦
        pow_le_pow_left₀ (norm_nonneg _) (frobenius_one_sub_pinvProjLeft_mul_le A Ω) 2
  by_cases hrk : A.rank ≤ k
  · rw [integral_eq_zero_of_ae ((ae_frobenius_one_sub_pinvProjLeft_mul_eq_zero_of_rank_le
      (l := k + p) (Nat.le_add_right k p) A hrk).mono fun _ hΩ ↦ by simp [hΩ])]
    exact mul_nonneg (add_nonneg zero_le_one (div_nonneg (Nat.cast_nonneg k) (by linarith)))
      (sq_nonneg _)
  · push Not at hrk
    have hkm : k < m := hrk.trans_le (by simpa [Fintype.card_fin] using A.rank_le_card_height)
    have hkn : k < n := hrk.trans_le (by simpa [Fintype.card_fin] using A.rank_le_card_width)
    obtain ⟨s, rfl⟩ : ∃ s, m = k + s := ⟨m - k, (Nat.add_sub_of_le hkm.le).symm⟩
    obtain ⟨r, rfl⟩ : ∃ r, n = k + r := ⟨n - k, (Nat.add_sub_of_le hkn.le).symm⟩
    obtain ⟨D, D₁, D₂, hD, hD₁_symm, hD₁_unit, hS_eq, hD₂_frob, _⟩ := svd_tail_block_decomp A hrk
    let μn := stdGaussianMatrix (k + r) (k + p)
    let splitFn := fun Ω : Matrix (Fin (k + r)) (Fin (k + p)) ℝ ↦
      ((D.Vᵀ * Ω).submatrix (Fin.castAdd r) id, (D.Vᵀ * Ω).submatrix (Fin.natAdd k) id)
    have hmp := measurePreserving_svd_splitRows (l := k + p) hD.2.1
    have hae_pd : ∀ᵐ Ω ∂μn, ((splitFn Ω).1 * (splitFn Ω).1ᵀ).PosDef :=
      (measurePreserving_fst.comp hmp).quasiMeasurePreserving.ae
        (ae_posDef_mul_transpose_stdGaussianMatrix' (Nat.le_add_right k p))
    obtain ⟨hint_prod, heq_prod⟩ := integrable_and_integral_frobenius_mul_pinv_sq_prod hp D₂
    let f : Matrix (Fin k) (Fin (k + p)) ℝ × Matrix (Fin r) (Fin (k + p)) ℝ → ℝ :=
      fun q ↦ ‖D₂‖ ^ 2 + ‖D₂ * q.2 * q.1.pinv‖ ^ 2
    have hf_int : Integrable f ((stdGaussianMatrix k (k + p)).prod
        (stdGaussianMatrix r (k + p))) := (integrable_const (‖D₂‖ ^ 2)).add hint_prod
    have hpt_ae : ∀ᵐ Ω ∂μn, ‖(1 - (A * Ω).pinvProjLeft) * A‖ ^ 2 ≤ (f ∘ splitFn) Ω := by
      filter_upwards [hae_pd] with Ω hpd
      rw [svd_norm_eq_sigma A hD Ω, fromRows_split_submatrix (D.Vᵀ * Ω), hS_eq]
      exact frobenius_norm_sq_one_sub_pinvProjLeft_mul_sigma_le D₁ hD₁_symm hD₁_unit D₂ hpd _
    calc ∫ Ω, ‖(1 - (A * Ω).pinvProjLeft) * A‖ ^ 2 ∂μn
        ≤ ∫ Ω, (f ∘ splitFn) Ω ∂μn := integral_mono_ae
          (integrable_frobenius_one_sub_pinvProjLeft_mul_sq A)
          (hmp.integrable_comp_of_integrable hf_int) hpt_ae
      _ = ‖D₂‖ ^ 2 + ∫ q, ‖D₂ * q.2 * q.1.pinv‖ ^ 2 ∂((stdGaussianMatrix k (k + p)).prod
            (stdGaussianMatrix r (k + p))) := by
          have hint_eq : ∫ Ω, (f ∘ splitFn) Ω ∂μn = ∫ q, f q ∂((stdGaussianMatrix k (k + p)).prod
              (stdGaussianMatrix r (k + p))) := by
            rw [← hmp.map_eq]; exact (integral_map hmp.measurable.aemeasurable
              (hmp.map_eq.symm ▸ hf_int.aestronglyMeasurable)).symm
          rw [hint_eq]; dsimp only [f]
          rw [integral_add (integrable_const _) hint_prod, integral_const, probReal_univ, one_smul]
      _ = (1 + (k : ℝ) / ((p : ℝ) - 1)) * ‖A - A.truncatedSVD k‖ ^ 2 := by
          rw [heq_prod, hD₂_frob]; ring

open scoped Matrix.Norms.Frobenius in
/-- **Halko–Martinsson–Tropp expected Frobenius error bound**: for all `k : ℕ`, `2 ≤ p`, and
every `A : Matrix (Fin m) (Fin n) ℝ`, under `Ω ~ stdGaussianMatrix n (k + p)`,
`∫ Ω, ‖(1 - (A * Ω).pinvProjLeft) * A‖ ≤ √(1 + k / (p - 1)) * ‖A - A.truncatedSVD k‖`. -/
theorem integral_frobenius_one_sub_pinvProjLeft_mul_le_hmt {m n k p : ℕ} (hp : 2 ≤ p)
    (A : Matrix (Fin m) (Fin n) ℝ) :
    ∫ Ω : Matrix (Fin n) (Fin (k + p)) ℝ, ‖(1 - (A * Ω).pinvProjLeft) * A‖
        ∂(stdGaussianMatrix n (k + p)) ≤
      Real.sqrt (1 + (k : ℝ) / ((p : ℝ) - 1)) * ‖A - A.truncatedSVD k‖ := by
  have hpR : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hv := variance_nonneg (fun Ω : Matrix (Fin n) (Fin (k + p)) ℝ ↦
    ‖(1 - (A * Ω).pinvProjLeft) * A‖) (stdGaussianMatrix n (k + p))
  rw [variance_eq_sub ((memLp_two_iff_integrable_sq_norm
    (measurable_frobenius_one_sub_pinvProjLeft_mul A).aestronglyMeasurable).mpr
    ((integrable_frobenius_one_sub_pinvProjLeft_mul_sq A).congr
      (ae_of_all _ fun Ω ↦ by dsimp only; rw [Real.norm_of_nonneg (norm_nonneg _)])))] at hv
  simp only [Pi.pow_apply] at hv
  have hsq := integral_frobenius_one_sub_pinvProjLeft_mul_sq_le_hmt (k := k) hp A
  have hrhs_sq : (1 + (k : ℝ) / ((p : ℝ) - 1)) * ‖A - A.truncatedSVD k‖ ^ 2 =
      (Real.sqrt (1 + (k : ℝ) / ((p : ℝ) - 1)) * ‖A - A.truncatedSVD k‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (add_nonneg zero_le_one
      (div_nonneg (Nat.cast_nonneg k) (by linarith)))]
  exact (sq_le_sq₀ (integral_nonneg fun _ ↦ norm_nonneg _) (by positivity)).mp (by linarith)

end ExpectationBounds

/-! ### 4. Halko–Martinsson–Tropp Split Frobenius Deviation Tail Bounds -/

section SplitTailBounds

open scoped Matrix.Norms.Frobenius in
private lemma lipschitzWith_frobenius_mul_mul {s r k l : ℕ}
    (T : Matrix (Fin s) (Fin r) ℝ) (S : Matrix (Fin k) (Fin l) ℝ) :
    LipschitzWith (⟨‖T.toEuclideanLin.toContinuousLinearMap‖ *
        ‖S.toEuclideanLin.toContinuousLinearMap‖, by positivity⟩ : ℝ≥0)
      (fun x : EuclideanSpace ℝ (Fin r × Fin k) ↦
        ‖T * (Matrix.of fun i j ↦ x.ofLp (i, j)) * S‖) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  let X : Matrix (Fin r) (Fin k) ℝ := Matrix.of fun i j ↦ x.ofLp (i, j)
  let Y : Matrix (Fin r) (Fin k) ℝ := Matrix.of fun i j ↦ y.ofLp (i, j)
  have hfrob_dist : ‖X - Y‖ = dist x y := by
    rw [dist_eq_norm, EuclideanSpace.norm_eq, frobenius_norm_def, ← Real.sqrt_eq_rpow,
      Fintype.sum_prod_type]; congr 1; simp_rw [Real.rpow_two]; rfl
  have hT : (open scoped Matrix.Norms.L2Operator in ‖T‖) =
      ‖T.toEuclideanLin.toContinuousLinearMap‖ := rfl
  have hS : (open scoped Matrix.Norms.L2Operator in ‖S‖) =
      ‖S.toEuclideanLin.toContinuousLinearMap‖ := rfl
  rw [Real.dist_eq]
  calc |‖T * X * S‖ - ‖T * Y * S‖| ≤ ‖T * X * S - T * Y * S‖ := abs_norm_sub_norm_le _ _
    _ = ‖T * (X - Y) * S‖ := by rw [← Matrix.sub_mul, ← Matrix.mul_sub]
    _ ≤ (open scoped Matrix.Norms.L2Operator in ‖T‖) * ‖(X - Y) * S‖ := by
        rw [Matrix.mul_assoc]; exact frobenius_norm_mul_le_l2_opNorm_mul T ((X - Y) * S)
    _ ≤ (open scoped Matrix.Norms.L2Operator in ‖T‖) *
          (‖X - Y‖ * (open scoped Matrix.Norms.L2Operator in ‖S‖)) :=
        mul_le_mul_of_nonneg_left (frobenius_norm_mul_le_mul_l2_opNorm (X - Y) S)
          (by rw [hT]; exact norm_nonneg _)
    _ = (‖T.toEuclideanLin.toContinuousLinearMap‖ *
          ‖S.toEuclideanLin.toContinuousLinearMap‖) * dist x y := by rw [hfrob_dist, hT, hS]; ring

open scoped Matrix.Norms.Frobenius in
private lemma measureReal_frobenius_mul_mul_stdGaussianMatrix_gt_le {s r k l : ℕ}
    (T : Matrix (Fin s) (Fin r) ℝ) (S : Matrix (Fin k) (Fin l) ℝ) {u : ℝ} (hu : 0 ≤ u) :
    (stdGaussianMatrix r k).real {G : Matrix (Fin r) (Fin k) ℝ | Real.sqrt (Sᵀ * S).trace * ‖T‖ +
          u * ‖S.toEuclideanLin.toContinuousLinearMap‖ *
            ‖T.toEuclideanLin.toContinuousLinearMap‖ < ‖T * G * S‖} ≤ Real.exp (-u ^ 2 / 2) := by
  let tOp : ℝ := ‖T.toEuclideanLin.toContinuousLinearMap‖
  let sOp : ℝ := ‖S.toEuclideanLin.toContinuousLinearMap‖
  let K : ℝ≥0 := ⟨tOp * sOp, by positivity⟩
  let g : EuclideanSpace ℝ (Fin r × Fin k) → ℝ := fun x ↦
    ‖T * (Matrix.of fun i j ↦ x.ofLp (i, j)) * S‖
  have hlip : LipschitzWith K g := lipschitzWith_frobenius_mul_mul T S
  have hStr_nn : 0 ≤ (Sᵀ * S).trace := by
    rw [← frob_sq_eq_trace_transpose_mul_self]; exact sq_nonneg _
  set τ : ℝ := Real.sqrt (Sᵀ * S).trace * ‖T‖ + u * sOp * tOp
  by_cases hK : (K : ℝ) = 0
  · have hzero (G : Matrix (Fin r) (Fin k) ℝ) : ‖T * G * S‖ = 0 := by
      have hle : ‖T * G * S‖ ≤ (K : ℝ) * ‖G‖ := by
        rw [Matrix.mul_assoc]
        exact (frobenius_norm_mul_le_l2_opNorm_mul T (G * S)).trans
          ((mul_le_mul_of_nonneg_left (frobenius_norm_mul_le_mul_l2_opNorm G S)
            (norm_nonneg _)).trans_eq (by change tOp * (‖G‖ * sOp) = (tOp * sOp) * ‖G‖; ring))
      rw [hK, zero_mul] at hle; exact le_antisymm hle (norm_nonneg _)
    rw [show {G : Matrix (Fin r) (Fin k) ℝ | τ < ‖T * G * S‖} = ∅ from by
      ext G; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt, hzero G]
      dsimp only [τ, tOp, sOp]; positivity, measureReal_empty]
    exact (Real.exp_pos _).le
  · have hKpos : 0 < (K : ℝ) := lt_of_le_of_ne K.coe_nonneg (Ne.symm hK)
    have hmp := measurePreserving_toEuclidean_stdGaussianMatrix r k
    obtain ⟨hint_sq, heq_sq⟩ := integrable_and_integral_frobenius_mul_mul_sq_stdGaussianMatrix T S
    have hcont_G : Continuous (fun G : Matrix (Fin r) (Fin k) ℝ ↦ ‖T * G * S‖) :=
      (continuous_frobenius_norm (m := Fin s) (n := Fin l)).comp
        ((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const)
    have hv := variance_nonneg (fun G : Matrix (Fin r) (Fin k) ℝ ↦ ‖T * G * S‖)
      (stdGaussianMatrix r k)
    rw [variance_eq_sub ((memLp_two_iff_integrable_sq_norm hcont_G.aestronglyMeasurable).mpr
      (hint_sq.congr (ae_of_all _ fun _ ↦ by
        dsimp only; rw [Real.norm_of_nonneg (norm_nonneg _)])))] at hv
    simp only [Pi.pow_apply] at hv
    have hmean_le : ∫ y, g y ∂stdGaussian (EuclideanSpace ℝ (Fin r × Fin k)) ≤
        Real.sqrt (Sᵀ * S).trace * ‖T‖ := by
      rw [← hmp.map_eq,
        integral_map hmp.measurable.aemeasurable hlip.continuous.aestronglyMeasurable]
      change ∫ G, ‖T * G * S‖ ∂(stdGaussianMatrix r k) ≤ _
      exact (sq_le_sq₀ (integral_nonneg fun _ ↦ norm_nonneg _) (by positivity)).mp (by
        rw [mul_pow, Real.sq_sqrt hStr_nn, mul_comm (Sᵀ * S).trace]; linarith)
    let fE := fun G : Matrix (Fin r) (Fin k) ℝ ↦ WithLp.toLp 2 fun p : Fin r × Fin k ↦ G p.1 p.2
    let E₀ := {x : EuclideanSpace ℝ (Fin r × Fin k) |
      u * (K : ℝ) ≤ g x - ∫ y, g y ∂stdGaussian (EuclideanSpace ℝ (Fin r × Fin k))}
    have hsub : {G : Matrix (Fin r) (Fin k) ℝ | τ < ‖T * G * S‖} ⊆ fE ⁻¹' E₀ := by
      intro G hG; simp only [Set.mem_ofPred_eq, Set.mem_preimage, E₀] at hG ⊢
      have hK_eq : u * (K : ℝ) = u * sOp * tOp := by change u * (tOp * sOp) = _; ring
      have hgG : g (fE G) = ‖T * G * S‖ := rfl
      linarith
    have hms : MeasurableSet E₀ :=
      measurableSet_le measurable_const (hlip.continuous.measurable.sub_const _)
    calc (stdGaussianMatrix r k).real {G | τ < ‖T * G * S‖}
        ≤ (stdGaussian (EuclideanSpace ℝ (Fin r × Fin k))).real E₀ :=
          (measureReal_mono hsub).trans_eq
            (by rw [Measure.real, Measure.real, ← Measure.map_apply hmp.measurable hms, hmp.map_eq])
      _ ≤ Real.exp (-(u * (K : ℝ)) ^ 2 / (2 * (K : ℝ) ^ 2)) :=
          measureReal_stdGaussian_sub_integral_ge_le_of_lipschitzWith hlip (mul_nonneg hu hKpos.le)
      _ = Real.exp (-u ^ 2 / 2) := by congr 1; field_simp [hKpos.ne']

private lemma measureReal_wishart_goodEvent_compl_le {k p : ℕ} (hk : 1 ≤ k) (hp : 4 ≤ p)
    {t : ℝ} (ht : 1 ≤ t) :
    let cF : ℝ := t * Real.sqrt (3 * (k : ℝ) / ((p : ℝ) + 1))
    let cOp : ℝ := t * (Real.exp 1 * Real.sqrt ((k : ℝ) + p) / ((p : ℝ) + 1))
    let E : Set (Matrix (Fin k) (Fin (k + p)) ℝ) :=
      {Ω₁ | (Ω₁ * Ω₁ᵀ).PosDef ∧ Real.sqrt ((Ω₁ * Ω₁ᵀ)⁻¹).trace ≤ cF ∧
        (Real.sqrt (wishartMinEigenvalue (gramSym' Ω₁)))⁻¹ ≤ cOp}
    MeasurableSet E ∧ (stdGaussianMatrix k (k + p)).real Eᶜ ≤ 2 * t ^ (-(p : ℝ)) := by
  intro cF cOp E
  have ht0 : 0 < t := zero_lt_one.trans_le ht
  have hcOp_pos : 0 < cOp := by positivity
  let SymMat := selfAdjoint.submodule ℝ (Matrix (Fin k) (Fin k) ℝ)
  let S_E : Set SymMat := {W | (W : Matrix (Fin k) (Fin k) ℝ).PosDef ∧
    Real.sqrt (W : Matrix (Fin k) (Fin k) ℝ)⁻¹.trace ≤ cF ∧
    (Real.sqrt (wishartMinEigenvalue W))⁻¹ ≤ cOp}
  let S_F : Set SymMat := {W | cF < Real.sqrt (W : Matrix (Fin k) (Fin k) ℝ)⁻¹.trace}
  let S_op : Set SymMat := {W | (W : Matrix (Fin k) (Fin k) ℝ).PosDef ∧
    wishartMinEigenvalue W < (((p : ℝ) + 1) / (t * Real.exp 1 * Real.sqrt ((k : ℝ) + p))) ^ 2}
  have hE_meas : MeasurableSet E := by
    rw [show E = gramSym' ⁻¹' S_E from by
      ext Ω₁
      change ((Ω₁ * Ω₁ᵀ).PosDef ∧ Real.sqrt ((Ω₁ * Ω₁ᵀ)⁻¹).trace ≤ cF ∧ _) ↔
        ((gramSym' Ω₁ : Matrix (Fin k) (Fin k) ℝ).PosDef ∧
          Real.sqrt (gramSym' Ω₁ : Matrix (Fin k) (Fin k) ℝ)⁻¹.trace ≤ cF ∧ _)
      rw [coe_gramSym']]
    exact ((isOpen_posDefMatrix k).measurableSet.inter
      ((measurableSet_le (measurable_trace_inv_sym k).sqrt measurable_const).inter
        (measurableSet_le (measurable_wishartMinEigenvalue k).sqrt.inv measurable_const))).preimage
      (measurable_gramSym' k (k + p))
  refine ⟨hE_meas, ?_⟩
  let μ₁ := stdGaussianMatrix k (k + p)
  let B_pd : Set (Matrix (Fin k) (Fin (k + p)) ℝ) := {Ω₁ | ¬ (Ω₁ * Ω₁ᵀ).PosDef}
  let B_F : Set (Matrix (Fin k) (Fin (k + p)) ℝ) := gramSym' ⁻¹' S_F
  let B_op : Set (Matrix (Fin k) (Fin (k + p)) ℝ) := gramSym' ⁻¹' S_op
  have hE_compl : Eᶜ ⊆ B_pd ∪ B_F ∪ B_op := fun Ω₁ hΩ₁ ↦ by
    by_cases hpd : (Ω₁ * Ω₁ᵀ).PosDef
    · by_cases hF : cF < Real.sqrt ((Ω₁ * Ω₁ᵀ)⁻¹).trace
      · exact Or.inl (Or.inr (by
          change cF < Real.sqrt (gramSym' Ω₁ : Matrix (Fin k) (Fin k) ℝ)⁻¹.trace
          rwa [coe_gramSym']))
      · right; refine ⟨by
          change (gramSym' Ω₁ : Matrix (Fin k) (Fin k) ℝ).PosDef; rwa [coe_gramSym'], ?_⟩
        have hnot : ¬ (Real.sqrt (wishartMinEigenvalue (gramSym' Ω₁)))⁻¹ ≤ cOp := fun h ↦
          hΩ₁ ⟨hpd, le_of_not_gt hF, h⟩
        have hmin_pos : 0 < wishartMinEigenvalue (gramSym' Ω₁) := by
          obtain ⟨k', hk'⟩ := Nat.exists_eq_add_of_le' hk; subst hk'
          exact wishartMinEigenvalue_pos (by simpa [coe_gramSym'] using hpd)
        have hpos := Real.sqrt_pos.mpr hmin_pos
        have hsq : wishartMinEigenvalue (gramSym' Ω₁) < (cOp⁻¹) ^ 2 := by
          have := pow_lt_pow_left₀ ((lt_inv_comm₀ hcOp_pos hpos).mp (lt_of_not_ge hnot))
            hpos.le two_ne_zero
          rwa [Real.sq_sqrt hmin_pos.le] at this
        rwa [show cOp⁻¹ = ((p : ℝ) + 1) / (t * Real.exp 1 * Real.sqrt ((k : ℝ) + p)) from by
          simp only [cOp]; field_simp [ht0.ne', (Real.exp_pos 1).ne',
            (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < (k : ℝ) + p)).ne']] at hsq
    · exact Or.inl (Or.inl hpd)
  have hmap := map_gramSym'_k_add_p k p
  have hB_pd_zero : μ₁.real B_pd = 0 := by
    rw [Measure.real, ae_iff.mp (ae_posDef_mul_transpose_stdGaussianMatrix' (k := k)
      (n := k + p) (Nat.le_add_right k p)), ENNReal.toReal_zero]
  have hB_F_le : μ₁.real B_F ≤ t ^ (-(p : ℝ)) := by
    rw [Measure.real, ← Measure.map_apply (measurable_gramSym' k (k + p))
        (measurableSet_lt measurable_const (measurable_trace_inv_sym k).sqrt), hmap]
    exact measureReal_sqrt_trace_inv_gt_nonsingularWishartMeasure hk hp ht0
  have hB_op_le : μ₁.real B_op ≤ t ^ (-(p : ℝ)) := by
    have hms : MeasurableSet S_op := (isOpen_posDefMatrix k).measurableSet.inter
      (measurableSet_lt (measurable_wishartMinEigenvalue k) measurable_const)
    rw [Measure.real, ← Measure.map_apply (measurable_gramSym' k (k + p)) hms, hmap]
    exact (measureReal_minEigenvalue_lt_nonsingularWishartMeasure (p := p) hk ht0).trans
      (Real.rpow_le_rpow_of_exponent_le ht (by linarith))
  exact (measureReal_mono hE_compl).trans ((measureReal_union_le (μ := μ₁) (B_pd ∪ B_F) B_op).trans
    (by linarith [measureReal_union_le (μ := μ₁) B_pd B_F]))

open scoped Matrix.Norms.Frobenius in
/-- **Halko–Martinsson–Tropp split Frobenius deviation tail bound**: for all `k : ℕ`, `4 ≤ p`,
`1 ≤ t`, `0 ≤ u`, and every `A : Matrix (Fin m) (Fin n) ℝ`, under
`Ω ~ stdGaussianMatrix n (k + p)`,
`P(‖(1 - (A * Ω).pinvProjLeft) * A‖_F > (1 + t √(3k / (p + 1))) ‖A - A_k‖_F + u t (e √(k + p) /
(p + 1)) σ_k) ≤ 2 t ^ (-p) + exp (-u ^ 2 / 2)`. -/
theorem measureReal_frobenius_one_sub_pinvProjLeft_mul_gt_le_hmt_split
    {m n k p : ℕ} (hp : 4 ≤ p) (A : Matrix (Fin m) (Fin n) ℝ)
    {t u : ℝ} (ht : 1 ≤ t) (hu : 0 ≤ u) :
    (stdGaussianMatrix n (k + p)).real
        {Ω : Matrix (Fin n) (Fin (k + p)) ℝ |
          (1 + t * Real.sqrt (3 * (k : ℝ) / ((p : ℝ) + 1))) * ‖A - A.truncatedSVD k‖ +
              u * t * (Real.exp 1 * Real.sqrt ((k : ℝ) + p) / ((p : ℝ) + 1)) *
                (toEuclideanLin A).singularValues k <
            ‖(1 - (A * Ω).pinvProjLeft) * A‖} ≤
      2 * t ^ (-(p : ℝ)) + Real.exp (-u ^ 2 / 2) := by
  have ht0 : 0 < t := zero_lt_one.trans_le ht
  by_cases hk0 : k = 0
  · subst hk0
    rw [show {Ω : Matrix (Fin n) (Fin (0 + p)) ℝ |
        (1 + t * Real.sqrt (3 * ((0 : ℕ) : ℝ) / ((p : ℝ) + 1))) * ‖A - A.truncatedSVD 0‖ +
            u * t * (Real.exp 1 * Real.sqrt (((0 : ℕ) : ℝ) + p) / ((p : ℝ) + 1)) *
              (toEuclideanLin A).singularValues 0 < ‖(1 - (A * Ω).pinvProjLeft) * A‖} = ∅ from by
      ext Ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
      have h0 : (1 + t * Real.sqrt (3 * ((0 : ℕ) : ℝ) / ((p : ℝ) + 1))) *
            ‖A - A.truncatedSVD 0‖ = ‖A‖ := by simp [truncatedSVD_zero]
      have htail : 0 ≤ u * t * (Real.exp 1 * Real.sqrt (((0 : ℕ) : ℝ) + p) / ((p : ℝ) + 1)) *
          (toEuclideanLin A).singularValues 0 := mul_nonneg (by positivity)
        ((toEuclideanLin A).singularValues_nonneg 0)
      linarith [frobenius_one_sub_pinvProjLeft_mul_le A Ω], measureReal_empty]
    positivity
  have hk : 1 ≤ k := Nat.pos_of_ne_zero hk0
  by_cases hrk : A.rank ≤ k
  · have hae := ae_frobenius_one_sub_pinvProjLeft_mul_eq_zero_of_rank_le
      (l := k + p) (Nat.le_add_right k p) A hrk
    have hthr : 0 ≤ (1 + t * Real.sqrt (3 * (k : ℝ) / ((p : ℝ) + 1))) * ‖A - A.truncatedSVD k‖ +
        u * t * (Real.exp 1 * Real.sqrt ((k : ℝ) + p) / ((p : ℝ) + 1)) *
          (toEuclideanLin A).singularValues k :=
      add_nonneg (by positivity) (mul_nonneg (by positivity)
        ((toEuclideanLin A).singularValues_nonneg k))
    have hsub : {Ω : Matrix (Fin n) (Fin (k + p)) ℝ | (1 + t * Real.sqrt (3 * (k : ℝ) /
          ((p : ℝ) + 1))) * ‖A - A.truncatedSVD k‖ + u * t * (Real.exp 1 * Real.sqrt ((k : ℝ) + p) /
          ((p : ℝ) + 1)) * (toEuclideanLin A).singularValues k <
        ‖(1 - (A * Ω).pinvProjLeft) * A‖} ⊆ {Ω | ‖(1 - (A * Ω).pinvProjLeft) * A‖ ≠ 0} :=
      fun Ω (hΩ : _ < _) h0 ↦ by rw [h0] at hΩ; linarith
    exact (measureReal_mono hsub).trans
      (by rw [Measure.real, ae_iff.mp hae, ENNReal.toReal_zero]; positivity)
  · push Not at hrk
    have hkm : k < m := hrk.trans_le (by simpa [Fintype.card_fin] using A.rank_le_card_height)
    have hkn : k < n := hrk.trans_le (by simpa [Fintype.card_fin] using A.rank_le_card_width)
    obtain ⟨s, rfl⟩ : ∃ s, m = k + s := ⟨m - k, (Nat.add_sub_of_le hkm.le).symm⟩
    obtain ⟨r, rfl⟩ : ∃ r, n = k + r := ⟨n - k, (Nat.add_sub_of_le hkn.le).symm⟩
    obtain ⟨D, D₁, D₂, hD, hD₁_symm, hD₁_unit, hS_eq, hD₂_frob, hD₂_op⟩ :=
      svd_tail_block_decomp A hrk
    have hD₂_norm : ‖D₂‖ = ‖A - A.truncatedSVD k‖ :=
      (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hD₂_frob
    let μn := stdGaussianMatrix (k + r) (k + p)
    let μ₁ := stdGaussianMatrix k (k + p); let μ₂ := stdGaussianMatrix r (k + p)
    set cF : ℝ := t * Real.sqrt (3 * (k : ℝ) / ((p : ℝ) + 1))
    set cOp : ℝ := t * (Real.exp 1 * Real.sqrt ((k : ℝ) + p) / ((p : ℝ) + 1))
    set τ : ℝ := (1 + cF) * ‖A - A.truncatedSVD k‖ +
      u * cOp * (toEuclideanLin A).singularValues k
    have hcOp_pos : 0 < cOp := by positivity
    have hτ_nn : 0 ≤ τ := add_nonneg (mul_nonneg (by positivity) (norm_nonneg _))
      (mul_nonneg (mul_nonneg hu hcOp_pos.le) ((toEuclideanLin A).singularValues_nonneg k))
    obtain ⟨hE_meas, hEc_le⟩ := measureReal_wishart_goodEvent_compl_le hk hp ht
    let E : Set (Matrix (Fin k) (Fin (k + p)) ℝ) :=
      {Ω₁ | (Ω₁ * Ω₁ᵀ).PosDef ∧ Real.sqrt ((Ω₁ * Ω₁ᵀ)⁻¹).trace ≤ cF ∧
        (Real.sqrt (wishartMinEigenvalue (gramSym' Ω₁)))⁻¹ ≤ cOp}
    let B_prod : Set (Matrix (Fin k) (Fin (k + p)) ℝ × Matrix (Fin r) (Fin (k + p)) ℝ) :=
      {q | τ ^ 2 < ‖D₂‖ ^ 2 + ‖D₂ * q.2 * q.1.pinv‖ ^ 2}
    have hB_meas : MeasurableSet B_prod := measurableSet_lt measurable_const
      (measurable_const.add (measurable_frobenius_mul_pinv_sq (k := k) (p := p) D₂))
    let splitFn := fun Ω : Matrix (Fin (k + r)) (Fin (k + p)) ℝ ↦
      ((D.Vᵀ * Ω).submatrix (Fin.castAdd r) id, (D.Vᵀ * Ω).submatrix (Fin.natAdd k) id)
    have hmp := measurePreserving_svd_splitRows (l := k + p) hD.2.1
    have hae_pd : ∀ᵐ Ω ∂μn, ((splitFn Ω).1 * (splitFn Ω).1ᵀ).PosDef :=
      (measurePreserving_fst.comp hmp).quasiMeasurePreserving.ae
        (ae_posDef_mul_transpose_stdGaussianMatrix' (Nat.le_add_right k p))
    have hsub_ev : {Ω : Matrix (Fin (k + r)) (Fin (k + p)) ℝ |
          τ < ‖(1 - (A * Ω).pinvProjLeft) * A‖} ⊆
        {Ω | ¬ ((splitFn Ω).1 * (splitFn Ω).1ᵀ).PosDef} ∪ splitFn ⁻¹' B_prod := by
      intro Ω (hΩ : τ < _); by_cases hpd : ((splitFn Ω).1 * (splitFn Ω).1ᵀ).PosDef
      · right; have hsq := pow_lt_pow_left₀ hΩ hτ_nn two_ne_zero
        rw [svd_norm_eq_sigma A hD Ω, fromRows_split_submatrix (D.Vᵀ * Ω), hS_eq] at hsq
        exact hsq.trans_le (frobenius_norm_sq_one_sub_pinvProjLeft_mul_sigma_le
          D₁ hD₁_symm hD₁_unit D₂ hpd _)
      · exact Or.inl hpd
    have hslice_le : ∀ Ω₁ ∈ E, μ₂ (Prod.mk Ω₁ ⁻¹' B_prod) ≤
        ENNReal.ofReal (Real.exp (-u ^ 2 / 2)) := by
      intro Ω₁ ⟨hpd, hF_le, hop_le⟩
      let S : Matrix (Fin k) (Fin k) ℝ := CFC.sqrt (Ω₁ * Ω₁ᵀ)⁻¹
      have hS_symm : Sᵀ = S := by
        simpa only [conjTranspose_eq_transpose_of_trivial] using
          (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (Ω₁ * Ω₁ᵀ)⁻¹)).isHermitian.eq
      have hS_tr : Real.sqrt (Sᵀ * S).trace ≤ cF := by
        rwa [hS_symm, CFC.sqrt_mul_sqrt_self _ hpd.inv.posSemidef.nonneg]
      have hS_op : ‖S.toEuclideanLin.toContinuousLinearMap‖ ≤ cOp := by
        have hpd_g : (gramSym' Ω₁ : Matrix (Fin k) (Fin k) ℝ).PosDef := by
          rw [coe_gramSym']; exact hpd
        have h := l2_opNorm_cfcSqrt_inv_le' hk hpd_g
        rw [coe_gramSym'] at h
        exact h.trans hop_le
      set τ_tail : ℝ := cF * ‖D₂‖ + u * cOp * (toEuclideanLin A).singularValues k
      let U : Set (Matrix (Fin s) (Fin k) ℝ) := {M | τ_tail < ‖M‖}
      have hU_meas : MeasurableSet U := measurableSet_lt measurable_const
        (continuous_frobenius_norm (m := Fin s) (n := Fin k)).measurable
      have hm {d : ℕ} (M : Matrix (Fin d) (Fin k) ℝ) :
          Measurable (fun X : Matrix (Fin r) (Fin d) ℝ ↦ D₂ * X * M) :=
        ((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const).measurable
      have hthr_le : Real.sqrt (Sᵀ * S).trace * ‖D₂‖ +
          u * ‖S.toEuclideanLin.toContinuousLinearMap‖ *
            ‖D₂.toEuclideanLin.toContinuousLinearMap‖ ≤ τ_tail :=
        add_le_add (mul_le_mul_of_nonneg_right hS_tr (norm_nonneg _)) (mul_le_mul
          (mul_le_mul_of_nonneg_left hS_op hu) hD₂_op (norm_nonneg _) (mul_nonneg hu hcOp_pos.le))
      calc μ₂ (Prod.mk Ω₁ ⁻¹' B_prod)
          ≤ μ₂ ((fun Ω₂ ↦ D₂ * Ω₂ * Ω₁.pinv) ⁻¹' U) := measure_mono fun Ω₂ hΩ₂ ↦ by
            simp only [Set.mem_preimage, Set.mem_ofPred_eq, B_prod, U] at hΩ₂ ⊢
            have hadd_sq : ‖D₂‖ ^ 2 + ‖D₂ * Ω₂ * Ω₁.pinv‖ ^ 2 ≤
                (‖D₂‖ + ‖D₂ * Ω₂ * Ω₁.pinv‖) ^ 2 := by
              rw [add_sq]; nlinarith [norm_nonneg D₂, norm_nonneg (D₂ * Ω₂ * Ω₁.pinv)]
            have hlt := lt_of_pow_lt_pow_left₀ 2 (add_nonneg (norm_nonneg _) (norm_nonneg _))
              (hΩ₂.trans_le hadd_sq)
            have hτ_eq : τ = ‖D₂‖ + τ_tail := by dsimp only [τ, τ_tail]; rw [hD₂_norm]; ring
            linarith
        _ = ENNReal.ofReal ((stdGaussianMatrix r k).real ((fun G ↦ D₂ * G * S) ⁻¹' U)) := by
            rw [← Measure.map_apply (hm Ω₁.pinv) hU_meas,
              map_mul_mul_pinv_stdGaussianMatrix_eq_map_mul_mul_cfcSqrt' D₂ hpd,
              Measure.map_apply (hm S) hU_meas, Measure.real,
              ENNReal.ofReal_toReal (measure_ne_top _ _)]
        _ ≤ ENNReal.ofReal (Real.exp (-u ^ 2 / 2)) := ENNReal.ofReal_le_ofReal
            ((measureReal_mono fun _ hG ↦ lt_of_le_of_lt hthr_le hG).trans
              (measureReal_frobenius_mul_mul_stdGaussianMatrix_gt_le D₂ S hu))
    have hgood_le : (μ₁.prod μ₂).real (B_prod ∩ (E ×ˢ Set.univ)) ≤ Real.exp (-u ^ 2 / 2) :=
      ((ENNReal.toReal_le_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).mpr (by
        rw [Measure.prod_apply (hB_meas.inter (hE_meas.prod MeasurableSet.univ))]
        calc ∫⁻ Ω₁, μ₂ (Prod.mk Ω₁ ⁻¹' (B_prod ∩ (E ×ˢ Set.univ))) ∂μ₁
            ≤ ∫⁻ _Ω₁, ENNReal.ofReal (Real.exp (-u ^ 2 / 2)) ∂μ₁ := lintegral_mono fun Ω₁ ↦ by
              by_cases hΩ₁ : Ω₁ ∈ E
              · rw [show Prod.mk Ω₁ ⁻¹' (B_prod ∩ (E ×ˢ Set.univ)) = Prod.mk Ω₁ ⁻¹' B_prod by
                  ext Ω₂; simp [hΩ₁]]; exact hslice_le Ω₁ hΩ₁
              · rw [show Prod.mk Ω₁ ⁻¹' (B_prod ∩ (E ×ˢ Set.univ)) = ∅ by ext Ω₂; simp [hΩ₁],
                  measure_empty]; exact zero_le
          _ = ENNReal.ofReal (Real.exp (-u ^ 2 / 2)) := by
              rw [lintegral_const, measure_univ, mul_one])).trans_eq
        (ENNReal.toReal_ofReal (Real.exp_nonneg _))
    have hB_le : (μ₁.prod μ₂).real B_prod ≤ 2 * t ^ (-(p : ℝ)) + Real.exp (-u ^ 2 / 2) :=
      (measureReal_mono fun q hq ↦ by
        by_cases hq1 : q.1 ∈ E <;> [exact Or.inr ⟨hq, hq1, trivial⟩; exact Or.inl ⟨hq1, trivial⟩] :
          (μ₁.prod μ₂).real B_prod ≤ (μ₁.prod μ₂).real ((Eᶜ ×ˢ Set.univ) ∪ (B_prod ∩
            (E ×ˢ Set.univ)))).trans ((measureReal_union_le _ _).trans (add_le_add (by
        rw [Measure.real, Measure.prod_prod, measure_univ, mul_one]; exact hEc_le) hgood_le))
    rw [show (stdGaussianMatrix (k + r) (k + p)).real {Ω | (1 + cF) * ‖A - A.truncatedSVD k‖ +
          u * t * (Real.exp 1 * Real.sqrt ((k : ℝ) + p) / ((p : ℝ) + 1)) *
            (toEuclideanLin A).singularValues k < ‖(1 - (A * Ω).pinvProjLeft) * A‖} =
        μn.real {Ω | τ < ‖(1 - (A * Ω).pinvProjLeft) * A‖} from by
      congr 1; ext Ω; dsimp only [τ, cOp, Set.mem_ofPred_eq]; ring_nf]
    have hpd0 : μn.real {Ω | ¬ ((splitFn Ω).1 * (splitFn Ω).1ᵀ).PosDef} = 0 := by
      rw [Measure.real, ae_iff.mp hae_pd, ENNReal.toReal_zero]
    have hmap_B : μn.real (splitFn ⁻¹' B_prod) = (μ₁.prod μ₂).real B_prod := by
      rw [Measure.real, Measure.real, ← Measure.map_apply hmp.measurable hB_meas, hmp.map_eq]
    linarith [measureReal_mono (μ := μn) hsub_ev, measureReal_union_le (μ := μn)
      {Ω | ¬ ((splitFn Ω).1 * (splitFn Ω).1ᵀ).PosDef} (splitFn ⁻¹' B_prod)]

open scoped Matrix.Norms.Frobenius in
/-- **Complementary high-probability Halko–Martinsson–Tropp split Frobenius bound**. -/
theorem measureReal_frobenius_one_sub_pinvProjLeft_mul_le_ge_hmt_split
    {m n k p : ℕ} (hp : 4 ≤ p) (A : Matrix (Fin m) (Fin n) ℝ)
    {t u : ℝ} (ht : 1 ≤ t) (hu : 0 ≤ u) :
    1 - 2 * t ^ (-(p : ℝ)) - Real.exp (-u ^ 2 / 2) ≤
      (stdGaussianMatrix n (k + p)).real {Ω : Matrix (Fin n) (Fin (k + p)) ℝ |
        ‖(1 - (A * Ω).pinvProjLeft) * A‖ ≤
          (1 + t * Real.sqrt (3 * (k : ℝ) / ((p : ℝ) + 1))) * ‖A - A.truncatedSVD k‖ +
            u * t * (Real.exp 1 * Real.sqrt ((k : ℝ) + p) / ((p : ℝ) + 1)) *
              (toEuclideanLin A).singularValues k} := by
  let c : ℝ := (1 + t * Real.sqrt (3 * (k : ℝ) / ((p : ℝ) + 1))) * ‖A - A.truncatedSVD k‖ +
    u * t * (Real.exp 1 * Real.sqrt ((k : ℝ) + p) / ((p : ℝ) + 1)) *
      (toEuclideanLin A).singularValues k
  have hms : MeasurableSet {Ω : Matrix (Fin n) (Fin (k + p)) ℝ |
      c < ‖(1 - (A * Ω).pinvProjLeft) * A‖} :=
    measurableSet_lt measurable_const (measurable_frobenius_one_sub_pinvProjLeft_mul A)
  rw [show {Ω : Matrix (Fin n) (Fin (k + p)) ℝ | ‖(1 - (A * Ω).pinvProjLeft) * A‖ ≤ c} =
      {Ω | c < ‖(1 - (A * Ω).pinvProjLeft) * A‖}ᶜ from by ext Ω; simp [not_lt],
    probReal_compl_eq_one_sub hms]
  linarith [measureReal_frobenius_one_sub_pinvProjLeft_mul_gt_le_hmt_split (k := k) hp A ht hu]

end SplitTailBounds

/-! ### 5. Concrete `Fin 2` Non-Vacuity Witness -/

section Witnesses

open scoped Matrix.Norms.Frobenius in
/-- **Non-vacuity witness on `Fin 2`** for `Matrix.diagonal ![2, 1]` at `(k, p, t, u) =
(1, 4, 2, 1)`. -/
theorem exists_gaussianRangeFinder_witness_fin_two :
    ∃ A : Matrix (Fin 2) (Fin 2) ℝ,
      A.PosSemidef ∧ A.rank = 2 ∧ (toEuclideanLin A).singularValues 1 = 1 ∧
      ‖A - A.truncatedSVD 1‖ = 1 ∧
      (∀ᵐ Ω ∂stdGaussianMatrix 2 1,
        (Ωᵀ * A * Ω).PosDef ∧ Function.Injective (A * Ω).mulVec ∧ (A * Ω).rank = 1 ∧
        ((A * Ω).pinvProjLeft * A * (A * Ω).pinvProjLeft).rank = 1) ∧
      (∫ Ω : Matrix (Fin 2) (Fin (1 + 4)) ℝ,
          ‖(1 - (A * Ω).pinvProjLeft) * A‖ ^ 2 ∂(stdGaussianMatrix 2 (1 + 4)) ≤ 4 / 3) ∧
      (∫ Ω : Matrix (Fin 2) (Fin (1 + 4)) ℝ,
          ‖(1 - (A * Ω).pinvProjLeft) * A‖ ∂(stdGaussianMatrix 2 (1 + 4)) ≤
        Real.sqrt (4 / 3)) ∧
      (0 < 1 - 2 * (2 : ℝ) ^ (-(4 : ℝ)) - Real.exp (-(1 : ℝ) ^ 2 / 2) ∧
        1 - 2 * (2 : ℝ) ^ (-(4 : ℝ)) - Real.exp (-(1 : ℝ) ^ 2 / 2) ≤
          (stdGaussianMatrix 2 (1 + 4)).real
            {Ω : Matrix (Fin 2) (Fin (1 + 4)) ℝ |
              ‖(1 - (A * Ω).pinvProjLeft) * A‖ ≤
                1 + 2 * Real.sqrt (3 / 5) + 2 * (Real.exp 1 * Real.sqrt 5 / 5)}) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 1]
  have hA_psd : A.PosSemidef := PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num
  let D : FullSVD 2 2 := ⟨1, ![2, 1], 1⟩
  have hD : D.IsFullSVD A := ⟨OneMemClass.one_mem _, OneMemClass.one_mem _,
    fun i ↦ by fin_cases i <;> simp [D],
    fun i j _ ↦ by fin_cases i <;> fin_cases j <;> simp_all [D],
    by rw [FullSVD.eval_def, Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one]
       ext i j; fin_cases i <;> fin_cases j <;> simp [A, D, FullSVD.sigmaMatrix_apply]⟩
  have hσ1 : (toEuclideanLin A).singularValues 1 = 1 := by
    simpa [D] using (hD.singularValues_eq ⟨1, by decide⟩).symm
  have hrk : A.rank = 2 := by
    have hcard := hD.toOrderedThinSVD.card_pos_eq_rank
    rw [show D.toThin.s = D.s from rfl, show (Finset.univ.filter fun i : Fin (min 2 2) ↦
        0 < D.s i) = Finset.univ from by ext i; fin_cases i <;> simp [D],
      Finset.card_univ, Fintype.card_fin] at hcard; exact hcard.symm
  have htrunc : ‖A - A.truncatedSVD 1‖ = 1 := by
    have hsq := frobenius_norm_sub_truncatedSVD_sq A 1
    rw [show Finset.univ.filter (fun j : Fin (min (Fintype.card (Fin 2)) (Fintype.card (Fin 2))) ↦
        1 ≤ (j : ℕ)) = {⟨1, by decide⟩} from by ext j; fin_cases j <;> simp,
      Finset.sum_singleton, hσ1, one_pow] at hsq
    exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith [norm_nonneg (A - A.truncatedSVD 1)])
  have hprob_pos : 0 < 1 - 2 * (2 : ℝ) ^ (-(4 : ℝ)) - Real.exp (-(1 : ℝ) ^ 2 / 2) := by
    have h2 : (2 : ℝ) * (2 : ℝ) ^ (-(4 : ℝ)) = 1 / 8 := by
      rw [Real.rpow_neg zero_le_two, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      norm_num
    have hinv := inv_anti₀ (by norm_num : (0 : ℝ) < 3 / 2)
      (by linarith [Real.add_one_le_exp (1 / 2 : ℝ)] : (3 / 2 : ℝ) ≤ Real.exp (1 / 2))
    rw [← Real.exp_neg] at hinv
    linarith [(by norm_num : Real.exp (-(1 : ℝ) ^ 2 / 2) = Real.exp (-(1 / 2 : ℝ))).trans_le
      (hinv.trans_eq (by norm_num : (3 / 2 : ℝ)⁻¹ = 2 / 3))]
  have htail := measureReal_frobenius_one_sub_pinvProjLeft_mul_le_ge_hmt_split
    (k := 1) (p := 4) (by decide) A (t := 2) (u := 1) (by norm_num) (by norm_num)
  refine ⟨A, hA_psd, hrk, hσ1, htrunc,
    hA_psd.ae_posDef_transpose_mul_mul_stdGaussianMatrix (l := 1) (by rw [hrk]; decide),
    (integral_frobenius_one_sub_pinvProjLeft_mul_sq_le_hmt (k := 1) (p := 4)
      (by decide) A).trans_eq (by rw [htrunc]; norm_num),
    (integral_frobenius_one_sub_pinvProjLeft_mul_le_hmt (k := 1) (p := 4)
      (by decide) A).trans_eq (by rw [htrunc]; norm_num), hprob_pos, ?_⟩
  rw [htrunc, hσ1] at htail
  rwa [show (1 + (2 : ℝ) * Real.sqrt (3 * ((1 : ℕ) : ℝ) / (((4 : ℕ) : ℝ) + 1))) * 1 + 1 * 2 *
      (Real.exp 1 * Real.sqrt (((1 : ℕ) : ℝ) + ((4 : ℕ) : ℝ)) / (((4 : ℕ) : ℝ) + 1)) * 1 =
    1 + 2 * Real.sqrt (3 / 5) + 2 * (Real.exp 1 * Real.sqrt 5 / 5) from by push_cast; norm_num]
    at htail

end Witnesses

end Matrix

end
