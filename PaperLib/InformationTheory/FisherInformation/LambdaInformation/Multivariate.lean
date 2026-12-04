module

public import PaperLib.InformationTheory.FisherInformation.Multivariate.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Probability.Moments.Covariance

import PaperLib.InformationTheory.FisherInformation.DataProcessing.Basic
import PaperLib.InformationTheory.FisherInformation.DataProcessing.CramerRao
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Multivariate $\Lambda$-Information, $\Lambda$-Efficiency Matrices, and Loewner Bounds

Multivariate $\Lambda$-information matrix $\Lambda := J^{\mathsf{T}} V^{-1} J$, scalar trace
summary `scalarLambdaInfo`, standardized $\Lambda$-efficiency matrix
$I^{-1/2} \Lambda I^{-1/2}$ via `CFC.sqrt`, coordinate score-covariance identity under
`HasLinearScoreOpAt`, exact $L^2(P_\theta)$ residual projection-defect identity, multivariate
Loewner $\Lambda$-information bounds with exact almost-everywhere equality characterizations,
and concrete `Fin 2` Bernoulli witnesses on `Bool × Bool`.

## Main declarations

- `InformationTheory.multivariateLambdaMatrix`, `InformationTheory.scalarLambdaInfo`,
  `InformationTheory.multivariateLambdaEff`,
  `InformationTheory.trace_multivariateLambdaEff_eq_trace_inv_mul`,
  `InformationTheory.trace_inv_mul_conj_eq_trace_inv_mul`,
  `InformationTheory.trace_multivariateLambdaEff_conj`: multivariate $\Lambda$-information
  matrix, scalar trace summary, standardized efficiency matrix, and reparameterization invariance.
- `InformationTheory.HasLinearScoreOpAt.hasDerivAt_integral_coord_eq_covariance`,
  `InformationTheory.HasLinearScoreOpAt.deriv_integral_coord_eq_covariance`: coordinate
  score-covariance identity.
- `InformationTheory.HasLinearScoreOpAt.dotProduct_mulVec_sub_multivariateLambdaMatrix`,
  `InformationTheory.HasLinearScoreOpAt.posSemidef_fisherMatrix_sub_multivariateLambdaMatrix`,
  `InformationTheory.HasLinearScoreOpAt.scalarLambdaInfo_le_trace_fisherMatrix`,
  `InformationTheory.HasLinearScoreOpAt.posSemidef_one_sub_multivariateLambdaEff`,
  `InformationTheory.HasLinearScoreOpAt.trace_multivariateLambdaEff_le_card`,
  `InformationTheory.HasLinearScoreOpAt.multivariateLambdaMatrix_eq_fisherMatrix_iff`,
  `InformationTheory.HasLinearScoreOpAt.posSemidef_sub_multivariateLambdaMatrix_of_deriv`:
  multivariate Loewner $\Lambda$-information bounds and equality characterizations.
- `InformationTheory.exists_multivariateLambda_eq_fisherMatrix_fin2`,
  `InformationTheory.exists_multivariateLambda_strict_loewner_fin2`: `Fin 2` witnesses on
  `Bool × Bool`.
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology InnerProductSpace Matrix MatrixOrder

namespace InformationTheory

section MultivariateLambdaInfo

section MatrixDefs
variable {ι ι' κ : Type*} [Fintype κ] [DecidableEq κ]

/-- Multivariate $\Lambda$-information matrix $\Lambda := J^{\mathsf{T}} V^{-1} J$. -/
noncomputable def multivariateLambdaMatrix (J : Matrix κ ι ℝ) (V : Matrix κ κ ℝ) :
    Matrix ι ι ℝ := Jᵀ * V⁻¹ * J

/-- Definitional unfolding of `multivariateLambdaMatrix`. -/
lemma multivariateLambdaMatrix_def (J : Matrix κ ι ℝ) (V : Matrix κ κ ℝ) :
    multivariateLambdaMatrix J V = Jᵀ * V⁻¹ * J := by rfl

/-- Entrywise evaluation of `multivariateLambdaMatrix`. -/
@[simp, grind =]
theorem multivariateLambdaMatrix_apply (J : Matrix κ ι ℝ) (V : Matrix κ κ ℝ) (i j : ι) :
    multivariateLambdaMatrix J V i j = (Jᵀ * V⁻¹ * J) i j := by rfl

/-- Quadratic/bilinear pairing of `multivariateLambdaMatrix J V`. -/
theorem dotProduct_mulVec_multivariateLambdaMatrix [Fintype ι]
    (J : Matrix κ ι ℝ) (V : Matrix κ κ ℝ) (v w : ι → ℝ) :
    v ⬝ᵥ (multivariateLambdaMatrix J V *ᵥ w) = (J *ᵥ v) ⬝ᵥ (V⁻¹ *ᵥ (J *ᵥ w)) := by
  rw [multivariateLambdaMatrix_def, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

/-- Symmetry of `multivariateLambdaMatrix J V` whenever `V` is symmetric. -/
theorem isSymm_multivariateLambdaMatrix {J : Matrix κ ι ℝ} {V : Matrix κ κ ℝ} (hV : V.IsSymm) :
    (multivariateLambdaMatrix J V).IsSymm := by
  rw [Matrix.IsSymm, multivariateLambdaMatrix_def, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, hV.inv.eq, Matrix.mul_assoc]

/-- Over $\mathbb{R}$, `multivariateLambdaMatrix J V` is Hermitian whenever `V` is Hermitian. -/
theorem isHermitian_multivariateLambdaMatrix {J : Matrix κ ι ℝ} {V : Matrix κ κ ℝ}
    (hV : V.IsHermitian) : (multivariateLambdaMatrix J V).IsHermitian :=
  isSymm_multivariateLambdaMatrix (Matrix.isHermitian_iff_isSymm.mp hV)

/-- Positive semidefiniteness of `multivariateLambdaMatrix J V` when `V.PosSemidef`. -/
theorem posSemidef_multivariateLambdaMatrix_of_posSemidef [Finite ι]
    {J : Matrix κ ι ℝ} {V : Matrix κ κ ℝ} (hV : V.PosSemidef) :
    (multivariateLambdaMatrix J V).PosSemidef := by
  simpa [multivariateLambdaMatrix_def, Matrix.conjTranspose_eq_transpose_of_trivial] using
    hV.inv.conjTranspose_mul_mul_same J

/-- Positive semidefiniteness of `multivariateLambdaMatrix J V` when `V.PosDef`. -/
theorem posSemidef_multivariateLambdaMatrix [Finite ι] {J : Matrix κ ι ℝ} {V : Matrix κ κ ℝ}
    (hV : V.PosDef) : (multivariateLambdaMatrix J V).PosSemidef :=
  posSemidef_multivariateLambdaMatrix_of_posSemidef hV.posSemidef

/-- Linear parameter-change covariance law: $\Lambda(J A, V) = A^{\mathsf{T}} \Lambda(J, V) A$. -/
theorem multivariateLambdaMatrix_mul_right [Fintype ι] (J : Matrix κ ι ℝ) (V : Matrix κ κ ℝ)
    (A : Matrix ι ι' ℝ) :
    multivariateLambdaMatrix (J * A) V = Aᵀ * multivariateLambdaMatrix J V * A := by
  rw [multivariateLambdaMatrix_def, multivariateLambdaMatrix_def, Matrix.transpose_mul]
  simp only [Matrix.mul_assoc]

end MatrixDefs

section TraceAndEff
variable {ι : Type*} [Fintype ι]

/-- Scalar $\Lambda$-information summary $\mathrm{tr}(\Lambda)$. -/
def scalarLambdaInfo (Λ : Matrix ι ι ℝ) : ℝ := Λ.trace

/-- Definitional unfolding of `scalarLambdaInfo`. -/
lemma scalarLambdaInfo_def (Λ : Matrix ι ι ℝ) : scalarLambdaInfo Λ = Λ.trace := by rfl

/-- Nonnegativity of `scalarLambdaInfo Λ` for any positive semidefinite matrix `Λ`. -/
theorem scalarLambdaInfo_nonneg {Λ : Matrix ι ι ℝ} (hΛ : Λ.PosSemidef) :
    0 ≤ scalarLambdaInfo Λ := hΛ.trace_nonneg

variable [DecidableEq ι]

/-- Multivariate $\Lambda$-efficiency matrix $I^{-1/2} \Lambda I^{-1/2}$ via `CFC.sqrt I`. -/
noncomputable def multivariateLambdaEff (I Λ : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  (CFC.sqrt I)⁻¹ * Λ * (CFC.sqrt I)⁻¹

/-- Definitional unfolding of `multivariateLambdaEff`. -/
lemma multivariateLambdaEff_def (I Λ : Matrix ι ι ℝ) :
    multivariateLambdaEff I Λ = (CFC.sqrt I)⁻¹ * Λ * (CFC.sqrt I)⁻¹ := by rfl

/-- Entrywise evaluation of `multivariateLambdaEff`. -/
@[simp, grind =]
theorem multivariateLambdaEff_apply (I Λ : Matrix ι ι ℝ) (i j : ι) :
    multivariateLambdaEff I Λ i j = ((CFC.sqrt I)⁻¹ * Λ * (CFC.sqrt I)⁻¹) i j := by rfl

private lemma isSymm_cfc_sqrt_inv (I : Matrix ι ι ℝ) : (CFC.sqrt I)⁻¹.IsSymm := by
  have hs : (CFC.sqrt I).IsSymm := by
    by_cases hI : 0 ≤ I
    · exact Matrix.isHermitian_iff_isSymm.mp (CFC.sqrt_nonneg I).isSelfAdjoint
    · rw [CFC.sqrt_of_not_nonneg hI]; exact Matrix.isSymm_zero
  exact hs.inv

/-- Symmetry of `multivariateLambdaEff I Λ` whenever `Λ` is symmetric. -/
theorem isSymm_multivariateLambdaEff (I : Matrix ι ι ℝ) {Λ : Matrix ι ι ℝ} (hΛ : Λ.IsSymm) :
    (multivariateLambdaEff I Λ).IsSymm := by
  rw [Matrix.IsSymm, multivariateLambdaEff_def, Matrix.transpose_mul, Matrix.transpose_mul,
    (isSymm_cfc_sqrt_inv I).eq, hΛ.eq, Matrix.mul_assoc]

/-- Positive semidefiniteness of `multivariateLambdaEff I Λ` whenever `Λ.PosSemidef`. -/
theorem posSemidef_multivariateLambdaEff (I : Matrix ι ι ℝ) {Λ : Matrix ι ι ℝ}
    (hΛ : Λ.PosSemidef) : (multivariateLambdaEff I Λ).PosSemidef := by
  simpa [multivariateLambdaEff_def, Matrix.conjTranspose_eq_transpose_of_trivial,
    (isSymm_cfc_sqrt_inv I).eq] using hΛ.conjTranspose_mul_mul_same (CFC.sqrt I)⁻¹

private lemma inv_cfc_sqrt_mul_self_mul_inv_cfc_sqrt {I : Matrix ι ι ℝ} (hI : I.PosDef) :
    (CFC.sqrt I)⁻¹ * I * (CFC.sqrt I)⁻¹ = 1 := by
  have hsq : CFC.sqrt I * CFC.sqrt I = I := CFC.sqrt_mul_sqrt_self _ hI.posSemidef.nonneg
  have hK_det : IsUnit (CFC.sqrt I).det := by
    have hdet : IsUnit ((CFC.sqrt I).det * (CFC.sqrt I).det) := by
      rw [← Matrix.det_mul, hsq]; exact (Matrix.isUnit_iff_isUnit_det _).mp hI.isUnit
    exact isUnit_of_mul_isUnit_left hdet
  have h1 : (CFC.sqrt I)⁻¹ * (CFC.sqrt I * CFC.sqrt I) * (CFC.sqrt I)⁻¹ = 1 := by
    calc (CFC.sqrt I)⁻¹ * (CFC.sqrt I * CFC.sqrt I) * (CFC.sqrt I)⁻¹
        = ((CFC.sqrt I)⁻¹ * CFC.sqrt I) * (CFC.sqrt I * (CFC.sqrt I)⁻¹) := by
            simp only [Matrix.mul_assoc]
      _ = 1 := by
            rw [Matrix.nonsing_inv_mul _ hK_det, Matrix.mul_nonsing_inv _ hK_det, Matrix.one_mul]
  rwa [hsq] at h1

/-- When $I$ is positive definite, $\mathcal{E}(I, I) = 1$. -/
theorem multivariateLambdaEff_self {I : Matrix ι ι ℝ} (hI : I.PosDef) :
    multivariateLambdaEff I I = 1 := by
  rw [multivariateLambdaEff_def, inv_cfc_sqrt_mul_self_mul_inv_cfc_sqrt hI]

/-- Trace identity $\mathrm{tr}(I^{-1/2} \Lambda I^{-1/2}) = \mathrm{tr}(I^{-1} \Lambda)$ when
$I$ is positive definite. -/
theorem trace_multivariateLambdaEff_eq_trace_inv_mul {I Λ : Matrix ι ι ℝ} (hI : I.PosDef) :
    (multivariateLambdaEff I Λ).trace = (I⁻¹ * Λ).trace := by
  rw [multivariateLambdaEff_def, Matrix.trace_mul_cycle, ← Matrix.mul_inv_rev,
    CFC.sqrt_mul_sqrt_self I hI.posSemidef.nonneg]

/-- Reparameterization invariance of $\mathrm{tr}(I^{-1} \Lambda)$ under invertible $A$. -/
theorem trace_inv_mul_conj_eq_trace_inv_mul (I Λ A : Matrix ι ι ℝ) (hA : IsUnit A) :
    ((Aᵀ * I * A)⁻¹ * (Aᵀ * Λ * A)).trace = (I⁻¹ * Λ).trace := by
  have hAt : IsUnit Aᵀ := (Matrix.isUnit_iff_isUnit_det _).mpr
    (by rw [Matrix.det_transpose]; exact (Matrix.isUnit_iff_isUnit_det _).mp hA)
  have hAt_det : IsUnit Aᵀ.det := (Matrix.isUnit_iff_isUnit_det _).mp hAt
  by_cases hI : IsUnit I
  · rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev]
    calc (A⁻¹ * (I⁻¹ * Aᵀ⁻¹) * (Aᵀ * Λ * A)).trace
        = (A⁻¹ * (I⁻¹ * (Aᵀ⁻¹ * Aᵀ) * Λ) * A).trace := by simp only [Matrix.mul_assoc]
      _ = (A⁻¹ * (I⁻¹ * Λ) * A).trace := by rw [Matrix.nonsing_inv_mul _ hAt_det, Matrix.mul_one]
      _ = (I⁻¹ * Λ).trace := Matrix.trace_conj' hA (I⁻¹ * Λ)
  · have hnot : ¬ IsUnit (Aᵀ * I * A) := fun hunit ↦ by
      have h1 := ((Matrix.isUnit_nonsing_inv_iff.mpr hAt).mul hunit).mul
        (Matrix.isUnit_nonsing_inv_iff.mpr hA)
      have heq : Aᵀ⁻¹ * (Aᵀ * I * A) * A⁻¹ = I := by
        simp only [Matrix.mul_assoc, Matrix.mul_nonsing_inv_cancel_right _ _
          ((Matrix.isUnit_iff_isUnit_det _).mp hA), Matrix.nonsing_inv_mul_cancel_left _ _ hAt_det]
      exact hI (heq ▸ h1)
    rw [Matrix.nonsing_inv_apply_not_isUnit _
        (fun hd ↦ hnot ((Matrix.isUnit_iff_isUnit_det _).mpr hd)),
      Matrix.nonsing_inv_apply_not_isUnit _
        (fun hd ↦ hI ((Matrix.isUnit_iff_isUnit_det _).mpr hd)),
      Matrix.zero_mul, Matrix.zero_mul]

/-- Reparameterization invariance of `trace (multivariateLambdaEff I Λ)` under invertible $A$. -/
theorem trace_multivariateLambdaEff_conj {I Λ A : Matrix ι ι ℝ} (hI : I.PosDef) (hA : IsUnit A) :
    (multivariateLambdaEff (Aᵀ * I * A) (Aᵀ * Λ * A)).trace =
      (multivariateLambdaEff I Λ).trace := by
  have hI' : (Aᵀ * I * A).PosDef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hI.conjTranspose_mul_mul_same (Matrix.mulVec_injective_of_isUnit hA)
  rw [trace_multivariateLambdaEff_eq_trace_inv_mul hI',
    trace_multivariateLambdaEff_eq_trace_inv_mul hI,
    trace_inv_mul_conj_eq_trace_inv_mul I Λ A hA]

end TraceAndEff

end MultivariateLambdaInfo

section MultivariateLambdaBounds
variable {Ω ι κ : Type*} [MeasurableSpace Ω]

private lemma hasScoreAt_of_hasDQMScoreAt_eq {Q : ℝ → Measure Ω} {P₀ : Measure Ω}
    [IsProbabilityMeasure P₀] (h0 : P₀ = Q 0) {u : Lp ℝ 2 P₀}
    (h : MeasureTheory.HasDQMScoreAt Q P₀ u) : HasScoreAt Q 0 (h0 ▸ u) := by
  subst h0; rw [MeasureTheory.hasDQMScoreAt_iff] at h; rw [hasScoreAt_iff]
  exact ⟨inferInstance, by simpa only [zero_add] using h.2.1, by simpa only [zero_add] using h.2.2⟩

private lemma integral_mul_cast_lp {μ₁ μ₂ : Measure Ω} (h : μ₁ = μ₂) (v : Lp ℝ 2 μ₁)
    (f : Ω → ℝ) : ∫ x, f x * (h ▸ v : Lp ℝ 2 μ₂) x ∂μ₂ = ∫ x, f x * v x ∂μ₁ := by
  cases h; rfl

/-- Multivariate score-covariance identity along coordinate axes under `HasLinearScoreOpAt`. -/
theorem HasLinearScoreOpAt.hasDerivAt_integral_coord_eq_covariance [Fintype ι] [DecidableEq ι]
    {P : (ι → ℝ) → Measure Ω} {θ : ι → ℝ} {S : (ι → ℝ) →L[ℝ] Lp ℝ 2 (P θ)}
    (hP : HasLinearScoreOpAt P θ S) {T : Ω → κ → ℝ} (a : κ) (i : ι)
    (hT_meas : Measurable (fun x ↦ T x a))
    (hT_lp : ∀ᶠ t in 𝓝 (0 : ℝ), MemLp (fun x ↦ T x a) 2 (P (θ + t • Pi.single i (1 : ℝ))))
    (hT_cont : ContinuousAt (fun t : ℝ ↦ ∫ x, T x a ^ 2 ∂(P (θ + t • Pi.single i (1 : ℝ)))) 0) :
    HasDerivAt (fun t : ℝ ↦ ∫ x, T x a ∂(P (θ + t • Pi.single i (1 : ℝ))))
      cov[fun x ↦ T x a, fun x ↦ (S (Pi.single i (1 : ℝ))) x; P θ] 0 := by
  have : IsProbabilityMeasure (P θ) := hP.isProbabilityMeasure
  have hθ0 : P θ = P (θ + (0 : ℝ) • Pi.single i (1 : ℝ)) := by simp
  have hdqm : MeasureTheory.HasDQMScoreAt
      (fun t : ℝ ↦ P (θ + t • Pi.single i (1 : ℝ))) (P θ) (S (Pi.single i (1 : ℝ))) := by
    have hd := (hasLinearScoreOpAt_iff.mp hP (Pi.single i (1 : ℝ))).hasDQMScoreAt
    simpa only [zero_add] using hd
  have hQ := hasScoreAt_of_hasDQMScoreAt_eq hθ0 hdqm
  have hder := hQ.hasDerivAt_integral_of_continuousAt_integral_sq hT_meas hT_lp hT_cont
  have hcov : ∫ x, T x a * (hθ0 ▸ S (Pi.single i (1 : ℝ))) x
        ∂(P (θ + (0 : ℝ) • Pi.single i (1 : ℝ))) =
      cov[fun x ↦ T x a, fun x ↦ (S (Pi.single i (1 : ℝ))) x; P θ] := by
    rw [integral_mul_cast_lp hθ0 (S (Pi.single i (1 : ℝ))) (fun x ↦ T x a), covariance_eq_sub
      (by simpa only [zero_smul, add_zero] using hT_lp.self_of_nhds) (Lp.memLp _),
      hP.integral_eq_zero, mul_zero, sub_zero]
    rfl
  exact hcov ▸ hder

/-- Derivative form of `HasLinearScoreOpAt.hasDerivAt_integral_coord_eq_covariance`. -/
theorem HasLinearScoreOpAt.deriv_integral_coord_eq_covariance [Fintype ι] [DecidableEq ι]
    {P : (ι → ℝ) → Measure Ω} {θ : ι → ℝ} {S : (ι → ℝ) →L[ℝ] Lp ℝ 2 (P θ)}
    (hP : HasLinearScoreOpAt P θ S) {T : Ω → κ → ℝ} (a : κ) (i : ι)
    (hT_meas : Measurable (fun x ↦ T x a))
    (hT_lp : ∀ᶠ t in 𝓝 (0 : ℝ), MemLp (fun x ↦ T x a) 2 (P (θ + t • Pi.single i (1 : ℝ))))
    (hT_cont : ContinuousAt (fun t : ℝ ↦ ∫ x, T x a ^ 2 ∂(P (θ + t • Pi.single i (1 : ℝ)))) 0) :
    deriv (fun t : ℝ ↦ ∫ x, T x a ∂(P (θ + t • Pi.single i (1 : ℝ)))) 0 =
      cov[fun x ↦ T x a, fun x ↦ (S (Pi.single i (1 : ℝ))) x; P θ] :=
  (hP.hasDerivAt_integral_coord_eq_covariance a i hT_meas hT_lp hT_cont).deriv

section Loewner

private noncomputable def centeredCoordLp {μ : Measure Ω} [IsFiniteMeasure μ]
    (T : Ω → κ → ℝ) (hT : ∀ a : κ, MemLp (fun x ↦ T x a) 2 μ) (a : κ) : Lp ℝ 2 μ :=
  ((hT a).sub (memLp_const (∫ y, T y a ∂μ))).toLp (fun x ↦ T x a - ∫ y, T y a ∂μ)

private lemma ae_eq_centeredCoordLp {μ : Measure Ω} [IsFiniteMeasure μ]
    (T : Ω → κ → ℝ) (hT : ∀ a : κ, MemLp (fun x ↦ T x a) 2 μ) (a : κ) :
    (centeredCoordLp T hT a : Ω → ℝ) =ᵐ[μ] fun x ↦ T x a - ∫ y, T y a ∂μ :=
  MemLp.coeFn_toLp _

private lemma ae_eq_sum_centeredCoordLp [Fintype κ] {μ : Measure Ω} [IsFiniteMeasure μ]
    (T : Ω → κ → ℝ) (hT : ∀ a : κ, MemLp (fun x ↦ T x a) 2 μ) (c : κ → ℝ) :
    (∑ a : κ, c a • centeredCoordLp T hT a : Lp ℝ 2 μ) =ᵐ[μ]
      fun x ↦ c ⬝ᵥ (T x - fun a ↦ ∫ y, T y a ∂μ) := by
  classical
  have hsum_ae : ∀ s : Finset κ,
      (∑ a ∈ s, c a • centeredCoordLp T hT a : Lp ℝ 2 μ) =ᵐ[μ]
        fun x ↦ ∑ a ∈ s, c a * (T x a - ∫ y, T y a ∂μ) := by
    intro s; induction s using Finset.induction_on with
    | empty =>
        filter_upwards [Lp.coeFn_zero ℝ 2 μ] with x hx
        simp only [Finset.sum_empty, Pi.zero_apply] at hx ⊢; exact hx
    | insert a s ha ih =>
        rw [Finset.sum_insert ha]
        filter_upwards [Lp.coeFn_add (c a • centeredCoordLp T hT a)
            (∑ b ∈ s, c b • centeredCoordLp T hT b),
          Lp.coeFn_smul (c a) (centeredCoordLp T hT a), ae_eq_centeredCoordLp T hT a, ih] with
          x hx_add hx_smul hxa hxs
        rw [hx_add, Pi.add_apply, hx_smul, Pi.smul_apply, smul_eq_mul, hxa, hxs,
          Finset.sum_insert ha]
  simpa only [dotProduct, Pi.sub_apply] using hsum_ae Finset.univ

private lemma inner_centeredCoordLp_eq_covariance {μ : Measure Ω} [IsFiniteMeasure μ]
    {T : Ω → κ → ℝ} (hT : ∀ a : κ, MemLp (fun x ↦ T x a) 2 μ) (a b : κ) :
    ⟪centeredCoordLp T hT a, centeredCoordLp T hT b⟫_ℝ =
      cov[fun x ↦ T x a, fun x ↦ T x b; μ] := by
  rw [L2.inner_def, covariance]
  refine integral_congr_ae ?_
  filter_upwards [ae_eq_centeredCoordLp T hT a, ae_eq_centeredCoordLp T hT b] with x ha hb
  rw [RCLike.inner_apply, conj_trivial, ha, hb, mul_comm]

private lemma inner_score_centeredCoordLp_eq_mulVec [Fintype ι] [DecidableEq ι]
    {P : (ι → ℝ) → Measure Ω} {θ : ι → ℝ} {S : (ι → ℝ) →L[ℝ] Lp ℝ 2 (P θ)}
    (hP : HasLinearScoreOpAt P θ S) [IsFiniteMeasure (P θ)]
    {T : Ω → κ → ℝ} (hT : ∀ a : κ, MemLp (fun x ↦ T x a) 2 (P θ)) {J : Matrix κ ι ℝ}
    (hJ : ∀ a i, J a i = cov[fun x ↦ T x a, fun x ↦ (S (Pi.single i (1 : ℝ))) x; P θ])
    (v : ι → ℝ) (a : κ) : ⟪S v, centeredCoordLp T hT a⟫_ℝ = (J *ᵥ v) a := by
  have hv_sum : v = ∑ i : ι, v i • Pi.single i 1 := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  have hSv : S v = ∑ i : ι, v i • S (Pi.single i (1 : ℝ)) := by
    conv_lhs => rw [hv_sum, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ map_smul S (v i) (Pi.single i (1 : ℝ))
  rw [hSv, sum_inner]; simp_rw [real_inner_smul_left, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mul_comm (v i), hJ a i, L2.inner_def, covariance]; congr 1
  refine integral_congr_ae ?_
  filter_upwards [ae_eq_centeredCoordLp T hT a] with x hxa
  rw [RCLike.inner_apply, conj_trivial, hxa, hP.integral_eq_zero (Pi.single i (1 : ℝ)),
    sub_zero, mul_comm]

variable [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Exact $L^2(P_\theta)$ residual projection-defect identity for multivariate
$\Lambda$-information. -/
theorem HasLinearScoreOpAt.dotProduct_mulVec_sub_multivariateLambdaMatrix
    {P : (ι → ℝ) → Measure Ω} {θ : ι → ℝ} {S : (ι → ℝ) →L[ℝ] Lp ℝ 2 (P θ)}
    (hP : HasLinearScoreOpAt P θ S) {T : Ω → κ → ℝ}
    (hT : ∀ a : κ, MemLp (fun x ↦ T x a) 2 (P θ)) {V : Matrix κ κ ℝ} (hV_pos : V.PosDef)
    (hV : ∀ a b, V a b = cov[fun x ↦ T x a, fun x ↦ T x b; P θ]) {J : Matrix κ ι ℝ}
    (hJ : ∀ a i, J a i = cov[fun x ↦ T x a, fun x ↦ (S (Pi.single i (1 : ℝ))) x; P θ])
    (v : ι → ℝ) :
    v ⬝ᵥ ((fisherMatrix S - multivariateLambdaMatrix J V) *ᵥ v) =
      ∫ x, ((S v) x - (V⁻¹ *ᵥ (J *ᵥ v)) ⬝ᵥ (T x - fun a ↦ ∫ y, T y a ∂(P θ))) ^ 2 ∂(P θ) := by
  have : IsProbabilityMeasure (P θ) := hP.isProbabilityMeasure
  let t : κ → Lp ℝ 2 (P θ) := fun a ↦ centeredCoordLp T hT a
  let c : κ → ℝ := V⁻¹ *ᵥ (J *ᵥ v)
  let g : Lp ℝ 2 (P θ) := ∑ a : κ, c a • t a
  have hV_unit : IsUnit V.det := (Matrix.isUnit_iff_isUnit_det V).mp hV_pos.isUnit
  have hVc : V *ᵥ c = J *ᵥ v := by
    dsimp [c]; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv V hV_unit, Matrix.one_mulVec]
  have hnorm_g : ‖g‖ ^ 2 = c ⬝ᵥ (J *ᵥ v) := by
    rw [← real_inner_self_eq_norm_sq]; dsimp [g]; rw [sum_inner]
    simp_rw [inner_sum, real_inner_smul_left, real_inner_smul_right]
    have hsum1 : (∑ a : κ, ∑ b : κ, c a * (c b * ⟪t a, t b⟫_ℝ)) =
        ∑ a : κ, ∑ b : κ, c a * (c b * V a b) :=
      Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by
        dsimp only [t]; rw [inner_centeredCoordLp_eq_covariance hT a b, ← hV a b]
    have hsum2 : (∑ a : κ, ∑ b : κ, c a * (c b * V a b)) = c ⬝ᵥ (V *ᵥ c) := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
    rw [hsum1, hsum2, hVc]
  have hcross : ⟪S v, g⟫_ℝ = c ⬝ᵥ (J *ᵥ v) := by
    dsimp [g]; rw [inner_sum]
    have hsum : (∑ a : κ, ⟪S v, c a • t a⟫_ℝ) = ∑ a : κ, c a * (J *ᵥ v) a :=
      Finset.sum_congr rfl fun a _ ↦ by
        rw [real_inner_smul_right, inner_score_centeredCoordLp_eq_mulVec hP hT hJ v a]
    rw [hsum]; rfl
  have hres_norm : ‖S v - g‖ ^ 2 = v ⬝ᵥ ((fisherMatrix S - multivariateLambdaMatrix J V) *ᵥ v) := by
    rw [Matrix.sub_mulVec, dotProduct_sub, dotProduct_mulVec_fisherMatrix_self,
      dotProduct_mulVec_multivariateLambdaMatrix, dotProduct_comm (J *ᵥ v) c]
    have hexp : ‖S v - g‖ ^ 2 = ‖S v‖ ^ 2 - 2 * ⟪S v, g⟫_ℝ + ‖g‖ ^ 2 := by
      simpa [sq] using norm_sub_sq_real (S v) g
    rw [hexp, hcross, hnorm_g]; dsimp [c]; ring
  rw [← hres_norm, ← Lp.integral_norm_sq_eq_norm_sq (S v - g)]
  simp only [Real.norm_eq_abs, sq_abs]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub (S v) g, ae_eq_sum_centeredCoordLp T hT c] with x hxsub hxg
  rw [hxsub, Pi.sub_apply, hxg]

/-- Multivariate $\Lambda$-information Loewner inequality:
$(I_S - \Lambda(J, V)).\mathrm{PosSemidef}$. -/
theorem HasLinearScoreOpAt.posSemidef_fisherMatrix_sub_multivariateLambdaMatrix
    {P : (ι → ℝ) → Measure Ω} {θ : ι → ℝ} {S : (ι → ℝ) →L[ℝ] Lp ℝ 2 (P θ)}
    (hP : HasLinearScoreOpAt P θ S) {T : Ω → κ → ℝ}
    (hT : ∀ a : κ, MemLp (fun x ↦ T x a) 2 (P θ)) {V : Matrix κ κ ℝ} (hV_pos : V.PosDef)
    (hV : ∀ a b, V a b = cov[fun x ↦ T x a, fun x ↦ T x b; P θ]) {J : Matrix κ ι ℝ}
    (hJ : ∀ a i, J a i = cov[fun x ↦ T x a, fun x ↦ (S (Pi.single i (1 : ℝ))) x; P θ]) :
    (fisherMatrix S - multivariateLambdaMatrix J V).PosSemidef := by
  have hsymm : (fisherMatrix S - multivariateLambdaMatrix J V).IsSymm :=
    (isSymm_fisherMatrix S).sub (isSymm_multivariateLambdaMatrix
      (Matrix.isHermitian_iff_isSymm.mp hV_pos.isHermitian))
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr hsymm) fun v ↦ ?_
  rw [star_trivial, hP.dotProduct_mulVec_sub_multivariateLambdaMatrix hT hV_pos hV hJ v]
  exact integral_nonneg fun _ ↦ sq_nonneg _

/-- Trace comparison for multivariate $\Lambda$-information:
$\mathrm{tr}(\Lambda(J, V)) \le \mathrm{tr}(I_S)$. -/
theorem HasLinearScoreOpAt.scalarLambdaInfo_le_trace_fisherMatrix
    {P : (ι → ℝ) → Measure Ω} {θ : ι → ℝ} {S : (ι → ℝ) →L[ℝ] Lp ℝ 2 (P θ)}
    (hP : HasLinearScoreOpAt P θ S) {T : Ω → κ → ℝ}
    (hT : ∀ a : κ, MemLp (fun x ↦ T x a) 2 (P θ)) {V : Matrix κ κ ℝ} (hV_pos : V.PosDef)
    (hV : ∀ a b, V a b = cov[fun x ↦ T x a, fun x ↦ T x b; P θ]) {J : Matrix κ ι ℝ}
    (hJ : ∀ a i, J a i = cov[fun x ↦ T x a, fun x ↦ (S (Pi.single i (1 : ℝ))) x; P θ]) :
    scalarLambdaInfo (multivariateLambdaMatrix J V) ≤ (fisherMatrix S).trace := by
  have hnn := (hP.posSemidef_fisherMatrix_sub_multivariateLambdaMatrix hT hV_pos hV hJ).trace_nonneg
  rw [Matrix.trace_sub] at hnn; rw [scalarLambdaInfo_def]; linarith

/-- Standardized multivariate $\Lambda$-efficiency Loewner bound: when $I_S$ is positive definite,
$1 - \mathcal{E}(I_S, \Lambda(J, V))$ is positive semidefinite. -/
theorem HasLinearScoreOpAt.posSemidef_one_sub_multivariateLambdaEff
    {P : (ι → ℝ) → Measure Ω} {θ : ι → ℝ} {S : (ι → ℝ) →L[ℝ] Lp ℝ 2 (P θ)}
    (hP : HasLinearScoreOpAt P θ S) (hS : (fisherMatrix S).PosDef)
    {T : Ω → κ → ℝ} (hT : ∀ a : κ, MemLp (fun x ↦ T x a) 2 (P θ))
    {V : Matrix κ κ ℝ} (hV_pos : V.PosDef)
    (hV : ∀ a b, V a b = cov[fun x ↦ T x a, fun x ↦ T x b; P θ]) {J : Matrix κ ι ℝ}
    (hJ : ∀ a i, J a i = cov[fun x ↦ T x a, fun x ↦ (S (Pi.single i (1 : ℝ))) x; P θ]) :
    (1 - multivariateLambdaEff (fisherMatrix S) (multivariateLambdaMatrix J V)).PosSemidef := by
  let K : Matrix ι ι ℝ := (CFC.sqrt (fisherMatrix S))⁻¹
  have hconj : 1 - multivariateLambdaEff (fisherMatrix S) (multivariateLambdaMatrix J V) =
      Kᴴ * (fisherMatrix S - multivariateLambdaMatrix J V) * K := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, (isSymm_cfc_sqrt_inv (fisherMatrix S)).eq,
      Matrix.mul_sub, Matrix.sub_mul, inv_cfc_sqrt_mul_self_mul_inv_cfc_sqrt hS,
      multivariateLambdaEff_def]
  rw [hconj]
  exact (hP.posSemidef_fisherMatrix_sub_multivariateLambdaMatrix hT hV_pos hV
    hJ).conjTranspose_mul_mul_same K

/-- Trace bound for standardized multivariate $\Lambda$-efficiency:
$\mathrm{tr}(\mathcal{E}(I_S, \Lambda(J, V))) \le |\iota|$. -/
theorem HasLinearScoreOpAt.trace_multivariateLambdaEff_le_card
    {P : (ι → ℝ) → Measure Ω} {θ : ι → ℝ} {S : (ι → ℝ) →L[ℝ] Lp ℝ 2 (P θ)}
    (hP : HasLinearScoreOpAt P θ S) (hS : (fisherMatrix S).PosDef)
    {T : Ω → κ → ℝ} (hT : ∀ a : κ, MemLp (fun x ↦ T x a) 2 (P θ))
    {V : Matrix κ κ ℝ} (hV_pos : V.PosDef)
    (hV : ∀ a b, V a b = cov[fun x ↦ T x a, fun x ↦ T x b; P θ]) {J : Matrix κ ι ℝ}
    (hJ : ∀ a i, J a i = cov[fun x ↦ T x a, fun x ↦ (S (Pi.single i (1 : ℝ))) x; P θ]) :
    (multivariateLambdaEff (fisherMatrix S) (multivariateLambdaMatrix J V)).trace ≤
      Fintype.card ι := by
  have hnn := (hP.posSemidef_one_sub_multivariateLambdaEff hS hT hV_pos hV hJ).trace_nonneg
  rw [Matrix.trace_sub, Matrix.trace_one] at hnn; linarith

/-- Exact equality characterization in the multivariate $\Lambda$-information Loewner bound. -/
theorem HasLinearScoreOpAt.multivariateLambdaMatrix_eq_fisherMatrix_iff
    {P : (ι → ℝ) → Measure Ω} {θ : ι → ℝ} {S : (ι → ℝ) →L[ℝ] Lp ℝ 2 (P θ)}
    (hP : HasLinearScoreOpAt P θ S) {T : Ω → κ → ℝ}
    (hT : ∀ a : κ, MemLp (fun x ↦ T x a) 2 (P θ)) {V : Matrix κ κ ℝ} (hV_pos : V.PosDef)
    (hV : ∀ a b, V a b = cov[fun x ↦ T x a, fun x ↦ T x b; P θ]) {J : Matrix κ ι ℝ}
    (hJ : ∀ a i, J a i = cov[fun x ↦ T x a, fun x ↦ (S (Pi.single i (1 : ℝ))) x; P θ]) :
    multivariateLambdaMatrix J V = fisherMatrix S ↔
      ∀ v : ι → ℝ, (S v : Ω → ℝ) =ᵐ[P θ]
        fun x ↦ (V⁻¹ *ᵥ (J *ᵥ v)) ⬝ᵥ (T x - fun a ↦ ∫ y, T y a ∂(P θ)) := by
  have : IsProbabilityMeasure (P θ) := hP.isProbabilityMeasure
  have hpsd := hP.posSemidef_fisherMatrix_sub_multivariateLambdaMatrix hT hV_pos hV hJ
  constructor
  · intro heq v
    have h0 : v ⬝ᵥ ((fisherMatrix S - multivariateLambdaMatrix J V) *ᵥ v) = 0 := by
      rw [heq, sub_self, Matrix.zero_mulVec, dotProduct_zero]
    rw [hP.dotProduct_mulVec_sub_multivariateLambdaMatrix hT hV_pos hV hJ v] at h0
    let g : Lp ℝ 2 (P θ) := ∑ a : κ, (V⁻¹ *ᵥ (J *ᵥ v)) a • centeredCoordLp T hT a
    have hmem : MemLp (fun x ↦ (S v) x - (V⁻¹ *ᵥ (J *ᵥ v)) ⬝ᵥ
        (T x - fun a ↦ ∫ y, T y a ∂(P θ))) 2 (P θ) :=
      (Lp.memLp (S v)).sub ((Lp.memLp g).ae_eq (ae_eq_sum_centeredCoordLp T hT _))
    exact ((integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hmem.integrable_sq).mp h0).mono
      fun x hx ↦ sub_eq_zero.mp (sq_eq_zero_iff.mp hx)
  · intro hae
    have hzero : fisherMatrix S - multivariateLambdaMatrix J V = 0 := by
      ext i j
      have hv_zero : ∀ v : ι → ℝ, (fisherMatrix S - multivariateLambdaMatrix J V) *ᵥ v = 0 := by
        intro v
        rw [← hpsd.dotProduct_mulVec_zero_iff, star_trivial,
          hP.dotProduct_mulVec_sub_multivariateLambdaMatrix hT hV_pos hV hJ v]
        refine integral_eq_zero_of_ae ?_
        filter_upwards [hae v] with x hx
        change ((S v) x - (V⁻¹ *ᵥ (J *ᵥ v)) ⬝ᵥ (T x - fun a ↦ ∫ y, T y a ∂(P θ))) ^ 2 = 0
        rw [hx, sub_self, zero_pow two_ne_zero]
      have hij := congrFun (hv_zero (Pi.single j 1)) i
      simpa [Matrix.mulVec_single, mul_one] using hij
    exact (sub_eq_zero.mp hzero).symm

/-- Multivariate $\Lambda$-information Loewner bound using the derivative Jacobian
$J_{a i} = \left.\frac{d}{dt}\right|_{t=0} \int T_a\,\mathrm{d}P_{\theta + t e_i}$. -/
theorem HasLinearScoreOpAt.posSemidef_sub_multivariateLambdaMatrix_of_deriv
    {P : (ι → ℝ) → Measure Ω} {θ : ι → ℝ} {S : (ι → ℝ) →L[ℝ] Lp ℝ 2 (P θ)}
    (hP : HasLinearScoreOpAt P θ S) {T : Ω → κ → ℝ}
    (hT_meas : ∀ a : κ, Measurable (fun x ↦ T x a))
    (hT_lp : ∀ a : κ, ∀ᶠ η in 𝓝 θ, MemLp (fun x ↦ T x a) 2 (P η))
    (hT_cont : ∀ (a : κ) (i : ι),
      ContinuousAt (fun t : ℝ ↦ ∫ x, T x a ^ 2 ∂(P (θ + t • Pi.single i (1 : ℝ)))) 0)
    {V : Matrix κ κ ℝ} (hV_pos : V.PosDef)
    (hV : ∀ a b, V a b = cov[fun x ↦ T x a, fun x ↦ T x b; P θ]) {J : Matrix κ ι ℝ}
    (hJ : ∀ a i, J a i = deriv (fun t : ℝ ↦ ∫ x, T x a ∂(P (θ + t • Pi.single i (1 : ℝ)))) 0) :
    (fisherMatrix S - multivariateLambdaMatrix J V).PosSemidef := by
  have hT_axis : ∀ a i, ∀ᶠ t in 𝓝 (0 : ℝ),
      MemLp (fun x ↦ T x a) 2 (P (θ + t • Pi.single i (1 : ℝ))) := fun a i ↦ by
    have hcont : Continuous fun t : ℝ ↦ θ + t • Pi.single i (1 : ℝ) := by fun_prop
    have ht0 : Tendsto (fun t : ℝ ↦ θ + t • Pi.single i (1 : ℝ)) (𝓝 0) (𝓝 θ) := by
      simpa only [zero_smul, add_zero] using hcont.tendsto 0
    exact ht0.eventually (hT_lp a)
  exact hP.posSemidef_fisherMatrix_sub_multivariateLambdaMatrix
    (fun a ↦ (hT_lp a).self_of_nhds) hV_pos hV fun a i ↦ by
      rw [hJ a i]; exact hP.deriv_integral_coord_eq_covariance a i (hT_meas a)
        (hT_axis a i) (hT_cont a i)

end Loewner

end MultivariateLambdaBounds

section MultivariateWitnesses

private noncomputable def prodBernoulli (θ : Fin 2 → ℝ) : Measure (Bool × Bool) :=
  (bernoulliParamMeasure (θ 0)).prod (bernoulliParamMeasure (θ 1))

private lemma prodBernoulli_prob_half :
    IsProbabilityMeasure (prodBernoulli (fun _ : Fin 2 ↦ (1 / 2 : ℝ))) := by
  have : IsProbabilityMeasure (bernoulliParamMeasure (1 / 2)) :=
    isProbabilityMeasure_bernoulliParamMeasure ⟨by norm_num, by norm_num⟩
  dsimp [prodBernoulli]; infer_instance

private noncomputable def prodBernoulliScoreOp (μ : Measure (Bool × Bool)) [IsFiniteMeasure μ] :
    (Fin 2 → ℝ) →L[ℝ] Lp ℝ 2 μ :=
  (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)).smulRight
      ((MemLp.of_discrete (p := 2)).toLp (fun x : Bool × Bool ↦ bernoulliScore (1 / 2) x.1)) +
    (ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)).smulRight
      ((MemLp.of_discrete (p := 2)).toLp (fun x : Bool × Bool ↦ bernoulliScore (1 / 2) x.2))

private lemma ae_eq_prodBernoulliScoreOp (μ : Measure (Bool × Bool)) [IsFiniteMeasure μ]
    (v : Fin 2 → ℝ) :
    ∀ᵐ x ∂μ, (prodBernoulliScoreOp μ v) x =
      v 0 * bernoulliScore (1 / 2) x.1 + v 1 * bernoulliScore (1 / 2) x.2 := by
  let f0 : Bool × Bool → ℝ := fun x ↦ bernoulliScore (1 / 2) x.1
  let f1 : Bool × Bool → ℝ := fun x ↦ bernoulliScore (1 / 2) x.2
  let g0 : Lp ℝ 2 μ := (MemLp.of_discrete (p := 2)).toLp f0
  let g1 : Lp ℝ 2 μ := (MemLp.of_discrete (p := 2)).toLp f1
  filter_upwards [Lp.coeFn_add (v 0 • g0) (v 1 • g1), Lp.coeFn_smul (v 0) g0,
    Lp.coeFn_smul (v 1) g1, (MemLp.of_discrete (p := 2) (μ := μ) (f := f0)).coeFn_toLp,
    (MemLp.of_discrete (p := 2) (μ := μ) (f := f1)).coeFn_toLp] with
    x hxadd hx0 hx1 hf0 hf1
  change ((v 0 • g0) + (v 1 • g1)) x = _
  rw [hxadd, Pi.add_apply, hx0, hx1, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
    hf0, hf1]

private lemma bernoulliScore_half_vals :
    bernoulliScore (1 / 2) true = 2 ∧ bernoulliScore (1 / 2) false = -2 := by
  have hpt : ∀ b : Bool, bernoulliScore (1 / 2) b = bernoulliScoreFun (1 / 2) b := fun b ↦ by
    by_contra hne
    have h0 : bernoulliParamMeasure (1 / 2) {b} ≠ 0 := by cases b <;> simp; norm_num
    exact h0 (le_antisymm (ae_iff.mp (coeFn_bernoulliScore (1 / 2)) ▸
      measure_mono (Set.singleton_subset_iff.mpr hne)) (by positivity))
  rw [hpt true, hpt false, bernoulliScoreFun_true, bernoulliScoreFun_false]; norm_num

private lemma hasScoreAt_of_eq {P : ℝ → Measure Bool} {θ₁ θ₂ : ℝ} (h : θ₁ = θ₂)
    {u : Lp ℝ 2 (P θ₁)} (hP : HasScoreAt P θ₁ u) : HasScoreAt P θ₂ (h ▸ u) := by
  subst h; exact hP

private lemma hasScoreAt_bernoulli_half_shift (c : ℝ) :
    ∃ u : Lp ℝ 2 (bernoulliParamMeasure (1 / 2 + (0 : ℝ) * c)),
      HasScoreAt (fun t : ℝ ↦ bernoulliParamMeasure (1 / 2 + t * c)) 0 u ∧
      (u : Bool → ℝ) =ᵐ[bernoulliParamMeasure (1 / 2 + (0 : ℝ) * c)]
        fun b ↦ c * bernoulliScore (1 / 2) b := by
  have hmem : (1 / 2 : ℝ) ∈ Set.Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  have h0 : (1 / 2 : ℝ) = 1 / 2 + (0 : ℝ) * c := by ring
  have hB : HasScoreAt bernoulliParamMeasure (1 / 2 + (0 : ℝ) * c)
      (h0 ▸ bernoulliScore (1 / 2)) :=
    hasScoreAt_of_eq h0 (hasScoreAt_bernoulliParamMeasure hmem)
  have hd : HasDerivAt (fun t : ℝ ↦ 1 / 2 + t * c) c 0 := by
    have hd1 : HasDerivAt (fun t : ℝ ↦ 1 / 2 + t * c) (0 + 1 * c) 0 :=
      (HasDerivAt.add (hasDerivAt_const (0 : ℝ) (1 / 2 : ℝ))
        ((hasDerivAt_id (0 : ℝ)).mul_const c)).congr_of_eventuallyEq
          (Eventually.of_forall fun _ ↦ rfl)
    exact hd1.congr_deriv (by ring)
  refine ⟨c • (h0 ▸ bernoulliScore (1 / 2)),
    hB.comp_hasDerivAt (P := bernoulliParamMeasure) (φ := fun t : ℝ ↦ 1 / 2 + t * c) hd, ?_⟩
  have hcast : ∀ {θ₁ θ₂ : ℝ} (he : θ₁ = θ₂) (g : Lp ℝ 2 (bernoulliParamMeasure θ₁)),
      (∀ᵐ b ∂(bernoulliParamMeasure θ₁), (c • g) b = c * g b) →
      (∀ᵐ b ∂(bernoulliParamMeasure θ₂), (c • (he ▸ g)) b = c * g b) := by
    intro θ₁ θ₂ he g hg; cases he; exact hg
  exact hcast h0 (bernoulliScore (1 / 2)) (by
    filter_upwards [Lp.coeFn_smul c (bernoulliScore (1 / 2))] with b hb
    simpa [smul_eq_mul] using hb)

private lemma dqmRemainderSq_congr_eq {P₁ P₂ Q : Measure (Bool × Bool)} (hP : P₁ = P₂)
    {u₁ : Lp ℝ 2 P₁} {u₂ : Lp ℝ 2 P₂} (hu : (u₁ : Bool × Bool → ℝ) =ᵐ[P₁] u₂) (t : ℝ) :
    MeasureTheory.dqmRemainderSq P₁ Q t u₁ = MeasureTheory.dqmRemainderSq P₂ Q t u₂ := by
  subst hP; rw [Lp.ext_iff.mpr hu]

private lemma ae_eq_of_measure_eq {μ₁ μ₂ : Measure (Bool × Bool)} (h : μ₁ = μ₂)
    {f g : Bool × Bool → ℝ} (hfg : f =ᵐ[μ₂] g) : f =ᵐ[μ₁] g := by
  subst h; exact hfg

private lemma hasLinearScoreOpAt_prodBernoulli
    (hprob : IsProbabilityMeasure (prodBernoulli (fun _ : Fin 2 ↦ (1 / 2 : ℝ)))) :
    HasLinearScoreOpAt prodBernoulli (fun _ : Fin 2 ↦ (1 / 2 : ℝ))
      (prodBernoulliScoreOp (prodBernoulli (fun _ : Fin 2 ↦ (1 / 2 : ℝ)))) := by
  have := hprob
  rw [hasLinearScoreOpAt_iff]
  intro v
  obtain ⟨u0, h0, hu0_ae⟩ := hasScoreAt_bernoulli_half_shift (v 0)
  obtain ⟨u1, h1, hu1_ae⟩ := hasScoreAt_bernoulli_half_shift (v 1)
  have hprod := h0.prod h1
  have hpath : ∀ t : ℝ, (bernoulliParamMeasure (1 / 2 + t * v 0)).prod
      (bernoulliParamMeasure (1 / 2 + t * v 1)) =
      prodBernoulli ((fun _ : Fin 2 ↦ (1 / 2 : ℝ)) + t • v) := fun t ↦ by
    simp [prodBernoulli]
  have heq0 : (bernoulliParamMeasure (1 / 2 + (0 : ℝ) * v 0)).prod
      (bernoulliParamMeasure (1 / 2 + (0 : ℝ) * v 1)) =
      prodBernoulli (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) := by simp [prodBernoulli]
  have hp0 : IsProbabilityMeasure (bernoulliParamMeasure (1 / 2 + (0 : ℝ) * v 0)) := by
    have h0' : (1 / 2 : ℝ) + (0 : ℝ) * v 0 = 1 / 2 := by ring
    rw [h0']; exact isProbabilityMeasure_bernoulliParamMeasure ⟨by norm_num, by norm_num⟩
  have hp1 : IsProbabilityMeasure (bernoulliParamMeasure (1 / 2 + (0 : ℝ) * v 1)) := by
    have h1' : (1 / 2 : ℝ) + (0 : ℝ) * v 1 = 1 / 2 := by ring
    rw [h1']; exact isProbabilityMeasure_bernoulliParamMeasure ⟨by norm_num, by norm_num⟩
  have h_ae_prod : ((((h0.memLp_prod_add h1).toLp (fun z : Bool × Bool ↦ u0 z.1 + u1 z.2) :
        Lp ℝ 2 _) : Bool × Bool → ℝ)) =ᵐ[
      (bernoulliParamMeasure (1 / 2 + (0 : ℝ) * v 0)).prod
        (bernoulliParamMeasure (1 / 2 + (0 : ℝ) * v 1))]
      prodBernoulliScoreOp (prodBernoulli (fun _ : Fin 2 ↦ (1 / 2 : ℝ))) v := by
    have htoe := MemLp.coeFn_toLp (h0.memLp_prod_add h1)
    have hfst := (measurePreserving_fst (μ := bernoulliParamMeasure (1 / 2 + (0 : ℝ) * v 0))
      (ν := bernoulliParamMeasure (1 / 2 + (0 : ℝ) * v 1))).quasiMeasurePreserving.ae_eq_comp
      hu0_ae
    have hsnd := (measurePreserving_snd (μ := bernoulliParamMeasure (1 / 2 + (0 : ℝ) * v 0))
      (ν := bernoulliParamMeasure (1 / 2 + (0 : ℝ) * v 1))).quasiMeasurePreserving.ae_eq_comp
      hu1_ae
    have hop := ae_eq_of_measure_eq heq0
      (ae_eq_prodBernoulliScoreOp (prodBernoulli (fun _ : Fin 2 ↦ (1 / 2 : ℝ))) v)
    filter_upwards [htoe, hop, hfst, hsnd] with x htx hxop hs0 hs1
    have hs0' : u0 x.1 = v 0 * bernoulliScore (1 / 2) x.1 := by simpa using hs0
    have hs1' : u1 x.2 = v 1 * bernoulliScore (1 / 2) x.2 := by simpa using hs1
    rw [htx, hxop, hs0', hs1']
  rw [hasDirectionalScoreAt_iff]
  refine ⟨hprob, ?_, ?_⟩
  · filter_upwards [hprod.eventually_isProbabilityMeasure] with t ht
    simpa only [zero_add, hpath t] using ht
  · refine hprod.tendsto_dqmRemainderSq.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t _
    rw [zero_add, hpath t, dqmRemainderSq_congr_eq heq0 h_ae_prod t]

private lemma integral_prodBernoulli_half (f : Bool × Bool → ℝ) :
    ∫ x, f x ∂(prodBernoulli (fun _ : Fin 2 ↦ (1 / 2 : ℝ))) =
      4⁻¹ * ((f (true, true) + f (true, false)) + (f (false, true) + f (false, false))) := by
  have : IsProbabilityMeasure (prodBernoulli (fun _ : Fin 2 ↦ (1 / 2 : ℝ))) :=
    prodBernoulli_prob_half
  rw [integral_fintype Integrable.of_finite, Fintype.sum_prod_type, Fintype.sum_bool,
    Fintype.sum_bool, Fintype.sum_bool]
  simp only [smul_eq_mul, Measure.real, prodBernoulli]
  have hmass : ∀ a b : Bool,
      ((bernoulliParamMeasure (1 / 2)).prod (bernoulliParamMeasure (1 / 2)) {(a, b)}).toReal =
        1 / 4 := fun a b ↦ by
    rw [← Set.singleton_prod_singleton, Measure.prod_prod]
    cases a <;> cases b <;> simp <;> norm_num
  rw [hmass true true, hmass true false, hmass false true, hmass false false]; ring

private lemma fisherMatrix_prodBernoulliScoreOp
    (hprob : IsProbabilityMeasure (prodBernoulli (fun _ : Fin 2 ↦ (1 / 2 : ℝ)))) :
    fisherMatrix (prodBernoulliScoreOp (prodBernoulli (fun _ : Fin 2 ↦ (1 / 2 : ℝ)))) =
      (4 : ℝ) • 1 := by
  have := hprob
  ext i j; rw [fisherMatrix_apply, L2.inner_def]
  have hcongr : ∫ x, ⟪(prodBernoulliScoreOp (prodBernoulli (fun _ : Fin 2 ↦ (1 / 2 : ℝ)))
        (Pi.single i (1 : ℝ) : Fin 2 → ℝ)) x,
        (prodBernoulliScoreOp (prodBernoulli (fun _ : Fin 2 ↦ (1 / 2 : ℝ)))
        (Pi.single j (1 : ℝ) : Fin 2 → ℝ)) x⟫_ℝ
        ∂(prodBernoulli (fun _ : Fin 2 ↦ (1 / 2 : ℝ))) =
      ∫ x, (((Pi.single i (1 : ℝ) : Fin 2 → ℝ) 0 * bernoulliScore (1 / 2) x.1 +
          (Pi.single i (1 : ℝ) : Fin 2 → ℝ) 1 * bernoulliScore (1 / 2) x.2) *
        ((Pi.single j (1 : ℝ) : Fin 2 → ℝ) 0 * bernoulliScore (1 / 2) x.1 +
          (Pi.single j (1 : ℝ) : Fin 2 → ℝ) 1 * bernoulliScore (1 / 2) x.2))
        ∂(prodBernoulli (fun _ : Fin 2 ↦ (1 / 2 : ℝ))) := by
    refine integral_congr_ae ?_
    filter_upwards [ae_eq_prodBernoulliScoreOp (prodBernoulli _) (Pi.single i (1 : ℝ)),
      ae_eq_prodBernoulliScoreOp (prodBernoulli _) (Pi.single j (1 : ℝ))] with x hxi hxj
    rw [hxi, hxj, RCLike.inner_apply, conj_trivial, mul_comm]
  obtain ⟨ht, hf⟩ := bernoulliScore_half_vals
  change ∫ x, ⟪(prodBernoulliScoreOp (prodBernoulli _) (Pi.single i (1 : ℝ) : Fin 2 → ℝ)) x,
      (prodBernoulliScoreOp (prodBernoulli _) (Pi.single j (1 : ℝ) : Fin 2 → ℝ)) x⟫_ℝ
      ∂(prodBernoulli (fun _ : Fin 2 ↦ (1 / 2 : ℝ))) =
    ((4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) i j
  rw [hcongr, integral_prodBernoulli_half]
  fin_cases i <;> fin_cases j <;> norm_num [ht, hf, Matrix.one_apply, Pi.single_apply]

private lemma cov_coord_score_prodBernoulli
    (hprob : IsProbabilityMeasure (prodBernoulli (fun _ : Fin 2 ↦ (1 / 2 : ℝ))))
    (T : Bool × Bool → Fin 2 → ℝ) (a i : Fin 2) :
    cov[fun x ↦ T x a,
        fun x ↦ (prodBernoulliScoreOp (prodBernoulli (fun _ : Fin 2 ↦ (1 / 2 : ℝ)))
          (Pi.single i (1 : ℝ) : Fin 2 → ℝ)) x;
        prodBernoulli (fun _ : Fin 2 ↦ (1 / 2 : ℝ))] =
      ∫ x, T x a * ((Pi.single i (1 : ℝ) : Fin 2 → ℝ) 0 * bernoulliScore (1 / 2) x.1 +
        (Pi.single i (1 : ℝ) : Fin 2 → ℝ) 1 * bernoulliScore (1 / 2) x.2)
        ∂(prodBernoulli (fun _ : Fin 2 ↦ (1 / 2 : ℝ))) := by
  have := hprob
  rw [covariance_eq_sub MemLp.of_discrete (Lp.memLp _),
    (hasLinearScoreOpAt_prodBernoulli hprob).integral_eq_zero (Pi.single i (1 : ℝ)),
    mul_zero, sub_zero]
  refine integral_congr_ae ?_
  filter_upwards [ae_eq_prodBernoulliScoreOp (prodBernoulli _) (Pi.single i (1 : ℝ))] with x hx
  change T x a * (prodBernoulliScoreOp (prodBernoulli _) (Pi.single i (1 : ℝ))) x = _
  rw [hx]

/-- Multivariate $\Lambda$-information attainment witness on `Fin 2 → ℝ` and `Bool × Bool`. -/
theorem exists_multivariateLambda_eq_fisherMatrix_fin2 :
    ∃ (P : (Fin 2 → ℝ) → Measure (Bool × Bool)) (θ : Fin 2 → ℝ)
      (S : (Fin 2 → ℝ) →L[ℝ] Lp ℝ 2 (P θ)) (T : Bool × Bool → Fin 2 → ℝ)
      (V : Matrix (Fin 2) (Fin 2) ℝ) (J : Matrix (Fin 2) (Fin 2) ℝ),
      HasLinearScoreOpAt P θ S ∧ (fisherMatrix S).PosDef ∧ V.PosDef ∧
      (∀ a, MemLp (fun x ↦ T x a) 2 (P θ)) ∧
      (∀ a b, V a b = cov[fun x ↦ T x a, fun x ↦ T x b; P θ]) ∧
      (∀ a i, J a i = cov[fun x ↦ T x a, fun x ↦ (S (Pi.single i (1 : ℝ))) x; P θ]) ∧
      multivariateLambdaMatrix J V = fisherMatrix S ∧
      multivariateLambdaEff (fisherMatrix S) (multivariateLambdaMatrix J V) = 1 ∧
      scalarLambdaInfo (multivariateLambdaMatrix J V) = (fisherMatrix S).trace := by
  let θ₀ : Fin 2 → ℝ := fun _ ↦ 1 / 2
  have hprob : IsProbabilityMeasure (prodBernoulli θ₀) := prodBernoulli_prob_half
  let S := prodBernoulliScoreOp (prodBernoulli θ₀)
  let T : Bool × Bool → Fin 2 → ℝ :=
    fun x a ↦ if a = 0 then bernoulliIndicator x.1 else bernoulliIndicator x.2
  let V : Matrix (Fin 2) (Fin 2) ℝ := (1 / 4 : ℝ) • 1
  let J : Matrix (Fin 2) (Fin 2) ℝ := 1
  have hS_mat : fisherMatrix S = (4 : ℝ) • 1 := fisherMatrix_prodBernoulliScoreOp hprob
  have hS_pos : (fisherMatrix S).PosDef := by
    rw [hS_mat]; exact Matrix.PosDef.one.smul (by norm_num)
  have hV_pos : V.PosDef := Matrix.PosDef.one.smul (by norm_num)
  have hV_eq : ∀ a b, V a b = cov[fun x ↦ T x a, fun x ↦ T x b; prodBernoulli θ₀] := fun a b ↦ by
    rw [covariance_eq_sub MemLp.of_discrete MemLp.of_discrete]
    change V a b = (∫ x, T x a * T x b ∂(prodBernoulli θ₀)) -
      (∫ x, T x a ∂(prodBernoulli θ₀)) * (∫ x, T x b ∂(prodBernoulli θ₀))
    dsimp only [θ₀]; simp_rw [integral_prodBernoulli_half]
    fin_cases a <;> fin_cases b <;> norm_num [V, T, Matrix.one_apply]
  have hJ_eq : ∀ a i, J a i =
      cov[fun x ↦ T x a, fun x ↦ (S (Pi.single i (1 : ℝ))) x; prodBernoulli θ₀] := fun a i ↦ by
    obtain ⟨ht, hf⟩ := bernoulliScore_half_vals
    dsimp only [θ₀, S]; rw [cov_coord_score_prodBernoulli hprob T a i, integral_prodBernoulli_half]
    fin_cases a <;> fin_cases i <;>
      norm_num [J, T, ht, hf, Matrix.one_apply, Pi.single_apply]
  have hΛ : multivariateLambdaMatrix J V = fisherMatrix S := by
    have hVinv : V⁻¹ = (4 : ℝ) • 1 := Matrix.inv_eq_right_inv (by
      ext i j; fin_cases i <;> fin_cases j <;> norm_num [V, Matrix.mul_apply, Matrix.one_apply])
    rw [multivariateLambdaMatrix_def, hVinv, hS_mat]; simp [J]
  have hEff : multivariateLambdaEff (fisherMatrix S) (multivariateLambdaMatrix J V) = 1 := by
    rw [hΛ, multivariateLambdaEff_self hS_pos]
  exact ⟨prodBernoulli, θ₀, S, T, V, J, hasLinearScoreOpAt_prodBernoulli hprob, hS_pos, hV_pos,
    fun _ ↦ MemLp.of_discrete, hV_eq, hJ_eq, hΛ, hEff, by rw [hΛ, scalarLambdaInfo_def]⟩

/-- Strict multivariate Loewner gap witness on `Fin 2 → ℝ` and `Bool × Bool`. -/
theorem exists_multivariateLambda_strict_loewner_fin2 :
    ∃ (P : (Fin 2 → ℝ) → Measure (Bool × Bool)) (θ : Fin 2 → ℝ)
      (S : (Fin 2 → ℝ) →L[ℝ] Lp ℝ 2 (P θ)) (T : Bool × Bool → Fin 2 → ℝ)
      (V : Matrix (Fin 2) (Fin 2) ℝ) (J : Matrix (Fin 2) (Fin 2) ℝ),
      HasLinearScoreOpAt P θ S ∧ (fisherMatrix S).PosDef ∧ V.PosDef ∧
      (∀ a, MemLp (fun x ↦ T x a) 2 (P θ)) ∧
      (∀ a b, V a b = cov[fun x ↦ T x a, fun x ↦ T x b; P θ]) ∧
      (∀ a i, J a i = cov[fun x ↦ T x a, fun x ↦ (S (Pi.single i (1 : ℝ))) x; P θ]) ∧
      (fisherMatrix S - multivariateLambdaMatrix J V).PosSemidef ∧
      multivariateLambdaMatrix J V ≠ fisherMatrix S ∧
      scalarLambdaInfo (multivariateLambdaMatrix J V) < (fisherMatrix S).trace ∧
      (multivariateLambdaEff (fisherMatrix S) (multivariateLambdaMatrix J V)).trace <
        Fintype.card (Fin 2) := by
  let θ₀ : Fin 2 → ℝ := fun _ ↦ 1 / 2
  have hprob : IsProbabilityMeasure (prodBernoulli θ₀) := prodBernoulli_prob_half
  let S := prodBernoulliScoreOp (prodBernoulli θ₀)
  let T : Bool × Bool → Fin 2 → ℝ :=
    fun x a ↦ if a = 0 then bernoulliIndicator x.1 else if x.1 && x.2 then 1 else 0
  let V : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j : Fin 2 ↦
    if i = 0 then (if j = 0 then 1 / 4 else 1 / 8) else (if j = 0 then 1 / 8 else 3 / 16)
  let Vinv : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j : Fin 2 ↦
    if i = 0 then (if j = 0 then 6 else -4) else (if j = 0 then -4 else 8)
  let J : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j : Fin 2 ↦
    if i = 0 then (if j = 0 then 1 else 0) else 1 / 2
  have hS_mat : fisherMatrix S = (4 : ℝ) • 1 := fisherMatrix_prodBernoulliScoreOp hprob
  have hS_pos : (fisherMatrix S).PosDef := by
    rw [hS_mat]; exact Matrix.PosDef.one.smul (by norm_num)
  have hV_pos : V.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
    · rw [Matrix.isHermitian_iff_isSymm]; ext i j; fin_cases i <;> fin_cases j <;> rfl
    · rw [star_trivial]
      have hquad : x ⬝ᵥ (V *ᵥ x) = (1 / 4 : ℝ) * (x 0 + x 1 / 2) ^ 2 + (1 / 8) * x 1 ^ 2 := by
        simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, V]; ring
      rw [hquad]; by_contra! hle
      have h1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0 + x 1 / 2), sq_nonneg (x 1)]
      have h0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0 + x 1 / 2)]
      exact hx (funext fun k ↦ by fin_cases k <;> assumption)
  have hV_eq : ∀ a b, V a b = cov[fun x ↦ T x a, fun x ↦ T x b; prodBernoulli θ₀] := fun a b ↦ by
    rw [covariance_eq_sub MemLp.of_discrete MemLp.of_discrete]
    change V a b = (∫ x, T x a * T x b ∂(prodBernoulli θ₀)) -
      (∫ x, T x a ∂(prodBernoulli θ₀)) * (∫ x, T x b ∂(prodBernoulli θ₀))
    dsimp only [θ₀]; simp_rw [integral_prodBernoulli_half]
    fin_cases a <;> fin_cases b <;> norm_num [V, T]
  have hJ_eq : ∀ a i, J a i =
      cov[fun x ↦ T x a, fun x ↦ (S (Pi.single i (1 : ℝ))) x; prodBernoulli θ₀] := fun a i ↦ by
    obtain ⟨ht, hf⟩ := bernoulliScore_half_vals
    dsimp only [θ₀, S]; rw [cov_coord_score_prodBernoulli hprob T a i, integral_prodBernoulli_half]
    fin_cases a <;> fin_cases i <;> norm_num [J, T, ht, hf, Pi.single_apply]
  have hVinv : V⁻¹ = Vinv := Matrix.inv_eq_right_inv (by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [V, Vinv, Matrix.mul_apply, Matrix.one_apply])
  have hΛ : multivariateLambdaMatrix J V = Matrix.of fun i j : Fin 2 ↦
      if i = j then (if i = 0 then 4 else 2) else 0 := by
    rw [multivariateLambdaMatrix_def, hVinv]
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [J, Vinv, Matrix.mul_apply]
  have hne : multivariateLambdaMatrix J V ≠ fisherMatrix S := fun heq ↦ by
    have h11 := congrFun (congrFun heq 1) 1
    rw [hΛ, hS_mat] at h11; norm_num at h11
  have hSinv : (fisherMatrix S)⁻¹ = (1 / 4 : ℝ) • 1 := Matrix.inv_eq_right_inv (by
    rw [hS_mat]; ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Matrix.one_apply])
  have htr_Λ : scalarLambdaInfo (multivariateLambdaMatrix J V) < (fisherMatrix S).trace := by
    rw [scalarLambdaInfo_def, hΛ, hS_mat]; norm_num [Matrix.trace, Fin.sum_univ_two]
  have htr_eff : (multivariateLambdaEff (fisherMatrix S) (multivariateLambdaMatrix J V)).trace <
      Fintype.card (Fin 2) := by
    rw [trace_multivariateLambdaEff_eq_trace_inv_mul hS_pos, hSinv, hΛ]
    norm_num [Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two]
  exact ⟨prodBernoulli, θ₀, S, T, V, J, hasLinearScoreOpAt_prodBernoulli hprob, hS_pos, hV_pos,
    fun _ ↦ MemLp.of_discrete, hV_eq, hJ_eq,
    (hasLinearScoreOpAt_prodBernoulli hprob).posSemidef_fisherMatrix_sub_multivariateLambdaMatrix
      (fun _ ↦ MemLp.of_discrete) hV_pos hV_eq hJ_eq,
    hne, htr_Λ, htr_eff⟩

end MultivariateWitnesses

end InformationTheory
