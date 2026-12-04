module

public import PaperLib.Optimization.Conic.ConvexEnvelope
public import PaperLib.Optimization.FirstOrder.PhaseSynchronization
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Probability.Distributions.Bernoulli

import Mathlib.Analysis.Matrix.MeasurableSpace
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Measure.LogLikelihoodRatio
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import TauCeti.InformationTheory.KullbackLeibler.Pinsker
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.PDF

/-!
# Bernoulli Matrix Completion Sharpness and Gao–Zhang Phase Synchronization Minimax Lower Bound

Unconditional Bernoulli matrix-completion base/sharpness results and the Gao–Zhang minimax lower
bound for noisy complex phase synchronization:

1. **Bernoulli observation masks and nuclear-norm completion**:
   `Optimization.bernoulliMaskMeasure`, `Optimization.IsNuclearNormCompletionSolution`, the
   zero-matrix and full-observation base cases, and
   `Optimization.coherent_rank_one_completion_failure_of_lt_one`.
2. **Gao–Zhang minimax lower bound for noisy phase synchronization**:
   Exact complex-Gaussian representation of `Optimization.properComplexWignerMeasure`, closed-form
   KL divergence for shifted isotropic proper complex Gaussians, Assouad hypercube separation, and
   `Optimization.gao_zhang_phaseSync_minimax_lower_bound` (with Bochner integral corollaries).

## Main declarations

- `Optimization.bernoulliMaskMeasure`, `Optimization.IsNuclearNormCompletionSolution`,
  `Optimization.zero_matrix_nuclearNorm_completion`,
  `Optimization.full_observation_nuclearNorm_completion`,
  `Optimization.coherent_rank_one_completion_failure_of_lt_one`.
- `Optimization.klDiv_properComplexGaussianMeasure_eq`,
  `Optimization.gao_zhang_phaseSync_minimax_lower_bound`,
  `Optimization.gao_zhang_phaseSync_minimax_lower_bound_integral`,
  `Optimization.gao_zhang_phaseSync_minimax_lower_bound_of_mem_unitTorus`.
-/

@[expose] public section

noncomputable section

open InformationTheory MeasureTheory ProbabilityTheory Set
open scoped ComplexOrder ENNReal Matrix

namespace Optimization

/-! ### 1. Bernoulli Matrix Completion Mask, Base Cases, and Coherence Sharpness -/

section MatrixCompletion

/-- Independent entrywise Bernoulli observation mask law on `Fin n₁ × Fin n₂` with observation
probability `p ∈ [0, 1]`. -/
def bernoulliMaskMeasure (n₁ n₂ : ℕ) (p : ℝ) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) :
    Measure (Fin n₁ × Fin n₂ → Bool) :=
  Measure.pi fun _ : Fin n₁ × Fin n₂ ↦
    ProbabilityTheory.bernoulliMeasure true false ⟨p, ⟨hp₀, hp₁⟩⟩

/-- Definitional expansion of `Optimization.bernoulliMaskMeasure`. -/
theorem bernoulliMaskMeasure_def (n₁ n₂ : ℕ) (p : ℝ) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) :
    bernoulliMaskMeasure n₁ n₂ p hp₀ hp₁ =
      Measure.pi fun _ : Fin n₁ × Fin n₂ ↦
        ProbabilityTheory.bernoulliMeasure true false ⟨p, ⟨hp₀, hp₁⟩⟩ := rfl

/-- `Optimization.bernoulliMaskMeasure` is a probability measure. -/
instance isProbabilityMeasure_bernoulliMaskMeasure (n₁ n₂ : ℕ) (p : ℝ)
    (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) :
    IsProbabilityMeasure (bernoulliMaskMeasure n₁ n₂ p hp₀ hp₁) := by
  rw [bernoulliMaskMeasure_def]; infer_instance

/-- `X` is a nuclear-norm matrix completion solution for ground truth `X_s` on the observed
entries `mask (i, j) = true`. -/
def IsNuclearNormCompletionSolution {n₁ n₂ : ℕ} (mask : Fin n₁ × Fin n₂ → Bool)
    (X_s X : Matrix (Fin n₁) (Fin n₂) ℝ) : Prop :=
  (∀ i j, mask (i, j) = true → X i j = X_s i j) ∧
    ∀ Y : Matrix (Fin n₁) (Fin n₂) ℝ,
      (∀ i j, mask (i, j) = true → Y i j = X_s i j) →
        Matrix.matrixNuclearNorm X ≤ Matrix.matrixNuclearNorm Y

/-- Definitional expansion of `Optimization.IsNuclearNormCompletionSolution`. -/
theorem isNuclearNormCompletionSolution_def {n₁ n₂ : ℕ} (mask : Fin n₁ × Fin n₂ → Bool)
    (X_s X : Matrix (Fin n₁) (Fin n₂) ℝ) :
    IsNuclearNormCompletionSolution mask X_s X ↔
      (∀ i j, mask (i, j) = true → X i j = X_s i j) ∧
        ∀ Y : Matrix (Fin n₁) (Fin n₂) ℝ,
          (∀ i j, mask (i, j) = true → Y i j = X_s i j) →
            Matrix.matrixNuclearNorm X ≤ Matrix.matrixNuclearNorm Y := Iff.rfl

@[simp, grind =]
theorem isNuclearNormCompletionSolution_iff {n₁ n₂ : ℕ} {mask : Fin n₁ × Fin n₂ → Bool}
    {X_s X : Matrix (Fin n₁) (Fin n₂) ℝ} :
    IsNuclearNormCompletionSolution mask X_s X ↔
      (∀ i j, mask (i, j) = true → X i j = X_s i j) ∧
        ∀ Y : Matrix (Fin n₁) (Fin n₂) ℝ,
          (∀ i j, mask (i, j) = true → Y i j = X_s i j) →
            Matrix.matrixNuclearNorm X ≤ Matrix.matrixNuclearNorm Y := Iff.rfl

/-- Base case (`X_s = 0`): for any mask, `0` is the unique nuclear-norm completion solution. -/
theorem zero_matrix_nuclearNorm_completion {n₁ n₂ : ℕ} (mask : Fin n₁ × Fin n₂ → Bool)
    (X : Matrix (Fin n₁) (Fin n₂) ℝ) :
    IsNuclearNormCompletionSolution mask 0 X ↔ X = 0 := by
  rw [isNuclearNormCompletionSolution_iff]
  refine ⟨fun h ↦ ?_, ?_⟩
  · have hle := h.2 0 (fun _ _ _ ↦ rfl); rw [Matrix.matrixNuclearNorm_zero] at hle
    exact Matrix.matrixNuclearNorm_eq_zero_iff.mp
      (le_antisymm hle (Matrix.matrixNuclearNorm_nonneg X))
  · rintro rfl; exact ⟨fun _ _ _ ↦ rfl, fun Y _ ↦ by
      rw [Matrix.matrixNuclearNorm_zero]; exact Matrix.matrixNuclearNorm_nonneg Y⟩

/-- Base case (`p = 1`): with probability `1`, `X_s` is the unique nuclear-norm completion
solution. -/
theorem full_observation_nuclearNorm_completion (n₁ n₂ : ℕ)
    (X_s : Matrix (Fin n₁) (Fin n₂) ℝ) :
    (bernoulliMaskMeasure n₁ n₂ 1 zero_le_one le_rfl).real
      {mask | ∀ X, IsNuclearNormCompletionSolution mask X_s X ↔ X = X_s} = 1 := by
  let allTrue : Fin n₁ × Fin n₂ → Bool := fun _ ↦ true
  have hmem : allTrue ∈
      {mask | ∀ X, IsNuclearNormCompletionSolution mask X_s X ↔ X = X_s} := fun X ↦ by
    simp only [isNuclearNormCompletionSolution_iff]
    refine ⟨fun h ↦ by ext i j; exact h.1 i j rfl, ?_⟩
    rintro rfl; exact ⟨fun _ _ _ ↦ rfl, fun Y hY ↦ by
      rw [show Y = X from by ext i j; exact hY i j rfl]⟩
  have hsing : (bernoulliMaskMeasure n₁ n₂ 1 zero_le_one le_rfl).real {allTrue} = 1 := by
    have h1 : (⟨(1 : ℝ), ⟨zero_le_one, le_rfl⟩⟩ : unitInterval) = 1 := rfl
    simp [bernoulliMaskMeasure_def, measureReal_def, Measure.pi_singleton, h1, allTrue]
  exact le_antisymm measureReal_le_one
    (hsing.ge.trans (measureReal_mono (Set.singleton_subset_iff.mpr hmem)))

/-- Sharpness of incoherence: for `p ∈ (0, 1)`, `Matrix.single i₀ j₀ 1` has rank `1` and
incoherence `max n₁ n₂`, yet with probability at least `1 - p`, `0` is feasible and strictly beats
`X_s` in nuclear norm. -/
theorem coherent_rank_one_completion_failure_of_lt_one {n₁ n₂ : ℕ} {p : ℝ}
    (hp₀ : 0 < p) (hp₁ : p < 1) (i₀ : Fin n₁) (j₀ : Fin n₂) :
    let X_s : Matrix (Fin n₁) (Fin n₂) ℝ := Matrix.single i₀ j₀ (1 : ℝ)
    X_s.rank = 1 ∧ Matrix.incoherence X_s = max (n₁ : ℝ) (n₂ : ℝ) ∧
      1 - p ≤ (bernoulliMaskMeasure n₁ n₂ p hp₀.le hp₁.le).real
        {mask | IsNuclearNormCompletionSolution mask X_s 0 ∧
          ¬ IsNuclearNormCompletionSolution mask X_s X_s} := by
  intro X_s
  have houter : X_s = Matrix.vecMulVec (Pi.single i₀ (1 : ℝ)) (Pi.single j₀ (1 : ℝ)) := by
    ext i j; by_cases hi : i = i₀ <;> by_cases hj : j = j₀
    · subst hi hj; simp [X_s, Matrix.vecMulVec_apply]
    · subst hi; simp [X_s, Matrix.vecMulVec_apply, hj, Ne.symm hj]
    · subst hj; simp [X_s, Matrix.vecMulVec_apply, hi, Ne.symm hi]
    · simp [X_s, Matrix.vecMulVec_apply, hi, Ne.symm hi]
  have hrank_le : X_s.rank ≤ 1 := houter ▸ Matrix.rank_vecMulVec_le _ _
  have hrank_ne : X_s.rank ≠ 0 := fun hr0 ↦ by
    have h0 : Matrix.toEuclideanLin X_s = Matrix.toEuclideanLin 0 :=
      (LinearMap.range_eq_bot.mp <| Submodule.finrank_eq_zero.mp
        (X_s.rank_eq_finrank_range_toEuclideanLin ▸ hr0)).trans (map_zero _).symm
    have hval := congr_fun (congr_fun (Matrix.toEuclideanLin.injective h0) i₀) j₀
    simp [X_s] at hval
  have hrank : X_s.rank = 1 := by omega
  have hincoh : Matrix.incoherence X_s = max (n₁ : ℝ) (n₂ : ℝ) := by
    rw [Matrix.incoherence_single i₀ j₀ one_ne_zero, Nat.cast_max]
  have hfrob : Matrix.matrixFrobNorm X_s = 1 := by
    rw [Matrix.matrixFrobNorm_def, Finset.sum_eq_single i₀
      (fun i _ hi ↦ Finset.sum_eq_zero fun j _ ↦ by simp [X_s, hi.symm]) (by simp),
      Finset.sum_eq_single j₀ (fun j _ hj ↦ by simp [X_s, hj.symm]) (by simp)]
    simp [X_s]
  have hnuc_ge : 1 ≤ Matrix.matrixNuclearNorm X_s :=
    hfrob ▸ Matrix.matrixFrobNorm_le_matrixNuclearNorm X_s
  let μ := bernoulliMaskMeasure n₁ n₂ p hp₀.le hp₁.le
  let E : Set (Fin n₁ × Fin n₂ → Bool) := {mask | mask (i₀, j₀) = false}
  have hsub : E ⊆ {mask | IsNuclearNormCompletionSolution mask X_s 0 ∧
      ¬ IsNuclearNormCompletionSolution mask X_s X_s} := fun mask hmask ↦ by
    have hzero_feas : ∀ i j, mask (i, j) = true →
        (0 : Matrix (Fin n₁) (Fin n₂) ℝ) i j = X_s i j := fun i j hij ↦ by
      by_cases hi : i₀ = i <;> by_cases hj : j₀ = j
      · subst hi hj; simp [E] at hmask; simp [hmask] at hij
      · simp [X_s, hj]
      · simp [X_s, hi]
      · simp [X_s, hi]
    refine ⟨⟨hzero_feas, fun Y _ ↦ by
      rw [Matrix.matrixNuclearNorm_zero]; exact Matrix.matrixNuclearNorm_nonneg Y⟩, ?_⟩
    rintro ⟨-, hmin⟩; have hle := hmin 0 hzero_feas; rw [Matrix.matrixNuclearNorm_zero] at hle
    linarith
  have heval : μ.real E = 1 - p := by
    let pI : unitInterval := ⟨p, ⟨hp₀.le, hp₁.le⟩⟩
    have mp := MeasureTheory.measurePreserving_eval
      (fun _ : Fin n₁ × Fin n₂ ↦ ProbabilityTheory.bernoulliMeasure true false pI) (i₀, j₀)
    have hmap : μ.real E = (ProbabilityTheory.bernoulliMeasure true false pI).real {false} := by
      simp only [μ, bernoulliMaskMeasure_def, measureReal_def,
        show E = Function.eval (i₀, j₀) ⁻¹' ({false} : Set Bool) from rfl]
      exact congrArg ENNReal.toReal
        (mp.measure_preimage (MeasurableSet.singleton false).nullMeasurableSet)
    rwa [ProbabilityTheory.bernoulliMeasure_real_apply_of_notMem_of_mem pI
      (MeasurableSet.singleton false) (by simp) (by simp)] at hmap
  exact ⟨hrank, hincoh, heval ▸ measureReal_mono hsub⟩

end MatrixCompletion

/-! ### 2. Complex Gaussian KL Divergence and Gao–Zhang Minimax Lower Bound -/

section GaoZhangMinimax

private def covMat (n : ℕ) (σ : ℝ) : Matrix (StrictUpperFin n) (StrictUpperFin n) ℂ :=
  ((σ ^ 2 : ℝ) : ℂ) • (1 : Matrix (StrictUpperFin n) (StrictUpperFin n) ℂ)

private lemma covMat_eq_diagonal (n : ℕ) (σ : ℝ) :
    covMat n σ = Matrix.diagonal (fun _ : StrictUpperFin n ↦ ((σ ^ 2 : ℝ) : ℂ)) := by
  ext p q; simp [covMat, Matrix.one_apply, Matrix.diagonal_apply]

private lemma covMat_posSemidef (n : ℕ) (σ : ℝ) : (covMat n σ).PosSemidef :=
  covMat_eq_diagonal n σ ▸
    Matrix.PosSemidef.diagonal fun _ ↦ Complex.zero_le_real.mpr (sq_nonneg σ)

private lemma covMat_posDef (n : ℕ) {σ : ℝ} (hσ : 0 < σ) : (covMat n σ).PosDef :=
  covMat_eq_diagonal n σ ▸
    Matrix.PosDef.diagonal fun _ ↦ Complex.zero_lt_real.mpr (sq_pos_of_pos hσ)

private lemma wigner_eq_map_properComplexGaussian (n : ℕ) (σ : ℝ) :
    properComplexWignerMeasure n σ =
      (TauCeti.Probability.properComplexGaussianMeasure
          (0 : StrictUpperFin n → ℂ) (covMat n σ)).map
        fun u : StrictUpperFin n → ℂ ↦ hermitianOfStrictUpper fun p _ ↦ u p := by
  classical
  let μ₁ := TauCeti.Probability.properComplexGaussianMeasure (0 : Fin 1 → ℂ)
    ((σ ^ 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℂ))
  let S := TauCeti.Probability.complexGaussianRealCovariance (covMat n σ)
  let γ : Measure (EuclideanSpace ℝ (StrictUpperFin n ⊕ StrictUpperFin n)) :=
    multivariateGaussian 0 S
  let L : EuclideanSpace ℝ (StrictUpperFin n ⊕ StrictUpperFin n) →L[ℝ]
      (StrictUpperFin n → Fin 2 → ℝ) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun x p j ↦ if j = 0 then x (Sum.inl p) else x (Sum.inr p)
        map_add' := fun x y ↦ by ext p j; fin_cases j <;> simp
        map_smul' := fun r x ↦ by ext p j; fin_cases j <;> simp }
  have hS_psd : S.PosSemidef :=
    (TauCeti.Probability.posSemidef_complexGaussianRealCovariance_iff _).2 (covMat_posSemidef n σ)
  have hcov : ∀ p q : StrictUpperFin n, p ≠ q → ∀ k l : Fin 2,
      cov[fun x ↦ L x p k, fun x ↦ L x q l; γ] = 0 := fun p q hpq k l ↦ by
    have hev (a b) : cov[fun x : EuclideanSpace ℝ (StrictUpperFin n ⊕ StrictUpperFin n) ↦ x a,
        fun x ↦ x b; γ] = S a b := covariance_eval_multivariateGaussian hS_psd a b
    fin_cases k <;> fin_cases l <;>
      first | simpa [L, S, covMat, hpq] using hev (.inl p) (.inl q)
            | simpa [L, S, covMat, hpq] using hev (.inl p) (.inr q)
            | simpa [L, S, covMat, hpq] using hev (.inr p) (.inl q)
            | simpa [L, S, covMat, hpq] using hev (.inr p) (.inr q)
  have hind_real :=
    ((IsGaussian.hasGaussianLaw_id (μ := γ)).map_fun L).iIndepFun_of_covariance_eval hcov
  let g : StrictUpperFin n → (Fin 2 → ℝ) → (Fin 1 → ℂ) :=
    fun _ v _ ↦ (v 0 : ℂ) + (v 1 : ℂ) * Complex.I
  have hind_cplx := hind_real.comp g (fun _ ↦ measurable_pi_iff.2 fun _ ↦ by fun_prop)
  let emb : (StrictUpperFin n → ℂ) → (StrictUpperFin n → Fin 1 → ℂ) := fun u p _ ↦ u p
  have hemb_meas : Measurable emb :=
    measurable_pi_iff.2 fun p ↦ measurable_pi_iff.2 fun _ ↦ measurable_pi_apply p
  let ν := TauCeti.Probability.properComplexGaussianMeasure (0 : StrictUpperFin n → ℂ) (covMat n σ)
  have hm_eq : ν.map emb = γ.map (fun x p _ ↦
      ((TauCeti.complexToRealEuclidean (StrictUpperFin n)).symm x) p) := by
    dsimp only [ν]; rw [TauCeti.Probability.properComplexGaussianMeasure_def,
      Measure.map_map hemb_meas (by fun_prop), map_zero]; rfl
  have hm_marg (p : StrictUpperFin n) : ν.map (fun u _ ↦ u p) = μ₁ := by
    have hcomp := TauCeti.Probability.map_comp_properComplexGaussianMeasure
      (0 : StrictUpperFin n → ℂ) (covMat_posSemidef n σ) (fun _ : Fin 1 ↦ p)
    have hsub : (covMat n σ).submatrix (fun _ : Fin 1 ↦ p) (fun _ : Fin 1 ↦ p) =
        ((σ ^ 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) := by
      ext i j; fin_cases i; fin_cases j; simp [covMat, Complex.real_smul]
    rwa [show ((0 : StrictUpperFin n → ℂ) ∘ fun _ : Fin 1 ↦ p) = 0 from rfl, hsub] at hcomp
  have hpi_eq : Measure.pi (fun _ : StrictUpperFin n ↦ μ₁) = ν.map emb := by
    refine Measure.pi_eq fun s hs ↦ ?_
    have hpre : (fun x ↦ emb ((TauCeti.complexToRealEuclidean (StrictUpperFin n)).symm x)) ⁻¹'
        (Set.univ.pi s) = ⋂ p : StrictUpperFin n, (g p ∘ fun x ↦ L x p) ⁻¹' (s p) := by
      ext x; simp [emb, g, L, TauCeti.complexToRealEuclidean_symm_apply]
    have hpre_sing (p : StrictUpperFin n) : (g p ∘ fun x ↦ L x p) ⁻¹' (s p) =
        (TauCeti.complexToRealEuclidean (StrictUpperFin n)).symm ⁻¹'
          ((fun u : StrictUpperFin n → ℂ ↦ fun _ : Fin 1 ↦ u p) ⁻¹' (s p)) := by
      ext x; simp [g, L, TauCeti.complexToRealEuclidean_symm_apply]
    have hγ_eq : γ.map (TauCeti.complexToRealEuclidean (StrictUpperFin n)).symm = ν := by
      dsimp only [γ, ν]; rw [TauCeti.Probability.properComplexGaussianMeasure_def, map_zero]
    have hmeas_ind : γ (⋂ p, (g p ∘ fun x ↦ L x p) ⁻¹' s p) =
        ∏ p, γ ((g p ∘ fun x ↦ L x p) ⁻¹' s p) :=
      hind_cplx.meas_iInter fun p ↦ ⟨s p, hs p, rfl⟩
    rw [hm_eq, Measure.map_apply (by fun_prop) (MeasurableSet.univ_pi hs), hpre, hmeas_ind]
    refine Finset.prod_congr rfl fun p _ ↦ ?_
    have hm1 : Measurable fun u : StrictUpperFin n → ℂ ↦ fun _ : Fin 1 ↦ u p := by fun_prop
    rw [hpre_sing p, ← Measure.map_apply (by fun_prop) (hm1 (hs p)), hγ_eq,
      ← Measure.map_apply hm1 (hs p), hm_marg p]
  rw [properComplexWignerMeasure_def, show (Measure.pi fun _ : StrictUpperFin n ↦ μ₁) = ν.map emb
    from hpi_eq, Measure.map_map (measurable_hermitianOfStrictUpper n) hemb_meas]; rfl

/-- **Kullback–Leibler divergence of shifted isotropic proper complex Gaussians**: for `σ > 0`
and means `m₁, m₂ : StrictUpperFin n → ℂ`, `klDiv` between
`properComplexGaussianMeasure m₁ (((σ ^ 2 : ℝ) : ℂ) • 1)` and
`properComplexGaussianMeasure m₂ (((σ ^ 2 : ℝ) : ℂ) • 1)` equals
`ENNReal.ofReal ((∑ p : StrictUpperFin n, ‖m₁ p - m₂ p‖ ^ 2) / σ ^ 2)`. -/
theorem klDiv_properComplexGaussianMeasure_eq (n : ℕ) {σ : ℝ} (hσ : 0 < σ)
    (m₁ m₂ : StrictUpperFin n → ℂ) :
    klDiv
        (TauCeti.Probability.properComplexGaussianMeasure m₁
          (((σ ^ 2 : ℝ) : ℂ) • (1 : Matrix (StrictUpperFin n) (StrictUpperFin n) ℂ)))
        (TauCeti.Probability.properComplexGaussianMeasure m₂
          (((σ ^ 2 : ℝ) : ℂ) • (1 : Matrix (StrictUpperFin n) (StrictUpperFin n) ℂ))) =
      ENNReal.ofReal ((∑ p : StrictUpperFin n, ‖m₁ p - m₂ p‖ ^ 2) / σ ^ 2) := by
  let C := covMat n σ; have hC : C.PosDef := covMat_posDef n hσ
  let μ₁ := TauCeti.Probability.properComplexGaussianMeasure m₁ C
  let μ₂ := TauCeti.Probability.properComplexGaussianMeasure m₂ C
  have hμ₁_ac_vol : μ₁ ≪ volume := by
    dsimp only [μ₁]; rw [TauCeti.Probability.properComplexGaussianMeasure_eq_withDensity m₁ hC]
    exact withDensity_absolutelyContinuous _ _
  have hμ₁₂ : μ₁ ≪ μ₂ := hμ₁_ac_vol.trans <| by
    dsimp only [μ₂]; rw [TauCeti.Probability.properComplexGaussianMeasure_eq_withDensity m₂ hC]
    exact withDensity_absolutelyContinuous'
      (TauCeti.Probability.measurable_properComplexGaussianPDF m₂ C).aemeasurable
      (ae_of_all _ fun u ↦ (TauCeti.Probability.properComplexGaussianPDF_pos m₂ u hC).ne')
  have hrn : μ₁.rnDeriv μ₂ =ᵐ[volume] fun u ↦
      (TauCeti.Probability.properComplexGaussianPDF m₂ C u)⁻¹ *
        TauCeti.Probability.properComplexGaussianPDF m₁ C u := by
    have h1 := Measure.rnDeriv_withDensity_right μ₁ volume
      (TauCeti.Probability.measurable_properComplexGaussianPDF m₂ C).aemeasurable
      (ae_of_all _ fun u ↦ (TauCeti.Probability.properComplexGaussianPDF_pos m₂ u hC).ne')
      (ae_of_all _ fun u ↦ TauCeti.Probability.properComplexGaussianPDF_ne_top m₂ C u)
    rw [← TauCeti.Probability.properComplexGaussianMeasure_eq_withDensity m₂ hC] at h1
    filter_upwards [h1, TauCeti.Probability.rnDeriv_properComplexGaussianMeasure m₁ hC] with
      u hu1 hu2
    rw [hu1, hu2]
  have hCinv : C⁻¹ = (((σ ^ 2)⁻¹ : ℝ) : ℂ) •
      (1 : Matrix (StrictUpperFin n) (StrictUpperFin n) ℂ) := by
    apply Matrix.inv_eq_left_inv; dsimp only [C, covMat]
    rw [Matrix.smul_mul, Matrix.one_mul, smul_smul, ← Complex.ofReal_mul,
      inv_mul_cancel₀ (sq_pos_of_pos hσ).ne', Complex.ofReal_one, one_smul]
  have hquad (m u : StrictUpperFin n → ℂ) :
      (star (u - m) ⬝ᵥ C⁻¹ *ᵥ (u - m)).re = (∑ p : StrictUpperFin n, ‖u p - m p‖ ^ 2) / σ ^ 2 := by
    rw [hCinv, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
    have hsum : star (u - m) ⬝ᵥ (u - m) =
        (((∑ p : StrictUpperFin n, ‖u p - m p‖ ^ 2 : ℝ)) : ℂ) := by
      simp only [dotProduct, Pi.star_apply, Pi.sub_apply, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Complex.star_def, mul_comm, Complex.mul_conj,
        Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    rw [hsum, ← Complex.ofReal_mul, Complex.ofReal_re, inv_mul_eq_div]
  have hllr_ae : llr μ₁ μ₂ =ᵐ[μ₁] fun u ↦
      (∑ p : StrictUpperFin n, (‖u p - m₂ p‖ ^ 2 - ‖u p - m₁ p‖ ^ 2)) / σ ^ 2 := by
    filter_upwards [hμ₁_ac_vol.ae_le hrn] with u hu
    rw [llr, hu, ENNReal.toReal_mul, ENNReal.toReal_inv,
      TauCeti.Probability.toReal_properComplexGaussianPDF,
      TauCeti.Probability.toReal_properComplexGaussianPDF,
      TauCeti.Probability.properComplexGaussianPDFReal_of_posDef m₁ u hC,
      TauCeti.Probability.properComplexGaussianPDFReal_of_posDef m₂ u hC]
    have hdet : 0 < C.det.re := (Complex.pos_iff.mp hC.det_pos).1
    have hnorm : 0 < Real.pi ^ Fintype.card (StrictUpperFin n) * C.det.re := by positivity
    rw [inv_div, div_mul_div_comm, mul_comm (Real.pi ^ _ * C.det.re),
      mul_div_mul_right _ _ hnorm.ne', ← Real.exp_sub, Real.log_exp, hquad m₁ u, hquad m₂ u,
      sub_neg_eq_add, neg_add_eq_sub, ← sub_div, ← Finset.sum_sub_distrib]
  have hterm (p : StrictUpperFin n) (u : StrictUpperFin n → ℂ) :
      ‖u p - m₂ p‖ ^ 2 - ‖u p - m₁ p‖ ^ 2 =
        ‖m₁ p - m₂ p‖ ^ 2 + 2 * ((u p - m₁ p) * star (m₁ p - m₂ p)).re := by
    have ha : u p - m₂ p = (u p - m₁ p) + (m₁ p - m₂ p) := by ring
    rw [ha, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
      ← Complex.normSq_eq_norm_sq, Complex.normSq_add]
    simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
  have hu_int (p : StrictUpperFin n) : Integrable (fun u : StrictUpperFin n → ℂ ↦ u p) μ₁ :=
    (TauCeti.Probability.memLp_apply_properComplexGaussianMeasure m₁ C p 2
      (by norm_num)).integrable (by norm_num)
  have hpi_int (p : StrictUpperFin n) :
      Integrable (fun u ↦ (u p - m₁ p) * star (m₁ p - m₂ p)) μ₁ :=
    ((hu_int p).sub (integrable_const (m₁ p))).mul_const _
  have hlin_int (p : StrictUpperFin n) :
      Integrable (fun u ↦ ((u p - m₁ p) * star (m₁ p - m₂ p)).re) μ₁ := (hpi_int p).re
  have hterm_int (p : StrictUpperFin n) : Integrable
      (fun u ↦ ‖m₁ p - m₂ p‖ ^ 2 + 2 * ((u p - m₁ p) * star (m₁ p - m₂ p)).re) μ₁ :=
    (integrable_const _).add ((hlin_int p).const_mul 2)
  have hlin_zero (p : StrictUpperFin n) :
      ∫ u, ((u p - m₁ p) * star (m₁ p - m₂ p)).re ∂μ₁ = 0 := by
    have heval : ∫ u, u p ∂μ₁ = m₁ p := by
      have h_id := TauCeti.Probability.integral_id_properComplexGaussianMeasure m₁ C
      simpa [μ₁, C, h_id] using (ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ : StrictUpperFin n ↦ ℂ) p).integral_comp_comm
          (IsGaussian.integrable_id (μ := μ₁))
    simp_rw [← RCLike.re_eq_complex_re]
    rw [integral_re (hpi_int p), integral_mul_const, integral_sub (hu_int p) (integrable_const _),
      integral_const, probReal_univ, one_smul, heval, sub_self, zero_mul, RCLike.zero_re]
  have hrhs_int : Integrable (fun u ↦
      (∑ p : StrictUpperFin n, (‖u p - m₂ p‖ ^ 2 - ‖u p - m₁ p‖ ^ 2)) / σ ^ 2) μ₁ := by
    simp_rw [hterm]; exact (integrable_finsetSum _ fun p _ ↦ hterm_int p).div_const _
  change klDiv μ₁ μ₂ = _
  rw [klDiv_of_ac_of_integrable hμ₁₂ (hrhs_int.congr hllr_ae.symm), integral_congr_ae hllr_ae]
  have hval : ∫ u, (∑ p : StrictUpperFin n, (‖u p - m₂ p‖ ^ 2 - ‖u p - m₁ p‖ ^ 2)) / σ ^ 2 ∂μ₁ =
      (∑ p : StrictUpperFin n, ‖m₁ p - m₂ p‖ ^ 2) / σ ^ 2 := by
    simp_rw [hterm]; rw [integral_div, integral_finsetSum Finset.univ fun p _ ↦ hterm_int p]
    refine congrArg (· / σ ^ 2) (Finset.sum_congr rfl fun p _ ↦ ?_)
    rw [integral_add (integrable_const _) ((hlin_int p).const_mul 2), integral_const,
      probReal_univ, one_smul, integral_const_mul, hlin_zero p, mul_zero, add_zero]
  rw [hval, probReal_univ, probReal_univ, add_sub_cancel_right]

private lemma norm_exp_half_I_sub_one_pos :
    0 < ‖Complex.exp (((1 / 2 : ℝ) : ℂ) * Complex.I) - 1‖ := by
  rw [norm_pos_iff, sub_ne_zero]; intro heq
  have him := congr_arg Complex.im heq
  rw [Complex.exp_ofReal_mul_I_im, Complex.one_im] at him
  exact (Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [Real.two_le_pi])).ne' him

private lemma norm_exp_half_I_sub_one_le :
    ‖Complex.exp (((1 / 2 : ℝ) : ℂ) * Complex.I) - 1‖ ≤ 1 / 2 := by
  refine le_of_sq_le_sq ?_ (by norm_num)
  have hexp : Complex.exp (((1 / 2 : ℝ) : ℂ) * Complex.I) - 1 =
      ((Real.cos (1 / 2) - 1 : ℝ) : ℂ) + (Real.sin (1 / 2) : ℂ) * Complex.I := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]; push_cast; ring
  rw [← Complex.normSq_eq_norm_sq, hexp, Complex.normSq_add_mul_I]
  linarith [Real.cos_sq_add_sin_sq (1 / 2), Real.one_sub_sq_div_two_le_cos (x := (1 / 2 : ℝ))]

private lemma pair_psi_le_of_norm_one {a b u : ℂ} (hu : ‖u‖ = 1) :
    ‖a‖ ^ 2 + ‖b‖ ^ 2 + 2 - 2 * ‖a + b‖ ≤ ‖a - u‖ ^ 2 + ‖b - u‖ ^ 2 := by
  have hsq (z : ℂ) : ‖z - u‖ ^ 2 = ‖z‖ ^ 2 + 1 - 2 * (z * star u).re := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_sub,
      Complex.normSq_eq_norm_sq u, hu, one_pow]; rfl
  have hre : ((a + b) * star u).re ≤ ‖a + b‖ :=
    (Complex.re_le_norm _).trans_eq (by rw [norm_mul, norm_star, hu, mul_one])
  have hlin : (a * star u).re + (b * star u).re = ((a + b) * star u).re := by
    rw [add_mul, Complex.add_re]
  linarith [hsq a, hsq b]

private lemma pair_psi_true_lower {a b u w₀ : ℂ} (hw₀ : ‖w₀‖ = 1) (hu : ‖u‖ = 1)
    (hψ : ‖a‖ ^ 2 + ‖b‖ ^ 2 + 2 - 2 * ‖a + b‖ < (‖w₀ - 1‖ / 4) ^ 2) :
    (‖w₀ - 1‖ / 4) ^ 2 ≤ ‖a - u * w₀‖ ^ 2 + ‖b - u‖ ^ 2 := by
  set δ₀ : ℝ := ‖w₀ - 1‖ / 4
  have hab_ne : a + b ≠ 0 := fun h0 ↦ by
    rw [h0, norm_zero, mul_zero, sub_zero] at hψ
    have h2 : ‖w₀ - 1‖ ≤ 2 := (norm_sub_le w₀ 1).trans_eq (by rw [hw₀, norm_one]; norm_num)
    have hδ₀_sq : δ₀ ^ 2 ≤ 1 / 4 := by dsimp [δ₀]; nlinarith [norm_nonneg (w₀ - 1)]
    linarith [sq_nonneg ‖a‖, sq_nonneg ‖b‖]
  let v : ℂ := (a + b) / (‖a + b‖ : ℂ)
  have hv_norm : ‖v‖ = 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
      div_self (norm_ne_zero_iff.mpr hab_ne)]
  have hsq (z : ℂ) : ‖z - v‖ ^ 2 = ‖z‖ ^ 2 + 1 - 2 * (z * star v).re := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_sub,
      Complex.normSq_eq_norm_sq v, hv_norm, one_pow]; rfl
  have hmul : (a + b) * star v = (‖a + b‖ : ℂ) := by
    simp only [v, star_div₀, Complex.star_def, Complex.conj_ofReal]
    rw [mul_div_assoc', Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow, sq,
      mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hab_ne))]
  have hlin : (a * star v).re + (b * star v).re = ‖a + b‖ := by
    rw [← Complex.add_re, ← add_mul, hmul, Complex.ofReal_re]
  have hv_sq : ‖a - v‖ ^ 2 + ‖b - v‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 + 2 - 2 * ‖a + b‖ := by
    linarith [hsq a, hsq b, hlin]
  have hlt_a : ‖v - a‖ < δ₀ := norm_sub_rev a v ▸
    (sq_lt_sq₀ (norm_nonneg _) (by positivity)).mp (by linarith [sq_nonneg ‖b - v‖])
  have hlt_b : ‖v - b‖ < δ₀ := norm_sub_rev b v ▸
    (sq_lt_sq₀ (norm_nonneg _) (by positivity)).mp (by linarith [sq_nonneg ‖a - v‖])
  have htri : ‖w₀ - 1‖ ≤ ‖v - b‖ + ‖b - u‖ + (‖v - a‖ + ‖a - u * w₀‖) := calc
    ‖w₀ - 1‖ = ‖u‖ * ‖1 - w₀‖ := by rw [hu, one_mul, norm_sub_rev]
    _ = ‖(u - v) - (u * w₀ - v)‖ := by rw [← norm_mul]; congr 1; ring
    _ ≤ ‖v - u‖ + ‖v - u * w₀‖ :=
        (norm_sub_le _ _).trans_eq (by rw [norm_sub_rev u v, norm_sub_rev (u * w₀) v])
    _ ≤ (‖v - b‖ + ‖b - u‖) + (‖v - a‖ + ‖a - u * w₀‖) :=
        add_le_add (norm_sub_le_norm_sub_add_norm_sub _ _ _)
          (norm_sub_le_norm_sub_add_norm_sub _ _ _)
  have h4 : ‖w₀ - 1‖ = 4 * δ₀ := by dsimp [δ₀]; ring
  have hsum : 2 * δ₀ ≤ ‖a - u * w₀‖ + ‖b - u‖ := by linarith
  have hsq2 : (2 * δ₀) ^ 2 ≤ (‖a - u * w₀‖ + ‖b - u‖) ^ 2 :=
    pow_le_pow_left₀ (by dsimp [δ₀]; positivity) hsum 2
  nlinarith [sq_nonneg (‖a - u * w₀‖ - ‖b - u‖)]

private def hypercubeVec (n : ℕ) (w₀ : ℂ) (τ : Fin (n / 2) → Bool) : EuclideanSpace ℂ (Fin n) :=
  WithLp.toLp 2 fun k : Fin n ↦ if hk : k.1 < n / 2 then (if τ ⟨k.1, hk⟩ then w₀ else 1) else 1

private lemma hypercubeVec_mem_unitTorus {n : ℕ} {w₀ : ℂ} (hw₀ : ‖w₀‖ = 1)
    (τ : Fin (n / 2) → Bool) : hypercubeVec n w₀ τ ∈ complexUnitTorus n := fun k ↦ by
  change ‖if hk : k.1 < n / 2 then (if τ ⟨k.1, hk⟩ then w₀ else 1) else 1‖ = 1
  split_ifs <;> simp [hw₀]

private lemma hypercubeVec_update_eq_of_ne {n : ℕ} (w₀ : ℂ) (τ : Fin (n / 2) → Bool)
    (j : Fin (n / 2)) (b : Bool) {k : Fin n} (hk : k.1 ≠ j.1) :
    hypercubeVec n w₀ τ k = hypercubeVec n w₀ (Function.update τ j b) k := by
  by_cases hkK : k.1 < n / 2
  · have hne : (⟨k.1, hkK⟩ : Fin (n / 2)) ≠ j := fun h ↦ hk (congr_arg Fin.val h)
    simp [hypercubeVec, hkK, Function.update_of_ne hne]
  · simp [hypercubeVec, hkK]

private def pairStat (n : ℕ) (j : Fin (n / 2)) (y : EuclideanSpace ℂ (Fin n)) : ℝ :=
  ‖y ⟨j.1, by have := j.2; omega⟩‖ ^ 2 +
    ‖y ⟨j.1 + n / 2, by have := j.2; omega⟩‖ ^ 2 + 2 -
    2 * ‖y ⟨j.1, by have := j.2; omega⟩ + y ⟨j.1 + n / 2, by have := j.2; omega⟩‖

private lemma phaseSyncDist_hypercube_ge {n : ℕ} (τ : Fin (n / 2) → Bool)
    (y : EuclideanSpace ℂ (Fin n)) :
    let w₀ : ℂ := Complex.exp (((1 / 2 : ℝ) : ℂ) * Complex.I)
    let δ₀ : ℝ := ‖w₀ - 1‖ / 4
    δ₀ ^ 2 * ∑ j : Fin (n / 2),
      (if (if τ j then pairStat n j y < δ₀ ^ 2 else δ₀ ^ 2 ≤ pairStat n j y)
        then (1 : ℝ) else 0) ≤ phaseSyncDist y (hypercubeVec n w₀ τ) ^ 2 := by
  intro w₀ δ₀
  have hw₀ : ‖w₀‖ = 1 := Complex.norm_exp_ofReal_mul_I (1 / 2)
  obtain ⟨α, -, hα⟩ := exists_norm_sub_exp_smul_eq_phaseSyncDist y (hypercubeVec n w₀ τ)
  rw [← hα]
  let u : ℂ := Complex.exp ((α : ℂ) * Complex.I)
  have hu : ‖u‖ = 1 := Complex.norm_exp_ofReal_mul_I α
  have hnorm_sq : ‖y - u • hypercubeVec n w₀ τ‖ ^ 2 =
      ∑ k : Fin n, ‖y k - u * hypercubeVec n w₀ τ k‖ ^ 2 := by rw [EuclideanSpace.norm_sq_eq]; rfl
  rw [hnorm_sq, Finset.mul_sum]
  let f : Fin (n / 2) ⊕ Fin (n / 2) → Fin n := fun s ↦
    match s with | Sum.inl j => ⟨j.1, by omega⟩ | Sum.inr j => ⟨j.1 + n / 2, by omega⟩
  have hf_inj : Function.Injective f := fun a b hab ↦ by
    have hval := congr_arg Fin.val hab
    rcases a with j | j <;> rcases b with k | k <;> dsimp only [f] at hval
    · exact congr_arg Sum.inl (Fin.ext hval)
    · omega
    · omega
    · exact congr_arg Sum.inr (Fin.ext (by omega))
  have hpair_sum : ∑ j : Fin (n / 2),
      (‖y ⟨j.1, by omega⟩ - u * hypercubeVec n w₀ τ ⟨j.1, by omega⟩‖ ^ 2 +
        ‖y ⟨j.1 + n / 2, by omega⟩ - u * hypercubeVec n w₀ τ ⟨j.1 + n / 2, by omega⟩‖ ^ 2) ≤
      ∑ k : Fin n, ‖y k - u * hypercubeVec n w₀ τ k‖ ^ 2 := by
    calc ∑ j : Fin (n / 2), _
        = ∑ s : Fin (n / 2) ⊕ Fin (n / 2), ‖y (f s) - u * hypercubeVec n w₀ τ (f s)‖ ^ 2 := by
          rw [Fintype.sum_sum_type]; simp [f, Finset.sum_add_distrib]
      _ = ∑ k ∈ Finset.univ.image f, ‖y k - u * hypercubeVec n w₀ τ k‖ ^ 2 := (Finset.sum_image
          (f := fun k ↦ ‖y k - u * hypercubeVec n w₀ τ k‖ ^ 2) fun _ _ _ _ h ↦ hf_inj h).symm
      _ ≤ ∑ k : Fin n, ‖y k - u * hypercubeVec n w₀ τ k‖ ^ 2 :=
          Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
  refine le_trans (Finset.sum_le_sum fun j _ ↦ ?_) hpair_sum
  have hz1 : hypercubeVec n w₀ τ ⟨j.1 + n / 2, by omega⟩ = 1 := by
    simp [hypercubeVec, show ¬ (j.1 + n / 2 < n / 2) by omega]
  have hz0 : hypercubeVec n w₀ τ ⟨j.1, by omega⟩ = if τ j then w₀ else 1 := by
    simp [hypercubeVec, j.2]
  by_cases hτ : τ j
  · simp only [hτ, ↓reduceIte, hz0, hz1, mul_one]
    by_cases hlt : pairStat n j y < δ₀ ^ 2
    · simpa [hlt] using pair_psi_true_lower hw₀ hu hlt
    · simp only [hlt, ↓reduceIte, mul_zero]; positivity
  · simp only [hτ, Bool.false_eq_true, ↓reduceIte, hz0, hz1, mul_one]
    by_cases hle : δ₀ ^ 2 ≤ pairStat n j y
    · simpa [hle] using hle.trans (pair_psi_le_of_norm_one hu)
    · simp only [hle, ↓reduceIte, mul_zero]; positivity

private lemma continuous_phaseSyncDist_left {n : ℕ} (z : EuclideanSpace ℂ (Fin n)) :
    Continuous fun M : EuclideanSpace ℂ (Fin n) ↦ phaseSyncDist M z := by
  refine continuous_iff_continuousAt.2 fun M₀ ↦ Metric.continuousAt_iff.2 fun ε hε ↦ ⟨ε, hε, ?_⟩
  intro M hM
  have h12 := phaseSyncDist_triangle M M₀ z; have h21 := phaseSyncDist_triangle M₀ M z
  have hMM₀ : phaseSyncDist M M₀ < ε :=
    (phaseSyncDist_le_norm_sub M M₀).trans_lt (by simpa [dist_eq_norm] using hM)
  have hM₀M : phaseSyncDist M₀ M < ε := by rw [phaseSyncDist_symm]; exact hMM₀
  rw [Real.dist_eq, abs_lt]; constructor <;> linarith

private lemma wigner_shift_eq_map_properComplexGaussian {n : ℕ} (σ : ℝ)
    {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ complexUnitTorus n) :
    let mVec : StrictUpperFin n → ℂ := fun p ↦ z p.1.1 * star (z p.1.2)
    let Φ : (StrictUpperFin n → ℂ) → Matrix (Fin n) (Fin n) ℂ :=
      fun u ↦ (1 : Matrix (Fin n) (Fin n) ℂ) + hermitianOfStrictUpper fun p _ ↦ u p
    (properComplexWignerMeasure n σ).map (fun W ↦ Matrix.vecMulVec z.ofLp (star z.ofLp) + W) =
      (TauCeti.Probability.properComplexGaussianMeasure mVec (covMat n σ)).map Φ := by
  intro mVec Φ
  have hmap_herm : Measurable fun u : StrictUpperFin n → ℂ ↦
      hermitianOfStrictUpper fun p _ ↦ u p := (measurable_hermitianOfStrictUpper n).comp
    (measurable_pi_iff.2 fun p ↦ measurable_pi_iff.2 fun _ ↦ measurable_pi_apply p)
  have hΦ_meas : Measurable Φ := (measurable_const_add _).comp hmap_herm
  rw [wigner_eq_map_properComplexGaussian n σ, Measure.map_map (measurable_const_add _) hmap_herm]
  have hshift : (TauCeti.Probability.properComplexGaussianMeasure (0 : StrictUpperFin n → ℂ)
      (covMat n σ)).map (fun u ↦ (1 : Matrix (StrictUpperFin n) (StrictUpperFin n) ℂ) *ᵥ u +
        mVec) = TauCeti.Probability.properComplexGaussianMeasure mVec (covMat n σ) := by
    simpa using TauCeti.Probability.map_affine_properComplexGaussianMeasure
      (0 : StrictUpperFin n → ℂ) (covMat_posSemidef n σ) 1 mVec
  have hadd : (fun W ↦ Matrix.vecMulVec z.ofLp (star z.ofLp) + W) ∘
        (fun u : StrictUpperFin n → ℂ ↦ hermitianOfStrictUpper fun p _ ↦ u p) =
      Φ ∘ fun u ↦ (1 : Matrix (StrictUpperFin n) (StrictUpperFin n) ℂ) *ᵥ u + mVec := by
    ext u k l
    simp only [Function.comp_apply, Φ, Matrix.add_apply, Matrix.one_apply, Matrix.vecMulVec_apply,
      Pi.star_apply, Matrix.one_mulVec, Pi.add_apply]
    rcases lt_trichotomy k l with hkl | rfl | hlk
    · simp [hermitianOfStrictUpper_apply_of_lt _ hkl, hkl.ne, mVec, add_comm]
    · have h1 : z.ofLp k * star (z.ofLp k) = 1 := by
        rw [Complex.star_def, Complex.mul_conj', hz k]; norm_num
      simp only [RCLike.star_def, hermitianOfStrictUpper_apply_self, add_zero, ↓reduceIte]; exact h1
    · simp [hermitianOfStrictUpper_apply_of_gt _ hlk, hlk.ne', mVec, star_mul, add_comm]
  rw [hadd, ← Measure.map_map hΦ_meas (by fun_prop), hshift]

private lemma klDiv_hypercube_adjacent_le {n : ℕ} (hn : 2 ≤ n) {σ : ℝ} (hσ : Real.sqrt n ≤ σ)
    (j : Fin (n / 2)) (τ : Fin (n / 2) → Bool) :
    let w₀ : ℂ := Complex.exp (((1 / 2 : ℝ) : ℂ) * Complex.I)
    let mVec : EuclideanSpace ℂ (Fin n) → StrictUpperFin n → ℂ :=
      fun z p ↦ z p.1.1 * star (z p.1.2)
    let τ' := Function.update τ j (!(τ j))
    klDiv (TauCeti.Probability.properComplexGaussianMeasure
        (mVec (hypercubeVec n w₀ τ)) (covMat n σ))
      (TauCeti.Probability.properComplexGaussianMeasure
        (mVec (hypercubeVec n w₀ τ')) (covMat n σ)) ≤ ENNReal.ofReal (1 / 4) := by
  intro w₀ mVec τ'
  have hw₀ : ‖w₀‖ = 1 := Complex.norm_exp_ofReal_mul_I (1 / 2)
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hσ_pos : 0 < σ := lt_of_lt_of_le (Real.sqrt_pos.mpr hn_pos) hσ
  have hσ_sq : (n : ℝ) ≤ σ ^ 2 :=
    (Real.sq_sqrt hn_pos.le).symm.trans_le (pow_le_pow_left₀ (Real.sqrt_nonneg _) hσ 2)
  rw [show covMat n σ = ((σ ^ 2 : ℝ) : ℂ) • (1 : Matrix (StrictUpperFin n) (StrictUpperFin n) ℂ)
      from rfl, klDiv_properComplexGaussianMeasure_eq n hσ_pos]
  refine ENNReal.ofReal_le_ofReal ?_
  let j₀ : Fin n := ⟨j.1, by omega⟩
  let S_j : Finset (StrictUpperFin n) := Finset.univ.filter fun p ↦ p.1.1 = j₀ ∨ p.1.2 = j₀
  have hzero (p : StrictUpperFin n) (hp : p ∉ S_j) :
      mVec (hypercubeVec n w₀ τ) p - mVec (hypercubeVec n w₀ τ') p = 0 := by
    simp only [S_j, Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hp
    simp only [mVec, τ', hypercubeVec_update_eq_of_ne w₀ τ j (!(τ j)) (fun h ↦ hp.1 (Fin.ext h)),
      hypercubeVec_update_eq_of_ne w₀ τ j (!(τ j)) (fun h ↦ hp.2 (Fin.ext h)), sub_self]
  have hbound (p : StrictUpperFin n) :
      ‖mVec (hypercubeVec n w₀ τ) p - mVec (hypercubeVec n w₀ τ') p‖ ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
    by_cases hp : p ∈ S_j
    · have hz_diff (k : Fin n) : ‖hypercubeVec n w₀ τ k - hypercubeVec n w₀ τ' k‖ ≤ ‖w₀ - 1‖ := by
        by_cases hkK : k.1 < n / 2
        · cases h1 : τ ⟨k.1, hkK⟩ <;> cases h2 : τ' ⟨k.1, hkK⟩ <;>
            simp [hypercubeVec, hkK, h1, h2, norm_sub_rev (1 : ℂ) w₀]
        · simp [hypercubeVec, hkK]
      have hdecomp : hypercubeVec n w₀ τ p.1.1 * star (hypercubeVec n w₀ τ p.1.2) -
          hypercubeVec n w₀ τ' p.1.1 * star (hypercubeVec n w₀ τ' p.1.2) =
          (hypercubeVec n w₀ τ p.1.1 - hypercubeVec n w₀ τ' p.1.1) *
            star (hypercubeVec n w₀ τ p.1.2) + hypercubeVec n w₀ τ' p.1.1 *
            star (hypercubeVec n w₀ τ p.1.2 - hypercubeVec n w₀ τ' p.1.2) := by rw [star_sub]; ring
      have hz_norm : ‖mVec (hypercubeVec n w₀ τ) p - mVec (hypercubeVec n w₀ τ') p‖ ≤ ‖w₀ - 1‖ := by
        simp only [mVec]
        rcases (by simpa [S_j] using hp : p.1.1 = j₀ ∨ p.1.2 = j₀) with h1 | h2
        · have h2ne : p.1.2.1 ≠ j.1 := fun h ↦
            lt_irrefl _ (by have hlt := p.2; rwa [h1, Fin.ext h (b := j₀)] at hlt)
          rw [hdecomp, hypercubeVec_update_eq_of_ne w₀ τ j (!(τ j)) h2ne, sub_self, star_zero,
            mul_zero, add_zero, norm_mul, norm_star, hypercubeVec_mem_unitTorus hw₀ τ' p.1.2,
            mul_one]
          exact hz_diff p.1.1
        · have h1ne : p.1.1.1 ≠ j.1 := fun h ↦
            lt_irrefl _ (by have hlt := p.2; rwa [Fin.ext h (b := j₀), h2] at hlt)
          rw [hdecomp, hypercubeVec_update_eq_of_ne w₀ τ j (!(τ j)) h1ne, sub_self, zero_mul,
            zero_add, norm_mul, norm_star, hypercubeVec_mem_unitTorus hw₀ τ' p.1.1, one_mul]
          exact hz_diff p.1.2
      exact pow_le_pow_left₀ (norm_nonneg _) (hz_norm.trans norm_exp_half_I_sub_one_le) 2
    · simp [hzero p hp]
  have hcard : S_j.card ≤ n := by
    let emb : StrictUpperFin n → Fin n := fun p ↦ if p.1.1 = j₀ then p.1.2 else p.1.1
    have hinj : Set.InjOn emb (S_j : Set (StrictUpperFin n)) := fun p hp q hq heq ↦ by
      simp only [Finset.mem_coe, S_j, Finset.mem_filter, Finset.mem_univ, true_and] at hp hq
      by_cases hp1 : p.1.1 = j₀ <;> by_cases hq1 : q.1.1 = j₀ <;>
        simp only [emb, hp1, hq1, ↓reduceIte] at heq
      · ext <;> simp [hp1, hq1, heq]
      · have hq2 := hq.resolve_left hq1; exfalso; have := p.2; have := q.2; omega
      · have hp2 := hp.resolve_left hp1; exfalso; have := p.2; have := q.2; omega
      · have hp2 := hp.resolve_left hp1; have hq2 := hq.resolve_left hq1
        ext <;> simp [hp2, hq2, heq]
    exact (Finset.card_le_card_of_injOn emb (fun _ _ ↦ Finset.mem_univ _) hinj).trans_eq
      (Finset.card_fin n)
  have hcardR : (S_j.card : ℝ) ≤ n := by exact_mod_cast hcard
  calc (∑ p : StrictUpperFin n, ‖mVec (hypercubeVec n w₀ τ) p -
          mVec (hypercubeVec n w₀ τ') p‖ ^ 2) / σ ^ 2
      = (∑ p ∈ S_j, ‖mVec (hypercubeVec n w₀ τ) p -
          mVec (hypercubeVec n w₀ τ') p‖ ^ 2) / σ ^ 2 := by
        congr 1; exact (Finset.sum_subset (Finset.subset_univ S_j)
          fun p _ hp ↦ by simp [hzero p hp]).symm
    _ ≤ ((S_j.card : ℝ) * (1 / 2 : ℝ) ^ 2) / σ ^ 2 := div_le_div_of_nonneg_right
        ((Finset.sum_le_sum fun p _ ↦ hbound p).trans_eq (by simp)) (sq_nonneg σ)
    _ ≤ ((n : ℝ) * (1 / 4 : ℝ)) / (n : ℝ) :=
        div_le_div₀ (by positivity) (by nlinarith) hn_pos hσ_sq
    _ = 1 / 4 := by field_simp [hn_pos.ne']

/-- **Gao–Zhang minimax lower bound for noisy phase synchronization** (extended-nonnegative
Lebesgue risk): there exists a universal constant `c > 0` such that for all `n ≥ 2`, `σ ≥ √n`,
and every measurable estimator `est : Matrix (Fin n) (Fin n) ℂ → EuclideanSpace ℂ (Fin n)`, some
`z_s ∈ complexUnitTorus n` incurs expected squared phase distance at least `c * n`. -/
theorem gao_zhang_phaseSync_minimax_lower_bound :
    ∃ c > 0, ∀ {n : ℕ}, 2 ≤ n → ∀ {σ : ℝ}, Real.sqrt n ≤ σ →
      ∀ est : Matrix (Fin n) (Fin n) ℂ → EuclideanSpace ℂ (Fin n), Measurable est →
        ∃ z_s ∈ complexUnitTorus n,
          ENNReal.ofReal (c * (n : ℝ)) ≤
            ∫⁻ W, ENNReal.ofReal
              (phaseSyncDist (est (Matrix.vecMulVec z_s.ofLp (star z_s.ofLp) + W)) z_s ^ 2)
              ∂properComplexWignerMeasure n σ := by
  classical
  let w₀ : ℂ := Complex.exp (((1 / 2 : ℝ) : ℂ) * Complex.I)
  have hw₀ : ‖w₀‖ = 1 := Complex.norm_exp_ofReal_mul_I (1 / 2)
  let δ₀ : ℝ := ‖w₀ - 1‖ / 4
  have hδ₀_pos : 0 < δ₀ := div_pos norm_exp_half_I_sub_one_pos (by norm_num)
  refine ⟨δ₀ ^ 2 / 12, by positivity, fun {n} hn {σ} hσ est hest ↦ ?_⟩
  let K : ℕ := n / 2
  let zτ : (Fin K → Bool) → EuclideanSpace ℂ (Fin n) := hypercubeVec n w₀
  have hzτ_mem (τ : Fin K → Bool) : zτ τ ∈ complexUnitTorus n := hypercubeVec_mem_unitTorus hw₀ τ
  let mVec (z : EuclideanSpace ℂ (Fin n)) (p : StrictUpperFin n) : ℂ := z p.1.1 * star (z p.1.2)
  let Φ : (StrictUpperFin n → ℂ) → Matrix (Fin n) (Fin n) ℂ :=
    fun u ↦ (1 : Matrix (Fin n) (Fin n) ℂ) + hermitianOfStrictUpper fun p _ ↦ u p
  have hΦ_meas : Measurable Φ := (measurable_const_add _).comp
    ((measurable_hermitianOfStrictUpper n).comp
      (measurable_pi_iff.2 fun p ↦ measurable_pi_iff.2 fun _ ↦ measurable_pi_apply p))
  let est' : (StrictUpperFin n → ℂ) → EuclideanSpace ℂ (Fin n) := est ∘ Φ
  let μ : (Fin K → Bool) → Measure (StrictUpperFin n → ℂ) := fun τ ↦
    TauCeti.Probability.properComplexGaussianMeasure (mVec (zτ τ)) (covMat n σ)
  let A : Fin K → Bool → Set (EuclideanSpace ℂ (Fin n)) := fun j b ↦
    if b then {y | pairStat n j y < δ₀ ^ 2} else {y | δ₀ ^ 2 ≤ pairStat n j y}
  have hA_meas (j : Fin K) (b : Bool) : MeasurableSet (A j b) := by
    have hcont : Continuous (pairStat n j) := by unfold pairStat; fun_prop
    cases b <;> [exact (isClosed_le continuous_const hcont).measurableSet;
      exact (isOpen_lt hcont continuous_const).measurableSet]
  let E : Fin K → Bool → Set (StrictUpperFin n → ℂ) := fun j b ↦ est' ⁻¹' (A j b)
  have hE_meas (j : Fin K) (b : Bool) : MeasurableSet (E j b) :=
    (hA_meas j b).preimage (hest.comp hΦ_meas)
  have hE_compl (j : Fin K) : (E j true)ᶜ = E j false := by ext u; simp [E, A]
  have hrisk_ge (τ : Fin K → Bool) :
      ENNReal.ofReal (δ₀ ^ 2 * ∑ j : Fin K, (μ τ).real (E j (τ j))) ≤
        ∫⁻ W, ENNReal.ofReal
          (phaseSyncDist (est (Matrix.vecMulVec (zτ τ).ofLp (star (zτ τ).ofLp) + W)) (zτ τ) ^ 2)
          ∂properComplexWignerMeasure n σ := by
    have hmeas_lhs : Measurable fun M : Matrix (Fin n) (Fin n) ℂ ↦
        ENNReal.ofReal (phaseSyncDist (est M) (zτ τ) ^ 2) := ENNReal.measurable_ofReal.comp
      (((continuous_phaseSyncDist_left (zτ τ)).measurable.comp hest).pow_const 2)
    rw [(lintegral_map hmeas_lhs (measurable_const_add _)).symm,
      wigner_shift_eq_map_properComplexGaussian σ (hzτ_mem τ), lintegral_map hmeas_lhs hΦ_meas]
    have hpt (u : StrictUpperFin n → ℂ) :
        ∑ j : Fin K, (E j (τ j)).indicator (fun _ ↦ ENNReal.ofReal (δ₀ ^ 2)) u ≤
          ENNReal.ofReal (phaseSyncDist (est' u) (zτ τ) ^ 2) := by
      have hsum_eq : ∑ j : Fin K, (E j (τ j)).indicator (fun _ ↦ ENNReal.ofReal (δ₀ ^ 2)) u =
          ENNReal.ofReal (δ₀ ^ 2 * ∑ j : Fin K,
            (if (if τ j then pairStat n j (est' u) < δ₀ ^ 2
              else δ₀ ^ 2 ≤ pairStat n j (est' u)) then (1 : ℝ) else 0)) := by
        rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by split_ifs <;> positivity]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hmem : u ∈ E j (τ j) ↔
            if τ j then pairStat n j (est' u) < δ₀ ^ 2 else δ₀ ^ 2 ≤ pairStat n j (est' u) := by
          cases τ j <;> simp [E, A]
        by_cases hu : u ∈ E j (τ j)
        · simp [Set.indicator_of_mem hu, hmem.mp hu]
        · simp [Set.indicator_of_notMem hu, mt hmem.mpr hu]
      exact hsum_eq ▸ ENNReal.ofReal_le_ofReal (phaseSyncDist_hypercube_ge τ (est' u))
    refine le_trans ?_ (lintegral_mono hpt)
    rw [lintegral_finsetSum _ fun j _ ↦ measurable_const.indicator (hE_meas j (τ j))]
    simp_rw [lintegral_indicator_const (hE_meas _ _)]
    rw [← Finset.mul_sum, ENNReal.ofReal_mul (sq_nonneg δ₀),
      ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ measureReal_nonneg]
    simp_rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]; exact le_rfl
  have hpair_ge (j : Fin K) (τ : Fin K → Bool) :
      let τ' := Function.update τ j (!(τ j))
      1 / 2 ≤ (μ τ).real (E j (τ j)) + (μ τ').real (E j (τ' j)) := by
    intro τ'
    have hpins := (TauCeti.two_mul_sq_measureReal_sub_le_klDiv (μ := μ τ) (ν := μ τ')
      (hE_meas j true)).trans (klDiv_hypercube_adjacent_le hn hσ j τ)
    have hpins_real : 2 * ((μ τ).real (E j true) - (μ τ').real (E j true)) ^ 2 ≤ 1 / 4 :=
      (ENNReal.ofReal_le_ofReal_iff (by norm_num)).mp hpins
    have habs : |(μ τ).real (E j true) - (μ τ').real (E j true)| ≤ 1 / 2 :=
      abs_le.mpr ⟨by nlinarith, by nlinarith⟩
    have hcomp (ρ : Measure (StrictUpperFin n → ℂ)) [IsProbabilityMeasure ρ] :
        ρ.real (E j false) = 1 - ρ.real (E j true) := by
      rw [← hE_compl j, measureReal_compl (hE_meas j true), probReal_univ]
    cases hτj : τ j <;>
      [rw [show τ' j = true by simp [τ', hτj], hcomp (μ τ)];
       rw [show τ' j = false by simp [τ', hτj], hcomp (μ τ')]] <;>
      linarith [(abs_le.mp habs).1, (abs_le.mp habs).2]
  have hcol_sum (j : Fin K) :
      ((2 : ℝ) ^ K) / 4 ≤ ∑ τ : Fin K → Bool, (μ τ).real (E j (τ j)) := by
    let flip : (Fin K → Bool) → (Fin K → Bool) := fun τ ↦ Function.update τ j (!(τ j))
    have hflip_inv : Function.Involutive flip := fun τ ↦ by
      ext k; by_cases hk : k = j <;> simp [flip, hk]
    have hbij := Fintype.sum_bijective flip hflip_inv.bijective
      (fun τ ↦ (μ (flip τ)).real (E j (flip τ j))) (fun τ ↦ (μ τ).real (E j (τ j))) fun _ ↦ rfl
    have h2 : ∑ _τ : Fin K → Bool, (1 / 2 : ℝ) ≤
        ∑ τ : Fin K → Bool, ((μ τ).real (E j (τ j)) + (μ (flip τ)).real (E j (flip τ j))) :=
      Finset.sum_le_sum fun τ _ ↦ hpair_ge j τ
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, Finset.sum_add_distrib,
      hbij] at h2
    linarith
  have hexists_τ : ∃ τ : Fin K → Bool, (K : ℝ) / 4 ≤ ∑ j : Fin K, (μ τ).real (E j (τ j)) := by
    by_contra! hlt
    have h1 : ((2 : ℝ) ^ K) * ((K : ℝ) / 4) ≤
        ∑ τ : Fin K → Bool, ∑ j : Fin K, (μ τ).real (E j (τ j)) := by
      rw [Finset.sum_comm, show ((2 : ℝ) ^ K) * ((K : ℝ) / 4) = ∑ _j : Fin K, ((2 : ℝ) ^ K) / 4
        from by simp [Finset.sum_const]; ring]
      exact Finset.sum_le_sum fun j _ ↦ hcol_sum j
    have h2 : ∑ τ : Fin K → Bool, ∑ j : Fin K, (μ τ).real (E j (τ j)) <
        ∑ _τ : Fin K → Bool, ((K : ℝ) / 4) :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun τ _ ↦ hlt τ
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat] at h2
    linarith
  obtain ⟨τ₀, hτ₀⟩ := hexists_τ
  have hnK : (n : ℝ) ≤ 3 * (K : ℝ) := by exact_mod_cast (by omega : n ≤ 3 * K)
  have hcn : (δ₀ ^ 2 / 12) * (n : ℝ) ≤ δ₀ ^ 2 * ∑ j : Fin K, (μ τ₀).real (E j (τ₀ j)) := by
    nlinarith [sq_nonneg δ₀]
  exact ⟨zτ τ₀, hzτ_mem τ₀, (ENNReal.ofReal_le_ofReal hcn).trans (hrisk_ge τ₀)⟩

/-- Bochner integral form of the Gao–Zhang minimax lower bound under an integrability hypothesis
on the squared phase-synchronization risk. -/
theorem gao_zhang_phaseSync_minimax_lower_bound_integral :
    ∃ c > 0, ∀ {n : ℕ}, 2 ≤ n → ∀ {σ : ℝ}, Real.sqrt n ≤ σ →
      ∀ est : Matrix (Fin n) (Fin n) ℂ → EuclideanSpace ℂ (Fin n), Measurable est →
        (∀ z_s ∈ complexUnitTorus n, Integrable
          (fun W ↦ phaseSyncDist (est (Matrix.vecMulVec z_s.ofLp (star z_s.ofLp) + W)) z_s ^ 2)
          (properComplexWignerMeasure n σ)) →
        ∃ z_s ∈ complexUnitTorus n,
          c * (n : ℝ) ≤
            ∫ W, phaseSyncDist (est (Matrix.vecMulVec z_s.ofLp (star z_s.ofLp) + W)) z_s ^ 2
              ∂properComplexWignerMeasure n σ := by
  obtain ⟨c, hc, hmain⟩ := gao_zhang_phaseSync_minimax_lower_bound
  refine ⟨c, hc, fun {n} hn {σ} hσ est hest hint ↦ ?_⟩
  obtain ⟨z_s, hz_s, hlin⟩ := hmain hn hσ est hest
  rw [← ofReal_integral_eq_lintegral_ofReal (hint z_s hz_s)
    (ae_of_all _ fun _ ↦ sq_nonneg _)] at hlin
  exact ⟨z_s, hz_s, (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun _ ↦ sq_nonneg _)).mp hlin⟩

/-- Bochner integral form of the Gao–Zhang minimax lower bound for estimators taking values in
`Optimization.complexUnitTorus n`. -/
theorem gao_zhang_phaseSync_minimax_lower_bound_of_mem_unitTorus :
    ∃ c > 0, ∀ {n : ℕ}, 2 ≤ n → ∀ {σ : ℝ}, Real.sqrt n ≤ σ →
      ∀ est : Matrix (Fin n) (Fin n) ℂ → EuclideanSpace ℂ (Fin n), Measurable est →
        (∀ M, est M ∈ complexUnitTorus n) →
        ∃ z_s ∈ complexUnitTorus n,
          c * (n : ℝ) ≤
            ∫ W, phaseSyncDist (est (Matrix.vecMulVec z_s.ofLp (star z_s.ofLp) + W)) z_s ^ 2
              ∂properComplexWignerMeasure n σ := by
  obtain ⟨c, hc, hmain⟩ := gao_zhang_phaseSync_minimax_lower_bound_integral
  refine ⟨c, hc, fun {n} hn {σ} hσ est hest htorus ↦ hmain hn hσ est hest fun z_s hz_s ↦ ?_⟩
  have hmeas : Measurable fun W ↦
      phaseSyncDist (est (Matrix.vecMulVec z_s.ofLp (star z_s.ofLp) + W)) z_s ^ 2 :=
    (((continuous_phaseSyncDist_left z_s).measurable.comp hest).comp
      (measurable_const_add _)).pow_const 2
  refine (integrable_const (4 * (n : ℝ))).mono' hmeas.aestronglyMeasurable (ae_of_all _ fun W ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have h3 : ‖est (Matrix.vecMulVec z_s.ofLp (star z_s.ofLp) + W) - z_s‖ ≤ 2 * Real.sqrt n :=
    (norm_sub_le _ _).trans_eq
      (by rw [norm_eq_sqrt_of_mem_unitTorus (htorus _), norm_eq_sqrt_of_mem_unitTorus hz_s]; ring)
  have hsq := pow_le_pow_left₀ (phaseSyncDist_nonneg _ _)
    ((phaseSyncDist_le_norm_sub _ _).trans h3) 2
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)] at hsq; linarith

end GaoZhangMinimax

end Optimization
