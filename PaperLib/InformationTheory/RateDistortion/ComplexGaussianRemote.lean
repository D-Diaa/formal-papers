module

public import PaperLib.InformationTheory.KullbackLeibler.ChannelCapacity
public import PaperLib.InformationTheory.RateDistortion.ComplexGaussianAchievability
public import PaperLib.Probability.Gaussian.ComplexEstimation.BayesianMMSE
public import Mathlib.Probability.Kernel.Composition.CompProd
public import Mathlib.Probability.Kernel.Composition.MapComap

import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments

/-!
# Remote Vector Complex Gaussian Rate-Distortion

Pythagorean mean-square error decomposition and data-processing rate-distortion lower bounds for
remote complex Gaussian linear observation models `Y = X *ᵥ H + W` under conditional independence
and arbitrary Markov kernels, together with a concrete `Fin 2` remote witness.

## Main declarations

- `InformationTheory.indepFun_sub_clmmseEst_of_compProd_kernel`,
  `InformationTheory.integral_norm_sq_sub_eq_mmse_add`,
  `InformationTheory.integral_norm_sq_sub_kernel_eq_mmse_add`,
  `InformationTheory.remoteComplexGaussianDistortionRate_le`,
  `InformationTheory.remoteComplexGaussianDistortionRate_le_of_toReal_mutualInfo_le`,
  `InformationTheory.remoteComplexGaussianDistortionRate_le_of_kernel`:
  conditional independence of the LMMSE error under Markov kernels, Pythagorean MSE decomposition,
  and remote complex Gaussian distortion-rate lower bounds.
- `InformationTheory.exists_remoteComplexGaussian_witness_fin_two`:
  concrete `Fin 2` remote complex Gaussian estimation and rate-distortion sharpness witness.

## References

- K. Eswaran and M. Gastpar, *Remote source coding under Gaussian noise: Dueling roles of power
  and bandwidth*, IEEE Trans. Inf. Theory **65** (2019), no. 8, 4836–4848.
-/

public section

noncomputable section

open Filter MeasureTheory PaperLib.ProbabilityTheory ProbabilityTheory Real Set
open scoped BigOperators ComplexOrder ENNReal Matrix NNReal Topology

namespace InformationTheory

/-! ### Section 1: Remote complex Gaussian MMSE decomposition and rate-distortion -/

section RemoteGaussian

private lemma log_two_pos_cgr : 0 < Real.log 2 := Real.log_pos one_lt_two

private lemma measurable_clmmseEst_cgr {n m : Type*} [Fintype m] [DecidableEq m]
    (μX : n → ℂ) (μY : m → ℂ) (covXY : Matrix n m ℂ) (covYY : Matrix m m ℂ) :
    Measurable (clmmseEst μX μY covXY covYY) := by
  refine measurable_pi_iff.mpr fun i ↦ ?_
  have h : (fun y : m → ℂ ↦ clmmseEst μX μY covXY covYY y i) =
      fun y ↦ μX i + ∑ j : m, clmmseGain covXY covYY i j * (y j - μY j) := by
    ext y; simp [clmmseEst_apply, Matrix.mulVec, dotProduct]
  rw [h]
  exact measurable_const.add (Finset.measurable_sum Finset.univ fun j _ ↦
    ((measurable_pi_apply j).sub measurable_const).const_mul _)

private lemma norm_sq_add_complex_cgr (a b : ℂ) :
    ‖a + b‖ ^ 2 = ‖a‖ ^ 2 + 2 * (a * star b).re + ‖b‖ ^ 2 := by
  rw [norm_sq_eq_re_mul_star, norm_sq_eq_re_mul_star, norm_sq_eq_re_mul_star]
  simp only [star_add, add_mul, mul_add, Complex.add_re, RCLike.star_def, Complex.mul_re,
    Complex.conj_re, Complex.conj_im]; ring

private lemma remote_model_moments {Ω n m : Type*} [MeasurableSpace Ω] [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] {P : Measure Ω} {C_H : Matrix n n ℂ} {C_W : Matrix m m ℂ}
    (X : Matrix m n ℂ) {H : Ω → n → ℂ} {W : Ω → m → ℂ}
    (hCH : C_H.PosSemidef) (hCW : C_W.PosDef)
    (hH : HasLaw H (TauCeti.Probability.properComplexGaussianMeasure 0 C_H) P)
    (hW : HasLaw W (TauCeti.Probability.properComplexGaussianMeasure 0 C_W) P)
    (hHW : H ⟂ᵢ[P] W) :
    let Y : Ω → m → ℂ := fun ω ↦ X *ᵥ H ω + W ω
    let est : (m → ℂ) → (n → ℂ) := clmmseEst 0 0 (C_H * Xᴴ) (X * C_H * Xᴴ + C_W)
    let C_U : Matrix n n ℂ := C_H * Xᴴ * (X * C_H * Xᴴ + C_W)⁻¹ * X * C_H
    (∀ i, MemLp (fun ω ↦ H ω i) 2 P) ∧
    (∀ j, MemLp (fun ω ↦ Y ω j) 2 P) ∧
    cvecMean P H = 0 ∧
    cvecMean P Y = 0 ∧
    cvecCrossCov P H Y = C_H * Xᴴ ∧
    cvecCov P Y = X * C_H * Xᴴ + C_W ∧
    (cvecCov P Y).PosDef ∧
    (∀ y, est y = clmmseEst (cvecMean P H) (cvecMean P Y) (cvecCrossCov P H Y)
      (cvecCov P Y) y) ∧
    C_U.PosSemidef ∧
    HasLaw (fun ω ↦ est (Y ω)) (TauCeti.Probability.properComplexGaussianMeasure 0 C_U) P ∧
    ∫ ω, ∑ i : n, ‖H ω i - est (Y ω) i‖ ^ 2 ∂P = (C_H - C_U).trace.re := by
  have hP : IsProbabilityMeasure P := hH.isProbabilityMeasure
  have hH_circ : HasLaw H (circularComplexGaussian 0 C_H) P := by
    rwa [circularComplexGaussian_eq_properComplexGaussianMeasure]
  have hW_circ : HasLaw W (circularComplexGaussian 0 C_W) P := by
    rwa [circularComplexGaussian_eq_properComplexGaussianMeasure]
  have hHlp := memLp_of_hasLaw_circularComplexGaussian hH_circ
  have hWlp := memLp_of_hasLaw_circularComplexGaussian hW_circ
  have hHint : ∀ i, Integrable (fun ω ↦ H ω i) P := fun i ↦ (hHlp i).integrable one_le_two
  have hWint : ∀ j, Integrable (fun ω ↦ W ω j) P := fun j ↦ (hWlp j).integrable one_le_two
  have hHmean := cvecMean_of_hasLaw_circularComplexGaussian hH_circ
  have hWmean := cvecMean_of_hasLaw_circularComplexGaussian hW_circ
  have hHcov := cvecCov_of_hasLaw_circularComplexGaussian hCH hH_circ
  have hWcov := cvecCov_of_hasLaw_circularComplexGaussian hCW.posSemidef hW_circ
  let Y : Ω → m → ℂ := fun ω ↦ X *ᵥ H ω + W ω
  have hYlp : ∀ j, MemLp (fun ω ↦ Y ω j) 2 P := fun j ↦ (memLp_cvec_mulVec X hHlp j).add (hWlp j)
  have hYmean : cvecMean P Y = 0 := by
    rw [cvecMean_add (integrable_cvec_mulVec X hHint) hWint, cvecMean_mulVec X hHint,
      hHmean, hWmean, Matrix.mulVec_zero, add_zero]
  have hXH_W_uncorr : IsCVecUncorrelated P (fun ω ↦ X *ᵥ H ω) W :=
    isCVecUncorrelated_mulVec_left hHlp hWlp
      (PaperLib.ProbabilityTheory.IndepFun.isCVecUncorrelated hHW hHlp hWlp) X
  have hYcov : cvecCov P Y = X * C_H * Xᴴ + C_W := by
    rw [cvecCov_add_of_isCVecUncorrelated (memLp_cvec_mulVec X hHlp) hWlp hXH_W_uncorr,
      cvecCov_mulVec X hHlp, hHcov, hWcov]
  have hHYcross : cvecCrossCov P H Y = C_H * Xᴴ := by
    rw [cvecCrossCov_add_right hHlp (memLp_cvec_mulVec X hHlp) hWlp,
      cvecCrossCov_mulVec_right X hHlp hHlp, cvecCrossCov_self, hHcov,
      cvecCrossCov_eq_zero_of_isCVecUncorrelated
        (PaperLib.ProbabilityTheory.IndepFun.isCVecUncorrelated hHW hHlp hWlp), add_zero]
  have hYY_pd : (cvecCov P Y).PosDef := by
    rw [hYcov]; exact hCW.posSemidef_add (hCH.mul_mul_conjTranspose_same X)
  let K : Matrix n m ℂ := clmmseGain (C_H * Xᴴ) (X * C_H * Xᴴ + C_W)
  let C_U : Matrix n n ℂ := C_H * Xᴴ * (X * C_H * Xᴴ + C_W)⁻¹ * X * C_H
  have hCU_eq : C_U = K * (X * C_H * Xᴴ + C_W) * Kᴴ := by
    have hYY_pd' : (X * C_H * Xᴴ + C_W).PosDef := hYcov ▸ hYY_pd
    have hq := clmmseGain_mul_mul_conjTranspose (C_H * Xᴴ) hYY_pd'.isHermitian hYY_pd'.isUnit
    have hadj : (C_H * Xᴴ)ᴴ = X * C_H := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hCH.isHermitian.eq]
    rw [hadj] at hq
    simpa [C_U, K, Matrix.mul_assoc] using hq.symm
  have hCU_psd : C_U.PosSemidef := by
    rw [hCU_eq]; exact (hYcov ▸ hYY_pd).posSemidef.mul_mul_conjTranspose_same K
  let mulX : (n → ℂ) → (m → ℂ) := fun h ↦ X *ᵥ h
  have hmulX : Measurable mulX := measurable_pi_iff.mpr fun i ↦
    Finset.measurable_sum Finset.univ fun j _ ↦ (measurable_pi_apply j).const_mul _
  have hY_law : HasLaw Y (circularComplexGaussian 0 (X * C_H * Xᴴ + C_W)) P := by
    have hXH := hasLaw_mulVec_circularComplexGaussian hCH hH_circ X
    have hXH_W : (fun ω ↦ X *ᵥ H ω) ⟂ᵢ[P] W := hHW.comp hmulX measurable_id
    simpa [Y] using hasLaw_add_circularComplexGaussian_of_indepFun
      (hCH.mul_mul_conjTranspose_same X) hCW.posSemidef hXH hW_circ hXH_W
  have hU_law : HasLaw (fun ω ↦ clmmseEst 0 0 (C_H * Xᴴ) (X * C_H * Xᴴ + C_W) (Y ω))
      (TauCeti.Probability.properComplexGaussianMeasure 0 C_U) P := by
    have hlin : (fun ω ↦ clmmseEst 0 0 (C_H * Xᴴ) (X * C_H * Xᴴ + C_W) (Y ω)) =
        fun ω ↦ K *ᵥ Y ω := by
      ext ω i; simp [K]
    rw [hlin, ← circularComplexGaussian_eq_properComplexGaussianMeasure, hCU_eq]
    simpa only [Matrix.mulVec_zero] using
      hasLaw_mulVec_circularComplexGaussian (hYcov ▸ hYY_pd).posSemidef hY_law K
  have hSchur : (C_H - C_H * Xᴴ * (X * C_H * Xᴴ + C_W)⁻¹ * (C_H * Xᴴ)ᴴ) = C_H - C_U := by
    have hadj : (C_H * Xᴴ)ᴴ = X * C_H := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hCH.isHermitian.eq]
    rw [hadj]; simp [C_U, Matrix.mul_assoc]
  have hmse : ∫ ω, ∑ i : n, ‖H ω i - clmmseEst 0 0 (C_H * Xᴴ) (X * C_H * Xᴴ + C_W) (Y ω) i‖ ^ 2 ∂P =
      (C_H - C_U).trace.re := by
    have hrew : (fun ω ↦ ∑ i : n,
          ‖H ω i - clmmseEst 0 0 (C_H * Xᴴ) (X * C_H * Xᴴ + C_W) (Y ω) i‖ ^ 2) =
        fun ω ↦ ∑ i : n, ‖H ω i - clmmseEst (cvecMean P H) (cvecMean P Y)
          (cvecCrossCov P H Y) (cvecCov P Y) (Y ω) i‖ ^ 2 := by
      ext ω; simp [hHmean, hYmean, hHYcross, hYcov]
    rw [hrew, integral_norm_sq_sub_clmmseEst_of_posDef hHlp hYlp hYY_pd,
      hHcov, hHYcross, hYcov, hSchur]
  refine ⟨hHlp, hYlp, hHmean, hYmean, hHYcross, hYcov, hYY_pd, fun y ↦ ?_,
    hCU_psd, hU_law, hmse⟩
  dsimp only [Y] at hYmean hHYcross hYcov
  rw [hHmean, hYmean, hHYcross, hYcov]

/-- **Conditional independence of remote MMSE error under arbitrary Markov kernels**: for any
circularly symmetric complex Gaussian linear observation model `Y = X *ᵥ H + W` and any Markov
kernel `κ : Kernel (m → ℂ) (n → ℂ)`, on the semi-direct product
`Q = (P.map (H, Y)) ⊗ₘ (κ.comap Prod.snd measurable_snd)` representing `(H, Y, Hhat)`, the
LMMSE estimation error `H - U` is independent of `(Y, Hhat)`. -/
theorem indepFun_sub_clmmseEst_of_compProd_kernel {Ω n m : Type*} [MeasurableSpace Ω]
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    {P : Measure Ω} {C_H : Matrix n n ℂ} {C_W : Matrix m m ℂ} (X : Matrix m n ℂ)
    {H : Ω → n → ℂ} {W : Ω → m → ℂ}
    (hCH : C_H.PosSemidef) (hCW : C_W.PosDef)
    (hH : HasLaw H (TauCeti.Probability.properComplexGaussianMeasure 0 C_H) P)
    (hW : HasLaw W (TauCeti.Probability.properComplexGaussianMeasure 0 C_W) P)
    (hHW : H ⟂ᵢ[P] W) (κ : Kernel (m → ℂ) (n → ℂ)) [IsMarkovKernel κ] :
    let μ_HY : Measure ((n → ℂ) × (m → ℂ)) := P.map fun ω ↦ (H ω, X *ᵥ H ω + W ω)
    let Q : Measure (((n → ℂ) × (m → ℂ)) × (n → ℂ)) :=
      μ_HY ⊗ₘ (κ.comap Prod.snd measurable_snd)
    (fun q : ((n → ℂ) × (m → ℂ)) × (n → ℂ) ↦
        q.1.1 - clmmseEst 0 0 (C_H * Xᴴ) (X * C_H * Xᴴ + C_W) q.1.2) ⟂ᵢ[Q]
      (fun q : ((n → ℂ) × (m → ℂ)) × (n → ℂ) ↦ (q.1.2, q.2)) := by
  have hP : IsProbabilityMeasure P := hH.isProbabilityMeasure
  have hH_circ : HasLaw H (circularComplexGaussian 0 C_H) P := by
    rwa [circularComplexGaussian_eq_properComplexGaussianMeasure]
  have hW_circ : HasLaw W (circularComplexGaussian 0 C_W) P := by
    rwa [circularComplexGaussian_eq_properComplexGaussianMeasure]
  let est : (m → ℂ) → (n → ℂ) := clmmseEst 0 0 (C_H * Xᴴ) (X * C_H * Xᴴ + C_W)
  let Y : Ω → m → ℂ := fun ω ↦ X *ᵥ H ω + W ω
  let μ_HY : Measure ((n → ℂ) × (m → ℂ)) := P.map fun ω ↦ (H ω, Y ω)
  let η : Kernel ((n → ℂ) × (m → ℂ)) (n → ℂ) := κ.comap Prod.snd measurable_snd
  let Q : Measure (((n → ℂ) × (m → ℂ)) × (n → ℂ)) := μ_HY ⊗ₘ η
  let mulX : (n → ℂ) → (m → ℂ) := fun h ↦ X *ᵥ h
  have hmulX : Measurable mulX := measurable_pi_iff.mpr fun i ↦
    Finset.measurable_sum Finset.univ fun j _ ↦ (measurable_pi_apply j).const_mul _
  have hY_meas : AEMeasurable Y P := (hmulX.comp_aemeasurable hH.aemeasurable).add hW.aemeasurable
  have hHY_meas : AEMeasurable (fun ω ↦ (H ω, Y ω)) P := hH.aemeasurable.prodMk hY_meas
  have hμ_HY : IsProbabilityMeasure μ_HY :=
    (Measure.isProbabilityMeasure_map_iff hHY_meas).mpr hP
  have hQ_prob : IsProbabilityMeasure Q := inferInstance
  let E : ((n → ℂ) × (m → ℂ)) → (n → ℂ) := fun p ↦ p.1 - est p.2
  have hE_meas : Measurable E :=
    measurable_fst.sub ((measurable_clmmseEst_cgr _ _ _ _).comp measurable_snd)
  have hind_P : (fun ω ↦ H ω - est (Y ω)) ⟂ᵢ[P] Y := by
    simpa only [Matrix.mulVec_zero, est, Y] using
      indepFun_sub_clmmseEst_of_circularComplexGaussian X hCH hCW hH_circ hW_circ hHW
  have hE_ind : E ⟂ᵢ[μ_HY] Prod.snd := by
    rw [indepFun_iff_map_prod_eq_prod_map_map hE_meas.aemeasurable measurable_snd.aemeasurable]
    have hmap_joint : μ_HY.map (fun p ↦ (E p, p.2)) = P.map (fun ω ↦ (H ω - est (Y ω), Y ω)) := by
      rw [AEMeasurable.map_map_of_aemeasurable
        (hE_meas.prodMk measurable_snd).aemeasurable hHY_meas]
      rfl
    have hmap_E : μ_HY.map E = P.map (fun ω ↦ H ω - est (Y ω)) := by
      rw [AEMeasurable.map_map_of_aemeasurable hE_meas.aemeasurable hHY_meas]; rfl
    have hmap_snd : μ_HY.map Prod.snd = P.map Y := by
      rw [AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable hHY_meas]; rfl
    rw [hmap_joint, hmap_E, hmap_snd]
    exact (indepFun_iff_map_prod_eq_prod_map_map
      (hH.aemeasurable.sub ((measurable_clmmseEst_cgr _ _ _ _).comp_aemeasurable hY_meas))
      hY_meas).mp hind_P
  let f₁ : ((n → ℂ) × (m → ℂ)) × (n → ℂ) → (n → ℂ) := fun q ↦ E q.1
  let f₂ : ((n → ℂ) × (m → ℂ)) × (n → ℂ) → (m → ℂ) × (n → ℂ) := fun q ↦ (q.1.2, q.2)
  have hf₁ : Measurable f₁ := hE_meas.comp measurable_fst
  have hf₂ : Measurable f₂ := (measurable_snd.comp measurable_fst).prodMk measurable_snd
  rw [indepFun_iff_map_prod_eq_prod_map_map hf₁.aemeasurable hf₂.aemeasurable]
  refine (Measure.prod_eq fun A B hA hB ↦ ?_).symm
  rw [Measure.map_apply (hf₁.prodMk hf₂) (hA.prod hB)]
  have hpre : (fun q ↦ (f₁ q, f₂ q)) ⁻¹' (A ×ˢ B) =
      {q : ((n → ℂ) × (m → ℂ)) × (n → ℂ) | E q.1 ∈ A ∧ (q.1.2, q.2) ∈ B} := rfl
  have hpre_meas : MeasurableSet
      {q : ((n → ℂ) × (m → ℂ)) × (n → ℂ) | E q.1 ∈ A ∧ (q.1.2, q.2) ∈ B} :=
    (hA.preimage (hE_meas.comp measurable_fst)).inter
      (hB.preimage ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  rw [hpre, Measure.compProd_apply hpre_meas]
  have hslice : ∀ p : (n → ℂ) × (m → ℂ),
      (η p) (Prod.mk p ⁻¹' {q | E q.1 ∈ A ∧ (q.1.2, q.2) ∈ B}) =
        A.indicator (1 : (n → ℂ) → ℝ≥0∞) (E p) * (κ p.2) (Prod.mk p.2 ⁻¹' B) := fun p ↦ by
    by_cases hpA : E p ∈ A
    · have hset : (Prod.mk p ⁻¹' {q | E q.1 ∈ A ∧ (q.1.2, q.2) ∈ B}) = Prod.mk p.2 ⁻¹' B := by
        ext hhat; simp [hpA]
      simp [η, hpA, hset]
    · have hset : (Prod.mk p ⁻¹' {q | E q.1 ∈ A ∧ (q.1.2, q.2) ∈ B}) = ∅ := by
        ext hhat; simp [hpA]
      rw [hset, measure_empty, Set.indicator_of_notMem hpA, zero_mul]
  change ∫⁻ p, (η p) (Prod.mk p ⁻¹' {q | E q.1 ∈ A ∧ (q.1.2, q.2) ∈ B}) ∂μ_HY =
    (Q.map f₁) A * (Q.map f₂) B
  rw [lintegral_congr hslice]
  let g₁ : (n → ℂ) → ℝ≥0∞ := A.indicator 1
  let g₂ : (m → ℂ) → ℝ≥0∞ := fun y ↦ (κ y) (Prod.mk y ⁻¹' B)
  have hg₁ : Measurable g₁ := measurable_const.indicator hA
  have hg₂ : Measurable g₂ := Kernel.measurable_kernel_prodMk_left hB
  have hl : ∫⁻ p, g₁ (E p) * g₂ p.2 ∂μ_HY =
      ∫⁻ r : (n → ℂ) × (m → ℂ), g₁ r.1 * g₂ r.2 ∂(μ_HY.map fun p ↦ (E p, p.2)) :=
    (lintegral_map ((hg₁.comp measurable_fst).mul (hg₂.comp measurable_snd))
      (hE_meas.prodMk measurable_snd)).symm
  have hfactor : ∫⁻ p, g₁ (E p) * g₂ p.2 ∂μ_HY =
      (∫⁻ u, g₁ u ∂(μ_HY.map E)) * (∫⁻ y, g₂ y ∂(μ_HY.map Prod.snd)) := by
    rw [hl, (indepFun_iff_map_prod_eq_prod_map_map hE_meas.aemeasurable
      measurable_snd.aemeasurable).mp hE_ind,
      lintegral_prod_mul hg₁.aemeasurable hg₂.aemeasurable]
  have hleft : ∫⁻ u, g₁ u ∂(μ_HY.map E) = (Q.map f₁) A := by
    rw [lintegral_indicator_one hA, ← Measure.fst_compProd μ_HY η,
      Measure.fst, Measure.map_map hE_meas measurable_fst]; rfl
  have hright : ∫⁻ y, g₂ y ∂(μ_HY.map Prod.snd) = (Q.map f₂) B := by
    rw [lintegral_map hg₂ measurable_snd, Measure.map_apply hf₂ hB]
    have hpreB : MeasurableSet (f₂ ⁻¹' B) := hB.preimage hf₂
    rw [Measure.compProd_apply hpreB]
    refine lintegral_congr fun p ↦ ?_; rfl
  rw [hfactor, hleft, hright]

/-- **Remote complex Gaussian Pythagorean MSE decomposition (random-variable form)**:
under `(H - U) ⟂ᵢ[P] (Y, Hhat)`,
`E[‖H - Hhat‖²] = Re tr(C_H - C_U) + E[‖U - Hhat‖²]`. -/
theorem integral_norm_sq_sub_eq_mmse_add {Ω n m : Type*} [MeasurableSpace Ω]
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    {P : Measure Ω} {C_H : Matrix n n ℂ} {C_W : Matrix m m ℂ} (X : Matrix m n ℂ)
    {H : Ω → n → ℂ} {W : Ω → m → ℂ} {Hhat : Ω → n → ℂ}
    (hCH : C_H.PosSemidef) (hCW : C_W.PosDef)
    (hH : HasLaw H (TauCeti.Probability.properComplexGaussianMeasure 0 C_H) P)
    (hW : HasLaw W (TauCeti.Probability.properComplexGaussianMeasure 0 C_W) P)
    (hHW : H ⟂ᵢ[P] W) (hHhat_lp : ∀ i, MemLp (fun ω ↦ Hhat ω i) 2 P)
    (hInd : (fun ω ↦ H ω - clmmseEst 0 0 (C_H * Xᴴ) (X * C_H * Xᴴ + C_W)
        (X *ᵥ H ω + W ω)) ⟂ᵢ[P]
      (fun ω ↦ (X *ᵥ H ω + W ω, Hhat ω))) :
    ∫ ω, ∑ i : n, ‖H ω i - Hhat ω i‖ ^ 2 ∂P =
      (C_H - C_H * Xᴴ * (X * C_H * Xᴴ + C_W)⁻¹ * X * C_H).trace.re +
        ∫ ω, ∑ i : n, ‖clmmseEst 0 0 (C_H * Xᴴ) (X * C_H * Xᴴ + C_W)
          (X *ᵥ H ω + W ω) i - Hhat ω i‖ ^ 2 ∂P := by
  have hP : IsProbabilityMeasure P := hH.isProbabilityMeasure
  obtain ⟨hHlp, hYlp, hHmean, hYmean, hHYcross, hYcov, _, hEst_eq, _, _, hmse⟩ :=
    remote_model_moments X hCH hCW hH hW hHW
  let Y : Ω → m → ℂ := fun ω ↦ X *ᵥ H ω + W ω
  let U : Ω → n → ℂ := fun ω ↦ clmmseEst 0 0 (C_H * Xᴴ) (X * C_H * Xᴴ + C_W) (Y ω)
  have hUlp : ∀ i, MemLp (fun ω ↦ U ω i) 2 P := fun i ↦ by
    simp_rw [U, hEst_eq]; exact memLp_clmmseEst _ _ _ _ hYlp i
  have hElp : ∀ i, MemLp (fun ω ↦ H ω i - U ω i) 2 P := fun i ↦ (hHlp i).sub (hUlp i)
  have hGlp : ∀ i, MemLp (fun ω ↦ U ω i - Hhat ω i) 2 P := fun i ↦ (hUlp i).sub (hHhat_lp i)
  have hEmean0 : ∀ i, ∫ ω, (H ω i - U ω i) ∂P = 0 := fun i ↦ by
    have hmean_est : cvecMean P U = cvecMean P H := by
      simp_rw [U, hEst_eq]; exact cvecMean_clmmseEst H fun j ↦ (hYlp j).integrable one_le_two
    have hsub : cvecMean P (fun ω ↦ H ω - U ω) = 0 := by
      rw [cvecMean_sub (fun j ↦ (hHlp j).integrable one_le_two)
        (fun j ↦ (hUlp j).integrable one_le_two), hmean_est, sub_self]
    simpa [cvecMean_apply] using congrFun hsub i
  have h_cross_zero : ∀ i : n, ∫ ω, 2 * ((H ω i - U ω i) * star (U ω i - Hhat ω i)).re ∂P = 0 := by
    intro i
    have hprod : Integrable (fun ω ↦ (H ω i - U ω i) * star (U ω i - Hhat ω i)) P :=
      (hElp i).integrable_mul (hGlp i).star
    rw [integral_const_mul]
    change 2 * ∫ ω, Complex.reCLM ((H ω i - U ω i) * star (U ω i - Hhat ω i)) ∂P = 0
    rw [ContinuousLinearMap.integral_comp_comm Complex.reCLM hprod]
    have hg_meas : Measurable (fun q : (m → ℂ) × (n → ℂ) ↦
        star (clmmseEst 0 0 (C_H * Xᴴ) (X * C_H * Xᴴ + C_W) q.1 i - q.2 i)) :=
      continuous_star.measurable.comp
        (((measurable_pi_apply i).comp ((measurable_clmmseEst_cgr _ _ _ _).comp measurable_fst)).sub
          ((measurable_pi_apply i).comp measurable_snd))
    have hind_i := hInd.comp (measurable_pi_apply i) hg_meas
    have hind_i' : (fun ω ↦ H ω i - U ω i) ⟂ᵢ[P] (fun ω ↦ star (U ω i - Hhat ω i)) := hind_i
    rw [hind_i'.integral_fun_mul_eq_mul_integral (hElp i).aestronglyMeasurable
      (hGlp i).star.aestronglyMeasurable, hEmean0 i, zero_mul]
    simp
  have hint_E : ∀ i : n, Integrable (fun ω ↦ ‖H ω i - U ω i‖ ^ 2) P :=
    fun i ↦ (hElp i).integrable_norm_pow (by norm_num)
  have hint_G : ∀ i : n, Integrable (fun ω ↦ ‖U ω i - Hhat ω i‖ ^ 2) P :=
    fun i ↦ (hGlp i).integrable_norm_pow (by norm_num)
  have hint_cross : ∀ i : n, Integrable (fun ω ↦
      2 * ((H ω i - U ω i) * star (U ω i - Hhat ω i)).re) P :=
    fun i ↦ ((hElp i).integrable_mul (hGlp i).star).re.const_mul 2
  have hint_EG : ∀ i : n, Integrable (fun ω ↦ ‖H ω i - U ω i‖ ^ 2 +
      2 * ((H ω i - U ω i) * star (U ω i - Hhat ω i)).re) P :=
    fun i ↦ (hint_E i).add (hint_cross i)
  have hint_HH : ∀ i : n, Integrable (fun ω ↦ ‖H ω i - Hhat ω i‖ ^ 2) P :=
    fun i ↦ ((hHlp i).sub (hHhat_lp i)).integrable_norm_pow (by norm_num)
  change ∫ ω, ∑ i : n, ‖H ω i - Hhat ω i‖ ^ 2 ∂P = _
  rw [integral_finsetSum Finset.univ fun i _ ↦ hint_HH i]
  have hsum_eq : (∑ i : n, ∫ ω, ‖H ω i - Hhat ω i‖ ^ 2 ∂P) =
      (∑ i : n, ∫ ω, ‖H ω i - U ω i‖ ^ 2 ∂P) +
        (∑ i : n, ∫ ω, ‖U ω i - Hhat ω i‖ ^ 2 ∂P) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hpt : (fun ω ↦ ‖H ω i - Hhat ω i‖ ^ 2) =
        fun ω ↦ (‖H ω i - U ω i‖ ^ 2 +
          2 * ((H ω i - U ω i) * star (U ω i - Hhat ω i)).re) + ‖U ω i - Hhat ω i‖ ^ 2 := by
      ext ω
      have hsplit : H ω i - Hhat ω i = (H ω i - U ω i) + (U ω i - Hhat ω i) := by ring
      rw [hsplit, norm_sq_add_complex_cgr]
    rw [hpt, integral_add (hint_EG i) (hint_G i),
      integral_add (hint_E i) (hint_cross i), h_cross_zero i, add_zero]
  rw [hsum_eq, ← integral_finsetSum Finset.univ fun i _ ↦ hint_E i,
    ← integral_finsetSum Finset.univ fun i _ ↦ hint_G i, hmse]

private lemma compProd_kernel_laws {Ω n m : Type*} [MeasurableSpace Ω]
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    {P : Measure Ω} {C_H : Matrix n n ℂ} {C_W : Matrix m m ℂ} (X : Matrix m n ℂ)
    {H : Ω → n → ℂ} {W : Ω → m → ℂ}
    (hH : HasLaw H (TauCeti.Probability.properComplexGaussianMeasure 0 C_H) P)
    (hW : HasLaw W (TauCeti.Probability.properComplexGaussianMeasure 0 C_W) P)
    (hHW : H ⟂ᵢ[P] W) (κ : Kernel (m → ℂ) (n → ℂ)) [IsMarkovKernel κ] :
    let μ_HY : Measure ((n → ℂ) × (m → ℂ)) := P.map fun ω ↦ (H ω, X *ᵥ H ω + W ω)
    let Q : Measure (((n → ℂ) × (m → ℂ)) × (n → ℂ)) :=
      μ_HY ⊗ₘ (κ.comap Prod.snd measurable_snd)
    HasLaw (fun q ↦ q.1.1) (TauCeti.Probability.properComplexGaussianMeasure 0 C_H) Q ∧
    HasLaw (fun q ↦ q.1.2 - X *ᵥ q.1.1) (TauCeti.Probability.properComplexGaussianMeasure 0 C_W) Q ∧
    (fun q ↦ q.1.1) ⟂ᵢ[Q] (fun q ↦ q.1.2 - X *ᵥ q.1.1) ∧
    Q.map (fun q ↦ (q.1.2, q.2)) = (P.map fun ω ↦ X *ᵥ H ω + W ω) ⊗ₘ κ := by
  have hP : IsProbabilityMeasure P := hH.isProbabilityMeasure
  let mulX : (n → ℂ) → (m → ℂ) := fun h ↦ X *ᵥ h
  have hmulX : Measurable mulX := measurable_pi_iff.mpr fun i ↦
    Finset.measurable_sum Finset.univ fun j _ ↦ (measurable_pi_apply j).const_mul _
  have hY_meas : AEMeasurable (fun ω ↦ X *ᵥ H ω + W ω) P :=
    (hmulX.comp_aemeasurable hH.aemeasurable).add hW.aemeasurable
  have hHY_meas : AEMeasurable (fun ω ↦ (H ω, X *ᵥ H ω + W ω)) P :=
    hH.aemeasurable.prodMk hY_meas
  let μ_HY : Measure ((n → ℂ) × (m → ℂ)) := P.map fun ω ↦ (H ω, X *ᵥ H ω + W ω)
  have hμ_HY : IsProbabilityMeasure μ_HY :=
    (Measure.isProbabilityMeasure_map_iff hHY_meas).mpr hP
  let η : Kernel ((n → ℂ) × (m → ℂ)) (n → ℂ) := κ.comap Prod.snd measurable_snd
  let Q : Measure (((n → ℂ) × (m → ℂ)) × (n → ℂ)) := μ_HY ⊗ₘ η
  have hQ_fst : Q.fst = μ_HY := Measure.fst_compProd μ_HY η
  let Ψ : (n → ℂ) × (m → ℂ) → (n → ℂ) × (m → ℂ) := fun p ↦ (p.1, p.2 - X *ᵥ p.1)
  have hΨ_meas : Measurable Ψ :=
    measurable_fst.prodMk (measurable_snd.sub (hmulX.comp measurable_fst))
  have hq_meas : Measurable (fun q : ((n → ℂ) × (m → ℂ)) × (n → ℂ) ↦
      (q.1.1, q.1.2 - X *ᵥ q.1.1)) :=
    (measurable_fst.comp measurable_fst).prodMk
      ((measurable_snd.comp measurable_fst).sub (hmulX.comp (measurable_fst.comp measurable_fst)))
  have hQ_pair : Q.map (fun q ↦ (q.1.1, q.1.2 - X *ᵥ q.1.1)) =
      (TauCeti.Probability.properComplexGaussianMeasure 0 C_H).prod
        (TauCeti.Probability.properComplexGaussianMeasure 0 C_W) := by
    have h1 : Q.map (fun q ↦ (q.1.1, q.1.2 - X *ᵥ q.1.1)) = μ_HY.map Ψ := by
      rw [← hQ_fst, Measure.fst, Measure.map_map hΨ_meas measurable_fst]; rfl
    have h2 : μ_HY.map Ψ = P.map (fun ω ↦ (H ω, W ω)) := by
      rw [AEMeasurable.map_map_of_aemeasurable hΨ_meas.aemeasurable hHY_meas]
      congr 1; ext ω <;> simp [Ψ]
    rw [h1, h2, (indepFun_iff_map_prod_eq_prod_map_map hH.aemeasurable hW.aemeasurable).mp hHW,
      hH.map_eq, hW.map_eq]
  have hH_Q : HasLaw (fun q : ((n → ℂ) × (m → ℂ)) × (n → ℂ) ↦ q.1.1)
      (TauCeti.Probability.properComplexGaussianMeasure 0 C_H) Q := by
    refine ⟨(measurable_fst.comp measurable_fst).aemeasurable, ?_⟩
    have hcomp : (fun q : ((n → ℂ) × (m → ℂ)) × (n → ℂ) ↦ q.1.1) =
        Prod.fst ∘ (fun q ↦ (q.1.1, q.1.2 - X *ᵥ q.1.1)) := rfl
    rw [hcomp, ← Measure.map_map measurable_fst hq_meas, hQ_pair, Measure.map_fst_prod,
      measure_univ, one_smul]
  have hW_Q : HasLaw (fun q : ((n → ℂ) × (m → ℂ)) × (n → ℂ) ↦ q.1.2 - X *ᵥ q.1.1)
      (TauCeti.Probability.properComplexGaussianMeasure 0 C_W) Q := by
    refine ⟨((measurable_snd.comp measurable_fst).sub
        (hmulX.comp (measurable_fst.comp measurable_fst))).aemeasurable, ?_⟩
    have hcomp : (fun q : ((n → ℂ) × (m → ℂ)) × (n → ℂ) ↦ q.1.2 - X *ᵥ q.1.1) =
        Prod.snd ∘ (fun q ↦ (q.1.1, q.1.2 - X *ᵥ q.1.1)) := rfl
    rw [hcomp, ← Measure.map_map measurable_snd hq_meas, hQ_pair, Measure.map_snd_prod,
      measure_univ, one_smul]
  have hHW_Q : (fun q : ((n → ℂ) × (m → ℂ)) × (n → ℂ) ↦ q.1.1) ⟂ᵢ[Q]
      (fun q : ((n → ℂ) × (m → ℂ)) × (n → ℂ) ↦ q.1.2 - X *ᵥ q.1.1) := by
    rw [indepFun_iff_map_prod_eq_prod_map_map hH_Q.aemeasurable hW_Q.aemeasurable,
      hQ_pair, hH_Q.map_eq, hW_Q.map_eq]
  have hQ_Yhat : Q.map (fun q ↦ (q.1.2, q.2)) = (P.map fun ω ↦ X *ᵥ H ω + W ω) ⊗ₘ κ := by
    have hproj : μ_HY.map Prod.snd = P.map (fun ω ↦ X *ᵥ H ω + W ω) := by
      rw [AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable hHY_meas]; rfl
    have hY_prob : IsProbabilityMeasure (P.map fun ω ↦ X *ᵥ H ω + W ω) :=
      (Measure.isProbabilityMeasure_map_iff hY_meas).mpr hP
    ext s hs
    have hf2 : Measurable (fun q : ((n → ℂ) × (m → ℂ)) × (n → ℂ) ↦ (q.1.2, q.2)) :=
      (measurable_snd.comp measurable_fst).prodMk measurable_snd
    rw [Measure.map_apply hf2 hs, Measure.compProd_apply (hs.preimage hf2),
      Measure.compProd_apply hs, ← hproj,
      lintegral_map (Kernel.measurable_kernel_prodMk_left hs) measurable_snd]
    refine lintegral_congr fun p ↦ ?_; rfl
  exact ⟨hH_Q, hW_Q, hHW_Q, hQ_Yhat⟩

/-- **Remote complex Gaussian Pythagorean MSE decomposition (Markov kernel form)**:
for any Markov kernel `κ : Kernel (m → ℂ) (n → ℂ)`, on
`Q = (P.map (H, Y)) ⊗ₘ (κ.comap Prod.snd measurable_snd)`,
`E_Q[‖h - hhat‖²] = Re tr(C_H - C_U) + E_Q[‖U(y) - hhat‖²]`. -/
theorem integral_norm_sq_sub_kernel_eq_mmse_add {Ω n m : Type*} [MeasurableSpace Ω]
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    {P : Measure Ω} {C_H : Matrix n n ℂ} {C_W : Matrix m m ℂ} (X : Matrix m n ℂ)
    {H : Ω → n → ℂ} {W : Ω → m → ℂ}
    (hCH : C_H.PosSemidef) (hCW : C_W.PosDef)
    (hH : HasLaw H (TauCeti.Probability.properComplexGaussianMeasure 0 C_H) P)
    (hW : HasLaw W (TauCeti.Probability.properComplexGaussianMeasure 0 C_W) P)
    (hHW : H ⟂ᵢ[P] W) (κ : Kernel (m → ℂ) (n → ℂ)) [IsMarkovKernel κ]
    (h_lp : ∀ i, MemLp (fun q : ((n → ℂ) × (m → ℂ)) × (n → ℂ) ↦ q.2 i) 2
      ((P.map fun ω ↦ (H ω, X *ᵥ H ω + W ω)) ⊗ₘ (κ.comap Prod.snd measurable_snd))) :
    let μ_HY : Measure ((n → ℂ) × (m → ℂ)) := P.map fun ω ↦ (H ω, X *ᵥ H ω + W ω)
    let Q : Measure (((n → ℂ) × (m → ℂ)) × (n → ℂ)) :=
      μ_HY ⊗ₘ (κ.comap Prod.snd measurable_snd)
    ∫ q : ((n → ℂ) × (m → ℂ)) × (n → ℂ), ∑ i : n, ‖q.1.1 i - q.2 i‖ ^ 2 ∂Q =
      (C_H - C_H * Xᴴ * (X * C_H * Xᴴ + C_W)⁻¹ * X * C_H).trace.re +
        ∫ q : ((n → ℂ) × (m → ℂ)) × (n → ℂ),
          ∑ i : n, ‖clmmseEst 0 0 (C_H * Xᴴ) (X * C_H * Xᴴ + C_W) q.1.2 i - q.2 i‖ ^ 2 ∂Q := by
  obtain ⟨hH_Q, hW_Q, hHW_Q, _⟩ := compProd_kernel_laws X hH hW hHW κ
  have hind_Q := indepFun_sub_clmmseEst_of_compProd_kernel X hCH hCW hH hW hHW κ
  have hY_eq : ∀ q : ((n → ℂ) × (m → ℂ)) × (n → ℂ), X *ᵥ q.1.1 + (q.1.2 - X *ᵥ q.1.1) = q.1.2 :=
    fun q ↦ by ext i; simp
  have hind_Q' : (fun q : ((n → ℂ) × (m → ℂ)) × (n → ℂ) ↦
        q.1.1 - clmmseEst 0 0 (C_H * Xᴴ) (X * C_H * Xᴴ + C_W)
          (X *ᵥ q.1.1 + (q.1.2 - X *ᵥ q.1.1))) ⟂ᵢ[
        (P.map fun ω ↦ (H ω, X *ᵥ H ω + W ω)) ⊗ₘ (κ.comap Prod.snd measurable_snd)]
      (fun q : ((n → ℂ) × (m → ℂ)) × (n → ℂ) ↦
        (X *ᵥ q.1.1 + (q.1.2 - X *ᵥ q.1.1), q.2)) := by
    simpa only [hY_eq] using hind_Q
  simpa only [hY_eq] using
    integral_norm_sq_sub_eq_mmse_add X hCH hCW hH_Q hW_Q hHW_Q h_lp hind_Q'

/-- **Remote complex Gaussian rate-distortion lower bound (`ℝ≥0∞` mutual-information form)**:
for any estimate `Hhat` with `H - U ⟂ᵢ (Y, Hhat)` and
`mutualInfoRV Y Hhat P ≤ ENNReal.ofReal (R * log 2)`,
`Re tr(C_H - C_U) + complexGaussianDistortionRate C_U R ≤ E[‖H - Hhat‖²]`. -/
theorem remoteComplexGaussianDistortionRate_le {Ω n m : Type*} [MeasurableSpace Ω]
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    {P : Measure Ω} {C_H : Matrix n n ℂ} {C_W : Matrix m m ℂ} (X : Matrix m n ℂ)
    {H : Ω → n → ℂ} {W : Ω → m → ℂ} {Hhat : Ω → n → ℂ}
    (hCH : C_H.PosSemidef) (hCW : C_W.PosDef)
    (hH : HasLaw H (TauCeti.Probability.properComplexGaussianMeasure 0 C_H) P)
    (hW : HasLaw W (TauCeti.Probability.properComplexGaussianMeasure 0 C_W) P)
    (hHW : H ⟂ᵢ[P] W) (hHhat_lp : ∀ i, MemLp (fun ω ↦ Hhat ω i) 2 P)
    (hInd : (fun ω ↦ H ω - clmmseEst 0 0 (C_H * Xᴴ) (X * C_H * Xᴴ + C_W)
        (X *ᵥ H ω + W ω)) ⟂ᵢ[P]
      (fun ω ↦ (X *ᵥ H ω + W ω, Hhat ω)))
    {R : ℝ} (hR : 0 ≤ R)
    (hMI : mutualInfoRV (fun ω ↦ X *ᵥ H ω + W ω) Hhat P ≤ ENNReal.ofReal (R * Real.log 2)) :
    let C_U : Matrix n n ℂ := C_H * Xᴴ * (X * C_H * Xᴴ + C_W)⁻¹ * X * C_H
    (C_H - C_U).trace.re + complexGaussianDistortionRate C_U R ≤
      ∫ ω, ∑ i : n, ‖H ω i - Hhat ω i‖ ^ 2 ∂P := by
  have hP : IsProbabilityMeasure P := hH.isProbabilityMeasure
  obtain ⟨_, hYlp, _, _, _, _, _, _, hCU_psd, hU_law, _⟩ :=
    remote_model_moments X hCH hCW hH hW hHW
  let Y : Ω → m → ℂ := fun ω ↦ X *ᵥ H ω + W ω
  let est : (m → ℂ) → (n → ℂ) := clmmseEst 0 0 (C_H * Xᴴ) (X * C_H * Xᴴ + C_W)
  let U : Ω → n → ℂ := fun ω ↦ est (Y ω)
  let C_U : Matrix n n ℂ := C_H * Xᴴ * (X * C_H * Xᴴ + C_W)⁻¹ * X * C_H
  have hY_meas : AEMeasurable Y P := aemeasurable_pi_iff.mpr fun j ↦ (hYlp j).aemeasurable
  have hHhat_meas : AEMeasurable Hhat P := aemeasurable_pi_iff.mpr fun i ↦ (hHhat_lp i).aemeasurable
  have hU_meas : AEMeasurable U P := hU_law.aemeasurable
  have hUH_meas : AEMeasurable (fun ω ↦ (U ω, Hhat ω)) P := hU_meas.prodMk hHhat_meas
  let ρ : Measure ((n → ℂ) × (n → ℂ)) := P.map fun ω ↦ (U ω, Hhat ω)
  have hρ_prob : IsProbabilityMeasure ρ := (Measure.isProbabilityMeasure_map_iff hUH_meas).mpr hP
  have hρ_fst : ρ.fst = TauCeti.Probability.properComplexGaussianMeasure 0 C_U := by
    rw [Measure.fst, AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hUH_meas]
    exact hU_law.map_eq
  have hU_lp : ∀ i, MemLp (fun ω ↦ U ω i) 2 P := fun i ↦ by
    have h := TauCeti.Probability.memLp_apply_properComplexGaussianMeasure 0 C_U i 2 (by simp)
    rw [← hU_law.map_eq] at h
    exact (memLp_map_measure_iff h.aestronglyMeasurable hU_meas).mp h
  have hint_P : Integrable (fun ω ↦ ∑ i : n, ‖U ω i - Hhat ω i‖ ^ 2) P :=
    integrable_finsetSum Finset.univ fun i _ ↦ ((hU_lp i).sub (hHhat_lp i)).integrable_norm_pow
      (by norm_num)
  have hmeas_sum : AEStronglyMeasurable
      (fun p : (n → ℂ) × (n → ℂ) ↦ ∑ i : n, ‖p.1 i - p.2 i‖ ^ 2) ρ :=
    (continuous_finsetSum Finset.univ fun i _ ↦ (((continuous_apply i).comp continuous_fst).sub
      ((continuous_apply i).comp continuous_snd)).norm.pow 2).aestronglyMeasurable
  have hint_ρ : Integrable (fun p : (n → ℂ) × (n → ℂ) ↦ ∑ i : n, ‖p.1 i - p.2 i‖ ^ 2) ρ := by
    rw [integrable_map_measure hmeas_sum hUH_meas]; exact hint_P
  have hint_eq : ∫ p : (n → ℂ) × (n → ℂ), ∑ i : n, ‖p.1 i - p.2 i‖ ^ 2 ∂ρ =
      ∫ ω, ∑ i : n, ‖U ω i - Hhat ω i‖ ^ 2 ∂P := integral_map hUH_meas hmeas_sum
  have hdpi : mutualInfo ρ ≤ ENNReal.ofReal (R * Real.log 2) := by
    have hcomp : mutualInfoRV (est ∘ Y) (id ∘ Hhat) P ≤ mutualInfoRV Y Hhat P :=
      mutualInfoRV_comp_le hY_meas hHhat_meas (measurable_clmmseEst_cgr _ _ _ _) measurable_id
    change mutualInfo ρ ≤ _
    rw [← mutualInfoRV_def U Hhat P]
    exact hcomp.trans hMI
  have hconv := complexGaussianDistortionRate_le_of_mutualInfo_le hCU_psd hρ_fst hR hint_ρ hdpi
  rw [hint_eq] at hconv
  rw [integral_norm_sq_sub_eq_mmse_add X hCH hCW hH hW hHW hHhat_lp hInd]
  exact add_le_add_right hconv _

/-- **Remote complex Gaussian rate-distortion lower bound (`toReal` mutual-information form)**:
if `mutualInfoRV Y Hhat P ≠ ⊤` and `(mutualInfoRV Y Hhat P).toReal / Real.log 2 ≤ R`, then
`Re tr(C_H - C_U) + complexGaussianDistortionRate C_U R ≤ E[‖H - Hhat‖²]`. -/
theorem remoteComplexGaussianDistortionRate_le_of_toReal_mutualInfo_le {Ω n m : Type*}
    [MeasurableSpace Ω] [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    {P : Measure Ω} {C_H : Matrix n n ℂ} {C_W : Matrix m m ℂ} (X : Matrix m n ℂ)
    {H : Ω → n → ℂ} {W : Ω → m → ℂ} {Hhat : Ω → n → ℂ}
    (hCH : C_H.PosSemidef) (hCW : C_W.PosDef)
    (hH : HasLaw H (TauCeti.Probability.properComplexGaussianMeasure 0 C_H) P)
    (hW : HasLaw W (TauCeti.Probability.properComplexGaussianMeasure 0 C_W) P)
    (hHW : H ⟂ᵢ[P] W) (hHhat_lp : ∀ i, MemLp (fun ω ↦ Hhat ω i) 2 P)
    (hInd : (fun ω ↦ H ω - clmmseEst 0 0 (C_H * Xᴴ) (X * C_H * Xᴴ + C_W)
        (X *ᵥ H ω + W ω)) ⟂ᵢ[P]
      (fun ω ↦ (X *ᵥ H ω + W ω, Hhat ω)))
    {R : ℝ} (hR : 0 ≤ R) (hfin : mutualInfoRV (fun ω ↦ X *ᵥ H ω + W ω) Hhat P ≠ ⊤)
    (hMI : (mutualInfoRV (fun ω ↦ X *ᵥ H ω + W ω) Hhat P).toReal / Real.log 2 ≤ R) :
    let C_U : Matrix n n ℂ := C_H * Xᴴ * (X * C_H * Xᴴ + C_W)⁻¹ * X * C_H
    (C_H - C_U).trace.re + complexGaussianDistortionRate C_U R ≤
      ∫ ω, ∑ i : n, ‖H ω i - Hhat ω i‖ ^ 2 ∂P := by
  have hMI' : mutualInfoRV (fun ω ↦ X *ᵥ H ω + W ω) Hhat P ≤ ENNReal.ofReal (R * Real.log 2) := by
    rw [← ENNReal.ofReal_toReal hfin]
    exact ENNReal.ofReal_le_ofReal ((div_le_iff₀ log_two_pos_cgr).mp hMI)
  exact remoteComplexGaussianDistortionRate_le X hCH hCW hH hW hHW hHhat_lp hInd hR hMI'

/-- **Remote complex Gaussian rate-distortion lower bound across arbitrary Markov kernels**:
for any Markov kernel `κ : Kernel (m → ℂ) (n → ℂ)` with
`channelMutualInfo (P.map (X *ᵥ H + W)) κ ≤ ENNReal.ofReal (R * Real.log 2)`, on
`Q = (P.map (H, Y)) ⊗ₘ (κ.comap Prod.snd measurable_snd)`,
`Re tr(C_H - C_U) + complexGaussianDistortionRate C_U R ≤ E_Q[‖h - hhat‖²]`. -/
theorem remoteComplexGaussianDistortionRate_le_of_kernel {Ω n m : Type*} [MeasurableSpace Ω]
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    {P : Measure Ω} {C_H : Matrix n n ℂ} {C_W : Matrix m m ℂ} (X : Matrix m n ℂ)
    {H : Ω → n → ℂ} {W : Ω → m → ℂ}
    (hCH : C_H.PosSemidef) (hCW : C_W.PosDef)
    (hH : HasLaw H (TauCeti.Probability.properComplexGaussianMeasure 0 C_H) P)
    (hW : HasLaw W (TauCeti.Probability.properComplexGaussianMeasure 0 C_W) P)
    (hHW : H ⟂ᵢ[P] W) (κ : Kernel (m → ℂ) (n → ℂ)) [IsMarkovKernel κ]
    (h_lp : ∀ i, MemLp (fun q : ((n → ℂ) × (m → ℂ)) × (n → ℂ) ↦ q.2 i) 2
      ((P.map fun ω ↦ (H ω, X *ᵥ H ω + W ω)) ⊗ₘ (κ.comap Prod.snd measurable_snd)))
    {R : ℝ} (hR : 0 ≤ R)
    (hMI : channelMutualInfo (P.map fun ω ↦ X *ᵥ H ω + W ω) κ ≤
      ENNReal.ofReal (R * Real.log 2)) :
    let μ_HY : Measure ((n → ℂ) × (m → ℂ)) := P.map fun ω ↦ (H ω, X *ᵥ H ω + W ω)
    let Q : Measure (((n → ℂ) × (m → ℂ)) × (n → ℂ)) :=
      μ_HY ⊗ₘ (κ.comap Prod.snd measurable_snd)
    let C_U : Matrix n n ℂ := C_H * Xᴴ * (X * C_H * Xᴴ + C_W)⁻¹ * X * C_H
    (C_H - C_U).trace.re + complexGaussianDistortionRate C_U R ≤
      ∫ q : ((n → ℂ) × (m → ℂ)) × (n → ℂ), ∑ i : n, ‖q.1.1 i - q.2 i‖ ^ 2 ∂Q := by
  obtain ⟨hH_Q, hW_Q, hHW_Q, hQ_Yhat⟩ := compProd_kernel_laws X hH hW hHW κ
  have hind_Q := indepFun_sub_clmmseEst_of_compProd_kernel X hCH hCW hH hW hHW κ
  have hY_eq : ∀ q : ((n → ℂ) × (m → ℂ)) × (n → ℂ), X *ᵥ q.1.1 + (q.1.2 - X *ᵥ q.1.1) = q.1.2 :=
    fun q ↦ by ext i; simp
  have hind_Q' : (fun q : ((n → ℂ) × (m → ℂ)) × (n → ℂ) ↦
        q.1.1 - clmmseEst 0 0 (C_H * Xᴴ) (X * C_H * Xᴴ + C_W)
          (X *ᵥ q.1.1 + (q.1.2 - X *ᵥ q.1.1))) ⟂ᵢ[
        (P.map fun ω ↦ (H ω, X *ᵥ H ω + W ω)) ⊗ₘ (κ.comap Prod.snd measurable_snd)]
      (fun q : ((n → ℂ) × (m → ℂ)) × (n → ℂ) ↦
        (X *ᵥ q.1.1 + (q.1.2 - X *ᵥ q.1.1), q.2)) := by
    simpa only [hY_eq] using hind_Q
  have hMI_Q : mutualInfoRV (fun q : ((n → ℂ) × (m → ℂ)) × (n → ℂ) ↦
      X *ᵥ q.1.1 + (q.1.2 - X *ᵥ q.1.1)) (fun q ↦ q.2)
      ((P.map fun ω ↦ (H ω, X *ᵥ H ω + W ω)) ⊗ₘ (κ.comap Prod.snd measurable_snd)) ≤
      ENNReal.ofReal (R * Real.log 2) := by
    simp only [hY_eq, mutualInfoRV_def, hQ_Yhat, ← channelMutualInfo_def]; exact hMI
  exact remoteComplexGaussianDistortionRate_le X hCH hCW hH_Q hW_Q hHW_Q h_lp hind_Q' hR hMI_Q

end RemoteGaussian

/-! ### Section 2: Concrete `Fin 2` remote estimation witness -/

section ConcreteWitness

/-- **Concrete `Fin 2` remote complex Gaussian witness**:
taking `C_H = Matrix.diagonal ![8, 2]`, `X = 1`, and `C_W = Matrix.diagonal ![8, 2]`, the LMMSE
estimate covariance equals `C_U = Matrix.diagonal ![4, 1]`, the unquantized remote MMSE is
`Re tr(C_H - C_U) = 5`, and at rate `R = 2` bits every Markov kernel `κ` with
`channelMutualInfo (P.map Y) κ ≤ ENNReal.ofReal (2 * log 2)` incurs remote MSE at least
`5 + D(C_U, 2) = 7 > 5`. -/
theorem exists_remoteComplexGaussian_witness_fin_two :
    ∃ (C_H C_W : Matrix (Fin 2) (Fin 2) ℂ) (X : Matrix (Fin 2) (Fin 2) ℂ),
      C_H.PosSemidef ∧ C_W.PosDef ∧
      let C_U := C_H * Xᴴ * (X * C_H * Xᴴ + C_W)⁻¹ * X * C_H
      C_U = Matrix.diagonal ![(4 : ℂ), 1] ∧
      (C_H - C_U).trace.re = 5 ∧
      (C_H - C_U).trace.re + complexGaussianDistortionRate C_U 2 = 7 ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {H W : Ω → Fin 2 → ℂ},
        HasLaw H (TauCeti.Probability.properComplexGaussianMeasure 0 C_H) P →
        HasLaw W (TauCeti.Probability.properComplexGaussianMeasure 0 C_W) P →
        H ⟂ᵢ[P] W →
        ∀ (κ : Kernel (Fin 2 → ℂ) (Fin 2 → ℂ)) [IsMarkovKernel κ],
          (∀ i, MemLp (fun q : ((Fin 2 → ℂ) × (Fin 2 → ℂ)) × (Fin 2 → ℂ) ↦ q.2 i) 2
            ((P.map fun ω ↦ (H ω, X *ᵥ H ω + W ω)) ⊗ₘ (κ.comap Prod.snd measurable_snd))) →
          channelMutualInfo (P.map fun ω ↦ X *ᵥ H ω + W ω) κ ≤
            ENNReal.ofReal (2 * Real.log 2) →
          7 ≤ ∫ q : ((Fin 2 → ℂ) × (Fin 2 → ℂ)) × (Fin 2 → ℂ),
            ∑ i : Fin 2, ‖q.1.1 i - q.2 i‖ ^ 2 ∂
              ((P.map fun ω ↦ (H ω, X *ᵥ H ω + W ω)) ⊗ₘ (κ.comap Prod.snd measurable_snd)) := by
  let C_H : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![(8 : ℂ), 2]
  let C_W : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![(8 : ℂ), 2]
  let X : Matrix (Fin 2) (Fin 2) ℂ := 1
  have hCH : C_H.PosSemidef := Matrix.PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hCW : C_W.PosDef := Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hsum : X * C_H * Xᴴ + C_W = Matrix.diagonal ![(16 : ℂ), 4] := by
    ext i j
    simp only [X, C_H, C_W, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one,
      Matrix.add_apply, Matrix.diagonal_apply]
    fin_cases i <;> fin_cases j <;> simp <;> norm_num
  have hinv : (X * C_H * Xᴴ + C_W)⁻¹ = Matrix.diagonal ![(1 / 16 : ℂ), 1 / 4] := by
    refine Matrix.inv_eq_right_inv ?_
    rw [hsum, Matrix.diagonal_mul_diagonal]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hCU : C_H * Xᴴ * (X * C_H * Xᴴ + C_W)⁻¹ * X * C_H = Matrix.diagonal ![(4 : ℂ), 1] := by
    rw [hinv]
    simp only [X, Matrix.conjTranspose_one, Matrix.mul_one, C_H, Matrix.diagonal_mul_diagonal]
    ext i j; fin_cases i <;> fin_cases j <;> simp <;> norm_num
  have htr : (C_H - C_H * Xᴴ * (X * C_H * Xᴴ + C_W)⁻¹ * X * C_H).trace.re = 5 := by
    rw [hCU]; simp only [C_H, Matrix.trace_fin_two, Matrix.sub_apply, Matrix.diagonal_apply_eq,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]; norm_num
  obtain ⟨C₀, _, _, _, rfl, _, hD₀, _⟩ := exists_complexGaussianRateDistortion_witness_fin_two
  have h7 : (C_H - C_H * Xᴴ * (X * C_H * Xᴴ + C_W)⁻¹ * X * C_H).trace.re +
      complexGaussianDistortionRate (C_H * Xᴴ * (X * C_H * Xᴴ + C_W)⁻¹ * X * C_H) 2 = 7 := by
    rw [htr, hCU, hD₀]; norm_num
  refine ⟨C_H, C_W, X, hCH, hCW, hCU, htr, h7, fun hH hW hHW κ _ h_lp hMI ↦ ?_⟩
  have hle := remoteComplexGaussianDistortionRate_le_of_kernel X hCH hCW hH hW hHW κ h_lp
    (by norm_num) hMI
  dsimp only at hle
  rwa [h7] at hle

end ConcreteWitness

end InformationTheory

end
