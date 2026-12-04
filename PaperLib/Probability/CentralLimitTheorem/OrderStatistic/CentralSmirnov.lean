module

public import PaperLib.Probability.Quantile.OrderStatistic.QuantileGammaRatio
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.MeasureTheory.Function.TendstoInDistribution

import PaperLib.Probability.CentralLimitTheorem.MultivariateDelta
import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Probability.CentralLimitTheorem
import TauCeti.Probability.Distributions.Beta.Basic
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Exponential.Quantile
import TauCeti.Probability.Distributions.Gamma.Sum
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Transforms
import TauCeti.Probability.Distributions.OrderStatistic.Basic
import TauCeti.Probability.Independence.InfinitePi

/-!
# Smirnov's Central Order-Statistic Limit Theorems

This module establishes Smirnov's univariate and bivariate central limit theorems for sample order
statistics `ProbabilityTheory.seqOrderStatistic` and consistency in probability at quantile
continuity points (see `PaperLib.Probability.CentralLimitTheorem.OrderStatistic.CentralLogRatio`
for logarithmic order-statistic ratios):

1. **Bivariate uniform central CLT
   (`tendstoInDistribution_pair_seqOrderStatistic_uniformMeasure`)**:
   for `0 < p₁ < p₂ < 1` and central ranks `1 ≤ k₁ m < k₂ m ≤ n m` with `n m → ∞` and
   `√(n m) * (kᵢ m / n m - pᵢ) → μᵢ` (`i = 1, 2`), the normalized vector
   `√(n m) • ![U_{(k₁ m, n m)} - p₁, U_{(k₂ m, n m)} - p₂]` converges in distribution to
   `multivariateGaussian (toLp 2 ![μ₁, μ₂]) Σ` with covariance
   `Σ = !![p₁ * (1 - p₁), p₁ * (1 - p₂); p₁ * (1 - p₂), p₂ * (1 - p₂)]`.
2. **Bivariate and univariate Smirnov CLTs (`tendstoInDistribution_pair_seqOrderStatistic`,
   `tendstoInDistribution_seqOrderStatistic`) and consistency
   (`tendsto_measureReal_abs_sub_gt_seqOrderStatistic`)**: transfer via the pointwise inverse
   quantile derivative (`PaperLib.MeasureTheory.Measure.hasDerivAt_quantile_of_hasDerivAt`) and
   the multivariate Fréchet delta method
   (`ProbabilityTheory.tendstoInDistribution_smul_sub_multivariateGaussian_toEuclideanLin`).

## Main declarations

* `PaperLib.ProbabilityTheory.tendstoInDistribution_pair_seqOrderStatistic_uniformMeasure`
* `PaperLib.ProbabilityTheory.tendstoInDistribution_pair_seqOrderStatistic`
* `PaperLib.ProbabilityTheory.tendstoInDistribution_seqOrderStatistic`
* `PaperLib.ProbabilityTheory.tendsto_measureReal_abs_sub_gt_seqOrderStatistic`
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability WithLp
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace PaperLib.ProbabilityTheory

private def smirnovUniformCovMatrix (p₁ p₂ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![p₁ * (1 - p₁), p₁ * (1 - p₂)], ![p₁ * (1 - p₂), p₂ * (1 - p₂)]]

private def smirnovCovMatrix (p₁ p₂ c₁ c₂ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![p₁ * (1 - p₁) / c₁ ^ 2, p₁ * (1 - p₂) / (c₁ * c₂)],
    ![p₁ * (1 - p₂) / (c₁ * c₂), p₂ * (1 - p₂) / c₂ ^ 2]]

private def prodEquivEuclidean2 : (ℝ × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun q := toLp 2 ![q.1, q.2]
  invFun v := (v 0, v 1)
  left_inv _ := by ext <;> rfl
  right_inv v := by ext i; fin_cases i <;> rfl
  map_add' _ _ := by ext i; fin_cases i <;> rfl
  map_smul' _ _ := by ext i; fin_cases i <;> rfl

private def prodEquivEuclidean3 : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] (ℝ × ℝ × ℝ) where
  toFun x := (x 0, x 1, x 2)
  invFun q := toLp 2 ![q.1, q.2.1, q.2.2]
  left_inv x := by ext i; fin_cases i <;> rfl
  right_inv _ := by ext <;> rfl
  map_add' _ _ := by ext <;> rfl
  map_smul' _ _ := by ext <;> rfl

private def gammaRatioMap (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 2) :=
  toLp 2 ![x 0 / (x 0 + x 1 + x 2), (x 0 + x 1) / (x 0 + x 1 + x 2)]

private def gammaRatioJac (p₁ p₂ : ℝ) : Matrix (Fin 2) (Fin 3) ℝ :=
  Matrix.of ![![1 - p₁, -p₁, -p₁], ![1 - p₂, 1 - p₂, -p₂]]

private lemma hasFDerivAt_gammaRatioMap {p₁ p₂ : ℝ} :
    HasFDerivAt gammaRatioMap
      (LinearMap.toContinuousLinearMap (gammaRatioJac p₁ p₂).toEuclideanLin)
      (toLp 2 ![p₁, p₂ - p₁, 1 - p₂]) := by
  let θ : EuclideanSpace ℝ (Fin 3) := toLp 2 ![p₁, p₂ - p₁, 1 - p₂]
  let θ' : ℝ × ℝ × ℝ := prodEquivEuclidean3 θ
  let q0 : (ℝ × ℝ × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
  let q1 : (ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  let q2 : (ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  let qsum : (ℝ × ℝ × ℝ) →L[ℝ] ℝ := (q0 + q1) + q2
  have hsumθ : qsum θ' = 1 := by simp [qsum, q0, q1, q2, θ', prodEquivEuclidean3, θ]
  have hsum_ne : qsum θ' ≠ 0 := by rw [hsumθ]; exact one_ne_zero
  have h0 : HasFDerivAt (fun q : ℝ × ℝ × ℝ ↦ q.1) q0 θ' := q0.hasFDerivAt
  have h1 : HasFDerivAt (fun q : ℝ × ℝ × ℝ ↦ q.2.1) q1 θ' := q1.hasFDerivAt
  have h2 : HasFDerivAt (fun q : ℝ × ℝ × ℝ ↦ q.2.2) q2 θ' := q2.hasFDerivAt
  have hinv := (hasDerivAt_inv hsum_ne).comp_hasFDerivAt θ' ((h0.add h1).add h2)
  have hd0 : HasFDerivAt (fun q : ℝ × ℝ × ℝ ↦ q.1 / (q.1 + q.2.1 + q.2.2))
      (q0 θ' • (-((qsum θ') ^ 2)⁻¹ • qsum) + (qsum θ')⁻¹ • q0) θ' :=
    h0.mul hinv
  have hd1 : HasFDerivAt (fun q : ℝ × ℝ × ℝ ↦ (q.1 + q.2.1) / (q.1 + q.2.1 + q.2.2))
      ((q0 + q1) θ' • (-((qsum θ') ^ 2)⁻¹ • qsum) + (qsum θ')⁻¹ • (q0 + q1)) θ' :=
    (h0.add h1).mul hinv
  have hcomp := (prodEquivEuclidean2.hasFDerivAt
      (x := (θ'.1 / (θ'.1 + θ'.2.1 + θ'.2.2), (θ'.1 + θ'.2.1) / (θ'.1 + θ'.2.1 + θ'.2.2)))).comp
    θ' (hd0.prodMk hd1)
  refine (hcomp.comp θ prodEquivEuclidean3.hasFDerivAt).congr_fderiv ?_
  ext h i
  fin_cases i <;>
    simp [prodEquivEuclidean2, prodEquivEuclidean3, qsum, q0, q1, q2, θ', θ, gammaRatioJac,
      Matrix.toLpLin_apply, Matrix.vecHead, Matrix.vecTail] <;> ring

private lemma gammaRatioJac_mul_diag_mul_transpose (p₁ p₂ : ℝ) :
    gammaRatioJac p₁ p₂ * Matrix.diagonal ![p₁, p₂ - p₁, 1 - p₂] *
      (gammaRatioJac p₁ p₂).transpose = smirnovUniformCovMatrix p₁ p₂ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [gammaRatioJac, smirnovUniformCovMatrix, Matrix.mul_apply, Matrix.vecMul, dotProduct,
      Fin.sum_univ_three] <;> ring

private lemma posSemidef_smirnovUniformCovMatrix {p₁ p₂ : ℝ} (hp₁ : 0 < p₁) (hp₁₂ : p₁ < p₂)
    (hp₂ : p₂ < 1) : (smirnovUniformCovMatrix p₁ p₂).PosSemidef := by
  let S₃ : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![p₁, p₂ - p₁, 1 - p₂]
  have hS₃ : S₃.PosSemidef := Matrix.PosSemidef.diagonal fun i ↦ by
    fin_cases i <;> simp <;> linarith
  exact gammaRatioJac_mul_diag_mul_transpose p₁ p₂ ▸
    posSemidef_mul_mul_transpose hS₃ (gammaRatioJac p₁ p₂)

private lemma posSemidef_smirnovCovMatrix {p₁ p₂ c₁ c₂ : ℝ} (hp₁ : 0 < p₁) (hp₁₂ : p₁ < p₂)
    (hp₂ : p₂ < 1) : (smirnovCovMatrix p₁ p₂ c₁ c₂).PosSemidef := by
  let DQ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![c₁⁻¹, c₂⁻¹]
  have hcov : DQ * smirnovUniformCovMatrix p₁ p₂ * DQ.transpose = smirnovCovMatrix p₁ p₂ c₁ c₂ := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [DQ, smirnovUniformCovMatrix, smirnovCovMatrix, Matrix.mul_apply,
        Fin.sum_univ_two, div_eq_mul_inv] <;> ring
  exact hcov ▸ posSemidef_mul_mul_transpose (posSemidef_smirnovUniformCovMatrix hp₁ hp₁₂ hp₂) DQ

private lemma gammaRatioJac_mulVec_bias (p₁ p₂ μ₁ μ₂ : ℝ) :
    (gammaRatioJac p₁ p₂).toEuclideanLin (toLp 2 ![μ₁, μ₂ - μ₁, -μ₂]) = toLp 2 ![μ₁, μ₂] := by
  ext i; fin_cases i <;> simp [gammaRatioJac, Matrix.toLpLin_apply] <;> ring

private lemma tendsto_sqrt_atTop {n : ℕ → ℕ} (hn : Tendsto n atTop atTop) :
    Tendsto (fun m ↦ √(n m : ℝ)) atTop atTop :=
  (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
    (tendsto_natCast_atTop_atTop.comp hn) |>.congr fun m ↦ (Real.sqrt_eq_rpow _).symm

private lemma tendsto_inv_sqrt_atTop {n : ℕ → ℕ} (hn : Tendsto n atTop atTop) :
    Tendsto (fun m ↦ (√(n m : ℝ))⁻¹) atTop (𝓝 0) :=
  (tendsto_sqrt_atTop hn).inv_tendsto_atTop

private lemma inv_sqrt_mul_self {x : ℝ} (hx : 0 < x) : (√x)⁻¹ * x = √x := by
  calc (√x)⁻¹ * x = (√x)⁻¹ * (√x * √x) := by rw [Real.mul_self_sqrt hx.le]
    _ = ((√x)⁻¹ * √x) * √x := by ring
    _ = √x := by rw [inv_mul_cancel₀ (Real.sqrt_pos.mpr hx).ne', one_mul]

private lemma sqrt_mul_div_self {x : ℝ} (hx : 0 < x) (z : ℝ) : √x * (z / x) = (√x)⁻¹ * z := by
  calc √x * (z / x) = √x * (z / (√x * √x)) := by rw [Real.mul_self_sqrt hx.le]
    _ = (√x / √x) * ((√x)⁻¹ * z) := by ring
    _ = (√x)⁻¹ * z := by rw [div_self (Real.sqrt_pos.mpr hx).ne', one_mul]

private lemma probMeasure_map_eq_of_hasLaw {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [IsProbabilityMeasure ν] {f : α → β} (hf : HasLaw f ν μ) :
    (⟨μ.map f, hf.map_eq ▸ ‹IsProbabilityMeasure ν›⟩ : ProbabilityMeasure β) =
      ⟨ν, inferInstance⟩ :=
  ProbabilityMeasure.toMeasure_injective hf.map_eq

private lemma tendsto_div_of_tendsto_sqrt_mul {n k : ℕ → ℕ} {p μ₀ : ℝ}
    (hn : Tendsto n atTop atTop)
    (hlim : Tendsto (fun m ↦ √(n m : ℝ) * ((k m : ℝ) / (n m : ℝ) - p)) atTop (𝓝 μ₀)) :
    Tendsto (fun m ↦ (k m : ℝ) / (n m : ℝ)) atTop (𝓝 p) := by
  have h0 : Tendsto (fun m ↦ (√(n m : ℝ))⁻¹ * (√(n m : ℝ) * ((k m : ℝ) / (n m : ℝ) - p)))
      atTop (𝓝 (0 * μ₀)) := (tendsto_inv_sqrt_atTop hn).mul hlim
  rw [zero_mul] at h0
  have h1 : Tendsto (fun m ↦ (k m : ℝ) / (n m : ℝ) - p) atTop (𝓝 0) := by
    refine h0.congr' ?_
    filter_upwards [hn.eventually_ge_atTop 1] with m hnm
    have hn_pos : (0 : ℝ) < (n m : ℝ) := by positivity
    rw [← mul_assoc, inv_mul_cancel₀ (Real.sqrt_pos.mpr hn_pos).ne', one_mul]
  simpa using h1.add (tendsto_const_nhds (x := p))

private lemma tendstoInDistribution_smul_sub_multivariateGaussian_of_mean
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {Ω : ℕ → Type*} [∀ m, MeasurableSpace (Ω m)] {P : (m : ℕ) → Measure (Ω m)}
    [∀ m, IsProbabilityMeasure (P m)] {n : ℕ → ℕ} (hn : Tendsto n atTop atTop)
    {Y : (m : ℕ) → Ω m → EuclideanSpace ℝ ι} (hY_aem : ∀ m, AEMeasurable (Y m) (P m))
    {θ m_in : EuclideanSpace ℝ ι} {S : Matrix ι ι ℝ} (hS : S.PosSemidef)
    (hY : TendstoInDistribution (fun m ω ↦ √(n m : ℝ) • (Y m ω - θ)) atTop
      (id : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) P (multivariateGaussian m_in S))
    {g : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ} (hg_meas : Measurable g)
    {D : Matrix κ ι ℝ}
    (hg : HasFDerivAt g (LinearMap.toContinuousLinearMap D.toEuclideanLin) θ) :
    TendstoInDistribution (fun m ω ↦ √(n m : ℝ) • (g (Y m ω) - g θ)) atTop
      (id : EuclideanSpace ℝ κ → EuclideanSpace ℝ κ) P
      (multivariateGaussian (D.toEuclideanLin m_in) (D * S * D.transpose)) := by
  let L : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ :=
    LinearMap.toContinuousLinearMap D.toEuclideanLin
  have hdelta : TendstoInDistribution (fun m ω ↦ √(n m : ℝ) • (g (Y m ω) - g θ)) atTop
      (fun z : EuclideanSpace ℝ ι ↦ L z) P (multivariateGaussian m_in S) :=
    hY.smul_sub_of_hasFDerivAt (tendsto_sqrt_atTop hn)
      (fun m ↦ hg_meas.comp_aemeasurable (hY_aem m)) hg
  have hLZ_map : (multivariateGaussian m_in S).map (fun z ↦ L z) =
      multivariateGaussian (D.toEuclideanLin m_in) (D * S * D.transpose) := by
    have hcomp : (fun z : EuclideanSpace ℝ ι ↦ L z) = (fun x ↦ D.toEuclideanLin x + 0) := by
      ext z; simp [L]
    rw [hcomp, TauCeti.Probability.map_affine_multivariateGaussian m_in hS D 0, add_zero]
  have ht := hdelta.tendsto
  have hpm : (⟨(multivariateGaussian m_in S).map (fun z ↦ L z), inferInstance⟩ :
      ProbabilityMeasure (EuclideanSpace ℝ κ)) =
    ⟨Measure.map id (multivariateGaussian (D.toEuclideanLin m_in) (D * S * D.transpose)),
      inferInstance⟩ :=
    ProbabilityMeasure.toMeasure_injective (hLZ_map.trans Measure.map_id.symm)
  rw [hpm] at ht
  exact ⟨fun m ↦ (measurable_const_smul _).comp_aemeasurable
    ((hg_meas.comp_aemeasurable (hY_aem m)).sub_const _), aemeasurable_id, ht⟩

private lemma tendstoInDistribution_scaled_range_sum
    {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ_Lp : MemLp id 2 μ) (hμ_mean : ∫ x, x ∂μ = 1) (hμ_var : Var[id; μ] = 1)
    {b n : ℕ → ℕ} {q u : ℝ} (hq : 0 < q) (hn : Tendsto n atTop atTop)
    (hb_ratio : Tendsto (fun m ↦ (b m : ℝ) / (n m : ℝ)) atTop (𝓝 q)) :
    TendstoInDistribution
      (fun (m : ℕ) (x : ℕ → ℝ) ↦ u * ((√(n m : ℝ))⁻¹ * ∑ j ∈ Finset.range (b m), (x j - 1)))
      atTop (id : ℝ → ℝ)
      (fun _ ↦ Measure.infinitePi fun _ : ℕ ↦ μ)
      (gaussianReal 0 (NNReal.mk (u ^ 2 * q) (by positivity))) := by
  let P_exp : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ μ
  have hb_top : Tendsto b atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro B
    have hpos : Tendsto (fun m ↦ ((b m : ℝ) / (n m : ℝ)) * (n m : ℝ)) atTop atTop :=
      hb_ratio.pos_mul_atTop hq (tendsto_natCast_atTop_atTop.comp hn)
    obtain ⟨N, hN⟩ := tendsto_atTop_atTop.mp hpos ((B : ℝ) + 1)
    obtain ⟨N', hN'⟩ := tendsto_atTop_atTop.mp hn 1
    refine ⟨max N N', fun m hm ↦ ?_⟩
    have hn_pos : (0 : ℝ) < (n m : ℝ) := by
      have : 1 ≤ n m := hN' m ((le_max_right N N').trans hm); positivity
    have hmul := hN m ((le_max_left N N').trans hm)
    rw [div_mul_cancel₀ _ hn_pos.ne'] at hmul
    exact_mod_cast (show (B : ℝ) ≤ (b m : ℝ) by linarith)
  let W : ℕ → (ℕ → ℝ) → ℝ := fun j x ↦ x j - 1
  have hE_indep : iIndepFun (fun (j : ℕ) (x : ℕ → ℝ) ↦ x j) P_exp :=
    iIndepFun_eval_infinitePi (fun _ : ℕ ↦ μ)
  have hW_indep : iIndepFun W P_exp :=
    hE_indep.comp (fun _ z ↦ z - 1) (fun _ ↦ measurable_id.sub measurable_const)
  have hE_law (j : ℕ) : HasLaw (fun x : ℕ → ℝ ↦ x j) μ P_exp :=
    ⟨(measurable_pi_apply j).aemeasurable,
      Measure.infinitePi_map_eval (μ := fun _ : ℕ ↦ μ) j⟩
  have hW_law (j : ℕ) : HasLaw (W j) (μ.map (fun z ↦ z - 1)) P_exp :=
    (hasLaw_map (measurable_id.sub measurable_const).aemeasurable).comp (hE_law j)
  have hW_ident (j : ℕ) : IdentDistrib (W j) (W 0) P_exp P_exp :=
    ⟨(hW_law j).aemeasurable, (hW_law 0).aemeasurable,
      (hW_law j).map_eq.trans (hW_law 0).map_eq.symm⟩
  have hW_Lp : MemLp (W 0) 2 P_exp := by
    have hmem : MemLp (fun z : ℝ ↦ z - 1) 2 (P_exp.map (fun x : ℕ → ℝ ↦ x 0)) := by
      rw [(hE_law 0).map_eq]
      exact hμ_Lp.sub (memLp_const 1)
    exact (memLp_map_measure_iff (aestronglyMeasurable_id.sub aestronglyMeasurable_const)
      (hE_law 0).aemeasurable).mp hmem
  have hsub_meas : Measurable (fun z : ℝ ↦ z - 1) := measurable_id.sub measurable_const
  have hW_mean : ∫ x, W 0 x ∂P_exp = 0 := by
    have hmap := integral_map (hE_law 0).aemeasurable hsub_meas.aestronglyMeasurable
    dsimp only [W] at hmap ⊢
    rw [← hmap, (hE_law 0).map_eq]
    have hsub_int : ∫ y, (id y - (1 : ℝ)) ∂μ = ∫ y, id y ∂μ - ∫ _, (1 : ℝ) ∂μ :=
      integral_sub (hμ_Lp.integrable one_le_two) (integrable_const 1)
    simp only [id_eq] at hsub_int ⊢
    rw [hsub_int, hμ_mean]
    simp
  have hW_var : Var[W 0; P_exp] = 1 := by
    have hW0_eq : W 0 = (fun z : ℝ ↦ z - 1) ∘ (fun x : ℕ → ℝ ↦ x 0) := rfl
    have hae_sub : AEMeasurable (fun z : ℝ ↦ z - 1) (P_exp.map (fun x : ℕ → ℝ ↦ x 0)) := by
      rw [(hE_law 0).map_eq]; exact hsub_meas.aemeasurable
    rw [hW0_eq, ← variance_map hae_sub (hE_law 0).aemeasurable, (hE_law 0).map_eq]
    change Var[fun z : ℝ ↦ id z - 1; μ] = 1
    rw [variance_sub_const aestronglyMeasurable_id 1, hμ_var]
  have hclt_base : TendstoInDistribution
      (fun (m : ℕ) (x : ℕ → ℝ) ↦ (√(b m : ℝ))⁻¹ * ∑ j ∈ Finset.range (b m), W j x)
      atTop (id : ℝ → ℝ) (fun _ ↦ P_exp) (gaussianReal 0 1) := by
    have h1 := tendstoInDistribution_inv_sqrt_mul_sum_sub
      (P' := gaussianReal 0 1) (Y := id) (by rw [hW_var, Real.toNNReal_one]; exact HasLaw.id)
      hW_Lp hW_indep hW_ident
    have h1' : TendstoInDistribution
        (fun (m : ℕ) (x : ℕ → ℝ) ↦ (√(m : ℝ))⁻¹ * ∑ j ∈ Finset.range m, W j x)
        atTop (id : ℝ → ℝ) (fun _ ↦ P_exp) (gaussianReal 0 1) := by
      simpa only [hW_mean, mul_zero, sub_zero] using h1
    exact ⟨fun m ↦ h1'.forall_aemeasurable (b m), h1'.aemeasurable_limit, h1'.tendsto.comp hb_top⟩
  let c : ℕ → ℝ := fun m ↦ u * √((b m : ℝ) / (n m : ℝ))
  have hc_lim : Tendsto c atTop (𝓝 (u * √q)) := tendsto_const_nhds.mul hb_ratio.sqrt
  have hprod := hclt_base.continuous_comp_prodMk_of_tendsto_measure_dist_ge
    (W := fun m _ ↦ c m) (c := u * √q) (g := fun p : ℝ × ℝ ↦ p.2 * p.1)
    (continuous_snd.mul continuous_fst) (fun _ ↦ aemeasurable_const)
    fun ε hε ↦ by
      rw [Metric.tendsto_nhds]; intro η hη
      filter_upwards [hc_lim.eventually (Metric.ball_mem_nhds (u * √q) hε)] with m hm
      have hemp : {x : ℕ → ℝ | ε ≤ dist (c m) (u * √q)} = ∅ :=
        Set.eq_empty_of_forall_notMem fun _ h ↦ not_le_of_gt hm h
      simp [hemp, hη]
  let v_out : ℝ≥0 := NNReal.mk (u ^ 2 * q) (by positivity)
  have hgauss_scale :
      HasLaw (fun z : ℝ ↦ (u * √q) * z) (gaussianReal 0 v_out) (gaussianReal 0 1) := by
    have h := gaussianReal_const_mul (HasLaw.id (μ := gaussianReal 0 1)) (u * √q)
    have hv : NNReal.mk ((u * √q) ^ 2) (sq_nonneg _) * 1 = v_out := by
      ext; dsimp [v_out]; simp [mul_pow, Real.sq_sqrt hq.le]
    rwa [mul_zero, hv] at h
  have hgauss_scale' : HasLaw (fun ω' : ℝ ↦ (id ω', u * √q).2 * (id ω', u * √q).1)
      (gaussianReal 0 v_out) (gaussianReal 0 1) := hgauss_scale
  have hpt_ae : ∀ᶠ m in atTop,
      (fun x ↦ c m * ((√(b m : ℝ))⁻¹ * ∑ j ∈ Finset.range (b m), W j x)) =
        fun x ↦ u * ((√(n m : ℝ))⁻¹ * ∑ j ∈ Finset.range (b m), (x j - 1)) := by
    filter_upwards [hb_top.eventually_ge_atTop 1, hn.eventually_ge_atTop 1] with m hbm hnm
    ext x
    have hbm_pos : (0 : ℝ) < (b m : ℝ) := by positivity
    dsimp [c, W]
    rw [Real.sqrt_div (Nat.cast_nonneg _)]
    field_simp [hbm_pos.ne', (Real.sqrt_pos.mpr hbm_pos).ne']
  refine ⟨fun m ↦ (measurable_const.mul (measurable_const.mul
      (Finset.measurable_sum _ fun j _ ↦ by fun_prop))).aemeasurable,
    aemeasurable_id, ?_⟩
  have hlim_id : (⟨Measure.map id (gaussianReal 0 v_out), inferInstance⟩ : ProbabilityMeasure ℝ) =
      ⟨gaussianReal 0 v_out, inferInstance⟩ :=
    ProbabilityMeasure.toMeasure_injective Measure.map_id
  have ht := hprod.tendsto
  rw [probMeasure_map_eq_of_hasLaw hgauss_scale', ← hlim_id] at ht
  refine ht.congr' ?_
  filter_upwards [hpt_ae] with m hm
  exact ProbabilityMeasure.toMeasure_injective (congrArg P_exp.map hm)

/-- **Smirnov's bivariate central order-statistic CLT for uniform samples**: for `0 < p₁ < p₂ < 1`
and central ranks `1 ≤ k₁ m < k₂ m ≤ n m` with `n m → ∞` and
`√(n m) * (kᵢ m / n m - pᵢ) → μᵢ` (`i = 1, 2`), the normalized vector
`√(n m) • ![U_{(k₁ m, n m)} - p₁, U_{(k₂ m, n m)} - p₂]` converges in distribution to
`multivariateGaussian (toLp 2 ![μ₁, μ₂]) Σ` with covariance
`Σ = !![p₁ * (1 - p₁), p₁ * (1 - p₂); p₁ * (1 - p₂), p₂ * (1 - p₂)]`. -/
theorem tendstoInDistribution_pair_seqOrderStatistic_uniformMeasure
    {Ω : ℕ → Type*} [∀ m, MeasurableSpace (Ω m)] {P : (m : ℕ) → Measure (Ω m)}
    [∀ m, IsProbabilityMeasure (P m)]
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {U : (m : ℕ) → ℕ → Ω m → ℝ}
    (hU_indep : ∀ m, iIndepFun (U m) (P m))
    (hU_law : ∀ m j, HasLaw (U m j) (uniformMeasure 0 1) (P m))
    {p₁ p₂ μ₁ μ₂ : ℝ} (hp₁ : 0 < p₁) (hp₁₂ : p₁ < p₂) (hp₂ : p₂ < 1)
    {n k₁ k₂ : ℕ → ℕ} (hn : Tendsto n atTop atTop)
    (hk₁ : ∀ m, 1 ≤ k₁ m) (hk₁₂ : ∀ m, k₁ m < k₂ m) (hk₂ : ∀ m, k₂ m ≤ n m)
    (hlim₁ : Tendsto (fun m ↦ √(n m : ℝ) * ((k₁ m : ℝ) / (n m : ℝ) - p₁)) atTop (𝓝 μ₁))
    (hlim₂ : Tendsto (fun m ↦ √(n m : ℝ) * ((k₂ m : ℝ) / (n m : ℝ) - p₂)) atTop (𝓝 μ₂))
    {Z : Ω' → EuclideanSpace ℝ (Fin 2)}
    (hZ : HasLaw Z (multivariateGaussian (toLp 2 ![μ₁, μ₂])
      (Matrix.of ![![p₁ * (1 - p₁), p₁ * (1 - p₂)],
        ![p₁ * (1 - p₂), p₂ * (1 - p₂)]])) P') :
    TendstoInDistribution
      (fun m ω ↦ √(n m : ℝ) •
        (toLp 2 ![seqOrderStatistic (fun j ↦ U m j ω) (n m) (k₁ m) - p₁,
          seqOrderStatistic (fun j ↦ U m j ω) (n m) (k₂ m) - p₂] : EuclideanSpace ℝ (Fin 2)))
      atTop Z P P' := by
  have : IsProbabilityMeasure (uniformMeasure (0 : ℝ) 1) :=
    isProbabilityMeasure_uniformMeasure zero_lt_one
  have : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure zero_lt_one
  let P_exp : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ expMeasure 1
  let Ω₀ := Fin 3 → (ℕ → ℝ)
  let P₀ : Measure Ω₀ := Measure.pi fun _ : Fin 3 ↦ P_exp
  have hE_indep : iIndepFun (fun (j : ℕ) (x : ℕ → ℝ) ↦ x j) P_exp :=
    iIndepFun_eval_infinitePi (fun _ : ℕ ↦ expMeasure 1)
  have hE_law (j : ℕ) : HasLaw (fun x : ℕ → ℝ ↦ x j) (gammaMeasure 1 1) P_exp := by
    rw [← expMeasure]
    exact ⟨(measurable_pi_apply j).aemeasurable,
      Measure.infinitePi_map_eval (μ := fun _ : ℕ ↦ expMeasure 1) j⟩
  have hsum_gamma (b : ℕ → ℕ) (hb : ∀ m, 1 ≤ b m) (m : ℕ) :
      HasLaw (fun x : ℕ → ℝ ↦ ∑ j ∈ Finset.range (b m), x j) (gammaMeasure (b m : ℝ) 1) P_exp := by
    have h := hE_indep.hasLaw_sum_gammaMeasure zero_lt_one
      (Finset.nonempty_range_iff.mpr (Nat.one_le_iff_ne_zero.mp (hb m))) (fun _ _ ↦ zero_lt_one)
      (fun j _ ↦ hE_law j)
    simpa [Nat.card_fin] using h
  let G₁ : ℕ → Ω₀ → ℝ := fun m ω ↦ ∑ j ∈ Finset.range (k₁ m), ω 0 j
  let G₂ : ℕ → Ω₀ → ℝ := fun m ω ↦ ∑ j ∈ Finset.range (k₂ m - k₁ m), ω 1 j
  let G₃ : ℕ → Ω₀ → ℝ := fun m ω ↦ ∑ j ∈ Finset.range (n m + 1 - k₂ m), ω 2 j
  have hG_indep (m : ℕ) : iIndepFun (![G₁ m, G₂ m, G₃ m] : Fin 3 → Ω₀ → ℝ) P₀ := by
    have h := iIndepFun_pi (μ := fun _ : Fin 3 ↦ P_exp)
      (X := fun (r : Fin 3) (x : ℕ → ℝ) ↦ match r with
        | 0 => ∑ j ∈ Finset.range (k₁ m), x j
        | 1 => ∑ j ∈ Finset.range (k₂ m - k₁ m), x j
        | 2 => ∑ j ∈ Finset.range (n m + 1 - k₂ m), x j)
      (fun r ↦ by fin_cases r <;>
        exact (Finset.measurable_sum _ fun j _ ↦ measurable_pi_apply j).aemeasurable)
    refine h.congr fun r ↦ .of_forall fun ω ↦ ?_
    fin_cases r <;> rfl
  have hG₁_law (m : ℕ) : HasLaw (G₁ m) (gammaMeasure (k₁ m : ℝ) 1) P₀ :=
    (hsum_gamma k₁ hk₁ m).comp (measurePreserving_eval (fun _ : Fin 3 ↦ P_exp) 0).hasLaw
  have hG₂_law (m : ℕ) : HasLaw (G₂ m) (gammaMeasure ((k₂ m - k₁ m : ℕ) : ℝ) 1) P₀ :=
    (hsum_gamma (fun m ↦ k₂ m - k₁ m) (fun m ↦ by have := hk₁₂ m; omega) m).comp
      (measurePreserving_eval (fun _ : Fin 3 ↦ P_exp) 1).hasLaw
  have hG₃_law (m : ℕ) : HasLaw (G₃ m) (gammaMeasure ((n m + 1 - k₂ m : ℕ) : ℝ) 1) P₀ :=
    (hsum_gamma (fun m ↦ n m + 1 - k₂ m) (fun m ↦ by have := hk₂ m; omega) m).comp
      (measurePreserving_eval (fun _ : Fin 3 ↦ P_exp) 2).hasLaw
  have hratio_law (m : ℕ) :
      HasLaw (fun ω ↦ (seqOrderStatistic (fun j ↦ U m j ω) (n m) (k₁ m),
          seqOrderStatistic (fun j ↦ U m j ω) (n m) (k₂ m)))
        (P₀.map (fun ω ↦ (G₁ m ω / (G₁ m ω + G₂ m ω + G₃ m ω),
          (G₁ m ω + G₂ m ω) / (G₁ m ω + G₂ m ω + G₃ m ω)))) (P m) :=
    hasLaw_pair_seqOrderStatistic_uniformMeasure_eq_gamma_ratio (hU_indep m) (hU_law m)
      (hG_indep m) (hk₁ m) (hk₁₂ m) (hk₂ m) (hG₁_law m) (hG₂_law m) (hG₃_law m)
  have hk₁_ratio := tendsto_div_of_tendsto_sqrt_mul hn hlim₁
  have hk₂_ratio := tendsto_div_of_tendsto_sqrt_mul hn hlim₂
  have hb₂_ratio : Tendsto (fun m ↦ ((k₂ m - k₁ m : ℕ) : ℝ) / (n m : ℝ)) atTop (𝓝 (p₂ - p₁)) := by
    have hcast (m : ℕ) : ((k₂ m - k₁ m : ℕ) : ℝ) / (n m : ℝ) =
        (k₂ m : ℝ) / (n m : ℝ) - (k₁ m : ℝ) / (n m : ℝ) := by
      rw [Nat.cast_sub (hk₁₂ m).le, sub_div]
    simp_rw [hcast]; exact hk₂_ratio.sub hk₁_ratio
  have hb₃_ratio : Tendsto (fun m ↦ ((n m + 1 - k₂ m : ℕ) : ℝ) / (n m : ℝ)) atTop (𝓝 (1 - p₂)) := by
    have h1n : Tendsto (fun m ↦ (1 : ℝ) / (n m : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hn)
    have hlim3 : Tendsto (fun m ↦ (1 : ℝ) + (1 : ℝ) / (n m : ℝ) - (k₂ m : ℝ) / (n m : ℝ))
        atTop (𝓝 (1 - p₂)) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add h1n).sub hk₂_ratio
    refine hlim3.congr' ?_
    filter_upwards [hn.eventually_ge_atTop 1] with m hnm
    have hn_pos : (0 : ℝ) < (n m : ℝ) := by positivity
    rw [Nat.cast_sub (by have := hk₂ m; omega), Nat.cast_add, Nat.cast_one]
    field_simp [hn_pos.ne']
  let θ₃ : EuclideanSpace ℝ (Fin 3) := toLp 2 ![p₁, p₂ - p₁, 1 - p₂]
  let biasLim : EuclideanSpace ℝ (Fin 3) := toLp 2 ![μ₁, μ₂ - μ₁, -μ₂]
  let Y₃ : ℕ → Ω₀ → EuclideanSpace ℝ (Fin 3) := fun m ω ↦
    toLp 2 ![G₁ m ω / (n m : ℝ), G₂ m ω / (n m : ℝ), G₃ m ω / (n m : ℝ)]
  let S₃ : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![p₁, p₂ - p₁, 1 - p₂]
  have hS₃_psd : S₃.PosSemidef := Matrix.PosSemidef.diagonal fun i ↦ by
    fin_cases i <;> simp <;> linarith
  have hY₃_aem (m : ℕ) : AEMeasurable (Y₃ m) P₀ :=
    ((WithLp.measurable_toLp 2 (Fin 3 → ℝ)).comp (measurable_pi_iff.mpr fun i ↦ by
      fin_cases i <;> exact ((Finset.measurable_sum _ fun j _ ↦
        (measurable_pi_apply j).comp (measurable_pi_apply _)).div measurable_const))).aemeasurable
  have hY₃_clt : TendstoInDistribution
      (fun m ω ↦ √(n m : ℝ) • (Y₃ m ω - θ₃))
      atTop (id : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
      (fun _ ↦ P₀) (multivariateGaussian biasLim S₃) := by
    have hmeas_Y₃ (m : ℕ) : AEMeasurable (fun ω ↦ √(n m : ℝ) • (Y₃ m ω - θ₃)) P₀ :=
      (measurable_const_smul _).comp_aemeasurable ((hY₃_aem m).sub_const θ₃)
    rw [tendstoInDistribution_multivariateGaussian_iff hS₃_psd hmeas_Y₃ HasLaw.id]
    intro u
    let A₁ : ℕ → Ω₀ → ℝ := fun m ω ↦
      u 0 * ((√(n m : ℝ))⁻¹ * ∑ j ∈ Finset.range (k₁ m), (ω 0 j - 1))
    let A₂ : ℕ → Ω₀ → ℝ := fun m ω ↦
      u 1 * ((√(n m : ℝ))⁻¹ * ∑ j ∈ Finset.range (k₂ m - k₁ m), (ω 1 j - 1))
    let A₃ : ℕ → Ω₀ → ℝ := fun m ω ↦
      u 2 * ((√(n m : ℝ))⁻¹ * ∑ j ∈ Finset.range (n m + 1 - k₂ m), (ω 2 j - 1))
    let detMean : ℕ → ℝ := fun m ↦
      u 0 * (√(n m : ℝ) * ((k₁ m : ℝ) / (n m : ℝ) - p₁)) +
      u 1 * (√(n m : ℝ) * ((k₂ m : ℝ) / (n m : ℝ) - p₂) -
        √(n m : ℝ) * ((k₁ m : ℝ) / (n m : ℝ) - p₁)) +
      u 2 * (√(n m : ℝ) / (n m : ℝ) - √(n m : ℝ) * ((k₂ m : ℝ) / (n m : ℝ) - p₂))
    have hdet_lim : Tendsto detMean atTop (𝓝 ⟪biasLim, u⟫) := by
      have hsqn : Tendsto (fun m ↦ √(n m : ℝ) / (n m : ℝ)) atTop (𝓝 0) := by
        refine (tendsto_inv_sqrt_atTop hn).congr' ?_
        filter_upwards [hn.eventually_ge_atTop 1] with m hnm
        have hn_pos : (0 : ℝ) < (n m : ℝ) := by positivity
        rw [div_eq_mul_inv]
        simpa using (sqrt_mul_div_self hn_pos 1).symm
      have hlim_val : u 0 * μ₁ + u 1 * (μ₂ - μ₁) + u 2 * (0 - μ₂) = ⟪biasLim, u⟫ := by
        simp [biasLim, PiLp.inner_apply, Fin.sum_univ_three]
      rw [← hlim_val]
      exact ((hlim₁.const_mul (u 0)).add ((hlim₂.sub hlim₁).const_mul (u 1))).add
        ((hsqn.sub hlim₂).const_mul (u 2))
    have hpt_inner : ∀ᶠ m in atTop,
        (fun ω ↦ ⟪√(n m : ℝ) • (Y₃ m ω - θ₃), u⟫) =
          fun ω ↦ A₁ m ω + A₂ m ω + A₃ m ω + detMean m := by
      filter_upwards [hn.eventually_ge_atTop 1] with m hnm
      ext ω
      have hn_pos : (0 : ℝ) < (n m : ℝ) := by positivity
      have hs1 : ∑ j ∈ Finset.range (k₁ m), (ω 0 j - 1) = G₁ m ω - (k₁ m : ℝ) := by
        simp [G₁, Finset.sum_sub_distrib]
      have hs2 : ∑ j ∈ Finset.range (k₂ m - k₁ m), (ω 1 j - 1) =
          G₂ m ω - ((k₂ m - k₁ m : ℕ) : ℝ) := by
        simp [G₂, Finset.sum_sub_distrib]
      have hs3 : ∑ j ∈ Finset.range (n m + 1 - k₂ m), (ω 2 j - 1) =
          G₃ m ω - ((n m + 1 - k₂ m : ℕ) : ℝ) := by
        simp [G₃, Finset.sum_sub_distrib]
      have hc2 : ((k₂ m - k₁ m : ℕ) : ℝ) = (k₂ m : ℝ) - (k₁ m : ℝ) := Nat.cast_sub (hk₁₂ m).le
      have hc3 : ((n m + 1 - k₂ m : ℕ) : ℝ) = (n m : ℝ) + 1 - (k₂ m : ℝ) := by
        rw [Nat.cast_sub (by have := hk₂ m; omega), Nat.cast_add, Nat.cast_one]
      have h1_id : (√(n m : ℝ))⁻¹ = √(n m : ℝ) / (n m : ℝ) := by
        rw [div_eq_mul_inv]
        simpa using (sqrt_mul_div_self hn_pos 1).symm
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_three,
        PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, Y₃, θ₃,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, A₁, A₂, A₃, detMean, hs1, hs2, hs3, hc2, hc3, mul_sub, mul_add,
        sqrt_mul_div_self hn_pos, h1_id]
      field_simp [hn_pos.ne']
      ring
    have hA_indep (m : ℕ) : iIndepFun (![A₁ m, A₂ m, A₃ m] : Fin 3 → Ω₀ → ℝ) P₀ := by
      have h := iIndepFun_pi (μ := fun _ : Fin 3 ↦ P_exp)
        (X := fun (r : Fin 3) (x : ℕ → ℝ) ↦ match r with
          | 0 => u 0 * ((√(n m : ℝ))⁻¹ * ∑ j ∈ Finset.range (k₁ m), (x j - 1))
          | 1 => u 1 * ((√(n m : ℝ))⁻¹ * ∑ j ∈ Finset.range (k₂ m - k₁ m), (x j - 1))
          | 2 => u 2 * ((√(n m : ℝ))⁻¹ * ∑ j ∈ Finset.range (n m + 1 - k₂ m), (x j - 1)))
        (fun r ↦ by fin_cases r <;> exact (measurable_const.mul (measurable_const.mul
          (Finset.measurable_sum _ fun j _ ↦
            (measurable_pi_apply j).sub measurable_const))).aemeasurable)
      refine h.congr fun r ↦ .of_forall fun ω ↦ ?_
      fin_cases r <;> rfl
    let v₃ : ℝ≥0 := NNReal.mk (u.ofLp ⬝ᵥ S₃.mulVec u.ofLp) (hS₃_psd.dotProduct_mulVec_nonneg u.ofLp)
    let v_blocks : Fin 3 → ℝ≥0 := ![
      NNReal.mk (u 0 ^ 2 * p₁) (by positivity),
      NNReal.mk (u 1 ^ 2 * (p₂ - p₁)) (by have := sub_pos.mpr hp₁₂; positivity),
      NNReal.mk (u 2 ^ 2 * (1 - p₂)) (by have := sub_pos.mpr hp₂; positivity)]
    have hv_sum : v₃ = v_blocks 0 + v_blocks 1 + v_blocks 2 := by
      ext; dsimp [v₃, v_blocks, S₃]; simp [dotProduct, Matrix.mulVec, Fin.sum_univ_three]; ring
    have hmp (r : Fin 3) : MeasurePreserving (Function.eval r) P₀ P_exp :=
      measurePreserving_eval (fun _ : Fin 3 ↦ P_exp) r
    have hcomp_mp {f : ℕ → (ℕ → ℝ) → ℝ} {r : Fin 3} {v : ℝ≥0}
        (hf : TendstoInDistribution f atTop (id : ℝ → ℝ) (fun _ ↦ P_exp) (gaussianReal 0 v)) :
        TendstoInDistribution (fun m (ω : Ω₀) ↦ f m (ω r)) atTop
          (id : ℝ → ℝ) (fun _ ↦ P₀) (gaussianReal 0 v) := by
      have hae (m : ℕ) : AEMeasurable (f m) P_exp := hf.forall_aemeasurable m
      refine ⟨fun m ↦ AEMeasurable.comp_quasiMeasurePreserving (hae m)
          (hmp r).quasiMeasurePreserving, aemeasurable_id, ?_⟩
      have hmap_eq (m : ℕ) : P₀.map (fun ω : Ω₀ ↦ f m (ω r)) = P_exp.map (f m) := by
        have h1 : (fun ω : Ω₀ ↦ f m (ω r)) = f m ∘ Function.eval r := rfl
        have hae' : AEMeasurable (f m) (P₀.map (Function.eval r)) := by
          rw [(hmp r).map_eq]; exact hae m
        rw [h1, ← AEMeasurable.map_map_of_aemeasurable hae' (hmp r).aemeasurable, (hmp r).map_eq]
      have hpm_eq (m : ℕ) :
          (⟨P_exp.map (f m), inferInstance⟩ : ProbabilityMeasure ℝ) =
            ⟨P₀.map (fun ω : Ω₀ ↦ f m (ω r)), inferInstance⟩ :=
        ProbabilityMeasure.toMeasure_injective (hmap_eq m).symm
      exact hf.tendsto.congr hpm_eq
    have hmean1 : ∫ x, x ∂expMeasure (1 : ℝ) = 1 := by
      simp [integral_id_expMeasure zero_lt_one]
    have hvar1 : Var[id; expMeasure (1 : ℝ)] = 1 := by
      simp [variance_id_expMeasure zero_lt_one]
    have hblock_lim (r : Fin 3) : TendstoInDistribution (![A₁, A₂, A₃] r) atTop
        (id : ℝ → ℝ) (fun _ ↦ P₀) (gaussianReal 0 (v_blocks r)) := by
      fin_cases r
      · exact hcomp_mp (tendstoInDistribution_scaled_range_sum
          (memLp_id_expMeasure zero_lt_one) hmean1 hvar1 hp₁ hn hk₁_ratio)
      · exact hcomp_mp (tendstoInDistribution_scaled_range_sum
          (memLp_id_expMeasure zero_lt_one) hmean1 hvar1 (sub_pos.mpr hp₁₂) hn hb₂_ratio)
      · exact hcomp_mp (tendstoInDistribution_scaled_range_sum
          (memLp_id_expMeasure zero_lt_one) hmean1 hvar1 (sub_pos.mpr hp₂) hn hb₃_ratio)
    have hcoord (r : Fin 3) (j : ℕ) : Measurable (fun ω : Ω₀ ↦ ω r j) :=
      (measurable_pi_apply j).comp (measurable_pi_apply r)
    have hA_meas (r : Fin 3) (m : ℕ) : Measurable (![A₁ m, A₂ m, A₃ m] r) := by
      fin_cases r <;> exact measurable_const.mul (measurable_const.mul
        (Finset.measurable_sum _ fun j _ ↦ (hcoord _ j).sub measurable_const))
    have hsum_lim : TendstoInDistribution (fun m ω ↦ A₁ m ω + A₂ m ω + A₃ m ω) atTop
        (id : ℝ → ℝ) (fun _ ↦ P₀) (gaussianReal 0 v₃) := by
      refine TendstoInDistribution.of_tendsto_charFun
        (fun m ↦ ((hA_meas 0 m).add (hA_meas 1 m) |>.add (hA_meas 2 m)).aemeasurable)
        aemeasurable_id fun t ↦ ?_
      have hchar_eq (m : ℕ) :
          charFun (P₀.map (fun ω ↦ A₁ m ω + A₂ m ω + A₃ m ω)) t =
            charFun (P₀.map (A₁ m)) t * charFun (P₀.map (A₂ m)) t * charFun (P₀.map (A₃ m)) t := by
        have hprod := congr_fun
          (((hA_indep m).precomp Subtype.val_injective).charFun_map_fun_finsetSum_eq_prod
            (s := Finset.univ) fun r _ ↦ (hA_meas r m).aemeasurable) t
        simpa [Fin.sum_univ_three, Fin.prod_univ_three, add_assoc, mul_assoc] using hprod
      simp_rw [hchar_eq]
      have hlim_prod := (((hblock_lim 0).tendsto_charFun t).mul
        ((hblock_lim 1).tendsto_charFun t)).mul ((hblock_lim 2).tendsto_charFun t)
      have hchar_lim :
          charFun (Measure.map id (gaussianReal 0 (v_blocks 0))) t *
              charFun (Measure.map id (gaussianReal 0 (v_blocks 1))) t *
              charFun (Measure.map id (gaussianReal 0 (v_blocks 2))) t =
            charFun (Measure.map id (gaussianReal 0 v₃)) t := by
        simp only [Measure.map_id, charFun_gaussianReal, Complex.ofReal_zero,
          hv_sum, NNReal.coe_add, Complex.ofReal_add]
        rw [← Complex.exp_add, ← Complex.exp_add]
        congr 1; ring
      rwa [hchar_lim] at hlim_prod
    have hshift_lim := hsum_lim.continuous_comp_prodMk_of_tendsto_measure_dist_ge
      (W := fun m _ ↦ detMean m) (c := ⟪biasLim, u⟫) (g := fun p : ℝ × ℝ ↦ p.1 + p.2)
      (continuous_fst.add continuous_snd) (fun _ ↦ aemeasurable_const)
      fun ε hε ↦ by
        rw [Metric.tendsto_nhds]; intro η hη
        filter_upwards [hdet_lim.eventually (Metric.ball_mem_nhds ⟪biasLim, u⟫ hε)] with m hm
        have hemp : {ω : Ω₀ | ε ≤ dist (detMean m) ⟪biasLim, u⟫} = ∅ :=
          Set.eq_empty_of_forall_notMem fun _ h ↦ not_le_of_gt hm h
        simp [hemp, hη]
    have hlaw_add : HasLaw (fun z : ℝ ↦ z + ⟪biasLim, u⟫)
        (gaussianReal ⟪biasLim, u⟫ v₃) (gaussianReal 0 v₃) := by
      simpa using gaussianReal_add_const (HasLaw.id (μ := gaussianReal 0 v₃)) ⟪biasLim, u⟫
    have hlaw_add' : HasLaw (fun ω' : ℝ ↦ (id ω', ⟪biasLim, u⟫).1 + (id ω', ⟪biasLim, u⟫).2)
        (gaussianReal ⟪biasLim, u⟫ v₃) (gaussianReal 0 v₃) := hlaw_add
    have ht := hshift_lim.tendsto
    rw [probMeasure_map_eq_of_hasLaw hlaw_add'] at ht
    refine ⟨fun m ↦ ((continuous_id.inner continuous_const).measurable).comp_aemeasurable
        (hmeas_Y₃ m), aemeasurable_id, ?_⟩
    have hlim_id : (⟨Measure.map id (gaussianReal ⟪biasLim, u⟫ v₃), inferInstance⟩ :
        ProbabilityMeasure ℝ) = ⟨gaussianReal ⟪biasLim, u⟫ v₃, inferInstance⟩ :=
      ProbabilityMeasure.toMeasure_injective Measure.map_id
    rw [hlim_id]
    refine ht.congr' ?_
    filter_upwards [hpt_inner] with m hm
    exact ProbabilityMeasure.toMeasure_injective (congrArg P₀.map hm.symm)
  have hgm : Measurable gammaRatioMap :=
    (WithLp.measurable_toLp 2 (Fin 2 → ℝ)).comp (measurable_pi_iff.mpr fun i ↦ by
      fin_cases i
      · exact (by fun_prop : Measurable fun x : EuclideanSpace ℝ (Fin 3) ↦ x 0).div (by fun_prop)
      · exact ((by fun_prop : Measurable fun x : EuclideanSpace ℝ (Fin 3) ↦ x 0).add
          (by fun_prop)).div (by fun_prop))
  have hdelta := tendstoInDistribution_smul_sub_multivariateGaussian_of_mean hn hY₃_aem hS₃_psd
    hY₃_clt hgm hasFDerivAt_gammaRatioMap
  rw [gammaRatioJac_mulVec_bias, gammaRatioJac_mul_diag_mul_transpose] at hdelta
  have hgθ : gammaRatioMap θ₃ = toLp 2 ![p₁, p₂] := by
    ext i; fin_cases i <;> simp [gammaRatioMap, θ₃]
  have hae_ratio : ∀ᶠ m in atTop,
      (fun ω ↦ gammaRatioMap (Y₃ m ω)) =ᵐ[P₀]
        fun ω ↦ toLp 2 ![G₁ m ω / (G₁ m ω + G₂ m ω + G₃ m ω),
          (G₁ m ω + G₂ m ω) / (G₁ m ω + G₂ m ω + G₃ m ω)] := by
    filter_upwards [hn.eventually_ge_atTop 1] with m hnm
    have hn_pos : (0 : ℝ) < (n m : ℝ) := by positivity
    filter_upwards [((hG₁_law m).ae_iff measurableSet_Ioi.mem).mpr (ae_pos_gammaMeasure _ _),
      ((hG₂_law m).ae_iff measurableSet_Ioi.mem).mpr (ae_pos_gammaMeasure _ _),
      ((hG₃_law m).ae_iff measurableSet_Ioi.mem).mpr (ae_pos_gammaMeasure _ _)] with ω h1 h2 h3
    rw [Set.mem_Ioi] at h1 h2 h3
    have hsum_pos : 0 < G₁ m ω + G₂ m ω + G₃ m ω := by linarith
    ext i; fin_cases i <;>
      simp only [gammaRatioMap, Y₃, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;>
      field_simp [hn_pos.ne', hsum_pos.ne']
  let scalePair (m : ℕ) : (ℝ × ℝ) → EuclideanSpace ℝ (Fin 2) := fun q ↦
    √(n m : ℝ) • (toLp 2 ![q.1 - p₁, q.2 - p₂] : EuclideanSpace ℝ (Fin 2))
  have hsc_meas (m : ℕ) : Measurable (scalePair m) :=
    (measurable_const_smul _).comp ((WithLp.measurable_toLp 2 (Fin 2 → ℝ)).comp
      (measurable_pi_iff.mpr fun i ↦ by
        fin_cases i
        · exact measurable_fst.sub measurable_const
        · exact measurable_snd.sub measurable_const))
  have hmeas_U (m : ℕ) : AEMeasurable (fun ω ↦ √(n m : ℝ) •
      (toLp 2 ![seqOrderStatistic (fun j ↦ U m j ω) (n m) (k₁ m) - p₁,
        seqOrderStatistic (fun j ↦ U m j ω) (n m) (k₂ m) - p₂] : EuclideanSpace ℝ (Fin 2)))
      (P m) :=
    (hsc_meas m).comp_aemeasurable (hratio_law m).aemeasurable
  refine ⟨hmeas_U, hZ.aemeasurable, ?_⟩
  rw [probMeasure_map_eq_of_hasLaw hZ]
  have ht_delta := hdelta.tendsto
  have hmap_id : (⟨Measure.map id (multivariateGaussian (toLp 2 ![μ₁, μ₂])
      (smirnovUniformCovMatrix p₁ p₂)), inferInstance⟩ :
      ProbabilityMeasure (EuclideanSpace ℝ (Fin 2))) =
      ⟨multivariateGaussian (toLp 2 ![μ₁, μ₂])
      (smirnovUniformCovMatrix p₁ p₂), inferInstance⟩ :=
    ProbabilityMeasure.toMeasure_injective Measure.map_id
  rw [hmap_id] at ht_delta
  dsimp only [smirnovUniformCovMatrix] at ht_delta
  refine ht_delta.congr' ?_
  filter_upwards [hae_ratio] with m hm
  refine ProbabilityMeasure.toMeasure_injective ?_
  have hpair_aem : AEMeasurable (fun ω ↦ (G₁ m ω / (G₁ m ω + G₂ m ω + G₃ m ω),
      (G₁ m ω + G₂ m ω) / (G₁ m ω + G₂ m ω + G₃ m ω))) P₀ := by
    have hm1 := (hG₁_law m).aemeasurable
    have hm2 := (hG₂_law m).aemeasurable
    have hm3 := (hG₃_law m).aemeasurable
    exact (hm1.div ((hm1.add hm2).add hm3)).prodMk ((hm1.add hm2).div ((hm1.add hm2).add hm3))
  have hlhs : (P m).map (fun ω ↦ √(n m : ℝ) •
      (toLp 2 ![seqOrderStatistic (fun j ↦ U m j ω) (n m) (k₁ m) - p₁,
        seqOrderStatistic (fun j ↦ U m j ω) (n m) (k₂ m) - p₂] : EuclideanSpace ℝ (Fin 2))) =
      (P₀.map (fun ω ↦ (G₁ m ω / (G₁ m ω + G₂ m ω + G₃ m ω),
        (G₁ m ω + G₂ m ω) / (G₁ m ω + G₂ m ω + G₃ m ω)))).map (scalePair m) := by
    rw [show (fun ω ↦ √(n m : ℝ) •
        (toLp 2 ![seqOrderStatistic (fun j ↦ U m j ω) (n m) (k₁ m) - p₁,
          seqOrderStatistic (fun j ↦ U m j ω) (n m) (k₂ m) - p₂] : EuclideanSpace ℝ (Fin 2))) =
        (scalePair m) ∘ fun ω ↦ (seqOrderStatistic (fun j ↦ U m j ω) (n m) (k₁ m),
          seqOrderStatistic (fun j ↦ U m j ω) (n m) (k₂ m)) from rfl,
      ← AEMeasurable.map_map_of_aemeasurable (hsc_meas m).aemeasurable (hratio_law m).aemeasurable,
      (hratio_law m).map_eq]
  have hrhs : P₀.map (fun ω ↦ √(n m : ℝ) • (gammaRatioMap (Y₃ m ω) - gammaRatioMap θ₃)) =
      (P₀.map (fun ω ↦ (G₁ m ω / (G₁ m ω + G₂ m ω + G₃ m ω),
        (G₁ m ω + G₂ m ω) / (G₁ m ω + G₂ m ω + G₃ m ω)))).map (scalePair m) := by
    have hae_sc : (fun ω ↦ √(n m : ℝ) • (gammaRatioMap (Y₃ m ω) - gammaRatioMap θ₃)) =ᵐ[P₀]
        (scalePair m) ∘ fun ω ↦ (G₁ m ω / (G₁ m ω + G₂ m ω + G₃ m ω),
          (G₁ m ω + G₂ m ω) / (G₁ m ω + G₂ m ω + G₃ m ω)) := by
      filter_upwards [hm] with ω hω
      simp only [Function.comp_apply, scalePair, hgθ, hω]
      ext i; fin_cases i <;> simp
    rw [Measure.map_congr hae_sc,
      ← AEMeasurable.map_map_of_aemeasurable (hsc_meas m).aemeasurable hpair_aem]
  rw [ProbabilityMeasure.coe_mk, ProbabilityMeasure.coe_mk]
  exact hrhs.trans hlhs.symm

/-- **Smirnov's bivariate central order-statistic CLT**: for an arbitrary real probability measure
`μ` whose CDF is differentiable at `μ.quantile p₁` and `μ.quantile p₂` (`0 < p₁ < p₂ < 1`) with
derivatives `c₁ > 0` and `c₂ > 0`, the normalized pair
`√(n m) • ![X_{(k₁ m, n m)} - μ.quantile p₁, X_{(k₂ m, n m)} - μ.quantile p₂]` converges in
distribution to `multivariateGaussian (toLp 2 ![μ₁ / c₁, μ₂ / c₂]) Σ` with covariance
`Σ = !![p₁ * (1 - p₁) / c₁ ^ 2, p₁ * (1 - p₂) / (c₁ * c₂);`
`       p₁ * (1 - p₂) / (c₁ * c₂), p₂ * (1 - p₂) / c₂ ^ 2]`. -/
theorem tendstoInDistribution_pair_seqOrderStatistic
    {Ω : ℕ → Type*} [∀ m, MeasurableSpace (Ω m)] {P : (m : ℕ) → Measure (Ω m)}
    [∀ m, IsProbabilityMeasure (P m)]
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {X : (m : ℕ) → ℕ → Ω m → ℝ}
    (hX_indep : ∀ m, iIndepFun (X m) (P m))
    (hX_law : ∀ m j, HasLaw (X m j) μ (P m))
    {p₁ p₂ μ₁ μ₂ c₁ c₂ : ℝ} (hp₁ : 0 < p₁) (hp₁₂ : p₁ < p₂) (hp₂ : p₂ < 1)
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hderiv₁ : HasDerivAt (cdf μ) c₁ (μ.quantile p₁))
    (hderiv₂ : HasDerivAt (cdf μ) c₂ (μ.quantile p₂))
    {n k₁ k₂ : ℕ → ℕ} (hn : Tendsto n atTop atTop)
    (hk₁ : ∀ m, 1 ≤ k₁ m) (hk₁₂ : ∀ m, k₁ m < k₂ m) (hk₂ : ∀ m, k₂ m ≤ n m)
    (hlim₁ : Tendsto (fun m ↦ √(n m : ℝ) * ((k₁ m : ℝ) / (n m : ℝ) - p₁)) atTop (𝓝 μ₁))
    (hlim₂ : Tendsto (fun m ↦ √(n m : ℝ) * ((k₂ m : ℝ) / (n m : ℝ) - p₂)) atTop (𝓝 μ₂))
    {Z : Ω' → EuclideanSpace ℝ (Fin 2)}
    (hZ : HasLaw Z (multivariateGaussian (toLp 2 ![μ₁ / c₁, μ₂ / c₂])
      (Matrix.of ![![p₁ * (1 - p₁) / c₁ ^ 2, p₁ * (1 - p₂) / (c₁ * c₂)],
        ![p₁ * (1 - p₂) / (c₁ * c₂), p₂ * (1 - p₂) / c₂ ^ 2]])) P') :
    TendstoInDistribution
      (fun m ω ↦ √(n m : ℝ) •
        (toLp 2 ![seqOrderStatistic (fun j ↦ X m j ω) (n m) (k₁ m) - μ.quantile p₁,
          seqOrderStatistic (fun j ↦ X m j ω) (n m) (k₂ m) - μ.quantile p₂] :
          EuclideanSpace ℝ (Fin 2)))
      atTop Z P P' := by
  have : IsProbabilityMeasure (uniformMeasure (0 : ℝ) 1) :=
    isProbabilityMeasure_uniformMeasure zero_lt_one
  let Ω₀ := ℕ → ℝ
  let P₀ : Measure Ω₀ := Measure.infinitePi fun _ : ℕ ↦ uniformMeasure 0 1
  have hU_indep : iIndepFun (fun (j : ℕ) (ω : Ω₀) ↦ ω j) P₀ :=
    iIndepFun_eval_infinitePi (fun _ : ℕ ↦ uniformMeasure 0 1)
  have hU_law (j : ℕ) : HasLaw (fun ω : Ω₀ ↦ ω j) (uniformMeasure 0 1) P₀ :=
    ⟨(measurable_pi_apply j).aemeasurable,
      Measure.infinitePi_map_eval (μ := fun _ : ℕ ↦ uniformMeasure 0 1) j⟩
  have hq_deriv₁ : HasDerivAt μ.quantile c₁⁻¹ p₁ :=
    PaperLib.MeasureTheory.Measure.hasDerivAt_quantile_of_hasDerivAt μ
      ⟨hp₁, hp₁₂.trans hp₂⟩ hc₁ hderiv₁
  have hq_deriv₂ : HasDerivAt μ.quantile c₂⁻¹ p₂ :=
    PaperLib.MeasureTheory.Measure.hasDerivAt_quantile_of_hasDerivAt μ
      ⟨hp₁.trans hp₁₂, hp₂⟩ hc₂ hderiv₂
  let gQ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun u ↦
    toLp 2 ![μ.quantile (u 0), μ.quantile (u 1)]
  let DQ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![c₁⁻¹, c₂⁻¹]
  have hgQ_deriv : HasFDerivAt gQ
      (LinearMap.toContinuousLinearMap DQ.toEuclideanLin) (toLp 2 ![p₁, p₂]) := by
    let l₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
    let l₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 1
    refine (prodEquivEuclidean2.hasFDerivAt.comp (toLp 2 ![p₁, p₂])
      ((hq_deriv₁.comp_hasFDerivAt _ l₀.hasFDerivAt).prodMk
        (hq_deriv₂.comp_hasFDerivAt _ l₁.hasFDerivAt))).congr_fderiv ?_
    ext h i; fin_cases i <;>
      simp [prodEquivEuclidean2, l₀, l₁, DQ, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two]
  have hgQ_meas : Measurable gQ :=
    (WithLp.measurable_toLp 2 (Fin 2 → ℝ)).comp (measurable_pi_iff.mpr fun i ↦ by
      fin_cases i <;> exact μ.measurable_quantile.comp (by fun_prop))
  let Uvec : ℕ → Ω₀ → EuclideanSpace ℝ (Fin 2) := fun m ω ↦
    toLp 2 ![seqOrderStatistic (fun j ↦ ω j) (n m) (k₁ m),
      seqOrderStatistic (fun j ↦ ω j) (n m) (k₂ m)]
  have hUvec_aem (m : ℕ) : AEMeasurable (Uvec m) P₀ :=
    ((WithLp.measurable_toLp 2 (Fin 2 → ℝ)).comp (measurable_pi_iff.mpr fun i ↦ by
      fin_cases i <;> exact measurable_seqOrderStatistic _ _)).aemeasurable
  have hU_clt := tendstoInDistribution_pair_seqOrderStatistic_uniformMeasure (P := fun _ ↦ P₀)
    (P' := multivariateGaussian (toLp 2 ![μ₁, μ₂]) (smirnovUniformCovMatrix p₁ p₂))
    (fun _ ↦ hU_indep) (fun _ j ↦ hU_law j) hp₁ hp₁₂ hp₂ hn hk₁ hk₁₂ hk₂ hlim₁ hlim₂ HasLaw.id
  have hdelta := tendstoInDistribution_smul_sub_multivariateGaussian_of_mean hn hUvec_aem
    (posSemidef_smirnovUniformCovMatrix hp₁ hp₁₂ hp₂)
    (by convert hU_clt using 3 with m ω; ext i; fin_cases i <;> simp [Uvec])
    hgQ_meas hgQ_deriv
  have hDQ_mean : DQ.toEuclideanLin (toLp 2 ![μ₁, μ₂]) = toLp 2 ![μ₁ / c₁, μ₂ / c₂] := by
    ext i; fin_cases i <;>
      simp [DQ, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, div_eq_mul_inv,
        mul_comm]
  have hDQ_cov :
      DQ * smirnovUniformCovMatrix p₁ p₂ * DQ.transpose = smirnovCovMatrix p₁ p₂ c₁ c₂ := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [DQ, smirnovUniformCovMatrix, smirnovCovMatrix, Matrix.mul_apply,
        Fin.sum_univ_two, div_eq_mul_inv] <;> ring
  rw [hDQ_mean, hDQ_cov] at hdelta
  let extract (m : ℕ) : (Fin (n m) → ℝ) → EuclideanSpace ℝ (Fin 2) := fun v ↦
    √(n m : ℝ) • (toLp 2 ![v ⟨k₁ m - 1, by have := hk₁ m; have := hk₁₂ m; have := hk₂ m; omega⟩ -
      μ.quantile p₁,
      v ⟨k₂ m - 1, by have := hk₁ m; have := hk₁₂ m; have := hk₂ m; omega⟩ -
      μ.quantile p₂] : EuclideanSpace ℝ (Fin 2))
  have hex_meas (m : ℕ) : Measurable (extract m) :=
    (measurable_const_smul _).comp ((WithLp.measurable_toLp 2 (Fin 2 → ℝ)).comp
      (measurable_pi_iff.mpr fun i ↦ by
        fin_cases i <;> exact (measurable_pi_apply _).sub measurable_const))
  have hX_eq (m : ℕ) : (fun ω ↦ √(n m : ℝ) •
      (toLp 2 ![seqOrderStatistic (fun j ↦ X m j ω) (n m) (k₁ m) - μ.quantile p₁,
        seqOrderStatistic (fun j ↦ X m j ω) (n m) (k₂ m) - μ.quantile p₂] :
        EuclideanSpace ℝ (Fin 2))) =
      extract m ∘ fun ω (i : Fin (n m)) ↦ seqOrderStatistic (fun j ↦ X m j ω) (n m) (i.1 + 1) := by
    ext ω; simp only [Function.comp_apply, extract]
    rw [Nat.sub_add_cancel (hk₁ m), Nat.sub_add_cancel (by have := hk₁ m; have := hk₁₂ m; omega)]
  have hlaw_pair (m : ℕ) :
      (P m).map (fun ω ↦ √(n m : ℝ) •
        (toLp 2 ![seqOrderStatistic (fun j ↦ X m j ω) (n m) (k₁ m) - μ.quantile p₁,
          seqOrderStatistic (fun j ↦ X m j ω) (n m) (k₂ m) - μ.quantile p₂] :
          EuclideanSpace ℝ (Fin 2))) =
      P₀.map (fun ω ↦ √(n m : ℝ) • (gQ (Uvec m ω) - gQ (toLp 2 ![p₁, p₂]))) := by
    have htup := hasLaw_tuple_seqOrderStatistic_eq_map_quantile_uniform
      (hX_indep m) (hX_law m) hU_indep hU_law (n m)
    have hU_eq : (fun ω ↦ √(n m : ℝ) • (gQ (Uvec m ω) - gQ (toLp 2 ![p₁, p₂]))) =
        extract m ∘ fun ω (i : Fin (n m)) ↦
          μ.quantile (seqOrderStatistic (fun j ↦ ω j) (n m) (i.1 + 1)) := by
      ext ω i; fin_cases i
      · simp [Function.comp_apply, extract, gQ, Uvec, Nat.sub_add_cancel (hk₁ m)]
      · simp only [Function.comp_apply, extract, gQ, Uvec, Fin.mk_one,
          Matrix.cons_val_one, Matrix.cons_val_zero, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
        rw [Nat.sub_add_cancel (by have := hk₁ m; have := hk₁₂ m; omega)]
    rw [hX_eq m, hU_eq,
      ← AEMeasurable.map_map_of_aemeasurable (hex_meas m).aemeasurable htup.aemeasurable,
      htup.map_eq]
    exact Measure.map_map (hex_meas m) (measurable_pi_iff.mpr fun i ↦
      μ.measurable_quantile.comp (measurable_seqOrderStatistic _ _))
  refine ⟨fun m ↦ by
    have htup := hasLaw_tuple_seqOrderStatistic_eq_map_quantile_uniform
      (hX_indep m) (hX_law m) hU_indep hU_law (n m)
    rw [hX_eq m]
    exact (hex_meas m).comp_aemeasurable htup.aemeasurable,
    hZ.aemeasurable, ?_⟩
  have hlim_id : (⟨Measure.map id (multivariateGaussian (toLp 2 ![μ₁ / c₁, μ₂ / c₂])
      (smirnovCovMatrix p₁ p₂ c₁ c₂)), inferInstance⟩ :
      ProbabilityMeasure (EuclideanSpace ℝ (Fin 2))) =
    ⟨multivariateGaussian (toLp 2 ![μ₁ / c₁, μ₂ / c₂])
      (Matrix.of ![![p₁ * (1 - p₁) / c₁ ^ 2, p₁ * (1 - p₂) / (c₁ * c₂)],
        ![p₁ * (1 - p₂) / (c₁ * c₂), p₂ * (1 - p₂) / c₂ ^ 2]]), inferInstance⟩ :=
    ProbabilityMeasure.toMeasure_injective Measure.map_id
  have hpm_pair (m : ℕ) :
      (⟨P₀.map (fun ω ↦ √(n m : ℝ) • (gQ (Uvec m ω) - gQ (toLp 2 ![p₁, p₂]))),
          inferInstance⟩ : ProbabilityMeasure (EuclideanSpace ℝ (Fin 2))) =
        ⟨(P m).map (fun ω ↦ √(n m : ℝ) •
          (toLp 2 ![seqOrderStatistic (fun j ↦ X m j ω) (n m) (k₁ m) - μ.quantile p₁,
            seqOrderStatistic (fun j ↦ X m j ω) (n m) (k₂ m) - μ.quantile p₂] :
            EuclideanSpace ℝ (Fin 2))), inferInstance⟩ :=
    ProbabilityMeasure.toMeasure_injective (hlaw_pair m).symm
  rw [probMeasure_map_eq_of_hasLaw hZ, ← hlim_id]
  exact hdelta.tendsto.congr hpm_pair

/-- **Smirnov's univariate central order-statistic CLT**: for a real probability measure `μ`
whose CDF has derivative `c > 0` at `μ.quantile p` (`p ∈ Set.Ioo 0 1`), and central ranks
`1 ≤ k m ≤ n m` with `n m → ∞` and `√(n m) * (k m / n m - p) → μ₀`, the normalized order
statistic `√(n m) * (X_{(k m, n m)} - μ.quantile p)` converges in distribution to
`gaussianReal (μ₀ / c) ⟨p * (1 - p) / c ^ 2, by positivity⟩`. -/
theorem tendstoInDistribution_seqOrderStatistic
    {Ω : ℕ → Type*} [∀ m, MeasurableSpace (Ω m)] {P : (m : ℕ) → Measure (Ω m)}
    [∀ m, IsProbabilityMeasure (P m)]
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {X : (m : ℕ) → ℕ → Ω m → ℝ}
    (hX_indep : ∀ m, iIndepFun (X m) (P m))
    (hX_law : ∀ m j, HasLaw (X m j) μ (P m))
    {p μ₀ c : ℝ} (hp : p ∈ Set.Ioo 0 1) (hc : 0 < c)
    (hderiv : HasDerivAt (cdf μ) c (μ.quantile p))
    {n k : ℕ → ℕ} (hn : Tendsto n atTop atTop)
    (hk₁ : ∀ m, 1 ≤ k m) (hk₂ : ∀ m, k m ≤ n m)
    (hlim : Tendsto (fun m ↦ √(n m : ℝ) * ((k m : ℝ) / (n m : ℝ) - p)) atTop (𝓝 μ₀))
    {W : Ω' → ℝ}
    (hW : HasLaw W (gaussianReal (μ₀ / c) (NNReal.mk (p * (1 - p) / c ^ 2) (by
      have := hp.1; have := sub_pos.mpr hp.2; positivity))) P') :
    TendstoInDistribution
      (fun m ω ↦ √(n m : ℝ) * (seqOrderStatistic (fun j ↦ X m j ω) (n m) (k m) - μ.quantile p))
      atTop W P P' := by
  have : IsProbabilityMeasure (uniformMeasure (0 : ℝ) 1) :=
    isProbabilityMeasure_uniformMeasure zero_lt_one
  let Ω₀ := ℕ → ℝ
  let P₀ : Measure Ω₀ := Measure.infinitePi fun _ : ℕ ↦ uniformMeasure 0 1
  have hU_indep : iIndepFun (fun (j : ℕ) (ω : Ω₀) ↦ ω j) P₀ :=
    iIndepFun_eval_infinitePi (fun _ : ℕ ↦ uniformMeasure 0 1)
  have hU_law (j : ℕ) : HasLaw (fun ω : Ω₀ ↦ ω j) (uniformMeasure 0 1) P₀ :=
    ⟨(measurable_pi_apply j).aemeasurable,
      Measure.infinitePi_map_eval (μ := fun _ : ℕ ↦ uniformMeasure 0 1) j⟩
  have hq_deriv : HasDerivAt μ.quantile c⁻¹ p :=
    PaperLib.MeasureTheory.Measure.hasDerivAt_quantile_of_hasDerivAt μ hp hc hderiv
  let p₂ : ℝ := (p + 1) / 2
  have hp₁₂ : p < p₂ := by dsimp [p₂]; linarith [hp.2]
  have hp₂ : p₂ < 1 := by dsimp [p₂]; linarith [hp.2]
  have hk_ratio := tendsto_div_of_tendsto_sqrt_mul hn hlim
  let k₂ : ℕ → ℕ := fun m ↦ max (k m + 1) ⌈p₂ * (n m : ℝ)⌉₊
  let n' : ℕ → ℕ := fun m ↦ max (n m) (k₂ m)
  have hn'_eq : ∀ᶠ m in atTop, n' m = n m ∧ k m < ⌈p₂ * (n m : ℝ)⌉₊ ∧
      ⌈p₂ * (n m : ℝ)⌉₊ ≤ n m := by
    have hp_low : p < (p + p₂) / 2 := by linarith
    filter_upwards [hk_ratio.eventually (Iio_mem_nhds hp_low),
      hn.eventually_ge_atTop (Nat.ceil (2 / (1 - p₂)) + 2)] with m hkm hnm
    have hn_pos : (0 : ℝ) < (n m : ℝ) := by
      have : 2 ≤ n m := le_trans (by omega) hnm; positivity
    have hceil_lt : ⌈p₂ * (n m : ℝ)⌉₊ ≤ n m := by
      rw [Nat.ceil_le]
      have h1 : (2 : ℝ) / (1 - p₂) ≤ (n m : ℝ) :=
        (Nat.le_ceil _).trans (Nat.cast_le.mpr (by omega))
      have h2 := (div_le_iff₀ (sub_pos.mpr hp₂)).mp h1
      linarith
    have hk_lt_ceil : k m < ⌈p₂ * (n m : ℝ)⌉₊ := by
      have h1 : (k m : ℝ) < p₂ * (n m : ℝ) := by
        have := (div_lt_iff₀ hn_pos).mp hkm; nlinarith
      exact_mod_cast h1.trans_le (Nat.le_ceil _)
    refine ⟨?_, hk_lt_ceil, hceil_lt⟩
    dsimp [n', k₂]; rw [max_eq_right (Nat.succ_le_of_lt hk_lt_ceil), max_eq_left hceil_lt]
  have hlim₁' : Tendsto (fun m ↦ √(n' m : ℝ) * ((k m : ℝ) / (n' m : ℝ) - p)) atTop (𝓝 μ₀) := by
    refine hlim.congr' ?_; filter_upwards [hn'_eq] with m ⟨hn'm, _, _⟩; rw [hn'm]
  have hlim₂' : Tendsto (fun m ↦ √(n' m : ℝ) * ((k₂ m : ℝ) / (n' m : ℝ) - p₂)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (tendsto_inv_sqrt_atTop hn)
    filter_upwards [hn'_eq, hn.eventually_ge_atTop 1] with m ⟨hn'm, hk_lt, _⟩ hnm
    have hn_pos : (0 : ℝ) < (n m : ℝ) := by positivity
    have hsq_pos : (0 : ℝ) < √(n m : ℝ) := Real.sqrt_pos.mpr hn_pos
    rw [hn'm]
    have hk₂_eq : (k₂ m : ℝ) = (⌈p₂ * (n m : ℝ)⌉₊ : ℝ) := by
      dsimp [k₂]; rw [max_eq_right (Nat.succ_le_of_lt hk_lt)]
    rw [hk₂_eq, Real.norm_eq_abs, abs_mul, abs_of_pos hsq_pos]
    have hlo : 0 ≤ (⌈p₂ * (n m : ℝ)⌉₊ : ℝ) / (n m : ℝ) - p₂ := by
      rw [sub_nonneg, le_div_iff₀ hn_pos]; exact Nat.le_ceil _
    have hhi : (⌈p₂ * (n m : ℝ)⌉₊ : ℝ) / (n m : ℝ) - p₂ ≤ 1 / (n m : ℝ) := by
      rw [div_sub' hn_pos.ne', div_le_div_iff_of_pos_right hn_pos]
      have hp₂_nonneg : 0 ≤ p₂ * (n m : ℝ) := mul_nonneg (by linarith [hp.1]) hn_pos.le
      linarith [Nat.ceil_lt_add_one hp₂_nonneg]
    rw [abs_of_nonneg hlo]
    calc √(n m : ℝ) * ((⌈p₂ * (n m : ℝ)⌉₊ : ℝ) / (n m : ℝ) - p₂)
        ≤ √(n m : ℝ) * (1 / (n m : ℝ)) := mul_le_mul_of_nonneg_left hhi hsq_pos.le
      _ = (√(n m : ℝ))⁻¹ := by simpa using sqrt_mul_div_self hn_pos 1
  let covU : Matrix (Fin 2) (Fin 2) ℝ := smirnovUniformCovMatrix p p₂
  have hcovU_psd := posSemidef_smirnovUniformCovMatrix hp.1 hp₁₂ hp₂
  have hn'_top : Tendsto n' atTop atTop :=
    tendsto_atTop_atTop.mpr fun B ↦
      let ⟨N, hN⟩ := tendsto_atTop_atTop.mp hn B; ⟨N, fun m hm ↦ (hN m hm).trans (le_max_left _ _)⟩
  have hU_biv := tendstoInDistribution_pair_seqOrderStatistic_uniformMeasure (P := fun _ ↦ P₀)
    (P' := multivariateGaussian (toLp 2 ![μ₀, 0]) covU)
    (fun _ ↦ hU_indep) (fun _ j ↦ hU_law j) hp.1 hp₁₂ hp₂ hn'_top
    hk₁ (fun m ↦ lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _))
    (fun _ ↦ le_max_right _ _) hlim₁' hlim₂' HasLaw.id
  let v_u : ℝ≥0 := NNReal.mk (p * (1 - p)) (mul_nonneg hp.1.le (sub_nonneg.mpr hp.2.le))
  have hU_1d : TendstoInDistribution
      (fun m ω ↦ √(n m : ℝ) * (seqOrderStatistic (fun j ↦ ω j) (n m) (k m) - p))
      atTop (id : ℝ → ℝ) (fun _ ↦ P₀) (gaussianReal μ₀ v_u) := by
    let proj0 : EuclideanSpace ℝ (Fin 2) → ℝ := fun v ↦ v 0
    have hproj := hU_biv.continuous_comp (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous
    have hlaw_proj : HasLaw (EuclideanSpace.proj (𝕜 := ℝ) 0) (gaussianReal μ₀ v_u)
        (multivariateGaussian (toLp 2 ![μ₀, 0]) covU) := by
      have h0 : (EuclideanSpace.proj (𝕜 := ℝ) 0 : EuclideanSpace ℝ (Fin 2) → ℝ) =
          fun v ↦ ⟪v, toLp 2 ![1, 0]⟫ := by
        ext v; simp [PiLp.inner_apply, Fin.sum_univ_two]
      rw [h0]
      have h := hasLaw_inner_right_multivariateGaussian hcovU_psd
        (HasLaw.id (μ := multivariateGaussian (toLp 2 ![μ₀, 0]) covU)) (toLp 2 ![1, 0])
      have hm_eq : ⟪(toLp 2 ![μ₀, 0] : EuclideanSpace ℝ (Fin 2)), toLp 2 ![1, 0]⟫ = μ₀ := by
        simp [PiLp.inner_apply, Fin.sum_univ_two]
      have hv_eq : (⟨(toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2)).ofLp ⬝ᵥ
          (smirnovUniformCovMatrix p p₂).mulVec (toLp 2 ![1, 0]).ofLp,
          hcovU_psd.dotProduct_mulVec_nonneg _⟩ : ℝ≥0) = v_u := by
        ext; simp [v_u, smirnovUniformCovMatrix, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
      rwa [hm_eq, hv_eq] at h
    have ht := hproj.tendsto
    rw [Function.comp_id, probMeasure_map_eq_of_hasLaw hlaw_proj] at ht
    refine ⟨fun m ↦ (measurable_const.mul ((measurable_seqOrderStatistic _ _).sub
      measurable_const)).aemeasurable, aemeasurable_id, ?_⟩
    have hlim_id : (⟨Measure.map id (gaussianReal μ₀ v_u), inferInstance⟩ : ProbabilityMeasure ℝ) =
        ⟨gaussianReal μ₀ v_u, inferInstance⟩ :=
      ProbabilityMeasure.toMeasure_injective Measure.map_id
    rw [hlim_id]
    refine ht.congr' ?_
    filter_upwards [hn'_eq] with m ⟨hn'm, _, _⟩
    exact ProbabilityMeasure.toMeasure_injective
      (congrArg P₀.map (funext fun ω ↦ by simp [hn'm]))
  have hU_1d_smul : TendstoInDistribution
      (fun m ω ↦ √(n m : ℝ) • (seqOrderStatistic (fun j ↦ ω j) (n m) (k m) - p))
      atTop (id : ℝ → ℝ) (fun _ ↦ P₀) (gaussianReal μ₀ v_u) := by
    simpa only [smul_eq_mul] using hU_1d
  have hdelta_1d := hU_1d_smul.smul_sub_of_measurable_of_hasFDerivAt
    (g := μ.quantile) (g' := c⁻¹ • ContinuousLinearMap.id ℝ ℝ)
    (tendsto_sqrt_atTop hn) (fun m ↦ (measurable_seqOrderStatistic _ _).aemeasurable)
    μ.measurable_quantile
    (by
      convert hq_deriv.hasFDerivAt using 1
      simp [ContinuousLinearMap.ext_iff, smul_eq_mul, mul_comm])
  let v_lim : ℝ≥0 := NNReal.mk (p * (1 - p) / c ^ 2)
    (div_nonneg (mul_nonneg hp.1.le (sub_nonneg.mpr hp.2.le)) (sq_nonneg c))
  have hlim_law : HasLaw (fun z : ℝ ↦ (c⁻¹ • ContinuousLinearMap.id ℝ ℝ) z)
      (gaussianReal (μ₀ / c) v_lim) (gaussianReal μ₀ v_u) := by
    have h1 := gaussianReal_const_mul (HasLaw.id (μ := gaussianReal μ₀ v_u)) c⁻¹
    have hm : c⁻¹ * μ₀ = μ₀ / c := by ring
    have hv : NNReal.mk (c⁻¹ ^ 2) (sq_nonneg _) * v_u = v_lim := by
      ext; simp [v_u, v_lim, div_eq_mul_inv]; ring
    rw [hm, hv] at h1
    simpa only [FunLike.coe_smul, ContinuousLinearMap.coe_id', Pi.smul_apply, id_eq,
      smul_eq_mul] using h1
  let projk : (m : ℕ) → (Fin (n m) → ℝ) → ℝ := fun m v ↦
    √(n m : ℝ) * (v ⟨k m - 1, by have := hk₁ m; have := hk₂ m; omega⟩ - μ.quantile p)
  have hpk_meas (m : ℕ) : Measurable (projk m) :=
    measurable_const.mul ((measurable_pi_apply _).sub measurable_const)
  have hX_eq (m : ℕ) : (fun ω ↦ √(n m : ℝ) *
      (seqOrderStatistic (fun j ↦ X m j ω) (n m) (k m) - μ.quantile p)) =
      (projk m) ∘ (fun ω (i : Fin (n m)) ↦
        seqOrderStatistic (fun j ↦ X m j ω) (n m) (i.1 + 1)) := by
    ext ω; simp only [Function.comp_apply, projk]; rw [Nat.sub_add_cancel (hk₁ m)]
  have hlaw_U_to_X (m : ℕ) :
      (P m).map (fun ω ↦ √(n m : ℝ) *
        (seqOrderStatistic (fun j ↦ X m j ω) (n m) (k m) - μ.quantile p)) =
      P₀.map (fun ω ↦ √(n m : ℝ) *
        (μ.quantile (seqOrderStatistic (fun j ↦ ω j) (n m) (k m)) - μ.quantile p)) := by
    have htup := hasLaw_tuple_seqOrderStatistic_eq_map_quantile_uniform
      (hX_indep m) (hX_law m) hU_indep hU_law (n m)
    have hU_eq : (fun ω : ℕ → ℝ ↦ √(n m : ℝ) *
        (μ.quantile (seqOrderStatistic (fun j ↦ ω j) (n m) (k m)) - μ.quantile p)) =
        (projk m) ∘ (fun (ω : ℕ → ℝ) (i : Fin (n m)) ↦
          μ.quantile (seqOrderStatistic (fun j ↦ ω j) (n m) (i.1 + 1))) := by
      ext ω; simp only [Function.comp_apply, projk]; rw [Nat.sub_add_cancel (hk₁ m)]
    rw [hX_eq m, hU_eq,
      ← AEMeasurable.map_map_of_aemeasurable (hpk_meas m).aemeasurable htup.aemeasurable,
      htup.map_eq, Measure.map_map (hpk_meas m) (by fun_prop)]
  refine ⟨fun m ↦ by
    have htup := hasLaw_tuple_seqOrderStatistic_eq_map_quantile_uniform
      (hX_indep m) (hX_law m) hU_indep hU_law (n m)
    rw [hX_eq m]
    exact (hpk_meas m).comp_aemeasurable htup.aemeasurable,
    hW.aemeasurable, ?_⟩
  have hlim_law' : HasLaw (fun ω' : ℝ ↦ (c⁻¹ • ContinuousLinearMap.id ℝ ℝ) (id ω'))
      (gaussianReal (μ₀ / c) v_lim) (gaussianReal μ₀ v_u) := hlim_law
  have hprob_W : (⟨P'.map W, inferInstance⟩ : ProbabilityMeasure ℝ) =
      ⟨(gaussianReal μ₀ v_u).map (fun ω' : ℝ ↦ (c⁻¹ • ContinuousLinearMap.id ℝ ℝ) (id ω')),
        inferInstance⟩ :=
    ProbabilityMeasure.toMeasure_injective (hW.map_eq.trans hlim_law'.map_eq.symm)
  rw [hprob_W]
  exact hdelta_1d.tendsto.congr fun m ↦ ProbabilityMeasure.toMeasure_injective (by
    have hsmul :
        (fun ω : ℕ → ℝ ↦ √(n m : ℝ) •
          (μ.quantile (seqOrderStatistic (fun j ↦ ω j) (n m) (k m)) - μ.quantile p)) =
        (fun ω : ℕ → ℝ ↦ √(n m : ℝ) *
          (μ.quantile (seqOrderStatistic (fun j ↦ ω j) (n m) (k m)) - μ.quantile p)) :=
      funext fun ω ↦ smul_eq_mul _ _
    rw [ProbabilityMeasure.coe_mk, ProbabilityMeasure.coe_mk, hsmul, ← hlaw_U_to_X m])

/-- **Consistency in probability of central order statistics at quantile continuity points**:
if `k m / n m → p` with `1 ≤ k m ≤ n m`, `n m → ∞`, and `ContinuousAt μ.quantile p`, then
`(P m).real {ω | ε < |X_{(k m, n m)} - μ.quantile p|} → 0` for every `ε > 0`. -/
theorem tendsto_measureReal_abs_sub_gt_seqOrderStatistic
    {Ω : ℕ → Type*} [∀ m, MeasurableSpace (Ω m)] {P : (m : ℕ) → Measure (Ω m)}
    {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {X : (m : ℕ) → ℕ → Ω m → ℝ}
    (hX_indep : ∀ m, iIndepFun (X m) (P m))
    (hX_law : ∀ m j, HasLaw (X m j) μ (P m))
    {p : ℝ}
    {n k : ℕ → ℕ} (hn : Tendsto n atTop atTop)
    (hk₁ : ∀ m, 1 ≤ k m) (hk₂ : ∀ m, k m ≤ n m)
    (hk_lim : Tendsto (fun m ↦ (k m : ℝ) / (n m : ℝ)) atTop (𝓝 p))
    (hcont : ContinuousAt μ.quantile p) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun m ↦ (P m).real
      {ω | ε < |seqOrderStatistic (fun j ↦ X m j ω) (n m) (k m) - μ.quantile p|})
      atTop (𝓝 0) := by
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp (Metric.tendsto_nhds.mp hcont ε hε)
  let α : ℕ → ℝ := fun m ↦ (k m : ℝ)
  let β : ℕ → ℝ := fun m ↦ ((n m - k m + 1 : ℕ) : ℝ)
  have hα_pos (m : ℕ) : 0 < α m := by dsimp [α]; have := hk₁ m; positivity
  have hβ_pos (m : ℕ) : 0 < β m := by dsimp [β]; positivity
  have (m : ℕ) : IsProbabilityMeasure (betaMeasure (α m) (β m)) :=
    isProbabilityMeasureBeta (hα_pos m) (hβ_pos m)
  have hmean_lim : Tendsto (fun m ↦ α m / (α m + β m)) atTop (𝓝 p) := by
    have h1 : Tendsto (fun m ↦ (k m : ℝ) / ((n m : ℝ) + 1)) atTop (𝓝 p) := by
      have hratio : Tendsto (fun m ↦ (n m : ℝ) / ((n m : ℝ) + 1)) atTop (𝓝 1) := by
        have hinv : Tendsto (fun m ↦ 1 + (1 : ℝ) / (n m : ℝ)) atTop (𝓝 (1 + 0)) :=
          tendsto_const_nhds.add
            (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hn))
        rw [add_zero] at hinv
        have h := (hinv.inv₀ one_ne_zero).congr' (by
          filter_upwards [hn.eventually_ge_atTop 1] with m hnm
          have hn_pos : (0 : ℝ) < (n m : ℝ) := by positivity
          have h1 : 1 + (1 : ℝ) / (n m : ℝ) = ((n m : ℝ) + 1) / (n m : ℝ) := by
            field_simp [hn_pos.ne']
          rw [h1, inv_div])
        rwa [inv_one] at h
      simpa using (hk_lim.mul hratio).congr' <| by
        filter_upwards [hn.eventually_ge_atTop 1] with m hnm
        have hn_pos : (0 : ℝ) < (n m : ℝ) := by positivity
        field_simp [hn_pos.ne']
    refine h1.congr fun m ↦ ?_
    congr 1; dsimp [α, β]
    have hsub : ((n m - k m + 1 : ℕ) : ℝ) = (n m : ℝ) - (k m : ℝ) + 1 := by
      rw [Nat.cast_add, Nat.cast_sub (hk₂ m), Nat.cast_one]
    linarith
  have hvar_lim : Tendsto (fun m ↦ variance id (betaMeasure (α m) (β m))) atTop (𝓝 0) := by
    have hdom : Tendsto (fun m ↦ (1 : ℝ) / ((n m : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_natCast_atTop_atTop.comp hn).atTop_add tendsto_const_nhds)
    refine squeeze_zero (fun m ↦ variance_nonneg _ _) (fun m ↦ ?_) hdom
    rw [variance_id_betaMeasure (hα_pos m) (hβ_pos m)]
    have hab : α m + β m = (n m : ℝ) + 1 := by
      dsimp [α, β]; rw [Nat.cast_add, Nat.cast_sub (hk₂ m), Nat.cast_one]; ring
    rw [hab]
    have hn_nonneg : (0 : ℝ) ≤ (n m : ℝ) := Nat.cast_nonneg _
    have hden_pos : 0 < ((n m : ℝ) + 1) ^ 2 * ((n m : ℝ) + 1 + 1) := by positivity
    rw [div_le_div_iff₀ hden_pos (by positivity)]
    have hprod_le : α m * β m ≤ ((n m : ℝ) + 1) ^ 2 := by
      have ha_le : α m ≤ (n m : ℝ) + 1 := by linarith [hβ_pos m]
      have hb_le : β m ≤ (n m : ℝ) + 1 := by linarith [hα_pos m]
      nlinarith [hα_pos m, hβ_pos m]
    nlinarith
  have hbeta_prob : Tendsto (fun m ↦ (betaMeasure (α m) (β m)).real {u | δ ≤ |u - p|})
      atTop (𝓝 0) := by
    have h2 : Tendsto (fun m ↦ (2 / δ) ^ 2 *
        (variance id (betaMeasure (α m) (β m)) + (α m / (α m + β m) - p) ^ 2))
        atTop (𝓝 0) := by
      have h := ((hvar_lim.add ((hmean_lim.sub (tendsto_const_nhds (x := p))).pow 2))).const_mul
        ((2 / δ) ^ 2)
      simpa using h
    refine squeeze_zero' (.of_forall fun _ ↦ measureReal_nonneg) ?_ h2
    filter_upwards [hmean_lim.eventually (Metric.ball_mem_nhds p (half_pos hδ_pos))] with m hm
    have hmean_eq : ∫ u, u ∂betaMeasure (α m) (β m) = α m / (α m + β m) :=
      integral_id_betaMeasure (hα_pos m) (hβ_pos m)
    have hsub : {u : ℝ | δ ≤ |u - p|} ⊆ {u : ℝ | δ / 2 ≤ |u - α m / (α m + β m)|} := by
      intro u hu; simp only [Set.mem_ofPred_eq] at hu ⊢; rw [Real.dist_eq] at hm
      linarith [abs_sub_le u (α m / (α m + β m)) p]
    have hcheb := mul_meas_ge_le_lintegral₀ (μ := betaMeasure (α m) (β m))
      (f := fun u : ℝ ↦ ENNReal.ofReal ((u - α m / (α m + β m)) ^ 2))
      ((measurable_id.sub measurable_const).pow_const 2).aemeasurable.ennreal_ofReal
      (ENNReal.ofReal ((δ / 2) ^ 2))
    have hset_eq : {u : ℝ | ENNReal.ofReal ((δ / 2) ^ 2) ≤
        ENNReal.ofReal ((u - α m / (α m + β m)) ^ 2)} =
        {u : ℝ | δ / 2 ≤ |u - α m / (α m + β m)|} := by
      ext u
      rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, ENNReal.ofReal_le_ofReal_iff (sq_nonneg _),
        ← sq_abs (u - α m / (α m + β m))]
      exact sq_le_sq₀ (by positivity) (abs_nonneg _)
    have hmem : MemLp id 2 (betaMeasure (α m) (β m)) :=
      memLp_of_bounded (ae_mem_Icc_betaMeasure (α m) (β m))
        measurable_id.aestronglyMeasurable 2
    have hsub_mem : MemLp (fun u : ℝ ↦ u - (betaMeasure (α m) (β m))[id]) 2
        (betaMeasure (α m) (β m)) :=
      hmem.sub (memLp_const _)
    have hint_sq : Integrable (fun u : ℝ ↦ (u - (betaMeasure (α m) (β m))[id]) ^ 2)
        (betaMeasure (α m) (β m)) := by
      simpa [Real.norm_eq_abs, sq_abs] using
        (memLp_two_iff_integrable_sq_norm hsub_mem.aestronglyMeasurable).mp hsub_mem
    have hvar_eq : variance id (betaMeasure (α m) (β m)) =
        ∫ u, (u - α m / (α m + β m)) ^ 2 ∂betaMeasure (α m) (β m) := by
      rw [variance_eq_integral hmem.aemeasurable]
      simp only [id_eq, hmean_eq]
    have hint_sq' : Integrable (fun u : ℝ ↦ (u - α m / (α m + β m)) ^ 2)
        (betaMeasure (α m) (β m)) := by
      simpa only [id_eq, hmean_eq] using hint_sq
    have hlint : ∫⁻ u, ENNReal.ofReal ((u - α m / (α m + β m)) ^ 2) ∂betaMeasure (α m) (β m) =
        ENNReal.ofReal (variance id (betaMeasure (α m) (β m))) := by
      rw [hvar_eq, ofReal_integral_eq_lintegral_ofReal hint_sq' (.of_forall fun _ ↦ sq_nonneg _)]
    rw [hset_eq, hlint] at hcheb
    have hreal :
        (δ / 2) ^ 2 * (betaMeasure (α m) (β m)).real {u | δ / 2 ≤ |u - α m / (α m + β m)|} ≤
        variance id (betaMeasure (α m) (β m)) := by
      have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hcheb
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
        ENNReal.toReal_ofReal (variance_nonneg _ _)] at h1
      exact h1
    calc (betaMeasure (α m) (β m)).real {u | δ ≤ |u - p|}
        ≤ (betaMeasure (α m) (β m)).real {u | δ / 2 ≤ |u - α m / (α m + β m)|} :=
          measureReal_mono hsub (measure_ne_top _ _)
      _ ≤ variance id (betaMeasure (α m) (β m)) / (δ / 2) ^ 2 :=
          (le_div_iff₀' (show 0 < (δ / 2) ^ 2 by positivity)).mpr hreal
      _ = (2 / δ) ^ 2 * variance id (betaMeasure (α m) (β m)) := by field_simp [hδ_pos.ne']
      _ ≤ (2 / δ) ^ 2 * (variance id (betaMeasure (α m) (β m)) + (α m / (α m + β m) - p) ^ 2) :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) (by positivity)
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun m ↦ ?_) hbeta_prob
  let idx : Fin (n m) := ⟨k m - 1, by have := hk₁ m; have := hk₂ m; omega⟩
  have hlaw_idx := hasLaw_orderStatistic_iid_map_betaMeasure_quantile
    ((hX_indep m).precomp Fin.val_injective) (fun i : Fin (n m) ↦ hX_law m i) idx
  have hseq_eq : (fun ω ↦ seqOrderStatistic (fun j ↦ X m j ω) (n m) (k m)) =
      fun ω ↦ TauCeti.orderStatistic idx fun i : Fin (n m) ↦ X m i ω :=
    funext fun ω ↦ seqOrderStatistic_of_mem (fun j ↦ X m j ω) ⟨hk₁ m, hk₂ m⟩
  have hparam_a : ((idx : ℝ) + 1) = α m := by
    dsimp [idx, α]; exact_mod_cast Nat.sub_add_cancel (hk₁ m)
  have hparam_b : ((n m : ℝ) - idx) = β m := by
    dsimp [idx, β]
    have h1 : ((n m - k m + 1 : ℕ) : ℝ) = (n m : ℝ) - (k m : ℝ) + 1 := by
      rw [Nat.cast_add, Nat.cast_sub (hk₂ m), Nat.cast_one]
    have h2 : ((k m - 1 : ℕ) : ℝ) + 1 = (k m : ℝ) := by exact_mod_cast Nat.sub_add_cancel (hk₁ m)
    linarith
  have hset_meas : MeasurableSet {x : ℝ | ε < |x - μ.quantile p|} :=
    measurableSet_lt measurable_const (measurable_id.sub measurable_const).norm
  have hseq_aem : AEMeasurable (fun ω ↦ seqOrderStatistic (fun j ↦ X m j ω) (n m) (k m)) (P m) := by
    rw [hseq_eq]
    exact (TauCeti.measurable_orderStatistic idx).comp_aemeasurable
      (((hX_indep m).precomp Fin.val_injective).hasLaw_pi
        fun i : Fin (n m) ↦ hX_law m i).aemeasurable
  have hmap_real : (P m).real {ω | ε < |seqOrderStatistic (fun j ↦ X m j ω) (n m) (k m) -
      μ.quantile p|} =
      ((betaMeasure (α m) (β m)).map μ.quantile).real {x : ℝ | ε < |x - μ.quantile p|} := by
    have h1 : (P m).real {ω | ε < |seqOrderStatistic (fun j ↦ X m j ω) (n m) (k m) -
        μ.quantile p|} =
        ((P m).map (fun ω ↦ seqOrderStatistic (fun j ↦ X m j ω) (n m) (k m))).real
          {x : ℝ | ε < |x - μ.quantile p|} := by
      simp only [Measure.real, Measure.map_apply_of_aemeasurable hseq_aem hset_meas]; rfl
    rw [h1, hseq_eq, hlaw_idx.map_eq, hparam_a, hparam_b]
  rw [hmap_real, map_measureReal_apply μ.measurable_quantile hset_meas]
  refine measureReal_mono (fun u hu ↦ ?_) (measure_ne_top _ _)
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, ← Real.dist_eq] at hu ⊢
  by_contra! hlt
  exact not_lt_of_ge (hδ hlt).le hu


end PaperLib.ProbabilityTheory
