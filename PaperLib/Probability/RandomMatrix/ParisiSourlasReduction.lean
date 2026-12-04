/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.Superalgebra.Supermatrix.GrassmannFourier
public import PaperLib.Probability.RandomMatrix.Superspace

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Prod
import PaperLib.Probability.RandomMatrix.ParisiSourlasInvariance
import PaperLib.Probability.RandomMatrix.ParisiSourlasSplitting

/-!
# Parisi--Sourlas--Constantinescu Dimensional Reduction for Dyson Wishart Supermatrices

Complete unconditional proof of the elementary one-step Parisi--Sourlas--Constantinescu dimensional
reduction theorem (`PaperLib.ProbabilityTheory.parisi_sourlas_wishart_step_reduction`) across all
three Dyson symmetry classes $\beta \in \{1, 2, 4\}$.

## Main results

* `PaperLib.ProbabilityTheory.parisi_sourlas_wishart_step_reduction`: for any holomorphic Berezin
  superfunction $F$ on $(\gamma_2 c \mid \gamma_1 d)$ supermatrices whose Wishart pullbacks are
  Schwartz superfunctions, integrating $F(\widehat{B}_\psi)$ over
  $(a + \gamma_1(\beta), b + \gamma_2(\beta))$ rectangular Dyson supermatrices reduces to $(a, b)$
  rectangular Dyson supermatrices with prefactor
  $(-\gamma_1 \pi)^{\gamma_2 c} (\gamma_2 \pi)^{\gamma_1 d}$.

## References

* G. Parisi and N. Sourlas, *Random Magnetic Fields, Supersymmetry, and Negative Dimensions*,
  Phys. Rev. Lett. **43** (1979), 744--745, doi:10.1103/physrevlett.43.744.
* F. Constantinescu, *The supersymmetric transfer matrix for linear chains with nondiagonal
  disorder*, J. Stat. Phys. **50** (1988), 1167--1177, doi:10.1007/bf01019159.
* M. Kieburg, H. Kohler, and T. Guhr, *Integration of Grassmann variables over invariant functions
  on flat superspaces*, J. Math. Phys. **50** (2009), 013528, doi:10.1063/1.3049630.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Superalgebra PaperLib.Superalgebra
open scoped BigOperators ContDiff ExteriorAlgebra Matrix Topology

namespace PaperLib.ProbabilityTheory

/-! ### Section 1: Analytic Helpers for the Super-Gaussian Homotopy -/

private lemma isAddHaarMeasure_fin3 (m n k : ℕ) :
    (volume : Measure (Fin m → Fin n → Fin k → ℝ)).IsAddHaarMeasure := by
  have h1 : (volume : Measure (Fin n → Fin k → ℝ)).IsAddHaarMeasure :=
    Measure.pi.isAddHaarMeasure (fun _ : Fin n ↦ (volume : Measure (Fin k → ℝ)))
  exact @Measure.pi.isAddHaarMeasure (Fin m) (fun _ ↦ Fin n → Fin k → ℝ) _ _ _ _ _ _
    (fun _ ↦ h1) _

private lemma isAddHaarMeasure_dysonRect (β : DysonIndex) (a b c d : ℕ) :
    (volume : Measure (DysonRectBosonCoord β a b c d)).IsAddHaarMeasure :=
  @Measure.prod.instIsAddHaarMeasure _ _ _ _ _ _ _ _ _ _
    (isAddHaarMeasure_fin3 a c β) (isAddHaarMeasure_fin3 b d β.dual) _ _ _

private lemma sigmaFinite_dysonRect (β : DysonIndex) (a b c d : ℕ) :
    SigmaFinite (volume : Measure (DysonRectBosonCoord β a b c d)) :=
  Measure.prod.instSigmaFinite

private lemma isAddHaarMeasure_prod_of_sigmaFinite {A B : Type*}
    [AddGroup A] [TopologicalSpace A] [MeasureSpace A] [BorelSpace A] [ContinuousAdd A]
    [AddGroup B] [TopologicalSpace B] [MeasureSpace B] [BorelSpace B] [ContinuousAdd B]
    [SigmaFinite (volume : Measure B)]
    [hA : (volume : Measure A).IsAddHaarMeasure]
    [hB : (volume : Measure B).IsAddHaarMeasure] :
    (volume : Measure (A × B)).IsAddHaarMeasure :=
  Measure.prod.instIsAddHaarMeasure volume volume

private lemma integral_prod_of_sigmaFinite {A B F : Type*}
    [MeasureSpace A] [MeasureSpace B]
    [SigmaFinite (volume : Measure A)] [SigmaFinite (volume : Measure B)]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : A × B → F) (hf : Integrable f volume) :
    ∫ z : A × B, f z = ∫ x : A, ∫ y : B, f (x, y) :=
  MeasureTheory.integral_prod f hf

private lemma integral_comp_smul_of_isAddHaar {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {μ : Measure E} (hμ : μ.IsAddHaarMeasure) (f : E → F) (R : ℝ) (hR : 0 ≤ R) :
    ∫ x, f (R • x) ∂μ = (R ^ Module.finrank ℝ E)⁻¹ • ∫ x, f x ∂μ :=
  @MeasureTheory.Measure.integral_comp_smul_of_nonneg E _ _ _ _ _ μ hμ F _ _ f R hR

private lemma isAddHaarMeasure_dysonRectProdStep (β : DysonIndex) (a b c d : ℕ) :
    (volume : Measure (DysonRectBosonCoord β a b c d ×
      DysonStepBosonCoord β c d)).IsAddHaarMeasure :=
  @isAddHaarMeasure_prod_of_sigmaFinite _ _ _ _ _ _ _ _ _ _ _ _
    (sigmaFinite_dysonRect β β.gamma1 β.gamma2 c d)
    (isAddHaarMeasure_dysonRect β a b c d)
    (isAddHaarMeasure_dysonRect β β.gamma1 β.gamma2 c d)

private lemma schwartz_integrable_of_isAddHaar {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {μ : Measure E} (hμ : μ.IsAddHaarMeasure)
    (f : SchwartzMap E F) : Integrable f μ :=
  SchwartzMap.integrable (μ := μ)
    (hμ := @Measure.IsAddHaarMeasure.instHasTemperateGrowth E _ _ _ _ _ μ hμ) f

private lemma integrable_berezinIntegral_eval_of_isAddHaar {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} (hμ : μ.IsAddHaarMeasure) {K : ℕ} (F : SchwartzSuperfunction E K) :
    Integrable (fun x ↦ berezinIntegral K (F.eval x)) μ := by
  have heq : (fun x ↦ berezinIntegral K (F.eval x)) =
      fun x ↦ ∑ S : Finset (Fin (2 * K)),
        F.coeff S x * berezinIntegral K ((grassmannBasis K).ExteriorAlgebra S) := by
    funext x
    simp only [SchwartzSuperfunction.eval_def, map_sum, map_smul, smul_eq_mul]
  rw [heq]
  exact integrable_finsetSum _ fun S _ ↦
    (schwartz_integrable_of_isAddHaar hμ (F.coeff S)).mul_const _

private def schwartzSuperMapLinear {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K K' : ℕ} (F : SchwartzSuperfunction E K)
    (L : ComplexGrassmannAlgebra K →ₗ[ℂ] ComplexGrassmannAlgebra K') :
    SchwartzSuperfunction E K' where
  coeff S := ∑ T : Finset (Fin (2 * K)),
    ((grassmannBasis K').ExteriorAlgebra.repr (L ((grassmannBasis K).ExteriorAlgebra T)) S) •
      F.coeff T

private lemma schwartzSuperMapLinear_eval {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K K' : ℕ} (F : SchwartzSuperfunction E K)
    (L : ComplexGrassmannAlgebra K →ₗ[ℂ] ComplexGrassmannAlgebra K') (x : E) :
    (schwartzSuperMapLinear F L).eval x = L (F.eval x) := by
  rw [SchwartzSuperfunction.eval_def, SchwartzSuperfunction.eval_def, map_sum]
  simp only [schwartzSuperMapLinear, sum_apply, smul_apply, smul_eq_mul, Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  rw [map_smul]
  conv_rhs => rw [← (grassmannBasis K').ExteriorAlgebra.sum_repr
    (L ((grassmannBasis K).ExteriorAlgebra T))]
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [smul_smul, mul_comm]

private lemma berezinIntegral_mul_repr {K : ℕ} (w₁ w₂ : ComplexGrassmannAlgebra K) :
    berezinIntegral K (w₁ * w₂) =
      ∑ T : Finset (Fin (2 * K)),
        ((grassmannBasis K).ExteriorAlgebra.repr w₂ T) *
          berezinIntegral K (w₁ * (grassmannBasis K).ExteriorAlgebra T) := by
  conv_lhs => rw [← (grassmannBasis K).ExteriorAlgebra.sum_repr w₂]
  simp only [Finset.mul_sum, mul_smul_comm, map_sum, map_smul, smul_eq_mul]

private lemma continuous_dysonStepQBody (β : DysonIndex) (c d : ℕ) :
    Continuous (dysonStepQBody β c d) := by
  have heq : dysonStepQBody β c d = fun u ↦
      (β.gamma1 : ℝ)⁻¹ * (∑ m : Fin β.gamma1, ∑ n : Fin c, ∑ l : Fin β,
        (stepCoordXReal β c d m n l u) ^ 2) +
      (β.gamma2 : ℝ)⁻¹ * (∑ m : Fin β.gamma2, ∑ n : Fin d, ∑ l : Fin β.dual,
        (stepCoordYReal β c d m n l u) ^ 2) := by
    funext u; simp [dysonStepQBody_def]
  rw [heq]
  refine (continuous_const.mul (continuous_finsetSum _ fun m _ ↦
    continuous_finsetSum _ fun n _ ↦ continuous_finsetSum _ fun l _ ↦
      (stepCoordXReal β c d m n l).continuous.pow 2)).add
    (continuous_const.mul (continuous_finsetSum _ fun m _ ↦
      continuous_finsetSum _ fun n _ ↦ continuous_finsetSum _ fun l _ ↦
        (stepCoordYReal β c d m n l).continuous.pow 2))

private lemma hasTemperateGrowth_dysonStepQBody (β : DysonIndex) (c d : ℕ) :
    (fun u : DysonStepBosonCoord β c d ↦
      (dysonStepQBody β c d u : ℂ)).HasTemperateGrowth := by
  have hreal : (dysonStepQBody β c d).HasTemperateGrowth := by
    have heq : dysonStepQBody β c d = fun u ↦
        (β.gamma1 : ℝ)⁻¹ * (∑ m : Fin β.gamma1, ∑ n : Fin c, ∑ l : Fin β,
          (stepCoordXReal β c d m n l u) ^ 2) +
        (β.gamma2 : ℝ)⁻¹ * (∑ m : Fin β.gamma2, ∑ n : Fin d, ∑ l : Fin β.dual,
          (stepCoordYReal β c d m n l u) ^ 2) := by
      funext u; simp [dysonStepQBody_def]
    rw [heq]
    refine ((Function.HasTemperateGrowth.const _).mul ?_).add
      ((Function.HasTemperateGrowth.const _).mul ?_)
    · exact Function.HasTemperateGrowth.sum fun m _ ↦
        Function.HasTemperateGrowth.sum fun n _ ↦
          Function.HasTemperateGrowth.sum fun l _ ↦
            ((stepCoordXReal β c d m n l).hasTemperateGrowth).pow 2
    · exact Function.HasTemperateGrowth.sum fun m _ ↦
        Function.HasTemperateGrowth.sum fun n _ ↦
          Function.HasTemperateGrowth.sum fun l _ ↦
            ((stepCoordYReal β c d m n l).hasTemperateGrowth).pow 2
  exact Complex.ofRealCLM.hasTemperateGrowth.comp hreal

private lemma norm_berezinIntegral_mul_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : ℕ} (H : SchwartzSuperfunction E K) (u : E) (w : ComplexGrassmannAlgebra K) :
    ‖berezinIntegral K (H.eval u * w)‖ ≤
      ∑ S : Finset (Fin (2 * K)),
        ‖berezinIntegral K ((grassmannBasis K).ExteriorAlgebra S * w)‖ * ‖H.coeff S u‖ := by
  rw [SchwartzSuperfunction.eval_def, Finset.sum_mul, map_sum]
  calc ‖∑ S : Finset (Fin (2 * K)),
          berezinIntegral K (H.coeff S u • (grassmannBasis K).ExteriorAlgebra S * w)‖
      ≤ ∑ S : Finset (Fin (2 * K)),
          ‖berezinIntegral K (H.coeff S u • (grassmannBasis K).ExteriorAlgebra S * w)‖ :=
        norm_sum_le _ _
    _ = ∑ S : Finset (Fin (2 * K)),
          ‖berezinIntegral K ((grassmannBasis K).ExteriorAlgebra S * w)‖ *
            ‖H.coeff S u‖ := by
        refine Finset.sum_congr rfl fun S _ ↦ ?_
        rw [smul_mul_assoc, map_smul, smul_eq_mul, norm_mul, mul_comm]

private lemma berezinIntegral_mul_expNeg_mul_neg_QQuad (β : DysonIndex) (K₀ c d : ℕ)
    (w : ComplexGrassmannAlgebra (K₀ + dysonStepGrassmannRank β c d))
    (s : ℝ) (u : DysonStepBosonCoord β c d) :
    let K₁ := dysonStepGrassmannRank β c d
    let K := K₀ + K₁
    berezinIntegral K (w * (dysonStepExpNeg β K₀ c d s u * (-dysonStepQQuad β K₀ c d u))) =
      (Real.exp (-s * dysonStepQBody β c d u) : ℂ) *
        ((-(dysonStepQBody β c d u : ℂ)) *
            ∑ k ∈ Finset.range (K₁ + 1), (((-s : ℂ) ^ k) / (k.factorial : ℂ)) *
              berezinIntegral K (w * dysonStepQSoul β K₀ c d ^ k) +
          ∑ k ∈ Finset.range (K₁ + 1), (((-s : ℂ) ^ k) / (k.factorial : ℂ)) *
            berezinIntegral K
              (w * (dysonStepQSoul β K₀ c d ^ k * (-dysonStepQSoul β K₀ c d)))) := by
  dsimp only
  rw [dysonStepExpNeg_def, dysonStepQQuad_def]
  rw [neg_add, mul_add, smul_mul_assoc, smul_mul_assoc, mul_add, map_add,
    mul_smul_comm, mul_smul_comm, map_smul, map_smul, smul_eq_mul, smul_eq_mul, ← mul_add]
  congr 1; congr 1
  · rw [Algebra.algebraMap_eq_smul_one, mul_neg, mul_smul_comm, mul_one, mul_neg, map_neg,
      mul_smul_comm, map_smul, smul_eq_mul, ← neg_mul]
    congr 1
    rw [Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_smul_comm, map_smul, smul_eq_mul]
  · rw [Finset.sum_mul, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [smul_mul_assoc, mul_smul_comm, map_smul, smul_eq_mul]

/-! ### Section 2: Fixed-Slice Homotopy and Asymptotic Localization -/

private lemma parisiSourlas_homotopy_const (β : DysonIndex) (K₀ c d : ℕ)
    (H : SchwartzSuperfunction (DysonStepBosonCoord β c d)
      (K₀ + dysonStepGrassmannRank β c d))
    (hDH : ∀ u, (parisiSourlasOp β K₀ c d).apply H.eval u = 0)
    (t : ℝ) (ht : 0 < t) :
    ∫ u : DysonStepBosonCoord β c d,
        berezinIntegral (K₀ + dysonStepGrassmannRank β c d)
          (H.eval u * dysonStepExpNeg β K₀ c d t u) =
      ∫ u : DysonStepBosonCoord β c d,
        berezinIntegral (K₀ + dysonStepGrassmannRank β c d) (H.eval u) := by
  let K₁ := dysonStepGrassmannRank β c d
  let K := K₀ + K₁
  let D := parisiSourlasOp β K₀ c d
  have hHaar : (volume : Measure (DysonStepBosonCoord β c d)).IsAddHaarMeasure :=
    isAddHaarMeasure_dysonRect β β.gamma1 β.gamma2 c d
  let f : ℝ → DysonStepBosonCoord β c d → ℂ := fun s u ↦
    berezinIntegral K (H.eval u * dysonStepExpNeg β K₀ c d s u)
  let f' : ℝ → DysonStepBosonCoord β c d → ℂ := fun s u ↦
    berezinIntegral K
      (H.eval u * (dysonStepExpNeg β K₀ c d s u * (-dysonStepQQuad β K₀ c d u)))
  let I : ℝ → ℂ := fun s ↦ ∫ u : DysonStepBosonCoord β c d, f s u
  have hQ_int : ∀ S : Finset (Fin (2 * K)),
      Integrable (fun u : DysonStepBosonCoord β c d ↦
        |dysonStepQBody β c d u| * ‖H.coeff S u‖) := fun S ↦ by
    have hsm : Integrable (fun u : DysonStepBosonCoord β c d ↦
        ‖(SchwartzMap.smulLeftCLM ℂ (fun y ↦ (dysonStepQBody β c d y : ℂ))
          (H.coeff S)) u‖) :=
      (schwartz_integrable_of_isAddHaar hHaar
        (SchwartzMap.smulLeftCLM ℂ (fun y ↦ (dysonStepQBody β c d y : ℂ))
          (H.coeff S))).norm
    refine hsm.congr (Filter.Eventually.of_forall fun u ↦ ?_)
    dsimp only
    rw [SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_dysonStepQBody β c d),
      smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hf_meas : ∀ s : ℝ, AEStronglyMeasurable (f s) volume := fun s ↦ by
    have hrew : f s = fun u ↦ (Real.exp (-s * dysonStepQBody β c d u) : ℂ) *
        ∑ k ∈ Finset.range (K₁ + 1), (((-s : ℂ) ^ k) / (k.factorial : ℂ)) *
          ∑ S : Finset (Fin (2 * K)), H.coeff S u *
            berezinIntegral K
              ((grassmannBasis K).ExteriorAlgebra S * dysonStepQSoul β K₀ c d ^ k) := by
      funext u
      dsimp only [f]
      rw [dysonStepExpNeg_def]
      rw [mul_smul_comm, map_smul, smul_eq_mul, Finset.mul_sum, map_sum]
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [mul_smul_comm, map_smul, smul_eq_mul, SchwartzSuperfunction.eval_def,
        Finset.sum_mul, map_sum]
      congr 1
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      rw [smul_mul_assoc, map_smul, smul_eq_mul]
    rw [hrew]
    refine Continuous.aestronglyMeasurable ?_
    refine (Complex.continuous_ofReal.comp
        (Real.continuous_exp.comp
          (continuous_const.mul (continuous_dysonStepQBody β c d)))).mul ?_
    refine continuous_finsetSum _ fun k _ ↦ continuous_const.mul ?_
    exact continuous_finsetSum _ fun S _ ↦ (H.coeff S).continuous.mul continuous_const
  have hf'_meas : ∀ s : ℝ, AEStronglyMeasurable (f' s) volume := fun s ↦ by
    have hrew : f' s = fun u ↦
        (Real.exp (-s * dysonStepQBody β c d u) : ℂ) *
          ((-(dysonStepQBody β c d u : ℂ)) *
              ∑ k ∈ Finset.range (K₁ + 1), (((-s : ℂ) ^ k) / (k.factorial : ℂ)) *
                ∑ S : Finset (Fin (2 * K)), H.coeff S u *
                  berezinIntegral K
                    ((grassmannBasis K).ExteriorAlgebra S * dysonStepQSoul β K₀ c d ^ k) +
            ∑ k ∈ Finset.range (K₁ + 1), (((-s : ℂ) ^ k) / (k.factorial : ℂ)) *
              ∑ S : Finset (Fin (2 * K)), H.coeff S u *
                berezinIntegral K
                  ((grassmannBasis K).ExteriorAlgebra S *
                    (dysonStepQSoul β K₀ c d ^ k * (-dysonStepQSoul β K₀ c d)))) := by
      funext u
      dsimp only [f']
      rw [berezinIntegral_mul_expNeg_mul_neg_QQuad]
      congr 1; congr 1
      · congr 1
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        congr 1
        simp only [SchwartzSuperfunction.eval_def, Finset.sum_mul, smul_mul_assoc, map_sum,
          map_smul, smul_eq_mul]
        rfl
      · refine Finset.sum_congr rfl fun k _ ↦ ?_
        congr 1
        simp only [SchwartzSuperfunction.eval_def, Finset.sum_mul, smul_mul_assoc, map_sum,
          map_smul, smul_eq_mul]
        rfl
    rw [hrew]
    have hqb := continuous_dysonStepQBody β c d
    refine Continuous.aestronglyMeasurable ?_
    refine (Complex.continuous_ofReal.comp
        (Real.continuous_exp.comp (continuous_const.mul hqb))).mul ?_
    refine ((Complex.continuous_ofReal.comp hqb).neg.mul
        (continuous_finsetSum _ fun k _ ↦ continuous_const.mul
          (continuous_finsetSum _ fun S _ ↦ (H.coeff S).continuous.mul continuous_const))).add
      (continuous_finsetSum _ fun k _ ↦ continuous_const.mul
        (continuous_finsetSum _ fun S _ ↦ (H.coeff S).continuous.mul continuous_const))
  have hderiv : ∀ s : ℝ, 0 < s → HasDerivAt I 0 s := fun s hs ↦ by
    let R := 2 * s
    have hs_mem : Set.Ioo (s / 2) (2 * s) ∈ 𝓝 s :=
      Ioo_mem_nhds (by linarith) (by linarith)
    let C₁ : Finset (Fin (2 * K)) → ℝ := fun S ↦
      ∑ k ∈ Finset.range (K₁ + 1), (R ^ k / (k.factorial : ℝ)) *
        ‖berezinIntegral K
          ((grassmannBasis K).ExteriorAlgebra S * dysonStepQSoul β K₀ c d ^ k)‖
    let C₂ : Finset (Fin (2 * K)) → ℝ := fun S ↦
      ∑ k ∈ Finset.range (K₁ + 1), (R ^ k / (k.factorial : ℝ)) *
        ‖berezinIntegral K ((grassmannBasis K).ExteriorAlgebra S *
          (dysonStepQSoul β K₀ c d ^ k * (-dysonStepQSoul β K₀ c d)))‖
    let bound : DysonStepBosonCoord β c d → ℝ := fun u ↦
      (∑ S : Finset (Fin (2 * K)), C₁ S * (|dysonStepQBody β c d u| * ‖H.coeff S u‖)) +
        ∑ S : Finset (Fin (2 * K)), C₂ S * ‖H.coeff S u‖
    have hbound_int : Integrable bound volume :=
      (integrable_finsetSum _ fun S _ ↦ (hQ_int S).const_mul (C₁ S)).add
        (integrable_finsetSum _ fun S _ ↦
          (schwartz_integrable_of_isAddHaar hHaar (H.coeff S)).norm.const_mul (C₂ S))
    have hF_int : Integrable (f s) volume := by
      have heq : f s = fun u ↦
          berezinIntegral K ((schwartzSuperMulExpNeg β K₀ c d s H).eval u) :=
        funext fun u ↦ by rw [schwartzSuperMulExpNeg_eval β K₀ c d hs.le]
      rw [heq]
      exact integrable_berezinIntegral_eval_of_isAddHaar hHaar
        (schwartzSuperMulExpNeg β K₀ c d s H)
    have hpt_deriv : ∀ u : DysonStepBosonCoord β c d, ∀ r : ℝ,
        HasDerivAt (fun x ↦ f x u) (f' r u) r := fun u r ↦ by
      have hrew : (fun x ↦ f x u) = fun x ↦ ∑ T : Finset (Fin (2 * K)),
          ((grassmannBasis K).ExteriorAlgebra.repr (dysonStepExpNeg β K₀ c d x u) T) *
            berezinIntegral K (H.eval u * (grassmannBasis K).ExteriorAlgebra T) :=
        funext fun x ↦ berezinIntegral_mul_repr (H.eval u) (dysonStepExpNeg β K₀ c d x u)
      rw [hrew, show f' r u = ∑ T : Finset (Fin (2 * K)),
          ((grassmannBasis K).ExteriorAlgebra.repr
              (dysonStepExpNeg β K₀ c d r u * (-dysonStepQQuad β K₀ c d u)) T) *
            berezinIntegral K (H.eval u * (grassmannBasis K).ExteriorAlgebra T) from
        berezinIntegral_mul_repr (H.eval u) _]
      exact HasDerivAt.fun_sum fun T _ ↦
        (hasDerivAt_dysonStepExpNeg_repr β K₀ c d u r T).mul_const _
    have hpt_bound : ∀ u : DysonStepBosonCoord β c d, ∀ r ∈ Set.Ioo (s / 2) (2 * s),
        ‖f' r u‖ ≤ bound u := fun u r hr ↦ by
      have hr0 : 0 ≤ r := by linarith [hr.1]
      have hrR : |r| ≤ R := by rw [abs_of_nonneg hr0]; linarith [hr.2]
      have hexp1 : ‖(Real.exp (-r * dysonStepQBody β c d u) : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith)
          (dysonStepQBody_nonneg β c d u))
      have hcoeff : ∀ k : ℕ,
          ‖((-r : ℂ) ^ k) / (k.factorial : ℂ)‖ ≤ R ^ k / (k.factorial : ℝ) := by
        intro k
        rw [norm_div, norm_pow, norm_neg, Complex.norm_real, Real.norm_eq_abs,
          Complex.norm_natCast]
        exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hrR k)
          (Nat.cast_nonneg _)
      have hsplit : f' r u =
          (Real.exp (-r * dysonStepQBody β c d u) : ℂ) *
            ((-(dysonStepQBody β c d u : ℂ)) *
              (∑ S : Finset (Fin (2 * K)), ∑ k ∈ Finset.range (K₁ + 1),
                (((-r : ℂ) ^ k) / (k.factorial : ℂ)) * H.coeff S u *
                  berezinIntegral K
                    ((grassmannBasis K).ExteriorAlgebra S * dysonStepQSoul β K₀ c d ^ k)) +
              (∑ S : Finset (Fin (2 * K)), ∑ k ∈ Finset.range (K₁ + 1),
                (((-r : ℂ) ^ k) / (k.factorial : ℂ)) * H.coeff S u *
                  berezinIntegral K
                    ((grassmannBasis K).ExteriorAlgebra S *
                      (dysonStepQSoul β K₀ c d ^ k * (-dysonStepQSoul β K₀ c d))))) := by
        dsimp only [f']
        rw [berezinIntegral_mul_expNeg_mul_neg_QQuad]
        congr 1; congr 1
        · congr 1
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          simp only [SchwartzSuperfunction.eval_def, Finset.sum_mul, Finset.mul_sum,
            smul_mul_assoc, map_sum, map_smul, smul_eq_mul]
          refine Finset.sum_congr rfl fun S _ ↦ by ring
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          simp only [SchwartzSuperfunction.eval_def, Finset.sum_mul, Finset.mul_sum,
            smul_mul_assoc, map_sum, map_smul, smul_eq_mul]
          refine Finset.sum_congr rfl fun S _ ↦ by ring
      rw [hsplit]
      have h1 : ‖(-(dysonStepQBody β c d u : ℂ)) *
            (∑ S : Finset (Fin (2 * K)), ∑ k ∈ Finset.range (K₁ + 1),
              (((-r : ℂ) ^ k) / (k.factorial : ℂ)) * H.coeff S u *
                berezinIntegral K
                  ((grassmannBasis K).ExteriorAlgebra S * dysonStepQSoul β K₀ c d ^ k))‖ ≤
          ∑ S : Finset (Fin (2 * K)),
            C₁ S * (|dysonStepQBody β c d u| * ‖H.coeff S u‖) := by
        rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
        calc |dysonStepQBody β c d u| * ‖∑ S, ∑ k ∈ Finset.range (K₁ + 1), _‖
            ≤ |dysonStepQBody β c d u| * ∑ S, ∑ k ∈ Finset.range (K₁ + 1),
                ‖(((-r : ℂ) ^ k) / (k.factorial : ℂ)) * H.coeff S u *
                  berezinIntegral K
                    ((grassmannBasis K).ExteriorAlgebra S * dysonStepQSoul β K₀ c d ^ k)‖ :=
              mul_le_mul_of_nonneg_left
                ((norm_sum_le _ _).trans (Finset.sum_le_sum fun S _ ↦ norm_sum_le _ _))
                (abs_nonneg _)
          _ ≤ ∑ S, C₁ S * (|dysonStepQBody β c d u| * ‖H.coeff S u‖) := by
              rw [Finset.mul_sum]
              refine Finset.sum_le_sum fun S _ ↦ ?_
              dsimp only [C₁]
              rw [Finset.sum_mul, Finset.mul_sum]
              refine Finset.sum_le_sum fun k _ ↦ ?_
              rw [norm_mul, norm_mul]
              have hle := hcoeff k
              have hnn : 0 ≤ ‖H.coeff S u‖ * ‖berezinIntegral K
                  ((grassmannBasis K).ExteriorAlgebra S * dysonStepQSoul β K₀ c d ^ k)‖ :=
                mul_nonneg (norm_nonneg _) (norm_nonneg _)
              have hle2 := mul_le_mul_of_nonneg_right hle hnn
              have hle3 := mul_le_mul_of_nonneg_left hle2 (abs_nonneg (dysonStepQBody β c d u))
              linarith
      have h2 : ‖∑ S : Finset (Fin (2 * K)), ∑ k ∈ Finset.range (K₁ + 1),
              (((-r : ℂ) ^ k) / (k.factorial : ℂ)) * H.coeff S u *
                berezinIntegral K
                  ((grassmannBasis K).ExteriorAlgebra S *
                    (dysonStepQSoul β K₀ c d ^ k * (-dysonStepQSoul β K₀ c d)))‖ ≤
          ∑ S : Finset (Fin (2 * K)), C₂ S * ‖H.coeff S u‖ := by
        calc ‖∑ S, ∑ k ∈ Finset.range (K₁ + 1), _‖
            ≤ ∑ S, ∑ k ∈ Finset.range (K₁ + 1),
                ‖(((-r : ℂ) ^ k) / (k.factorial : ℂ)) * H.coeff S u *
                  berezinIntegral K
                    ((grassmannBasis K).ExteriorAlgebra S *
                      (dysonStepQSoul β K₀ c d ^ k * (-dysonStepQSoul β K₀ c d)))‖ :=
              (norm_sum_le _ _).trans (Finset.sum_le_sum fun S _ ↦ norm_sum_le _ _)
          _ ≤ ∑ S, C₂ S * ‖H.coeff S u‖ := by
              refine Finset.sum_le_sum fun S _ ↦ ?_
              dsimp only [C₂]
              rw [Finset.sum_mul]
              refine Finset.sum_le_sum fun k _ ↦ ?_
              rw [norm_mul, norm_mul]
              have hle := hcoeff k
              have hnn : 0 ≤ ‖H.coeff S u‖ * ‖berezinIntegral K
                  ((grassmannBasis K).ExteriorAlgebra S *
                    (dysonStepQSoul β K₀ c d ^ k * (-dysonStepQSoul β K₀ c d)))‖ :=
                mul_nonneg (norm_nonneg _) (norm_nonneg _)
              have hle2 := mul_le_mul_of_nonneg_right hle hnn
              linarith
      rw [norm_mul]
      calc ‖(Real.exp (-r * dysonStepQBody β c d u) : ℂ)‖ * ‖_ + _‖
          ≤ 1 * (bound u) :=
            mul_le_mul hexp1 ((norm_add_le _ _).trans (add_le_add h1 h2))
              (norm_nonneg _) zero_le_one
        _ = bound u := one_mul _
    have hhd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs_mem
      (Filter.Eventually.of_forall hf_meas) hF_int (hf'_meas s)
      (Filter.Eventually.of_forall hpt_bound) hbound_int
      (Filter.Eventually.of_forall fun u r _ ↦ hpt_deriv u r)).2
    have hzero : ∫ u : DysonStepBosonCoord β c d, f' s u = 0 := by
      let Hinv : SchwartzSuperfunction (DysonStepBosonCoord β c d) K :=
        schwartzSuperMapLinear H (CliffordAlgebra.involute (Q := 0)).toLinearMap
      let G := schwartzSuperMulPsi β K₀ c d (schwartzSuperMulExpNeg β K₀ c d s Hinv)
      have hDG : ∀ u, D.apply G.eval u =
          H.eval u * (dysonStepExpNeg β K₀ c d s u * (-dysonStepQQuad β K₀ c d u)) := by
        intro u
        have hGeval : G.eval = fun y ↦
            (Hinv.eval y * dysonStepExpNeg β K₀ c d s y) *
              parisiSourlasPsi β K₀ c d y :=
          funext fun y ↦ by
            rw [schwartzSuperMulPsi_eval, schwartzSuperMulExpNeg_eval β K₀ c d hs.le]
        rw [hGeval, D.apply_mul
          (grassmannDiffAt_mul (grassmannDiffAt_schwartz Hinv u)
            (grassmannDiffAt_dysonStepExpNeg β K₀ c d s u))
          (grassmannDiffAt_parisiSourlasPsi β K₀ c d u)]
        have hDA : D.apply (fun y ↦ Hinv.eval y * dysonStepExpNeg β K₀ c d s y) u = 0 := by
          rw [D.apply_mul (grassmannDiffAt_schwartz Hinv u)
            (grassmannDiffAt_dysonStepExpNeg β K₀ c d s u)]
          have hDiH : D.apply Hinv.eval u = 0 := by
            have heq : Hinv.eval = fun y ↦ CliffordAlgebra.involute (Q := 0) (H.eval y) :=
              funext fun y ↦ schwartzSuperMapLinear_eval H _ y
            rw [heq, D.apply_involute (grassmannDiffAt_schwartz H u), hDH u, map_zero, neg_zero]
          rw [hDiH, zero_mul, zero_add, parisiSourlasOp_apply_expNeg β K₀ c d s u, mul_zero]
        have hinvA : CliffordAlgebra.involute (Q := 0)
            (Hinv.eval u * dysonStepExpNeg β K₀ c d s u) =
            H.eval u * dysonStepExpNeg β K₀ c d s u := by
          rw [map_mul, schwartzSuperMapLinear_eval, AlgHom.toLinearMap_apply,
            CliffordAlgebra.involute_involute,
            CliffordAlgebra.involute_eq_of_mem_even
              (mem_evenOdd_of_mem_grading (dysonStepExpNeg_mem_zero β K₀ c d s u))]
        rw [hDA, zero_mul, zero_add, hinvA, parisiSourlasOp_apply_psi β K₀ c d u, mul_assoc]
      have hfeq : f' s = fun u ↦ berezinIntegral K (D.apply G.eval u) :=
        funext fun u ↦ by dsimp only [f']; rw [hDG u]
      rw [hfeq]
      exact @OddLocalizationOp.integral_berezinIntegral_apply_eq_zero _ _ _ _ _ _
        volume hHaar K D G
    rwa [hzero] at hhd
  have hconst : ∀ s > 0, I s = I 1 := fun s hs ↦ by
    have hdiff : DifferentiableOn ℝ I (Set.Ioi 0) := fun r hr ↦
      (hderiv r hr).differentiableAt.differentiableWithinAt
    have hf0 : ∀ r ∈ Set.Ioi (0 : ℝ), fderivWithin ℝ I (Set.Ioi 0) r = 0 := fun r hr ↦ by
      rw [fderivWithin_of_isOpen isOpen_Ioi hr, (hderiv r hr).hasFDerivAt.fderiv]
      simp
    exact (convex_Ioi (0 : ℝ)).is_const_of_fderivWithin_eq_zero hdiff hf0 hs (by norm_num)
  have hI1_eq_I0 : I 1 = I 0 := by
    let seq : ℕ → ℝ := fun n ↦ ((n + 1 : ℝ))⁻¹
    have hseq_pos : ∀ n : ℕ, 0 < seq n := fun n ↦ by positivity
    have hseq_le1 : ∀ n : ℕ, seq n ≤ 1 := fun n ↦ by
      dsimp only [seq]
      exact inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have hseq_tendsto : Tendsto seq atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    let C₀ : Finset (Fin (2 * K)) → ℝ := fun S ↦
      ∑ k ∈ Finset.range (K₁ + 1), (1 / (k.factorial : ℝ)) *
        ‖berezinIntegral K
          ((grassmannBasis K).ExteriorAlgebra S * dysonStepQSoul β K₀ c d ^ k)‖
    let bound0 : DysonStepBosonCoord β c d → ℝ := fun u ↦
      ∑ S : Finset (Fin (2 * K)), C₀ S * ‖H.coeff S u‖
    have hbound0_int : Integrable bound0 volume :=
      integrable_finsetSum _ fun S _ ↦
        (schwartz_integrable_of_isAddHaar hHaar (H.coeff S)).norm.const_mul (C₀ S)
    have hlim : Tendsto (fun n : ℕ ↦ I (seq n)) atTop (𝓝 (I 0)) := by
      refine tendsto_integral_of_dominated_convergence bound0
        (fun n ↦ hf_meas (seq n)) hbound0_int ?_ ?_
      · intro n
        refine Filter.Eventually.of_forall fun u ↦ ?_
        have hexp1 : ‖(Real.exp (-seq n * dysonStepQBody β c d u) : ℂ)‖ ≤ 1 := by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
          exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
            (neg_nonpos.mpr (hseq_pos n).le) (dysonStepQBody_nonneg β c d u))
        have hrew : f (seq n) u = (Real.exp (-seq n * dysonStepQBody β c d u) : ℂ) *
            ∑ S : Finset (Fin (2 * K)), ∑ k ∈ Finset.range (K₁ + 1),
              (((-seq n : ℂ) ^ k) / (k.factorial : ℂ)) * H.coeff S u *
                berezinIntegral K
                  ((grassmannBasis K).ExteriorAlgebra S * dysonStepQSoul β K₀ c d ^ k) := by
          dsimp only [f]
          rw [dysonStepExpNeg_def]
          rw [mul_smul_comm, map_smul, smul_eq_mul]
          congr 1
          rw [Finset.sum_comm]
          simp only [SchwartzSuperfunction.eval_def, Finset.mul_sum, Finset.sum_mul,
            smul_mul_assoc, mul_smul_comm, map_sum, map_smul, smul_eq_mul]
          refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun S _ ↦ by ring
        rw [hrew, norm_mul]
        calc ‖(Real.exp (-seq n * dysonStepQBody β c d u) : ℂ)‖ * ‖∑ S, ∑ k ∈ _, _‖
            ≤ 1 * ∑ S, ∑ k ∈ Finset.range (K₁ + 1),
                ‖(((-seq n : ℂ) ^ k) / (k.factorial : ℂ)) * H.coeff S u *
                  berezinIntegral K
                    ((grassmannBasis K).ExteriorAlgebra S * dysonStepQSoul β K₀ c d ^ k)‖ :=
              mul_le_mul hexp1
                ((norm_sum_le _ _).trans (Finset.sum_le_sum fun S _ ↦ norm_sum_le _ _))
                (norm_nonneg _) zero_le_one
          _ ≤ bound0 u := by
              rw [one_mul]
              refine Finset.sum_le_sum fun S _ ↦ ?_
              dsimp only [C₀]
              rw [Finset.sum_mul]
              refine Finset.sum_le_sum fun k _ ↦ ?_
              rw [norm_mul, norm_mul, norm_div, norm_pow, norm_neg, Complex.norm_real,
                Real.norm_eq_abs, abs_of_pos (hseq_pos n), Complex.norm_natCast]
              have hpow : seq n ^ k ≤ 1 := pow_le_one₀ (hseq_pos n).le (hseq_le1 n)
              have hdiv : seq n ^ k / (k.factorial : ℝ) ≤ 1 / (k.factorial : ℝ) :=
                div_le_div_of_nonneg_right hpow (Nat.cast_nonneg _)
              have hnn : 0 ≤ ‖H.coeff S u‖ * ‖berezinIntegral K
                  ((grassmannBasis K).ExteriorAlgebra S * dysonStepQSoul β K₀ c d ^ k)‖ :=
                mul_nonneg (norm_nonneg _) (norm_nonneg _)
              have hle2 := mul_le_mul_of_nonneg_right hdiv hnn
              linarith
      · refine Filter.Eventually.of_forall fun u ↦ ?_
        have hcont : Continuous (fun r : ℝ ↦ f r u) := by
          have hrew : (fun r : ℝ ↦ f r u) = fun r ↦
              (Real.exp (-r * dysonStepQBody β c d u) : ℂ) *
                ∑ k ∈ Finset.range (K₁ + 1), (((-r : ℂ) ^ k) / (k.factorial : ℂ)) *
                  berezinIntegral K (H.eval u * dysonStepQSoul β K₀ c d ^ k) := by
            funext r
            dsimp only [f]
            rw [dysonStepExpNeg_def]
            rw [mul_smul_comm, map_smul, smul_eq_mul, Finset.mul_sum, map_sum]
            congr 1
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [mul_smul_comm, map_smul, smul_eq_mul]
          rw [hrew]
          refine (Complex.continuous_ofReal.comp
              (Real.continuous_exp.comp
                (continuous_id.neg.mul continuous_const))).mul ?_
          exact continuous_finsetSum _ fun k _ ↦
            (((Complex.continuous_ofReal.neg.pow k).div_const _).mul continuous_const)
        exact (hcont.tendsto 0).comp hseq_tendsto
    have hconst_seq : (fun n : ℕ ↦ I (seq n)) = fun _ ↦ I 1 :=
      funext fun n ↦ hconst (seq n) (hseq_pos n)
    rw [hconst_seq] at hlim
    exact tendsto_nhds_unique tendsto_const_nhds hlim
  have hfinal : I t = I 0 := (hconst t ht).trans hI1_eq_I0
  simpa only [I, f, dysonStepExpNeg_zero, mul_one] using hfinal

private lemma parisiSourlas_slice_localization (β : DysonIndex) (K₀ c d : ℕ)
    (H : SchwartzSuperfunction (DysonStepBosonCoord β c d)
      (K₀ + dysonStepGrassmannRank β c d))
    (hDH : ∀ u, (parisiSourlasOp β K₀ c d).apply H.eval u = 0) :
    ∫ u : DysonStepBosonCoord β c d,
        berezinIntegral (K₀ + dysonStepGrassmannRank β c d) (H.eval u) =
      (((-(β.gamma1 : ℂ) * Real.pi) ^ (β.gamma2 * c)) *
        (((β.gamma2 : ℂ) * Real.pi) ^ (β.gamma1 * d))) *
        berezinIntegral K₀
          (ExteriorAlgebra.map (grassmannProjLeftLin K₀ (dysonStepGrassmannRank β c d))
            (H.eval 0)) := by
  let K₁ := dysonStepGrassmannRank β c d
  let K := K₀ + K₁
  let Qs := dysonStepQSoul β K₀ c d
  let LHS : ℂ := ∫ u : DysonStepBosonCoord β c d, berezinIntegral K (H.eval u)
  let seq : ℕ → ℝ := fun n ↦ (n + 1 : ℝ)
  have hseq_pos : ∀ n : ℕ, 0 < seq n := fun n ↦ by positivity
  have hseq_ge1 : ∀ n : ℕ, 1 ≤ seq n := fun n ↦ by
    dsimp only [seq]; linarith [Nat.cast_nonneg (α := ℝ) n]
  let g : ℕ → DysonStepBosonCoord β c d → ℂ := fun n v ↦
    (Real.exp (-dysonStepQBody β c d v) : ℂ) *
      ∑ k ∈ Finset.range (K₁ + 1),
        (((seq n : ℂ)⁻¹) ^ (K₁ - k)) * (((-1 : ℂ) ^ k) / (k.factorial : ℂ)) *
          berezinIntegral K (H.eval ((Real.sqrt (seq n))⁻¹ • v) * Qs ^ k)
  let gLim : DysonStepBosonCoord β c d → ℂ := fun v ↦
    (Real.exp (-dysonStepQBody β c d v) : ℂ) *
      ((((-1 : ℂ) ^ K₁) / (K₁.factorial : ℂ)) * berezinIntegral K (H.eval 0 * Qs ^ K₁))
  have hLHS_eq : ∀ n : ℕ, LHS = ∫ v : DysonStepBosonCoord β c d, g n v := fun n ↦ by
    dsimp only [LHS]
    rw [← parisiSourlas_homotopy_const β K₀ c d H hDH (seq n) (hseq_pos n)]
    let R : ℝ := (Real.sqrt (seq n))⁻¹
    have hR_pos : 0 < R := inv_pos.mpr (Real.sqrt_pos.mpr (hseq_pos n))
    have hR_sq : R ^ 2 = (seq n)⁻¹ := by
      dsimp only [R]; rw [inv_pow, Real.sq_sqrt (hseq_pos n).le]
    have hdim : Module.finrank ℝ (DysonStepBosonCoord β c d) = 2 * K₁ := by
      rw [finrank_dysonStepBosonCoord]
    have hR_pow : R ^ Module.finrank ℝ (DysonStepBosonCoord β c d) = (seq n)⁻¹ ^ K₁ := by
      rw [hdim, pow_mul, hR_sq]
    have hchg := integral_comp_smul_of_isAddHaar
      (isAddHaarMeasure_dysonRect β β.gamma1 β.gamma2 c d)
      (fun u ↦ berezinIntegral K (H.eval u * dysonStepExpNeg β K₀ c d (seq n) u)) R hR_pos.le
    rw [hR_pow, inv_pow, inv_inv] at hchg
    have hsn_ne : (seq n : ℝ) ^ K₁ ≠ 0 := pow_ne_zero _ (hseq_pos n).ne'
    have hinv_eq : ∫ u, berezinIntegral K (H.eval u * dysonStepExpNeg β K₀ c d (seq n) u) =
        ((seq n : ℝ)⁻¹ ^ K₁) •
          ∫ v, berezinIntegral K
            (H.eval (R • v) * dysonStepExpNeg β K₀ c d (seq n) (R • v)) := by
      rw [hchg, smul_smul, inv_pow, inv_mul_cancel₀ hsn_ne, one_smul]
    rw [hinv_eq, ← integral_smul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun v ↦ ?_)
    have hqb_scale : -seq n * dysonStepQBody β c d (R • v) = -dysonStepQBody β c d v := by
      rw [dysonStepQBody_smul, hR_sq]
      have hne : seq n ≠ 0 := (hseq_pos n).ne'
      field_simp [hne]
    simp only [g, dysonStepExpNeg_def, hqb_scale, Complex.real_smul, Complex.ofReal_pow,
      Complex.ofReal_inv, mul_smul_comm, map_smul, smul_eq_mul, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [← mul_assoc,
      mul_comm ((seq n : ℂ)⁻¹ ^ K₁) (Real.exp (-dysonStepQBody β c d v) : ℂ), mul_assoc]
    congr 1
    have hk_le : k ≤ K₁ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hsnC_ne : (seq n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hseq_pos n).ne'
    have hpow_split : (seq n : ℂ)⁻¹ ^ K₁ * (-(seq n : ℂ)) ^ k =
        (seq n : ℂ)⁻¹ ^ (K₁ - k) * (-1 : ℂ) ^ k := by
      rw [show -(seq n : ℂ) = (-1 : ℂ) * (seq n : ℂ) by ring, mul_pow,
        show K₁ = (K₁ - k) + k by omega, pow_add]
      have hcan : (seq n : ℂ)⁻¹ ^ k * (seq n : ℂ) ^ k = 1 := by
        rw [← mul_pow, inv_mul_cancel₀ hsnC_ne, one_pow]
      calc (seq n : ℂ)⁻¹ ^ (K₁ - k) * (seq n : ℂ)⁻¹ ^ k *
            ((-1 : ℂ) ^ k * (seq n : ℂ) ^ k)
          = (seq n : ℂ)⁻¹ ^ (K₁ - k) * (-1 : ℂ) ^ k *
              ((seq n : ℂ)⁻¹ ^ k * (seq n : ℂ) ^ k) := by ring
        _ = (seq n : ℂ)⁻¹ ^ (K₁ - k) * (-1 : ℂ) ^ k := by rw [hcan, mul_one]
        _ = (seq n : ℂ)⁻¹ ^ (K₁ - k + k - k) * (-1 : ℂ) ^ k := by rw [Nat.add_sub_cancel]
    have h2 : (seq n : ℂ)⁻¹ ^ K₁ * (((-(seq n : ℂ)) ^ k / (k.factorial : ℂ)) *
          berezinIntegral K (H.eval (R • v) * Qs ^ k)) =
        (seq n : ℂ)⁻¹ ^ (K₁ - k) * ((-1 : ℂ) ^ k / (k.factorial : ℂ)) *
          berezinIntegral K (H.eval (R • v) * Qs ^ k) := by
      rw [← mul_assoc, ← mul_div_assoc, hpow_split, mul_div_assoc]
    simpa only [R] using h2
  let M : ℝ := ∑ S : Finset (Fin (2 * K)), ∑ k ∈ Finset.range (K₁ + 1),
    (1 / (k.factorial : ℝ)) * (SchwartzMap.seminorm ℝ 0 0 (H.coeff S)) *
      ‖berezinIntegral K ((grassmannBasis K).ExteriorAlgebra S * Qs ^ k)‖
  let bound : DysonStepBosonCoord β c d → ℝ := fun v ↦
    M * Real.exp (-dysonStepQBody β c d v)
  have hbound_int : Integrable bound volume :=
    (integrable_exp_neg_dysonStepQBody β c d).const_mul M
  have hg_meas : ∀ n : ℕ, AEStronglyMeasurable (g n) volume := fun n ↦ by
    refine Continuous.aestronglyMeasurable ?_
    refine (Complex.continuous_ofReal.comp
      (Real.continuous_exp.comp (continuous_dysonStepQBody β c d).neg)).mul ?_
    refine continuous_finsetSum _ fun k _ ↦ continuous_const.mul ?_
    have hrew : (fun v ↦ berezinIntegral K (H.eval ((Real.sqrt (seq n))⁻¹ • v) * Qs ^ k)) =
        fun v ↦ ∑ S : Finset (Fin (2 * K)), H.coeff S ((Real.sqrt (seq n))⁻¹ • v) *
          berezinIntegral K ((grassmannBasis K).ExteriorAlgebra S * Qs ^ k) := by
      funext v
      simp only [SchwartzSuperfunction.eval_def, Finset.sum_mul, smul_mul_assoc, map_sum,
        map_smul, smul_eq_mul]
      rfl
    rw [hrew]
    refine continuous_finsetSum _ fun S _ ↦ Continuous.mul ?_ continuous_const
    exact (H.coeff S).continuous.comp (continuous_const_smul (Real.sqrt (seq n))⁻¹)
  have hg_bound : ∀ n : ℕ, ∀ᵐ v ∂volume, ‖g n v‖ ≤ bound v := fun n ↦
    Filter.Eventually.of_forall fun v ↦ by
      dsimp only [g, bound]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
        mul_comm M]
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
      have hinv1 : (seq n)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (hseq_ge1 n)
      calc ‖∑ k ∈ Finset.range (K₁ + 1), _‖
          ≤ ∑ k ∈ Finset.range (K₁ + 1),
              ‖(((seq n : ℂ)⁻¹) ^ (K₁ - k)) * (((-1 : ℂ) ^ k) / (k.factorial : ℂ)) *
                berezinIntegral K (H.eval ((Real.sqrt (seq n))⁻¹ • v) * Qs ^ k)‖ :=
            norm_sum_le _ _
        _ ≤ ∑ k ∈ Finset.range (K₁ + 1),
              ∑ S : Finset (Fin (2 * K)),
                (1 / (k.factorial : ℝ)) * (SchwartzMap.seminorm ℝ 0 0 (H.coeff S)) *
                  ‖berezinIntegral K ((grassmannBasis K).ExteriorAlgebra S * Qs ^ k)‖ := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            rw [norm_mul, norm_mul, norm_pow, norm_inv, Complex.norm_real, Real.norm_eq_abs,
              abs_of_pos (hseq_pos n), norm_div, norm_pow, norm_neg, norm_one, one_pow,
              Complex.norm_natCast]
            have hp : (seq n)⁻¹ ^ (K₁ - k) ≤ 1 :=
              pow_le_one₀ (inv_nonneg.mpr (hseq_pos n).le) hinv1
            have hber := norm_berezinIntegral_mul_le H ((Real.sqrt (seq n))⁻¹ • v) (Qs ^ k)
            have hber2 : ∑ S : Finset (Fin (2 * K)),
                ‖berezinIntegral K ((grassmannBasis K).ExteriorAlgebra S * Qs ^ k)‖ *
                  ‖H.coeff S ((Real.sqrt (seq n))⁻¹ • v)‖ ≤
                ∑ S : Finset (Fin (2 * K)),
                  (SchwartzMap.seminorm ℝ 0 0 (H.coeff S)) *
                    ‖berezinIntegral K ((grassmannBasis K).ExteriorAlgebra S * Qs ^ k)‖ := by
              refine Finset.sum_le_sum fun S _ ↦ ?_
              rw [mul_comm]
              have hsem := SchwartzMap.le_seminorm ℝ 0 0 (H.coeff S)
                ((Real.sqrt (seq n))⁻¹ • v)
              exact mul_le_mul_of_nonneg_right (by simpa using hsem) (norm_nonneg _)
            have hfact_nn : (0 : ℝ) ≤ 1 / (k.factorial : ℝ) :=
              div_nonneg zero_le_one (Nat.cast_nonneg _)
            have hstep : (seq n)⁻¹ ^ (K₁ - k) * (1 / (k.factorial : ℝ)) *
                ‖berezinIntegral K (H.eval ((Real.sqrt (seq n))⁻¹ • v) * Qs ^ k)‖ ≤
                1 * (1 / (k.factorial : ℝ)) *
                  ∑ S : Finset (Fin (2 * K)),
                    (SchwartzMap.seminorm ℝ 0 0 (H.coeff S)) *
                      ‖berezinIntegral K ((grassmannBasis K).ExteriorAlgebra S * Qs ^ k)‖ :=
              mul_le_mul (mul_le_mul_of_nonneg_right hp hfact_nn) (hber.trans hber2)
                (norm_nonneg _) (mul_nonneg zero_le_one hfact_nn)
            rw [one_mul, Finset.mul_sum] at hstep
            exact hstep.trans
              (le_of_eq (Finset.sum_congr rfl fun S _ ↦ (mul_assoc _ _ _).symm))
        _ = M := by rw [Finset.sum_comm]
  have hg_tendsto : ∀ᵐ v ∂volume, Tendsto (fun n ↦ g n v) atTop (𝓝 (gLim v)) :=
    Filter.Eventually.of_forall fun v ↦ by
      dsimp only [g, gLim]
      refine tendsto_const_nhds.mul ?_
      have hseq_inv : Tendsto (fun n : ℕ ↦ (seq n : ℂ)⁻¹) atTop (𝓝 0) := by
        have h1 : Tendsto (fun n : ℕ ↦ (seq n)⁻¹) atTop (𝓝 (0 : ℝ)) :=
          tendsto_inv_atTop_zero.comp
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        have h2 := (Complex.continuous_ofReal.tendsto 0).comp h1
        simpa only [Function.comp_def, Complex.ofReal_inv, Complex.ofReal_zero] using h2
      have hsqrt_inv : Tendsto (fun n : ℕ ↦ (Real.sqrt (seq n))⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp
          (Real.tendsto_sqrt_atTop.comp
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
      have hpt_ber : ∀ k : ℕ,
          Tendsto
            (fun n : ℕ ↦ berezinIntegral K (H.eval ((Real.sqrt (seq n))⁻¹ • v) * Qs ^ k))
            atTop (𝓝 (berezinIntegral K (H.eval 0 * Qs ^ k))) := fun k ↦ by
        have hrew : (fun n : ℕ ↦
            berezinIntegral K (H.eval ((Real.sqrt (seq n))⁻¹ • v) * Qs ^ k)) =
            fun n ↦ ∑ S : Finset (Fin (2 * K)), H.coeff S ((Real.sqrt (seq n))⁻¹ • v) *
              berezinIntegral K ((grassmannBasis K).ExteriorAlgebra S * Qs ^ k) := by
          funext n
          simp only [SchwartzSuperfunction.eval_def, Finset.sum_mul, smul_mul_assoc, map_sum,
            map_smul, smul_eq_mul]
          rfl
        have hrew0 : berezinIntegral K (H.eval 0 * Qs ^ k) =
            ∑ S : Finset (Fin (2 * K)), H.coeff S 0 *
              berezinIntegral K ((grassmannBasis K).ExteriorAlgebra S * Qs ^ k) := by
          simp only [SchwartzSuperfunction.eval_def, Finset.sum_mul, smul_mul_assoc, map_sum,
            map_smul, smul_eq_mul]
          rfl
        rw [hrew, hrew0]
        refine tendsto_finsetSum _ fun S _ ↦ ?_
        have hv0 : Tendsto (fun n : ℕ ↦ (Real.sqrt (seq n))⁻¹ • v) atTop (𝓝 0) := by
          simpa using hsqrt_inv.smul_const v
        exact ((H.coeff S).continuous.tendsto 0 |>.comp hv0).mul tendsto_const_nhds
      rw [show (((-1 : ℂ) ^ K₁) / (K₁.factorial : ℂ)) *
            berezinIntegral K (H.eval 0 * Qs ^ K₁) =
          ∑ k ∈ Finset.range (K₁ + 1),
            (if k = K₁ then (((-1 : ℂ) ^ K₁) / (K₁.factorial : ℂ)) *
              berezinIntegral K (H.eval 0 * Qs ^ K₁) else 0) by simp]
      refine tendsto_finsetSum _ fun k hk ↦ ?_
      by_cases hkeq : k = K₁
      · subst hkeq
        simp only [Nat.sub_self, pow_zero, one_mul, ↓reduceIte]
        exact tendsto_const_nhds.mul (hpt_ber K₁)
      · simp only [hkeq, ↓reduceIte]
        have hpos : K₁ - k ≠ 0 := by
          have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk); omega
        have hpow0 :
            Tendsto (fun n : ℕ ↦ ((seq n : ℂ)⁻¹) ^ (K₁ - k)) atTop (𝓝 0) := by
          simpa [zero_pow hpos] using hseq_inv.pow (K₁ - k)
        simpa using (hpow0.mul tendsto_const_nhds).mul (hpt_ber k)
  have hlim := tendsto_integral_of_dominated_convergence bound hg_meas hbound_int hg_bound
    hg_tendsto
  have hconst_lim :
      Tendsto (fun n : ℕ ↦ ∫ v : DysonStepBosonCoord β c d, g n v) atTop (𝓝 LHS) := by
    simp_rw [← hLHS_eq]; exact tendsto_const_nhds
  have heq_lim : LHS = ∫ v : DysonStepBosonCoord β c d, gLim v :=
    tendsto_nhds_unique hconst_lim hlim
  rw [show ∫ u, berezinIntegral K (H.eval u) = LHS from rfl, heq_lim]
  dsimp only [gLim]
  rw [integral_mul_const]
  have hgauss : ∫ v : DysonStepBosonCoord β c d, (Real.exp (-dysonStepQBody β c d v) : ℂ) =
      ((β.gamma1 : ℂ) * Real.pi) ^ (β.gamma2 * c) *
        ((β.gamma2 : ℂ) * Real.pi) ^ (β.gamma1 * d) := by
    rw [integral_complex_ofReal, integral_exp_neg_dysonStepQBody]
    push_cast; rfl
  have hber_top : (((-1 : ℂ) ^ K₁) / (K₁.factorial : ℂ)) *
        berezinIntegral K (H.eval 0 * Qs ^ K₁) =
      ((-1 : ℂ) ^ (β.gamma2 * c)) *
        berezinIntegral K₀
          (ExteriorAlgebra.map (grassmannProjLeftLin K₀ K₁) (H.eval 0)) := by
    rw [← smul_eq_mul, ← map_smul, ← mul_smul_comm]
    dsimp only [Qs, K₁]
    rw [dysonStepQSoul_top_pow, mul_smul_comm, map_smul, smul_eq_mul,
      mul_topRight_eq_embedLeft_projLeft, berezinIntegral_embedLeft_mul_topRight]
  rw [hgauss, hber_top]
  rw [show -(β.gamma1 : ℂ) * Real.pi = (-1 : ℂ) * ((β.gamma1 : ℂ) * Real.pi) by ring, mul_pow]
  dsimp only [K₁]
  ring

/-! ### Section 3: Main Elementary Step Reduction Theorem -/

/-- **Parisi--Sourlas--Constantinescu elementary dimensional reduction** (Parisi--Sourlas 1979;
Constantinescu 1988; Kieburg--Kohler--Guhr 2009, Theorems III.1--III.3):
Unconditional proof under standard Lean axioms that integrating a holomorphic superfunction of the
Wick-rotated Dyson Wishart supermatrix over $(a + \gamma_1(\beta), b + \gamma_2(\beta))$
rectangular Dyson supermatrices reduces to $(a, b)$ with prefactor
$(-\gamma_1 \pi)^{\gamma_2 c} (\gamma_2 \pi)^{\gamma_1 d}$. -/
theorem parisi_sourlas_wishart_step_reduction
    (β : DysonIndex) (a b c d : ℕ) (ψ : ℝ)
    (F : HolomorphicSuperfunction
      ((β.gamma2 * c) * (β.gamma2 * c) + (β.gamma1 * d) * (β.gamma1 * d))
      ((β.gamma2 * c) * (β.gamma1 * d) + (β.gamma1 * d) * (β.gamma2 * c)))
    (pullback : ∀ a' b' : ℕ,
      SchwartzSuperfunction (DysonRectBosonCoord β a' b' c d) (a' * d + b' * c))
    (hpull : ∀ (a' b' : ℕ) (xy : DysonRectBosonCoord β a' b' c d),
      (pullback a' b').eval xy =
        let K := a' * d + b' * c
        let V := dysonRectSupermatrix β a' b' c d K xy
          (fun m n ↦ ⟨grassmannGen K (finSumFinEquiv (Sum.inr (finProdFinEquiv (m, n)))),
            grassmannGen_mem_one K _⟩)
          (fun m n ↦ ⟨grassmannConjGen K (finSumFinEquiv (Sum.inr (finProdFinEquiv (m, n)))),
            grassmannConjGen_mem_one K _⟩)
          (fun m n ↦ ⟨grassmannGen K (finSumFinEquiv (Sum.inl (finProdFinEquiv (m, n)))),
            grassmannGen_mem_one K _⟩)
          (fun m n ↦ ⟨grassmannConjGen K (finSumFinEquiv (Sum.inl (finProdFinEquiv (m, n)))),
            grassmannConjGen_mem_one K _⟩)
        let M := dysonWickWishartSupermatrix β V ψ
        F.eval K
          (fun idx ↦ match finSumFinEquiv.symm idx with
            | Sum.inl k => M.P (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2
            | Sum.inr k => M.S (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2)
          (fun idx ↦ match finSumFinEquiv.symm idx with
            | Sum.inl k => M.Q (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2
            | Sum.inr k => M.R (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2)) :
    berezinLebesgueIntegral volume (pullback (a + β.gamma1) (b + β.gamma2)) =
      (((-(β.gamma1 : ℂ) * Real.pi) ^ (β.gamma2 * c)) *
        (((β.gamma2 : ℂ) * Real.pi) ^ (β.gamma1 * d))) *
        berezinLebesgueIntegral volume (pullback a b) := by
  let K₀ := a * d + b * c
  let K₁ := dysonStepGrassmannRank β c d
  let Kbig := (a + β.gamma1) * d + (b + β.gamma2) * c
  let eBos := bosonSplitCLE β a b c d
  let σ := grassmannSplitEquiv β a b c d
  let G := schwartzSuperCompCLE eBos (pullback (a + β.gamma1) (b + β.gamma2))
  rw [← berezinLebesgueIntegral_compCLE eBos (measurePreserving_bosonSplitCLE β a b c d)
      (pullback (a + β.gamma1) (b + β.gamma2))]
  rw [berezinLebesgueIntegral_def,
    @integral_prod_of_sigmaFinite _ _ _ _ _
      (sigmaFinite_dysonRect β a b c d)
      (sigmaFinite_dysonRect β β.gamma1 β.gamma2 c d) _ _ _
      (integrable_berezinIntegral_eval_of_isAddHaar
        (isAddHaarMeasure_dysonRectProdStep β a b c d) G)]
  have hslice : ∀ xy₀ : DysonRectBosonCoord β a b c d,
      ∫ u : DysonStepBosonCoord β c d, berezinIntegral Kbig (G.eval (xy₀, u)) =
        (((-(β.gamma1 : ℂ) * Real.pi) ^ (β.gamma2 * c)) *
          (((β.gamma2 : ℂ) * Real.pi) ^ (β.gamma1 * d))) *
          berezinIntegral K₀ ((pullback a b).eval xy₀) := fun xy₀ ↦ by
    let H : SchwartzSuperfunction (DysonStepBosonCoord β c d) (K₀ + K₁) :=
      schwartzSuperMapLinear (schwartzSuperSlice G xy₀)
        (ExteriorAlgebra.map (grassmannPermLin σ)).toLinearMap
    let B₀ := dysonWickWishartSupermatrix β (dysonCanonicalRect β a b c d xy₀) ψ
    let zEven : DysonStepBosonCoord β c d →
        Fin ((β.gamma2 * c) * (β.gamma2 * c) + (β.gamma1 * d) * (β.gamma1 * d)) →
        ↥(grassmannGrading (K₀ + K₁) 0) := fun u idx ↦
      match finSumFinEquiv.symm idx with
      | Sum.inl k =>
        let p := finProdFinEquiv.symm k
        ⟨ExteriorAlgebra.map (grassmannEmbedLeftLin K₀ K₁) (B₀.P p.1 p.2).1 +
            ((dysonStepWishartSupermatrix β K₀ c d ψ u).P p.1 p.2).1,
          Submodule.add_mem _ (exteriorAlgebra_map_mem_grading _ (B₀.P p.1 p.2).2)
            ((dysonStepWishartSupermatrix β K₀ c d ψ u).P p.1 p.2).2⟩
      | Sum.inr k =>
        let p := finProdFinEquiv.symm k
        ⟨ExteriorAlgebra.map (grassmannEmbedLeftLin K₀ K₁) (B₀.S p.1 p.2).1 +
            ((dysonStepWishartSupermatrix β K₀ c d ψ u).S p.1 p.2).1,
          Submodule.add_mem _ (exteriorAlgebra_map_mem_grading _ (B₀.S p.1 p.2).2)
            ((dysonStepWishartSupermatrix β K₀ c d ψ u).S p.1 p.2).2⟩
    let θOdd : DysonStepBosonCoord β c d →
        Fin ((β.gamma2 * c) * (β.gamma1 * d) + (β.gamma1 * d) * (β.gamma2 * c)) →
        ↥(grassmannGrading (K₀ + K₁) 1) := fun u idx ↦
      match finSumFinEquiv.symm idx with
      | Sum.inl k =>
        let p := finProdFinEquiv.symm k
        ⟨ExteriorAlgebra.map (grassmannEmbedLeftLin K₀ K₁) (B₀.Q p.1 p.2).1 +
            ((dysonStepWishartSupermatrix β K₀ c d ψ u).Q p.1 p.2).1,
          Submodule.add_mem _ (exteriorAlgebra_map_mem_grading _ (B₀.Q p.1 p.2).2)
            ((dysonStepWishartSupermatrix β K₀ c d ψ u).Q p.1 p.2).2⟩
      | Sum.inr k =>
        let p := finProdFinEquiv.symm k
        ⟨ExteriorAlgebra.map (grassmannEmbedLeftLin K₀ K₁) (B₀.R p.1 p.2).1 +
            ((dysonStepWishartSupermatrix β K₀ c d ψ u).R p.1 p.2).1,
          Submodule.add_mem _ (exteriorAlgebra_map_mem_grading _ (B₀.R p.1 p.2).2)
            ((dysonStepWishartSupermatrix β K₀ c d ψ u).R p.1 p.2).2⟩
    have hHeval : ∀ u, H.eval u = F.eval (K₀ + K₁) (zEven u) (θOdd u) := fun u ↦ by
      dsimp only [H, G]
      rw [schwartzSuperMapLinear_eval, schwartzSuperSlice_eval, schwartzSuperCompCLE_eval,
        AlgHom.toLinearMap_apply, hpull (a + β.gamma1) (b + β.gamma2) (eBos (xy₀, u)),
        exteriorAlgebra_map_holomorphicEval]
      congr 1
      · funext idx
        dsimp only [zEven]
        cases finSumFinEquiv.symm idx with
        | inl k => exact Subtype.ext (wishart_split_P β a b c d ψ xy₀ u _ _)
        | inr k => exact Subtype.ext (wishart_split_S β a b c d ψ xy₀ u _ _)
      · funext idx
        dsimp only [θOdd]
        cases finSumFinEquiv.symm idx with
        | inl k => exact Subtype.ext (wishart_split_Q β a b c d ψ xy₀ u _ _)
        | inr k => exact Subtype.ext (wishart_split_R β a b c d ψ xy₀ u _ _)
    have hDH : ∀ u, (parisiSourlasOp β K₀ c d).apply H.eval u = 0 := fun u ↦ by
      rw [show H.eval = fun y ↦ F.eval (K₀ + K₁) (zEven y) (θOdd y) from funext hHeval]
      refine (parisiSourlasOp β K₀ c d).apply_holomorphicSuperfunction_eval_eq_zero F ?_ ?_ ?_ ?_
      · intro idx
        dsimp only [zEven]
        cases finSumFinEquiv.symm idx with
        | inl k =>
          exact grassmannDiffAt_add (grassmannDiffAt_const _ u)
            (grassmannDiffAt_dysonStepWishart_P β K₀ c d ψ _ _ u)
        | inr k =>
          exact grassmannDiffAt_add (grassmannDiffAt_const _ u)
            (grassmannDiffAt_dysonStepWishart_S β K₀ c d ψ _ _ u)
      · intro idx
        dsimp only [θOdd]
        cases finSumFinEquiv.symm idx with
        | inl k =>
          exact grassmannDiffAt_add (grassmannDiffAt_const _ u)
            (grassmannDiffAt_dysonStepWishart_Q β K₀ c d ψ _ _ u)
        | inr k =>
          exact grassmannDiffAt_add (grassmannDiffAt_const _ u)
            (grassmannDiffAt_dysonStepWishart_R β K₀ c d ψ _ _ u)
      · intro idx
        dsimp only [zEven]
        cases finSumFinEquiv.symm idx with
        | inl k =>
          rw [(parisiSourlasOp β K₀ c d).apply_add (grassmannDiffAt_const _ u)
              (grassmannDiffAt_dysonStepWishart_P β K₀ c d ψ _ _ u),
            parisiSourlasOp_apply_embedLeft, parisiSourlasOp_apply_stepWishart_P, add_zero]
        | inr k =>
          rw [(parisiSourlasOp β K₀ c d).apply_add (grassmannDiffAt_const _ u)
              (grassmannDiffAt_dysonStepWishart_S β K₀ c d ψ _ _ u),
            parisiSourlasOp_apply_embedLeft, parisiSourlasOp_apply_stepWishart_S, add_zero]
      · intro idx
        dsimp only [θOdd]
        cases finSumFinEquiv.symm idx with
        | inl k =>
          rw [(parisiSourlasOp β K₀ c d).apply_add (grassmannDiffAt_const _ u)
              (grassmannDiffAt_dysonStepWishart_Q β K₀ c d ψ _ _ u),
            parisiSourlasOp_apply_embedLeft, parisiSourlasOp_apply_stepWishart_Q, add_zero]
        | inr k =>
          rw [(parisiSourlasOp β K₀ c d).apply_add (grassmannDiffAt_const _ u)
              (grassmannDiffAt_dysonStepWishart_R β K₀ c d ψ _ _ u),
            parisiSourlasOp_apply_embedLeft, parisiSourlasOp_apply_stepWishart_R, add_zero]
    have hproj0 : ExteriorAlgebra.map (grassmannProjLeftLin K₀ K₁) (H.eval 0) =
        (pullback a b).eval xy₀ := by
      rw [hHeval 0, exteriorAlgebra_map_holomorphicEval, hpull a b xy₀]
      have h0 := projLeft_stepWishart_zero β K₀ c d ψ
      have hpe : ∀ w : ComplexGrassmannAlgebra K₀,
          ExteriorAlgebra.map (grassmannProjLeftLin K₀ K₁)
            (ExteriorAlgebra.map (grassmannEmbedLeftLin K₀ K₁) w) = w := fun w ↦ by
        rw [← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map,
          grassmannProjLeft_comp_embedLeft, ExteriorAlgebra.map_id, AlgHom.id_apply]
      congr 1
      · funext idx
        apply Subtype.ext
        dsimp only [zEven]
        cases finSumFinEquiv.symm idx with
        | inl k => rw [map_add, hpe, h0.1, add_zero]; rfl
        | inr k => rw [map_add, hpe, h0.2.2.2, add_zero]; rfl
      · funext idx
        apply Subtype.ext
        dsimp only [θOdd]
        cases finSumFinEquiv.symm idx with
        | inl k => rw [map_add, hpe, h0.2.1, add_zero]; rfl
        | inr k => rw [map_add, hpe, h0.2.2.1, add_zero]; rfl
    have hperm_int :
        (fun u : DysonStepBosonCoord β c d ↦ berezinIntegral Kbig (G.eval (xy₀, u))) =
        fun u ↦ berezinIntegral (K₀ + K₁) (H.eval u) := funext fun u ↦ by
      dsimp only [H]
      rw [schwartzSuperMapLinear_eval, schwartzSuperSlice_eval, AlgHom.toLinearMap_apply,
        berezinIntegral_grassmannPermMap σ]
    rw [hperm_int, parisiSourlas_slice_localization β K₀ c d H hDH, hproj0]
  change ∫ xy₀ : DysonRectBosonCoord β a b c d,
      ∫ u : DysonStepBosonCoord β c d, berezinIntegral Kbig (G.eval (xy₀, u)) = _
  simp_rw [hslice]
  rw [integral_const_mul, berezinLebesgueIntegral_def]

end PaperLib.ProbabilityTheory

end
