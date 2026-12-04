module

public import PaperLib.Probability.RandomMatrixUniversality.BulkCorrelation
public import PaperLib.Probability.RandomMatrixUniversality.WignerEnsemble

import PaperLib.Probability.RandomMatrixUniversality.BrezinHikamiAsymptotics
import PaperLib.Probability.RandomMatrixUniversality.BrezinHikamiCurve
import PaperLib.Probability.RandomMatrixUniversality.BulkLocalLaw
import PaperLib.Probability.RandomMatrixUniversality.BulkPerturbation
import PaperLib.Probability.RandomMatrixUniversality.DivisibleSpectralLaw
import PaperLib.Probability.RandomMatrixUniversality.DivisibleWigner
import PaperLib.Probability.RandomMatrixUniversality.GaussianResolvent
import PaperLib.Probability.RandomMatrixUniversality.LocalSemicircleLaw
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Analysis.Matrix.Eigenvalues.Continuous
import TauCeti.Probability.Distributions.Semicircle.ResolventTransform

/-!
# Bulk Sine-Kernel Universality for Fixed-Time Gaussian-Divisible Ensembles

Establishes Johansson's fixed-time bulk `k`-point Dyson sine-kernel correlation universality for
Gaussian-divisible matrices `e^(-t/2) H_N + √(1 - e^(-t)) G_N` (`t > 0`), where `H_N` is any
asymptotic generalized Wigner ensemble with subexponential entry tails (without requiring
`IsComplexHermitianEnsemble` on `H_N`, so real symmetric ensembles such as GOE and Bernoulli
Wigner matrices are covered directly) and `G_N` is an independent `GUE(N)` matrix.

## Proof outline

For fixed `t > 0` and `s := 1 - e^(-t) ∈ (0, 1)`, whenever `δ_N := divisibleTime N = N^(-3/4)`
satisfies `δ_N < s`, additive stability of independent GUE matrices splits the Gaussian
perturbation as `√s G_N =ᵈ √(s - δ_N) G_N^{(1)} + √δ_N G_N^{(2)}`. Setting
`A_N(ω, g₁) := e^(-t/2) H_N(ω) + √(s - δ_N) G_N^{(1)}(g₁)`, the rescaled ensemble
`B_N := (√(1 - δ_N))⁻¹ • A_N` is an asymptotic generalized Wigner ensemble with uniform variance
bounds and subexponential entry tails. Applying the uniform entrywise local semicircle law to `B_N`
supplies the high-probability spectral radius and Biane-band Stieltjes bounds for `A_N`, and the
deterministic Brézin--Hikami steepest-descent bound for `A_N + √δ_N G_N^{(2)}` yields convergence
to the Dyson sine-kernel integral for every `O ∈ C_c(ℝ^k)`.

## Main declarations

* `fixedTime_gaussDivisible_bulk_sine_kernel_universality`: bulk `k`-point Dyson sine-kernel
  correlation universality for `e^(-t/2) H_N + √(1 - e^(-t)) G_N` at any fixed `t > 0` and bulk
  energy `E ∈ (-2, 2)`, for every `k ≥ 1` and every `O ∈ C_c(ℝ^k)`.
-/

noncomputable section

open Complex Filter Function MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped BigOperators ENNReal Matrix NNReal Topology

namespace ProbabilityTheory

/-! ### Section 1: GUE additive splitting and convex-combination Wigner closure -/

section BaseEnsemble

private lemma integral_empiricalCorrelationSum_add_gue_split {N : ℕ}
    {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (k : ℕ) (E ρ : ℝ) {O : (Fin k → ℝ) → ℝ} (hO_cont : Continuous O)
    (hO_supp : HasCompactSupport O) :
    ∫ g, empiricalCorrelationSum
        (A + ((Real.sqrt (u + v) : ℝ) : ℂ) • gaussianEnsemble 2 N g)
        (hA.add ((isHermitian_gaussianEnsemble 2 N g).smul (Complex.conj_ofReal _)))
        k E ρ O ∂gaussianMatrixMeasure N =
      ∫ g₁, ∫ g₂, empiricalCorrelationSum
        ((A + ((Real.sqrt u : ℝ) : ℂ) • gaussianEnsemble 2 N g₁) +
          ((Real.sqrt v : ℝ) : ℂ) • gaussianEnsemble 2 N g₂)
        ((hA.add ((isHermitian_gaussianEnsemble 2 N g₁).smul (Complex.conj_ofReal _))).add
          ((isHermitian_gaussianEnsemble 2 N g₂).smul (Complex.conj_ofReal _)))
        k E ρ O ∂gaussianMatrixMeasure N ∂gaussianMatrixMeasure N := by
  let a : Fin N → Fin N → ℝ := fun _ _ ↦ u / (N : ℝ)
  let b : Fin N → Fin N → ℝ := fun _ _ ↦ v / (N : ℝ)
  have hlaw := gaussianProfileMatrix_add_map_eq (N := N) (a := a) (b := b)
    (fun _ _ ↦ div_nonneg hu (Nat.cast_nonneg N)) (fun _ _ ↦ div_nonneg hv (Nat.cast_nonneg N))
  have hab_eq : (fun i j : Fin N ↦ a i j + b i j) = fun _ _ ↦ (u + v) / (N : ℝ) := by
    ext i j; simp only [a, b, add_div]
  rw [hab_eq] at hlaw
  let F : Matrix (Fin N) (Fin N) ℂ → ℝ := fun M ↦
    if hM : (A + M).IsHermitian then empiricalCorrelationSum (A + M) hM k E ρ O else 0
  have hF_meas : Measurable F := by
    classical
    let S : Set (Matrix (Fin N) (Fin N) ℂ) := {M | (A + M).IsHermitian}
    have hS_closed : IsClosed S :=
      isClosed_eq ((continuous_const.add continuous_id).matrix_conjTranspose)
        (continuous_const.add continuous_id)
    have hcont_sub : Continuous (fun M : S ↦ empiricalCorrelationSum (A + M.1) M.2 k E ρ O) := by
      have hcont_H : Continuous
          (fun B : {B : Matrix (Fin N) (Fin N) ℂ // B.IsHermitian} ↦
            empiricalCorrelationSum B.1 B.2 k E ρ O) := by
        simp_rw [empiricalCorrelationSum_def]; fun_prop
      have hsub : Continuous (fun M : S ↦
          (⟨A + M.1, M.2⟩ : {B : Matrix (Fin N) (Fin N) ℂ // B.IsHermitian})) :=
        (continuous_const.add continuous_subtype_val).subtype_mk _
      exact hcont_H.comp hsub
    intro U hU
    have hsplit : F ⁻¹' U =
        (Subtype.val '' ((fun M : S ↦
          empiricalCorrelationSum (A + M.1) M.2 k E ρ O) ⁻¹' U)) ∪
          (Sᶜ ∩ if (0 : ℝ) ∈ U then univ else ∅) := by
      ext M; by_cases hM : M ∈ S
      · have hMH : (A + M).IsHermitian := hM
        simp [F, hM, hMH]
      · have hMH : ¬ (A + M).IsHermitian := hM
        by_cases h0 : (0 : ℝ) ∈ U <;> simp [F, hM, hMH, h0]
    rw [hsplit]
    refine MeasurableSet.union ?_ ?_
    · exact (MeasurableEmbedding.subtype_coe hS_closed.measurableSet).measurableSet_image.mpr
        (hcont_sub.measurable hU)
    · by_cases h0 : (0 : ℝ) ∈ U
      · simp [h0, hS_closed.measurableSet.compl]
      · simp [h0]
  have hcongr : ∀ {M₁ M₂ : Matrix (Fin N) (Fin N) ℂ} (h₁ : M₁.IsHermitian) (h₂ : M₂.IsHermitian),
      M₁ = M₂ → empiricalCorrelationSum M₁ h₁ k E ρ O = empiricalCorrelationSum M₂ h₂ k E ρ O := by
    rintro M₁ _ h₁ h₂ rfl; rfl
  have hLHS : ∫ g, empiricalCorrelationSum
        (A + ((Real.sqrt (u + v) : ℝ) : ℂ) • gaussianEnsemble 2 N g)
        (hA.add ((isHermitian_gaussianEnsemble 2 N g).smul (Complex.conj_ofReal _)))
        k E ρ O ∂gaussianMatrixMeasure N =
      ∫ M, F M ∂((gaussianMatrixMeasure N).map
        (gaussianProfileMatrix (fun _ _ ↦ (u + v) / (N : ℝ)))) := by
    rw [integral_map (measurable_gaussianProfileMatrix _).aemeasurable hF_meas.aestronglyMeasurable]
    refine integral_congr_ae (ae_of_all _ fun g ↦ ?_)
    have hprof := gaussianProfileMatrix_const_eq_smul_gaussianEnsemble (N := N) (add_nonneg hu hv) g
    have hh : (A + gaussianProfileMatrix (fun _ _ ↦ (u + v) / (N : ℝ)) g).IsHermitian :=
      hA.add (isHermitian_gaussianProfileMatrix _ g)
    have hF_eq : F (gaussianProfileMatrix (fun _ _ ↦ (u + v) / (N : ℝ)) g) =
        empiricalCorrelationSum
          (A + gaussianProfileMatrix (fun _ _ ↦ (u + v) / (N : ℝ)) g) hh k E ρ O := by
      simp [F, hh]
    dsimp only
    rw [hF_eq]
    exact hcongr _ hh (by rw [hprof])
  have hmeas_ab : Measurable
      (fun q : (Fin N × Fin N → ℝ) × (Fin N × Fin N → ℝ) ↦
        gaussianProfileMatrix a q.1 + gaussianProfileMatrix b q.2) :=
    Matrix.measurable_iff.mpr fun i j ↦
      ((Matrix.measurable_iff.mp (measurable_gaussianProfileMatrix a) i j).comp measurable_fst).add
        ((Matrix.measurable_iff.mp (measurable_gaussianProfileMatrix b) i j).comp measurable_snd)
  have hRHS_prod : ∫ q : (Fin N × Fin N → ℝ) × (Fin N × Fin N → ℝ),
        empiricalCorrelationSum
          ((A + ((Real.sqrt u : ℝ) : ℂ) • gaussianEnsemble 2 N q.1) +
            ((Real.sqrt v : ℝ) : ℂ) • gaussianEnsemble 2 N q.2)
          ((hA.add ((isHermitian_gaussianEnsemble 2 N q.1).smul (Complex.conj_ofReal _))).add
            ((isHermitian_gaussianEnsemble 2 N q.2).smul (Complex.conj_ofReal _)))
          k E ρ O ∂((gaussianMatrixMeasure N).prod (gaussianMatrixMeasure N)) =
      ∫ M, F M ∂(((gaussianMatrixMeasure N).prod (gaussianMatrixMeasure N)).map
        (fun q ↦ gaussianProfileMatrix a q.1 + gaussianProfileMatrix b q.2)) := by
    rw [integral_map hmeas_ab.aemeasurable hF_meas.aestronglyMeasurable]
    refine integral_congr_ae (ae_of_all _ fun q ↦ ?_)
    have hpa := gaussianProfileMatrix_const_eq_smul_gaussianEnsemble (N := N) hu q.1
    have hpb := gaussianProfileMatrix_const_eq_smul_gaussianEnsemble (N := N) hv q.2
    have hh : (A + (gaussianProfileMatrix a q.1 + gaussianProfileMatrix b q.2)).IsHermitian :=
      hA.add ((isHermitian_gaussianProfileMatrix a q.1).add
        (isHermitian_gaussianProfileMatrix b q.2))
    have hF_eq : F (gaussianProfileMatrix a q.1 + gaussianProfileMatrix b q.2) =
        empiricalCorrelationSum
          (A + (gaussianProfileMatrix a q.1 + gaussianProfileMatrix b q.2)) hh k E ρ O := by
      simp [F, hh]
    dsimp only
    rw [hF_eq]
    exact hcongr _ hh (by dsimp only [a, b]; rw [hpa, hpb, add_assoc])
  have hmeas_sum : ∀ i j : Fin N,
      Measurable fun q : (Fin N × Fin N → ℝ) × (Fin N × Fin N → ℝ) ↦
        ((A + ((Real.sqrt u : ℝ) : ℂ) • gaussianEnsemble 2 N q.1) +
          ((Real.sqrt v : ℝ) : ℂ) • gaussianEnsemble 2 N q.2) i j := fun i j ↦ by
    have heq : (fun q : (Fin N × Fin N → ℝ) × (Fin N × Fin N → ℝ) ↦
        ((A + ((Real.sqrt u : ℝ) : ℂ) • gaussianEnsemble 2 N q.1) +
          ((Real.sqrt v : ℝ) : ℂ) • gaussianEnsemble 2 N q.2) i j) =
        fun q ↦ A i j + (gaussianProfileMatrix a q.1 + gaussianProfileMatrix b q.2) i j := by
      ext q
      have hpa := gaussianProfileMatrix_const_eq_smul_gaussianEnsemble (N := N) hu q.1
      have hpb := gaussianProfileMatrix_const_eq_smul_gaussianEnsemble (N := N) hv q.2
      dsimp only [a, b]; rw [hpa, hpb]; simp only [Matrix.add_apply]; ring
    rw [heq]
    exact measurable_const.add (Matrix.measurable_iff.mp hmeas_ab i j)
  have hint_prod : Integrable
      (fun q : (Fin N × Fin N → ℝ) × (Fin N × Fin N → ℝ) ↦
        empiricalCorrelationSum
          ((A + ((Real.sqrt u : ℝ) : ℂ) • gaussianEnsemble 2 N q.1) +
            ((Real.sqrt v : ℝ) : ℂ) • gaussianEnsemble 2 N q.2)
          ((hA.add ((isHermitian_gaussianEnsemble 2 N q.1).smul (Complex.conj_ofReal _))).add
            ((isHermitian_gaussianEnsemble 2 N q.2).smul (Complex.conj_ofReal _)))
          k E ρ O) ((gaussianMatrixMeasure N).prod (gaussianMatrixMeasure N)) :=
    integrable_empiricalCorrelationSum _ hmeas_sum k E ρ hO_cont hO_supp
  rw [hLHS, ← hlaw, ← hRHS_prod, integral_prod _ hint_prod]

private lemma integral_norm_sq_add_prod' {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] {μ : Measure Ω₁} {ν : Measure Ω₂} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {X : Ω₁ → ℂ} {Y : Ω₂ → ℂ} (hX2 : MemLp X 2 μ) (hY2 : MemLp Y 2 ν)
    (hX0 : ∫ ω₁, X ω₁ ∂μ = 0) :
    ∫ ω : Ω₁ × Ω₂, ‖X ω.1 + Y ω.2‖ ^ 2 ∂(μ.prod ν) =
      (∫ ω₁, ‖X ω₁‖ ^ 2 ∂μ) + (∫ ω₂, ‖Y ω₂‖ ^ 2 ∂ν) := by
  have hX1 : Integrable X μ := hX2.integrable one_le_two
  have hY1 : Integrable Y ν := hY2.integrable one_le_two
  have hYstar : Integrable (fun ω₂ ↦ star (Y ω₂)) ν :=
    Complex.conjCLE.toContinuousLinearMap.integrable_comp hY1
  have hX_prod : Integrable (fun ω : Ω₁ × Ω₂ ↦ ‖X ω.1‖ ^ 2) (μ.prod ν) :=
    hX2.norm.integrable_sq.comp_fst ν
  have hY_prod : Integrable (fun ω : Ω₁ × Ω₂ ↦ ‖Y ω.2‖ ^ 2) (μ.prod ν) :=
    hY2.norm.integrable_sq.comp_snd μ
  have hXY_prod :
      Integrable (fun ω : Ω₁ × Ω₂ ↦ ‖X ω.1‖ ^ 2 + ‖Y ω.2‖ ^ 2) (μ.prod ν) :=
    hX_prod.add hY_prod
  have hmul : Integrable (fun ω : Ω₁ × Ω₂ ↦ X ω.1 * star (Y ω.2)) (μ.prod ν) :=
    hX1.mul_prod hYstar
  have hcross_prod :
      Integrable (fun ω : Ω₁ × Ω₂ ↦ (X ω.1 * star (Y ω.2)).re) (μ.prod ν) :=
    Complex.reCLM.integrable_comp hmul
  have hexpand : ∀ ω : Ω₁ × Ω₂,
      ‖X ω.1 + Y ω.2‖ ^ 2 =
        ‖X ω.1‖ ^ 2 + ‖Y ω.2‖ ^ 2 + 2 * (X ω.1 * star (Y ω.2)).re := fun ω ↦ by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_add]
    simp [mul_comm]
  have hcross : ∫ ω : Ω₁ × Ω₂, (X ω.1 * star (Y ω.2)).re ∂(μ.prod ν) = 0 := by
    have hre : ∫ ω : Ω₁ × Ω₂, (X ω.1 * star (Y ω.2)).re ∂(μ.prod ν) =
        (∫ ω : Ω₁ × Ω₂, X ω.1 * star (Y ω.2) ∂(μ.prod ν)).re :=
      Complex.reCLM.integral_comp_comm hmul
    rw [hre, integral_prod _ hmul]
    simp_rw [integral_const_mul, integral_mul_const, hX0, zero_mul, Complex.zero_re]
  simp_rw [hexpand]
  rw [integral_add hXY_prod (hcross_prod.const_mul 2), integral_add hX_prod hY_prod,
    integral_const_mul, hcross, mul_zero, add_zero,
    integral_prod _ hX_prod, integral_prod _ hY_prod]
  simp [integral_const]

private lemma isAsymptoticWignerMatrix_convex_gue {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    {H : Ω → Matrix (Fin N) (Fin N) ℂ} {P : Measure Ω} [IsProbabilityMeasure P]
    {c₁ c₂ c₃ α β : ℝ} (hN : 0 < N) (hW : IsAsymptoticWignerMatrix H P c₁ c₂ c₃)
    (hsum : α ^ 2 + β ^ 2 = 1) :
    IsAsymptoticWignerMatrix
      (fun ωg : Ω × (Fin N × Fin N → ℝ) ↦
        (α : ℂ) • H ωg.1 + (β : ℂ) • gaussianEnsemble 2 N ωg.2)
      (P.prod (gaussianMatrixMeasure N)) (min c₁ 1) (max c₂ 1) c₃ := by
  obtain ⟨hc₁, hc₁₂, hc₃, hH, hmeasH, hindH, hmemH, hmeanH, hrowH, hloH, hhiH⟩ :=
    (isAsymptoticWignerMatrix_def H P c₁ c₂ c₃).mp hW
  obtain ⟨_, _, _, hmeasG, hindG, hmemG, hmeanG, hrowG, hloG, hhiG⟩ :=
    (isGeneralizedWignerMatrix_def (gaussianEnsemble 2 N) (gaussianMatrixMeasure N) 1 1).mp
      (isGeneralizedWignerMatrix_gaussianEnsemble_two N hN)
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hα_sq_le : α ^ 2 ≤ 1 := by nlinarith [sq_nonneg β]
  have hvar : ∀ i j : Fin N,
      ∫ ωg, ‖((α : ℂ) • H ωg.1 + (β : ℂ) • gaussianEnsemble 2 N ωg.2) i j‖ ^ 2
          ∂(P.prod (gaussianMatrixMeasure N)) =
        α ^ 2 * (∫ ω, ‖H ω i j‖ ^ 2 ∂P) +
          β ^ 2 * (∫ g, ‖gaussianEnsemble 2 N g i j‖ ^ 2 ∂gaussianMatrixMeasure N) :=
    fun i j ↦ by
      have h1 : MemLp (fun ω ↦ (α : ℂ) * H ω i j) 2 P := (hmemH i j).const_mul _
      have h2 : MemLp (fun g ↦ (β : ℂ) * gaussianEnsemble 2 N g i j) 2
          (gaussianMatrixMeasure N) := (hmemG i j).const_mul _
      have h0 : ∫ ω, (α : ℂ) * H ω i j ∂P = 0 := by
        rw [integral_const_mul, hmeanH i j, mul_zero]
      simp_rw [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      rw [integral_norm_sq_add_prod' h1 h2 h0]
      simp_rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, integral_const_mul]
  rw [isAsymptoticWignerMatrix_def]
  refine ⟨lt_min hc₁ zero_lt_one,
    (min_le_left _ _).trans (hc₁₂.trans (le_max_left _ _)), hc₃,
    fun ωg ↦ ((hH ωg.1).smul (Complex.conj_ofReal α)).add
      ((isHermitian_gaussianEnsemble 2 N ωg.2).smul (Complex.conj_ofReal β)),
    fun i j ↦ (measurable_const.mul ((hmeasH i j).comp measurable_fst)).add
      (measurable_const.mul ((hmeasG i j).comp measurable_snd)),
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hpair := iIndepFun_prod_pair hindH hindG
      (fun p ↦ hmeasH p.1.1 p.1.2) (fun p ↦ hmeasG p.1.1 p.1.2)
    have hcomp := hpair.comp
      (fun _ (xy : ℂ × ℂ) ↦ (α : ℂ) * xy.1 + (β : ℂ) * xy.2) fun _ ↦
        (measurable_const.mul measurable_fst).add (measurable_const.mul measurable_snd)
    refine hcomp.congr fun p ↦ .of_forall fun ωg ↦ by simp
  · intro i j
    exact (((hmemH i j).const_mul _).comp_fst (gaussianMatrixMeasure N)).add
      (((hmemG i j).const_mul _).comp_snd P)
  · intro i j
    have h1 : Integrable (fun ωg : Ω × (Fin N × Fin N → ℝ) ↦ (α : ℂ) * H ωg.1 i j)
        (P.prod (gaussianMatrixMeasure N)) :=
      (((hmemH i j).integrable one_le_two).const_mul _).comp_fst (gaussianMatrixMeasure N)
    have h2 : Integrable (fun ωg : Ω × (Fin N × Fin N → ℝ) ↦
        (β : ℂ) * gaussianEnsemble 2 N ωg.2 i j) (P.prod (gaussianMatrixMeasure N)) :=
      (((hmemG i j).integrable one_le_two).const_mul _).comp_snd P
    simp_rw [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    rw [integral_add h1 h2, integral_prod _ h1, integral_prod _ h2]
    simp [integral_const, integral_const_mul, hmeanH i j, hmeanG i j]
  · intro i
    simp_rw [hvar i _, Finset.sum_add_distrib, ← Finset.mul_sum, hrowG i, mul_one]
    have hrew : α ^ 2 * (∑ j : Fin N, ∫ ω, ‖H ω i j‖ ^ 2 ∂P) + β ^ 2 - 1 =
        α ^ 2 * ((∑ j : Fin N, ∫ ω, ‖H ω i j‖ ^ 2 ∂P) - 1) := by linarith
    rw [hrew, abs_mul, abs_of_nonneg (sq_nonneg α)]
    calc α ^ 2 * |∑ j : Fin N, ∫ ω, ‖H ω i j‖ ^ 2 ∂P - 1|
        ≤ 1 * (c₃ / (N : ℝ)) := mul_le_mul hα_sq_le (hrowH i) (abs_nonneg _) zero_le_one
      _ = c₃ / (N : ℝ) := one_mul _
  · intro i j hij
    rw [hvar i j]
    have h1 : min c₁ 1 / (N : ℝ) ≤ ∫ ω, ‖H ω i j‖ ^ 2 ∂P :=
      (div_le_div_of_nonneg_right (min_le_left _ _) hN_pos.le).trans (hloH i j hij)
    have h2 : min c₁ 1 / (N : ℝ) ≤
        ∫ g, ‖gaussianEnsemble 2 N g i j‖ ^ 2 ∂gaussianMatrixMeasure N :=
      (div_le_div_of_nonneg_right (min_le_right _ _) hN_pos.le).trans (hloG i j hij)
    calc min c₁ 1 / (N : ℝ) = (α ^ 2 + β ^ 2) * (min c₁ 1 / (N : ℝ)) := by
          rw [hsum, one_mul]
      _ = α ^ 2 * (min c₁ 1 / (N : ℝ)) + β ^ 2 * (min c₁ 1 / (N : ℝ)) := by ring
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left h1 (sq_nonneg α))
          (mul_le_mul_of_nonneg_left h2 (sq_nonneg β))
  · intro i j
    rw [hvar i j]
    have h1 : ∫ ω, ‖H ω i j‖ ^ 2 ∂P ≤ max c₂ 1 / (N : ℝ) :=
      (hhiH i j).trans (div_le_div_of_nonneg_right (le_max_left _ _) hN_pos.le)
    have h2 : ∫ g, ‖gaussianEnsemble 2 N g i j‖ ^ 2 ∂gaussianMatrixMeasure N ≤
        max c₂ 1 / (N : ℝ) :=
      (hhiG i j).trans (div_le_div_of_nonneg_right (le_max_right _ _) hN_pos.le)
    calc _ ≤ α ^ 2 * (max c₂ 1 / (N : ℝ)) + β ^ 2 * (max c₂ 1 / (N : ℝ)) :=
          add_le_add (mul_le_mul_of_nonneg_left h1 (sq_nonneg α))
            (mul_le_mul_of_nonneg_left h2 (sq_nonneg β))
      _ = (α ^ 2 + β ^ 2) * (max c₂ 1 / (N : ℝ)) := by ring
      _ = max c₂ 1 / (N : ℝ) := by rw [hsum, one_mul]

private lemma hasSubexpTail_convex_gue {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    {H : Ω → Matrix (Fin N) (Fin N) ℂ} {P : Measure Ω} [IsProbabilityMeasure P]
    {ϑ B α β : ℝ} (hN : 0 < N)
    (hT : ∀ i j : Fin N, HasSubexpTail (fun ω ↦ ((Real.sqrt N : ℝ) : ℂ) * H ω i j) P ϑ B)
    (hα : |α| ≤ 1) (hβ : |β| ≤ 1) (i j : Fin N) :
    HasSubexpTail
      (fun ωg : Ω × (Fin N × Fin N → ℝ) ↦ ((Real.sqrt N : ℝ) : ℂ) *
        ((α : ℂ) • H ωg.1 + (β : ℂ) • gaussianEnsemble 2 N ωg.2) i j)
      (P.prod (gaussianMatrixMeasure N))
      (min ϑ 1 / 2)
      (max (B + 4 * Real.exp (1 / 2)) (Real.exp (4 ^ (min ϑ 1 / 2)))) := by
  have h1 := (hT i j).comp_fst (ν := gaussianMatrixMeasure N)
  have h2 := (hasSubexpTail_gaussianEnsemble_two N hN i j).comp_snd (μ := P)
  have hα' : ‖(α : ℂ)‖ ≤ 1 := by simpa [Complex.norm_real] using hα
  have hβ' : ‖(β : ℂ)‖ ≤ 1 := by simpa [Complex.norm_real] using hβ
  have hsum := h1.add_smul_unit h2 hα' hβ'
  have hfun : (fun ωg : Ω × (Fin N × Fin N → ℝ) ↦ ((Real.sqrt N : ℝ) : ℂ) *
        ((α : ℂ) • H ωg.1 + (β : ℂ) • gaussianEnsemble 2 N ωg.2) i j) =
      fun ωg ↦ (α : ℂ) * (((Real.sqrt N : ℝ) : ℂ) * H ωg.1 i j) +
        (β : ℂ) * (((Real.sqrt N : ℝ) : ℂ) * gaussianEnsemble 2 N ωg.2 i j) := by
    ext ωg; simp; ring
  rw [hfun]; exact hsum

end BaseEnsemble

/-! ### Section 2: Spectral local-law transfer and asymptotic parameter bounds -/

section SpectralTransfer

private lemma tendsto_natCast_rpow_neg' {p : ℝ} (hp : 0 < p) :
    Tendsto (fun N : ℕ ↦ (N : ℝ) ^ (-p)) atTop (nhds 0) :=
  (tendsto_rpow_neg_atTop hp).comp tendsto_natCast_atTop_atTop

private lemma inv_sqrt_one_sub_bounds' {t : ℝ} (ht0 : 0 < t) (ht4 : t ≤ 1 / 4) :
    1 ≤ (Real.sqrt (1 - t))⁻¹ ∧ (Real.sqrt (1 - t))⁻¹ ≤ 1 + t := by
  have h1t_pos : 0 < 1 - t := by linarith
  have hsq_pos : 0 < Real.sqrt (1 - t) := Real.sqrt_pos.mpr h1t_pos
  refine ⟨(one_le_inv₀ hsq_pos).mpr (Real.sqrt_le_one.mpr (by linarith)), ?_⟩
  rw [inv_le_iff_one_le_mul₀' hsq_pos]
  have hsq_ge : 1 ≤ ((1 + t) * Real.sqrt (1 - t)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt h1t_pos.le]
    nlinarith [mul_nonneg ht0.le (show 0 ≤ 1 - t - t ^ 2 by nlinarith)]
  nlinarith [mul_nonneg (by linarith : 0 ≤ 1 + t) hsq_pos.le]

private lemma norm_resolventTransform_sub_semicircle_of_entrywise' {N : ℕ} [NeZero N]
    {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian) {w : ℂ} (hw : 0 < w.im) {ε : ℝ}
    (hε : ∀ i : Fin N,
      ‖(A - w • 1)⁻¹ i i - resolventTransform (semicircleReal 0 1) w‖ ≤ ε) :
    ‖resolventTransform (A.spectralMeasure hA : Measure ℝ) w -
        resolventTransform (semicircleReal 0 1) w‖ ≤ ε := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hN_neC : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  set m := resolventTransform (semicircleReal 0 1) w
  rw [Matrix.resolventTransform_spectralMeasure A hA (hA.notMem_spectrum_of_im_ne_zero hw.ne'),
    Fintype.card_fin]
  have hdiff : ((N : ℂ)⁻¹ * (A - w • 1)⁻¹.trace) - m =
      (N : ℂ)⁻¹ * ∑ i : Fin N, ((A - w • 1)⁻¹ i i - m) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_sub, ← mul_assoc, inv_mul_cancel₀ hN_neC, one_mul]; rfl
  rw [hdiff, norm_mul, norm_inv, Complex.norm_natCast]
  calc (N : ℝ)⁻¹ * ‖∑ i : Fin N, ((A - w • 1)⁻¹ i i - m)‖
      ≤ (N : ℝ)⁻¹ * ∑ i : Fin N, ‖(A - w • 1)⁻¹ i i - m‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hN_pos.le)
    _ ≤ (N : ℝ)⁻¹ * ∑ _i : Fin N, ε :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hε i) (inv_nonneg.mpr hN_pos.le)
    _ = ε := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          inv_mul_cancel_left₀ hN_pos.ne']

private lemma norm_bulkSemicircleLimit' {E : ℝ} (hE : E ∈ Ioo (-2 : ℝ) 2) :
    ‖(⟨-E / 2, Real.pi * stdSemicircleDensity E⟩ : ℂ)‖ = 1 := by
  have hpi : Real.pi * stdSemicircleDensity E = Real.sqrt (4 - E ^ 2) / 2 := by
    rw [stdSemicircleDensity_def]; field_simp [Real.pi_ne_zero]
  have hsq : (Real.pi * stdSemicircleDensity E) ^ 2 = (4 - E ^ 2) / 4 := by
    rw [hpi, div_pow, Real.sq_sqrt (by nlinarith [hE.1, hE.2])]; norm_num
  have hnsq : Complex.normSq (⟨-E / 2, Real.pi * stdSemicircleDensity E⟩ : ℂ) = 1 := by
    rw [Complex.normSq_apply]; dsimp only; nlinarith [hsq]
  rw [Complex.normSq_eq_norm_sq] at hnsq
  nlinarith [norm_nonneg (⟨-E / 2, Real.pi * stdSemicircleDensity E⟩ : ℂ)]

/-- Deterministic transfer from entrywise local semicircle bounds on `M` to the Biane-band
empirical Stieltjes approximation for `A = √(1 - divisibleTime N) • M`. -/
private lemma scaled_empStieltjes_sub_bulk_le {N : ℕ} [NeZero N]
    {M : Matrix (Fin N) (Fin N) ℂ} (hM : M.IsHermitian) {E x y : ℝ} (hE : E ∈ Ioo (-2 : ℝ) 2)
    (ht_le4 : divisibleTime N ≤ 1 / 4)
    (ht_edge : 2 * divisibleTime N ≤ (2 - |E|) / 8)
    (hN_im_lo : (N : ℝ) ^ (-(1 : ℝ) / 8) ≤ (7 / 8 * (Real.pi * stdSemicircleDensity E) / 2))
    (hN_im_hi : 6 * (9 / 8 * (Real.pi * stdSemicircleDensity E)) * divisibleTime N ≤ 2)
    (hx : x ∈ Icc (E - min ((2 - |E|) / 8) (min 1 ((Real.pi * stdSemicircleDensity E) ^ 2 / 64)))
      (E + min ((2 - |E|) / 8) (min 1 ((Real.pi * stdSemicircleDensity E) ^ 2 / 64))))
    (hy : y ∈ Icc ((7 / 8 * (Real.pi * stdSemicircleDensity E) / 2) * divisibleTime N)
      (4 * (9 / 8 * (Real.pi * stdSemicircleDensity E)) * divisibleTime N))
    (hM_loc : ∀ w ∈ bulkDomain E N (1 / 8), ∀ i j : Fin N,
      ‖(M - w • 1)⁻¹ i j -
        (if i = j then resolventTransform (semicircleReal 0 1) w else 0)‖ ≤
        (N : ℝ) ^ ((1 : ℝ) / 32) / Real.sqrt ((N : ℝ) * w.im)) :
    let ρ₀ := Real.pi * stdSemicircleDensity E
    let r := Real.sqrt (1 - divisibleTime N)
    let hA : (((r : ℝ) : ℂ) • M).IsHermitian := hM.smul (Complex.conj_ofReal r)
    ‖empStieltjes (fun j : Fin N ↦ hA.eigenvalues₀ (j.cast (Fintype.card_fin N).symm))
        ⟨x, y⟩ - (⟨-E / 2, ρ₀⟩ : ℂ)‖ ≤
      ((3 / 2 : ℝ) * (Real.sqrt (7 / 8 * ρ₀ / 2))⁻¹) * (N : ℝ) ^ (-(3 : ℝ) / 32) +
        (3 / 2 : ℝ) * ((|x - E| + 9 * divisibleTime N) / ρ₀) + divisibleTime N := by
  intro ρ₀ r hA
  set ρ_lo := 7 / 8 * ρ₀
  set ρ_hi := 9 / 8 * ρ₀
  set η₀ := min ((2 - |E|) / 8) (min 1 (ρ₀ ^ 2 / 64))
  have hN_pos_nat : 0 < N := NeZero.pos N
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos_nat
  have hE_abs : |E| < 2 := abs_lt.mpr ⟨hE.1, hE.2⟩
  have hρ₀_pos : 0 < ρ₀ := mul_pos Real.pi_pos (stdSemicircleDensity_pos_iff.mpr hE)
  have hρ₀_le1 : ρ₀ ≤ 1 := by
    calc ρ₀ = Real.pi * stdSemicircleDensity E := rfl
      _ ≤ Real.pi * Real.pi⁻¹ :=
          mul_le_mul_of_nonneg_left (stdSemicircleDensity_le_inv_pi E) Real.pi_pos.le
      _ = 1 := mul_inv_cancel₀ Real.pi_ne_zero
  have hρhi_le : ρ_hi ≤ 9 / 8 := by dsimp only [ρ_hi]; linarith
  have hη₀_edge : η₀ ≤ (2 - |E|) / 8 := min_le_left _ _
  have ht_pos : 0 < divisibleTime N := divisibleTime_pos hN_pos_nat
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by linarith)
  set s : ℝ := r⁻¹
  obtain ⟨hs_ge1, hs_le_add⟩ := inv_sqrt_one_sub_bounds' ht_pos ht_le4
  have hs_pos : 0 < s := lt_of_lt_of_le zero_lt_one hs_ge1
  have hs_le : s ≤ 3 / 2 := by linarith
  have hx_dist : |x - E| ≤ η₀ := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hx_abs : |x| ≤ 2 := by linarith [abs_sub_abs_le_abs_sub x E, hη₀_edge, hx_dist]
  have hy_pos : 0 < y := lt_of_lt_of_le (by positivity) hy.1
  set z : ℂ := ⟨x, y⟩
  set w : ℂ := (s : ℂ) * z
  have hw_re : w.re = s * x := by simp [w, z]
  have hw_im : w.im = s * y := by simp [w, z]
  have hw_pos : 0 < w.im := hw_im ▸ mul_pos hs_pos hy_pos
  have hw_mem : w ∈ bulkDomain E N (1 / 8) := by
    rw [mem_bulkDomain]
    refine ⟨?_, ?_, ?_⟩
    · rw [hw_re, show s * x - E = (x - E) + (s - 1) * x by ring]
      calc |(x - E) + (s - 1) * x| ≤ |x - E| + |(s - 1) * x| := abs_add_le _ _
        _ = |x - E| + (s - 1) * |x| := by
            rw [abs_mul (s - 1) x, abs_of_nonneg (show 0 ≤ s - 1 by linarith)]
        _ ≤ η₀ + divisibleTime N * 2 :=
            add_le_add hx_dist (mul_le_mul (by linarith) hx_abs (abs_nonneg x) ht_pos.le)
        _ ≤ (2 - |E|) / 2 := by linarith [hη₀_edge, ht_edge]
    · calc (N : ℝ) ^ (-(1 : ℝ) + 1 / 8)
          = (N : ℝ) ^ (-(1 : ℝ) / 8) * divisibleTime N := by
            rw [divisibleTime_def, ← Real.rpow_add hN_pos]; congr 1; ring
        _ ≤ (ρ_lo / 2) * divisibleTime N := mul_le_mul_of_nonneg_right hN_im_lo ht_pos.le
        _ ≤ y := hy.1
        _ ≤ s * y := le_mul_of_one_le_left hy_pos.le hs_ge1
        _ = w.im := hw_im.symm
    · calc w.im = s * y := hw_im
        _ ≤ (3 / 2) * (4 * ρ_hi * divisibleTime N) :=
            mul_le_mul hs_le hy.2 hy_pos.le (by norm_num)
        _ = 6 * ρ_hi * divisibleTime N := by ring
        _ ≤ 2 := hN_im_hi
  set A := ((r : ℝ) : ℂ) • M
  set m_M := resolventTransform (M.spectralMeasure hM : Measure ℝ) w
  set m_sc := resolventTransform (semicircleReal 0 1) w
  set m₀ : ℂ := ⟨-E / 2, ρ₀⟩
  have hM_eq_sA : M = (s : ℂ) • A := by
    dsimp only [A, s]
    rw [smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ hr_pos.ne',
      Complex.ofReal_one, one_smul]
  have hscale :
      empStieltjes (fun j : Fin N ↦ hA.eigenvalues₀ (j.cast (Fintype.card_fin N).symm)) z =
        (s : ℂ) * m_M := by
    rw [empStieltjes_eigenvalues₀_cast_eq_resolventTransform hA z]
    have h1 := hA.resolventTransform_spectralMeasure_smul hs_pos hw_pos.ne'
    have hsw : (s : ℂ)⁻¹ * w = z := by
      dsimp only [w]
      rw [← mul_assoc, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hs_pos.ne'), one_mul]
    rw [hsw] at h1
    have hspec_eq : ((s : ℂ) • A).spectralMeasure (hA.smul (Complex.conj_ofReal s)) =
        M.spectralMeasure hM := by simp [hM_eq_sA]
    rw [hspec_eq] at h1
    calc resolventTransform (A.spectralMeasure hA : Measure ℝ) z
        = (s : ℂ) * ((s : ℂ)⁻¹ *
            resolventTransform (A.spectralMeasure hA : Measure ℝ) z) := by
          rw [← mul_assoc, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hs_pos.ne'), one_mul]
      _ = (s : ℂ) * m_M := by rw [← h1]
  have hmM_err :
      ‖m_M - m_sc‖ ≤ (Real.sqrt (ρ_lo / 2))⁻¹ * (N : ℝ) ^ (-(3 : ℝ) / 32) := by
    refine (norm_resolventTransform_sub_semicircle_of_entrywise' hM hw_pos
      (fun i ↦ by simpa only [↓reduceIte] using hM_loc w hw_mem i i)).trans ?_
    have hNw_ge : (ρ_lo / 2) * (N : ℝ) ^ ((1 : ℝ) / 4) ≤ (N : ℝ) * w.im := by
      calc (ρ_lo / 2) * (N : ℝ) ^ ((1 : ℝ) / 4)
          = (N : ℝ) * ((ρ_lo / 2) * divisibleTime N) := by
            rw [divisibleTime_def, mul_left_comm (N : ℝ)]
            congr 1; conv_rhs => arg 1; rw [← Real.rpow_one (N : ℝ)]
            rw [← Real.rpow_add hN_pos]; congr 1; ring
        _ ≤ (N : ℝ) * y := mul_le_mul_of_nonneg_left hy.1 hN_pos.le
        _ ≤ (N : ℝ) * (s * y) :=
            mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hy_pos.le hs_ge1) hN_pos.le
        _ = (N : ℝ) * w.im := by rw [hw_im]
    have hsq_ge : Real.sqrt (ρ_lo / 2) * (N : ℝ) ^ ((1 : ℝ) / 8) ≤
        Real.sqrt ((N : ℝ) * w.im) := by
      calc Real.sqrt (ρ_lo / 2) * (N : ℝ) ^ ((1 : ℝ) / 8)
          = Real.sqrt (ρ_lo / 2) * Real.sqrt ((N : ℝ) ^ ((1 : ℝ) / 4)) := by
            congr 1; rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hN_pos.le]; congr 1; ring
        _ = Real.sqrt ((ρ_lo / 2) * (N : ℝ) ^ ((1 : ℝ) / 4)) :=
            (Real.sqrt_mul (by positivity) _).symm
        _ ≤ Real.sqrt ((N : ℝ) * w.im) := Real.sqrt_le_sqrt hNw_ge
    calc (N : ℝ) ^ ((1 : ℝ) / 32) / Real.sqrt ((N : ℝ) * w.im)
        ≤ (N : ℝ) ^ ((1 : ℝ) / 32) /
            (Real.sqrt (ρ_lo / 2) * (N : ℝ) ^ ((1 : ℝ) / 8)) :=
          div_le_div_of_nonneg_left (Real.rpow_nonneg hN_pos.le _) (by positivity) hsq_ge
      _ = (Real.sqrt (ρ_lo / 2))⁻¹ *
            ((N : ℝ) ^ ((1 : ℝ) / 32) / (N : ℝ) ^ ((1 : ℝ) / 8)) := by ring
      _ = (Real.sqrt (ρ_lo / 2))⁻¹ * (N : ℝ) ^ (-(3 : ℝ) / 32) := by
          rw [← Real.rpow_sub hN_pos]; congr 2; ring
  have hw_dist : ‖w - (E : ℂ)‖ ≤ |x - E| + 9 * divisibleTime N := by
    have hre_d : |w.re - E| ≤ |x - E| + 2 * divisibleTime N := by
      rw [hw_re, show s * x - E = (x - E) + (s - 1) * x by ring]
      calc |(x - E) + (s - 1) * x| ≤ |x - E| + |(s - 1) * x| := abs_add_le _ _
        _ = |x - E| + (s - 1) * |x| := by
            rw [abs_mul (s - 1) x, abs_of_nonneg (show 0 ≤ s - 1 by linarith)]
        _ ≤ |x - E| + divisibleTime N * 2 :=
            add_le_add le_rfl (mul_le_mul (by linarith) hx_abs (abs_nonneg x) ht_pos.le)
        _ = |x - E| + 2 * divisibleTime N := by ring
    have him_d : |w.im| ≤ 7 * divisibleTime N := by
      rw [abs_of_pos hw_pos, hw_im]
      calc s * y ≤ (3 / 2) * (4 * ρ_hi * divisibleTime N) :=
            mul_le_mul hs_le hy.2 hy_pos.le (by norm_num)
        _ ≤ (3 / 2) * (4 * (9 / 8) * divisibleTime N) := by gcongr
        _ ≤ 7 * divisibleTime N := by linarith
    calc ‖w - (E : ℂ)‖
        = ‖((w - (E : ℂ)).re : ℂ) + ((w - (E : ℂ)).im : ℂ) * Complex.I‖ := by
          rw [Complex.re_add_im]
      _ ≤ |(w - (E : ℂ)).re| + |(w - (E : ℂ)).im| := (norm_add_le _ _).trans_eq (by
          rw [Complex.norm_real, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
            Real.norm_eq_abs, Real.norm_eq_abs])
      _ = |w.re - E| + |w.im| := by simp
      _ ≤ |x - E| + 9 * divisibleTime N := by linarith
  have hmsc_err : ‖m_sc - m₀‖ ≤ (|x - E| + 9 * divisibleTime N) / ρ₀ :=
    (norm_resolventTransform_semicircleReal_sub_bulk_le hE hw_pos).trans
      (div_le_div_of_nonneg_right hw_dist hρ₀_pos.le)
  have hsplit : (s : ℂ) * m_M - m₀ =
      (s : ℂ) * (m_M - m_sc) + (s : ℂ) * (m_sc - m₀) + ((s - 1 : ℝ) : ℂ) * m₀ := by
    push_cast; ring
  rw [hscale, hsplit]
  have htri : ‖(s : ℂ) * (m_M - m_sc) + (s : ℂ) * (m_sc - m₀) +
      ((s - 1 : ℝ) : ℂ) * m₀‖ ≤
      s * ‖m_M - m_sc‖ + s * ‖m_sc - m₀‖ + (s - 1) * ‖m₀‖ := by
    have h1 := norm_add_le ((s : ℂ) * (m_M - m_sc) + (s : ℂ) * (m_sc - m₀))
      (((s - 1 : ℝ) : ℂ) * m₀)
    have h2 := norm_add_le ((s : ℂ) * (m_M - m_sc)) ((s : ℂ) * (m_sc - m₀))
    simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs_pos.le,
      Real.norm_of_nonneg (show 0 ≤ s - 1 by linarith)] at h1 h2
    linarith
  refine htri.trans ?_
  rw [norm_bulkSemicircleLimit' hE, mul_one]
  have hterm1 : s * ‖m_M - m_sc‖ ≤
      ((3 / 2 : ℝ) * (Real.sqrt (ρ_lo / 2))⁻¹) * (N : ℝ) ^ (-(3 : ℝ) / 32) :=
    (mul_le_mul hs_le hmM_err (norm_nonneg _) (by norm_num)).trans_eq (by ring)
  have hterm2 : s * ‖m_sc - m₀‖ ≤
      (3 / 2 : ℝ) * ((|x - E| + 9 * divisibleTime N) / ρ₀) :=
    mul_le_mul hs_le hmsc_err (norm_nonneg _) (by norm_num)
  linarith

/-- Uniform high-probability spectral-radius and Biane-band empirical Stieltjes event for
`√(1 - divisibleTime N) • M`, where `M` is any asymptotic Wigner ensemble with uniform
parameters `(c₁, c₂, c₃)` and subexponential entry tails `(ϑ, B)`. -/
private lemma scaled_wigner_good_spectral_event
    {c₁ c₂ c₃ ϑ B E D : ℝ}
    (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂) (hc₃ : 0 ≤ c₃) (hϑ : 0 < ϑ) (hB : 0 < B)
    (hE : E ∈ Ioo (-2 : ℝ) 2) (hD : 0 < D) :
    let ρ := stdSemicircleDensity E
    let ρ₀ := Real.pi * ρ
    let ρ_lo := (7 / 8) * ρ₀
    let ρ_hi := (9 / 8) * ρ₀
    let η₀ := min ((2 - |E|) / 8) (min 1 (ρ₀ ^ 2 / 64))
    ∃ N₀ : ℕ, 0 < N₀ ∧ ∀ {N : ℕ}, N₀ ≤ N →
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {M : Ω → Matrix (Fin N) (Fin N) ℂ} (hW : IsAsymptoticWignerMatrix M P c₁ c₂ c₃),
      (∀ i j : Fin N,
        HasSubexpTail (fun ω ↦ ((Real.sqrt N : ℝ) : ℂ) * M ω i j) P ϑ B) →
      ∃ E_bad : Set Ω, MeasurableSet E_bad ∧ P.real E_bad ≤ (N : ℝ) ^ (-D) ∧
        ∀ ω, ω ∉ E_bad →
          let A := ((Real.sqrt (1 - divisibleTime N) : ℝ) : ℂ) • M ω
          let hA : A.IsHermitian := (hW.isHermitian ω).smul (Complex.conj_ofReal _)
          (∀ j : Fin N, |hA.eigenvalues₀ (j.cast (Fintype.card_fin N).symm)| ≤ (N : ℝ)) ∧
          (∀ x ∈ Icc (E - η₀) (E + η₀),
           ∀ y ∈ Icc ((ρ_lo / 2) * divisibleTime N) (4 * ρ_hi * divisibleTime N),
            ‖empStieltjes (fun j : Fin N ↦ hA.eigenvalues₀ (j.cast (Fintype.card_fin N).symm))
              ⟨x, y⟩ - (⟨-E / 2, ρ₀⟩ : ℂ)‖ ≤ ρ₀ / 16) ∧
          (∀ x ∈ Icc (E - 2 * divisibleTime N) (E + 2 * divisibleTime N),
           ∀ y ∈ Icc ((ρ_lo / 2) * divisibleTime N) (4 * ρ_hi * divisibleTime N),
            ‖empStieltjes (fun j : Fin N ↦ hA.eigenvalues₀ (j.cast (Fintype.card_fin N).symm))
              ⟨x, y⟩ - (⟨-E / 2, ρ₀⟩ : ℂ)‖ ≤ (N : ℝ) ^ (-(1 / 16 : ℝ))) := by
  intro ρ ρ₀ ρ_lo ρ_hi η₀
  have hE_abs : |E| < 2 := abs_lt.mpr ⟨hE.1, hE.2⟩
  have hρ_pos : 0 < ρ := stdSemicircleDensity_pos_iff.mpr hE
  have hρ₀_pos : 0 < ρ₀ := mul_pos Real.pi_pos hρ_pos
  have hη₀_pos : 0 < η₀ := lt_min (by linarith) (lt_min zero_lt_one (by positivity))
  have hη₀_sq : η₀ ≤ ρ₀ ^ 2 / 64 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨N₁, hN₁_pos, hlaw⟩ := bulk_entrywise_local_semicircle_law_uniform
    (c₁ := c₁) (c₂ := c₂) (c₃ := c₃) (ϑ := ϑ) (B := B) (E := E) (δ₀ := 1 / 8)
    (δ := 1 / 32) (D := D) hc₁ hc₁₂ hc₃ hϑ hB hE
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hD
  let K_err : ℝ := (3 / 2 : ℝ) * (Real.sqrt (ρ_lo / 2))⁻¹
  let K_t1 : ℝ := (3 / 2 : ℝ) * (9 / ρ₀) + 1
  let K_t2 : ℝ := (3 / 2 : ℝ) * (11 / ρ₀) + 1
  have hev_all : ∀ᶠ N : ℕ in atTop,
      divisibleTime N ≤ 1 / 4 ∧
      2 * divisibleTime N ≤ (2 - |E|) / 8 ∧
      2 * divisibleTime N ≤ η₀ ∧
      (N : ℝ) ^ (-(1 : ℝ) / 8) ≤ ρ_lo / 2 ∧
      6 * ρ_hi * divisibleTime N ≤ 2 ∧
      K_err * (N : ℝ) ^ (-(3 : ℝ) / 32) ≤ (5 / 256) * ρ₀ ∧
      K_t1 * divisibleTime N ≤ (5 / 256) * ρ₀ ∧
      K_err * (N : ℝ) ^ (-(1 : ℝ) / 32) ≤ 1 / 2 ∧
      K_t2 * (N : ℝ) ^ (-(11 : ℝ) / 16) ≤ 1 / 2 := by
    have ht1 := tendsto_divisibleTime.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))
    have ht2 : ∀ᶠ N : ℕ in atTop, 2 * divisibleTime N ≤ (2 - |E|) / 8 := by
      have h0 : Tendsto (fun N : ℕ ↦ 2 * divisibleTime N) atTop (nhds 0) := by
        simpa [mul_zero] using tendsto_divisibleTime.const_mul 2
      exact h0.eventually (ge_mem_nhds (by linarith : (0 : ℝ) < (2 - |E|) / 8))
    have ht3 : ∀ᶠ N : ℕ in atTop, 2 * divisibleTime N ≤ η₀ := by
      have h0 : Tendsto (fun N : ℕ ↦ 2 * divisibleTime N) atTop (nhds 0) := by
        simpa [mul_zero] using tendsto_divisibleTime.const_mul 2
      exact h0.eventually (ge_mem_nhds hη₀_pos)
    have ht4 : ∀ᶠ N : ℕ in atTop, (N : ℝ) ^ (-(1 : ℝ) / 8) ≤ ρ_lo / 2 := by
      simpa [neg_div] using (tendsto_natCast_rpow_neg' (by norm_num : (0 : ℝ) < 1 / 8)).eventually
        (ge_mem_nhds (by positivity : (0 : ℝ) < ρ_lo / 2))
    have ht5 : ∀ᶠ N : ℕ in atTop, 6 * ρ_hi * divisibleTime N ≤ 2 := by
      have h0 : Tendsto (fun N : ℕ ↦ 6 * ρ_hi * divisibleTime N) atTop (nhds 0) := by
        simpa [mul_zero] using tendsto_divisibleTime.const_mul (6 * ρ_hi)
      exact h0.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 2))
    have ht6 : ∀ᶠ N : ℕ in atTop,
        K_err * (N : ℝ) ^ (-(3 : ℝ) / 32) ≤ (5 / 256) * ρ₀ := by
      have h0 : Tendsto (fun N : ℕ ↦ K_err * (N : ℝ) ^ (-(3 : ℝ) / 32)) atTop (nhds 0) := by
        simpa [neg_div, mul_zero] using
          (tendsto_natCast_rpow_neg' (by norm_num : (0 : ℝ) < 3 / 32)).const_mul K_err
      exact h0.eventually (ge_mem_nhds (by positivity : (0 : ℝ) < (5 / 256) * ρ₀))
    have ht7 : ∀ᶠ N : ℕ in atTop, K_t1 * divisibleTime N ≤ (5 / 256) * ρ₀ := by
      have h0 : Tendsto (fun N : ℕ ↦ K_t1 * divisibleTime N) atTop (nhds 0) := by
        simpa [mul_zero] using tendsto_divisibleTime.const_mul K_t1
      exact h0.eventually (ge_mem_nhds (by positivity : (0 : ℝ) < (5 / 256) * ρ₀))
    have ht8 : ∀ᶠ N : ℕ in atTop, K_err * (N : ℝ) ^ (-(1 : ℝ) / 32) ≤ 1 / 2 := by
      have h0 : Tendsto (fun N : ℕ ↦ K_err * (N : ℝ) ^ (-(1 : ℝ) / 32)) atTop (nhds 0) := by
        simpa [neg_div, mul_zero] using
          (tendsto_natCast_rpow_neg' (by norm_num : (0 : ℝ) < 1 / 32)).const_mul K_err
      exact h0.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
    have ht9 : ∀ᶠ N : ℕ in atTop, K_t2 * (N : ℝ) ^ (-(11 : ℝ) / 16) ≤ 1 / 2 := by
      have h0 : Tendsto (fun N : ℕ ↦ K_t2 * (N : ℝ) ^ (-(11 : ℝ) / 16)) atTop (nhds 0) := by
        simpa [neg_div, mul_zero] using
          (tendsto_natCast_rpow_neg' (by norm_num : (0 : ℝ) < 11 / 16)).const_mul K_t2
      exact h0.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
    filter_upwards [ht1, ht2, ht3, ht4, ht5, ht6, ht7, ht8, ht9] with N h1 h2 h3 h4 h5 h6 h7 h8 h9
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp hev_all
  refine ⟨max N₁ (max 1 N₂), lt_of_lt_of_le hN₁_pos (le_max_left _ _), ?_⟩
  intro N hN Ω _ P _ M hW hT
  have hN_ge_N₁ : N₁ ≤ N := (le_max_left _ _).trans hN
  have hN_pos_nat : 0 < N := lt_of_lt_of_le hN₁_pos hN_ge_N₁
  have hN_ge_N₂ : N₂ ≤ N := ((le_max_right 1 N₂).trans (le_max_right N₁ _)).trans hN
  have : NeZero N := ⟨hN_pos_nat.ne'⟩
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos_nat
  obtain ⟨ht_le4, ht_edge, ht_η₀, hN_im_lo, hN_im_hi, hN_err1, hN_t1, hN_err2, hN_t2⟩ :=
    hN₂ N hN_ge_N₂
  have ht_pos : 0 < divisibleTime N := divisibleTime_pos hN_pos_nat
  set r : ℝ := Real.sqrt (1 - divisibleTime N)
  have hr_le1 : r ≤ 1 := Real.sqrt_le_one.mpr (by linarith)
  have hr_nn : 0 ≤ r := Real.sqrt_nonneg _
  obtain ⟨E_bad, hE_meas, hE_prob, hgood⟩ := hlaw hN_ge_N₁ hW hT
  refine ⟨E_bad, hE_meas, hE_prob, fun ω hω ↦ ?_⟩
  obtain ⟨hM_entry, hM_loc⟩ := hgood ω hω
  let hA : (((r : ℝ) : ℂ) • M ω).IsHermitian :=
    (hW.isHermitian ω).smul (Complex.conj_ofReal r)
  have hA_entry : ∀ i j : Fin N, ‖(((r : ℝ) : ℂ) • M ω) i j‖ ≤ 1 := fun i j ↦ by
    rw [Matrix.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_nn]
    calc r * ‖M ω i j‖
        ≤ 1 * 1 := mul_le_mul hr_le1 (hM_entry i j) (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have heig : ∀ j : Fin N,
      |hA.eigenvalues₀ (j.cast (Fintype.card_fin N).symm)| ≤ (N : ℝ) := by
    intro j
    let e : Fin (Fintype.card (Fin N)) ≃ Fin N :=
      Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin N)))
    have heq : hA.eigenvalues (e (j.cast (Fintype.card_fin N).symm)) =
        hA.eigenvalues₀ (j.cast (Fintype.card_fin N).symm) := by
      simp only [Matrix.IsHermitian.eigenvalues, e, Equiv.symm_apply_apply]
    rw [← heq]
    simpa only [mul_one] using abs_eigenvalue_le_card_mul_entry_bound hA hA_entry _
  refine ⟨heig, ?_, ?_⟩
  · intro x hx y hy
    have hmaster := scaled_empStieltjes_sub_bulk_le (hW.isHermitian ω) hE ht_le4 ht_edge
      hN_im_lo hN_im_hi hx hy hM_loc
    dsimp only at hmaster
    have hx_dist : |x - E| ≤ η₀ := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hx_div : (3 / 2 : ℝ) * (|x - E| / ρ₀) ≤ (3 / 128) * ρ₀ := by
      calc (3 / 2 : ℝ) * (|x - E| / ρ₀)
          ≤ (3 / 2 : ℝ) * ((ρ₀ ^ 2 / 64) / ρ₀) := by gcongr; exact hx_dist.trans hη₀_sq
        _ = (3 / 128) * ρ₀ := by field_simp [hρ₀_pos.ne']; ring
    have hrew : (3 / 2 : ℝ) * ((|x - E| + 9 * divisibleTime N) / ρ₀) + divisibleTime N =
        (3 / 2 : ℝ) * (|x - E| / ρ₀) + K_t1 * divisibleTime N := by dsimp only [K_t1]; ring
    have hKerr : ((3 / 2 : ℝ) * (Real.sqrt (7 / 8 * ρ₀ / 2))⁻¹) * (N : ℝ) ^ (-(3 : ℝ) / 32) =
        K_err * (N : ℝ) ^ (-(3 : ℝ) / 32) := rfl
    linarith
  · intro x hx y hy
    have hx_mem : x ∈ Icc (E - η₀) (E + η₀) := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hmaster := scaled_empStieltjes_sub_bulk_le (hW.isHermitian ω) hE ht_le4 ht_edge
      hN_im_lo hN_im_hi hx_mem hy hM_loc
    dsimp only at hmaster
    have hx_dist : |x - E| ≤ 2 * divisibleTime N :=
      abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hbound2 :
        (3 / 2 : ℝ) * ((|x - E| + 9 * divisibleTime N) / ρ₀) + divisibleTime N ≤
          K_t2 * divisibleTime N := by
      have h1 : (|x - E| + 9 * divisibleTime N) / ρ₀ ≤ (11 * divisibleTime N) / ρ₀ :=
        div_le_div_of_nonneg_right (by linarith) hρ₀_pos.le
      calc (3 / 2 : ℝ) * ((|x - E| + 9 * divisibleTime N) / ρ₀) + divisibleTime N
          ≤ (3 / 2 : ℝ) * ((11 * divisibleTime N) / ρ₀) + divisibleTime N := by gcongr
        _ = K_t2 * divisibleTime N := by dsimp only [K_t2]; ring
    have hfac1 : (N : ℝ) ^ (-(3 : ℝ) / 32) =
        (N : ℝ) ^ (-(1 / 16 : ℝ)) * (N : ℝ) ^ (-(1 : ℝ) / 32) := by
      rw [← Real.rpow_add hN_pos]; congr 1; ring
    have hfac2 : divisibleTime N =
        (N : ℝ) ^ (-(1 / 16 : ℝ)) * (N : ℝ) ^ (-(11 : ℝ) / 16) := by
      rw [divisibleTime_def, ← Real.rpow_add hN_pos]; congr 1; ring
    have hKerr : ((3 / 2 : ℝ) * (Real.sqrt (7 / 8 * ρ₀ / 2))⁻¹) * (N : ℝ) ^ (-(3 : ℝ) / 32) =
        K_err * (N : ℝ) ^ (-(3 : ℝ) / 32) := rfl
    calc ‖empStieltjes (fun j : Fin N ↦ hA.eigenvalues₀ (j.cast (Fintype.card_fin N).symm))
            ⟨x, y⟩ - (⟨-E / 2, ρ₀⟩ : ℂ)‖
        ≤ K_err * (N : ℝ) ^ (-(3 : ℝ) / 32) + K_t2 * divisibleTime N := by linarith
      _ = (N : ℝ) ^ (-(1 / 16 : ℝ)) *
            (K_err * (N : ℝ) ^ (-(1 : ℝ) / 32) + K_t2 * (N : ℝ) ^ (-(11 : ℝ) / 16)) := by
          rw [hfac1, hfac2]; ring
      _ ≤ (N : ℝ) ^ (-(1 / 16 : ℝ)) * 1 :=
          mul_le_mul_of_nonneg_left (by linarith) (Real.rpow_nonneg hN_pos.le _)
      _ = (N : ℝ) ^ (-(1 / 16 : ℝ)) := mul_one _

private lemma tendsto_bhAsympErr_divisibleTime' {E : ℝ} (hE : E ∈ Ioo (-2 : ℝ) 2) :
    let ρ := stdSemicircleDensity E
    let ρ₀ := Real.pi * ρ
    let η₀ := min ((2 - |E|) / 8) (min 1 (ρ₀ ^ 2 / 64))
    Tendsto (fun N : ℕ ↦
      bhAsympErr N E (divisibleTime N) η₀ ((N : ℝ) + 1) (2 * (N : ℝ) ^ (-(1 / 16 : ℝ))))
      atTop (nhds 0) := by
  intro ρ ρ₀ η₀
  have hE_abs : |E| < 2 := abs_lt.mpr ⟨hE.1, hE.2⟩
  have hρ : 0 < ρ := stdSemicircleDensity_pos_iff.mpr hE
  have hρ₀ : 0 < ρ₀ := mul_pos Real.pi_pos hρ
  have hη₀ : 0 < η₀ := lt_min (by linarith) (lt_min zero_lt_one (by positivity))
  have h1 : Tendsto (fun N : ℕ ↦ (2 * (N : ℝ) ^ (-(1 / 16 : ℝ))) / ρ₀) atTop (nhds 0) := by
    simpa [mul_zero, zero_div] using
      ((tendsto_natCast_rpow_neg' (by norm_num : (0 : ℝ) < 1 / 16)).const_mul 2).div_const ρ₀
  have h2 : Tendsto (fun N : ℕ ↦ 1 / Real.sqrt ((N : ℝ) * divisibleTime N)) atTop (nhds 0) := by
    refine (tendsto_natCast_rpow_neg' (by norm_num : (0 : ℝ) < 1 / 8)).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    rw [divisibleTime_def, Real.sqrt_eq_rpow,
      show (N : ℝ) * (N : ℝ) ^ (-(3 : ℝ) / 4) = (N : ℝ) ^ ((1 : ℝ) / 4) by
        rw [← Real.rpow_one_add' hN_pos.le (by norm_num)]; congr 1; norm_num,
      ← Real.rpow_mul hN_pos.le, one_div ((N : ℝ) ^ _), ← Real.rpow_neg hN_pos.le]
    congr 1; norm_num
  have h3 : Tendsto (fun N : ℕ ↦
      (((N : ℝ) + 1) + |E| + 9) * divisibleTime N / ((N : ℝ) ^ 2 * η₀ ^ 4)) atTop (nhds 0) := by
    have hupper : Tendsto (fun N : ℕ ↦ ((|E| + 11) / η₀ ^ 4) * (N : ℝ) ^ (-(7 : ℝ) / 4))
        atTop (nhds 0) := by
      simpa [mul_zero, neg_div] using
        (tendsto_natCast_rpow_neg' (by norm_num : (0 : ℝ) < 7 / 4)).const_mul
          ((|E| + 11) / η₀ ^ 4)
    refine squeeze_zero' ?_ ?_ hupper
    · filter_upwards [eventually_ge_atTop 1] with N hN
      have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
      have ht_pos : 0 < divisibleTime N := divisibleTime_pos hN
      positivity
    · filter_upwards [eventually_ge_atTop 1] with N hN
      have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
      have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN
      have ht_pos : 0 < divisibleTime N := divisibleTime_pos hN
      have hnum : ((N : ℝ) + 1) + |E| + 9 ≤ (|E| + 11) * (N : ℝ) := by
        nlinarith [abs_nonneg E]
      calc (((N : ℝ) + 1) + |E| + 9) * divisibleTime N / ((N : ℝ) ^ 2 * η₀ ^ 4)
          ≤ ((|E| + 11) * (N : ℝ)) * divisibleTime N / ((N : ℝ) ^ 2 * η₀ ^ 4) := by gcongr
        _ = ((|E| + 11) / η₀ ^ 4) *
              ((N : ℝ) ^ (-(1 : ℝ)) * (N : ℝ) ^ (-(3 : ℝ) / 4)) := by
            rw [divisibleTime_def, Real.rpow_neg_one]; field_simp [hN_pos.ne', hη₀.ne']
        _ = ((|E| + 11) / η₀ ^ 4) * (N : ℝ) ^ (-(7 : ℝ) / 4) := by
            rw [← Real.rpow_add hN_pos]; congr 2; norm_num
  have hsum : Tendsto (fun N : ℕ ↦
      (2 * (N : ℝ) ^ (-(1 / 16 : ℝ))) / ρ₀ +
        ((10 : ℝ) ^ 8 / ρ) * (1 / Real.sqrt ((N : ℝ) * divisibleTime N) +
          (((N : ℝ) + 1) + |E| + 9) * divisibleTime N / ((N : ℝ) ^ 2 * η₀ ^ 4)))
      atTop (nhds 0) := by
    simpa [add_zero, mul_zero] using h1.add ((h2.add h3).const_mul ((10 : ℝ) ^ 8 / ρ))
  exact hsum.congr fun N ↦ (bhAsympErr_def _ _ _ _ _ _).symm

private lemma eventually_divisible_bh_conditions_const {E L_O : ℝ}
    (hE : E ∈ Ioo (-2 : ℝ) 2) :
    let ρ := stdSemicircleDensity E
    let ρ₀ := Real.pi * ρ
    let η₀ := min ((2 - |E|) / 8) (min 1 (ρ₀ ^ 2 / 64))
    ∀ᶠ N : ℕ in atTop,
      (2 : ℝ) ≤ N ∧
      divisibleTime N ≤ η₀ / 8 ∧
      Real.sqrt (divisibleTime N / (N : ℝ)) ≤ ((7 / 8 : ℝ) * ρ₀ / 4) * divisibleTime N ∧
      L_O ^ 2 / ((N : ℝ) * divisibleTime N * ρ ^ 2) ≤ 1 / 9 ∧
      2 * divisibleTime N + 2 * ((9 / 8 : ℝ) * ρ₀) ^ 2 * divisibleTime N +
        |Real.log ((7 / 8 : ℝ) * ρ₀ * divisibleTime N / (2 * ((N : ℝ) + 4)))| ≤
          η₀ ^ 2 / (4 * divisibleTime N) := by
  intro ρ ρ₀ η₀
  have hE_abs : |E| < 2 := abs_lt.mpr ⟨hE.1, hE.2⟩
  have hρ : 0 < ρ := stdSemicircleDensity_pos_iff.mpr hE
  have hρ₀ : 0 < ρ₀ := mul_pos Real.pi_pos hρ
  have hρ₀_le1 : ρ₀ ≤ 1 := by
    calc ρ₀ = Real.pi * stdSemicircleDensity E := rfl
      _ ≤ Real.pi * Real.pi⁻¹ :=
          mul_le_mul_of_nonneg_left (stdSemicircleDensity_le_inv_pi E) Real.pi_pos.le
      _ = 1 := mul_inv_cancel₀ Real.pi_ne_zero
  have hη₀ : 0 < η₀ := lt_min (by linarith) (lt_min zero_lt_one (by positivity))
  have hge2 : ∀ᶠ N : ℕ in atTop, (2 : ℝ) ≤ N :=
    (eventually_ge_atTop 2).mono fun _ hN ↦ by exact_mod_cast hN
  have ht_small :=
    tendsto_divisibleTime.eventually (ge_mem_nhds (by positivity : (0 : ℝ) < η₀ / 8))
  have hδ_le : ∀ᶠ N : ℕ in atTop,
      Real.sqrt (divisibleTime N / (N : ℝ)) ≤
        ((7 / 8 : ℝ) * ρ₀ / 4) * divisibleTime N := by
    have hpow := (tendsto_natCast_rpow_neg' (by norm_num : (0 : ℝ) < 1 / 8)).eventually
      (ge_mem_nhds (by positivity : (0 : ℝ) < (7 / 8 : ℝ) * ρ₀ / 4))
    filter_upwards [eventually_ge_atTop 1, hpow] with N hN hle
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have hsq : Real.sqrt (divisibleTime N / (N : ℝ)) =
        (N : ℝ) ^ (-(1 / 8 : ℝ)) * divisibleTime N := by
      rw [divisibleTime_def, Real.sqrt_eq_rpow,
        show (N : ℝ) ^ (-(3 : ℝ) / 4) / (N : ℝ) = (N : ℝ) ^ (-(7 : ℝ) / 4) by
          rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hN_pos]; congr 1; norm_num,
        ← Real.rpow_mul hN_pos.le, ← Real.rpow_add hN_pos]
      congr 1; norm_num
    rw [hsq]; exact mul_le_mul_of_nonneg_right hle (divisibleTime_pos hN).le
  have hLt : ∀ᶠ N : ℕ in atTop,
      L_O ^ 2 / ((N : ℝ) * divisibleTime N * ρ ^ 2) ≤ 1 / 9 := by
    have h1 : Tendsto (fun N : ℕ ↦ (L_O ^ 2 / ρ ^ 2) * (N : ℝ) ^ (-(1 / 4 : ℝ)))
        atTop (nhds 0) := by
      simpa [mul_zero] using
        (tendsto_natCast_rpow_neg' (by norm_num : (0 : ℝ) < 1 / 4)).const_mul (L_O ^ 2 / ρ ^ 2)
    have h2 : Tendsto (fun N : ℕ ↦ L_O ^ 2 / ((N : ℝ) * divisibleTime N * ρ ^ 2))
        atTop (nhds 0) := by
      refine h1.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with N hN
      have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
      rw [divisibleTime_def,
        show (N : ℝ) * (N : ℝ) ^ (-(3 : ℝ) / 4) = (N : ℝ) ^ ((1 : ℝ) / 4) by
          rw [← Real.rpow_one_add' hN_pos.le (by norm_num)]; congr 1; norm_num,
        Real.rpow_neg hN_pos.le]
      field_simp [(Real.rpow_pos_of_pos hN_pos _).ne', hρ.ne']
    exact h2.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 9))
  have hwing : ∀ᶠ N : ℕ in atTop,
      2 * divisibleTime N + 2 * ((9 / 8 : ℝ) * ρ₀) ^ 2 * divisibleTime N +
        |Real.log ((7 / 8 : ℝ) * ρ₀ * divisibleTime N / (2 * ((N : ℝ) + 4)))| ≤
          η₀ ^ 2 / (4 * divisibleTime N) := by
    set C_log : ℝ := 4 * (80 / (7 * ρ₀)) ^ ((1 : ℝ) / 4)
    have hlin_small : ∀ᶠ N : ℕ in atTop,
        2 * divisibleTime N + 2 * ((9 / 8 : ℝ) * ρ₀) ^ 2 * divisibleTime N ≤ 1 := by
      have ht0 : Tendsto (fun N : ℕ ↦
          2 * divisibleTime N + 2 * ((9 / 8 : ℝ) * ρ₀) ^ 2 * divisibleTime N)
          atTop (nhds 0) := by
        simpa [mul_zero, add_zero] using (tendsto_divisibleTime.const_mul (2 : ℝ)).add
          (tendsto_divisibleTime.const_mul (2 * ((9 / 8 : ℝ) * ρ₀) ^ 2))
      exact ht0.eventually (ge_mem_nhds zero_lt_one)
    have hratio : Tendsto (fun N : ℕ ↦
        (N : ℝ) ^ (-(3 : ℝ) / 4) + C_log * (N : ℝ) ^ (-(5 : ℝ) / 16)) atTop (nhds 0) := by
      have ha : Tendsto (fun N : ℕ ↦ (N : ℝ) ^ (-(3 : ℝ) / 4)) atTop (nhds 0) := by
        simpa [neg_div] using tendsto_natCast_rpow_neg' (by norm_num : (0 : ℝ) < 3 / 4)
      have hb : Tendsto (fun N : ℕ ↦ C_log * (N : ℝ) ^ (-(5 : ℝ) / 16)) atTop (nhds 0) := by
        simpa [mul_zero, neg_div] using
          (tendsto_natCast_rpow_neg' (by norm_num : (0 : ℝ) < 5 / 16)).const_mul C_log
      simpa [add_zero] using ha.add hb
    have hratio_ev := hratio.eventually (ge_mem_nhds (by positivity : (0 : ℝ) < η₀ ^ 2 / 4))
    filter_upwards [eventually_ge_atTop 1, hlin_small, hratio_ev] with N hN hlin hrat
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN
    have ht_pos : 0 < divisibleTime N := divisibleTime_pos hN
    have ht_le1 : divisibleTime N ≤ 1 := divisibleTime_le_one hN
    set u : ℝ := (7 / 8 : ℝ) * ρ₀ * divisibleTime N / (2 * ((N : ℝ) + 4))
    have hu_pos : 0 < u := by positivity
    have hu_le1 : u ≤ 1 := by
      dsimp only [u]; rw [div_le_one (by positivity)]; nlinarith
    have hlog_le : |Real.log u| ≤ C_log * (N : ℝ) ^ ((7 : ℝ) / 16) := by
      rw [abs_of_nonpos (Real.log_nonpos hu_pos.le hu_le1), ← Real.log_inv]
      have hinv_pos : 0 < u⁻¹ := inv_pos.mpr hu_pos
      have hlog_q : Real.log u⁻¹ ≤ 4 * (u⁻¹) ^ ((1 : ℝ) / 4) := by
        have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hinv_pos ((1 : ℝ) / 4))
        rw [Real.log_rpow hinv_pos] at h1; linarith
      have hinv_le : u⁻¹ ≤ (80 / (7 * ρ₀)) * (N : ℝ) ^ ((7 : ℝ) / 4) := by
        dsimp only [u]
        rw [inv_div, divisibleTime_def, show (-(3 : ℝ) / 4) = -((3 : ℝ) / 4) by ring,
          Real.rpow_neg hN_pos.le, div_eq_mul_inv, mul_inv, mul_inv, inv_inv]
        have hN4 : (N : ℝ) + 4 ≤ 5 * (N : ℝ) := by linarith
        have hrp : (N : ℝ) * (N : ℝ) ^ ((3 : ℝ) / 4) = (N : ℝ) ^ ((7 : ℝ) / 4) := by
          rw [← Real.rpow_one_add' hN_pos.le (by norm_num)]; congr 1; norm_num
        calc 2 * ((N : ℝ) + 4) * (((7 / 8 : ℝ)⁻¹ * ρ₀⁻¹) * (N : ℝ) ^ ((3 : ℝ) / 4))
            ≤ 2 * (5 * (N : ℝ)) *
                (((7 / 8 : ℝ)⁻¹ * ρ₀⁻¹) * (N : ℝ) ^ ((3 : ℝ) / 4)) := by gcongr
          _ = (80 / (7 * ρ₀)) * ((N : ℝ) * (N : ℝ) ^ ((3 : ℝ) / 4)) := by
              field_simp [hρ₀.ne']; ring
          _ = (80 / (7 * ρ₀)) * (N : ℝ) ^ ((7 : ℝ) / 4) := by rw [hrp]
      refine hlog_q.trans ?_
      have hrp := Real.rpow_le_rpow hinv_pos.le hinv_le (by norm_num : (0 : ℝ) ≤ 1 / 4)
      rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hN_pos.le _),
        ← Real.rpow_mul hN_pos.le, show ((7 : ℝ) / 4) * (1 / 4) = 7 / 16 by norm_num] at hrp
      exact (mul_le_mul_of_nonneg_left hrp (by norm_num)).trans_eq (by dsimp only [C_log]; ring)
    have hrhs_eq :
        η₀ ^ 2 / (4 * divisibleTime N) = (η₀ ^ 2 / 4) * (N : ℝ) ^ ((3 : ℝ) / 4) := by
      rw [divisibleTime_def, show -(3 : ℝ) / 4 = -((3 : ℝ) / 4) by ring,
        Real.rpow_neg hN_pos.le]
      field_simp [(Real.rpow_pos_of_pos hN_pos _).ne']
    rw [hrhs_eq]
    have hmul := mul_le_mul_of_nonneg_right hrat (Real.rpow_nonneg hN_pos.le ((3 : ℝ) / 4))
    have hexp1 : (N : ℝ) ^ (-(3 : ℝ) / 4) * (N : ℝ) ^ ((3 : ℝ) / 4) = 1 := by
      rw [← Real.rpow_add hN_pos, show -(3 : ℝ) / 4 + 3 / 4 = 0 by norm_num, Real.rpow_zero]
    have hexp2 :
        (N : ℝ) ^ (-(5 : ℝ) / 16) * (N : ℝ) ^ ((3 : ℝ) / 4) =
          (N : ℝ) ^ ((7 : ℝ) / 16) := by
      rw [← Real.rpow_add hN_pos]; congr 1; norm_num
    rw [add_mul, hexp1, mul_assoc, hexp2] at hmul; linarith
  filter_upwards [hge2, ht_small, hδ_le, hLt, hwing] with N h1 h2 h3 h4 h5
  exact ⟨h1, h2, h3, h4, h5⟩

end SpectralTransfer

/-! ### Section 3: Fixed-time Gaussian-divisible bulk sine-kernel universality -/

public section

/-- **Johansson fixed-time Gaussian-divisible bulk universality.** For any fixed `t > 0`, any
sequence of asymptotic generalized Wigner ensembles `H_N` with uniform variance flatness
`(c₁, c₂)`, row-sum defect bound `c₃`, and uniform subexponential entry tails `(ϑ, B)`
(without requiring `IsComplexHermitianEnsemble` on `H_N`), any bulk energy `E ∈ (-2, 2)`,
any `k ≥ 1`, and any continuous compactly supported test function `O ∈ C_c(ℝ^k)`, the expected
empirical rescaled `k`-point correlation observable of `e^(-t/2) H_N + √(1 - e^(-t)) G_N`
converges to the Dyson sine-kernel determinantal integral. -/
theorem fixedTime_gaussDivisible_bulk_sine_kernel_universality
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {P : ∀ N, Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    {H : ∀ N, Ω N → Matrix (Fin N) (Fin N) ℂ} {c₁ c₂ c₃ ϑ B : ℝ}
    (hW : ∀ N, 0 < N → IsAsymptoticWignerMatrix (H N) (P N) c₁ c₂ c₃)
    (hT : ∀ N, 0 < N → ∀ i j : Fin N,
      HasSubexpTail (fun ω ↦ ((Real.sqrt N : ℝ) : ℂ) * H N ω i j) (P N) ϑ B)
    {t : ℝ} (ht : 0 < t)
    {E : ℝ} (hE : E ∈ Ioo (-2 : ℝ) 2) {k : ℕ} (hk : 1 ≤ k)
    {O : (Fin k → ℝ) → ℝ} (hO_cont : Continuous O) (hO_supp : HasCompactSupport O) :
    Tendsto
      (fun n : ℕ ↦ ∫ ωg, empiricalCorrelationSum
        (((Real.exp (-t / 2) : ℝ) : ℂ) • H (n + 1) ωg.1 +
          ((Real.sqrt (1 - Real.exp (-t)) : ℝ) : ℂ) • gaussianEnsemble 2 (n + 1) ωg.2)
        (((hW (n + 1) (Nat.succ_pos n)).isHermitian ωg.1).smul (Complex.conj_ofReal _) |>.add
          ((isHermitian_gaussianEnsemble 2 (n + 1) ωg.2).smul (Complex.conj_ofReal _)))
        k E (stdSemicircleDensity E) O ∂((P (n + 1)).prod (gaussianMatrixMeasure (n + 1))))
      atTop (nhds (∫ x : Fin k → ℝ, O x * sineKernelCorrelation k x)) := by
  obtain ⟨hc₁, hc₁₂, hc₃, _, _, _, _, _, _, _, _⟩ :=
    (isAsymptoticWignerMatrix_def (H 1) (P 1) c₁ c₂ c₃).mp (hW 1 zero_lt_one)
  obtain ⟨hϑ, hB, _⟩ := (hasSubexpTail_def _ (P 1) ϑ B).mp (hT 1 zero_lt_one 0 0)
  set s : ℝ := 1 - Real.exp (-t)
  have hs_pos : 0 < s := by
    have : Real.exp (-t) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    linarith
  have hs_lt1 : s < 1 := by linarith [Real.exp_pos (-t)]
  set ρ := stdSemicircleDensity E
  set ρ₀ := Real.pi * ρ
  set η₀ := min ((2 - |E|) / 8) (min 1 (ρ₀ ^ 2 / 64))
  have hE_abs : |E| < 2 := abs_lt.mpr ⟨hE.1, hE.2⟩
  have hρ : 0 < ρ := stdSemicircleDensity_pos_iff.mpr hE
  have hρ₀ : 0 < ρ₀ := mul_pos Real.pi_pos hρ
  have hη₀_pos : 0 < η₀ := lt_min (by linarith) (lt_min zero_lt_one (by positivity))
  have hη₀_le1 : η₀ ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  obtain ⟨R₀, hR₀⟩ := hO_supp.isCompact.isBounded.subset_closedBall (0 : Fin k → ℝ)
  set L_O : ℝ := max 1 R₀
  have hLO_ge1 : 1 ≤ L_O := le_max_left _ _
  have hO_vanish : ∀ x : Fin k → ℝ, (∃ r, L_O < |x r|) → O x = 0 := by
    intro x ⟨r, hr⟩
    refine image_eq_zero_of_notMem_tsupport fun hmem ↦ ?_
    have hball := hR₀ hmem
    rw [Metric.mem_closedBall, dist_zero_right] at hball
    have hle : |x r| ≤ R₀ := ((norm_le_pi_norm x r).trans hball)
    linarith [le_max_right (1 : ℝ) R₀]
  obtain ⟨M₀, hM₀⟩ := hO_cont.bounded_above_of_compact_support hO_supp
  set M_O : ℝ := max 0 M₀
  have hMO_nn : 0 ≤ M_O := le_max_left _ _
  have hO_bd : ∀ x, |O x| ≤ M_O := fun x ↦ by
    simpa only [Real.norm_eq_abs] using (hM₀ x).trans (le_max_right _ _)
  set I_sin : ℝ := ∫ x : Fin k → ℝ, O x * sineKernelCorrelation k x
  set ϑ' : ℝ := min ϑ 1 / 2
  set B' : ℝ := max (B + 4 * Real.exp (1 / 2)) (Real.exp (4 ^ ϑ'))
  have hϑ' : 0 < ϑ' := by positivity
  have hB' : 0 < B' := lt_of_lt_of_le (Real.exp_pos _) (le_max_right _ _)
  obtain ⟨N₁, _, hspec⟩ := scaled_wigner_good_spectral_event
    (c₁ := min c₁ 1) (c₂ := max c₂ 1) (c₃ := c₃) (ϑ := ϑ') (B := B')
    (lt_min hc₁ zero_lt_one) ((min_le_left _ _).trans (hc₁₂.trans (le_max_left _ _)))
    hc₃ hϑ' hB' hE (by positivity : (0 : ℝ) < (k : ℝ) + 2)
  have hbh_ev := eventually_divisible_bh_conditions_const (L_O := L_O) hE
  have hδ_lt_s : ∀ᶠ N : ℕ in atTop, divisibleTime N < s :=
    tendsto_divisibleTime.eventually (gt_mem_nhds hs_pos)
  set err : ℕ → ℝ := fun N ↦
    bhAsympErr N E (divisibleTime N) η₀ ((N : ℝ) + 1) (2 * (N : ℝ) ^ (-(1 / 16 : ℝ)))
  set B_seq : ℕ → ℝ := fun n ↦
    let N := n + 1
    (∫ x : Fin k → ℝ, |O x|) *
      ((Nat.factorial k : ℝ) * (k : ℝ) * (1 + err N) ^ k * err N) +
    M_O * (N : ℝ) ^ (-(2 : ℝ)) + |I_sin| * (N : ℝ) ^ (-((k : ℝ) + 2))
  have hB_tend : Tendsto B_seq atTop (nhds 0) := by
    have herr_s : Tendsto (fun n : ℕ ↦ err (n + 1)) atTop (nhds 0) :=
      (tendsto_bhAsympErr_divisibleTime' hE).comp (tendsto_add_atTop_nat 1)
    have hterm1 : Tendsto (fun n : ℕ ↦
        (∫ x : Fin k → ℝ, |O x|) *
          ((Nat.factorial k : ℝ) * (k : ℝ) * (1 + err (n + 1)) ^ k * err (n + 1)))
        atTop (nhds 0) := by
      have hpow : Tendsto (fun n : ℕ ↦ (1 + err (n + 1)) ^ k) atTop (nhds ((1 + 0) ^ k)) :=
        (tendsto_const_nhds.add herr_s).pow k
      simpa using (((hpow.const_mul ((Nat.factorial k : ℝ) * (k : ℝ))).mul herr_s).const_mul
        (∫ x : Fin k → ℝ, |O x|))
    have hterm2 : Tendsto (fun n : ℕ ↦ M_O * ((n + 1 : ℕ) : ℝ) ^ (-(2 : ℝ)))
        atTop (nhds 0) := by
      simpa [mul_zero] using
        ((tendsto_natCast_rpow_neg' (by norm_num : (0 : ℝ) < 2)).comp
          (tendsto_add_atTop_nat 1)).const_mul M_O
    have hterm3 : Tendsto (fun n : ℕ ↦ |I_sin| * ((n + 1 : ℕ) : ℝ) ^ (-((k : ℝ) + 2)))
        atTop (nhds 0) := by
      simpa [mul_zero] using
        ((tendsto_natCast_rpow_neg' (by positivity : (0 : ℝ) < (k : ℝ) + 2)).comp
          (tendsto_add_atTop_nat 1)).const_mul |I_sin|
    simpa [B_seq, add_zero] using (hterm1.add hterm2).add hterm3
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hB_tend
  have hbh_s := (tendsto_add_atTop_nat 1).eventually hbh_ev
  have hδ_s := (tendsto_add_atTop_nat 1).eventually hδ_lt_s
  filter_upwards [eventually_ge_atTop (max N₁ k), hbh_s, hδ_s] with n hn hcond hδ_lt
  set N : ℕ := n + 1
  have hN_pos : 0 < N := Nat.succ_pos n
  have hN_pos_r : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
  have hN_ge_N1 : N₁ ≤ N := (le_max_left N₁ k).trans (hn.trans (Nat.le_succ n))
  have hkN : k ≤ N := (le_max_right N₁ k).trans (hn.trans (Nat.le_succ n))
  obtain ⟨hN2, ht_small, hδ_le, hLt, ht_wing⟩ := hcond
  have hWn := hW N hN_pos
  have hH_meas : ∀ i j : Fin N, Measurable fun ω ↦ H N ω i j :=
    ((isAsymptoticWignerMatrix_def _ _ _ _ _).mp hWn).2.2.2.2.1
  have hG_meas : ∀ i j : Fin N, Measurable fun g ↦ gaussianEnsemble 2 N g i j :=
    ((isGeneralizedWignerMatrix_def _ _ _ _).mp
      (isGeneralizedWignerMatrix_gaussianEnsemble_two N hN_pos)).2.2.2.1
  set δ : ℝ := divisibleTime N
  have hδ_pos : 0 < δ := divisibleTime_pos hN_pos
  have h1δ_pos : 0 < 1 - δ := by linarith
  have hsδ_pos : 0 < s - δ := by linarith
  set α : ℝ := Real.exp (-t / 2) / Real.sqrt (1 - δ)
  set β : ℝ := Real.sqrt (s - δ) / Real.sqrt (1 - δ)
  have hα_nn : 0 ≤ α := div_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _)
  have hβ_nn : 0 ≤ β := div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hαβ_sum : α ^ 2 + β ^ 2 = 1 := by
    dsimp only [α, β]
    rw [div_pow, div_pow, ← add_div, Real.sq_sqrt h1δ_pos.le, Real.sq_sqrt hsδ_pos.le,
      ← Real.exp_nat_mul, show (2 : ℕ) * (-t / 2) = -t by push_cast; ring]
    have : Real.exp (-t) + (s - δ) = 1 - δ := by dsimp only [s]; ring
    rw [this, div_self h1δ_pos.ne']
  have hα_le1 : |α| ≤ 1 := by
    rw [abs_of_nonneg hα_nn]; nlinarith [sq_nonneg β]
  have hβ_le1 : |β| ≤ 1 := by
    rw [abs_of_nonneg hβ_nn]; nlinarith [sq_nonneg α]
  let B_mat : Ω N × (Fin N × Fin N → ℝ) → Matrix (Fin N) (Fin N) ℂ := fun ωg ↦
    (α : ℂ) • H N ωg.1 + (β : ℂ) • gaussianEnsemble 2 N ωg.2
  have hBW : IsAsymptoticWignerMatrix B_mat ((P N).prod (gaussianMatrixMeasure N))
      (min c₁ 1) (max c₂ 1) c₃ :=
    isAsymptoticWignerMatrix_convex_gue hN_pos hWn hαβ_sum
  have hBT : ∀ i j : Fin N,
      HasSubexpTail (fun ωg ↦ ((Real.sqrt N : ℝ) : ℂ) * B_mat ωg i j)
        ((P N).prod (gaussianMatrixMeasure N)) ϑ' B' :=
    hasSubexpTail_convex_gue hN_pos (hT N hN_pos) hα_le1 hβ_le1
  obtain ⟨E_bad, hE_meas, hE_prob, hE_good⟩ := hspec hN_ge_N1 hBW hBT
  have hA_eq : ∀ ωg : Ω N × (Fin N × Fin N → ℝ),
      ((Real.sqrt (1 - δ) : ℝ) : ℂ) • B_mat ωg =
        ((Real.exp (-t / 2) : ℝ) : ℂ) • H N ωg.1 +
          ((Real.sqrt (s - δ) : ℝ) : ℂ) • gaussianEnsemble 2 N ωg.2 := fun ωg ↦ by
    dsimp only [B_mat, α, β]
    rw [smul_add, smul_smul, smul_smul, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
      mul_div_cancel₀ _ (Real.sqrt_pos.mpr h1δ_pos).ne',
      mul_div_cancel₀ _ (Real.sqrt_pos.mpr h1δ_pos).ne']
  let P_base := (P N).prod (gaussianMatrixMeasure N)
  let f : Ω N × (Fin N × Fin N → ℝ) → ℝ := fun ωg ↦
    empiricalCorrelationSum
      (((Real.exp (-t / 2) : ℝ) : ℂ) • H N ωg.1 +
        ((Real.sqrt s : ℝ) : ℂ) • gaussianEnsemble 2 N ωg.2)
      (((hWn.isHermitian ωg.1).smul (Complex.conj_ofReal _)).add
        ((isHermitian_gaussianEnsemble 2 N ωg.2).smul (Complex.conj_ofReal _)))
      k E ρ O
  let f₂ : (Ω N × (Fin N × Fin N → ℝ)) × (Fin N × Fin N → ℝ) → ℝ := fun p ↦
    empiricalCorrelationSum
      (((Real.sqrt (1 - δ) : ℝ) : ℂ) • B_mat p.1 +
        ((Real.sqrt δ : ℝ) : ℂ) • gaussianEnsemble 2 N p.2)
      (((hBW.isHermitian p.1).smul (Complex.conj_ofReal _)).add
        ((isHermitian_gaussianEnsemble 2 N p.2).smul (Complex.conj_ofReal _)))
      k E ρ O
  have hf_int : Integrable f P_base :=
    integrable_empiricalCorrelationSum _
      (fun i j ↦ (measurable_const.mul ((hH_meas i j).comp measurable_fst)).add
        (measurable_const.mul ((hG_meas i j).comp measurable_snd)))
      k E ρ hO_cont hO_supp
  have hB_meas : ∀ i j : Fin N, Measurable fun ωg ↦ B_mat ωg i j :=
    ((isAsymptoticWignerMatrix_def _ _ _ _ _).mp hBW).2.2.2.2.1
  have hf2_int : Integrable f₂ (P_base.prod (gaussianMatrixMeasure N)) :=
    integrable_empiricalCorrelationSum _
      (fun i j ↦ (measurable_const.mul ((hB_meas i j).comp measurable_fst)).add
        (measurable_const.mul ((hG_meas i j).comp measurable_snd)))
      k E ρ hO_cont hO_supp
  have hsplit_int : ∫ ωg, f ωg ∂P_base =
      ∫ ωg₁, ∫ g₂, f₂ (ωg₁, g₂) ∂gaussianMatrixMeasure N ∂P_base := by
    rw [integral_prod f hf_int]
    have hinner_eq : ∀ ω : Ω N,
        ∫ g, f (ω, g) ∂gaussianMatrixMeasure N =
          ∫ g₁, ∫ g₂, f₂ ((ω, g₁), g₂) ∂gaussianMatrixMeasure N
            ∂gaussianMatrixMeasure N := by
      intro ω
      have hs_eq : s = (s - δ) + δ := by ring
      have hsp := integral_empiricalCorrelationSum_add_gue_split
        ((hWn.isHermitian ω).smul (Complex.conj_ofReal (Real.exp (-t / 2))))
        hsδ_pos.le hδ_pos.le k E ρ hO_cont hO_supp
      simp_rw [← hs_eq] at hsp
      rw [hsp]
      refine integral_congr_ae (ae_of_all _ fun g₁ ↦ ?_)
      refine integral_congr_ae (ae_of_all _ fun g₂ ↦ ?_)
      dsimp only [f₂]; congr 1; rw [hA_eq (ω, g₁)]
    simp_rw [hinner_eq]
    exact (integral_prod (fun ωg₁ ↦ ∫ g₂, f₂ (ωg₁, g₂) ∂gaussianMatrixMeasure N)
      hf2_int.integral_prod_left).symm
  rw [Real.norm_eq_abs]
  change |∫ ωg, f ωg ∂P_base - I_sin| ≤ B_seq n
  rw [hsplit_int]
  have hinner_int :
      Integrable (fun ωg₁ ↦ ∫ g₂, f₂ (ωg₁, g₂) ∂gaussianMatrixMeasure N) P_base :=
    hf2_int.integral_prod_left
  have hsub_eq :
      (∫ ωg₁, ∫ g₂, f₂ (ωg₁, g₂) ∂gaussianMatrixMeasure N ∂P_base) - I_sin =
        ∫ ωg₁, ((∫ g₂, f₂ (ωg₁, g₂) ∂gaussianMatrixMeasure N) - I_sin) ∂P_base := by
    rw [integral_sub hinner_int (integrable_const I_sin), integral_const, probReal_univ, one_smul]
  rw [hsub_eq]
  set C_err : ℝ := (∫ x : Fin k → ℝ, |O x|) *
    ((Nat.factorial k : ℝ) * (k : ℝ) * (1 + err N) ^ k * err N)
  set C_bad : ℝ := (N : ℝ) ^ k * M_O + |I_sin|
  have hC_err_nn : 0 ≤ C_err := by
    have herr_nn : 0 ≤ err N := bhAsympErr_nonneg hδ_pos.le (by positivity) (by positivity)
    have hOint_nn : 0 ≤ ∫ x : Fin k → ℝ, |O x| := integral_nonneg fun _ ↦ abs_nonneg _
    positivity
  have hcard_le : (Fintype.card (Fin k ↪ Fin N) : ℝ) ≤ (N : ℝ) ^ k := by
    exact_mod_cast (Fintype.card_le_of_injective DFunLike.coe DFunLike.coe_injective).trans_eq
      (by simp)
  have hpt : ∀ ωg₁ : Ω N × (Fin N × Fin N → ℝ),
      |(∫ g₂, f₂ (ωg₁, g₂) ∂gaussianMatrixMeasure N) - I_sin| ≤
        C_err + E_bad.indicator (fun _ ↦ C_bad) ωg₁ := by
    intro ωg₁
    by_cases hmem : ωg₁ ∈ E_bad
    · rw [Set.indicator_of_mem hmem]
      have hfg_bd : ∀ g₂, |f₂ (ωg₁, g₂)| ≤ (N : ℝ) ^ k * M_O := fun g₂ ↦
        (abs_empiricalCorrelationSum_le _ _ k E ρ hO_bd).trans
          (mul_le_mul_of_nonneg_right hcard_le hMO_nn)
      have hfg_int : Integrable (fun g₂ ↦ f₂ (ωg₁, g₂)) (gaussianMatrixMeasure N) :=
        integrable_empiricalCorrelationSum
          (H := fun g₂ ↦ ((Real.sqrt (1 - δ) : ℝ) : ℂ) • B_mat ωg₁ +
            ((Real.sqrt δ : ℝ) : ℂ) • gaussianEnsemble 2 N g₂)
          (fun g₂ ↦ ((hBW.isHermitian ωg₁).smul (Complex.conj_ofReal _)).add
            ((isHermitian_gaussianEnsemble 2 N g₂).smul (Complex.conj_ofReal _)))
          (fun i j ↦ measurable_const.add (measurable_const.mul (hG_meas i j)))
          k E ρ hO_cont hO_supp
      have hint_le :
          |∫ g₂, f₂ (ωg₁, g₂) ∂gaussianMatrixMeasure N| ≤ (N : ℝ) ^ k * M_O := by
        calc |∫ g₂, f₂ (ωg₁, g₂) ∂gaussianMatrixMeasure N|
            ≤ ∫ g₂, |f₂ (ωg₁, g₂)| ∂gaussianMatrixMeasure N :=
              abs_integral_le_integral_abs
          _ ≤ ∫ _g₂, ((N : ℝ) ^ k * M_O) ∂gaussianMatrixMeasure N :=
              integral_mono hfg_int.abs (integrable_const _) hfg_bd
          _ = (N : ℝ) ^ k * M_O := by rw [integral_const, probReal_univ, one_smul]
      have hbad : |(∫ g₂, f₂ (ωg₁, g₂) ∂gaussianMatrixMeasure N) - I_sin| ≤ C_bad :=
        (abs_sub _ _).trans (add_le_add hint_le le_rfl)
      linarith
    · rw [Set.indicator_of_notMem hmem, add_zero]
      obtain ⟨ha_bd, hm_box, hm_saddle⟩ := hE_good ωg₁ hmem
      have hbh := abs_integral_empiricalCorrelationSum_add_gue_sub_sine_le hN_pos hk hkN
        ((hBW.isHermitian ωg₁).smul (Complex.conj_ofReal (Real.sqrt (1 - δ))))
        hE hδ_pos hη₀_pos hη₀_le1 hLO_ge1
        (by positivity : 0 < 2 * (N : ℝ) ^ (-(1 / 16 : ℝ)))
        hN2 ha_bd ht_small hδ_le hLt ht_wing
        (by simpa [ρ, ρ₀, η₀] using hm_box)
        (by simpa [ρ, ρ₀, show (2 * (N : ℝ) ^ (-(1 / 16 : ℝ))) / 2 =
          (N : ℝ) ^ (-(1 / 16 : ℝ)) by ring] using hm_saddle)
        hO_cont hO_vanish
      simpa only [f₂] using hbh
  have hmaj_int :
      Integrable (fun ωg₁ ↦ C_err + E_bad.indicator (fun _ ↦ C_bad) ωg₁) P_base :=
    (integrable_const C_err).add ((integrable_const C_bad).indicator hE_meas)
  calc |∫ ωg₁, ((∫ g₂, f₂ (ωg₁, g₂) ∂gaussianMatrixMeasure N) - I_sin) ∂P_base|
      ≤ ∫ ωg₁, |(∫ g₂, f₂ (ωg₁, g₂) ∂gaussianMatrixMeasure N) - I_sin| ∂P_base :=
        abs_integral_le_integral_abs
    _ ≤ ∫ ωg₁, (C_err + E_bad.indicator (fun _ ↦ C_bad) ωg₁) ∂P_base :=
        integral_mono (hinner_int.sub (integrable_const I_sin)).abs hmaj_int hpt
    _ = C_err + C_bad * P_base.real E_bad := by
        rw [integral_add (integrable_const C_err) ((integrable_const C_bad).indicator hE_meas),
          integral_const, probReal_univ, one_smul, integral_indicator_const _ hE_meas,
          smul_eq_mul, mul_comm]
    _ ≤ C_err + C_bad * (N : ℝ) ^ (-((k : ℝ) + 2)) := by gcongr
    _ = B_seq n := by
        dsimp only [B_seq, C_err, C_bad]
        have hrp : (N : ℝ) ^ k * (N : ℝ) ^ (-((k : ℝ) + 2)) = (N : ℝ) ^ (-(2 : ℝ)) := by
          rw [← Real.rpow_natCast (N : ℝ) k, ← Real.rpow_add hN_pos_r]; congr 1; ring
        rw [add_mul, mul_comm ((N : ℝ) ^ k) M_O, mul_assoc M_O, hrp]; ring

end

end ProbabilityTheory

end
