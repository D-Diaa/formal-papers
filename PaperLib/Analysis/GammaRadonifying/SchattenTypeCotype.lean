/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.GammaRadonifying.GaussianCotype
public import PaperLib.Analysis.GammaRadonifying.SchattenSquareFunction

import PaperLib.Analysis.GammaRadonifying.GaussianKahane
import PaperLib.Analysis.GammaRadonifying.SchattenInterpolation
import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# Gaussian Type and Cotype of Schatten Classes

This module establishes the optimal complex Gaussian type and cotype exponents of Schatten classes
`SchattenEnd ℂ K p` (type `p` for `1 ≤ p ≤ 2` via Bochner–Schatten Riesz–Thorin interpolation, and
cotype `p` for `2 ≤ p < ∞` via Schatten–Hölder trace duality), together with finite-rank Schatten
norm comparison bounds and exact Schatten `a`-norms of orthogonal rank-one projection sums.

## Main declarations

* `TauCeti.schatten_hasGaussianType_of_le_two`: Gaussian type `p` (`1 ≤ p ≤ 2`) of
  `SchattenEnd ℂ K p` with sharp constant `1`.
* `TauCeti.schatten_hasGaussianCotype_of_ge_two`: Gaussian cotype `p` (`2 ≤ p < ∞`) of
  `SchattenEnd ℂ K p` with sharp constant `1`.
* `TauCeti.gauge_schatten_le_rpow_finrank_mul`: finite-rank Schatten norm comparison
  `‖A‖_{S^a} ≤ N ^ (1 / a - 1 / b) * ‖A‖_{S^b}` for `1 ≤ a ≤ b` and `finrank (range A) ≤ N`.
* `TauCeti.gauge_schatten_diagonal_orthonormal`, `TauCeti.norm_schattenEnd_diagonal_orthonormal`:
  exact Schatten `a`-gauge and norm of sums of orthogonal rank-one projections.
-/

public section

noncomputable section

open ContinuousLinearMap Filter Finset InnerProductSpace MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ComplexConjugate ENNReal InnerProductSpace NNReal Topology lp

namespace TauCeti

/-! ### Section 1: Gaussian Type `p` (`1 ≤ p ≤ 2`) and Cotype `p` (`2 ≤ p`) of Schatten Classes -/

section SchattenTypeCotype

private lemma continuous_circGauss {ι : Type*} [Finite ι] (i : ι) :
    Continuous fun g : EuclideanSpace ℝ (ι × Fin 2) ↦ circGauss g i := by
  let _ := Fintype.ofFinite ι
  have h0 : Continuous fun g : EuclideanSpace ℝ (ι × Fin 2) ↦ g (i, 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (i, 0)).continuous
  have h1 : Continuous fun g : EuclideanSpace ℝ (ι × Fin 2) ↦ g (i, 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (i, 1)).continuous
  simp_rw [circGauss_def]
  exact ((Complex.continuous_ofReal.comp h0).add
    (continuous_const.mul (Complex.continuous_ofReal.comp h1))).div_const _

private lemma toCLM_finset_sum {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] {p : ℝ} {hp : 1 ≤ p} {ι : Type*} (s : Finset ι)
    (f : ι → SchattenEnd ℂ K p hp) :
    (∑ i ∈ s, f i).toContinuousLinearMap = ∑ i ∈ s, (f i).toContinuousLinearMap := by
  rw [← OperatorGauge.Carrier.toContinuousLinearMapL_apply, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ OperatorGauge.Carrier.toContinuousLinearMapL_apply (f i)

private lemma complexGaussianSecondMoment_sq_eq_circGauss {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] (x : Fin n → E) :
    complexGaussianSecondMoment x ^ 2 =
      ∫ g : EuclideanSpace ℝ (Fin n × Fin 2), ‖∑ j : Fin n, circGauss g j • x j‖ ^ 2
        ∂stdGaussian (EuclideanSpace ℝ (Fin n × Fin 2)) := by
  rw [complexGaussianSecondMoment_sq]
  exact integral_congr_ae (.of_forall fun g ↦ by simp_rw [circGauss_def])

private lemma integrable_norm_sq_circGauss_sum {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] (x : Fin n → E) :
    Integrable (fun g : EuclideanSpace ℝ (Fin n × Fin 2) ↦ ‖∑ j : Fin n, circGauss g j • x j‖ ^ 2)
      (stdGaussian (EuclideanSpace ℝ (Fin n × Fin 2))) := by
  let L : EuclideanSpace ℝ (Fin n × Fin 2) →L[ℝ] E :=
    ∑ j : Fin n,
      ((EuclideanSpace.proj (𝕜 := ℝ) (j, 0)).smulRight (((1 / √2 : ℝ) : ℂ) • x j) +
       (EuclideanSpace.proj (𝕜 := ℝ) (j, 1)).smulRight ((Complex.I / √2) • x j))
  have hL (g : EuclideanSpace ℝ (Fin n × Fin 2)) :
      (∑ j : Fin n, circGauss g j • x j) = L g := by
    simp only [L, sum_apply, add_apply, smulRight_apply, circGauss_def]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change ((↑(g (j, 0)) + Complex.I * ↑(g (j, 1))) / ↑√2) • x j =
      g (j, 0) • (((1 / √2 : ℝ) : ℂ) • x j) + g (j, 1) • ((Complex.I / ↑√2) • x j)
    rw [← Complex.coe_smul (g (j, 0)), ← Complex.coe_smul (g (j, 1)),
      smul_smul, smul_smul, ← add_smul]
    congr 1; push_cast; ring
  simp_rw [hL]
  exact (L.comp_memLp' (IsGaussian.memLp_id _ 2 (by simp))).integrable_norm_pow two_ne_zero

/-- Bilinear expansion and integrability of `tr((∑ γ_j y_j)† (∑ γ_k x_k))` together with its
Gaussian expectation `∑_j tr(y_j† x_j)`. -/
private lemma integrable_and_integral_operatorTrace_circGauss_sum {K : Type*}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {p q : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q) (hpq : 1 / p + 1 / q = 1)
    {n : ℕ} (y : Fin n → SchattenEnd ℂ K q hq) (x : Fin n → SchattenEnd ℂ K p hp) :
    let Ω := EuclideanSpace ℝ (Fin n × Fin 2)
    let μ := stdGaussian Ω
    let F : Ω → ℂ := fun g ↦
      ((adjoint (∑ j : Fin n, circGauss g j • y j).toContinuousLinearMap).comp
        (∑ k : Fin n, circGauss g k • x k).toContinuousLinearMap).operatorTrace
    Integrable F μ ∧
      ∫ g : Ω, F g ∂μ =
        ∑ j : Fin n,
          ((adjoint (y j).toContinuousLinearMap).comp
            (x j).toContinuousLinearMap).operatorTrace := by
  intro Ω μ F
  have htc (j k : Fin n) :
      (adjoint (y j).toContinuousLinearMap).comp (x k).toContinuousLinearMap ∈
        ((OperatorIdealFamily.traceClass ℂ).operatorGauge K K).finiteSubmodule :=
    adjoint_comp_mem_traceClass_of_holder hp hq hpq
      (y j).mem_finiteSubmodule (x k).mem_finiteSubmodule
  let b₀ := (exists_hilbertBasis ℂ K).choose_spec.choose
  have hexp (g : Ω) : F g =
      ∑ r : Fin n × Fin n, (conj (circGauss g r.1) * circGauss g r.2) *
        ((adjoint (y r.1).toContinuousLinearMap).comp
          (x r.2).toContinuousLinearMap).operatorTrace := by
    dsimp only [F]
    have hprod :
        (adjoint (∑ j : Fin n, circGauss g j • y j).toContinuousLinearMap).comp
          (∑ k : Fin n, circGauss g k • x k).toContinuousLinearMap =
        ∑ r : Fin n × Fin n, (conj (circGauss g r.1) * circGauss g r.2) •
          ((adjoint (y r.1).toContinuousLinearMap).comp (x r.2).toContinuousLinearMap) := by
      rw [toCLM_finset_sum, toCLM_finset_sum, map_sum, Fintype.sum_prod_type]
      simp_rw [OperatorGauge.Carrier.toContinuousLinearMap_smul, map_smulₛₗ,
        starRingEnd_apply, Complex.star_def]
      ext v
      simp only [comp_apply, sum_apply, smul_apply, map_sum, map_smul, Finset.smul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by
        rw [smul_comm, mul_smul]
    rw [hprod, ContinuousLinearMap.operatorTrace_finset_sum]
    · exact Finset.sum_congr rfl fun r _ ↦ ContinuousLinearMap.operatorTrace_smul _ _
    · intro r _
      exact ContinuousLinearMap.hasSummableDiagonalTrace_of_mem_traceClass
        (Submodule.smul_mem _ _ (htc r.1 r.2)) b₀
  have hint (r : Fin n × Fin n) :
      Integrable (fun g : Ω ↦ (conj (circGauss g r.1) * circGauss g r.2) *
        ((adjoint (y r.1).toContinuousLinearMap).comp
          (x r.2).toContinuousLinearMap).operatorTrace) μ := by
    have hconj : MemLp (fun g : Ω ↦ conj (circGauss g r.1)) 2 μ :=
      (Complex.conjCLE.toContinuousLinearMap).comp_memLp' (memLp_circGauss r.1 2 (by simp))
    exact (hconj.integrable_mul (memLp_circGauss r.2 2 (by simp))).mul_const _
  have hF_int : Integrable F μ :=
    (integrable_finsetSum _ fun r _ ↦ hint r).congr (.of_forall fun g ↦ (hexp g).symm)
  refine ⟨hF_int, ?_⟩
  simp_rw [hexp]
  rw [integral_finsetSum _ fun r _ ↦ hint r, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_eq_single j]
  · rw [integral_mul_const, integral_conj_circGauss_mul, ite_eq_left rfl, one_mul]
  · intro k _ hkj
    rw [integral_mul_const, integral_conj_circGauss_mul, ite_eq_right hkj.symm, zero_mul]
  · intro hj; exact absurd (Finset.mem_univ j) hj

/-- Exact Hilbert–Schmidt (`p = 2`) circular complex Gaussian second moment. -/
private lemma complexGaussianSecondMoment_schattenTwo {K : Type*}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {n : ℕ} (x : Fin n → SchattenEnd ℂ K 2 one_le_two) :
    complexGaussianSecondMoment x ^ 2 = ∑ j : Fin n, ‖x j‖ ^ 2 := by
  obtain ⟨htr_int, htr_eq⟩ :=
    integrable_and_integral_operatorTrace_circGauss_sum one_le_two one_le_two (by norm_num) x x
  rw [complexGaussianSecondMoment_sq_eq_circGauss]
  simp_rw [SchattenEnd.norm_two_sq_eq_re_operatorTrace]
  have hre := RCLike.reCLM (K := ℂ).integral_comp_comm htr_int
  simp only [RCLike.reCLM_apply] at hre
  exact hre.trans ((congrArg RCLike.re htr_eq).trans (map_sum _ _ _))

/-- **Gaussian type `p` (`1 ≤ p ≤ 2`) of Schatten classes.**
For every complete complex Hilbert space `K` and `1 ≤ p ≤ 2`, the Schatten class
`SchattenEnd ℂ K p hp1` has Gaussian type `p` with sharp constant `1`. -/
theorem schatten_hasGaussianType_of_le_two (K : Type*)
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {p : ℝ} (hp1 : 1 ≤ p) (hp2 : p ≤ 2) :
    HasGaussianType (SchattenEnd ℂ K p hp1) p 1 := by
  rcases eq_or_lt_of_le hp1 with rfl | hp1_lt
  · exact normedSpace_hasGaussianType_one _
  have hp_pos : 0 < p := zero_lt_one.trans hp1_lt
  refine hasGaussianType_iff.2 ⟨zero_le_one, fun n x ↦ ?_⟩
  rw [one_mul]
  -- Step 1: Finite-rank families via Bochner–Schatten Riesz–Thorin interpolation.
  have hfin_case : ∀ r : Fin n → SchattenEnd ℂ K p hp1,
      (∀ j, Module.Finite ℂ (LinearMap.range ((r j).toContinuousLinearMap : K →ₗ[ℂ] K))) →
      complexGaussianSecondMoment r ≤ (∑ j : Fin n, ‖r j‖ ^ p) ^ (1 / p) := by
    intro r hr_fin
    set Ω := EuclideanSpace ℝ (Fin n × Fin 2)
    set μ₂ : Measure Ω := stdGaussian Ω
    set μ₁ : Measure (Fin n) := Measure.count
    let T_map : finiteRankSimpleFuncs μ₁ K →ₗ[ℂ] (Ω → (K →L[ℂ] K)) :=
      { toFun g y := ∑ j : Fin n, circGauss y j • g.1 j
        map_add' g₁ g₂ := by ext y v; simp [smul_add, Finset.sum_add_distrib]
        map_smul' c g := by
          ext y v; simp only [RingHom.id_apply, Pi.smul_apply, sum_apply, smul_apply]
          rw [Finset.smul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by
            change circGauss y j • (c • g.1 j v) = c • (circGauss y j • g.1 j v)
            exact smul_comm _ _ _ }
    have hg_fin_of (g : finiteRankSimpleFuncs μ₁ K) (j : Fin n) :
        Module.Finite ℂ (LinearMap.range (g.1 j : K →ₗ[ℂ] K)) :=
      Module.Finite.iff_fg.2 (((mem_finiteRankSimpleFuncs_iff μ₁).1 g.2).2 j)
    have hT_meas (g : finiteRankSimpleFuncs μ₁ K) :
        ∃ G : Ω → SchattenEnd ℂ K p hp1,
          AEStronglyMeasurable G μ₂ ∧ ∀ᵐ y ∂μ₂, (G y).toContinuousLinearMap = T_map g y := by
      let G : Ω → SchattenEnd ℂ K p hp1 := fun y ↦
        ∑ j : Fin n, circGauss y j • ⟨g.1 j, mem_schatten_of_finiteRank p hp1 (hg_fin_of g j)⟩
      have hG_cont : Continuous G :=
        continuous_finsetSum _ fun j _ ↦ (continuous_circGauss j).smul continuous_const
      refine ⟨G, hG_cont.aestronglyMeasurable, .of_forall fun y ↦ ?_⟩
      simp only [G, T_map, LinearMap.coe_mk, AddHom.coe_mk, toCLM_finset_sum,
        OperatorGauge.Carrier.toContinuousLinearMap_smul]
    have h_lintegral_carrier {b : ℝ} (hb : 1 ≤ b) (z : Fin n → SchattenEnd ℂ K b hb) :
        (∫⁻ y : Ω, (OperatorIdealFamily.schatten ℂ b hb).gauge
            (∑ j : Fin n, circGauss y j • (z j).toContinuousLinearMap) ^ (2 : ℝ) ∂μ₂) ^
          (1 / (2 : ℝ)) =
        ENNReal.ofReal (complexGaussianSecondMoment z) := by
      have hpoint (y : Ω) :
          (OperatorIdealFamily.schatten ℂ b hb).gauge
              (∑ j : Fin n, circGauss y j • (z j).toContinuousLinearMap) ^ (2 : ℝ) =
            ENNReal.ofReal (‖∑ j : Fin n, circGauss y j • z j‖ ^ 2) := by
        have hclm : (∑ j : Fin n, circGauss y j • z j).toContinuousLinearMap =
            ∑ j : Fin n, circGauss y j • (z j).toContinuousLinearMap := by
          simp [toCLM_finset_sum, OperatorGauge.Carrier.toContinuousLinearMap_smul]
        rw [← hclm, ← SchattenSpace.enorm_eq_gauge, ← ofReal_norm, ENNReal.rpow_two,
          ENNReal.ofReal_pow (norm_nonneg _)]
      simp_rw [hpoint]
      rw [← ofReal_integral_eq_lintegral_ofReal (integrable_norm_sq_circGauss_sum z)
          (.of_forall fun _ ↦ sq_nonneg _),
        ← complexGaussianSecondMoment_sq_eq_circGauss,
        ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) (by positivity),
        ← Real.sqrt_eq_rpow, Real.sqrt_sq (complexGaussianSecondMoment_nonneg z)]
    have h_count {a : ℝ} (ha : 1 ≤ a) (z : Fin n → SchattenEnd ℂ K a ha) :
        (∫⁻ j : Fin n, (OperatorIdealFamily.schatten ℂ a ha).gauge
            (z j).toContinuousLinearMap ^ a ∂μ₁) ^ (1 / a) =
        ENNReal.ofReal ((∑ j : Fin n, ‖z j‖ ^ a) ^ (1 / a)) := by
      have ha_pos : 0 < a := zero_lt_one.trans_le ha
      dsimp only [μ₁]
      rw [lintegral_count, tsum_fintype]
      have hsum : (∑ j : Fin n, (OperatorIdealFamily.schatten ℂ a ha).gauge
            (z j).toContinuousLinearMap ^ a) =
          ENNReal.ofReal (∑ j : Fin n, ‖z j‖ ^ a) := by
        rw [ENNReal.ofReal_sum_of_nonneg fun j _ ↦ Real.rpow_nonneg (norm_nonneg _) a]
        exact Finset.sum_congr rfl fun j _ ↦ by
          rw [← SchattenSpace.enorm_eq_gauge, ← ofReal_norm,
            ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) ha_pos.le]
      rw [hsum, ENNReal.ofReal_rpow_of_nonneg
        (Finset.sum_nonneg fun j _ ↦ Real.rpow_nonneg (norm_nonneg _) a)
        (one_div_nonneg.2 ha_pos.le)]
    have hT₀ (g : finiteRankSimpleFuncs μ₁ K) :
        (∫⁻ y : Ω, (OperatorIdealFamily.schatten ℂ 1 le_rfl).gauge (T_map g y) ^ (2 : ℝ) ∂μ₂) ^
          (1 / (2 : ℝ)) ≤
        ENNReal.ofReal 1 *
          (∫⁻ j : Fin n, (OperatorIdealFamily.schatten ℂ 1 le_rfl).gauge (g.1 j) ^ (1 : ℝ) ∂μ₁) ^
            (1 / (1 : ℝ)) := by
      let z : Fin n → SchattenEnd ℂ K 1 le_rfl := fun j ↦
        ⟨g.1 j, mem_schatten_of_finiteRank 1 le_rfl (hg_fin_of g j)⟩
      rw [ENNReal.ofReal_one, one_mul]
      change (∫⁻ y : Ω, (OperatorIdealFamily.schatten ℂ 1 le_rfl).gauge
            (∑ j : Fin n, circGauss y j • (z j).toContinuousLinearMap) ^ (2 : ℝ) ∂μ₂) ^
          (1 / (2 : ℝ)) ≤
        (∫⁻ j : Fin n, (OperatorIdealFamily.schatten ℂ 1 le_rfl).gauge
            (z j).toContinuousLinearMap ^ (1 : ℝ) ∂μ₁) ^ (1 / (1 : ℝ))
      rw [h_lintegral_carrier le_rfl z, h_count le_rfl z]
      exact ENNReal.ofReal_le_ofReal (by simpa [one_mul] using
        (hasGaussianType_iff.1 (normedSpace_hasGaussianType_one (SchattenEnd ℂ K 1 le_rfl))).2 n z)
    have hT₁ (g : finiteRankSimpleFuncs μ₁ K) :
        (∫⁻ y : Ω, (OperatorIdealFamily.schatten ℂ 2 one_le_two).gauge (T_map g y) ^ (2 : ℝ) ∂μ₂) ^
          (1 / (2 : ℝ)) ≤
        ENNReal.ofReal 1 *
          (∫⁻ j : Fin n, (OperatorIdealFamily.schatten ℂ 2 one_le_two).gauge
              (g.1 j) ^ (2 : ℝ) ∂μ₁) ^ (1 / (2 : ℝ)) := by
      let z : Fin n → SchattenEnd ℂ K 2 one_le_two := fun j ↦
        ⟨g.1 j, mem_schatten_of_finiteRank 2 one_le_two (hg_fin_of g j)⟩
      rw [ENNReal.ofReal_one, one_mul]
      change (∫⁻ y : Ω, (OperatorIdealFamily.schatten ℂ 2 one_le_two).gauge
            (∑ j : Fin n, circGauss y j • (z j).toContinuousLinearMap) ^ (2 : ℝ) ∂μ₂) ^
          (1 / (2 : ℝ)) ≤
        (∫⁻ j : Fin n, (OperatorIdealFamily.schatten ℂ 2 one_le_two).gauge
            (z j).toContinuousLinearMap ^ (2 : ℝ) ∂μ₁) ^ (1 / (2 : ℝ))
      rw [h_lintegral_carrier one_le_two z, h_count one_le_two z]
      refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
      have h1 := congrArg Real.sqrt (complexGaussianSecondMoment_schattenTwo z)
      rw [Real.sqrt_sq (complexGaussianSecondMoment_nonneg z), Real.sqrt_eq_rpow] at h1
      exact h1.trans <| congrArg (· ^ (1 / (2 : ℝ))) <|
        Finset.sum_congr rfl fun j _ ↦ (Real.rpow_natCast ‖z j‖ 2).symm
    set θ : ℝ := 2 - 2 / p
    have hθ_mem : θ ∈ Icc (0 : ℝ) 1 :=
      ⟨by linarith [(div_le_iff₀ hp_pos).2 (by linarith : (2 : ℝ) ≤ 2 * p)],
       by linarith [(le_div_iff₀ hp_pos).2 (by linarith : (1 : ℝ) * p ≤ 2)]⟩
    have hpeq : 1 / p = (1 - θ) / 1 + θ / 2 := by dsimp only [θ]; ring
    let f_sf : SimpleFunc (Fin n) (K →L[ℂ] K) :=
      SimpleFunc.ofFinite fun j ↦ (r j).toContinuousLinearMap
    have hf_mem : f_sf ∈ finiteRankSimpleFuncs μ₁ K :=
      (mem_finiteRankSimpleFuncs_iff μ₁).2
        ⟨SimpleFunc.finMeasSupp_iff_support.2
          (lt_of_le_of_lt (measure_mono (Set.subset_univ _)) (measure_lt_top μ₁ Set.univ)),
         fun j ↦ Module.Finite.iff_fg.1 (hr_fin j)⟩
    have hinterp := schatten_bochner_riesz_thorin (M₁ := Fin n) (M₂ := Ω) (H := K)
      (μ₁ := μ₁) (μ₂ := μ₂)
      (p₀ := 1) (p₁ := 2) (q₀ := 2) (q₁ := 2) (a₀ := 1) (a₁ := 2) (b₀ := 1) (b₁ := 2)
      (p := p) (q := 2) (a := p) (b := p) (θ := θ) (C₀ := 1) (C₁ := 1)
      le_rfl one_le_two one_le_two one_le_two le_rfl one_le_two le_rfl one_le_two
      hp1 one_le_two hp1 hp1 hθ_mem (fun _ ↦ one_lt_two) (fun _ ↦ hp1_lt)
      hpeq (by ring) hpeq hpeq zero_le_one zero_le_one T_map hT_meas hT₀ hT₁ ⟨f_sf, hf_mem⟩
    rw [Real.one_rpow, Real.one_rpow, mul_one, ENNReal.ofReal_one, one_mul] at hinterp
    have hL : (∫⁻ y : Ω, (OperatorIdealFamily.schatten ℂ p hp1).gauge
          (T_map ⟨f_sf, hf_mem⟩ y) ^ (2 : ℝ) ∂μ₂) ^ (1 / (2 : ℝ)) =
        ENNReal.ofReal (complexGaussianSecondMoment r) := h_lintegral_carrier hp1 r
    have hR : (∫⁻ j : Fin n, (OperatorIdealFamily.schatten ℂ p hp1).gauge
          ((⟨f_sf, hf_mem⟩ : finiteRankSimpleFuncs μ₁ K).1 j) ^ p ∂μ₁) ^ (1 / p) =
        ENNReal.ofReal ((∑ j : Fin n, ‖r j‖ ^ p) ^ (1 / p)) := h_count hp1 r
    rw [hL, hR] at hinterp
    exact (ENNReal.ofReal_le_ofReal_iff
      (Real.rpow_nonneg (Finset.sum_nonneg fun j _ ↦ Real.rpow_nonneg (norm_nonneg _) p) _)).1
      hinterp
  -- Step 2: Density of finite-rank operators in `SchattenEnd ℂ K p hp1` along `k ↦ 1 / (k + 1)`.
  let rhs : ℝ → ℝ := fun ε ↦ (n : ℝ) * ε + (∑ j : Fin n, (‖x j‖ + ε) ^ p) ^ (1 / p)
  have hbound : ∀ ε > 0, complexGaussianSecondMoment x ≤ rhs ε := fun ε hε ↦ by
    have hex (j : Fin n) := (x j).exists_finiteRank_norm_sub_lt hε
    choose r hr_fin hr_lt using hex
    have hx_split : x = (x - r) + r := by ext j; simp
    have h1 : complexGaussianSecondMoment (x - r) ≤ (n : ℝ) * ε := by
      have ht1 :=
        (hasGaussianType_iff.1 (normedSpace_hasGaussianType_one (SchattenEnd ℂ K p hp1))).2
          n (x - r)
      simp only [one_mul, Real.rpow_one, div_one] at ht1
      exact ht1.trans ((Finset.sum_le_sum fun j _ ↦ (hr_lt j).le).trans (by simp))
    have h2 : complexGaussianSecondMoment r ≤ (∑ j : Fin n, (‖x j‖ + ε) ^ p) ^ (1 / p) := by
      refine (hfin_case r hr_fin).trans (Real.rpow_le_rpow
        (Finset.sum_nonneg fun j _ ↦ Real.rpow_nonneg (norm_nonneg _) p)
        (Finset.sum_le_sum fun j _ ↦ Real.rpow_le_rpow (norm_nonneg _) ?_ hp_pos.le)
        (one_div_nonneg.2 hp_pos.le))
      have htri : ‖r j‖ ≤ ‖x j‖ + ‖x j - r j‖ := by
        simpa [sub_eq_add_neg, add_comm] using norm_sub_le (x j) (x j - r j)
      linarith [hr_lt j]
    rw [hx_split]
    exact (complexGaussianSecondMoment_add_le (x - r) r).trans (add_le_add h1 h2)
  have hcont : Continuous rhs :=
    (continuous_const.mul continuous_id).add
      ((continuous_finsetSum _ fun j _ ↦
        (continuous_const.add continuous_id).rpow_const fun _ ↦ Or.inr hp_pos.le).rpow_const
        fun _ ↦ Or.inr (one_div_nonneg.2 hp_pos.le))
  have hrhs0 : rhs 0 = (∑ j : Fin n, ‖x j‖ ^ p) ^ (1 / p) := by simp [rhs]
  rw [← hrhs0]
  exact ge_of_tendsto ((hcont.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat)
    (.of_forall fun k : ℕ ↦ hbound (1 / ((k : ℝ) + 1)) (by positivity))

/-- **Gaussian cotype `p` (`2 ≤ p < ∞`) of Schatten classes.**
For every complete complex Hilbert space `K` and `2 ≤ p`, the Schatten class
`SchattenEnd ℂ K p (by linarith)` has Gaussian cotype `p` with sharp constant `1`. -/
theorem schatten_hasGaussianCotype_of_ge_two (K : Type*)
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {p : ℝ} (hp : 2 ≤ p) :
    HasGaussianCotype (SchattenEnd ℂ K p (by linarith)) p 1 := by
  have hp1 : 1 ≤ p := by linarith
  have hp_pos : 0 < p := by linarith
  refine hasGaussianCotype_iff.2 ⟨zero_le_one, fun n x ↦ ?_⟩
  rw [one_mul]
  rcases eq_or_lt_of_le hp with rfl | hp2_lt
  · have h1 := congrArg Real.sqrt (complexGaussianSecondMoment_schattenTwo x).symm
    rw [Real.sqrt_sq (complexGaussianSecondMoment_nonneg x), Real.sqrt_eq_rpow] at h1
    exact le_of_eq <| (congrArg (· ^ (1 / (2 : ℝ))) <|
      Finset.sum_congr rfl fun j _ ↦ Real.rpow_natCast ‖x j‖ 2).trans h1
  -- Case `2 < p`: dualize `schatten_hasGaussianType_of_le_two` at `p' = p / (p - 1) ∈ (1, 2)`.
  set p' : ℝ := p / (p - 1)
  have hp1_gt : 1 < p := by linarith
  have hp_conj : p.HolderConjugate p' := .conjExponent hp1_gt
  have hp'1 : 1 ≤ p' := hp_conj.symm.lt.le
  have hp'2 : p' ≤ 2 := by dsimp only [p']; rw [div_le_iff₀ (by linarith)]; linarith
  have hp'_pos : 0 < p' := zero_lt_one.trans_le hp'1
  have hp_inv_sum : 1 / p + 1 / p' = 1 := by
    simpa only [one_div] using hp_conj.inv_add_inv_eq_one
  -- Step 1: Finite-rank families via `exists_finiteRank_norming_schatten` + trace orthogonality.
  have hfin_case : ∀ r : Fin n → SchattenEnd ℂ K p hp1,
      (∀ j, Module.Finite ℂ (LinearMap.range ((r j).toContinuousLinearMap : K →ₗ[ℂ] K))) →
      (∑ j : Fin n, ‖r j‖ ^ p) ^ (1 / p) ≤ complexGaussianSecondMoment r := by
    intro r hr_fin
    set S : ℝ := ∑ j : Fin n, ‖r j‖ ^ p
    have hS_nn : 0 ≤ S := Finset.sum_nonneg fun j _ ↦ Real.rpow_nonneg (norm_nonneg _) p
    rcases eq_or_lt_of_le hS_nn with hS0 | hS_pos
    · rw [← hS0, Real.zero_rpow (one_div_pos.2 hp_pos).ne']
      exact complexGaussianSecondMoment_nonneg r
    have hnorming (j : Fin n) := exists_finiteRank_norming_schatten hp_conj (hr_fin j)
    choose A hA_fin hA_gauge hA_tr using hnorming
    let A_car (j : Fin n) : SchattenEnd ℂ K p' hp'1 :=
      ⟨A j, mem_schatten_of_finiteRank p' hp'1 (hA_fin j)⟩
    let y : Fin n → SchattenEnd ℂ K p' hp'1 := fun j ↦
      ((‖r j‖ ^ (p - 1) : ℝ) : ℂ) • A_car j
    have hy_sum_le : (∑ j : Fin n, ‖y j‖ ^ p') ^ (1 / p') ≤ S ^ (1 / p') := by
      refine Real.rpow_le_rpow
        (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) p')
        (Finset.sum_le_sum fun j _ ↦ ?_) (one_div_nonneg.2 hp'_pos.le)
      have hA_norm : ‖A_car j‖ ≤ 1 := by
        rw [SchattenSpace.norm_def]; exact hA_gauge j
      have hy_norm : ‖y j‖ ≤ ‖r j‖ ^ (p - 1) := by
        dsimp only [y]
        rw [norm_smul, Complex.norm_real,
          Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg (r j)) _)]
        exact mul_le_of_le_one_right (Real.rpow_nonneg (norm_nonneg (r j)) _) hA_norm
      calc ‖y j‖ ^ p'
          ≤ (‖r j‖ ^ (p - 1)) ^ p' := Real.rpow_le_rpow (norm_nonneg _) hy_norm hp'_pos.le
        _ = ‖r j‖ ^ p := by rw [← Real.rpow_mul (norm_nonneg _), hp_conj.sub_one_mul_conj]
    have hy_moment : complexGaussianSecondMoment y ≤ S ^ (1 / p') := by
      have ht := (hasGaussianType_iff.1 (schatten_hasGaussianType_of_le_two K hp'1 hp'2)).2 n y
      rw [one_mul] at ht; exact ht.trans hy_sum_le
    have htr_sum : (∑ j : Fin n,
          ((adjoint (y j).toContinuousLinearMap).comp
            (r j).toContinuousLinearMap).operatorTrace) = (S : ℂ) := by
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hclm : (y j).toContinuousLinearMap = ((‖r j‖ ^ (p - 1) : ℝ) : ℂ) • A j :=
        OperatorGauge.Carrier.toContinuousLinearMap_smul _ _
      rw [hclm, map_smulₛₗ, starRingEnd_apply, Complex.star_def, Complex.conj_ofReal,
        ContinuousLinearMap.smul_comp, ContinuousLinearMap.operatorTrace_smul, hA_tr j,
        ← SchattenSpace.norm_def (r j), ← Complex.ofReal_mul]
      congr 1
      rcases eq_or_lt_of_le (norm_nonneg (r j)) with hr0 | hr_pos
      · rw [← hr0, mul_zero, Real.zero_rpow hp_pos.ne']
      · rw [← Real.rpow_add_one hr_pos.ne', sub_add_cancel]
    set Ω := EuclideanSpace ℝ (Fin n × Fin 2)
    set μ := stdGaussian Ω
    let Y_fn : Ω → SchattenEnd ℂ K p' hp'1 := fun g ↦ ∑ j : Fin n, circGauss g j • y j
    let R_fn : Ω → SchattenEnd ℂ K p hp1 := fun g ↦ ∑ k : Fin n, circGauss g k • r k
    have hCS : S ≤ complexGaussianSecondMoment y * complexGaussianSecondMoment r := by
      obtain ⟨htr_int, hS_eq⟩ :=
        integrable_and_integral_operatorTrace_circGauss_sum hp1 hp'1 hp_inv_sum y r
      rw [htr_sum] at hS_eq
      have hnorm_S : S = ‖(S : ℂ)‖ := by rw [Complex.norm_real, Real.norm_of_nonneg hS_nn]
      rw [hnorm_S, ← hS_eq]
      refine (norm_integral_le_integral_norm _).trans ?_
      have hpt (g : Ω) :
          ‖((adjoint (Y_fn g).toContinuousLinearMap).comp
            (R_fn g).toContinuousLinearMap).operatorTrace‖ ≤ ‖Y_fn g‖ * ‖R_fn g‖ :=
        SchattenEnd.norm_operatorTrace_adjoint_comp_le hp_inv_sum (Y_fn g) (R_fn g)
      have hprod_int : Integrable (fun g : Ω ↦ ‖Y_fn g‖ * ‖R_fn g‖) μ := by
        have hmeas : AEStronglyMeasurable (fun g : Ω ↦ ‖Y_fn g‖ * ‖R_fn g‖) μ :=
          ((continuous_norm.comp (continuous_finsetSum _ fun j _ ↦
              (continuous_circGauss j).smul continuous_const)).mul
            (continuous_norm.comp (continuous_finsetSum _ fun k _ ↦
              (continuous_circGauss k).smul continuous_const))).aestronglyMeasurable
        refine ((integrable_norm_sq_circGauss_sum y).add
          (integrable_norm_sq_circGauss_sum r)).mono' hmeas (.of_forall fun g ↦ ?_)
        rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
        dsimp only [Y_fn, R_fn, Pi.add_apply]
        linarith [sq_nonneg (‖∑ j : Fin n, circGauss g j • y j‖ -
          ‖∑ k : Fin n, circGauss g k • r k‖),
          mul_nonneg (norm_nonneg (∑ j : Fin n, circGauss g j • y j))
            (norm_nonneg (∑ k : Fin n, circGauss g k • r k))]
      refine (integral_mono htr_int.norm hprod_int hpt).trans ?_
      -- Cauchy–Schwarz in `L²(μ)` via quadratic scaling `2 * t * a * b ≤ t² * a² + b²`.
      set My := complexGaussianSecondMoment y
      set Mr := complexGaussianSecondMoment r
      have hIy : ∫ g : Ω, ‖Y_fn g‖ ^ 2 ∂μ = My ^ 2 :=
        (complexGaussianSecondMoment_sq_eq_circGauss y).symm
      have hIr : ∫ g : Ω, ‖R_fn g‖ ^ 2 ∂μ = Mr ^ 2 :=
        (complexGaussianSecondMoment_sq_eq_circGauss r).symm
      have hquad : ∀ t : ℝ, 0 < t →
          ∫ g : Ω, ‖Y_fn g‖ * ‖R_fn g‖ ∂μ ≤ (t * My ^ 2 + t⁻¹ * Mr ^ 2) / 2 := fun t ht ↦ by
        have hrhs_int : Integrable (fun g : Ω ↦ (t * ‖Y_fn g‖ ^ 2 + t⁻¹ * ‖R_fn g‖ ^ 2) / 2) μ :=
          (((integrable_norm_sq_circGauss_sum y).const_mul t).add
            ((integrable_norm_sq_circGauss_sum r).const_mul t⁻¹)).div_const 2
        have hle := integral_mono hprod_int hrhs_int fun g ↦ by
          rw [le_div_iff₀ two_pos]
          have hdiv : 2 * t * (‖Y_fn g‖ * ‖R_fn g‖) ≤ t ^ 2 * ‖Y_fn g‖ ^ 2 + ‖R_fn g‖ ^ 2 := by
            linarith [sq_nonneg (t * ‖Y_fn g‖ - ‖R_fn g‖)]
          have hmul := mul_le_mul_of_nonneg_left hdiv (inv_nonneg.2 ht.le)
          have ht_ne : t ≠ 0 := ht.ne'
          calc ‖Y_fn g‖ * ‖R_fn g‖ * 2
              = t⁻¹ * (2 * t * (‖Y_fn g‖ * ‖R_fn g‖)) := by field_simp [ht_ne]
            _ ≤ t⁻¹ * (t ^ 2 * ‖Y_fn g‖ ^ 2 + ‖R_fn g‖ ^ 2) := hmul
            _ = t * ‖Y_fn g‖ ^ 2 + t⁻¹ * ‖R_fn g‖ ^ 2 := by field_simp [ht_ne]
        rw [integral_div, integral_add
            ((integrable_norm_sq_circGauss_sum y).const_mul t)
            ((integrable_norm_sq_circGauss_sum r).const_mul t⁻¹),
          integral_const_mul, integral_const_mul, hIy, hIr] at hle
        exact hle
      have hMy_nn : 0 ≤ My := complexGaussianSecondMoment_nonneg y
      have hMr_nn : 0 ≤ Mr := complexGaussianSecondMoment_nonneg r
      rcases eq_or_lt_of_le hMy_nn with hMy0 | hMy_pos
      · have h0 : ∫ g : Ω, ‖Y_fn g‖ * ‖R_fn g‖ ∂μ ≤ 0 :=
          le_of_forall_pos_le_add fun ε hε ↦ by
            have hq := hquad ((Mr ^ 2 + 1) / (2 * ε)) (by positivity)
            rw [← hMy0, zero_pow two_ne_zero, mul_zero, zero_add] at hq
            have hrew : ((Mr ^ 2 + 1) / (2 * ε))⁻¹ * Mr ^ 2 / 2 =
                ε * (Mr ^ 2 / (Mr ^ 2 + 1)) := by
              field_simp [hε.ne', show Mr ^ 2 + 1 ≠ 0 by positivity]
            have hle1 : ε * (Mr ^ 2 / (Mr ^ 2 + 1)) ≤ ε :=
              mul_le_of_le_one_right hε.le ((div_le_one (by positivity)).2 (by linarith))
            linarith [hq.trans_eq hrew]
        exact h0.trans (mul_nonneg hMy_nn hMr_nn)
      · rcases eq_or_lt_of_le hMr_nn with hMr0 | hMr_pos
        · have h0 : ∫ g : Ω, ‖Y_fn g‖ * ‖R_fn g‖ ∂μ ≤ 0 :=
            le_of_forall_pos_le_add fun ε hε ↦ by
              have hq := hquad (2 * ε / (My ^ 2 + 1)) (by positivity)
              rw [← hMr0, zero_pow two_ne_zero, mul_zero, add_zero] at hq
              have hrew : (2 * ε / (My ^ 2 + 1) * My ^ 2) / 2 =
                  ε * (My ^ 2 / (My ^ 2 + 1)) := by
                field_simp [show My ^ 2 + 1 ≠ 0 by positivity]
              have hle1 : ε * (My ^ 2 / (My ^ 2 + 1)) ≤ ε :=
                mul_le_of_le_one_right hε.le ((div_le_one (by positivity)).2 (by linarith))
              linarith [hq.trans_eq hrew]
          exact h0.trans (mul_nonneg hMy_nn hMr_nn)
        · refine (hquad (Mr / My) (div_pos hMr_pos hMy_pos)).trans_eq ?_
          field_simp [hMy_pos.ne', hMr_pos.ne']; ring
    have hS_le : S ^ (1 / p') * S ^ (1 / p) ≤ S ^ (1 / p') * complexGaussianSecondMoment r := by
      have hS_split : S ^ (1 / p') * S ^ (1 / p) = S := by
        rw [← Real.rpow_add hS_pos, add_comm, hp_inv_sum, Real.rpow_one]
      exact hS_split.trans_le
        (hCS.trans (mul_le_mul_of_nonneg_right hy_moment (complexGaussianSecondMoment_nonneg r)))
    exact le_of_mul_le_mul_left hS_le (Real.rpow_pos_of_pos hS_pos _)
  -- Step 2: Density of finite-rank operators in `SchattenEnd ℂ K p hp1` along `k ↦ 1 / (k + 1)`.
  let lhs : ℝ → ℝ := fun ε ↦
    (∑ j : Fin n, (max (‖x j‖ - ε) 0) ^ p) ^ (1 / p) - (n : ℝ) * ε
  have hbound : ∀ ε > 0, lhs ε ≤ complexGaussianSecondMoment x := fun ε hε ↦ by
    have hex (j : Fin n) := (x j).exists_finiteRank_norm_sub_lt hε
    choose r hr_fin hr_lt using hex
    have h1 : complexGaussianSecondMoment (x - r) ≤ (n : ℝ) * ε := by
      have ht1 :=
        (hasGaussianType_iff.1 (normedSpace_hasGaussianType_one (SchattenEnd ℂ K p hp1))).2
          n (x - r)
      simp only [one_mul, Real.rpow_one, div_one] at ht1
      exact ht1.trans ((Finset.sum_le_sum fun j _ ↦ (hr_lt j).le).trans (by simp))
    have htri_moment : complexGaussianSecondMoment r ≤
        complexGaussianSecondMoment x + (n : ℝ) * ε := by
      have hadd : x + -(x - r) = r := by ext j; simp
      calc complexGaussianSecondMoment r
          = complexGaussianSecondMoment (x + -(x - r)) := by rw [hadd]
        _ ≤ complexGaussianSecondMoment x + complexGaussianSecondMoment (-(x - r)) :=
            complexGaussianSecondMoment_add_le x (-(x - r))
        _ = complexGaussianSecondMoment x + complexGaussianSecondMoment (x - r) := by
            rw [complexGaussianSecondMoment_neg]
        _ ≤ complexGaussianSecondMoment x + (n : ℝ) * ε := add_le_add_right h1 _
    have hlow : (∑ j : Fin n, (max (‖x j‖ - ε) 0) ^ p) ^ (1 / p) ≤
        (∑ j : Fin n, ‖r j‖ ^ p) ^ (1 / p) := by
      refine Real.rpow_le_rpow
        (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (le_max_right _ _) p)
        (Finset.sum_le_sum fun j _ ↦ Real.rpow_le_rpow (le_max_right _ _) ?_ hp_pos.le)
        (one_div_nonneg.2 hp_pos.le)
      refine max_le ?_ (norm_nonneg _)
      have htri : ‖x j‖ ≤ ‖x j - r j‖ + ‖r j‖ := by
        simpa [sub_add_cancel] using norm_add_le (x j - r j) (r j)
      linarith [hr_lt j]
    linarith [hlow.trans ((hfin_case r hr_fin).trans htri_moment)]
  have hcont : Continuous lhs :=
    ((continuous_finsetSum _ fun j _ ↦
      ((continuous_const.sub continuous_id).max continuous_const).rpow_const
        fun _ ↦ Or.inr hp_pos.le).rpow_const fun _ ↦ Or.inr (one_div_nonneg.2 hp_pos.le)).sub
      (continuous_const.mul continuous_id)
  have hlhs0 : lhs 0 = (∑ j : Fin n, ‖x j‖ ^ p) ^ (1 / p) := by simp [lhs]
  rw [← hlhs0]
  exact le_of_tendsto ((hcont.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat)
    (.of_forall fun k : ℕ ↦ hbound (1 / ((k : ℝ) + 1)) (by positivity))

end SchattenTypeCotype

/-! ### Section 2: Finite-Rank Schatten Norm Comparison and Orthonormal Projections -/

section FiniteRankSchattenComparison

/-- **Finite-rank Schatten norm comparison.**
For `1 ≤ a ≤ b` and any bounded endomorphism `A : K →L[ℂ] K` with finite-dimensional range of
complex dimension at most `N`,
`‖A‖_{S^a} ≤ N ^ (1 / a - 1 / b) * ‖A‖_{S^b}` in `ℝ≥0∞`. -/
theorem gauge_schatten_le_rpow_finrank_mul {K : Type*}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) {N : ℕ} {A : K →L[ℂ] K}
    (hfin : Module.Finite ℂ (LinearMap.range (A : K →ₗ[ℂ] K)))
    (hrank : Module.finrank ℂ (LinearMap.range (A : K →ₗ[ℂ] K)) ≤ N) :
    (OperatorIdealFamily.schatten ℂ a ha).gauge A ≤
      ENNReal.ofReal ((N : ℝ) ^ (1 / a - 1 / b)) *
        (OperatorIdealFamily.schatten ℂ b (ha.trans hab)).gauge A := by
  have ha_pos : 0 < a := zero_lt_one.trans_le ha
  have hb : 1 ≤ b := ha.trans hab
  have hb_pos : 0 < b := zero_lt_one.trans_le hb
  rcases eq_or_lt_of_le hab with rfl | hab_lt
  · simp
  have hA_rank : (A : K →ₗ[ℂ] K).rank ≤ N :=
    (le_of_eq (Module.finrank_eq_rank ℂ (LinearMap.range (A : K →ₗ[ℂ] K))).symm).trans
      (by exact_mod_cast hrank)
  have htrunc : (∑' k : ℕ, (A.singularValue k : ℝ≥0∞) ^ a) =
      ∑ k ∈ Finset.range N, (A.singularValue k : ℝ≥0∞) ^ a :=
    tsum_eq_sum fun k hk ↦ by
      rw [ContinuousLinearMap.singularValue_eq_zero_of_rank_le
        (hA_rank.trans (by exact_mod_cast (show N ≤ k by simpa using hk)))]
      simp [ENNReal.zero_rpow_of_pos ha_pos]
  rw [OperatorIdealFamily.gauge_schatten, OperatorIdealFamily.gauge_schatten, htrunc]
  rcases eq_or_ne N 0 with rfl | hN_ne
  · rw [Finset.range_zero, Finset.sum_empty, ENNReal.zero_rpow_of_pos (one_div_pos.2 ha_pos)]
    exact bot_le
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.2 (Nat.pos_of_ne_zero hN_ne)
  set r : ℝ := b / a
  have hr_gt1 : 1 < r := (one_lt_div ha_pos).2 hab_lt
  set r' : ℝ := r / (r - 1)
  have hconj : r.HolderConjugate r' := .conjExponent hr_gt1
  have hholder := ENNReal.inner_le_Lp_mul_Lq (Finset.range N)
    (fun k ↦ (A.singularValue k : ℝ≥0∞) ^ a) (fun _ ↦ 1) hconj
  have hsum_f : (∑ k ∈ Finset.range N, ((A.singularValue k : ℝ≥0∞) ^ a) ^ r) =
      ∑ k ∈ Finset.range N, (A.singularValue k : ℝ≥0∞) ^ b :=
    Finset.sum_congr rfl fun k _ ↦ by
      rw [← ENNReal.rpow_mul]; congr 1; dsimp only [r]; exact mul_div_cancel₀ b ha_pos.ne'
  have hsum_g : (∑ _k ∈ Finset.range N, (1 : ℝ≥0∞) ^ r') ^ (1 / r') =
      ENNReal.ofReal ((N : ℝ) ^ (1 / r')) := by
    simp only [ENNReal.one_rpow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
      ← ENNReal.ofReal_natCast,
      ENNReal.ofReal_rpow_of_nonneg hN_pos.le (one_div_nonneg.2 hconj.symm.pos.le)]
  have hlhs : (∑ k ∈ Finset.range N, (A.singularValue k : ℝ≥0∞) ^ a * 1) =
      ∑ k ∈ Finset.range N, (A.singularValue k : ℝ≥0∞) ^ a :=
    Finset.sum_congr rfl fun _ _ ↦ mul_one _
  rw [hlhs, hsum_f, hsum_g, mul_comm] at hholder
  have hexp_N : (1 / r') * (1 / a) = 1 / a - 1 / b := by
    have h1r' : 1 / r' = 1 - a / b := by
      have hinv : 1 / r + 1 / r' = 1 := by simpa only [one_div] using hconj.inv_add_inv_eq_one
      have h1r : 1 / r = a / b := by dsimp only [r]; rw [one_div_div]
      linarith
    rw [h1r']; field_simp [ha_pos.ne', hb_pos.ne']
  have hexp_A : (1 / r) * (1 / a) = 1 / b := by
    dsimp only [r]; field_simp [ha_pos.ne', hb_pos.ne']
  calc (∑ k ∈ Finset.range N, (A.singularValue k : ℝ≥0∞) ^ a) ^ (1 / a)
      ≤ (ENNReal.ofReal ((N : ℝ) ^ (1 / r')) *
          (∑ k ∈ Finset.range N, (A.singularValue k : ℝ≥0∞) ^ b) ^ (1 / r)) ^ (1 / a) :=
        ENNReal.rpow_le_rpow hholder (one_div_nonneg.2 ha_pos.le)
    _ = ENNReal.ofReal ((N : ℝ) ^ (1 / a - 1 / b)) *
          (∑ k ∈ Finset.range N, (A.singularValue k : ℝ≥0∞) ^ b) ^ (1 / b) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.2 ha_pos.le),
          ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hN_pos.le _) (one_div_nonneg.2 ha_pos.le),
          ← Real.rpow_mul hN_pos.le, hexp_N, ← ENNReal.rpow_mul, hexp_A]
    _ ≤ ENNReal.ofReal ((N : ℝ) ^ (1 / a - 1 / b)) *
          (∑' k : ℕ, (A.singularValue k : ℝ≥0∞) ^ b) ^ (1 / b) :=
        mul_le_mul_of_nonneg_left
          (ENNReal.rpow_le_rpow (sum_le_tsum (Finset.range N))
            (one_div_nonneg.2 hb_pos.le))
          bot_le

/-- **Exact Schatten `a`-gauge of a sum of orthogonal rank-one projections.**
For any orthonormal family `e : Fin N → K` and `1 ≤ a`, each rank-one projection
`P_j = (innerSL ℂ (e j)).smulRight (e j)` has Schatten `a`-gauge `1`, and their sum has
Schatten `a`-gauge `ENNReal.ofReal ((N : ℝ) ^ (1 / a))`. -/
theorem gauge_schatten_diagonal_orthonormal {K : Type*}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {a : ℝ} (ha : 1 ≤ a) {N : ℕ} {e : Fin N → K} (he : Orthonormal ℂ e) :
    (∀ j : Fin N,
        (OperatorIdealFamily.schatten ℂ a ha).gauge ((innerSL ℂ (e j)).smulRight (e j)) = 1) ∧
      (OperatorIdealFamily.schatten ℂ a ha).gauge
        (∑ j : Fin N, (innerSL ℂ (e j)).smulRight (e j)) =
      ENNReal.ofReal ((N : ℝ) ^ (1 / a)) := by
  have ha_pos : 0 < a := zero_lt_one.trans_le ha
  refine ⟨fun j ↦ ?_, ?_⟩
  · rw [gauge_schatten_smulRight, ← ofReal_norm, he.1 j, ENNReal.ofReal_one, one_mul]
  · have hproj_eq : (∑ j : Fin N, (innerSL ℂ (e j)).smulRight (e j)) =
        ∑ j : Fin N, (1 : ℂ) • rankOne ℂ (e j) (e j) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ext x; simp [rankOne_apply]
    rw [hproj_eq, gauge_schatten_sum_rankOne a ha he he (fun _ ↦ (1 : ℂ))]
    simp only [eNorm_one, ENNReal.one_rpow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, ← ENNReal.ofReal_natCast,
      ENNReal.ofReal_rpow_of_nonneg (Nat.cast_nonneg N) (one_div_nonneg.2 ha_pos.le)]

/-- **Exact Schatten `a`-norm of orthogonal rank-one projections in `SchattenEnd ℂ K a ha`.**
For any orthonormal family `e : Fin N → K` and `1 ≤ a`, each rank-one projection
`P_j = SchattenSpace.rankOne (𝕜 := ℂ) a ha (e j) (e j)` satisfies `‖P_j‖ = 1`, and
`‖∑ j : Fin N, P_j‖ = (N : ℝ) ^ (1 / a)`. -/
theorem norm_schattenEnd_diagonal_orthonormal {K : Type*}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {a : ℝ} (ha : 1 ≤ a) {N : ℕ} {e : Fin N → K} (he : Orthonormal ℂ e) :
    (∀ j : Fin N, ‖SchattenSpace.rankOne (𝕜 := ℂ) a ha (e j) (e j)‖ = 1) ∧
      ‖∑ j : Fin N, SchattenSpace.rankOne (𝕜 := ℂ) a ha (e j) (e j)‖ = (N : ℝ) ^ (1 / a) := by
  refine ⟨fun j ↦ by rw [SchattenSpace.norm_rankOne, he.1 j, one_mul], ?_⟩
  rw [SchattenSpace.norm_def, toCLM_finset_sum]
  simp_rw [SchattenSpace.toContinuousLinearMap_rankOne]
  rw [(gauge_schatten_diagonal_orthonormal ha he).2,
    ENNReal.toReal_ofReal (Real.rpow_nonneg (Nat.cast_nonneg N) _)]

end FiniteRankSchattenComparison

end TauCeti
