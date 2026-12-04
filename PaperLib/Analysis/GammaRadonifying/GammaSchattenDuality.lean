/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.GammaRadonifying.NoncommutativeKhintchine
public import PaperLib.Analysis.GammaRadonifying.SchattenDuality
public import PaperLib.Analysis.GammaRadonifying.SchattenKConvexity

import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# Finite-Sequence and Topological Trace Duality for `γ(H, S_p(K))`

This module deduces finite-sequence Gaussian trace duality
(`TauCeti.complexGaussianSecondMoment_le_mul_sSup_tracePairing`) from Pisier's theorem
(`TauCeti.schatten_hasGaussianKConvexity`), defines the bounded sesquilinear trace pairing
`TauCeti.gammaSchattenTracePairing` on `GammaRadonifying H (SchattenEnd ℂ K q hq)` and
`GammaRadonifying H (SchattenEnd ℂ K p hp)`, and establishes the full topological trace duality
`γ(H, S_p(K))* ≅ γ(H, S_q(K))` (`TauCeti.existsUnique_gammaSchattenTracePairing_representation`)
with equivalence constant depending only on `p`, uniformly across all complex Hilbert spaces `H`
and `K`.

## Main declarations

* `TauCeti.complexGaussianSecondMoment_le_mul_sSup_tracePairing`: finite-sequence Gaussian trace
  duality for `SchattenEnd ℂ K p` against `SchattenEnd ℂ K q` (`1 < p < ∞`, `1 / p + 1 / q = 1`)
  with constant `K_p > 0` depending only on `p`.
* `TauCeti.gammaSchattenTracePairing`, `TauCeti.gammaSchattenTracePairingCLM`,
  `TauCeti.norm_gammaSchattenTracePairing_le`, `TauCeti.gammaSchattenTracePairing_rankOne_left`,
  `TauCeti.gammaSchattenTracePairing_rankOne`, `TauCeti.gammaSchattenTracePairing_rankOne_right`,
  `TauCeti.gammaSchattenTracePairing_sum_rankOne_left`,
  `TauCeti.gammaSchattenTracePairing_sum_rankOne_orthonormal`,
  `TauCeti.gammaSchattenTracePairing_eq_iff_left`: bounded sesquilinear trace pairing on
  `GammaRadonifying H (SchattenEnd ℂ K q hq) × GammaRadonifying H (SchattenEnd ℂ K p hp)` with
  norm bound `‖gammaSchattenTracePairing hpq S T‖ ≤ ‖S‖ * ‖T‖`.
* `TauCeti.existsUnique_gammaSchattenTracePairing_representation`: full Riesz–trace representation
  and norm equivalence (`‖Λ‖ ≤ ‖S‖ ≤ K_p * ‖Λ‖`, `K_p > 0` depending only on `p`) for continuous
  linear functionals `Λ : GammaRadonifying H (SchattenEnd ℂ K p hp) →L[ℂ] ℂ`.
-/

public section

noncomputable section

open Complex ContinuousLinearMap Filter Finset InnerProductSpace MeasureTheory ProbabilityTheory
  Real Set
open scoped BigOperators ComplexConjugate ENNReal InnerProductSpace NNReal Topology

namespace TauCeti

/-! ### Section 1: Finite-Sequence Gaussian Trace Duality -/

section FiniteSequenceTraceDuality

private lemma toCLM_sum_gsd {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] {p : ℝ} {hp : 1 ≤ p} {ι : Type*} (s : Finset ι)
    (f : ι → SchattenEnd ℂ K p hp) :
    (∑ i ∈ s, f i).toContinuousLinearMap = ∑ i ∈ s, (f i).toContinuousLinearMap := by
  rw [← OperatorGauge.Carrier.toContinuousLinearMapL_apply, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ OperatorGauge.Carrier.toContinuousLinearMapL_apply (f i)

private lemma memLp_circGauss_sum_gsd {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] (x : Fin n → E) :
    MemLp (fun g : EuclideanSpace ℝ (Fin n × Fin 2) ↦ ∑ j : Fin n, circGauss g j • x j) 2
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
  exact L.comp_memLp' (IsGaussian.memLp_id _ 2 (by simp))

private lemma complexGaussianSecondMoment_eq_sqrt_L2_gsd {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] (x : Fin n → E) :
    complexGaussianSecondMoment x =
      √(∫ g : EuclideanSpace ℝ (Fin n × Fin 2), ‖∑ j : Fin n, circGauss g j • x j‖ ^ 2
        ∂stdGaussian (EuclideanSpace ℝ (Fin n × Fin 2))) := by
  have hsq := complexGaussianSecondMoment_sq x
  simp_rw [← circGauss_def] at hsq
  rw [← hsq, Real.sqrt_sq (complexGaussianSecondMoment_nonneg x)]

private lemma memLp_simpleFunc_stdGaussian_gsd {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    (f : SimpleFunc (EuclideanSpace ℝ (Fin n × Fin 2)) E) :
    MemLp f 2 (stdGaussian (EuclideanSpace ℝ (Fin n × Fin 2))) :=
  (SimpleFunc.memLp_iff_finMeasSupp two_ne_zero ENNReal.ofNat_ne_top).2
    (SimpleFunc.finMeasSupp_iff_support.2
      (lt_of_le_of_lt (measure_mono (Set.subset_univ _)) (measure_lt_top _ _)))

private lemma norm_integral_operatorTrace_symm_gsd {α K : Type*} [MeasurableSpace α]
    {μ : Measure α} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {p q : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q) (hpq : 1 / p + 1 / q = 1)
    {Y : α → SchattenEnd ℂ K p hp} {F : α → SchattenEnd ℂ K q hq}
    (hY : MemLp Y 2 μ) (hF : MemLp F 2 μ) :
    ‖∫ g, ((adjoint (Y g).toContinuousLinearMap).comp
        (F g).toContinuousLinearMap).operatorTrace ∂μ‖ =
      ‖∫ g, ((adjoint (F g).toContinuousLinearMap).comp
        (Y g).toContinuousLinearMap).operatorTrace ∂μ‖ := by
  have hInt := (integrable_and_norm_integral_operatorTrace_le_L2 hp hq hpq hF hY).1
  have hconj := (Complex.conjCLE.toContinuousLinearMap).integral_comp_comm hInt
  simp only [ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply] at hconj
  have hpt (g : α) :
      conj (((adjoint (F g).toContinuousLinearMap).comp
          (Y g).toContinuousLinearMap).operatorTrace) =
        ((adjoint (Y g).toContinuousLinearMap).comp
          (F g).toContinuousLinearMap).operatorTrace := by
    rw [← Complex.star_def, ← ContinuousLinearMap.operatorTrace_adjoint, adjoint_comp,
      adjoint_adjoint]
  simp_rw [hpt] at hconj
  rw [hconj, Complex.norm_conj]

private lemma integral_operatorTrace_circGauss_sum_gsd {K : Type*}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {p q : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q) (hpq : 1 / p + 1 / q = 1)
    {n : ℕ} (y : Fin n → SchattenEnd ℂ K q hq) (x : Fin n → SchattenEnd ℂ K p hp) :
    ∫ g : EuclideanSpace ℝ (Fin n × Fin 2),
        ((adjoint (∑ j : Fin n, circGauss g j • y j).toContinuousLinearMap).comp
          (∑ k : Fin n, circGauss g k • x k).toContinuousLinearMap).operatorTrace
        ∂stdGaussian (EuclideanSpace ℝ (Fin n × Fin 2)) =
      ∑ j : Fin n,
        ((adjoint (y j).toContinuousLinearMap).comp (x j).toContinuousLinearMap).operatorTrace := by
  set Ω := EuclideanSpace ℝ (Fin n × Fin 2)
  set μ := stdGaussian Ω
  have htc (j k : Fin n) :
      (adjoint (y j).toContinuousLinearMap).comp (x k).toContinuousLinearMap ∈
        ((OperatorIdealFamily.traceClass ℂ).operatorGauge K K).finiteSubmodule :=
    adjoint_comp_mem_traceClass_of_holder hp hq hpq
      (y j).mem_finiteSubmodule (x k).mem_finiteSubmodule
  let b₀ := (exists_hilbertBasis ℂ K).choose_spec.choose
  have hexp (g : Ω) :
      ((adjoint (∑ j : Fin n, circGauss g j • y j).toContinuousLinearMap).comp
        (∑ k : Fin n, circGauss g k • x k).toContinuousLinearMap).operatorTrace =
      ∑ r : Fin n × Fin n, (conj (circGauss g r.1) * circGauss g r.2) *
        ((adjoint (y r.1).toContinuousLinearMap).comp
          (x r.2).toContinuousLinearMap).operatorTrace := by
    have hprod :
        (adjoint (∑ j : Fin n, circGauss g j • y j).toContinuousLinearMap).comp
          (∑ k : Fin n, circGauss g k • x k).toContinuousLinearMap =
        ∑ r : Fin n × Fin n, (conj (circGauss g r.1) * circGauss g r.2) •
          ((adjoint (y r.1).toContinuousLinearMap).comp (x r.2).toContinuousLinearMap) := by
      rw [toCLM_sum_gsd, toCLM_sum_gsd, map_sum, Fintype.sum_prod_type]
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
      Complex.conjCLE.toContinuousLinearMap.comp_memLp' (memLp_circGauss r.1 2 (by simp))
    exact (hconj.integrable_mul (memLp_circGauss r.2 2 (by simp))).mul_const _
  simp_rw [hexp]
  rw [integral_finsetSum _ fun r _ ↦ hint r, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_eq_single j]
  · rw [integral_mul_const, integral_conj_circGauss_mul, ite_eq_left rfl, one_mul]
  · intro k _ hkj
    rw [integral_mul_const, integral_conj_circGauss_mul, ite_eq_right hkj.symm, zero_mul]
  · intro hj; exact absurd (Finset.mem_univ j) hj

/-- **Finite-sequence Gaussian trace duality (`thm:gr-gamma-schatten-duality`):**
for `1 < p < ∞` and `1 / p + 1 / q = 1`, there exists `K_p > 0` depending **only** on `p` (uniform
across all complete complex Hilbert spaces `H`) such that every finite sequence
`x : Fin n → SchattenEnd ℂ H p hp` satisfies
`complexGaussianSecondMoment x ≤ K_p * sSup {‖∑ j, tr((y j)† (x j))‖ | γ₂(y) ≤ 1}`. -/
theorem complexGaussianSecondMoment_le_mul_sSup_tracePairing
    {p q : ℝ} (hp1 : 1 < p) {hp : 1 ≤ p} {hq : 1 ≤ q} (hpq : 1 / p + 1 / q = 1) :
    ∃ K_p > 0, ∀ (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (n : ℕ) (x : Fin n → SchattenEnd ℂ H p hp),
      complexGaussianSecondMoment x ≤
        K_p * sSup {t : ℝ | ∃ y : Fin n → SchattenEnd ℂ H q hq,
          complexGaussianSecondMoment y ≤ 1 ∧
          t = ‖∑ j : Fin n,
            ((adjoint (y j).toContinuousLinearMap).comp
              (x j).toContinuousLinearMap).operatorTrace‖} := by
  have hpq_hc : p.HolderConjugate q :=
    (Real.holderConjugate_iff).2 ⟨hp1, by simpa only [one_div] using hpq⟩
  have hq1 : 1 < q := hpq_hc.symm.lt
  obtain ⟨K_q, hKq_pos, hKconv⟩ := schatten_hasGaussianKConvexity hq1
  refine ⟨K_q, hKq_pos, fun H _ _ _ n x ↦ ?_⟩
  classical
  let Ω := EuclideanSpace ℝ (Fin n × Fin 2)
  let μ := stdGaussian Ω
  let F : Ω → SchattenEnd ℂ H p hp := fun g ↦ ∑ j : Fin n, circGauss g j • x j
  have hF_mem : MemLp F 2 μ := memLp_circGauss_sum_gsd x
  let S_set : Set ℝ :=
    {t : ℝ | ∃ y : Fin n → SchattenEnd ℂ H q hq,
      complexGaussianSecondMoment y ≤ 1 ∧
      t = ‖∑ j : Fin n,
        ((adjoint (y j).toContinuousLinearMap).comp (x j).toContinuousLinearMap).operatorTrace‖}
  have hS_bdd : BddAbove S_set := by
    refine ⟨complexGaussianSecondMoment x, ?_⟩
    rintro _ ⟨y, hy_le, rfl⟩
    rw [← integral_operatorTrace_circGauss_sum_gsd hp hq hpq y x]
    have hbd := norm_integral_operatorTrace_le_L2 hp hq hpq (memLp_circGauss_sum_gsd y) hF_mem
    rw [← complexGaussianSecondMoment_eq_sqrt_L2_gsd y,
      ← complexGaussianSecondMoment_eq_sqrt_L2_gsd x] at hbd
    exact hbd.trans (mul_le_of_le_one_left (complexGaussianSecondMoment_nonneg x) hy_le)
  have hsSup_nn : 0 ≤ sSup S_set := by
    refine le_csSup hS_bdd ⟨0, ?_, ?_⟩
    · simp [complexGaussianSecondMoment_zero]
    · simp only [Pi.zero_apply, OperatorGauge.Carrier.toContinuousLinearMap_zero, map_zero,
        zero_comp, ContinuousLinearMap.operatorTrace_zero, Finset.sum_const_zero, norm_zero]
  rw [complexGaussianSecondMoment_eq_sqrt_L2_gsd x]
  refine norm_L2_schatten_le_of_trace_pairing (hpq := hpq_hc.symm) hF_mem
    (mul_nonneg hKq_pos.le hsSup_nn) fun U ↦ ?_
  let U_car : SimpleFunc Ω (SchattenEnd ℂ H q hq) := U.1.map fun B ↦
    if hB : B ∈ U.1.range then
      ⟨B, mem_schatten_of_finiteRank q hq (by
        obtain ⟨g₀, rfl⟩ := SimpleFunc.mem_range.1 hB
        exact Module.Finite.iff_fg.2 (((mem_finiteRankSimpleFuncs_iff μ).1 U.2).2 g₀))⟩
    else 0
  have hU_mem : MemLp U_car 2 μ := memLp_simpleFunc_stdGaussian_gsd U_car
  have hU_clm (g : Ω) : (U_car g).toContinuousLinearMap = U.1 g := by
    simp only [U_car, SimpleFunc.map_apply, dite_eq_left (U.1.mem_range_self g)]
  have hLU_goal :
      √(∫ g, ((OperatorIdealFamily.schatten ℂ q hq).gauge
        (U_car g).toContinuousLinearMap).toReal ^ 2 ∂μ) =
      √(∫ g, ‖U_car g‖ ^ 2 ∂μ) := by
    congr 1
    exact integral_congr_ae (.of_forall fun g ↦ by dsimp only; rw [SchattenSpace.norm_def])
  simp_rw [← hU_clm]
  rw [norm_integral_operatorTrace_symm_gsd hp hq hpq hF_mem hU_mem]
  rcases eq_or_lt_of_le (Real.sqrt_nonneg (∫ g, ‖U_car g‖ ^ 2 ∂μ)) with hL0 | hL_pos
  · have hU_ae0 : U_car =ᵐ[μ] 0 := by
      have hint_U : Integrable (fun g ↦ ‖U_car g‖ ^ 2) μ := hU_mem.integrable_norm_pow two_ne_zero
      have hsq0 : ∫ g, ‖U_car g‖ ^ 2 ∂μ = 0 := by
        have := congrArg (· ^ 2) hL0.symm
        rwa [Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _), zero_pow two_ne_zero] at this
      have hae := (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hint_U).1 hsq0
      filter_upwards [hae] with g hg
      exact norm_eq_zero.1 (sq_eq_zero_iff.1 hg)
    have htr0 : (fun g ↦ ((adjoint (U_car g).toContinuousLinearMap).comp
        (F g).toContinuousLinearMap).operatorTrace) =ᵐ[μ] fun _ ↦ (0 : ℂ) := by
      filter_upwards [hU_ae0] with g hg
      have hg0 : U_car g = 0 := hg
      change ((adjoint (U_car g).toContinuousLinearMap).comp
        (F g).toContinuousLinearMap).operatorTrace = (0 : ℂ)
      rw [hg0, OperatorGauge.Carrier.toContinuousLinearMap_zero, map_zero, zero_comp,
        ContinuousLinearMap.operatorTrace_zero]
    rw [integral_congr_ae htr0, integral_zero, norm_zero, hLU_goal, ← hL0, mul_zero]
  · let y₀ (j : Fin n) : SchattenEnd ℂ H q hq := ∫ g, conj (circGauss g j) • U_car g ∂μ
    have hy₀_bound : complexGaussianSecondMoment y₀ ≤ K_q * √(∫ g, ‖U_car g‖ ^ 2 ∂μ) :=
      (hasGaussianKConvexity_iff.1 (hKconv H)).2 n U_car hU_mem
    have hcirc_mem (j : Fin n) : MemLp (fun g : Ω ↦ conj (circGauss g j)) 2 μ :=
      Complex.conjCLE.toContinuousLinearMap.comp_memLp' (memLp_circGauss j 2 (by simp))
    have hy₀_clm (j : Fin n) :
        (y₀ j).toContinuousLinearMap = ∫ g, conj (circGauss g j) • U.1 g ∂μ := by
      have hint : Integrable (fun g ↦ conj (circGauss g j) • U_car g) μ :=
        ((hcirc_mem j).norm.integrable_mul hU_mem.norm).mono'
          ((hcirc_mem j).aestronglyMeasurable.smul hU_mem.aestronglyMeasurable)
          (.of_forall fun _ ↦ (norm_smul _ _).le)
      have hcomm := (OperatorGauge.Carrier.toContinuousLinearMapL
        ((OperatorIdealFamily.schatten ℂ q hq).operatorGauge H H)).integral_comp_comm hint
      simp only [OperatorGauge.Carrier.toContinuousLinearMapL_apply] at hcomm
      dsimp only [y₀]; rw [← hcomm]
      exact integral_congr_ae (.of_forall fun g ↦
        (OperatorGauge.Carrier.toContinuousLinearMap_smul (conj (circGauss g j)) (U_car g)).trans
          (by rw [hU_clm g]))
    have htr_id :
        ∫ g, ((adjoint (U_car g).toContinuousLinearMap).comp
            (F g).toContinuousLinearMap).operatorTrace ∂μ =
          ∑ j : Fin n, ((adjoint (y₀ j).toContinuousLinearMap).comp
            (x j).toContinuousLinearMap).operatorTrace := by
      let b₀ := (exists_hilbertBasis ℂ H).choose_spec.choose
      have htc_Bx (B : H →L[ℂ] H) (hB : B ∈ U.1.range) (j : Fin n) :
          (adjoint B).comp (x j).toContinuousLinearMap ∈
            ((OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule := by
        obtain ⟨g₀, rfl⟩ := SimpleFunc.mem_range.1 hB
        exact adjoint_comp_mem_traceClass_of_holder hp hq hpq
          (mem_schatten_of_finiteRank q hq
            (Module.Finite.iff_fg.2 (((mem_finiteRankSimpleFuncs_iff μ).1 U.2).2 g₀)))
          (x j).mem_finiteSubmodule
      have hU_sum (g : Ω) : U.1 g =
          ∑ B ∈ U.1.range, ((U.1 ⁻¹' {B}).indicator (fun _ ↦ (1 : ℂ)) g) • B := by
        rw [Finset.sum_eq_single (U.1 g)]
        · rw [Set.indicator_of_mem rfl, one_smul]
        · intro B _ hne
          rw [Set.indicator_of_notMem (show g ∉ U.1 ⁻¹' {B} from fun h ↦ hne h.symm), zero_smul]
        · intro h; exact absurd (U.1.mem_range_self g) h
      have hpt (g : Ω) :
          ((adjoint (U_car g).toContinuousLinearMap).comp
              (F g).toContinuousLinearMap).operatorTrace =
            ∑ B ∈ U.1.range, ∑ j : Fin n,
              (((U.1 ⁻¹' {B}).indicator (fun _ ↦ (1 : ℂ)) g) * circGauss g j) *
                ((adjoint B).comp (x j).toContinuousLinearMap).operatorTrace := by
        rw [hU_clm g, hU_sum g]
        dsimp only [F]; rw [toCLM_sum_gsd, map_sum]
        have hadj_sum :
            (∑ B ∈ U.1.range, adjoint (((U.1 ⁻¹' {B}).indicator (fun _ ↦ (1 : ℂ)) g) • B)) =
              ∑ B ∈ U.1.range, ((U.1 ⁻¹' {B}).indicator (fun _ ↦ (1 : ℂ)) g) • adjoint B := by
          refine Finset.sum_congr rfl fun B _ ↦ ?_
          rw [map_smulₛₗ, starRingEnd_apply, Complex.star_def]
          congr 1
          by_cases h : g ∈ U.1 ⁻¹' {B} <;> simp [h]
        rw [hadj_sum]
        have hprod :
            (∑ B ∈ U.1.range, ((U.1 ⁻¹' {B}).indicator (fun _ ↦ (1 : ℂ)) g) • adjoint B).comp
                (∑ j : Fin n, (circGauss g j • x j).toContinuousLinearMap) =
              ∑ B ∈ U.1.range, ∑ j : Fin n,
                (((U.1 ⁻¹' {B}).indicator (fun _ ↦ (1 : ℂ)) g) * circGauss g j) •
                  ((adjoint B).comp (x j).toContinuousLinearMap) := by
          ext v
          simp only [OperatorGauge.Carrier.toContinuousLinearMap_smul, sum_apply, smul_apply,
            comp_apply, map_sum, map_smul, Finset.smul_sum, smul_smul]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun B _ ↦ Finset.sum_congr rfl fun j _ ↦ by
            congr 1; ring
        rw [hprod, ContinuousLinearMap.operatorTrace_finset_sum]
        · refine Finset.sum_congr rfl fun B hB ↦ ?_
          rw [ContinuousLinearMap.operatorTrace_finset_sum]
          · exact Finset.sum_congr rfl fun j _ ↦ ContinuousLinearMap.operatorTrace_smul _ _
          · intro j _
            exact ContinuousLinearMap.hasSummableDiagonalTrace_of_mem_traceClass
              (Submodule.smul_mem _ _ (htc_Bx B hB j)) b₀
        · intro B hB
          exact ContinuousLinearMap.hasSummableDiagonalTrace_of_mem_traceClass
            (Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (htc_Bx B hB j)) b₀
      have hint_ind (B : H →L[ℂ] H) (j : Fin n) :
          Integrable (fun g : Ω ↦
            ((U.1 ⁻¹' {B}).indicator (fun _ ↦ (1 : ℂ)) g) * circGauss g j) μ := by
        have hm : Measurable fun g : Ω ↦ (U.1 ⁻¹' {B}).indicator (fun _ ↦ (1 : ℂ)) g :=
          measurable_const.indicator (U.1.measurableSet_fiber B)
        refine ((memLp_circGauss j 2 (by simp)).integrable one_le_two).norm.mono'
          (hm.aestronglyMeasurable.mul (memLp_circGauss j 2 (by simp)).aestronglyMeasurable)
          (.of_forall fun g ↦ ?_)
        change ‖(U.1 ⁻¹' {B}).indicator (fun _ ↦ (1 : ℂ)) g * circGauss g j‖ ≤ _
        rw [norm_mul]; by_cases h : g ∈ U.1 ⁻¹' {B} <;> simp [h]
      have hy₀_sum (j : Fin n) :
          (y₀ j).toContinuousLinearMap =
            ∑ B ∈ U.1.range,
              (∫ g, (conj (circGauss g j) *
                (U.1 ⁻¹' {B}).indicator (fun _ ↦ (1 : ℂ)) g) ∂μ) • B := by
        rw [hy₀_clm j]
        have hint_B (B : H →L[ℂ] H) :
            Integrable (fun g : Ω ↦
              (conj (circGauss g j) *
                (U.1 ⁻¹' {B}).indicator (fun _ ↦ (1 : ℂ)) g) • B) μ := by
          have hm : Measurable fun g : Ω ↦ (U.1 ⁻¹' {B}).indicator (fun _ ↦ (1 : ℂ)) g :=
            measurable_const.indicator (U.1.measurableSet_fiber B)
          refine (((hcirc_mem j).integrable one_le_two).norm.mono'
            ((hcirc_mem j).aestronglyMeasurable.mul hm.aestronglyMeasurable)
            (.of_forall fun g ↦ ?_)).smul_const B
          change ‖conj (circGauss g j) * (U.1 ⁻¹' {B}).indicator (fun _ ↦ (1 : ℂ)) g‖ ≤ _
          rw [norm_mul]; by_cases h : g ∈ U.1 ⁻¹' {B} <;> simp [h]
        have hpt_y (g : Ω) : conj (circGauss g j) • U.1 g =
            ∑ B ∈ U.1.range,
              (conj (circGauss g j) * (U.1 ⁻¹' {B}).indicator (fun _ ↦ (1 : ℂ)) g) • B := by
          conv_lhs => rw [hU_sum g]
          rw [Finset.smul_sum]
          exact Finset.sum_congr rfl fun B _ ↦ by rw [smul_smul]
        simp_rw [hpt_y]
        rw [integral_finsetSum _ fun B _ ↦ hint_B B]
        exact Finset.sum_congr rfl fun B _ ↦ integral_smul_const _ B
      have hrhs_exp :
          ∑ j : Fin n, ((adjoint (y₀ j).toContinuousLinearMap).comp
              (x j).toContinuousLinearMap).operatorTrace =
            ∑ B ∈ U.1.range, ∑ j : Fin n,
              (∫ g, (U.1 ⁻¹' {B}).indicator (fun _ ↦ (1 : ℂ)) g * circGauss g j ∂μ) *
                ((adjoint B).comp (x j).toContinuousLinearMap).operatorTrace := by
        rw [Finset.sum_comm]
        simp_rw [hy₀_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hcomp :
            (adjoint (∑ B ∈ U.1.range,
                (∫ g, conj (circGauss g j) *
                  (U.1 ⁻¹' {B}).indicator (fun _ ↦ (1 : ℂ)) g ∂μ) • B)).comp
              (x j).toContinuousLinearMap =
            ∑ B ∈ U.1.range,
              (∫ g, (U.1 ⁻¹' {B}).indicator (fun _ ↦ (1 : ℂ)) g * circGauss g j ∂μ) •
                ((adjoint B).comp (x j).toContinuousLinearMap) := by
          rw [map_sum]
          ext v
          rw [comp_apply, sum_apply, sum_apply]
          refine Finset.sum_congr rfl fun B _ ↦ ?_
          rw [map_smulₛₗ, starRingEnd_apply, Complex.star_def, smul_apply, smul_apply, comp_apply]
          congr 2
          have hconj_int :=
            (Complex.conjCLE.toContinuousLinearMap).integral_comp_comm (hint_ind B j)
          simp only [ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply] at hconj_int
          change conj (∫ g, conj (circGauss g j) *
            (U.1 ⁻¹' {B}).indicator (fun _ ↦ (1 : ℂ)) g ∂μ) = _
          have hint_eq :
              (∫ g, conj (circGauss g j) *
                (U.1 ⁻¹' {B}).indicator (fun _ ↦ (1 : ℂ)) g ∂μ) =
              conj (∫ g, (U.1 ⁻¹' {B}).indicator (fun _ ↦ (1 : ℂ)) g * circGauss g j ∂μ) := by
            rw [← hconj_int]
            exact integral_congr_ae (.of_forall fun g ↦ by
              dsimp only; rw [map_mul, mul_comm]; congr 1
              by_cases h : g ∈ U.1 ⁻¹' {B} <;> simp [h])
          rw [hint_eq, Complex.conj_conj]
        rw [hcomp, ContinuousLinearMap.operatorTrace_finset_sum]
        · exact Finset.sum_congr rfl fun B _ ↦ ContinuousLinearMap.operatorTrace_smul _ _
        · intro B hB
          exact ContinuousLinearMap.hasSummableDiagonalTrace_of_mem_traceClass
            (Submodule.smul_mem _ _ (htc_Bx B hB j)) b₀
      simp_rw [hpt]
      rw [integral_finsetSum _ fun B _ ↦
          integrable_finsetSum _ fun j _ ↦ (hint_ind B j).mul_const _,
        hrhs_exp]
      refine Finset.sum_congr rfl fun B _ ↦ ?_
      rw [integral_finsetSum _ fun j _ ↦ (hint_ind B j).mul_const _]
      exact Finset.sum_congr rfl fun j _ ↦ integral_mul_const _ _
    rw [htr_id, hLU_goal]
    let C_scale : ℝ := K_q * √(∫ g, ‖U_car g‖ ^ 2 ∂μ)
    have hC_pos : 0 < C_scale := mul_pos hKq_pos hL_pos
    let y : Fin n → SchattenEnd ℂ H q hq := fun j ↦ ((C_scale⁻¹ : ℝ) : ℂ) • y₀ j
    have hy_le : complexGaussianSecondMoment y ≤ 1 := by
      have heq : y = fun j ↦ ((C_scale⁻¹ : ℝ) : ℂ) • y₀ j := rfl
      rw [heq, complexGaussianSecondMoment_smul, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.2 hC_pos.le)]
      exact (mul_le_mul_of_nonneg_left hy₀_bound (inv_nonneg.2 hC_pos.le)).trans_eq
        (inv_mul_cancel₀ hC_pos.ne')
    have hy_tr :
        ‖∑ j : Fin n, ((adjoint (y j).toContinuousLinearMap).comp
            (x j).toContinuousLinearMap).operatorTrace‖ =
          C_scale⁻¹ * ‖∑ j : Fin n, ((adjoint (y₀ j).toContinuousLinearMap).comp
            (x j).toContinuousLinearMap).operatorTrace‖ := by
      have hsum :
          ∑ j : Fin n, ((adjoint (y j).toContinuousLinearMap).comp
              (x j).toContinuousLinearMap).operatorTrace =
            ((C_scale⁻¹ : ℝ) : ℂ) * ∑ j : Fin n, ((adjoint (y₀ j).toContinuousLinearMap).comp
              (x j).toContinuousLinearMap).operatorTrace := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hcomp : (adjoint (y j).toContinuousLinearMap).comp (x j).toContinuousLinearMap =
            ((C_scale⁻¹ : ℝ) : ℂ) • ((adjoint (y₀ j).toContinuousLinearMap).comp
              (x j).toContinuousLinearMap) := by
          ext v
          dsimp only [y]
          rw [OperatorGauge.Carrier.toContinuousLinearMap_smul, map_smulₛₗ, starRingEnd_apply,
            Complex.star_def, Complex.conj_ofReal, comp_apply, smul_apply, smul_apply, comp_apply]
        rw [hcomp, ContinuousLinearMap.operatorTrace_smul]
      rw [hsum, norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 hC_pos.le)]
    have hmem : C_scale⁻¹ * ‖∑ j : Fin n, ((adjoint (y₀ j).toContinuousLinearMap).comp
        (x j).toContinuousLinearMap).operatorTrace‖ ≤ sSup S_set := by
      rw [← hy_tr]
      exact le_csSup hS_bdd ⟨y, hy_le, rfl⟩
    have hmul := mul_le_mul_of_nonneg_left hmem hC_pos.le
    rw [← mul_assoc, mul_inv_cancel₀ hC_pos.ne', one_mul] at hmul
    exact hmul.trans_eq (by dsimp only [C_scale]; ring)

end FiniteSequenceTraceDuality

/-! ### Section 2: Bounded Trace Pairing on `γ(H, S_q(K)) × γ(H, S_p(K))` -/

section GammaSchattenPairing

private def finiteRankSchattenGamma (H K : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (q : ℝ) (hq : 1 ≤ q) : Submodule ℂ (GammaRadonifying H (SchattenEnd ℂ K q hq)) :=
  Submodule.span ℂ {S | ∃ (h : H) (y : SchattenEnd ℂ K q hq), S = GammaRadonifying.rankOne h y}

variable {H K : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

private lemma denseRange_finiteRankSchattenGamma (q : ℝ) (hq : 1 ≤ q) :
    DenseRange (finiteRankSchattenGamma H K q hq).subtype := by
  rw [Metric.denseRange_iff]
  intro S ε hε
  obtain ⟨n, e, y, _, hlt⟩ := GammaRadonifying.exists_orthonormal_sum_norm_sub_lt S hε
  let R : GammaRadonifying H (SchattenEnd ℂ K q hq) :=
    ∑ i : Fin n, GammaRadonifying.rankOne (e i) (y i)
  have hR_mem : R ∈ finiteRankSchattenGamma H K q hq :=
    Submodule.sum_mem _ fun i _ ↦ Submodule.subset_span ⟨e i, y i, rfl⟩
  refine ⟨⟨R, hR_mem⟩, ?_⟩
  simpa only [Submodule.coe_subtype, dist_eq_norm, norm_sub_rev] using hlt

private lemma sum_rankOne_operatorTrace_eq_on_span {p q : ℝ} {hp : 1 ≤ p} {hq : 1 ≤ q}
    (hpq : 1 / p + 1 / q = 1) {m : ℕ} (u : Fin m → H) (y : Fin m → SchattenEnd ℂ K q hq)
    {W : Submodule ℂ H} [FiniteDimensional ℂ W] (hW : ∀ k : Fin m, u k ∈ W)
    (T : GammaRadonifying H (SchattenEnd ℂ K p hp)) :
    let bW := stdOrthonormalBasis ℂ W
    let S : GammaRadonifying H (SchattenEnd ℂ K q hq) :=
      ∑ k : Fin m, GammaRadonifying.rankOne (u k) (y k)
    ∑ k : Fin m,
        ((adjoint (y k).toContinuousLinearMap).comp (T (u k)).toContinuousLinearMap).operatorTrace =
      ∑ r : Fin (Module.finrank ℂ W),
        ((adjoint (S (bW r : H)).toContinuousLinearMap).comp
          (T (bW r : H)).toContinuousLinearMap).operatorTrace := by
  intro bW S
  classical
  let w : Fin (Module.finrank ℂ W) → H := fun r ↦ (bW r : H)
  let bK := (exists_hilbertBasis ℂ K).choose_spec.choose
  have htc (A : SchattenEnd ℂ K q hq) (B : SchattenEnd ℂ K p hp) :
      (adjoint A.toContinuousLinearMap).comp B.toContinuousLinearMap ∈
        ((OperatorIdealFamily.traceClass ℂ).operatorGauge K K).finiteSubmodule :=
    adjoint_comp_mem_traceClass_of_holder hp hq hpq A.mem_finiteSubmodule B.mem_finiteSubmodule
  have hu_exp (k : Fin m) : u k = ∑ r : Fin (Module.finrank ℂ W), ⟪w r, u k⟫_ℂ • w r := by
    simpa [w, bW.repr_apply_apply] using
      congrArg Subtype.val (bW.sum_repr ⟨u k, hW k⟩).symm
  have hTu (k : Fin m) :
      (T (u k)).toContinuousLinearMap =
        ∑ r : Fin (Module.finrank ℂ W), ⟪w r, u k⟫_ℂ • (T (w r)).toContinuousLinearMap := by
    have h1 : T (u k) = ∑ r : Fin (Module.finrank ℂ W), ⟪w r, u k⟫_ℂ • T (w r) := by
      change T.toContinuousLinearMap (u k) = _
      conv_lhs => rw [hu_exp k]
      rw [map_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [map_smul]; rfl
    rw [h1, toCLM_sum_gsd]
    exact Finset.sum_congr rfl fun r _ ↦ OperatorGauge.Carrier.toContinuousLinearMap_smul _ _
  have hSw (r : Fin (Module.finrank ℂ W)) :
      adjoint (S (w r)).toContinuousLinearMap =
        ∑ k : Fin m, ⟪w r, u k⟫_ℂ • adjoint (y k).toContinuousLinearMap := by
    have h1 : S (w r) = ∑ k : Fin m, ⟪u k, w r⟫_ℂ • y k := by
      simp only [S, GammaRadonifying.sum_apply, GammaRadonifying.rankOne_apply]
    rw [h1, toCLM_sum_gsd, map_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [OperatorGauge.Carrier.toContinuousLinearMap_smul, map_smulₛₗ,
        starRingEnd_apply, Complex.star_def, inner_conj_symm]
  have hlhs :
      ∑ k : Fin m, ((adjoint (y k).toContinuousLinearMap).comp
          (T (u k)).toContinuousLinearMap).operatorTrace =
        ∑ k : Fin m, ∑ r : Fin (Module.finrank ℂ W),
          ⟪w r, u k⟫_ℂ * ((adjoint (y k).toContinuousLinearMap).comp
            (T (w r)).toContinuousLinearMap).operatorTrace := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hcomp :
        (adjoint (y k).toContinuousLinearMap).comp (T (u k)).toContinuousLinearMap =
          ∑ r : Fin (Module.finrank ℂ W), ⟪w r, u k⟫_ℂ •
            ((adjoint (y k).toContinuousLinearMap).comp (T (w r)).toContinuousLinearMap) := by
      rw [hTu k]
      ext v
      simp only [comp_apply, sum_apply, smul_apply, map_sum, map_smul]
    rw [hcomp, ContinuousLinearMap.operatorTrace_finset_sum]
    · exact Finset.sum_congr rfl fun r _ ↦ ContinuousLinearMap.operatorTrace_smul _ _
    · intro r _
      exact ContinuousLinearMap.hasSummableDiagonalTrace_of_mem_traceClass
        (Submodule.smul_mem _ _ (htc (y k) (T (w r)))) bK
  have hrhs :
      ∑ r : Fin (Module.finrank ℂ W), ((adjoint (S (w r)).toContinuousLinearMap).comp
          (T (w r)).toContinuousLinearMap).operatorTrace =
        ∑ r : Fin (Module.finrank ℂ W), ∑ k : Fin m,
          ⟪w r, u k⟫_ℂ * ((adjoint (y k).toContinuousLinearMap).comp
            (T (w r)).toContinuousLinearMap).operatorTrace := by
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hcomp :
        (adjoint (S (w r)).toContinuousLinearMap).comp (T (w r)).toContinuousLinearMap =
          ∑ k : Fin m, ⟪w r, u k⟫_ℂ •
            ((adjoint (y k).toContinuousLinearMap).comp (T (w r)).toContinuousLinearMap) := by
      rw [hSw r]
      ext v
      simp only [comp_apply, sum_apply, smul_apply]
    rw [hcomp, ContinuousLinearMap.operatorTrace_finset_sum]
    · exact Finset.sum_congr rfl fun k _ ↦ ContinuousLinearMap.operatorTrace_smul _ _
    · intro k _
      exact ContinuousLinearMap.hasSummableDiagonalTrace_of_mem_traceClass
        (Submodule.smul_mem _ _ (htc (y k) (T (w r)))) bK
  rw [hlhs, hrhs, Finset.sum_comm]

private lemma exists_orthonormal_rep_finiteRankSchattenGamma {q : ℝ} {hq : 1 ≤ q}
    {S : GammaRadonifying H (SchattenEnd ℂ K q hq)} (hS : S ∈ finiteRankSchattenGamma H K q hq) :
    ∃ (n : ℕ) (e : Fin n → H), Orthonormal ℂ e ∧
      S = ∑ i : Fin n, GammaRadonifying.rankOne (e i) (S (e i)) := by
  have hrep : ∃ (m : ℕ) (u : Fin m → H) (y : Fin m → SchattenEnd ℂ K q hq),
      S = ∑ k : Fin m, GammaRadonifying.rankOne (u k) (y k) := by
    refine Submodule.span_induction (p := fun R _ ↦
      ∃ (m : ℕ) (u : Fin m → H) (y : Fin m → SchattenEnd ℂ K q hq),
        R = ∑ k : Fin m, GammaRadonifying.rankOne (u k) (y k)) ?_ ?_ ?_ ?_ hS
    · rintro R ⟨h, y, rfl⟩; exact ⟨1, fun _ ↦ h, fun _ ↦ y, by rw [Fin.sum_univ_one]⟩
    · exact ⟨0, Fin.elim0, Fin.elim0, by simp⟩
    · rintro R₁ R₂ _ _ ⟨m₁, u₁, y₁, rfl⟩ ⟨m₂, u₂, y₂, rfl⟩
      refine ⟨m₁ + m₂, Fin.append u₁ u₂, Fin.append y₁ y₂, ?_⟩
      rw [Fin.sum_univ_add]
      congr 1 <;> exact Finset.sum_congr rfl fun _ _ ↦ by
        first | simp only [Fin.append_left] | simp only [Fin.append_right]
    · rintro c R _ ⟨m, u, y, rfl⟩
      refine ⟨m, u, fun k ↦ c • y k, ?_⟩
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      apply GammaRadonifying.ext_apply; intro v
      rw [GammaRadonifying.smul_apply, GammaRadonifying.rankOne_apply,
        GammaRadonifying.rankOne_apply, smul_comm]
  obtain ⟨m, u, y, rfl⟩ := hrep
  set V : Submodule ℂ H := Submodule.span ℂ (Set.range u)
  have : FiniteDimensional ℂ V := FiniteDimensional.span_of_finite ℂ (Set.finite_range u)
  let b := stdOrthonormalBasis ℂ V
  let e : Fin (Module.finrank ℂ V) → H := fun i ↦ (b i : H)
  have he : Orthonormal ℂ e := V.subtypeₗᵢ.orthonormal_comp_iff.2 b.orthonormal
  refine ⟨Module.finrank ℂ V, e, he, ?_⟩
  apply GammaRadonifying.ext_apply; intro v
  simp only [GammaRadonifying.sum_apply, GammaRadonifying.rankOne_apply]
  have hu_exp (k : Fin m) : u k = ∑ i : Fin (Module.finrank ℂ V), ⟪e i, u k⟫_ℂ • e i := by
    simpa [e, b.repr_apply_apply] using
      congrArg Subtype.val (b.sum_repr ⟨u k, Submodule.subset_span ⟨k, rfl⟩⟩).symm
  simp_rw [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Finset.sum_smul]
  congr 1
  conv_lhs => rw [hu_exp k, sum_inner]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [inner_smul_left, inner_conj_symm, mul_comm]

private lemma norm_sum_orthonormal_operatorTrace_le {p q : ℝ} {hp : 1 ≤ p} {hq : 1 ≤ q}
    (hpq : 1 / p + 1 / q = 1) {n : ℕ} {e : Fin n → H} (he : Orthonormal ℂ e)
    (S : GammaRadonifying H (SchattenEnd ℂ K q hq))
    (T : GammaRadonifying H (SchattenEnd ℂ K p hp)) :
    ‖∑ i : Fin n, ((adjoint (S (e i)).toContinuousLinearMap).comp
        (T (e i)).toContinuousLinearMap).operatorTrace‖ ≤ ‖S‖ * ‖T‖ := by
  rw [← integral_operatorTrace_circGauss_sum_gsd hp hq hpq (fun i ↦ S (e i)) (fun i ↦ T (e i))]
  refine (norm_integral_operatorTrace_le_L2 hp hq hpq
    (memLp_circGauss_sum_gsd fun i ↦ S (e i)) (memLp_circGauss_sum_gsd fun i ↦ T (e i))).trans ?_
  rw [← complexGaussianSecondMoment_eq_sqrt_L2_gsd, ← complexGaussianSecondMoment_eq_sqrt_L2_gsd]
  have hS_le : complexGaussianSecondMoment (fun i ↦ S (e i)) ≤ ‖S‖ := by
    rw [← toReal_eNorm, GammaRadonifying.enorm_eq_gauge,
      ← ENNReal.toReal_ofReal (complexGaussianSecondMoment_nonneg _)]
    refine ENNReal.toReal_mono (GammaRadonifying.enorm_eq_gauge S ▸ eNorm_lt_top.ne) ?_
    rw [gammaInftyGauge_def]
    exact le_iSup₂_of_le n ⟨e, he⟩ le_rfl
  have hT_le : complexGaussianSecondMoment (fun i ↦ T (e i)) ≤ ‖T‖ := by
    rw [← toReal_eNorm, GammaRadonifying.enorm_eq_gauge,
      ← ENNReal.toReal_ofReal (complexGaussianSecondMoment_nonneg _)]
    refine ENNReal.toReal_mono (GammaRadonifying.enorm_eq_gauge T ▸ eNorm_lt_top.ne) ?_
    rw [gammaInftyGauge_def]
    exact le_iSup₂_of_le n ⟨e, he⟩ le_rfl
  exact mul_le_mul hS_le hT_le (complexGaussianSecondMoment_nonneg _) (norm_nonneg S)

private def gammaSchattenDualSubmoduleMap {p q : ℝ} {hp : 1 ≤ p} {hq : 1 ≤ q}
    (hpq : 1 / p + 1 / q = 1) (T : GammaRadonifying H (SchattenEnd ℂ K p hp)) :
    finiteRankSchattenGamma H K q hq →ₗ[ℂ] ℂ :=
  let rep_val (S : finiteRankSchattenGamma H K q hq) : ℂ :=
    let n := (exists_orthonormal_rep_finiteRankSchattenGamma S.2).choose
    let e := (exists_orthonormal_rep_finiteRankSchattenGamma S.2).choose_spec.choose
    conj (∑ i : Fin n, ((adjoint (S.1 (e i)).toContinuousLinearMap).comp
      (T (e i)).toContinuousLinearMap).operatorTrace)
  have hrep_eq (S : finiteRankSchattenGamma H K q hq)
      {m : ℕ} (u : Fin m → H) (y : Fin m → SchattenEnd ℂ K q hq)
      (hSu : S.1 = ∑ k : Fin m, GammaRadonifying.rankOne (u k) (y k)) :
      rep_val S = conj (∑ k : Fin m, ((adjoint (y k).toContinuousLinearMap).comp
        (T (u k)).toContinuousLinearMap).operatorTrace) := by
    dsimp only [rep_val]
    set n := (exists_orthonormal_rep_finiteRankSchattenGamma S.2).choose
    set e := (exists_orthonormal_rep_finiteRankSchattenGamma S.2).choose_spec.choose
    have hS_e : S.1 = ∑ i : Fin n, GammaRadonifying.rankOne (e i) (S.1 (e i)) :=
      (exists_orthonormal_rep_finiteRankSchattenGamma S.2).choose_spec.choose_spec.2
    let W : Submodule ℂ H := Submodule.span ℂ (Set.range e ∪ Set.range u)
    have : FiniteDimensional ℂ W := FiniteDimensional.span_of_finite ℂ
      ((Set.finite_range e).union (Set.finite_range u))
    have he_W (i : Fin n) : e i ∈ W := Submodule.subset_span (Or.inl ⟨i, rfl⟩)
    have hu_W (k : Fin m) : u k ∈ W := Submodule.subset_span (Or.inr ⟨k, rfl⟩)
    have h1 := sum_rankOne_operatorTrace_eq_on_span hpq e (fun i ↦ S.1 (e i)) he_W T
    have h2 := sum_rankOne_operatorTrace_eq_on_span hpq u y hu_W T
    dsimp only at h1 h2
    rw [← hS_e] at h1
    rw [← hSu] at h2
    rw [h1, h2]
  have hrep_onb (S : finiteRankSchattenGamma H K q hq) {m : ℕ} {f : Fin m → H}
      (_hf : Orthonormal ℂ f)
      (hSf : S.1 = ∑ k : Fin m, GammaRadonifying.rankOne (f k) (S.1 (f k))) :
      rep_val S = conj (∑ k : Fin m, ((adjoint (S.1 (f k)).toContinuousLinearMap).comp
        (T (f k)).toContinuousLinearMap).operatorTrace) :=
    hrep_eq S f (fun k ↦ S.1 (f k)) hSf
  { toFun := rep_val
    map_add' S₁ S₂ := by
      obtain ⟨n₁, e₁, he₁, hS₁⟩ := exists_orthonormal_rep_finiteRankSchattenGamma S₁.2
      obtain ⟨n₂, e₂, he₂, hS₂⟩ := exists_orthonormal_rep_finiteRankSchattenGamma S₂.2
      let u := Fin.append e₁ e₂
      let y := Fin.append (fun i ↦ S₁.1 (e₁ i)) (fun i ↦ S₂.1 (e₂ i))
      have hsum : (S₁ + S₂).1 = ∑ k : Fin (n₁ + n₂), GammaRadonifying.rankOne (u k) (y k) := by
        change S₁.1 + S₂.1 = _
        rw [Fin.sum_univ_add, hS₁, hS₂]
        congr 1
        · exact Finset.sum_congr rfl fun i _ ↦ by
            dsimp only [u, y]; rw [Fin.append_left, Fin.append_left]
        · exact Finset.sum_congr rfl fun i _ ↦ by
            dsimp only [u, y]; rw [Fin.append_right, Fin.append_right]
      let W : Submodule ℂ H := Submodule.span ℂ (Set.range e₁ ∪ Set.range e₂)
      have : FiniteDimensional ℂ W := FiniteDimensional.span_of_finite ℂ
        ((Set.finite_range e₁).union (Set.finite_range e₂))
      let bW := stdOrthonormalBasis ℂ W
      let w : Fin (Module.finrank ℂ W) → H := fun r ↦ (bW r : H)
      have he₁_W (i : Fin n₁) : e₁ i ∈ W := Submodule.subset_span (Or.inl ⟨i, rfl⟩)
      have he₂_W (i : Fin n₂) : e₂ i ∈ W := Submodule.subset_span (Or.inr ⟨i, rfl⟩)
      have hu_W (k : Fin (n₁ + n₂)) : u k ∈ W := by
        refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
        · simpa [u] using he₁_W i
        · simpa [u] using he₂_W j
      have h1 := hrep_onb S₁ he₁ hS₁
      have h2 := hrep_onb S₂ he₂ hS₂
      have h12 := hrep_eq (S₁ + S₂) u y hsum
      have hs₁ := sum_rankOne_operatorTrace_eq_on_span hpq e₁ (fun i ↦ S₁.1 (e₁ i)) he₁_W T
      have hs₂ := sum_rankOne_operatorTrace_eq_on_span hpq e₂ (fun i ↦ S₂.1 (e₂ i)) he₂_W T
      have hs₁₂ := sum_rankOne_operatorTrace_eq_on_span hpq u y hu_W T
      dsimp only at hs₁ hs₂ hs₁₂
      rw [← hS₁] at hs₁; rw [← hS₂] at hs₂; rw [← hsum] at hs₁₂
      rw [h12, hs₁₂, h1, hs₁, h2, hs₂, ← map_add, ← Finset.sum_add_distrib]
      congr 1; refine Finset.sum_congr rfl fun r _ ↦ ?_
      have htc (A : SchattenEnd ℂ K q hq) :
          (adjoint A.toContinuousLinearMap).comp (T (w r)).toContinuousLinearMap ∈
            ((OperatorIdealFamily.traceClass ℂ).operatorGauge K K).finiteSubmodule :=
        adjoint_comp_mem_traceClass_of_holder hp hq hpq A.mem_finiteSubmodule
          (T (w r)).mem_finiteSubmodule
      have hcomp :
          (adjoint ((S₁ + S₂).1 (w r)).toContinuousLinearMap).comp
              (T (w r)).toContinuousLinearMap =
            (adjoint (S₁.1 (w r)).toContinuousLinearMap).comp (T (w r)).toContinuousLinearMap +
              (adjoint (S₂.1 (w r)).toContinuousLinearMap).comp
                (T (w r)).toContinuousLinearMap := by
        ext v; simp only [Submodule.coe_add, GammaRadonifying.add_apply,
          OperatorGauge.Carrier.toContinuousLinearMap_add, map_add, comp_apply, add_apply]
      rw [hcomp]
      exact ContinuousLinearMap.operatorTrace_add_of_mem_traceClass (htc _) (htc _)
    map_smul' c S := by
      obtain ⟨n, e, he, hS⟩ := exists_orthonormal_rep_finiteRankSchattenGamma S.2
      have hcS : (c • S).1 = ∑ i : Fin n, GammaRadonifying.rankOne (e i) ((c • S).1 (e i)) := by
        change c • S.1 = _
        conv_lhs => rw [hS, Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        apply GammaRadonifying.ext_apply; intro v
        rw [GammaRadonifying.smul_apply, GammaRadonifying.rankOne_apply,
          GammaRadonifying.rankOne_apply, Submodule.coe_smul, GammaRadonifying.smul_apply,
          smul_comm]
      have hcomp (i : Fin n) :
          (adjoint ((c • S).1 (e i)).toContinuousLinearMap).comp
              (T (e i)).toContinuousLinearMap =
            (conj c) • ((adjoint (S.1 (e i)).toContinuousLinearMap).comp
              (T (e i)).toContinuousLinearMap) := by
        ext v
        rw [Submodule.coe_smul, GammaRadonifying.smul_apply,
          OperatorGauge.Carrier.toContinuousLinearMap_smul, comp_apply, map_smulₛₗ,
          starRingEnd_apply, smul_apply, smul_apply, comp_apply]
      rw [hrep_onb (c • S) he hcS, hrep_onb S he hS, RingHom.id_apply, smul_eq_mul]
      conv_rhs => rw [← Complex.conj_conj c, ← map_mul]
      congr 1; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hcomp i, ContinuousLinearMap.operatorTrace_smul] }

private lemma gammaSchattenDualSubmoduleMap_bound {p q : ℝ} {hp : 1 ≤ p} {hq : 1 ≤ q}
    (hpq : 1 / p + 1 / q = 1) (T : GammaRadonifying H (SchattenEnd ℂ K p hp))
    (S : finiteRankSchattenGamma H K q hq) :
    ‖gammaSchattenDualSubmoduleMap hpq T S‖ ≤ ‖T‖ * ‖S‖ := by
  dsimp only [gammaSchattenDualSubmoduleMap, LinearMap.coe_mk, AddHom.coe_mk]
  set e := (exists_orthonormal_rep_finiteRankSchattenGamma S.2).choose_spec.choose
  have he := (exists_orthonormal_rep_finiteRankSchattenGamma S.2).choose_spec.choose_spec.1
  rw [Complex.norm_conj, mul_comm ‖T‖ ‖S‖]
  exact norm_sum_orthonormal_operatorTrace_le hpq he S.1 T

private lemma gammaSchattenDualSubmoduleMap_sum_rankOne {p q : ℝ} {hp : 1 ≤ p} {hq : 1 ≤ q}
    (hpq : 1 / p + 1 / q = 1) {m : ℕ} (u : Fin m → H) (y : Fin m → SchattenEnd ℂ K q hq)
    (T : GammaRadonifying H (SchattenEnd ℂ K p hp)) :
    let S : finiteRankSchattenGamma H K q hq :=
      ⟨∑ k : Fin m, GammaRadonifying.rankOne (u k) (y k),
        Submodule.sum_mem _ fun k _ ↦ Submodule.subset_span ⟨u k, y k, rfl⟩⟩
    gammaSchattenDualSubmoduleMap hpq T S =
      conj (∑ k : Fin m, ((adjoint (y k).toContinuousLinearMap).comp
        (T (u k)).toContinuousLinearMap).operatorTrace) := by
  intro S
  dsimp only [gammaSchattenDualSubmoduleMap, LinearMap.coe_mk, AddHom.coe_mk]
  set n := (exists_orthonormal_rep_finiteRankSchattenGamma S.2).choose
  set e := (exists_orthonormal_rep_finiteRankSchattenGamma S.2).choose_spec.choose
  have hS_e : S.1 = ∑ i : Fin n, GammaRadonifying.rankOne (e i) (S.1 (e i)) :=
    (exists_orthonormal_rep_finiteRankSchattenGamma S.2).choose_spec.choose_spec.2
  let W : Submodule ℂ H := Submodule.span ℂ (Set.range e ∪ Set.range u)
  have : FiniteDimensional ℂ W := FiniteDimensional.span_of_finite ℂ
    ((Set.finite_range e).union (Set.finite_range u))
  have he_W (i : Fin n) : e i ∈ W := Submodule.subset_span (Or.inl ⟨i, rfl⟩)
  have hu_W (k : Fin m) : u k ∈ W := Submodule.subset_span (Or.inr ⟨k, rfl⟩)
  have h1 := sum_rankOne_operatorTrace_eq_on_span hpq e (fun i ↦ S.1 (e i)) he_W T
  have h2 := sum_rankOne_operatorTrace_eq_on_span hpq u y hu_W T
  dsimp only at h1 h2
  rw [← hS_e] at h1
  have hS_u : (∑ k : Fin m, GammaRadonifying.rankOne (u k) (y k)) = S.1 := rfl
  rw [hS_u] at h2
  rw [h1, h2]

private def gammaSchattenDualAux {p q : ℝ} {hp : 1 ≤ p} {hq : 1 ≤ q} (hpq : 1 / p + 1 / q = 1)
    (T : GammaRadonifying H (SchattenEnd ℂ K p hp)) :
    GammaRadonifying H (SchattenEnd ℂ K q hq) →L[ℂ] ℂ :=
  (gammaSchattenDualSubmoduleMap hpq T).extendOfNorm (finiteRankSchattenGamma H K q hq).subtype

/-- **Bounded `γ`–Schatten trace pairing (`thm:gr-gamma-schatten-duality`):**
for `1 ≤ p, q` with `1 / p + 1 / q = 1`, `gammaSchattenTracePairing hpq S T` extends the orthonormal
sum `∑ j, tr((S e_j)† (T e_j))` continuously to `GammaRadonifying H (SchattenEnd ℂ K q hq)` and
`GammaRadonifying H (SchattenEnd ℂ K p hp)`, satisfying `‖⟨S, T⟩‖ ≤ ‖S‖ * ‖T‖`. -/
def gammaSchattenTracePairing {p q : ℝ} {hp : 1 ≤ p} {hq : 1 ≤ q} (hpq : 1 / p + 1 / q = 1)
    (S : GammaRadonifying H (SchattenEnd ℂ K q hq))
    (T : GammaRadonifying H (SchattenEnd ℂ K p hp)) : ℂ :=
  conj (gammaSchattenDualAux hpq T S)

private lemma gammaSchattenTracePairing_eq_conj_aux {p q : ℝ} {hp : 1 ≤ p} {hq : 1 ≤ q}
    (hpq : 1 / p + 1 / q = 1) (S : GammaRadonifying H (SchattenEnd ℂ K q hq))
    (T : GammaRadonifying H (SchattenEnd ℂ K p hp)) :
    gammaSchattenTracePairing hpq S T = conj (gammaSchattenDualAux hpq T S) := (rfl)

theorem norm_gammaSchattenTracePairing_le {p q : ℝ} {hp : 1 ≤ p} {hq : 1 ≤ q}
    (hpq : 1 / p + 1 / q = 1)
    (S : GammaRadonifying H (SchattenEnd ℂ K q hq))
    (T : GammaRadonifying H (SchattenEnd ℂ K p hp)) :
    ‖gammaSchattenTracePairing hpq S T‖ ≤ ‖S‖ * ‖T‖ := by
  rw [gammaSchattenTracePairing_eq_conj_aux, Complex.norm_conj]
  have hop := LinearMap.opNorm_extendOfNorm_le (denseRange_finiteRankSchattenGamma q hq)
    (norm_nonneg T) (gammaSchattenDualSubmoduleMap_bound hpq T)
  exact ((gammaSchattenDualAux hpq T).le_opNorm S).trans
    ((mul_le_mul_of_nonneg_right hop (norm_nonneg S)).trans_eq (mul_comm _ _))

theorem gammaSchattenTracePairing_sum_rankOne_left {p q : ℝ} {hp : 1 ≤ p} {hq : 1 ≤ q}
    (hpq : 1 / p + 1 / q = 1) {m : ℕ} (u : Fin m → H) (y : Fin m → SchattenEnd ℂ K q hq)
    (T : GammaRadonifying H (SchattenEnd ℂ K p hp)) :
    gammaSchattenTracePairing hpq (∑ k : Fin m, GammaRadonifying.rankOne (u k) (y k)) T =
      ∑ k : Fin m, ((adjoint (y k).toContinuousLinearMap).comp
        (T (u k)).toContinuousLinearMap).operatorTrace := by
  let S : finiteRankSchattenGamma H K q hq :=
    ⟨∑ k : Fin m, GammaRadonifying.rankOne (u k) (y k),
      Submodule.sum_mem _ fun k _ ↦ Submodule.subset_span ⟨u k, y k, rfl⟩⟩
  rw [gammaSchattenTracePairing_eq_conj_aux, gammaSchattenDualAux]
  change conj (((gammaSchattenDualSubmoduleMap hpq T).extendOfNorm
    (finiteRankSchattenGamma H K q hq).subtype) ((finiteRankSchattenGamma H K q hq).subtype S)) = _
  rw [LinearMap.extendOfNorm_eq (denseRange_finiteRankSchattenGamma q hq)
    ⟨‖T‖, gammaSchattenDualSubmoduleMap_bound hpq T⟩ S,
    gammaSchattenDualSubmoduleMap_sum_rankOne hpq u y T, Complex.conj_conj]

theorem gammaSchattenTracePairing_rankOne_left {p q : ℝ} {hp : 1 ≤ p} {hq : 1 ≤ q}
    (hpq : 1 / p + 1 / q = 1) (h : H) (y : SchattenEnd ℂ K q hq)
    (T : GammaRadonifying H (SchattenEnd ℂ K p hp)) :
    gammaSchattenTracePairing hpq (GammaRadonifying.rankOne h y) T =
      ((adjoint y.toContinuousLinearMap).comp (T h).toContinuousLinearMap).operatorTrace := by
  have h1 := gammaSchattenTracePairing_sum_rankOne_left hpq (fun _ : Fin 1 ↦ h) (fun _ ↦ y) T
  simpa only [Fin.sum_univ_one] using h1

@[simp] theorem gammaSchattenTracePairing_add_left {p q : ℝ} {hp : 1 ≤ p} {hq : 1 ≤ q}
    (hpq : 1 / p + 1 / q = 1)
    (S₁ S₂ : GammaRadonifying H (SchattenEnd ℂ K q hq))
    (T : GammaRadonifying H (SchattenEnd ℂ K p hp)) :
    gammaSchattenTracePairing hpq (S₁ + S₂) T =
      gammaSchattenTracePairing hpq S₁ T + gammaSchattenTracePairing hpq S₂ T := by
  simp only [gammaSchattenTracePairing_eq_conj_aux, map_add]

@[simp] theorem gammaSchattenTracePairing_smul_left {p q : ℝ} {hp : 1 ≤ p} {hq : 1 ≤ q}
    (hpq : 1 / p + 1 / q = 1) (c : ℂ)
    (S : GammaRadonifying H (SchattenEnd ℂ K q hq))
    (T : GammaRadonifying H (SchattenEnd ℂ K p hp)) :
    gammaSchattenTracePairing hpq (c • S) T = conj c * gammaSchattenTracePairing hpq S T := by
  simp only [gammaSchattenTracePairing_eq_conj_aux, map_smul, smul_eq_mul, map_mul]

@[simp] theorem gammaSchattenTracePairing_zero_left {p q : ℝ} {hp : 1 ≤ p} {hq : 1 ≤ q}
    (hpq : 1 / p + 1 / q = 1) (T : GammaRadonifying H (SchattenEnd ℂ K p hp)) :
    gammaSchattenTracePairing hpq (0 : GammaRadonifying H (SchattenEnd ℂ K q hq)) T = 0 := by
  simp only [gammaSchattenTracePairing_eq_conj_aux, map_zero]

private lemma gammaSchattenDualAux_add_right {p q : ℝ} {hp : 1 ≤ p} {hq : 1 ≤ q}
    (hpq : 1 / p + 1 / q = 1) (T₁ T₂ : GammaRadonifying H (SchattenEnd ℂ K p hp)) :
    (gammaSchattenDualAux (H := H) (K := K) (q := q) (hq := hq) hpq (T₁ + T₂) :
        GammaRadonifying H (SchattenEnd ℂ K q hq) → ℂ) =
      (gammaSchattenDualAux (H := H) (K := K) (q := q) (hq := hq) hpq T₁ +
        gammaSchattenDualAux (H := H) (K := K) (q := q) (hq := hq) hpq T₂ :
        GammaRadonifying H (SchattenEnd ℂ K q hq) → ℂ) := by
  apply (denseRange_finiteRankSchattenGamma q hq).equalizer
    (gammaSchattenDualAux (H := H) (K := K) (q := q) (hq := hq) hpq (T₁ + T₂)).continuous
    ((gammaSchattenDualAux (H := H) (K := K) (q := q) (hq := hq) hpq T₁ +
      gammaSchattenDualAux (H := H) (K := K) (q := q) (hq := hq) hpq T₂).continuous)
  funext S
  have h1 : (gammaSchattenDualAux hpq (T₁ + T₂)) S.1 =
      conj (gammaSchattenTracePairing hpq S.1 (T₁ + T₂)) := by
    rw [gammaSchattenTracePairing_eq_conj_aux, Complex.conj_conj]
  have h2 : (gammaSchattenDualAux hpq T₁ + gammaSchattenDualAux hpq T₂) S.1 =
      conj (gammaSchattenTracePairing hpq S.1 T₁ + gammaSchattenTracePairing hpq S.1 T₂) := by
    simp only [add_apply, gammaSchattenTracePairing_eq_conj_aux, map_add, Complex.conj_conj]
  obtain ⟨n, e, _, hS⟩ := exists_orthonormal_rep_finiteRankSchattenGamma S.2
  have heq : gammaSchattenTracePairing hpq S.1 (T₁ + T₂) =
      gammaSchattenTracePairing hpq S.1 T₁ + gammaSchattenTracePairing hpq S.1 T₂ := by
    conv_lhs => rw [hS]
    conv_rhs => rw [hS]
    rw [gammaSchattenTracePairing_sum_rankOne_left, gammaSchattenTracePairing_sum_rankOne_left,
      gammaSchattenTracePairing_sum_rankOne_left, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have htc (T : GammaRadonifying H (SchattenEnd ℂ K p hp)) :
        (adjoint (S.1 (e i)).toContinuousLinearMap).comp (T (e i)).toContinuousLinearMap ∈
          ((OperatorIdealFamily.traceClass ℂ).operatorGauge K K).finiteSubmodule :=
      adjoint_comp_mem_traceClass_of_holder hp hq hpq (S.1 (e i)).mem_finiteSubmodule
        (T (e i)).mem_finiteSubmodule
    have hcomp :
        (adjoint (S.1 (e i)).toContinuousLinearMap).comp
            ((T₁ + T₂) (e i)).toContinuousLinearMap =
          (adjoint (S.1 (e i)).toContinuousLinearMap).comp (T₁ (e i)).toContinuousLinearMap +
            (adjoint (S.1 (e i)).toContinuousLinearMap).comp (T₂ (e i)).toContinuousLinearMap := by
      ext v; simp [GammaRadonifying.add_apply, OperatorGauge.Carrier.toContinuousLinearMap_add]
    rw [hcomp]
    exact ContinuousLinearMap.operatorTrace_add_of_mem_traceClass (htc T₁) (htc T₂)
  change (gammaSchattenDualAux hpq (T₁ + T₂)) S.1 =
    (gammaSchattenDualAux hpq T₁ + gammaSchattenDualAux hpq T₂) S.1
  rw [h1, h2, heq]

private lemma gammaSchattenDualAux_smul_right {p q : ℝ} {hp : 1 ≤ p} {hq : 1 ≤ q}
    (hpq : 1 / p + 1 / q = 1) (c : ℂ) (T : GammaRadonifying H (SchattenEnd ℂ K p hp)) :
    (gammaSchattenDualAux (H := H) (K := K) (q := q) (hq := hq) hpq (c • T) :
        GammaRadonifying H (SchattenEnd ℂ K q hq) → ℂ) =
      (conj c • gammaSchattenDualAux (H := H) (K := K) (q := q) (hq := hq) hpq T :
        GammaRadonifying H (SchattenEnd ℂ K q hq) → ℂ) := by
  apply (denseRange_finiteRankSchattenGamma q hq).equalizer
    (gammaSchattenDualAux (H := H) (K := K) (q := q) (hq := hq) hpq (c • T)).continuous
    ((conj c • gammaSchattenDualAux (H := H) (K := K) (q := q) (hq := hq) hpq T).continuous)
  funext S
  obtain ⟨n, e, _, hS⟩ := exists_orthonormal_rep_finiteRankSchattenGamma S.2
  have heq : gammaSchattenTracePairing hpq S.1 (c • T) =
      c * gammaSchattenTracePairing hpq S.1 T := by
    conv_lhs => rw [hS]
    conv_rhs => rw [hS]
    rw [gammaSchattenTracePairing_sum_rankOne_left, gammaSchattenTracePairing_sum_rankOne_left,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hcomp :
        (adjoint (S.1 (e i)).toContinuousLinearMap).comp ((c • T) (e i)).toContinuousLinearMap =
          c • ((adjoint (S.1 (e i)).toContinuousLinearMap).comp
            (T (e i)).toContinuousLinearMap) := by
      ext v; simp [GammaRadonifying.smul_apply, OperatorGauge.Carrier.toContinuousLinearMap_smul]
    rw [hcomp, ContinuousLinearMap.operatorTrace_smul]
  have hL : (gammaSchattenDualAux hpq (c • T)) S.1 =
      conj (gammaSchattenTracePairing hpq S.1 (c • T)) := by
    rw [gammaSchattenTracePairing_eq_conj_aux, Complex.conj_conj]
  have hR : (conj c • gammaSchattenDualAux hpq T) S.1 =
      conj (c * gammaSchattenTracePairing hpq S.1 T) := by
    simp only [smul_apply, gammaSchattenTracePairing_eq_conj_aux, smul_eq_mul, map_mul,
      Complex.conj_conj]
  change (gammaSchattenDualAux hpq (c • T)) S.1 = (conj c • gammaSchattenDualAux hpq T) S.1
  rw [hL, hR, heq]

@[simp] theorem gammaSchattenTracePairing_add_right {p q : ℝ} {hp : 1 ≤ p} {hq : 1 ≤ q}
    (hpq : 1 / p + 1 / q = 1) (S : GammaRadonifying H (SchattenEnd ℂ K q hq))
    (T₁ T₂ : GammaRadonifying H (SchattenEnd ℂ K p hp)) :
    gammaSchattenTracePairing hpq S (T₁ + T₂) =
      gammaSchattenTracePairing hpq S T₁ + gammaSchattenTracePairing hpq S T₂ := by
  simp only [gammaSchattenTracePairing_eq_conj_aux]
  rw [congrFun (gammaSchattenDualAux_add_right hpq T₁ T₂) S, Pi.add_apply, map_add]

@[simp] theorem gammaSchattenTracePairing_smul_right {p q : ℝ} {hp : 1 ≤ p} {hq : 1 ≤ q}
    (hpq : 1 / p + 1 / q = 1) (S : GammaRadonifying H (SchattenEnd ℂ K q hq))
    (c : ℂ) (T : GammaRadonifying H (SchattenEnd ℂ K p hp)) :
    gammaSchattenTracePairing hpq S (c • T) = c * gammaSchattenTracePairing hpq S T := by
  simp only [gammaSchattenTracePairing_eq_conj_aux]
  rw [congrFun (gammaSchattenDualAux_smul_right hpq c T) S, Pi.smul_apply, smul_eq_mul, map_mul,
    Complex.conj_conj]

@[simp] theorem gammaSchattenTracePairing_zero_right {p q : ℝ} {hp : 1 ≤ p} {hq : 1 ≤ q}
    (hpq : 1 / p + 1 / q = 1) (S : GammaRadonifying H (SchattenEnd ℂ K q hq)) :
    gammaSchattenTracePairing hpq S (0 : GammaRadonifying H (SchattenEnd ℂ K p hp)) = 0 := by
  have h := gammaSchattenTracePairing_smul_right hpq S (0 : ℂ)
    (0 : GammaRadonifying H (SchattenEnd ℂ K p hp))
  simpa using h

/-- Continuous `ℂ`-linear functional `T ↦ gammaSchattenTracePairing hpq S T` induced by `S`. -/
def gammaSchattenTracePairingCLM {p q : ℝ} {hp : 1 ≤ p} {hq : 1 ≤ q} (hpq : 1 / p + 1 / q = 1)
    (S : GammaRadonifying H (SchattenEnd ℂ K q hq)) :
    GammaRadonifying H (SchattenEnd ℂ K p hp) →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun T ↦ gammaSchattenTracePairing hpq S T
      map_add' := fun T₁ T₂ ↦ gammaSchattenTracePairing_add_right hpq S T₁ T₂
      map_smul' := fun c T ↦ by simp }
    ‖S‖ fun T ↦ (norm_gammaSchattenTracePairing_le hpq S T).trans (le_rfl)

@[simp] theorem gammaSchattenTracePairingCLM_apply {p q : ℝ} {hp : 1 ≤ p} {hq : 1 ≤ q}
    (hpq : 1 / p + 1 / q = 1) (S : GammaRadonifying H (SchattenEnd ℂ K q hq))
    (T : GammaRadonifying H (SchattenEnd ℂ K p hp)) :
    gammaSchattenTracePairingCLM hpq S T = gammaSchattenTracePairing hpq S T := (rfl)

theorem gammaSchattenTracePairing_rankOne {p q : ℝ} {hp : 1 ≤ p} {hq : 1 ≤ q}
    (hpq : 1 / p + 1 / q = 1) (h₁ : H) (y : SchattenEnd ℂ K q hq)
    (h₂ : H) (x : SchattenEnd ℂ K p hp) :
    gammaSchattenTracePairing hpq (GammaRadonifying.rankOne h₁ y) (GammaRadonifying.rankOne h₂ x) =
      ⟪h₂, h₁⟫_ℂ *
        ((adjoint y.toContinuousLinearMap).comp x.toContinuousLinearMap).operatorTrace := by
  rw [gammaSchattenTracePairing_rankOne_left hpq h₁ y (GammaRadonifying.rankOne h₂ x),
    GammaRadonifying.rankOne_apply]
  have hcomp :
      (adjoint y.toContinuousLinearMap).comp (⟪h₂, h₁⟫_ℂ • x).toContinuousLinearMap =
        ⟪h₂, h₁⟫_ℂ • ((adjoint y.toContinuousLinearMap).comp x.toContinuousLinearMap) := by
    ext v; simp [OperatorGauge.Carrier.toContinuousLinearMap_smul]
  rw [hcomp, ContinuousLinearMap.operatorTrace_smul]

theorem gammaSchattenTracePairing_rankOne_right {p q : ℝ} {hp : 1 ≤ p} {hq : 1 ≤ q}
    (hpq : 1 / p + 1 / q = 1) (S : GammaRadonifying H (SchattenEnd ℂ K q hq))
    (h : H) (x : SchattenEnd ℂ K p hp) :
    gammaSchattenTracePairing hpq S (GammaRadonifying.rankOne h x) =
      ((adjoint (S h).toContinuousLinearMap).comp x.toContinuousLinearMap).operatorTrace := by
  let L_rhs : GammaRadonifying H (SchattenEnd ℂ K q hq) →L[ℂ] ℂ :=
    LinearMap.mkContinuous
      { toFun := fun R ↦ conj (((adjoint (R h).toContinuousLinearMap).comp
          x.toContinuousLinearMap).operatorTrace)
        map_add' := fun R₁ R₂ ↦ by
          have htc (R : GammaRadonifying H (SchattenEnd ℂ K q hq)) :
              (adjoint (R h).toContinuousLinearMap).comp x.toContinuousLinearMap ∈
                ((OperatorIdealFamily.traceClass ℂ).operatorGauge K K).finiteSubmodule :=
            adjoint_comp_mem_traceClass_of_holder hp hq hpq (R h).mem_finiteSubmodule
              x.mem_finiteSubmodule
          have hcomp :
              (adjoint ((R₁ + R₂) h).toContinuousLinearMap).comp x.toContinuousLinearMap =
                (adjoint (R₁ h).toContinuousLinearMap).comp x.toContinuousLinearMap +
                  (adjoint (R₂ h).toContinuousLinearMap).comp x.toContinuousLinearMap := by
            ext v
            rw [GammaRadonifying.add_apply, OperatorGauge.Carrier.toContinuousLinearMap_add,
              map_add, comp_apply, add_apply, add_apply, comp_apply, comp_apply]
          rw [hcomp, ContinuousLinearMap.operatorTrace_add_of_mem_traceClass (htc R₁) (htc R₂),
            map_add]
        map_smul' := fun c R ↦ by
          have hcomp :
              (adjoint ((c • R) h).toContinuousLinearMap).comp x.toContinuousLinearMap =
                conj c • ((adjoint (R h).toContinuousLinearMap).comp x.toContinuousLinearMap) := by
            ext v
            rw [GammaRadonifying.smul_apply, OperatorGauge.Carrier.toContinuousLinearMap_smul,
              comp_apply, map_smulₛₗ, starRingEnd_apply, smul_apply, smul_apply, comp_apply]
          rw [hcomp, ContinuousLinearMap.operatorTrace_smul, RingHom.id_apply, smul_eq_mul,
            map_mul, Complex.conj_conj] }
      (‖h‖ * ‖x‖) fun R ↦ by
        dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
        rw [Complex.norm_conj]
        have h1 := SchattenEnd.norm_operatorTrace_adjoint_comp_le hpq (R h) x
        have hRh : ‖R h‖ ≤ ‖R‖ * ‖h‖ :=
          (R.toContinuousLinearMap.le_opNorm h).trans
            (mul_le_mul_of_nonneg_right (GammaRadonifying.norm_toContinuousLinearMap_le R)
              (norm_nonneg h))
        calc ‖((adjoint (R h).toContinuousLinearMap).comp x.toContinuousLinearMap).operatorTrace‖
            ≤ ‖R h‖ * ‖x‖ := h1
          _ ≤ (‖R‖ * ‖h‖) * ‖x‖ := mul_le_mul_of_nonneg_right hRh (norm_nonneg x)
          _ = (‖h‖ * ‖x‖) * ‖R‖ := by ring
  have heq :
      (gammaSchattenDualAux (H := H) (K := K) (q := q) (hq := hq) hpq
          (GammaRadonifying.rankOne h x) :
        GammaRadonifying H (SchattenEnd ℂ K q hq) → ℂ) =
      (L_rhs : GammaRadonifying H (SchattenEnd ℂ K q hq) → ℂ) := by
    apply (denseRange_finiteRankSchattenGamma q hq).equalizer
      (gammaSchattenDualAux hpq (GammaRadonifying.rankOne h x)).continuous L_rhs.continuous
    funext R
    obtain ⟨n, e, _, hR⟩ := exists_orthonormal_rep_finiteRankSchattenGamma R.2
    suffices hs : gammaSchattenTracePairing hpq R.1 (GammaRadonifying.rankOne h x) =
        ((adjoint (R.1 h).toContinuousLinearMap).comp x.toContinuousLinearMap).operatorTrace by
      have hL : (gammaSchattenDualAux hpq (GammaRadonifying.rankOne h x)) R.1 =
          conj (gammaSchattenTracePairing hpq R.1 (GammaRadonifying.rankOne h x)) := by
        rw [gammaSchattenTracePairing_eq_conj_aux, Complex.conj_conj]
      change (gammaSchattenDualAux hpq (GammaRadonifying.rankOne h x)) R.1 = L_rhs R.1
      rw [hL, hs]; rfl
    conv_lhs => rw [hR]
    rw [gammaSchattenTracePairing_sum_rankOne_left]
    have hRh : R.1 h = ∑ i : Fin n, ⟪e i, h⟫_ℂ • R.1 (e i) := by
      conv_lhs => rw [hR]
      simp only [GammaRadonifying.sum_apply, GammaRadonifying.rankOne_apply]
    have hcomp_sum :
        (adjoint (R.1 h).toContinuousLinearMap).comp x.toContinuousLinearMap =
          ∑ i : Fin n, ⟪h, e i⟫_ℂ •
            ((adjoint (R.1 (e i)).toContinuousLinearMap).comp x.toContinuousLinearMap) := by
      rw [hRh, toCLM_sum_gsd, map_sum]
      ext v
      rw [comp_apply, sum_apply, sum_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [OperatorGauge.Carrier.toContinuousLinearMap_smul, map_smulₛₗ, starRingEnd_apply,
        Complex.star_def, inner_conj_symm, smul_apply, smul_apply, comp_apply]
    let bK := (exists_hilbertBasis ℂ K).choose_spec.choose
    have htc (i : Fin n) :
        (adjoint (R.1 (e i)).toContinuousLinearMap).comp x.toContinuousLinearMap ∈
          ((OperatorIdealFamily.traceClass ℂ).operatorGauge K K).finiteSubmodule :=
      adjoint_comp_mem_traceClass_of_holder hp hq hpq (R.1 (e i)).mem_finiteSubmodule
        x.mem_finiteSubmodule
    rw [hcomp_sum, ContinuousLinearMap.operatorTrace_finset_sum]
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [ContinuousLinearMap.operatorTrace_smul, GammaRadonifying.rankOne_apply]
      have hcomp_i :
          (adjoint (R.1 (e i)).toContinuousLinearMap).comp
              (⟪h, e i⟫_ℂ • x).toContinuousLinearMap =
            ⟪h, e i⟫_ℂ •
              ((adjoint (R.1 (e i)).toContinuousLinearMap).comp x.toContinuousLinearMap) := by
        ext v; simp [OperatorGauge.Carrier.toContinuousLinearMap_smul]
      rw [hcomp_i, ContinuousLinearMap.operatorTrace_smul]
    · intro i _
      exact ContinuousLinearMap.hasSummableDiagonalTrace_of_mem_traceClass
        (Submodule.smul_mem _ _ (htc i)) bK
  have hS := congrArg conj (congrFun heq S)
  simpa [gammaSchattenTracePairing_eq_conj_aux, L_rhs] using hS

theorem gammaSchattenTracePairing_sum_rankOne_orthonormal {p q : ℝ} {hp : 1 ≤ p} {hq : 1 ≤ q}
    (hpq : 1 / p + 1 / q = 1) {n : ℕ} {e : Fin n → H} (he : Orthonormal ℂ e)
    (y : Fin n → SchattenEnd ℂ K q hq) (x : Fin n → SchattenEnd ℂ K p hp) :
    gammaSchattenTracePairing hpq
        (∑ j : Fin n, GammaRadonifying.rankOne (e j) (y j))
        (∑ j : Fin n, GammaRadonifying.rankOne (e j) (x j)) =
      ∑ j : Fin n,
        ((adjoint (y j).toContinuousLinearMap).comp (x j).toContinuousLinearMap).operatorTrace := by
  rw [gammaSchattenTracePairing_sum_rankOne_left]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have heval : (∑ k : Fin n, GammaRadonifying.rankOne (e k) (x k)) (e j) = x j := by
    simp only [GammaRadonifying.sum_apply, GammaRadonifying.rankOne_apply]
    rw [Finset.sum_eq_single j]
    · rw [inner_self_eq_norm_sq_to_K, he.1 j]; simp
    · intro k _ hkj; rw [he.2 hkj, zero_smul]
    · intro h; exact absurd (Finset.mem_univ j) h
  rw [heval]

theorem gammaSchattenTracePairing_eq_iff_left {p q : ℝ} {hp : 1 ≤ p} {hq : 1 ≤ q}
    (hpq : 1 / p + 1 / q = 1) (S₁ S₂ : GammaRadonifying H (SchattenEnd ℂ K q hq)) :
    (∀ T : GammaRadonifying H (SchattenEnd ℂ K p hp),
        gammaSchattenTracePairing hpq S₁ T = gammaSchattenTracePairing hpq S₂ T) ↔
      S₁ = S₂ := by
  refine ⟨fun h ↦ GammaRadonifying.ext_apply fun u ↦ OperatorGauge.Carrier.ext <|
      ContinuousLinearMap.ext fun v ↦ ext_inner_right ℂ fun w ↦ ?_,
    fun h T ↦ by rw [h]⟩
  have heq := h (GammaRadonifying.rankOne u (SchattenSpace.rankOne p hp v w))
  rw [gammaSchattenTracePairing_rankOne_right, gammaSchattenTracePairing_rankOne_right] at heq
  have htr (S : GammaRadonifying H (SchattenEnd ℂ K q hq)) :
      ((adjoint (S u).toContinuousLinearMap).comp
          (SchattenSpace.rankOne p hp v w).toContinuousLinearMap).operatorTrace =
        ⟪(S u).toContinuousLinearMap v, w⟫_ℂ := by
    have hcomp :
        (adjoint (S u).toContinuousLinearMap).comp
            (SchattenSpace.rankOne p hp v w).toContinuousLinearMap =
          InnerProductSpace.rankOne ℂ
            ((adjoint (S u).toContinuousLinearMap) w) v := by
      ext z
      simp only [comp_apply, SchattenSpace.toContinuousLinearMap_rankOne,
        ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
        InnerProductSpace.rankOne_apply, map_smul]
    rw [hcomp, ContinuousLinearMap.operatorTrace_rankOne, adjoint_inner_right]
  have hinner : ⟪(S₁ u).toContinuousLinearMap v, w⟫_ℂ = ⟪(S₂ u).toContinuousLinearMap v, w⟫_ℂ := by
    rw [← htr S₁, ← htr S₂, heq]
  exact hinner

end GammaSchattenPairing

/-! ### Section 3: Topological Trace Duality `γ(H, S_p(K))* ≅ γ(H, S_q(K))` -/

section TopologicalDuality

/-- **Topological trace duality `γ(H, S_p(K))* ≅ γ(H, S_q(K))` (`thm:gr-gamma-schatten-duality`):**
for every `1 < p < ∞` and conjugate `q` (`1 / p + 1 / q = 1`), there exists `K_p > 0` depending
**only** on `p` (uniform across all complete complex Hilbert spaces `H` and `K`) such that every
continuous linear functional `Λ : GammaRadonifying H (SchattenEnd ℂ K p hp) →L[ℂ] ℂ` is represented
uniquely via `gammaSchattenTracePairing hpq S` with `S : GammaRadonifying H (SchattenEnd ℂ K q hq)`
satisfying `‖Λ‖ ≤ ‖S‖` and `‖S‖ ≤ K_p * ‖Λ‖`. -/
theorem existsUnique_gammaSchattenTracePairing_representation
    {p q : ℝ} (hp1 : 1 < p) {hp : 1 ≤ p} {hq : 1 ≤ q} (hpq : 1 / p + 1 / q = 1) :
    ∃ K_p > 0, ∀ (H K : Type*)
      [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
      (Λ : GammaRadonifying H (SchattenEnd ℂ K p hp) →L[ℂ] ℂ),
      ∃! S : GammaRadonifying H (SchattenEnd ℂ K q hq),
        (∀ T : GammaRadonifying H (SchattenEnd ℂ K p hp),
          Λ T = gammaSchattenTracePairing hpq S T) ∧
        ‖Λ‖ ≤ ‖S‖ ∧ ‖S‖ ≤ K_p * ‖Λ‖ := by
  have hpq_hc : p.HolderConjugate q :=
    Real.holderConjugate_iff.2 ⟨hp1, by simpa only [one_div] using hpq⟩
  have hq1 : 1 < q := hpq_hc.symm.lt
  obtain ⟨K_dual, hKdual_pos, hDual⟩ :=
    complexGaussianSecondMoment_le_mul_sSup_tracePairing hq1 (p := q) (q := p)
      (by rw [add_comm]; exact hpq)
  obtain ⟨C_q, _, hCotype⟩ := schatten_hasGaussianCotype_max hq1
  refine ⟨K_dual, hKdual_pos, fun H K _ _ _ _ _ _ Λ ↦ ?_⟩
  let φ_u (u : H) : StrongDual ℂ (SchattenEnd ℂ K p hpq_hc.lt.le) :=
    LinearMap.mkContinuous
      { toFun := fun x ↦ Λ (GammaRadonifying.rankOne u x)
        map_add' := fun x₁ x₂ ↦ by
          have hadd : GammaRadonifying.rankOne u (x₁ + x₂) =
              GammaRadonifying.rankOne u x₁ + GammaRadonifying.rankOne u x₂ := by
            apply GammaRadonifying.ext_apply; intro v
            simp only [GammaRadonifying.add_apply, GammaRadonifying.rankOne_apply, smul_add]
          rw [hadd, map_add]
        map_smul' := fun c x ↦ by
          have hsmul : GammaRadonifying.rankOne u (c • x) =
              c • GammaRadonifying.rankOne u x := by
            apply GammaRadonifying.ext_apply; intro v
            rw [GammaRadonifying.smul_apply, GammaRadonifying.rankOne_apply,
              GammaRadonifying.rankOne_apply, smul_comm]
          rw [hsmul, map_smul]; rfl }
      (‖Λ‖ * ‖u‖) fun x ↦ by
        refine (Λ.le_opNorm _).trans ?_
        rw [GammaRadonifying.norm_rankOne, mul_assoc]
  have hS_u : ∀ u : H, ∃ W : SchattenEnd ℂ K q hq,
      ‖W‖ ≤ ‖Λ‖ * ‖u‖ ∧
      ∀ x : SchattenEnd ℂ K p hp,
        Λ (GammaRadonifying.rankOne u x) =
          ((adjoint W.toContinuousLinearMap).comp x.toContinuousLinearMap).operatorTrace := by
    intro u
    obtain ⟨W, hW_norm, hW_rep⟩ := exists_schatten_dual_representation hpq_hc (φ_u u)
    have hφ_le : ‖φ_u u‖ ≤ ‖Λ‖ * ‖u‖ :=
      LinearMap.mkContinuous_norm_le _ (mul_nonneg (norm_nonneg Λ) (norm_nonneg u)) _
    exact ⟨W, hW_norm.trans hφ_le, fun x ↦ hW_rep x⟩
  choose S_fun hS_norm hS_rep using hS_u
  have hS_tr_uniq (u : H) (W₁ W₂ : SchattenEnd ℂ K q hq)
      (hW : ∀ x : SchattenEnd ℂ K p hp,
        ((adjoint W₁.toContinuousLinearMap).comp x.toContinuousLinearMap).operatorTrace =
        ((adjoint W₂.toContinuousLinearMap).comp x.toContinuousLinearMap).operatorTrace) :
      W₁ = W₂ := by
    refine OperatorGauge.Carrier.ext <| ContinuousLinearMap.ext fun v ↦
      ext_inner_right ℂ fun w ↦ ?_
    have heq := hW (SchattenSpace.rankOne p hp v w)
    have htr (W : SchattenEnd ℂ K q hq) :
        ((adjoint W.toContinuousLinearMap).comp
            (SchattenSpace.rankOne p hp v w).toContinuousLinearMap).operatorTrace =
          ⟪W.toContinuousLinearMap v, w⟫_ℂ := by
      have hcomp :
          (adjoint W.toContinuousLinearMap).comp
              (SchattenSpace.rankOne p hp v w).toContinuousLinearMap =
            InnerProductSpace.rankOne ℂ ((adjoint W.toContinuousLinearMap) w) v := by
        ext z
        simp only [comp_apply, SchattenSpace.toContinuousLinearMap_rankOne,
          ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
          InnerProductSpace.rankOne_apply, map_smul]
      rw [hcomp, ContinuousLinearMap.operatorTrace_rankOne, adjoint_inner_right]
    rwa [htr W₁, htr W₂] at heq
  let S₀ : H →L[ℂ] SchattenEnd ℂ K q hq :=
    LinearMap.mkContinuous
      { toFun := S_fun
        map_add' := fun u₁ u₂ ↦ by
          refine hS_tr_uniq (u₁ + u₂) (S_fun (u₁ + u₂)) (S_fun u₁ + S_fun u₂) fun x ↦ ?_
          rw [← hS_rep (u₁ + u₂) x]
          have hadd : GammaRadonifying.rankOne (u₁ + u₂) x =
              GammaRadonifying.rankOne u₁ x + GammaRadonifying.rankOne u₂ x := by
            apply GammaRadonifying.ext_apply; intro v
            simp only [GammaRadonifying.add_apply, GammaRadonifying.rankOne_apply, inner_add_left,
              add_smul]
          rw [hadd, map_add, hS_rep u₁ x, hS_rep u₂ x]
          have htc (W : SchattenEnd ℂ K q hq) :
              (adjoint W.toContinuousLinearMap).comp x.toContinuousLinearMap ∈
                ((OperatorIdealFamily.traceClass ℂ).operatorGauge K K).finiteSubmodule :=
            adjoint_comp_mem_traceClass_of_holder hp hq hpq W.mem_finiteSubmodule
              x.mem_finiteSubmodule
          have hcomp :
              (adjoint (S_fun u₁ + S_fun u₂).toContinuousLinearMap).comp x.toContinuousLinearMap =
                (adjoint (S_fun u₁).toContinuousLinearMap).comp x.toContinuousLinearMap +
                  (adjoint (S_fun u₂).toContinuousLinearMap).comp x.toContinuousLinearMap := by
            ext v
            simp only [OperatorGauge.Carrier.toContinuousLinearMap_add, map_add, comp_apply,
              add_apply]
          rw [hcomp]
          exact (ContinuousLinearMap.operatorTrace_add_of_mem_traceClass (htc _) (htc _)).symm
        map_smul' := fun c u ↦ by
          refine hS_tr_uniq (c • u) (S_fun (c • u)) (c • S_fun u) fun x ↦ ?_
          rw [← hS_rep (c • u) x]
          have hsmul : GammaRadonifying.rankOne (c • u) x =
              conj c • GammaRadonifying.rankOne u x := by
            apply GammaRadonifying.ext_apply; intro v
            simp only [GammaRadonifying.smul_apply, GammaRadonifying.rankOne_apply,
              inner_smul_left, mul_smul]
          rw [hsmul, map_smul, smul_eq_mul, hS_rep u x]
          have hcomp :
              (adjoint (c • S_fun u).toContinuousLinearMap).comp x.toContinuousLinearMap =
                conj c •
                  ((adjoint (S_fun u).toContinuousLinearMap).comp x.toContinuousLinearMap) := by
            ext v
            rw [OperatorGauge.Carrier.toContinuousLinearMap_smul, comp_apply, map_smulₛₗ,
              starRingEnd_apply, smul_apply, smul_apply, comp_apply]
          rw [hcomp, ContinuousLinearMap.operatorTrace_smul] }
      ‖Λ‖ fun u ↦ hS_norm u
  have hGauge_le : gammaInftyGauge H (SchattenEnd ℂ K q hq) S₀ ≤ ENNReal.ofReal (K_dual * ‖Λ‖) := by
    rw [gammaInftyGauge_def]
    refine iSup_le fun n ↦ iSup_le fun ⟨e, he⟩ ↦ ENNReal.ofReal_le_ofReal ?_
    refine (hDual K n (fun j ↦ S₀ (e j))).trans (mul_le_mul_of_nonneg_left ?_ hKdual_pos.le)
    refine csSup_le ⟨0, 0, by simp, by simp⟩ ?_
    rintro _ ⟨x, hx_le, rfl⟩
    have hconj :
        ∑ j : Fin n, ((adjoint (x j).toContinuousLinearMap).comp
            (S₀ (e j)).toContinuousLinearMap).operatorTrace =
          conj (Λ (∑ j : Fin n, GammaRadonifying.rankOne (e j) (x j))) := by
      rw [map_sum, map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      change _ = conj (Λ (GammaRadonifying.rankOne (e j) (x j)))
      rw [hS_rep (e j) (x j)]
      have hpt :
          conj (((adjoint (S_fun (e j)).toContinuousLinearMap).comp
              (x j).toContinuousLinearMap).operatorTrace) =
            ((adjoint (x j).toContinuousLinearMap).comp
              (S₀ (e j)).toContinuousLinearMap).operatorTrace := by
        rw [← Complex.star_def, ← ContinuousLinearMap.operatorTrace_adjoint, adjoint_comp,
          adjoint_adjoint]
        rfl
      exact hpt.symm
    rw [hconj, Complex.norm_conj]
    calc ‖Λ (∑ j : Fin n, GammaRadonifying.rankOne (e j) (x j))‖
        ≤ ‖Λ‖ * ‖∑ j : Fin n, GammaRadonifying.rankOne (e j) (x j)‖ := Λ.le_opNorm _
      _ = ‖Λ‖ * complexGaussianSecondMoment x := by
          rw [GammaRadonifying.norm_sum_rankOne_orthonormal he x]
      _ ≤ ‖Λ‖ * 1 := mul_le_mul_of_nonneg_left hx_le (norm_nonneg Λ)
      _ = ‖Λ‖ := mul_one _
  have hGauge_lt : gammaInftyGauge H (SchattenEnd ℂ K q hq) S₀ < ∞ :=
    hGauge_le.trans_lt ENNReal.ofReal_lt_top
  obtain ⟨S, ⟨hS_eq, hS_norm_eq⟩, _⟩ :=
    exists_gammaRadonifying_of_gammaInftyGauge_lt_top (le_max_right q 2) (hCotype K) hGauge_lt
  have hS_norm_le : ‖S‖ ≤ K_dual * ‖Λ‖ := by
    rw [hS_norm_eq]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hGauge_le).trans_eq
      (ENNReal.toReal_ofReal (mul_nonneg hKdual_pos.le (norm_nonneg Λ)))
  have hS_rep_all : ∀ T : GammaRadonifying H (SchattenEnd ℂ K p hp),
      Λ T = gammaSchattenTracePairing hpq S T := by
    have hclm : (Λ : GammaRadonifying H (SchattenEnd ℂ K p hp) → ℂ) =
        (gammaSchattenTracePairingCLM hpq S : GammaRadonifying H (SchattenEnd ℂ K p hp) → ℂ) := by
      apply (denseRange_finiteRankSchattenGamma p hp).equalizer
        Λ.continuous (gammaSchattenTracePairingCLM hpq S).continuous
      funext T
      change Λ T.1 = gammaSchattenTracePairingCLM hpq S T.1
      refine Submodule.span_induction (p := fun R _ ↦ Λ R = gammaSchattenTracePairingCLM hpq S R)
        ?_ ?_ ?_ ?_ T.2
      · rintro _ ⟨u, x, rfl⟩
        rw [gammaSchattenTracePairingCLM_apply, gammaSchattenTracePairing_rankOne_right,
          hS_rep u x]
        have hSu : S u = S_fun u := by
          change S.toContinuousLinearMap u = S₀ u; rw [hS_eq]
        rw [hSu]
      · simp
      · intro R₁ R₂ _ _ h1 h2; simp only [map_add] at h1 h2 ⊢; rw [h1, h2]
      · intro c R _ h1; simp only [map_smul, smul_eq_mul] at h1 ⊢; rw [h1]
    intro T; exact congrFun hclm T
  have hΛ_le_S : ‖Λ‖ ≤ ‖S‖ := ContinuousLinearMap.opNorm_le_bound Λ (norm_nonneg S) fun T ↦ by
    rw [hS_rep_all T, mul_comm]
    exact (norm_gammaSchattenTracePairing_le hpq S T).trans_eq (mul_comm _ _)
  refine ⟨S, ⟨hS_rep_all, hΛ_le_S, hS_norm_le⟩, fun S' ⟨hS'_rep, _, _⟩ ↦ ?_⟩
  exact (gammaSchattenTracePairing_eq_iff_left hpq S' S).1 fun T ↦ by
    rw [← hS'_rep T, ← hS_rep_all T]

end TopologicalDuality

end TauCeti
