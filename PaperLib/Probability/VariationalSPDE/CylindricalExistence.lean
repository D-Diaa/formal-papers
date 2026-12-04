module

public import PaperLib.Probability.VariationalSPDE.CylindricalDensity

import TauCeti.Probability.Martingale.ContinuousLimit

/-!
# Existence of Cylindrical Hilbert–Schmidt Wiener Integrals

This module provides reusable integrability helpers for squared Hilbert–Schmidt norms of
progressive processes and constructs the continuous $L^2$ martingale cylindrical Hilbert–Schmidt
Wiener integral on `[0, T]` (`ProbabilityTheory.exists_isCylindricalHSWienerIntegral_martingale`,
`ProbabilityTheory.exists_isCylindricalHSWienerIntegral`).

## Main declarations

* `ProbabilityTheory.abs_hilbertSchmidtNorm_sub_le`,
  `ProbabilityTheory.integrable_setIntegral_Icc_of_isStronglyProgressiveOn`,
  `ProbabilityTheory.integrable_hsStepApprox_norm_sq`,
  `ProbabilityTheory.integrable_hs_diff_norm_sq`
* `ProbabilityTheory.exists_isCylindricalHSWienerIntegral_martingale`,
  `ProbabilityTheory.exists_isCylindricalHSWienerIntegral`
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Finset TauCeti TauCeti.Probability
open scoped NNReal ENNReal InnerProductSpace Topology

namespace ProbabilityTheory

/-! ### Reusable Hilbert–Schmidt integrability helpers -/

section HSIntegrability

variable {Ω κ U H : Type*} {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}

omit [CompleteSpace H] in
/-- Reverse triangle inequality for the Hilbert–Schmidt norm. -/
theorem abs_hilbertSchmidtNorm_sub_le {S T : U →L[ℝ] H}
    (hS : S.IsHilbertSchmidt) (hT : T.IsHilbertSchmidt) :
    |S.hilbertSchmidtNorm - T.hilbertSchmidtNorm| ≤ (S - T).hilbertSchmidtNorm := by
  obtain ⟨_, b, -⟩ := exists_hilbertBasis ℝ U
  have h1 : S.hilbertSchmidtNorm ≤ (S - T).hilbertSchmidtNorm + T.hilbertSchmidtNorm := by
    have heq : S = (S - T) + T := by abel
    conv_lhs => rw [heq]
    exact ContinuousLinearMap.hilbertSchmidtNorm_add_le (S - T) T b
      ((hS.sub hT).hilbertSchmidtEnergy_ne_top b)
  have h2 : T.hilbertSchmidtNorm ≤ (S - T).hilbertSchmidtNorm + S.hilbertSchmidtNorm := by
    have heq : T = (T - S) + S := by abel
    have hneg : (T - S).hilbertSchmidtNorm = (S - T).hilbertSchmidtNorm := by
      rw [show T - S = (-1 : ℝ) • (S - T) by simp, ContinuousLinearMap.hilbertSchmidtNorm_smul]
      simp
    conv_lhs => rw [heq]
    rw [← hneg]
    exact ContinuousLinearMap.hilbertSchmidtNorm_add_le (T - S) S b
      ((hT.sub hS).hilbertSchmidtEnergy_ne_top b)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Dominated integrability of time-slices and time-integrals on `[0, t]` (`t ≤ T`) for a
nonnegative real-valued strongly progressive process on `[0, T]`. -/
theorem integrable_setIntegral_Icc_of_isStronglyProgressiveOn {T t : ℝ≥0} (ht : t ≤ T)
    {f : ℝ≥0 → Ω → ℝ} {g : ℝ → Ω → ℝ}
    (hf_prog : IsStronglyProgressiveOn ℱ T f)
    (hf_nn : ∀ s ≤ t, ∀ ω, 0 ≤ f s ω)
    (hg_int_ae : ∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ g s ω) (Set.Icc 0 t))
    (hg_int : Integrable (fun ω ↦ ∫ s in Set.Icc (0 : ℝ) t, g s ω) P)
    (hfg : ∀ᵐ ω ∂P, ∀ s ∈ Set.Icc (0 : ℝ) t, f s.toNNReal ω ≤ g s ω) :
    (∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ f s.toNNReal ω) (Set.Icc 0 t)) ∧
      Integrable (fun ω ↦ ∫ s in Set.Icc (0 : ℝ) t, f s.toNNReal ω) P := by
  have hsub_t : Set.Icc (0 : ℝ) t ⊆ Set.Icc (0 : ℝ) T :=
    Set.Icc_subset_Icc_right (NNReal.coe_le_coe.mpr ht)
  have hf_int_ae : ∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ f s.toNNReal ω) (Set.Icc 0 t) := by
    filter_upwards [hg_int_ae, hfg] with ω hωg hωfg
    have hsm : AEStronglyMeasurable (fun s : ℝ ↦ f s.toNNReal ω)
        (volume.restrict (Set.Icc (0 : ℝ) t)) :=
      ((hf_prog.stronglyMeasurable_indicator_Icc.comp_measurable
        (measurable_id.prodMk (measurable_const (a := ω)))).aestronglyMeasurable.mono_measure
        (Measure.restrict_mono hsub_t le_rfl)).congr
        ((ae_restrict_mem measurableSet_Icc).mono fun s hs ↦ by
          dsimp only [Function.comp_apply, id_eq]
          exact Set.indicator_of_mem (hsub_t hs) _)
    refine hωg.mono' hsm ((ae_restrict_mem measurableSet_Icc).mono fun s hs ↦ ?_)
    rw [Real.norm_of_nonneg (hf_nn s.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hs.2) ω)]
    exact hωfg s hs
  refine ⟨hf_int_ae, hg_int.mono' ?_ ?_⟩
  · have hprod_T : StronglyMeasurable (Function.uncurry fun ω s ↦
        (Set.Icc (0 : ℝ) T).indicator (fun s ↦ f s.toNNReal ω) s) :=
      hf_prog.stronglyMeasurable_indicator_Icc.comp_measurable measurable_swap
    have hset : MeasurableSet {q : Ω × ℝ | q.2 ∈ Set.Icc (0 : ℝ) t} :=
      measurableSet_Icc.preimage measurable_snd
    have hprod_t : StronglyMeasurable (Function.uncurry fun ω s ↦
        (Set.Icc (0 : ℝ) t).indicator (fun s ↦
          (Set.Icc (0 : ℝ) T).indicator (fun s ↦ f s.toNNReal ω) s) s) := by
      have heq : (Function.uncurry fun ω s ↦ (Set.Icc (0 : ℝ) t).indicator (fun s ↦
          (Set.Icc (0 : ℝ) T).indicator (fun s ↦ f s.toNNReal ω) s) s) =
          Set.indicator {q : Ω × ℝ | q.2 ∈ Set.Icc (0 : ℝ) t}
            (Function.uncurry fun ω s ↦ (Set.Icc (0 : ℝ) T).indicator
              (fun s ↦ f s.toNNReal ω) s) := by
        ext ⟨ω, s⟩; by_cases hs : s ∈ Set.Icc (0 : ℝ) t <;> simp [Set.indicator]
      rw [heq]; exact hprod_T.indicator hset
    refine (hprod_t.integral_prod_right (ν := volume)).aestronglyMeasurable.congr
      (Eventually.of_forall fun ω ↦ ?_)
    dsimp only
    rw [← integral_indicator measurableSet_Icc]
    refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
    by_cases hs : s ∈ Set.Icc (0 : ℝ) t
    · simp [Set.indicator_of_mem hs, Set.indicator_of_mem (hsub_t hs)]
    · simp [Set.indicator_of_notMem hs]
  · filter_upwards [hf_int_ae, hg_int_ae, hfg] with ω hωf hωg hωfg
    rw [Real.norm_of_nonneg (setIntegral_nonneg measurableSet_Icc fun s hs ↦
      hf_nn s.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hs.2) ω)]
    exact setIntegral_mono_on hωf hωg measurableSet_Icc hωfg

/-- Both time-slice integrability and outer `P`-integrability hold for the squared Hilbert–Schmidt
norm of any elementary step approximant `hsStepApprox`. -/
theorem integrable_hsStepApprox_norm_sq [TopologicalSpace.SeparableSpace U]
    (e : HilbertBasis κ ℝ U) {T t : ℝ≥0} (ht : t ≤ T)
    {n : ℕ} {F : Finset κ} {τ : ℕ → ℝ≥0} {Ψ : ℕ → Ω → (U →L[ℝ] H)}
    (hτ : MonotoneOn τ (Set.Iic n))
    (hΨm : ∀ i < n, ∀ k ∈ F, StronglyMeasurable[ℱ (τ i)] (fun ω ↦ Ψ i ω (e k)))
    (hΨ₂ : ∀ i < n, ∀ k ∈ F, MemLp (fun ω ↦ Ψ i ω (e k)) 2 P) :
    (∀ ω, IntegrableOn (fun s : ℝ ↦ (hsStepApprox e F τ Ψ n s ω).hilbertSchmidtNorm ^ 2)
      (Set.Icc 0 t)) ∧
      Integrable (fun ω ↦ ∫ s in Set.Icc (0 : ℝ) t,
        (hsStepApprox e F τ Ψ n s ω).hilbertSchmidtNorm ^ 2) P := by
  classical
  have hsub_t : Set.Icc (0 : ℝ) t ⊆ Set.Icc (0 : ℝ) T :=
    Set.Icc_subset_Icc_right (NNReal.coe_le_coe.mpr ht)
  have hS_prog := hs_norm_sq_isStronglyProgressiveOn e
    (hsStepApprox_isStronglyProgressiveOn e T hΨm)
    (fun r _ ω ↦ isHilbertSchmidt_hsStepApprox e F τ Ψ n r ω)
  have hfin_sum : ∀ (I : Finset ℕ) (f : ℕ → (U →L[ℝ] H)),
      (∀ i ∈ I, (f i).IsHilbertSchmidt) →
      (∑ i ∈ I, f i).hilbertSchmidtNorm ≤ ∑ i ∈ I, (f i).hilbertSchmidtNorm := by
    intro I f hf
    induction I using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      obtain ⟨_, bU, -⟩ := exists_hilbertBasis ℝ U
      have ha_hs := hf a (Finset.mem_insert_self _ _)
      refine (ContinuousLinearMap.hilbertSchmidtNorm_add_le _ _ bU
        (ha_hs.hilbertSchmidtEnergy_ne_top bU)).trans ?_
      gcongr
      exact ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
  refine ⟨fun ω ↦ ?_, ?_⟩
  · have hsm : AEStronglyMeasurable
        (fun s : ℝ ↦ (hsStepApprox e F τ Ψ n s ω).hilbertSchmidtNorm ^ 2)
        (volume.restrict (Set.Icc (0 : ℝ) t)) :=
      ((hS_prog.stronglyMeasurable_indicator_Icc.comp_measurable
        (measurable_id.prodMk (measurable_const (a := ω)))).aestronglyMeasurable.mono_measure
        (Measure.restrict_mono hsub_t le_rfl)).congr
        ((ae_restrict_mem measurableSet_Icc).mono fun s hs ↦ by
          dsimp only [Function.comp_apply, id_eq]
          rw [Set.indicator_of_mem (hsub_t hs), Real.coe_toNNReal s hs.1])
    have hbd (s : ℝ) : (hsStepApprox e F τ Ψ n s ω).hilbertSchmidtNorm ^ 2 ≤
        (n : ℝ) * ∑ i ∈ Finset.range n, ∑ k ∈ F, ‖Ψ i ω (e k)‖ ^ 2 := by
      have hnorm : (hsStepApprox e F τ Ψ n s ω).hilbertSchmidtNorm ≤
          ∑ i ∈ Finset.range n, Real.sqrt (∑ k ∈ F, ‖Ψ i ω (e k)‖ ^ 2) := by
        rw [hsStepApprox_def]
        refine (hfin_sum _ _ fun i _ ↦ ?_).trans (Finset.sum_le_sum fun i _ ↦ ?_)
        · by_cases hs : s ∈ Set.Ioc (τ i : ℝ) (τ (i + 1) : ℝ)
          · rw [Set.indicator_of_mem hs]; exact isHilbertSchmidt_finiteRank e F _
          · rw [Set.indicator_of_notMem hs]; exact ContinuousLinearMap.isHilbertSchmidt_zero
        · by_cases hs : s ∈ Set.Ioc (τ i : ℝ) (τ (i + 1) : ℝ)
          · rw [Set.indicator_of_mem hs]
            have hhs := isHilbertSchmidt_finiteRank e F (fun k ↦ Ψ i ω (e k))
            have hTe (k : κ) := finiteRank_apply_hilbertBasis e F (fun l ↦ Ψ i ω (e l)) k
            have hsq : (∑ k ∈ F, (innerSL ℝ (e k)).smulRight (Ψ i ω (e k))).hilbertSchmidtNorm ^ 2 =
                ∑ k ∈ F, ‖Ψ i ω (e k)‖ ^ 2 := by
              rw [← hhs.tsum_norm_sq_apply e, tsum_eq_sum (s := F) fun k hk ↦ by simp [hTe k, hk]]
              exact Finset.sum_congr rfl fun k hk ↦ by simp [hTe k, hk]
            rw [← hsq, Real.sqrt_sq (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _)]
          · rw [Set.indicator_of_notMem hs, ContinuousLinearMap.hilbertSchmidtNorm_zero]
            exact Real.sqrt_nonneg _
      refine (pow_le_pow_left₀ (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _) hnorm 2).trans ?_
      have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.range n)
        (f := fun i ↦ Real.sqrt (∑ k ∈ F, ‖Ψ i ω (e k)‖ ^ 2))
      rw [Finset.card_range] at hcs
      exact hcs.trans (le_of_eq (by
        congr 1; exact Finset.sum_congr rfl fun i _ ↦
          Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)))
    exact (integrableOn_const (C := (n : ℝ) * ∑ i ∈ Finset.range n, ∑ k ∈ F, ‖Ψ i ω (e k)‖ ^ 2)
      (hs := measure_Icc_lt_top.ne)).mono' hsm
      (Eventually.of_forall fun s ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hbd s)
  · simp_rw [integral_hilbertSchmidtNorm_sq_hsStepApprox e F hτ Ψ t]
    exact integrable_finsetSum (Finset.range n) fun i hi ↦
      (integrable_finsetSum F fun k hk ↦
        (hΨ₂ i (Finset.mem_range.mp hi) k hk).norm.integrable_sq).const_mul _

/-- Integrability of the squared Hilbert–Schmidt norm of the difference of two square-integrable
strongly progressive Hilbert–Schmidt processes on `[0, t]` (`t ≤ T`). -/
theorem integrable_hs_diff_norm_sq [TopologicalSpace.SeparableSpace U]
    (e : HilbertBasis κ ℝ U) {T t : ℝ≥0} (ht : t ≤ T)
    {Φ₁ Φ₂ : ℝ≥0 → Ω → (U →L[ℝ] H)}
    (h1_prog : IsStronglyProgressiveOn ℱ T Φ₁) (h2_prog : IsStronglyProgressiveOn ℱ T Φ₂)
    (h1_hs : ∀ r ≤ T, ∀ ω, (Φ₁ r ω).IsHilbertSchmidt)
    (h2_hs : ∀ r ≤ T, ∀ ω, (Φ₂ r ω).IsHilbertSchmidt)
    (h1_ae : ∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ (Φ₁ s.toNNReal ω).hilbertSchmidtNorm ^ 2)
      (Set.Icc 0 t))
    (h2_ae : ∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ (Φ₂ s.toNNReal ω).hilbertSchmidtNorm ^ 2)
      (Set.Icc 0 t))
    (h1_int : Integrable (fun ω ↦ ∫ s in Set.Icc (0 : ℝ) t,
      (Φ₁ s.toNNReal ω).hilbertSchmidtNorm ^ 2) P)
    (h2_int : Integrable (fun ω ↦ ∫ s in Set.Icc (0 : ℝ) t,
      (Φ₂ s.toNNReal ω).hilbertSchmidtNorm ^ 2) P) :
    (∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ (Φ₁ s.toNNReal ω - Φ₂ s.toNNReal ω).hilbertSchmidtNorm ^ 2)
      (Set.Icc 0 t)) ∧
      Integrable (fun ω ↦ ∫ s in Set.Icc (0 : ℝ) t,
        (Φ₁ s.toNNReal ω - Φ₂ s.toNNReal ω).hilbertSchmidtNorm ^ 2) P := by
  have hd_prog := hs_norm_sq_isStronglyProgressiveOn e (h1_prog.sub h2_prog)
    (fun r hr ω ↦ (h1_hs r hr ω).sub (h2_hs r hr ω))
  refine integrable_setIntegral_Icc_of_isStronglyProgressiveOn ht hd_prog (fun _ _ _ ↦ sq_nonneg _)
    (g := fun s ω ↦ 2 * (Φ₁ s.toNNReal ω).hilbertSchmidtNorm ^ 2 +
      2 * (Φ₂ s.toNNReal ω).hilbertSchmidtNorm ^ 2) ?_ ?_ ?_
  · filter_upwards [h1_ae, h2_ae] with ω hω1 hω2
    exact (hω1.const_mul 2).add (hω2.const_mul 2)
  · refine ((h1_int.const_mul 2).add (h2_int.const_mul 2)).congr ?_
    filter_upwards [h1_ae, h2_ae] with ω hω1 hω2
    dsimp only [Pi.add_apply]
    rw [integral_add (hω1.const_mul 2) (hω2.const_mul 2), integral_const_mul, integral_const_mul]
  · refine Eventually.of_forall fun ω s hs ↦ ?_
    have hsT : s.toNNReal ≤ T := (Real.toNNReal_le_iff_le_coe.mpr hs.2).trans ht
    exact hilbertSchmidtNorm_sq_sub_le_two_mul (h1_hs s.toNNReal hsT ω) (h2_hs s.toNNReal hsT ω)

end HSIntegrability

/-! ### Existence of cylindrical Hilbert–Schmidt Wiener integrals -/

section HSWienerExistence

variable {Ω κ U H : Type*} {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [TopologicalSpace.SeparableSpace U]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [TopologicalSpace.SeparableSpace H]
  {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : κ → ℝ≥0 → Ω → ℝ}

/-- Existence of a cylindrical Hilbert–Schmidt Wiener integral on `[0, T]` that is simultaneously
a continuous `L²` martingale when stopped at `T`. -/
theorem exists_isCylindricalHSWienerIntegral_martingale
    (hβ : IsNormalCylindricalBrownian ℱ β P) (e : HilbertBasis κ ℝ U) (T : ℝ≥0)
    {Φ : ℝ≥0 → Ω → (U →L[ℝ] H)}
    (hΦ_prog : IsStronglyProgressiveOn ℱ T Φ)
    (hΦ_hs : ∀ t ≤ T, ∀ ω, (Φ t ω).IsHilbertSchmidt)
    (hΦ_int_ae : ∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2)
      (Set.Icc 0 T))
    (hΦ_int : Integrable (fun ω ↦ ∫ s in Set.Icc (0 : ℝ) T,
      (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2) P) :
    ∃ I : ℝ≥0 → Ω → H,
      IsCylindricalHSWienerIntegral ℱ P β e T Φ I ∧
      Martingale (fun t ω ↦ I (min t T) ω) ℱ P := by
  classical
  have : IsProbabilityMeasure P := hβ.isProbabilityMeasure
  obtain ⟨n, F, τ, Ψ, -, hτ, hΨm, -, hΨ₂, hstep_lim⟩ :=
    exists_hsStepApprox_tendsto e T hΦ_prog hΦ_hs hΦ_int_ae hΦ_int
  let S (m : ℕ) (s : ℝ) (ω : Ω) : U →L[ℝ] H := hsStepApprox e (F m) (τ m) (Ψ m) (n m) s ω
  let S_nn (m : ℕ) (r : ℝ≥0) (ω : Ω) : U →L[ℝ] H := S m (r : ℝ) ω
  let M (m : ℕ) (t : ℝ≥0) (ω : Ω) : H :=
    cylindricalElemIntegral e β (fun i ↦ min (τ m i) (min t T)) (Ψ m) (F m) (n m) ω
  have hS_prog (m : ℕ) : IsStronglyProgressiveOn ℱ T (S_nn m) :=
    hsStepApprox_isStronglyProgressiveOn e T (hΨm m)
  have hS_hs (m : ℕ) (r : ℝ≥0) (ω : Ω) : (S_nn m r ω).IsHilbertSchmidt :=
    isHilbertSchmidt_hsStepApprox e (F m) (τ m) (Ψ m) (n m) (r : ℝ) ω
  have hS_congr (m : ℕ) (t : ℝ≥0) (ω : Ω) :
      ∀ s ∈ Set.Icc (0 : ℝ) t, S_nn m s.toNNReal ω = S m s ω :=
    fun s hs ↦ by simp only [S_nn, Real.coe_toNNReal s hs.1]
  have hS_int (m : ℕ) {t : ℝ≥0} (ht : t ≤ T) :=
    integrable_hsStepApprox_norm_sq (ℱ := ℱ) (P := P) e ht (hτ m).monotoneOn (hΨm m) (hΨ₂ m)
  have hΦ_int_t {t : ℝ≥0} (ht : t ≤ T) :
      (∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2) (Set.Icc 0 t)) ∧
      Integrable (fun ω ↦ ∫ s in Set.Icc (0 : ℝ) t, (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2) P := by
    have hsub : Set.Icc (0 : ℝ) t ⊆ Set.Icc (0 : ℝ) T :=
      Set.Icc_subset_Icc_right (NNReal.coe_le_coe.mpr ht)
    refine ⟨hΦ_int_ae.mono fun ω hω ↦ hω.mono_set hsub,
      (integrable_setIntegral_Icc_of_isStronglyProgressiveOn ht
        (hs_norm_sq_isStronglyProgressiveOn e hΦ_prog hΦ_hs) (fun _ _ _ ↦ sq_nonneg _)
        (g := fun s ω ↦ (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2)
        (hΦ_int_ae.mono fun ω hω ↦ hω.mono_set hsub)
        (hΦ_int.mono' ?_ ?_) (Eventually.of_forall fun _ _ _ ↦ le_rfl)).2⟩
    · have hprod_T : StronglyMeasurable (Function.uncurry fun ω s ↦
          (Set.Icc (0 : ℝ) T).indicator (fun s ↦ (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2) s) :=
        (hs_norm_sq_isStronglyProgressiveOn e hΦ_prog hΦ_hs).stronglyMeasurable_indicator_Icc
          |>.comp_measurable measurable_swap
      have hset : MeasurableSet {q : Ω × ℝ | q.2 ∈ Set.Icc (0 : ℝ) t} :=
        measurableSet_Icc.preimage measurable_snd
      have heq : (Function.uncurry fun ω s ↦ (Set.Icc (0 : ℝ) t).indicator (fun s ↦
          (Set.Icc (0 : ℝ) T).indicator (fun s ↦ (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2) s) s) =
          Set.indicator {q : Ω × ℝ | q.2 ∈ Set.Icc (0 : ℝ) t}
            (Function.uncurry fun ω s ↦ (Set.Icc (0 : ℝ) T).indicator
              (fun s ↦ (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2) s) := by
        ext ⟨ω, s⟩; by_cases hs : s ∈ Set.Icc (0 : ℝ) t <;> simp [Set.indicator]
      have hprod_t : StronglyMeasurable (Function.uncurry fun ω s ↦
          (Set.Icc (0 : ℝ) t).indicator (fun s ↦
            (Set.Icc (0 : ℝ) T).indicator (fun s ↦ (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2) s) s) :=
        heq ▸ hprod_T.indicator hset
      refine (hprod_t.integral_prod_right (ν := volume)).aestronglyMeasurable.congr
        (Eventually.of_forall fun ω ↦ ?_)
      dsimp only
      rw [← integral_indicator measurableSet_Icc]
      refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
      by_cases hs : s ∈ Set.Icc (0 : ℝ) t
      · simp [Set.indicator_of_mem hs, Set.indicator_of_mem (hsub hs)]
      · simp [Set.indicator_of_notMem hs]
    · filter_upwards [hΦ_int_ae] with ω hω
      rw [Real.norm_of_nonneg (setIntegral_nonneg measurableSet_Icc fun _ _ ↦ sq_nonneg _)]
      exact setIntegral_mono_set hω (Eventually.of_forall fun _ ↦ sq_nonneg _)
        (Eventually.of_forall hsub)
  have hdiff_int (m : ℕ) :
      (∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ (Φ s.toNNReal ω - S m s ω).hilbertSchmidtNorm ^ 2)
        (Set.Icc 0 T)) ∧
      Integrable (fun ω ↦ ∫ s in Set.Icc (0 : ℝ) T,
        (Φ s.toNNReal ω - S m s ω).hilbertSchmidtNorm ^ 2) P := by
    have hS_nn_ae : ∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ (S_nn m s.toNNReal ω).hilbertSchmidtNorm ^ 2)
        (Set.Icc 0 T) := Eventually.of_forall fun ω ↦
      ((hS_int m le_rfl).1 ω).congr_fun (fun s hs ↦ by
        dsimp only; rw [hS_congr m T ω s hs]) measurableSet_Icc
    have hS_nn_int : Integrable (fun ω ↦ ∫ s in Set.Icc (0 : ℝ) T,
        (S_nn m s.toNNReal ω).hilbertSchmidtNorm ^ 2) P :=
      (hS_int m le_rfl).2.congr (Eventually.of_forall fun ω ↦
        setIntegral_congr_fun measurableSet_Icc fun s hs ↦ by rw [hS_congr m T ω s hs])
    obtain ⟨h1, h2⟩ := integrable_hs_diff_norm_sq (ℱ := ℱ) (P := P) e le_rfl hΦ_prog (hS_prog m)
      hΦ_hs (fun r _ ω ↦ hS_hs m r ω) hΦ_int_ae hS_nn_ae hΦ_int hS_nn_int
    exact ⟨h1.mono fun ω hω ↦ hω.congr_fun
        (fun s hs ↦ by dsimp only; rw [hS_congr m T ω s hs]) measurableSet_Icc,
      h2.congr (Eventually.of_forall fun ω ↦ setIntegral_congr_fun measurableSet_Icc fun s hs ↦ by
        rw [hS_congr m T ω s hs])⟩
  have hM_mart (m : ℕ) : Martingale (M m) ℱ P :=
    martingale_comp_min_const
      (martingale_cylindricalElemIntegral_min hβ e (hτ m).monotoneOn (hΨm m) (hΨ₂ m)) T
  have hM_cont (m : ℕ) (ω : Ω) : Continuous (fun t : ℝ≥0 ↦ M m t ω) := by
    simp only [M, cylindricalElemIntegral_apply]
    refine continuous_finsetSum (Finset.range (n m)) fun i _ ↦
      continuous_finsetSum (F m) fun k _ ↦ ?_
    refine Continuous.smul ?_ continuous_const
    exact ((hβ.continuous_path k ω).comp
        (continuous_const.min (continuous_id.min continuous_const)))
      |>.sub ((hβ.continuous_path k ω).comp
        (continuous_const.min (continuous_id.min continuous_const)))
  have hM_mem (m : ℕ) (t : ℝ≥0) : MemLp (M m t) 2 P :=
    memLp_cylindricalElemIntegral_min hβ.isCylindricalPreBrownian e (hτ m).monotoneOn
      (hΨm m) (hΨ₂ m) (min t T)
  have hM_zero (m : ℕ) (ω : Ω) : M m 0 ω = 0 := by
    simp [M, cylindricalElemIntegral_apply]
  have hstep_sub_le {t : ℝ≥0} (ht : t ≤ T) {n₁ n₂ : ℕ} {F₁ F₂ : Finset κ} {τ₁ τ₂ : ℕ → ℝ≥0}
      {Ψ₁ Ψ₂ : ℕ → Ω → (U →L[ℝ] H)}
      (hτ₁ : MonotoneOn τ₁ (Set.Iic n₁)) (hτ₂ : MonotoneOn τ₂ (Set.Iic n₂))
      (hΨ₁m : ∀ i < n₁, ∀ k ∈ F₁, StronglyMeasurable[ℱ (τ₁ i)] (fun ω ↦ Ψ₁ i ω (e k)))
      (hΨ₁₂ : ∀ i < n₁, ∀ k ∈ F₁, MemLp (fun ω ↦ Ψ₁ i ω (e k)) 2 P)
      (hΨ₂m : ∀ i < n₂, ∀ k ∈ F₂, StronglyMeasurable[ℱ (τ₂ i)] (fun ω ↦ Ψ₂ i ω (e k)))
      (hΨ₂₂ : ∀ i < n₂, ∀ k ∈ F₂, MemLp (fun ω ↦ Ψ₂ i ω (e k)) 2 P) :
      ∫ ω, (∫ s in Set.Icc (0 : ℝ) t,
        (hsStepApprox e F₁ τ₁ Ψ₁ n₁ s ω - hsStepApprox e F₂ τ₂ Ψ₂ n₂ s ω).hilbertSchmidtNorm ^ 2)
        ∂P ≤
      2 * ∫ ω, (∫ s in Set.Icc (0 : ℝ) t,
        (Φ s.toNNReal ω - hsStepApprox e F₁ τ₁ Ψ₁ n₁ s ω).hilbertSchmidtNorm ^ 2) ∂P +
      2 * ∫ ω, (∫ s in Set.Icc (0 : ℝ) t,
        (Φ s.toNNReal ω - hsStepApprox e F₂ τ₂ Ψ₂ n₂ s ω).hilbertSchmidtNorm ^ 2) ∂P := by
    let S₁ (s : ℝ) (ω : Ω) := hsStepApprox e F₁ τ₁ Ψ₁ n₁ s ω
    let S₂ (s : ℝ) (ω : Ω) := hsStepApprox e F₂ τ₂ Ψ₂ n₂ s ω
    let S₁n (r : ℝ≥0) (ω : Ω) := S₁ (r : ℝ) ω
    let S₂n (r : ℝ≥0) (ω : Ω) := S₂ (r : ℝ) ω
    have h1 := integrable_hsStepApprox_norm_sq (ℱ := ℱ) (P := P) e ht hτ₁ hΨ₁m hΨ₁₂
    have h2 := integrable_hsStepApprox_norm_sq (ℱ := ℱ) (P := P) e ht hτ₂ hΨ₂m hΨ₂₂
    have h1n_ae : ∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ (S₁n s.toNNReal ω).hilbertSchmidtNorm ^ 2)
        (Set.Icc 0 t) := Eventually.of_forall fun ω ↦
      (h1.1 ω).congr_fun (fun s hs ↦ by simp [S₁n, S₁, Real.coe_toNNReal s hs.1]) measurableSet_Icc
    have h2n_ae : ∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ (S₂n s.toNNReal ω).hilbertSchmidtNorm ^ 2)
        (Set.Icc 0 t) := Eventually.of_forall fun ω ↦
      (h2.1 ω).congr_fun (fun s hs ↦ by simp [S₂n, S₂, Real.coe_toNNReal s hs.1]) measurableSet_Icc
    have h1n_int : Integrable (fun ω ↦ ∫ s in Set.Icc (0 : ℝ) t,
        (S₁n s.toNNReal ω).hilbertSchmidtNorm ^ 2) P :=
      h1.2.congr (Eventually.of_forall fun ω ↦ setIntegral_congr_fun measurableSet_Icc fun s hs ↦ by
        simp [S₁n, S₁, Real.coe_toNNReal s hs.1])
    have h2n_int : Integrable (fun ω ↦ ∫ s in Set.Icc (0 : ℝ) t,
        (S₂n s.toNNReal ω).hilbertSchmidtNorm ^ 2) P :=
      h2.2.congr (Eventually.of_forall fun ω ↦ setIntegral_congr_fun measurableSet_Icc fun s hs ↦ by
        simp [S₂n, S₂, Real.coe_toNNReal s hs.1])
    obtain ⟨h12_ae, h12_int⟩ := integrable_hs_diff_norm_sq (ℱ := ℱ) (P := P) e ht
      (hsStepApprox_isStronglyProgressiveOn e T hΨ₁m)
      (hsStepApprox_isStronglyProgressiveOn e T hΨ₂m)
      (fun r _ ω ↦ isHilbertSchmidt_hsStepApprox e F₁ τ₁ Ψ₁ n₁ r ω)
      (fun r _ ω ↦ isHilbertSchmidt_hsStepApprox e F₂ τ₂ Ψ₂ n₂ r ω)
      h1n_ae h2n_ae h1n_int h2n_int
    obtain ⟨hd1_ae, hd1_int⟩ := integrable_hs_diff_norm_sq (ℱ := ℱ) (P := P) e ht
      hΦ_prog (hsStepApprox_isStronglyProgressiveOn e T hΨ₁m) hΦ_hs
      (fun r _ ω ↦ isHilbertSchmidt_hsStepApprox e F₁ τ₁ Ψ₁ n₁ r ω)
      (hΦ_int_t ht).1 h1n_ae (hΦ_int_t ht).2 h1n_int
    obtain ⟨hd2_ae, hd2_int⟩ := integrable_hs_diff_norm_sq (ℱ := ℱ) (P := P) e ht
      hΦ_prog (hsStepApprox_isStronglyProgressiveOn e T hΨ₂m) hΦ_hs
      (fun r _ ω ↦ isHilbertSchmidt_hsStepApprox e F₂ τ₂ Ψ₂ n₂ r ω)
      (hΦ_int_t ht).1 h2n_ae (hΦ_int_t ht).2 h2n_int
    have hmono := integral_mono_ae h12_int ((hd1_int.const_mul 2).add (hd2_int.const_mul 2)) (by
      filter_upwards [h12_ae, hd1_ae, hd2_ae] with ω hω12 hω1 hω2
      dsimp only [Pi.add_apply]
      rw [← integral_const_mul, ← integral_const_mul,
        ← integral_add (hω1.const_mul 2) (hω2.const_mul 2)]
      refine setIntegral_mono_on hω12 ((hω1.const_mul 2).add (hω2.const_mul 2)) measurableSet_Icc
        fun s hs ↦ ?_
      have hsT : s.toNNReal ≤ T := (Real.toNNReal_le_iff_le_coe.mpr hs.2).trans ht
      have heq : S₁n s.toNNReal ω - S₂n s.toNNReal ω =
          (Φ s.toNNReal ω - S₂n s.toNNReal ω) - (Φ s.toNNReal ω - S₁n s.toNNReal ω) := by abel
      rw [heq]
      have hhs₂ := isHilbertSchmidt_hsStepApprox e F₂ τ₂ Ψ₂ n₂ (s.toNNReal : ℝ) ω
      have hhs₁ := isHilbertSchmidt_hsStepApprox e F₁ τ₁ Ψ₁ n₁ (s.toNNReal : ℝ) ω
      linarith [hilbertSchmidtNorm_sq_sub_le_two_mul
        ((hΦ_hs s.toNNReal hsT ω).sub hhs₂) ((hΦ_hs s.toNNReal hsT ω).sub hhs₁)])
    dsimp only [Pi.add_apply] at hmono
    rw [integral_add (hd1_int.const_mul 2) (hd2_int.const_mul 2),
      integral_const_mul, integral_const_mul] at hmono
    have heq0 : ∫ ω, (∫ s in Set.Icc (0 : ℝ) t,
          (S₁n s.toNNReal ω - S₂n s.toNNReal ω).hilbertSchmidtNorm ^ 2) ∂P =
        ∫ ω, (∫ s in Set.Icc (0 : ℝ) t, (S₁ s ω - S₂ s ω).hilbertSchmidtNorm ^ 2) ∂P :=
      integral_congr_ae (Eventually.of_forall fun ω ↦ setIntegral_congr_fun measurableSet_Icc
        fun s hs ↦ by simp [S₁n, S₂n, S₁, S₂, Real.coe_toNNReal s hs.1])
    have heq1 : ∫ ω, (∫ s in Set.Icc (0 : ℝ) t,
          (Φ s.toNNReal ω - S₁n s.toNNReal ω).hilbertSchmidtNorm ^ 2) ∂P =
        ∫ ω, (∫ s in Set.Icc (0 : ℝ) t, (Φ s.toNNReal ω - S₁ s ω).hilbertSchmidtNorm ^ 2) ∂P :=
      integral_congr_ae (Eventually.of_forall fun ω ↦ setIntegral_congr_fun measurableSet_Icc
        fun s hs ↦ by simp [S₁n, S₁, Real.coe_toNNReal s hs.1])
    have heq2 : ∫ ω, (∫ s in Set.Icc (0 : ℝ) t,
          (Φ s.toNNReal ω - S₂n s.toNNReal ω).hilbertSchmidtNorm ^ 2) ∂P =
        ∫ ω, (∫ s in Set.Icc (0 : ℝ) t, (Φ s.toNNReal ω - S₂ s ω).hilbertSchmidtNorm ^ 2) ∂P :=
      integral_congr_ae (Eventually.of_forall fun ω ↦ setIntegral_congr_fun measurableSet_Icc
        fun s hs ↦ by simp [S₂n, S₂, Real.coe_toNNReal s hs.1])
    rw [heq0, heq1, heq2] at hmono
    exact hmono
  have hdiff_le_T (m : ℕ) {t : ℝ≥0} (ht : t ≤ T) :
      ∫ ω, (∫ s in Set.Icc (0 : ℝ) t, (Φ s.toNNReal ω - S m s ω).hilbertSchmidtNorm ^ 2) ∂P ≤
        ∫ ω, (∫ s in Set.Icc (0 : ℝ) T, (Φ s.toNNReal ω - S m s ω).hilbertSchmidtNorm ^ 2) ∂P := by
    have hsub : Set.Icc (0 : ℝ) t ⊆ Set.Icc (0 : ℝ) T :=
      Set.Icc_subset_Icc_right (NNReal.coe_le_coe.mpr ht)
    have hSn_ae : ∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ (S_nn m s.toNNReal ω).hilbertSchmidtNorm ^ 2)
        (Set.Icc 0 t) := Eventually.of_forall fun ω ↦
      ((hS_int m ht).1 ω).congr_fun (fun s hs ↦ by
        dsimp only; rw [hS_congr m t ω s hs]) measurableSet_Icc
    have hSn_int : Integrable (fun ω ↦ ∫ s in Set.Icc (0 : ℝ) t,
        (S_nn m s.toNNReal ω).hilbertSchmidtNorm ^ 2) P :=
      (hS_int m ht).2.congr (Eventually.of_forall fun ω ↦ setIntegral_congr_fun measurableSet_Icc
        fun s hs ↦ by rw [hS_congr m t ω s hs])
    obtain ⟨_, hdt_int⟩ := integrable_hs_diff_norm_sq (ℱ := ℱ) (P := P) e ht hΦ_prog (hS_prog m)
      hΦ_hs (fun r _ ω ↦ hS_hs m r ω) (hΦ_int_t ht).1 hSn_ae (hΦ_int_t ht).2 hSn_int
    have hdt_int' : Integrable (fun ω ↦ ∫ s in Set.Icc (0 : ℝ) t,
        (Φ s.toNNReal ω - S m s ω).hilbertSchmidtNorm ^ 2) P :=
      hdt_int.congr (Eventually.of_forall fun ω ↦ setIntegral_congr_fun measurableSet_Icc
        fun s hs ↦ by rw [hS_congr m t ω s hs])
    exact integral_mono_ae hdt_int' (hdiff_int m).2 ((hdiff_int m).1.mono fun ω hω ↦
      setIntegral_mono_set hω (Eventually.of_forall fun _ ↦ sq_nonneg _)
        (Eventually.of_forall hsub))
  have hM_cauchy (t : ℝ≥0) : CauchySeq (fun m ↦ (hM_mem m t).toLp (M m t)) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hstep_lim (ε ^ 2 / 8) (by positivity)
    refine ⟨N, fun m₁ hm₁ m₂ hm₂ ↦ ?_⟩
    have hlt_step (m : ℕ) (hm : N ≤ m) :
        ∫ ω, (∫ s in Set.Icc (0 : ℝ) T, (Φ s.toNNReal ω - S m s ω).hilbertSchmidtNorm ^ 2) ∂P <
          ε ^ 2 / 8 := by
      have h := hN m hm
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦
        setIntegral_nonneg measurableSet_Icc fun _ _ ↦ sq_nonneg _)] at h
      exact h
    have hdist_sq : dist ((hM_mem m₁ t).toLp (M m₁ t)) ((hM_mem m₂ t).toLp (M m₂ t)) ^ 2 =
        ∫ ω, ‖M m₁ t ω - M m₂ t ω‖ ^ 2 ∂P := by
      rw [Lp.dist_def]
      have hae := (hM_mem m₁ t).coeFn_toLp.sub (hM_mem m₂ t).coeFn_toLp
      have h1 := integral_norm_sq_eq_toReal_eLpNorm_sq ((hM_mem m₁ t).sub (hM_mem m₂ t))
      dsimp only [Pi.sub_apply] at h1
      rw [eLpNorm_congr_ae hae, ← h1]
    have hle_m := hstep_sub_le (min_le_right t T) (hτ m₁).monotoneOn (hτ m₂).monotoneOn
      (hΨm m₁) (hΨ₂ m₁) (hΨm m₂) (hΨ₂ m₂)
    have hiso_m := integral_norm_sq_cylindricalElemIntegral_sub_eq hβ.isCylindricalPreBrownian e
      (hτ m₁).monotoneOn (hτ m₂).monotoneOn (hΨm m₁) (hΨ₂ m₁) (hΨm m₂) (hΨ₂ m₂) (min t T)
    have hlt_sq : dist ((hM_mem m₁ t).toLp (M m₁ t)) ((hM_mem m₂ t).toLp (M m₂ t)) ^ 2 < ε ^ 2 := by
      rw [hdist_sq]
      change ∫ ω,
          ‖cylindricalElemIntegral e β (fun i ↦ min (τ m₁ i) (min t T)) (Ψ m₁) (F m₁) (n m₁) ω -
            cylindricalElemIntegral e β (fun i ↦ min (τ m₂ i) (min t T)) (Ψ m₂) (F m₂) (n m₂) ω‖
            ^ 2 ∂P < _
      rw [hiso_m]
      have h1 := hdiff_le_T m₁ (min_le_right t T)
      have h2 := hdiff_le_T m₂ (min_le_right t T)
      have h3 := hlt_step m₁ hm₁
      have h4 := hlt_step m₂ hm₂
      dsimp only [S] at h1 h2 h3 h4
      linarith [hle_m, h1, h2, h3, h4, sq_pos_of_pos hε]
    nlinarith [dist_nonneg (x := (hM_mem m₁ t).toLp (M m₁ t)) (y := (hM_mem m₂ t).toLp (M m₂ t))]
  have : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨one_le_two⟩
  obtain ⟨Y, hY_mart, -, hY_lp, -, _, -, hY_path⟩ :=
    exists_continuous_martingale_of_cauchySeq_Lp (p := 2) hM_mart
      (fun m ↦ Eventually.of_forall (hM_cont m)) hM_mem hM_cauchy
  have hY_zero : Y 0 =ᵐ[P] 0 := by
    have hlim0 := (hY_lp 0).2
    have hconst : (fun m ↦ eLpNorm (M m 0 - Y 0) 2 P) = fun _ ↦ eLpNorm (Y 0) 2 P := by
      ext m; rw [show M m 0 - Y 0 = -Y 0 by ext ω; simp [hM_zero m ω], eLpNorm_neg]
    rw [hconst] at hlim0
    exact (eLpNorm_eq_zero_iff two_ne_zero).mp (tendsto_nhds_unique tendsto_const_nhds hlim0)
  let N_raw : Set Ω := {ω | ¬ (Continuous (fun t : ℝ≥0 ↦ Y t ω) ∧ Y 0 ω = 0)}
  have hN_raw_null : P N_raw = 0 := by
    rw [← ae_iff]; filter_upwards [hY_path, hY_zero] with ω hω1 hω2; exact ⟨hω1.1, hω2⟩
  let N : Set Ω := toMeasurable P N_raw
  have hN_null : P N = 0 := (measure_toMeasurable N_raw).trans hN_raw_null
  have hN_F0 : MeasurableSet[ℱ 0] N :=
    hβ.measurableSet_zero_of_null (measurableSet_toMeasurable P N_raw) hN_null
  let I (t : ℝ≥0) (ω : Ω) : H := if ω ∈ N then 0 else Y (min t T) ω
  have hI_min (t : ℝ≥0) (ω : Ω) : I (min t T) ω = I t ω := by
    dsimp only [I]; rw [min_eq_left (min_le_right t T)]
  have hI_adapt (t : ℝ≥0) : StronglyMeasurable[ℱ t] (I t) := by
    have heq : I t = Set.indicator Nᶜ (Y (min t T)) := by
      ext ω; by_cases hω : ω ∈ N <;> simp [I, hω]
    rw [heq]
    exact ((hY_mart.stronglyAdapted (min t T)).mono (ℱ.mono (min_le_left t T))).indicator
      (ℱ.mono zero_le _ hN_F0.compl)
  have hI_ae (t : ℝ≥0) : I t =ᵐ[P] Y (min t T) := by
    filter_upwards [compl_mem_ae_iff.mpr hN_null] with ω hω
    have hω' : ω ∉ N := hω
    simp only [I, hω', ↓reduceIte]
  have hI_cont (ω : Ω) : Continuous (fun t : ℝ≥0 ↦ I t ω) := by
    by_cases hω : ω ∈ N
    · simp only [I, hω, ↓reduceIte]; exact continuous_const
    · have hok : Continuous (fun t : ℝ≥0 ↦ Y t ω) ∧ Y 0 ω = 0 := by
        by_contra hbad; exact hω (subset_toMeasurable P N_raw hbad)
      simp only [I, hω, ↓reduceIte]
      exact hok.1.comp (continuous_id.min continuous_const)
  have hI_zero (ω : Ω) : I 0 ω = 0 := by
    by_cases hω : ω ∈ N
    · simp [I, hω]
    · have hok : Continuous (fun t : ℝ≥0 ↦ Y t ω) ∧ Y 0 ω = 0 := by
        by_contra hbad; exact hω (subset_toMeasurable P N_raw hbad)
      simp [I, hω, hok.2]
  have hI_mart : Martingale I ℱ P :=
    (martingale_comp_min_const hY_mart T).congr hI_adapt (fun t ↦ (hI_ae t).symm)
  have hI_mem (t : ℝ≥0) : MemLp (I t) 2 P := ((hY_lp (min t T)).1).ae_eq (hI_ae t).symm
  have hI_sup : HasContinuousSupMoment ℱ P T 2 I :=
    ⟨fun t _ ↦ hI_adapt t, fun ω ↦ (hI_cont ω).continuousOn,
      (memLp_and_integral_sq_sSup_norm_Iic_le hI_mart
        (Eventually.of_forall hI_cont) T (hI_mem T)).1⟩
  have hI_mean (t : ℝ≥0) : ∫ ω, I t ω ∂P = 0 := by
    have h1 := hI_mart.setIntegral_eq (zero_le : (0 : ℝ≥0) ≤ t) MeasurableSet.univ
    simp only [Measure.restrict_univ, hI_zero, integral_zero] at h1
    exact h1.symm
  have hM_tendsto_I (t : ℝ≥0) (ht : t ≤ T) :
      Tendsto (fun m ↦ ∫ ω, ‖M m t ω - I t ω‖ ^ 2 ∂P) atTop (𝓝 0) := by
    have heq (m : ℕ) : ∫ ω, ‖M m t ω - I t ω‖ ^ 2 ∂P = (eLpNorm (M m t - Y t) 2 P).toReal ^ 2 := by
      have h1 := integral_norm_sq_eq_toReal_eLpNorm_sq ((hM_mem m t).sub (hI_mem t))
      dsimp only [Pi.sub_apply] at h1
      rw [h1]
      have hae : M m t - I t =ᵐ[P] M m t - Y t :=
        EventuallyEq.rfl.sub ((hI_ae t).trans (by rw [min_eq_left ht]))
      rw [eLpNorm_congr_ae hae]
    simp_rw [heq]
    simpa using ((ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp (hY_lp t).2).pow 2
  have hI_iso (t : ℝ≥0) (ht : t ≤ T) :
      ∫ ω, ‖I t ω‖ ^ 2 ∂P =
        ∫ ω, (∫ s in Set.Icc (0 : ℝ) t, (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2) ∂P := by
    have hM_iso (m : ℕ) : ∫ ω, ‖M m t ω‖ ^ 2 ∂P =
        ∫ ω, (∫ s in Set.Icc (0 : ℝ) t, (S m s ω).hilbertSchmidtNorm ^ 2) ∂P := by
      have h0 := integral_norm_sq_cylindricalElemIntegral_sub_eq hβ.isCylindricalPreBrownian e
        (hτ m).monotoneOn (n₂ := 0) (F₂ := ∅) (τ₂ := fun _ ↦ 0) (Ψ₂ := fun _ _ ↦ 0)
        (fun _ _ _ _ _ ↦ le_rfl) (hΨm m) (hΨ₂ m) (fun _ h ↦ absurd h (Nat.not_lt_zero _))
        (fun _ h ↦ absurd h (Nat.not_lt_zero _)) t
      simpa [M, S, min_eq_left ht, cylindricalElemIntegral_def, hsStepApprox_def] using h0
    have hlim_lhs : Tendsto (fun m ↦ ∫ ω, ‖M m t ω‖ ^ 2 ∂P) atTop (𝓝 (∫ ω, ‖I t ω‖ ^ 2 ∂P)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      set A : ℝ := ∫ ω, ‖I t ω‖ ^ 2 ∂P
      have hA_nn : 0 ≤ A := integral_nonneg fun _ ↦ sq_nonneg _
      let δ : ℝ := ε / (2 * (A + 1))
      have hδ : 0 < δ := by positivity
      obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp (hM_tendsto_I t ht)
        (ε / (2 * (1 + 1 / δ))) (by positivity)
      refine ⟨N₀, fun m hm ↦ ?_⟩
      rw [Real.dist_eq,
        ← integral_sub (hM_mem m t).norm.integrable_sq (hI_mem t).norm.integrable_sq]
      have hle : |∫ ω, (‖M m t ω‖ ^ 2 - ‖I t ω‖ ^ 2) ∂P| ≤
          δ * A + (1 + 1 / δ) * ∫ ω, ‖M m t ω - I t ω‖ ^ 2 ∂P := by
        refine abs_integral_le_integral_abs.trans ?_
        have hint_diff : Integrable (fun ω ↦ ‖M m t ω - I t ω‖ ^ 2) P :=
          ((hM_mem m t).sub (hI_mem t)).norm.integrable_sq
        have hint_rhs : Integrable (fun ω ↦ δ * ‖I t ω‖ ^ 2 + (1 + 1 / δ) * ‖M m t ω - I t ω‖ ^ 2)
            P := ((hI_mem t).norm.integrable_sq.const_mul δ).add (hint_diff.const_mul _)
        refine (integral_mono_ae ((hM_mem m t).norm.integrable_sq.sub
            (hI_mem t).norm.integrable_sq).abs hint_rhs (Eventually.of_forall fun ω ↦ ?_)).trans ?_
        · dsimp only [Pi.sub_apply]
          rw [abs_sub_comm]
          exact abs_sq_sub_sq_le_young (norm_nonneg _) (norm_nonneg _)
            (by rw [abs_sub_comm]; exact abs_norm_sub_norm_le _ _) hδ
        · rw [integral_add ((hI_mem t).norm.integrable_sq.const_mul δ) (hint_diff.const_mul _),
            integral_const_mul, integral_const_mul]
      have h1 : δ * A < ε / 2 := by
        have hpos : 0 < A + 1 := by linarith
        dsimp only [δ]
        rw [show ε / (2 * (A + 1)) * A = (ε / 2) * (A / (A + 1)) by field_simp]
        exact mul_lt_of_lt_one_right (half_pos hε) ((div_lt_one hpos).mpr (by linarith))
      have h2 : (1 + 1 / δ) * ∫ ω, ‖M m t ω - I t ω‖ ^ 2 ∂P < ε / 2 := by
        have hlt := hN₀ m hm
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)] at hlt
        have hpos : 0 < 1 + 1 / δ := by positivity
        have hmul := mul_lt_mul_of_pos_left hlt hpos
        have hrhs : (1 + 1 / δ) * (ε / (2 * (1 + 1 / δ))) = ε / 2 := by field_simp
        linarith
      linarith
    have hlim_rhs : Tendsto (fun m ↦ ∫ ω, (∫ s in Set.Icc (0 : ℝ) t,
        (S m s ω).hilbertSchmidtNorm ^ 2) ∂P) atTop
        (𝓝 (∫ ω, (∫ s in Set.Icc (0 : ℝ) t, (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2) ∂P)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      set B : ℝ := ∫ ω, (∫ s in Set.Icc (0 : ℝ) T, (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2) ∂P
      have hB_nn : 0 ≤ B := integral_nonneg fun _ ↦
        setIntegral_nonneg measurableSet_Icc fun _ _ ↦ sq_nonneg _
      let δ : ℝ := ε / (2 * (B + 1))
      have hδ : 0 < δ := by positivity
      obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hstep_lim
        (ε / (2 * (1 + 1 / δ))) (by positivity)
      refine ⟨N₀, fun m hm ↦ ?_⟩
      rw [Real.dist_eq, ← integral_sub (hS_int m ht).2 (hΦ_int_t ht).2]
      have hle : |∫ ω, ((∫ s in Set.Icc (0 : ℝ) t, (S m s ω).hilbertSchmidtNorm ^ 2) -
            (∫ s in Set.Icc (0 : ℝ) t, (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2)) ∂P| ≤
          δ * B + (1 + 1 / δ) * ∫ ω, (∫ s in Set.Icc (0 : ℝ) T,
            (Φ s.toNNReal ω - S m s ω).hilbertSchmidtNorm ^ 2) ∂P := by
        refine abs_integral_le_integral_abs.trans ?_
        have hint_rhs : Integrable (fun ω ↦ δ * (∫ s in Set.Icc (0 : ℝ) T,
            (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2) + (1 + 1 / δ) * (∫ s in Set.Icc (0 : ℝ) T,
            (Φ s.toNNReal ω - S m s ω).hilbertSchmidtNorm ^ 2)) P :=
          (hΦ_int.const_mul δ).add ((hdiff_int m).2.const_mul _)
        refine (integral_mono_ae ((hS_int m ht).2.sub (hΦ_int_t ht).2).abs hint_rhs ?_).trans ?_
        · filter_upwards [hΦ_int_ae, (hdiff_int m).1] with ω hωΦ hωd
          have hsub : Set.Icc (0 : ℝ) t ⊆ Set.Icc (0 : ℝ) T :=
            Set.Icc_subset_Icc_right (NNReal.coe_le_coe.mpr ht)
          dsimp only [Pi.sub_apply]
          rw [← integral_sub ((hS_int m ht).1 ω) (hωΦ.mono_set hsub)]
          refine abs_integral_le_integral_abs.trans ?_
          have hrhs_s : IntegrableOn (fun s : ℝ ↦ δ * (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2 +
              (1 + 1 / δ) * (Φ s.toNNReal ω - S m s ω).hilbertSchmidtNorm ^ 2) (Set.Icc 0 T) :=
            (hωΦ.const_mul δ).add (hωd.const_mul _)
          refine (setIntegral_mono_on (((hS_int m ht).1 ω).sub (hωΦ.mono_set hsub)).abs
            (hrhs_s.mono_set hsub) measurableSet_Icc fun s hs ↦ ?_).trans ?_
          · dsimp only [Pi.sub_apply]
            rw [abs_sub_comm]
            have hsT : s.toNNReal ≤ T := (Real.toNNReal_le_iff_le_coe.mpr hs.2).trans ht
            exact abs_sq_sub_sq_le_young (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _)
              (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _)
              (abs_hilbertSchmidtNorm_sub_le (hΦ_hs s.toNNReal hsT ω)
                (isHilbertSchmidt_hsStepApprox e (F m) (τ m) (Ψ m) (n m) s ω)) hδ
          · refine (setIntegral_mono_set hrhs_s (Eventually.of_forall fun _ ↦ by positivity)
              (Eventually.of_forall hsub)).trans ?_
            rw [integral_add (hωΦ.const_mul δ) (hωd.const_mul _),
              integral_const_mul, integral_const_mul]
        · rw [integral_add (hΦ_int.const_mul δ) ((hdiff_int m).2.const_mul _),
            integral_const_mul, integral_const_mul]
      have h1 : δ * B < ε / 2 := by
        have hpos : 0 < B + 1 := by linarith
        dsimp only [δ]
        rw [show ε / (2 * (B + 1)) * B = (ε / 2) * (B / (B + 1)) by field_simp]
        exact mul_lt_of_lt_one_right (half_pos hε) ((div_lt_one hpos).mpr (by linarith))
      have h2 : (1 + 1 / δ) * ∫ ω, (∫ s in Set.Icc (0 : ℝ) T,
          (Φ s.toNNReal ω - S m s ω).hilbertSchmidtNorm ^ 2) ∂P < ε / 2 := by
        have hlt := hN₀ m hm
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦
          setIntegral_nonneg measurableSet_Icc fun _ _ ↦ sq_nonneg _)] at hlt
        have hpos : 0 < 1 + 1 / δ := by positivity
        have hmul := mul_lt_mul_of_pos_left hlt hpos
        have hrhs : (1 + 1 / δ) * (ε / (2 * (1 + 1 / δ))) = ε / 2 := by field_simp
        linarith
      linarith
    simp_rw [hM_iso] at hlim_lhs
    exact tendsto_nhds_unique hlim_lhs hlim_rhs
  refine ⟨I, ⟨hΦ_prog, hΦ_hs, hΦ_int_ae, hΦ_int, hI_sup, hI_zero, fun t _ ↦ hI_mean t, hI_iso,
    ?_⟩, ?_⟩
  · intro t ht n' F' τ' Ψ' hτ' hΨ'm hΨ'₂ hlim'
    let S' (m : ℕ) (s : ℝ) (ω : Ω) : U →L[ℝ] H :=
      hsStepApprox e (F' m) (τ' m) (Ψ' m) (n' m) s ω
    let E' (m : ℕ) (ω : Ω) : H :=
      cylindricalElemIntegral e β (fun i ↦ min (τ' m i) t) (Ψ' m) (F' m) (n' m) ω
    have hE'_mem (m : ℕ) : MemLp (E' m) 2 P :=
      memLp_cylindricalElemIntegral_min hβ.isCylindricalPreBrownian e (hτ' m) (hΨ'm m) (hΨ'₂ m) t
    have hbound (m : ℕ) : ∫ ω, ‖E' m ω - I t ω‖ ^ 2 ∂P ≤
        4 * ∫ ω, (∫ s in Set.Icc (0 : ℝ) t, (Φ s.toNNReal ω - S' m s ω).hilbertSchmidtNorm ^ 2) ∂P +
        4 * ∫ ω, (∫ s in Set.Icc (0 : ℝ) T, (Φ s.toNNReal ω - S m s ω).hilbertSchmidtNorm ^ 2) ∂P +
        2 * ∫ ω, ‖M m t ω - I t ω‖ ^ 2 ∂P := by
      have htri1 : ∫ ω, ‖E' m ω - I t ω‖ ^ 2 ∂P ≤
          2 * ∫ ω, ‖E' m ω - M m t ω‖ ^ 2 ∂P + 2 * ∫ ω, ‖M m t ω - I t ω‖ ^ 2 ∂P := by
        have hint1 : Integrable (fun ω ↦ ‖E' m ω - M m t ω‖ ^ 2) P :=
          ((hE'_mem m).sub (hM_mem m t)).norm.integrable_sq
        have hint2 : Integrable (fun ω ↦ ‖M m t ω - I t ω‖ ^ 2) P :=
          ((hM_mem m t).sub (hI_mem t)).norm.integrable_sq
        have hint0 : Integrable (fun ω ↦ ‖E' m ω - I t ω‖ ^ 2) P :=
          ((hE'_mem m).sub (hI_mem t)).norm.integrable_sq
        rw [← integral_const_mul, ← integral_const_mul,
          ← integral_add (hint1.const_mul 2) (hint2.const_mul 2)]
        refine integral_mono hint0 ((hint1.const_mul 2).add (hint2.const_mul 2)) fun ω ↦ ?_
        have htri : ‖E' m ω - I t ω‖ ≤ ‖E' m ω - M m t ω‖ + ‖M m t ω - I t ω‖ := by
          simpa only [sub_add_sub_cancel] using norm_add_le (E' m ω - M m t ω) (M m t ω - I t ω)
        have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
        dsimp only [Pi.add_apply]
        nlinarith [sq_nonneg (‖E' m ω - M m t ω‖ - ‖M m t ω - I t ω‖)]
      have hM_eq :
          M m t = cylindricalElemIntegral e β (fun i ↦ min (τ m i) t) (Ψ m) (F m) (n m) := by
        ext ω; simp [M, min_eq_left ht]
      have hiso_m : ∫ ω, ‖E' m ω - M m t ω‖ ^ 2 ∂P =
          ∫ ω, (∫ s in Set.Icc (0 : ℝ) t, (S' m s ω - S m s ω).hilbertSchmidtNorm ^ 2) ∂P := by
        rw [hM_eq]
        exact integral_norm_sq_cylindricalElemIntegral_sub_eq hβ.isCylindricalPreBrownian e
          (hτ' m) (hτ m).monotoneOn (hΨ'm m) (hΨ'₂ m) (hΨm m) (hΨ₂ m) t
      have hsub_le := hstep_sub_le ht (hτ' m) (hτ m).monotoneOn (hΨ'm m) (hΨ'₂ m) (hΨm m) (hΨ₂ m)
      linarith [htri1, hiso_m, hsub_le, hdiff_le_T m ht]
    refine squeeze_zero (fun m ↦ integral_nonneg fun _ ↦ sq_nonneg _) hbound ?_
    simpa only [mul_zero, add_zero] using
      (((hlim'.const_mul 4).add (hstep_lim.const_mul 4)).add ((hM_tendsto_I t ht).const_mul 2))
  · simpa only [hI_min] using hI_mart

/-- Existence of a cylindrical Hilbert–Schmidt Wiener integral on `[0, T]`. -/
theorem exists_isCylindricalHSWienerIntegral
    (hβ : IsNormalCylindricalBrownian ℱ β P) (e : HilbertBasis κ ℝ U) (T : ℝ≥0)
    {Φ : ℝ≥0 → Ω → (U →L[ℝ] H)}
    (hΦ_prog : IsStronglyProgressiveOn ℱ T Φ)
    (hΦ_hs : ∀ t ≤ T, ∀ ω, (Φ t ω).IsHilbertSchmidt)
    (hΦ_int_ae : ∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2)
      (Set.Icc 0 T))
    (hΦ_int : Integrable (fun ω ↦ ∫ s in Set.Icc (0 : ℝ) T,
      (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2) P) :
    ∃ I : ℝ≥0 → Ω → H, IsCylindricalHSWienerIntegral ℱ P β e T Φ I :=
  let ⟨I, hI, _⟩ := exists_isCylindricalHSWienerIntegral_martingale hβ e T hΦ_prog hΦ_hs
    hΦ_int_ae hΦ_int
  ⟨I, hI⟩

end HSWienerExistence

end ProbabilityTheory
