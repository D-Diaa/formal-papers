module

public import PaperLib.Probability.ParabolicSPDE.ShigaIto

/-!
# Limit Quadratic Variation via Upper and Lower Pinches

This module passes the pre-limit upper and lower quadratic-variation pinches (`ShigaBracket`)
through weak convergence `shigaCanonLaw ... (φ_sub j) → P` on `ShigaPathSpace`, using the
continuous adapted box surrogates (`ShigaSurrogate`), the Hilbert-basis Parseval identity
(`ShigaParseval`), and the weak-limit integral transfer (`ShigaIto`).

## Main declarations

* `ProbabilityTheory.Shiga.tendsto_sum_setIntegral_sq_shigaBoxModeB_of_mem_globalGood`: pointwise
  convergence of finite-mode `b`-bracket partial sums to `∫_{Ioc s t} shigaLimQuad` on
  `shigaGlobalGood u₀`.
* `ProbabilityTheory.Shiga.condExp_shigaLimMart_sq`: exact limit quadratic variation of
  `shigaLimMart u₀ φ` equal to `cylindricalBracket Φ₁ + cylindricalBracket Φ₂`.
-/

@[expose] public section

noncomputable section

open BoundedContinuousFunction Filter Finset MeasureTheory PaperLib.Probability.ParabolicSPDE
  ProbabilityTheory Real Set TauCeti Topology
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory.Shiga

/-! ### Section 4: Limit Quadratic Variation via Upper and Lower Pinches -/

section LimitQuadraticVariation

/-- Pointwise convergence of the finite-mode `b`-bracket partial sums to `∫_{Ioc s t} shigaLimQuad`
on `shigaGlobalGood u₀`. -/
lemma tendsto_sum_setIntegral_sq_shigaBoxModeB_of_mem_globalGood
    {γ : ℝ} (hγ0 : 0 < γ) {u₀ : ℝ → ℝ}
    (hu₀_cont : Continuous u₀) (hu₀_nn : ∀ x, 0 ≤ u₀ x)
    (hu₀_tem : ∀ lam : ℝ, 0 < lam →
      ∃ C : ℝ, ∀ x : ℝ, |u₀ x| * exp (-lam * |x|) ≤ C)
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    {φ : ℝ → ℝ} (hφ : Continuous φ) (hsupp : HasCompactSupport φ)
    {R : ℕ} (hφR : ∀ x, (R : ℝ) < |x| → φ x = 0)
    {T : ℕ} {s t : ℝ≥0} (ht : (t : ℝ) ≤ ((T + 1 : ℕ) : ℝ))
    {z : ShigaPathSpace} (hz : z ∈ shigaGlobalGood u₀) :
    Tendsto (fun K : ℕ ↦ ∑ k ∈ range K,
        ∫ r in Set.Ioc s t, (shigaBoxModeB γ T R u₀ b φ k r z) ^ 2 ∂nnvolume)
      atTop (𝓝 (∫ r in Set.Ioc s t,
        (∑' k : ℕ, (shigaLimPhi1 γ u₀ b φ r z k) ^ 2) ∂nnvolume)) := by
  have heq : (fun K : ℕ ↦ ∑ k ∈ range K,
        ∫ r in Set.Ioc s t, (shigaBoxModeB γ T R u₀ b φ k r z) ^ 2 ∂nnvolume) =
      fun K : ℕ ↦ ∫ r in Set.Ioc s t,
        (∑ k ∈ range K, (shigaLimPhi1 γ u₀ b φ r z k) ^ 2) ∂nnvolume := by
    ext K
    rw [← integral_finsetSum (range K) fun k _ ↦
      show IntegrableOn (fun r ↦ (shigaBoxModeB γ T R u₀ b φ k r z) ^ 2)
          (Set.Ioc s t) nnvolume from
        (((continuous_pow 2).comp (continuous_shigaBoxSum_time hu₀_cont hu₀_tem T R hγ0
          (integrable_basis_mul_test b hφ hsupp k) z)).continuousOn.integrableOn_compact
          isCompact_Icc).mono_set Set.Ioc_subset_Icc_self]
    refine setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ ?_
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [shigaBoxModeB_of_mem_globalGood hγ0 hu₀_cont hu₀_tem b hφ hsupp hφR
      ((NNReal.coe_le_coe.2 hr.2).trans ht) k hz]
  rw [heq]
  have hcont_q := continuous_shigaLimQuad_of_mem_globalGood hγ0 hu₀_cont hu₀_nn hu₀_tem
    hφ hsupp hz
  refine tendsto_integral_of_dominated_convergence
    (fun r : ℝ≥0 ↦ shigaLimQuad γ u₀ φ r z)
    (fun K ↦ (continuous_finsetSum (range K) fun k _ ↦
      (continuous_shigaLimPhi1_of_mem_globalGood hγ0 hu₀_cont hu₀_nn hu₀_tem b
        hφ hsupp k hz).pow 2).aestronglyMeasurable.restrict)
    ((hcont_q.continuousOn.integrableOn_compact isCompact_Icc).mono_set Set.Ioc_subset_Icc_self)
    (fun K ↦ .of_forall fun r ↦ ?_)
    (.of_forall fun r ↦
      (summable_sq_shigaLimPhi1 hγ0 hu₀_cont hu₀_nn hu₀_tem b hφ hsupp r z).hasSum.tendsto_sum_nat)
  rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    ← tsum_sq_shigaLimPhi1_eq_shigaLimQuad hγ0 hu₀_cont hu₀_nn hu₀_tem b hφ hsupp r z]
  exact (summable_sq_shigaLimPhi1 hγ0 hu₀_cont hu₀_nn hu₀_tem b hφ hsupp r z).sum_le_tsum
    (range K) fun _ _ ↦ sq_nonneg _

/-- **Limit quadratic variation**:
`(shigaLimMart u₀ φ t)^2 - (cylindricalBracket Φ₁ t + cylindricalBracket Φ₂ t)` is a
`shigaFiltration`-martingale under `P`. -/
theorem condExp_shigaLimMart_sq
    {γ : ℝ} (hγ₁ : 1 ≤ 2 * γ) (hγ₂ : γ < 1)
    {u₀ : ℝ → ℝ} (hu₀_cont : Continuous u₀) (hu₀_nn : ∀ x, 0 ≤ u₀ x)
    (hu₀_tem : ∀ lam : ℝ, 0 < lam →
      ∃ C : ℝ, ∀ x : ℝ, |u₀ x| * exp (-lam * |x|) ≤ C)
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    {h : ℕ → ℝ → ℝ} {M_h : ℝ} (hh_meas : ∀ k, Measurable (h k))
    (hh_summ : ∀ y, Summable (fun k ↦ (h k y) ^ 2))
    (hh_sum : ∀ y, ∑' k, (h k y) ^ 2 ≤ M_h)
    {P : ProbabilityMeasure ShigaPathSpace} {φ_sub : ℕ → ℕ}
    (hφ_mono : StrictMono φ_sub)
    (hweak : Tendsto (β := ProbabilityMeasure ShigaPathSpace)
      (fun j ↦ ⟨shigaCanonLaw γ u₀ b h M_h hu₀_cont hu₀_nn hh_meas
        (abs_le_sqrt_of_tsum_sq_le hh_summ hh_sum) (φ_sub j), inferInstance⟩)
      atTop (𝓝 P))
    (hgood : ∀ᵐ z ∂(P : Measure ShigaPathSpace), z ∈ shigaGlobalGood u₀)
    (hbox_mom : ∀ (T : ℕ) (lam : ℝ), 0 < lam →
      ∃ C_box : ℝ, 0 ≤ C_box ∧
        ∀ k : ℤ, ∫⁻ z, (‖z.1 (T, k)‖₊ : ℝ≥0∞) ^ (26 : ℕ)
            ∂(P : Measure ShigaPathSpace) ≤
          ENNReal.ofReal (C_box * exp (26 * lam * |(k : ℝ)|)))
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hsupp : HasCompactSupport φ)
    {s t : ℝ≥0} (hst : s ≤ t) :
    (P : Measure ShigaPathSpace)[fun z ↦
        (shigaLimMart u₀ φ t z) ^ 2 -
          (cylindricalBracket (shigaLimPhi1 γ u₀ b φ) t z +
           cylindricalBracket (shigaLimPhi2 u₀ h φ) t z) |
        shigaFiltration s] =ᵐ[(P : Measure ShigaPathSpace)]
      fun z ↦ (shigaLimMart u₀ φ s z) ^ 2 -
        (cylindricalBracket (shigaLimPhi1 γ u₀ b φ) s z +
         cylindricalBracket (shigaLimPhi2 u₀ h φ) s z) := by
  have hγ0 : 0 < γ := by linarith
  have hh_bdd := abs_le_sqrt_of_tsum_sq_le hh_summ hh_sum
  obtain ⟨C_half, hChalf⟩ := hu₀_tem (1 / 2) (by norm_num)
  obtain ⟨R, _, hφR⟩ := exists_nat_radius_of_hasCompactSupport hsupp
  set T : ℕ := shigaSliceT t
  have htT : (t : ℝ) ≤ ((T + 1 : ℕ) : ℝ) := le_shigaSliceT_add_one t
  have hsT : (s : ℝ) ≤ ((T + 1 : ℕ) : ℝ) := (NNReal.coe_le_coe.2 hst).trans htT
  have h2γ_le : ENNReal.ofReal (2 * γ) * 1 ≤ (26 : ℝ≥0∞) := by
    calc ENNReal.ofReal (2 * γ) * 1 ≤ ENNReal.ofReal 2 * 1 := by gcongr; linarith
      _ ≤ (26 : ℝ≥0∞) := by norm_num
  have hMt_sq_int : Integrable (fun z ↦ (shigaLimMart u₀ φ t z) ^ 2)
      (P : Measure ShigaPathSpace) := by
    have h2 := memLp_shigaLimMart hu₀_cont hu₀_nn hu₀_tem hgood hbox_mom (hφ.of_le (by simp))
      hsupp t (p := 2) (by norm_num)
    exact h2.integrable_sq
  have hMs_sq_int : Integrable (fun z ↦ (shigaLimMart u₀ φ s z) ^ 2)
      (P : Measure ShigaPathSpace) := by
    have h2 := memLp_shigaLimMart hu₀_cont hu₀_nn hu₀_tem hgood hbox_mom (hφ.of_le (by simp))
      hsupp s (p := 2) (by norm_num)
    exact h2.integrable_sq
  have hB1t_int : Integrable (cylindricalBracket (shigaLimPhi1 γ u₀ b φ) t)
      (P : Measure ShigaPathSpace) :=
    (memLp_cylindricalBracket_shigaLimPhi1 hγ0 hu₀_cont hu₀_nn hu₀_tem b hgood hbox_mom
      hφ.continuous hsupp t (p := 1) h2γ_le).integrable le_rfl
  have hB1s_int : Integrable (cylindricalBracket (shigaLimPhi1 γ u₀ b φ) s)
      (P : Measure ShigaPathSpace) :=
    (memLp_cylindricalBracket_shigaLimPhi1 hγ0 hu₀_cont hu₀_nn hu₀_tem b hgood hbox_mom
      hφ.continuous hsupp s (p := 1) h2γ_le).integrable le_rfl
  have hB2t_int : Integrable (cylindricalBracket (shigaLimPhi2 u₀ h φ) t)
      (P : Measure ShigaPathSpace) :=
    (memLp_cylindricalBracket_shigaLimPhi2 hu₀_cont hu₀_tem hh_meas hh_summ hh_sum hgood hbox_mom
      hφ.continuous hsupp t (p := 1) (by norm_num)).integrable le_rfl
  have hB2s_int : Integrable (cylindricalBracket (shigaLimPhi2 u₀ h φ) s)
      (P : Measure ShigaPathSpace) :=
    (memLp_cylindricalBracket_shigaLimPhi2 hu₀_cont hu₀_tem hh_meas hh_summ hh_sum hgood hbox_mom
      hφ.continuous hsupp s (p := 1) (by norm_num)).integrable le_rfl
  have hXt_int : Integrable (fun z ↦ (shigaLimMart u₀ φ t z) ^ 2 -
      (cylindricalBracket (shigaLimPhi1 γ u₀ b φ) t z +
       cylindricalBracket (shigaLimPhi2 u₀ h φ) t z)) (P : Measure ShigaPathSpace) :=
    hMt_sq_int.sub (hB1t_int.add hB2t_int)
  have hXs_int : Integrable (fun z ↦ (shigaLimMart u₀ φ s z) ^ 2 -
      (cylindricalBracket (shigaLimPhi1 γ u₀ b φ) s z +
       cylindricalBracket (shigaLimPhi2 u₀ h φ) s z)) (P : Measure ShigaPathSpace) :=
    hMs_sq_int.sub (hB1s_int.add hB2s_int)
  let Y_box : ShigaPathSpace → ℝ := fun z ↦
    (shigaBoxMart T R u₀ φ s z) ^ 2 -
      ((∫ r in Set.Ioc (0 : ℝ≥0) s, shigaBoxQuad γ T R u₀ φ r z ∂nnvolume) +
       shigaBoxBracketH T R u₀ h φ s z)
  have hY_ae : Y_box =ᵐ[(P : Measure ShigaPathSpace)]
      fun z ↦ (shigaLimMart u₀ φ s z) ^ 2 -
        (cylindricalBracket (shigaLimPhi1 γ u₀ b φ) s z +
         cylindricalBracket (shigaLimPhi2 u₀ h φ) s z) := by
    filter_upwards [hgood] with z hz
    dsimp only [Y_box]
    rw [shigaBoxMart_of_mem_globalGood hu₀_cont hu₀_tem hφ hsupp hφR hsT hz,
      shigaBoxBracketH_of_mem_globalGood hu₀_cont hu₀_tem hh_meas hh_bdd hφ.continuous hsupp
        hφR hsT hz,
      cylindricalBracket_apply]
    congr 2
    refine setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ ?_
    rw [shigaBoxQuad_of_mem_globalGood hγ0 hu₀_cont hu₀_tem hφ.continuous hsupp hφR
        ((NNReal.coe_le_coe.2 hr.2).trans hsT) hz,
      tsum_sq_shigaLimPhi1_eq_shigaLimQuad hγ0 hu₀_cont hu₀_nn hu₀_tem b hφ.continuous hsupp r z]
  have hY_int : Integrable Y_box (P : Measure ShigaPathSpace) := hXs_int.congr hY_ae.symm
  have hY_sm : StronglyMeasurable[shigaFiltration s] Y_box :=
    ((stronglyMeasurable_shigaBoxMart hu₀_cont hu₀_tem hφ hsupp hsT).pow 2).sub
      ((stronglyMeasurable_setIntegral_Ioc_of_continuous_time
        (fun z ↦ continuous_shigaBoxSum_time hu₀_cont hu₀_tem T R (by linarith)
          ((hφ.continuous.pow 2).integrable_of_hasCompactSupport
            (hsupp.comp_left (zero_pow (by norm_num : 2 ≠ 0)))) z)
        (fun r hr ↦ stronglyMeasurable_shigaBoxQuad hγ0 hu₀_cont hu₀_tem hφ.continuous hsupp
          ((NNReal.coe_le_coe.2 hr).trans hsT))).add
        (stronglyMeasurable_shigaBoxBracketH hu₀_cont hu₀_tem hh_meas hh_summ hh_sum
          hφ.continuous hsupp hφR hsT))
  obtain ⟨C_M4, hCM40, hCM4⟩ := shigaCanMart_moment_bound hγ₁ hγ₂ hu₀_cont hu₀_nn hu₀_tem
    b hh_meas hh_summ hh_sum hφ hsupp (T + 1) (p := 2) (by omega)
  obtain ⟨C_B, hCB0, hCB⟩ := shigaCanModeB_moment_bound hγ₁ hγ₂ hu₀_cont hu₀_nn hu₀_tem
    b hh_meas hh_summ hh_sum hφ.continuous hsupp (T + 1)
  obtain ⟨C_H, hCH0, hCH⟩ := shigaCanModeH_moment_bound hγ₁ hγ₂ hu₀_cont hu₀_nn hu₀_tem
    b hh_meas hh_summ hh_sum hφ.continuous hsupp (T + 1)
  obtain ⟨C_Q, hCQ0, hCQ⟩ := shigaCanQuad_moment_bound hγ₁ hγ₂ hu₀_cont hu₀_nn hu₀_tem
    b hh_meas hh_summ hh_sum hφ.continuous hsupp (T + 1)
  have hmodeB_sq_int : ∀ n k : ℕ,
      (∃ B : ℝ, ∀ ω,
        |∫ r in Set.Ioc s t, (shigaCanModeB γ u₀ b h M_h n φ k r ω) ^ 2 ∂nnvolume| ≤ B) ∧
      ∫ ω, (∫ r in Set.Ioc s t, (shigaCanModeB γ u₀ b h M_h n φ k r ω) ^ 2 ∂nnvolume) ^ 2
        ∂shigaCoinMeasure ≤ (t : ℝ) ^ 2 * C_B := fun n k ↦
    shigaCan_setIntegral_bdd_and_sq_bound hu₀_cont hu₀_nn b hh_meas hh_bdd n (T + 1) hst htT hCB0
      (fun r _ ω₁ ω₂ hU ↦ by
        rw [shigaCanModeB_def, shigaCanModeB_def]; congr 1
        exact integral_congr_ae (.of_forall fun x ↦ by dsimp only; rw [hU x]))
      (fun ω ↦ (continuous_shigaCanModeB hγ0 hu₀_cont hChalf hu₀_nn b hh_meas hh_bdd
        hφ.continuous hsupp n k ω).pow 2)
      (fun r hr ↦ by
        have heq : (fun ω ↦ ((shigaCanModeB γ u₀ b h M_h n φ k r ω) ^ 2) ^ 2) =
            fun ω ↦ (shigaCanModeB γ u₀ b h M_h n φ k r ω) ^ 4 := by ext ω; ring
        rw [heq]; exact hCB n k r hr)
  have hmodeH_sq_int : ∀ n k : ℕ,
      (∃ B : ℝ, ∀ ω,
        |∫ r in Set.Ioc s t, (shigaCanModeH γ u₀ b h M_h n φ k r ω) ^ 2 ∂nnvolume| ≤ B) ∧
      ∫ ω, (∫ r in Set.Ioc s t, (shigaCanModeH γ u₀ b h M_h n φ k r ω) ^ 2 ∂nnvolume) ^ 2
        ∂shigaCoinMeasure ≤ (t : ℝ) ^ 2 * C_H := fun n k ↦
    shigaCan_setIntegral_bdd_and_sq_bound hu₀_cont hu₀_nn b hh_meas hh_bdd n (T + 1) hst htT hCH0
      (fun r _ ω₁ ω₂ hU ↦ by
        rw [shigaCanModeH_def, shigaCanModeH_def]; congr 1
        exact integral_congr_ae (.of_forall fun x ↦ by dsimp only; rw [hU x]))
      (fun ω ↦ (continuous_shigaCanModeH hu₀_cont hChalf hu₀_nn b hh_meas hh_bdd
        hφ.continuous hsupp n k ω).pow 2)
      (fun r hr ↦ by
        have heq : (fun ω ↦ ((shigaCanModeH γ u₀ b h M_h n φ k r ω) ^ 2) ^ 2) =
            fun ω ↦ (shigaCanModeH γ u₀ b h M_h n φ k r ω) ^ 4 := by ext ω; ring
        rw [heq]; exact hCH n k r hr)
  have hquad_int : ∀ n : ℕ,
      (∃ B : ℝ, ∀ ω,
        |∫ r in Set.Ioc s t, shigaCanQuad γ u₀ b h M_h n φ r ω ∂nnvolume| ≤ B) ∧
      ∫ ω, (∫ r in Set.Ioc s t, shigaCanQuad γ u₀ b h M_h n φ r ω ∂nnvolume) ^ 2
        ∂shigaCoinMeasure ≤ (t : ℝ) ^ 2 * C_Q := fun n ↦
    shigaCan_setIntegral_bdd_and_sq_bound hu₀_cont hu₀_nn b hh_meas hh_bdd n (T + 1) hst htT hCQ0
      (fun r _ ω₁ ω₂ hU ↦ by
        rw [shigaCanQuad_def, shigaCanQuad_def]
        exact integral_congr_ae (.of_forall fun x ↦ by dsimp only; rw [hU x]))
      (fun ω ↦ continuous_shigaCanQuad hγ0 hu₀_cont hChalf hu₀_nn b hh_meas hh_bdd
        hφ.continuous hsupp n ω)
      (fun r hr ↦ hCQ n r hr)
  refine (shiga_condExp_eq_of_forall_nonneg_cylinder hXt_int hY_int hY_sm
    fun m cs G hG_nn ↦ ?_).trans hY_ae
  let proj : ShigaPathSpace → Fin m → ℝ := fun z i ↦ shigaPastEval (cs i) z
  have hproj_cont : Continuous proj := continuous_pi fun i ↦ continuous_shigaPastEval (cs i)
  have hF_fac : ∀ n, FactorsThroughSet
      (shigaPastSet (⌊(shigaStepsPerUnit b M_h n : ℝ) * (s : ℝ)⌋₊ + 1))
      (fun ω ↦ G (proj (shigaCanonMap γ u₀ b h M_h hu₀_cont hu₀_nn hh_meas hh_bdd n ω))) :=
    fun n ↦ factorsThroughSet_cylinder_canonMap hu₀_cont hu₀_nn b hh_meas hh_bdd n cs G
  have hF_nn : ∀ n ω,
      0 ≤ G (proj (shigaCanonMap γ u₀ b h M_h hu₀_cont hu₀_nn hh_meas hh_bdd n ω)) :=
    fun n ω ↦ hG_nn _
  have hF_bdd : ∀ n ω,
      |G (proj (shigaCanonMap γ u₀ b h M_h hu₀_cont hu₀_nn hh_meas hh_bdd n ω))| ≤ ‖G‖ :=
    fun n ω ↦ by rw [← Real.norm_eq_abs]; exact G.norm_coe_le_norm _
  let gM : ShigaPathSpace → ℝ := fun z ↦
    G (proj z) * ((shigaBoxMart T R u₀ φ t z) ^ 2 - (shigaBoxMart T R u₀ φ s z) ^ 2)
  have hgM_cont : Continuous gM :=
    (G.continuous.comp hproj_cont).mul
      (((continuous_shigaBoxMart hu₀_cont hu₀_tem T R hφ hsupp t).pow 2).sub
        ((continuous_shigaBoxMart hu₀_cont hu₀_tem T R hφ hsupp s).pow 2))
  have hgM_canon : ∀ n ω,
      gM (shigaCanonMap γ u₀ b h M_h hu₀_cont hu₀_nn hh_meas hh_bdd n ω) =
        G (proj (shigaCanonMap γ u₀ b h M_h hu₀_cont hu₀_nn hh_meas hh_bdd n ω)) *
          ((shigaCanMart γ u₀ b h M_h n φ t ω) ^ 2 -
            (shigaCanMart γ u₀ b h M_h n φ s ω) ^ 2) := fun n ω ↦ by
    dsimp only [gM]
    rw [shigaBoxMart_canonMap (γ := γ) hu₀_cont hu₀_nn hu₀_tem b hh_meas hh_bdd
        hφ hsupp hφR htT n ω,
      shigaBoxMart_canonMap (γ := γ) hu₀_cont hu₀_nn hu₀_tem b hh_meas hh_bdd
        hφ hsupp hφR hsT n ω]
  have hlim_gM : Tendsto (fun j ↦ ∫ ω, gM (shigaCanonMap γ u₀ b h M_h hu₀_cont hu₀_nn
      hh_meas hh_bdd (φ_sub j) ω) ∂shigaCoinMeasure) atTop
      (𝓝 (∫ z, gM z ∂(P : Measure ShigaPathSpace))) := by
    refine (tendsto_integral_shigaCanonLaw_of_sq_bound hu₀_cont hu₀_nn b hh_meas hh_bdd
      hweak hgM_cont (C := 4 * ‖G‖ ^ 2 * C_M4) (by positivity) (fun j ↦ ?_) (fun j ↦ ?_)).2
    · obtain ⟨_, Bt, hBt⟩ := measurable_shigaCanMart (γ := γ) hu₀_cont hu₀_nn b hh_meas hh_bdd
        (φ_sub j) φ t
      obtain ⟨_, Bs, hBs⟩ := measurable_shigaCanMart (γ := γ) hu₀_cont hu₀_nn b hh_meas hh_bdd
        (φ_sub j) φ s
      refine shiga_integrable_sq_of_bdd
        (hgM_cont.measurable.comp
          (measurable_shigaCanonMap γ u₀ b h M_h hu₀_cont hu₀_nn hh_meas hh_bdd (φ_sub j)))
        (C := ‖G‖ * (Bt ^ 2 + Bs ^ 2)) fun ω ↦ ?_
      rw [hgM_canon, abs_mul]
      refine mul_le_mul (hF_bdd _ _) ?_ (abs_nonneg _) (norm_nonneg _)
      have h1 : |(shigaCanMart γ u₀ b h M_h (φ_sub j) φ t ω) ^ 2| ≤ Bt ^ 2 := by
        rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hBt ω) 2
      have h2 : |(shigaCanMart γ u₀ b h M_h (φ_sub j) φ s ω) ^ 2| ≤ Bs ^ 2 := by
        rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hBs ω) 2
      exact (abs_sub _ _).trans (add_le_add h1 h2)
    · set n : ℕ := φ_sub j
      obtain ⟨hmCt, Bt, hBt⟩ := measurable_shigaCanMart (γ := γ) hu₀_cont hu₀_nn b hh_meas hh_bdd
        n φ t
      obtain ⟨hmCs, Bs, hBs⟩ := measurable_shigaCanMart (γ := γ) hu₀_cont hu₀_nn b hh_meas hh_bdd
        n φ s
      have hMt4 : Integrable (fun ω ↦ (shigaCanMart γ u₀ b h M_h n φ t ω) ^ 4)
          shigaCoinMeasure :=
        shiga_integrable_of_bdd_meas (hmCt.pow_const 4) (C := Bt ^ 4) fun ω ↦ by
          rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hBt ω) 4
      have hMs4 : Integrable (fun ω ↦ (shigaCanMart γ u₀ b h M_h n φ s ω) ^ 4)
          shigaCoinMeasure :=
        shiga_integrable_of_bdd_meas (hmCs.pow_const 4) (C := Bs ^ 4) fun ω ↦ by
          rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hBs ω) 4
      have hgM2 : Integrable (fun ω ↦ (gM (shigaCanonMap γ u₀ b h M_h hu₀_cont hu₀_nn
          hh_meas hh_bdd n ω)) ^ 2) shigaCoinMeasure := by
        refine shiga_integrable_sq_of_bdd
          (hgM_cont.measurable.comp
            (measurable_shigaCanonMap γ u₀ b h M_h hu₀_cont hu₀_nn hh_meas hh_bdd n))
          (C := ‖G‖ * (Bt ^ 2 + Bs ^ 2)) fun ω ↦ ?_
        rw [hgM_canon, abs_mul]
        refine mul_le_mul (hF_bdd _ _) ?_ (abs_nonneg _) (norm_nonneg _)
        have h1 : |(shigaCanMart γ u₀ b h M_h n φ t ω) ^ 2| ≤ Bt ^ 2 := by
          rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hBt ω) 2
        have h2 : |(shigaCanMart γ u₀ b h M_h n φ s ω) ^ 2| ≤ Bs ^ 2 := by
          rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hBs ω) 2
        exact (abs_sub _ _).trans (add_le_add h1 h2)
      calc ∫ ω, (gM (shigaCanonMap γ u₀ b h M_h hu₀_cont hu₀_nn hh_meas hh_bdd n ω)) ^ 2
              ∂shigaCoinMeasure
          ≤ ∫ ω, ((2 * ‖G‖ ^ 2) * (shigaCanMart γ u₀ b h M_h n φ t ω) ^ 4 +
              (2 * ‖G‖ ^ 2) * (shigaCanMart γ u₀ b h M_h n φ s ω) ^ 4)
              ∂shigaCoinMeasure := by
            refine integral_mono hgM2 ((hMt4.const_mul _).add (hMs4.const_mul _)) fun ω ↦ ?_
            rw [hgM_canon, mul_pow]
            have hG2 : (G (proj (shigaCanonMap γ u₀ b h M_h hu₀_cont hu₀_nn
                hh_meas hh_bdd n ω))) ^ 2 ≤ ‖G‖ ^ 2 := by
              have h1 := hF_bdd n ω
              simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h1 2
            have hsub : ((shigaCanMart γ u₀ b h M_h n φ t ω) ^ 2 -
                (shigaCanMart γ u₀ b h M_h n φ s ω) ^ 2) ^ 2 ≤
                2 * (shigaCanMart γ u₀ b h M_h n φ t ω) ^ 4 +
                2 * (shigaCanMart γ u₀ b h M_h n φ s ω) ^ 4 := by
              nlinarith [sq_nonneg ((shigaCanMart γ u₀ b h M_h n φ t ω) ^ 2 +
                (shigaCanMart γ u₀ b h M_h n φ s ω) ^ 2)]
            nlinarith [sq_nonneg ((shigaCanMart γ u₀ b h M_h n φ t ω) ^ 2 -
              (shigaCanMart γ u₀ b h M_h n φ s ω) ^ 2)]
        _ = (2 * ‖G‖ ^ 2) * ∫ ω, (shigaCanMart γ u₀ b h M_h n φ t ω) ^ 4 ∂shigaCoinMeasure +
            (2 * ‖G‖ ^ 2) * ∫ ω, (shigaCanMart γ u₀ b h M_h n φ s ω) ^ 4 ∂shigaCoinMeasure := by
            rw [integral_add (hMt4.const_mul _) (hMs4.const_mul _),
              integral_const_mul, integral_const_mul]
        _ ≤ 4 * ‖G‖ ^ 2 * C_M4 := by
            have hmt : ∫ ω, (shigaCanMart γ u₀ b h M_h n φ t ω) ^ 4 ∂shigaCoinMeasure ≤ C_M4 := by
              simpa using hCM4 n t htT
            have hms : ∫ ω, (shigaCanMart γ u₀ b h M_h n φ s ω) ^ 4 ∂shigaCoinMeasure ≤ C_M4 := by
              simpa using hCM4 n s hsT
            nlinarith [sq_nonneg ‖G‖]
  have hlim_boxModeB_sq : ∀ k : ℕ,
      Tendsto (fun j ↦ ∫ ω,
          G (proj (shigaCanonMap γ u₀ b h M_h hu₀_cont hu₀_nn hh_meas hh_bdd (φ_sub j) ω)) *
            (∫ r in Set.Ioc s t,
              (shigaCanModeB γ u₀ b h M_h (φ_sub j) φ k r ω) ^ 2 ∂nnvolume)
          ∂shigaCoinMeasure)
        atTop (𝓝 (∫ z, G (proj z) *
          (∫ r in Set.Ioc s t, (shigaBoxModeB γ T R u₀ b φ k r z) ^ 2 ∂nnvolume)
          ∂(P : Measure ShigaPathSpace))) := by
    intro k
    let fB : ShigaPathSpace → ℝ := fun z ↦
      G (proj z) * ∫ r in Set.Ioc s t, (shigaBoxModeB γ T R u₀ b φ k r z) ^ 2 ∂nnvolume
    have hfB_cont : Continuous fB :=
      (G.continuous.comp hproj_cont).mul
        (continuous_setIntegral_sq_shigaBoxModeB hγ0 hu₀_cont hu₀_tem b T R
          hφ.continuous hsupp k s t)
    have hfB_canon : ∀ n ω,
        fB (shigaCanonMap γ u₀ b h M_h hu₀_cont hu₀_nn hh_meas hh_bdd n ω) =
          G (proj (shigaCanonMap γ u₀ b h M_h hu₀_cont hu₀_nn hh_meas hh_bdd n ω)) *
            ∫ r in Set.Ioc s t, (shigaCanModeB γ u₀ b h M_h n φ k r ω) ^ 2 ∂nnvolume :=
      fun n ω ↦ by
        dsimp only [fB]; congr 1
        refine setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ ?_
        rw [shigaBoxModeB_canonMap hγ0 hu₀_cont hu₀_nn hu₀_tem b hh_meas hh_bdd
          hφ.continuous hsupp hφR ((NNReal.coe_le_coe.2 hr.2).trans htT) n k ω]
    have ht := (tendsto_integral_shigaCanonLaw_of_sq_bound hu₀_cont hu₀_nn b hh_meas hh_bdd
      hweak hfB_cont (C := ‖G‖ ^ 2 * ((t : ℝ) ^ 2 * C_B)) (by positivity)
      (fun j ↦ by
        obtain ⟨Bi, hBi⟩ := (hmodeB_sq_int (φ_sub j) k).1
        refine shiga_integrable_sq_of_bdd
          (hfB_cont.measurable.comp
            (measurable_shigaCanonMap γ u₀ b h M_h hu₀_cont hu₀_nn hh_meas hh_bdd (φ_sub j)))
          (C := ‖G‖ * Bi) fun ω ↦ ?_
        rw [hfB_canon, abs_mul]
        exact mul_le_mul (hF_bdd _ _) (hBi ω) (abs_nonneg _) (norm_nonneg _))
      (fun j ↦ by
        set n : ℕ := φ_sub j
        obtain ⟨Bi, hBi⟩ := (hmodeB_sq_int n k).1
        have hI_meas : Measurable (fun ω ↦
            ∫ r in Set.Ioc s t, (shigaCanModeB γ u₀ b h M_h n φ k r ω) ^ 2 ∂nnvolume) := by
          have hrew : (fun ω ↦
              ∫ r in Set.Ioc s t, (shigaCanModeB γ u₀ b h M_h n φ k r ω) ^ 2 ∂nnvolume) =
              (fun z ↦ ∫ r in Set.Ioc s t, (shigaBoxModeB γ T R u₀ b φ k r z) ^ 2 ∂nnvolume) ∘
                shigaCanonMap γ u₀ b h M_h hu₀_cont hu₀_nn hh_meas hh_bdd n := by
            ext ω; dsimp only [Function.comp_def]
            refine setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ ?_
            rw [shigaBoxModeB_canonMap hγ0 hu₀_cont hu₀_nn hu₀_tem b hh_meas hh_bdd
              hφ.continuous hsupp hφR ((NNReal.coe_le_coe.2 hr.2).trans htT) n k ω]
          rw [hrew]
          exact (continuous_setIntegral_sq_shigaBoxModeB hγ0 hu₀_cont hu₀_tem b T R
            hφ.continuous hsupp k s t).measurable.comp
            (measurable_shigaCanonMap γ u₀ b h M_h hu₀_cont hu₀_nn hh_meas hh_bdd n)
        have hI2 := shiga_integrable_sq_of_bdd hI_meas hBi
        have hfB2 : Integrable (fun ω ↦ (fB (shigaCanonMap γ u₀ b h M_h hu₀_cont hu₀_nn
            hh_meas hh_bdd n ω)) ^ 2) shigaCoinMeasure := by
          refine shiga_integrable_sq_of_bdd
            (hfB_cont.measurable.comp
              (measurable_shigaCanonMap γ u₀ b h M_h hu₀_cont hu₀_nn hh_meas hh_bdd n))
            (C := ‖G‖ * Bi) fun ω ↦ ?_
          rw [hfB_canon, abs_mul]
          exact mul_le_mul (hF_bdd _ _) (hBi ω) (abs_nonneg _) (norm_nonneg _)
        calc ∫ ω, (fB (shigaCanonMap γ u₀ b h M_h hu₀_cont hu₀_nn hh_meas hh_bdd n ω)) ^ 2
                ∂shigaCoinMeasure
            ≤ ∫ ω, ‖G‖ ^ 2 *
                (∫ r in Set.Ioc s t, (shigaCanModeB γ u₀ b h M_h n φ k r ω) ^ 2 ∂nnvolume) ^ 2
                ∂shigaCoinMeasure := by
              refine integral_mono hfB2 (hI2.const_mul _) fun ω ↦ ?_
              rw [hfB_canon, mul_pow]
              have hG2 : (G (proj (shigaCanonMap γ u₀ b h M_h hu₀_cont hu₀_nn
                  hh_meas hh_bdd n ω))) ^ 2 ≤ ‖G‖ ^ 2 := by
                simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hF_bdd n ω) 2
              exact mul_le_mul_of_nonneg_right hG2 (sq_nonneg _)
          _ = ‖G‖ ^ 2 * ∫ ω,
                (∫ r in Set.Ioc s t, (shigaCanModeB γ u₀ b h M_h n φ k r ω) ^ 2 ∂nnvolume) ^ 2
                ∂shigaCoinMeasure := integral_const_mul _ _
          _ ≤ ‖G‖ ^ 2 * ((t : ℝ) ^ 2 * C_B) :=
              mul_le_mul_of_nonneg_left (hmodeB_sq_int n k).2 (sq_nonneg _))).2
    simpa only [hfB_canon] using ht
  have hlim_boxModeH_sq : ∀ k : ℕ,
      Tendsto (fun j ↦ ∫ ω,
          G (proj (shigaCanonMap γ u₀ b h M_h hu₀_cont hu₀_nn hh_meas hh_bdd (φ_sub j) ω)) *
            (∫ r in Set.Ioc s t,
              (shigaCanModeH γ u₀ b h M_h (φ_sub j) φ k r ω) ^ 2 ∂nnvolume)
          ∂shigaCoinMeasure)
        atTop (𝓝 (∫ z, G (proj z) *
          (∫ r in Set.Ioc s t, (shigaBoxModeH T R u₀ h φ k r z) ^ 2 ∂nnvolume)
          ∂(P : Measure ShigaPathSpace))) := by
    intro k
    let fH : ShigaPathSpace → ℝ := fun z ↦
      G (proj z) * ∫ r in Set.Ioc s t, (shigaBoxModeH T R u₀ h φ k r z) ^ 2 ∂nnvolume
    have hfH_cont : Continuous fH :=
      (G.continuous.comp hproj_cont).mul
        (continuous_setIntegral_sq_shigaBoxModeH hu₀_cont hu₀_tem hh_meas hh_bdd T R
          hφ.continuous hsupp k s t)
    have hfH_canon : ∀ n ω,
        fH (shigaCanonMap γ u₀ b h M_h hu₀_cont hu₀_nn hh_meas hh_bdd n ω) =
          G (proj (shigaCanonMap γ u₀ b h M_h hu₀_cont hu₀_nn hh_meas hh_bdd n ω)) *
            ∫ r in Set.Ioc s t, (shigaCanModeH γ u₀ b h M_h n φ k r ω) ^ 2 ∂nnvolume :=
      fun n ω ↦ by
        dsimp only [fH]; congr 1
        refine setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ ?_
        rw [shigaBoxModeH_canonMap (γ := γ) hu₀_cont hu₀_nn hu₀_tem b hh_meas hh_bdd
          hφ.continuous hsupp hφR ((NNReal.coe_le_coe.2 hr.2).trans htT) n k ω]
    have ht := (tendsto_integral_shigaCanonLaw_of_sq_bound hu₀_cont hu₀_nn b hh_meas hh_bdd
      hweak hfH_cont (C := ‖G‖ ^ 2 * ((t : ℝ) ^ 2 * C_H)) (by positivity)
      (fun j ↦ by
        obtain ⟨Bi, hBi⟩ := (hmodeH_sq_int (φ_sub j) k).1
        refine shiga_integrable_sq_of_bdd
          (hfH_cont.measurable.comp
            (measurable_shigaCanonMap γ u₀ b h M_h hu₀_cont hu₀_nn hh_meas hh_bdd (φ_sub j)))
          (C := ‖G‖ * Bi) fun ω ↦ ?_
        rw [hfH_canon, abs_mul]
        exact mul_le_mul (hF_bdd _ _) (hBi ω) (abs_nonneg _) (norm_nonneg _))
      (fun j ↦ by
        set n : ℕ := φ_sub j
        obtain ⟨Bi, hBi⟩ := (hmodeH_sq_int n k).1
        have hI_meas : Measurable (fun ω ↦
            ∫ r in Set.Ioc s t, (shigaCanModeH γ u₀ b h M_h n φ k r ω) ^ 2 ∂nnvolume) := by
          have hrew : (fun ω ↦
              ∫ r in Set.Ioc s t, (shigaCanModeH γ u₀ b h M_h n φ k r ω) ^ 2 ∂nnvolume) =
              (fun z ↦ ∫ r in Set.Ioc s t, (shigaBoxModeH T R u₀ h φ k r z) ^ 2 ∂nnvolume) ∘
                shigaCanonMap γ u₀ b h M_h hu₀_cont hu₀_nn hh_meas hh_bdd n := by
            ext ω; dsimp only [Function.comp_def]
            refine setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ ?_
            rw [shigaBoxModeH_canonMap (γ := γ) hu₀_cont hu₀_nn hu₀_tem b hh_meas hh_bdd
              hφ.continuous hsupp hφR ((NNReal.coe_le_coe.2 hr.2).trans htT) n k ω]
          rw [hrew]
          exact (continuous_setIntegral_sq_shigaBoxModeH hu₀_cont hu₀_tem hh_meas hh_bdd T R
            hφ.continuous hsupp k s t).measurable.comp
            (measurable_shigaCanonMap γ u₀ b h M_h hu₀_cont hu₀_nn hh_meas hh_bdd n)
        have hI2 := shiga_integrable_sq_of_bdd hI_meas hBi
        have hfH2 : Integrable (fun ω ↦ (fH (shigaCanonMap γ u₀ b h M_h hu₀_cont hu₀_nn
            hh_meas hh_bdd n ω)) ^ 2) shigaCoinMeasure := by
          refine shiga_integrable_sq_of_bdd
            (hfH_cont.measurable.comp
              (measurable_shigaCanonMap γ u₀ b h M_h hu₀_cont hu₀_nn hh_meas hh_bdd n))
            (C := ‖G‖ * Bi) fun ω ↦ ?_
          rw [hfH_canon, abs_mul]
          exact mul_le_mul (hF_bdd _ _) (hBi ω) (abs_nonneg _) (norm_nonneg _)
        calc ∫ ω, (fH (shigaCanonMap γ u₀ b h M_h hu₀_cont hu₀_nn hh_meas hh_bdd n ω)) ^ 2
                ∂shigaCoinMeasure
            ≤ ∫ ω, ‖G‖ ^ 2 *
                (∫ r in Set.Ioc s t, (shigaCanModeH γ u₀ b h M_h n φ k r ω) ^ 2 ∂nnvolume) ^ 2
                ∂shigaCoinMeasure := by
              refine integral_mono hfH2 (hI2.const_mul _) fun ω ↦ ?_
              rw [hfH_canon, mul_pow]
              have hG2 : (G (proj (shigaCanonMap γ u₀ b h M_h hu₀_cont hu₀_nn
                  hh_meas hh_bdd n ω))) ^ 2 ≤ ‖G‖ ^ 2 := by
                simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hF_bdd n ω) 2
              exact mul_le_mul_of_nonneg_right hG2 (sq_nonneg _)
          _ = ‖G‖ ^ 2 * ∫ ω,
                (∫ r in Set.Ioc s t, (shigaCanModeH γ u₀ b h M_h n φ k r ω) ^ 2 ∂nnvolume) ^ 2
                ∂shigaCoinMeasure := integral_const_mul _ _
          _ ≤ ‖G‖ ^ 2 * ((t : ℝ) ^ 2 * C_H) :=
              mul_le_mul_of_nonneg_left (hmodeH_sq_int n k).2 (sq_nonneg _))).2
    simpa only [hfH_canon] using ht
  have hlim_boxQuad :
      Tendsto (fun j ↦ ∫ ω,
          G (proj (shigaCanonMap γ u₀ b h M_h hu₀_cont hu₀_nn hh_meas hh_bdd (φ_sub j) ω)) *
            (∫ r in Set.Ioc s t, shigaCanQuad γ u₀ b h M_h (φ_sub j) φ r ω ∂nnvolume)
          ∂shigaCoinMeasure)
        atTop (𝓝 (∫ z, G (proj z) *
          (∫ r in Set.Ioc s t, shigaBoxQuad γ T R u₀ φ r z ∂nnvolume)
          ∂(P : Measure ShigaPathSpace))) := by
    let fQ : ShigaPathSpace → ℝ := fun z ↦
      G (proj z) * ∫ r in Set.Ioc s t, shigaBoxQuad γ T R u₀ φ r z ∂nnvolume
    have hfQ_cont : Continuous fQ :=
      (G.continuous.comp hproj_cont).mul
        (continuous_setIntegral_shigaBoxQuad hγ0 hu₀_cont hu₀_tem T R hφ.continuous hsupp s t)
    have hfQ_canon : ∀ n ω,
        fQ (shigaCanonMap γ u₀ b h M_h hu₀_cont hu₀_nn hh_meas hh_bdd n ω) =
          G (proj (shigaCanonMap γ u₀ b h M_h hu₀_cont hu₀_nn hh_meas hh_bdd n ω)) *
            ∫ r in Set.Ioc s t, shigaCanQuad γ u₀ b h M_h n φ r ω ∂nnvolume :=
      fun n ω ↦ by
        dsimp only [fQ]; congr 1
        refine setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ ?_
        rw [shigaBoxQuad_canonMap hγ0 hu₀_cont hu₀_nn hu₀_tem b hh_meas hh_bdd
          hφ.continuous hsupp hφR ((NNReal.coe_le_coe.2 hr.2).trans htT) n ω]
    have ht := (tendsto_integral_shigaCanonLaw_of_sq_bound hu₀_cont hu₀_nn b hh_meas hh_bdd
      hweak hfQ_cont (C := ‖G‖ ^ 2 * ((t : ℝ) ^ 2 * C_Q)) (by positivity)
      (fun j ↦ by
        obtain ⟨Bi, hBi⟩ := (hquad_int (φ_sub j)).1
        refine shiga_integrable_sq_of_bdd
          (hfQ_cont.measurable.comp
            (measurable_shigaCanonMap γ u₀ b h M_h hu₀_cont hu₀_nn hh_meas hh_bdd (φ_sub j)))
          (C := ‖G‖ * Bi) fun ω ↦ ?_
        rw [hfQ_canon, abs_mul]
        exact mul_le_mul (hF_bdd _ _) (hBi ω) (abs_nonneg _) (norm_nonneg _))
      (fun j ↦ by
        set n : ℕ := φ_sub j
        obtain ⟨Bi, hBi⟩ := (hquad_int n).1
        have hI_meas : Measurable (fun ω ↦
            ∫ r in Set.Ioc s t, shigaCanQuad γ u₀ b h M_h n φ r ω ∂nnvolume) := by
          have hrew : (fun ω ↦
              ∫ r in Set.Ioc s t, shigaCanQuad γ u₀ b h M_h n φ r ω ∂nnvolume) =
              (fun z ↦ ∫ r in Set.Ioc s t, shigaBoxQuad γ T R u₀ φ r z ∂nnvolume) ∘
                shigaCanonMap γ u₀ b h M_h hu₀_cont hu₀_nn hh_meas hh_bdd n := by
            ext ω; dsimp only [Function.comp_def]
            refine setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ ?_
            rw [shigaBoxQuad_canonMap hγ0 hu₀_cont hu₀_nn hu₀_tem b hh_meas hh_bdd
              hφ.continuous hsupp hφR ((NNReal.coe_le_coe.2 hr.2).trans htT) n ω]
          rw [hrew]
          exact (continuous_setIntegral_shigaBoxQuad hγ0 hu₀_cont hu₀_tem T R
            hφ.continuous hsupp s t).measurable.comp
            (measurable_shigaCanonMap γ u₀ b h M_h hu₀_cont hu₀_nn hh_meas hh_bdd n)
        have hI2 := shiga_integrable_sq_of_bdd hI_meas hBi
        have hfQ2 : Integrable (fun ω ↦ (fQ (shigaCanonMap γ u₀ b h M_h hu₀_cont hu₀_nn
            hh_meas hh_bdd n ω)) ^ 2) shigaCoinMeasure := by
          refine shiga_integrable_sq_of_bdd
            (hfQ_cont.measurable.comp
              (measurable_shigaCanonMap γ u₀ b h M_h hu₀_cont hu₀_nn hh_meas hh_bdd n))
            (C := ‖G‖ * Bi) fun ω ↦ ?_
          rw [hfQ_canon, abs_mul]
          exact mul_le_mul (hF_bdd _ _) (hBi ω) (abs_nonneg _) (norm_nonneg _)
        calc ∫ ω, (fQ (shigaCanonMap γ u₀ b h M_h hu₀_cont hu₀_nn hh_meas hh_bdd n ω)) ^ 2
                ∂shigaCoinMeasure
            ≤ ∫ ω, ‖G‖ ^ 2 *
                (∫ r in Set.Ioc s t, shigaCanQuad γ u₀ b h M_h n φ r ω ∂nnvolume) ^ 2
                ∂shigaCoinMeasure := by
              refine integral_mono hfQ2 (hI2.const_mul _) fun ω ↦ ?_
              rw [hfQ_canon, mul_pow]
              have hG2 : (G (proj (shigaCanonMap γ u₀ b h M_h hu₀_cont hu₀_nn
                  hh_meas hh_bdd n ω))) ^ 2 ≤ ‖G‖ ^ 2 := by
                simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hF_bdd n ω) 2
              exact mul_le_mul_of_nonneg_right hG2 (sq_nonneg _)
          _ = ‖G‖ ^ 2 * ∫ ω,
                (∫ r in Set.Ioc s t, shigaCanQuad γ u₀ b h M_h n φ r ω ∂nnvolume) ^ 2
                ∂shigaCoinMeasure := integral_const_mul _ _
          _ ≤ ‖G‖ ^ 2 * ((t : ℝ) ^ 2 * C_Q) :=
              mul_le_mul_of_nonneg_left (hquad_int n).2 (sq_nonneg _))).2
    simpa only [hfQ_canon] using ht
  -- Lower bound: for every K, ∑_{k<K} E[G * (∫ B_k^2 + ∫ H_k^2)] ≤ E[gM].
  have hlower_K : ∀ K : ℕ,
      (∑ k ∈ range K, ∫ z, G (proj z) *
          (∫ r in Set.Ioc s t, (shigaBoxModeB γ T R u₀ b φ k r z) ^ 2 ∂nnvolume)
          ∂(P : Measure ShigaPathSpace)) +
      (∑ k ∈ range K, ∫ z, G (proj z) *
          (∫ r in Set.Ioc s t, (shigaBoxModeH T R u₀ h φ k r z) ^ 2 ∂nnvolume)
          ∂(P : Measure ShigaPathSpace)) ≤
      ∫ z, gM z ∂(P : Measure ShigaPathSpace) := by
    intro K
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hev_full := eventually_integral_mul_shigaCanMart_sq_sub_ge hγ₁ hγ₂ hu₀_cont hu₀_nn
      hu₀_tem b hh_meas hh_summ hh_sum hφ hsupp hst hF_fac hF_nn hF_bdd K hε
    have hev_sub := hφ_mono.tendsto_atTop.eventually hev_full
    have hlhs_lim : Tendsto (fun j ↦
        (∑ k ∈ range K, ∫ ω,
          G (proj (shigaCanonMap γ u₀ b h M_h hu₀_cont hu₀_nn hh_meas hh_bdd (φ_sub j) ω)) *
            (∫ r in Set.Ioc s t,
              (shigaCanModeB γ u₀ b h M_h (φ_sub j) φ k r ω) ^ 2 ∂nnvolume)
          ∂shigaCoinMeasure) +
        (∑ k ∈ range K, ∫ ω,
          G (proj (shigaCanonMap γ u₀ b h M_h hu₀_cont hu₀_nn hh_meas hh_bdd (φ_sub j) ω)) *
            (∫ r in Set.Ioc s t,
              (shigaCanModeH γ u₀ b h M_h (φ_sub j) φ k r ω) ^ 2 ∂nnvolume)
          ∂shigaCoinMeasure)) atTop
        (𝓝 ((∑ k ∈ range K, ∫ z, G (proj z) *
            (∫ r in Set.Ioc s t, (shigaBoxModeB γ T R u₀ b φ k r z) ^ 2 ∂nnvolume)
            ∂(P : Measure ShigaPathSpace)) +
          (∑ k ∈ range K, ∫ z, G (proj z) *
            (∫ r in Set.Ioc s t, (shigaBoxModeH T R u₀ h φ k r z) ^ 2 ∂nnvolume)
            ∂(P : Measure ShigaPathSpace)))) :=
      (tendsto_finsetSum (range K) fun k _ ↦ hlim_boxModeB_sq k).add
        (tendsto_finsetSum (range K) fun k _ ↦ hlim_boxModeH_sq k)
    refine le_of_tendsto_of_tendsto hlhs_lim (hlim_gM.add tendsto_const_nhds) ?_
    filter_upwards [hev_sub] with j hj
    set n : ℕ := φ_sub j
    have hint_B : ∀ k ∈ range K, Integrable (fun ω ↦
        G (proj (shigaCanonMap γ u₀ b h M_h hu₀_cont hu₀_nn hh_meas hh_bdd n ω)) *
          ∫ r in Set.Ioc s t, (shigaCanModeB γ u₀ b h M_h n φ k r ω) ^ 2 ∂nnvolume)
        shigaCoinMeasure := fun k _ ↦ by
      obtain ⟨Bi, hBi⟩ := (hmodeB_sq_int n k).1
      have hmeas : Measurable (fun ω ↦
          G (proj (shigaCanonMap γ u₀ b h M_h hu₀_cont hu₀_nn hh_meas hh_bdd n ω)) *
            ∫ r in Set.Ioc s t, (shigaCanModeB γ u₀ b h M_h n φ k r ω) ^ 2 ∂nnvolume) := by
        have hrew : (fun ω ↦
            G (proj (shigaCanonMap γ u₀ b h M_h hu₀_cont hu₀_nn hh_meas hh_bdd n ω)) *
              ∫ r in Set.Ioc s t, (shigaCanModeB γ u₀ b h M_h n φ k r ω) ^ 2 ∂nnvolume) =
            (fun z ↦ G (proj z) *
              ∫ r in Set.Ioc s t, (shigaBoxModeB γ T R u₀ b φ k r z) ^ 2 ∂nnvolume) ∘
              shigaCanonMap γ u₀ b h M_h hu₀_cont hu₀_nn hh_meas hh_bdd n := by
          ext ω; dsimp only [Function.comp_def]; congr 1
          refine setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ ?_
          rw [shigaBoxModeB_canonMap hγ0 hu₀_cont hu₀_nn hu₀_tem b hh_meas hh_bdd
            hφ.continuous hsupp hφR ((NNReal.coe_le_coe.2 hr.2).trans htT) n k ω]
        rw [hrew]
        exact ((G.continuous.comp hproj_cont).mul
          (continuous_setIntegral_sq_shigaBoxModeB hγ0 hu₀_cont hu₀_tem b T R
            hφ.continuous hsupp k s t)).measurable.comp
          (measurable_shigaCanonMap γ u₀ b h M_h hu₀_cont hu₀_nn hh_meas hh_bdd n)
      exact shiga_integrable_of_bdd_meas hmeas (C := ‖G‖ * Bi) fun ω ↦ by
        rw [abs_mul]; exact mul_le_mul (hF_bdd n ω) (hBi ω) (abs_nonneg _) (norm_nonneg _)
    have hint_H : ∀ k ∈ range K, Integrable (fun ω ↦
        G (proj (shigaCanonMap γ u₀ b h M_h hu₀_cont hu₀_nn hh_meas hh_bdd n ω)) *
          ∫ r in Set.Ioc s t, (shigaCanModeH γ u₀ b h M_h n φ k r ω) ^ 2 ∂nnvolume)
        shigaCoinMeasure := fun k _ ↦ by
      obtain ⟨Bi, hBi⟩ := (hmodeH_sq_int n k).1
      have hmeas : Measurable (fun ω ↦
          G (proj (shigaCanonMap γ u₀ b h M_h hu₀_cont hu₀_nn hh_meas hh_bdd n ω)) *
            ∫ r in Set.Ioc s t, (shigaCanModeH γ u₀ b h M_h n φ k r ω) ^ 2 ∂nnvolume) := by
        have hrew : (fun ω ↦
            G (proj (shigaCanonMap γ u₀ b h M_h hu₀_cont hu₀_nn hh_meas hh_bdd n ω)) *
              ∫ r in Set.Ioc s t, (shigaCanModeH γ u₀ b h M_h n φ k r ω) ^ 2 ∂nnvolume) =
            (fun z ↦ G (proj z) *
              ∫ r in Set.Ioc s t, (shigaBoxModeH T R u₀ h φ k r z) ^ 2 ∂nnvolume) ∘
              shigaCanonMap γ u₀ b h M_h hu₀_cont hu₀_nn hh_meas hh_bdd n := by
          ext ω; dsimp only [Function.comp_def]; congr 1
          refine setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ ?_
          rw [shigaBoxModeH_canonMap (γ := γ) hu₀_cont hu₀_nn hu₀_tem b hh_meas hh_bdd
            hφ.continuous hsupp hφR ((NNReal.coe_le_coe.2 hr.2).trans htT) n k ω]
        rw [hrew]
        exact ((G.continuous.comp hproj_cont).mul
          (continuous_setIntegral_sq_shigaBoxModeH hu₀_cont hu₀_tem hh_meas hh_bdd T R
            hφ.continuous hsupp k s t)).measurable.comp
          (measurable_shigaCanonMap γ u₀ b h M_h hu₀_cont hu₀_nn hh_meas hh_bdd n)
      exact shiga_integrable_of_bdd_meas hmeas (C := ‖G‖ * Bi) fun ω ↦ by
        rw [abs_mul]; exact mul_le_mul (hF_bdd n ω) (hBi ω) (abs_nonneg _) (norm_nonneg _)
    have hlhs_eq :
        (∑ k ∈ range K, ∫ ω,
          G (proj (shigaCanonMap γ u₀ b h M_h hu₀_cont hu₀_nn hh_meas hh_bdd n ω)) *
            (∫ r in Set.Ioc s t, (shigaCanModeB γ u₀ b h M_h n φ k r ω) ^ 2 ∂nnvolume)
          ∂shigaCoinMeasure) +
        (∑ k ∈ range K, ∫ ω,
          G (proj (shigaCanonMap γ u₀ b h M_h hu₀_cont hu₀_nn hh_meas hh_bdd n ω)) *
            (∫ r in Set.Ioc s t, (shigaCanModeH γ u₀ b h M_h n φ k r ω) ^ 2 ∂nnvolume)
          ∂shigaCoinMeasure) =
        ∫ ω, G (proj (shigaCanonMap γ u₀ b h M_h hu₀_cont hu₀_nn hh_meas hh_bdd n ω)) *
          (∑ k ∈ range K,
              ∫ r in Set.Ioc s t, (shigaCanModeB γ u₀ b h M_h n φ k r ω) ^ 2 ∂nnvolume +
           ∑ k ∈ range K,
              ∫ r in Set.Ioc s t, (shigaCanModeH γ u₀ b h M_h n φ k r ω) ^ 2 ∂nnvolume)
          ∂shigaCoinMeasure := by
      rw [← integral_finsetSum (range K) hint_B, ← integral_finsetSum (range K) hint_H,
        ← integral_add (integrable_finsetSum (range K) hint_B)
          (integrable_finsetSum (range K) hint_H)]
      refine integral_congr_ae (.of_forall fun ω ↦ ?_)
      simp only [mul_add, Finset.mul_sum]
    rw [hlhs_eq]
    simpa only [← hgM_canon] using hj
  -- Integrability of individual box-mode square terms under P.
  have hP_int_B : ∀ k : ℕ, Integrable (fun z ↦ G (proj z) *
      ∫ r in Set.Ioc s t, (shigaBoxModeB γ T R u₀ b φ k r z) ^ 2 ∂nnvolume)
      (P : Measure ShigaPathSpace) := fun k ↦ by
    refine (hB1t_int.const_mul ‖G‖).mono'
      (((G.continuous.comp hproj_cont).mul
        (continuous_setIntegral_sq_shigaBoxModeB hγ0 hu₀_cont hu₀_tem b T R
          hφ.continuous hsupp k s t)).aestronglyMeasurable) ?_
    filter_upwards [hgood] with z hz
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (setIntegral_nonneg measurableSet_Ioc
      fun _ _ ↦ sq_nonneg _)]
    refine mul_le_mul (by rw [← Real.norm_eq_abs]; exact G.norm_coe_le_norm _) ?_
      (setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ sq_nonneg _) (norm_nonneg _)
    have hcont_k := continuous_shigaLimPhi1_of_mem_globalGood hγ0 hu₀_cont hu₀_nn hu₀_tem
      b hφ.continuous hsupp k hz
    have hcont_q := continuous_shigaLimQuad_of_mem_globalGood hγ0 hu₀_cont hu₀_nn hu₀_tem
      hφ.continuous hsupp hz
    have heq_I : ∫ r in Set.Ioc s t, (shigaBoxModeB γ T R u₀ b φ k r z) ^ 2 ∂nnvolume =
        ∫ r in Set.Ioc s t, (shigaLimPhi1 γ u₀ b φ r z k) ^ 2 ∂nnvolume :=
      setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ by
        rw [shigaBoxModeB_of_mem_globalGood hγ0 hu₀_cont hu₀_tem b hφ.continuous hsupp hφR
          ((NNReal.coe_le_coe.2 hr.2).trans htT) k hz]
    rw [heq_I, cylindricalBracket_apply]
    calc ∫ r in Set.Ioc s t, (shigaLimPhi1 γ u₀ b φ r z k) ^ 2 ∂nnvolume
        ≤ ∫ r in Set.Ioc s t, shigaLimQuad γ u₀ φ r z ∂nnvolume := by
          refine setIntegral_mono_on
            (((hcont_k.pow 2).continuousOn.integrableOn_compact isCompact_Icc).mono_set
              Set.Ioc_subset_Icc_self)
            ((hcont_q.continuousOn.integrableOn_compact isCompact_Icc).mono_set
              Set.Ioc_subset_Icc_self)
            measurableSet_Ioc fun r _ ↦ ?_
          rw [← tsum_sq_shigaLimPhi1_eq_shigaLimQuad hγ0 hu₀_cont hu₀_nn hu₀_tem b
            hφ.continuous hsupp r z]
          exact (summable_sq_shigaLimPhi1 hγ0 hu₀_cont hu₀_nn hu₀_tem b
            hφ.continuous hsupp r z).le_tsum k fun _ _ ↦ sq_nonneg _
      _ ≤ ∫ r in Set.Ioc (0 : ℝ≥0) t, shigaLimQuad γ u₀ φ r z ∂nnvolume :=
          setIntegral_mono_set
            ((hcont_q.continuousOn.integrableOn_compact isCompact_Icc).mono_set
              Set.Ioc_subset_Icc_self)
            (.of_forall fun r ↦ shigaLimQuad_nonneg hu₀_nn φ r z)
            (.of_forall fun _ hr ↦ ⟨lt_of_le_of_lt (zero_le : (0 : ℝ≥0) ≤ s) hr.1, hr.2⟩)
      _ = ∫ r in Set.Ioc (0 : ℝ≥0) t, ∑' m : ℕ, (shigaLimPhi1 γ u₀ b φ r z m) ^ 2 ∂nnvolume :=
          setIntegral_congr_fun measurableSet_Ioc fun r _ ↦
            (tsum_sq_shigaLimPhi1_eq_shigaLimQuad hγ0 hu₀_cont hu₀_nn hu₀_tem b
              hφ.continuous hsupp r z).symm
  have hP_int_H : ∀ k : ℕ, Integrable (fun z ↦ G (proj z) *
      ∫ r in Set.Ioc s t, (shigaBoxModeH T R u₀ h φ k r z) ^ 2 ∂nnvolume)
      (P : Measure ShigaPathSpace) := fun k ↦ by
    refine (hB2t_int.const_mul ‖G‖).mono'
      (((G.continuous.comp hproj_cont).mul
        (continuous_setIntegral_sq_shigaBoxModeH hu₀_cont hu₀_tem hh_meas hh_bdd T R
          hφ.continuous hsupp k s t)).aestronglyMeasurable) ?_
    filter_upwards [hgood] with z hz
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (setIntegral_nonneg measurableSet_Ioc
      fun _ _ ↦ sq_nonneg _)]
    refine mul_le_mul (by rw [← Real.norm_eq_abs]; exact G.norm_coe_le_norm _) ?_
      (setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ sq_nonneg _) (norm_nonneg _)
    have hcont_k := continuous_shigaLimPhi2_of_mem_globalGood hu₀_cont hu₀_nn hu₀_tem
      hh_meas hh_bdd hφ.continuous hsupp k hz
    have hint_q := integrableOn_tsum_sq_shigaLimPhi2_of_mem_globalGood hu₀_cont hu₀_nn hu₀_tem
      hh_meas hh_summ hh_sum hφ.continuous hsupp t hz
    have heq_I : ∫ r in Set.Ioc s t, (shigaBoxModeH T R u₀ h φ k r z) ^ 2 ∂nnvolume =
        ∫ r in Set.Ioc s t, (shigaLimPhi2 u₀ h φ r z k) ^ 2 ∂nnvolume :=
      setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ by
        rw [shigaBoxModeH_of_mem_globalGood hu₀_cont hu₀_tem hh_meas hh_bdd hφ.continuous
          hsupp hφR ((NNReal.coe_le_coe.2 hr.2).trans htT) k hz]
    rw [heq_I, cylindricalBracket_apply]
    calc ∫ r in Set.Ioc s t, (shigaLimPhi2 u₀ h φ r z k) ^ 2 ∂nnvolume
        ≤ ∫ r in Set.Ioc s t, ∑' m : ℕ, (shigaLimPhi2 u₀ h φ r z m) ^ 2 ∂nnvolume := by
          refine setIntegral_mono_on
            (((hcont_k.pow 2).continuousOn.integrableOn_compact isCompact_Icc).mono_set
              Set.Ioc_subset_Icc_self)
            (hint_q.mono_set fun _ hr ↦ ⟨lt_of_le_of_lt (zero_le : (0 : ℝ≥0) ≤ s) hr.1, hr.2⟩)
            measurableSet_Ioc fun r _ ↦ ?_
          exact (summable_sq_shigaLimPhi2_of_mem_globalGood hu₀_cont hu₀_tem hh_meas hh_summ
            hh_sum hφ.continuous hsupp r hz).le_tsum k fun _ _ ↦ sq_nonneg _
      _ ≤ ∫ r in Set.Ioc (0 : ℝ≥0) t, ∑' m : ℕ, (shigaLimPhi2 u₀ h φ r z m) ^ 2 ∂nnvolume :=
          setIntegral_mono_set hint_q (.of_forall fun _ ↦ tsum_nonneg fun _ ↦ sq_nonneg _)
            (.of_forall fun _ hr ↦ ⟨lt_of_le_of_lt (zero_le : (0 : ℝ≥0) ≤ s) hr.1, hr.2⟩)
  -- Target bracket-increment integral on [s, t].
  let gBr : ShigaPathSpace → ℝ := fun z ↦
    G (proj z) *
      ((∫ r in Set.Ioc s t, ∑' k : ℕ, (shigaLimPhi1 γ u₀ b φ r z k) ^ 2 ∂nnvolume) +
       (∫ r in Set.Ioc s t, ∑' k : ℕ, (shigaLimPhi2 u₀ h φ r z k) ^ 2 ∂nnvolume))
  -- Pass K → ∞ in hlower_K via DCT to get ∫ gBr ≤ ∫ gM.
  have hle_low : ∫ z, gBr z ∂(P : Measure ShigaPathSpace) ≤
      ∫ z, gM z ∂(P : Measure ShigaPathSpace) := by
    let F_K : ℕ → ShigaPathSpace → ℝ := fun K z ↦
      G (proj z) *
        ((∑ k ∈ range K, ∫ r in Set.Ioc s t, (shigaBoxModeB γ T R u₀ b φ k r z) ^ 2 ∂nnvolume) +
         (∑ k ∈ range K, ∫ r in Set.Ioc s t, (shigaBoxModeH T R u₀ h φ k r z) ^ 2 ∂nnvolume))
    have hFK_eq : ∀ K : ℕ,
        ∫ z, F_K K z ∂(P : Measure ShigaPathSpace) =
          (∑ k ∈ range K, ∫ z, G (proj z) *
            (∫ r in Set.Ioc s t, (shigaBoxModeB γ T R u₀ b φ k r z) ^ 2 ∂nnvolume)
            ∂(P : Measure ShigaPathSpace)) +
          (∑ k ∈ range K, ∫ z, G (proj z) *
            (∫ r in Set.Ioc s t, (shigaBoxModeH T R u₀ h φ k r z) ^ 2 ∂nnvolume)
            ∂(P : Measure ShigaPathSpace)) := fun K ↦ by
      rw [← integral_finsetSum (range K) (fun k _ ↦ hP_int_B k),
        ← integral_finsetSum (range K) (fun k _ ↦ hP_int_H k),
        ← integral_add (integrable_finsetSum (range K) fun k _ ↦ hP_int_B k)
          (integrable_finsetSum (range K) fun k _ ↦ hP_int_H k)]
      refine integral_congr_ae (.of_forall fun z ↦ ?_)
      dsimp only [F_K]; simp only [mul_add, Finset.mul_sum]
    have hFK_lim : Tendsto (fun K ↦ ∫ z, F_K K z ∂(P : Measure ShigaPathSpace)) atTop
        (𝓝 (∫ z, gBr z ∂(P : Measure ShigaPathSpace))) := by
      refine tendsto_integral_of_dominated_convergence
        (fun z ↦ ‖G‖ * (cylindricalBracket (shigaLimPhi1 γ u₀ b φ) t z +
          cylindricalBracket (shigaLimPhi2 u₀ h φ) t z))
        (fun K ↦ ((G.continuous.comp hproj_cont).mul
          ((continuous_finsetSum (range K) fun k _ ↦
            continuous_setIntegral_sq_shigaBoxModeB hγ0 hu₀_cont hu₀_tem b T R
              hφ.continuous hsupp k s t).add
          (continuous_finsetSum (range K) fun k _ ↦
            continuous_setIntegral_sq_shigaBoxModeH hu₀_cont hu₀_tem hh_meas hh_bdd T R
              hφ.continuous hsupp k s t))).aestronglyMeasurable)
        ((hB1t_int.add hB2t_int).const_mul ‖G‖)
        (fun K ↦ ?_) ?_
      · filter_upwards [hgood] with z hz
        dsimp only [F_K]
        have hnn1 : 0 ≤ ∑ k ∈ range K,
            ∫ r in Set.Ioc s t, (shigaBoxModeB γ T R u₀ b φ k r z) ^ 2 ∂nnvolume :=
          Finset.sum_nonneg fun _ _ ↦ setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ sq_nonneg _
        have hnn2 : 0 ≤ ∑ k ∈ range K,
            ∫ r in Set.Ioc s t, (shigaBoxModeH T R u₀ h φ k r z) ^ 2 ∂nnvolume :=
          Finset.sum_nonneg fun _ _ ↦ setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ sq_nonneg _
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (add_nonneg hnn1 hnn2)]
        refine mul_le_mul (by rw [← Real.norm_eq_abs]; exact G.norm_coe_le_norm _)
          (add_le_add ?_ ?_) (add_nonneg hnn1 hnn2) (norm_nonneg _)
        · have hcont_q := continuous_shigaLimQuad_of_mem_globalGood hγ0 hu₀_cont hu₀_nn hu₀_tem
            hφ.continuous hsupp hz
          have hsum_eq : ∑ k ∈ range K,
              ∫ r in Set.Ioc s t, (shigaBoxModeB γ T R u₀ b φ k r z) ^ 2 ∂nnvolume =
              ∫ r in Set.Ioc s t, ∑ k ∈ range K, (shigaLimPhi1 γ u₀ b φ r z k) ^ 2 ∂nnvolume := by
            rw [← integral_finsetSum (range K) fun k _ ↦
              show IntegrableOn (fun r ↦ (shigaBoxModeB γ T R u₀ b φ k r z) ^ 2)
                  (Set.Ioc s t) nnvolume from
                (((continuous_pow 2).comp (continuous_shigaBoxSum_time hu₀_cont hu₀_tem T R hγ0
                  (integrable_basis_mul_test b hφ.continuous hsupp k) z))
                  |>.continuousOn.integrableOn_compact isCompact_Icc).mono_set
                  Set.Ioc_subset_Icc_self]
            refine setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ Finset.sum_congr rfl fun k _ ↦
              by rw [shigaBoxModeB_of_mem_globalGood hγ0 hu₀_cont hu₀_tem b hφ.continuous hsupp
                hφR ((NNReal.coe_le_coe.2 hr.2).trans htT) k hz]
          rw [hsum_eq, cylindricalBracket_apply]
          calc ∫ r in Set.Ioc s t, ∑ k ∈ range K, (shigaLimPhi1 γ u₀ b φ r z k) ^ 2 ∂nnvolume
              ≤ ∫ r in Set.Ioc s t, shigaLimQuad γ u₀ φ r z ∂nnvolume := by
                refine setIntegral_mono_on
                  ((continuous_finsetSum (range K) fun k _ ↦
                    (continuous_shigaLimPhi1_of_mem_globalGood hγ0 hu₀_cont hu₀_nn hu₀_tem b
                      hφ.continuous hsupp k hz).pow 2).continuousOn.integrableOn_compact
                    isCompact_Icc |>.mono_set Set.Ioc_subset_Icc_self)
                  ((hcont_q.continuousOn.integrableOn_compact isCompact_Icc).mono_set
                    Set.Ioc_subset_Icc_self)
                  measurableSet_Ioc fun r _ ↦ ?_
                rw [← tsum_sq_shigaLimPhi1_eq_shigaLimQuad hγ0 hu₀_cont hu₀_nn hu₀_tem b
                  hφ.continuous hsupp r z]
                exact (summable_sq_shigaLimPhi1 hγ0 hu₀_cont hu₀_nn hu₀_tem b
                  hφ.continuous hsupp r z).sum_le_tsum (range K) fun _ _ ↦ sq_nonneg _
            _ ≤ ∫ r in Set.Ioc (0 : ℝ≥0) t, shigaLimQuad γ u₀ φ r z ∂nnvolume :=
                setIntegral_mono_set
                  ((hcont_q.continuousOn.integrableOn_compact isCompact_Icc).mono_set
                    Set.Ioc_subset_Icc_self)
                  (.of_forall fun r ↦ shigaLimQuad_nonneg hu₀_nn φ r z)
                  (.of_forall fun _ hr ↦ ⟨lt_of_le_of_lt (zero_le : (0 : ℝ≥0) ≤ s) hr.1, hr.2⟩)
            _ = ∫ r in Set.Ioc (0 : ℝ≥0) t,
                  ∑' k : ℕ, (shigaLimPhi1 γ u₀ b φ r z k) ^ 2 ∂nnvolume :=
                setIntegral_congr_fun measurableSet_Ioc fun r _ ↦
                  (tsum_sq_shigaLimPhi1_eq_shigaLimQuad hγ0 hu₀_cont hu₀_nn hu₀_tem b
                    hφ.continuous hsupp r z).symm
        · have hint_q := integrableOn_tsum_sq_shigaLimPhi2_of_mem_globalGood hu₀_cont hu₀_nn
            hu₀_tem hh_meas hh_summ hh_sum hφ.continuous hsupp t hz
          have hsum_eq : ∑ k ∈ range K,
              ∫ r in Set.Ioc s t, (shigaBoxModeH T R u₀ h φ k r z) ^ 2 ∂nnvolume =
              ∫ r in Set.Ioc s t, ∑ k ∈ range K, (shigaLimPhi2 u₀ h φ r z k) ^ 2 ∂nnvolume := by
            rw [← integral_finsetSum (range K) fun k _ ↦
              show IntegrableOn (fun r ↦ (shigaBoxModeH T R u₀ h φ k r z) ^ 2)
                  (Set.Ioc s t) nnvolume from
                (((continuous_pow 2).comp (continuous_shigaBoxSum_time hu₀_cont hu₀_tem T R
                  zero_lt_one (integrable_env_mul_test hh_meas hh_bdd hφ.continuous hsupp k) z))
                  |>.continuousOn.integrableOn_compact isCompact_Icc).mono_set
                  Set.Ioc_subset_Icc_self]
            refine setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ Finset.sum_congr rfl fun k _ ↦
              by rw [shigaBoxModeH_of_mem_globalGood hu₀_cont hu₀_tem hh_meas hh_bdd hφ.continuous
                hsupp hφR ((NNReal.coe_le_coe.2 hr.2).trans htT) k hz]
          rw [hsum_eq, cylindricalBracket_apply]
          calc ∫ r in Set.Ioc s t, ∑ k ∈ range K, (shigaLimPhi2 u₀ h φ r z k) ^ 2 ∂nnvolume
              ≤ ∫ r in Set.Ioc s t, ∑' k : ℕ, (shigaLimPhi2 u₀ h φ r z k) ^ 2 ∂nnvolume := by
                refine setIntegral_mono_on
                  ((continuous_finsetSum (range K) fun k _ ↦
                    (continuous_shigaLimPhi2_of_mem_globalGood hu₀_cont hu₀_nn hu₀_tem hh_meas
                      hh_bdd hφ.continuous hsupp k hz).pow 2).continuousOn.integrableOn_compact
                    isCompact_Icc |>.mono_set Set.Ioc_subset_Icc_self)
                  (hint_q.mono_set fun _ hr ↦
                    ⟨lt_of_le_of_lt (zero_le : (0 : ℝ≥0) ≤ s) hr.1, hr.2⟩)
                  measurableSet_Ioc fun r _ ↦ ?_
                exact (summable_sq_shigaLimPhi2_of_mem_globalGood hu₀_cont hu₀_tem hh_meas hh_summ
                  hh_sum hφ.continuous hsupp r hz).sum_le_tsum (range K) fun _ _ ↦ sq_nonneg _
            _ ≤ ∫ r in Set.Ioc (0 : ℝ≥0) t,
                  ∑' k : ℕ, (shigaLimPhi2 u₀ h φ r z k) ^ 2 ∂nnvolume :=
                setIntegral_mono_set hint_q (.of_forall fun _ ↦ tsum_nonneg fun _ ↦ sq_nonneg _)
                  (.of_forall fun _ hr ↦ ⟨lt_of_le_of_lt (zero_le : (0 : ℝ≥0) ≤ s) hr.1, hr.2⟩)
      · filter_upwards [hgood] with z hz
        dsimp only [F_K, gBr]
        refine tendsto_const_nhds.mul ?_
        have h1 := tendsto_sum_setIntegral_sq_shigaBoxModeB_of_mem_globalGood hγ0 hu₀_cont hu₀_nn
          hu₀_tem b hφ.continuous hsupp hφR (s := s) htT hz
        have h2 := tendsto_sum_setIntegral_sq_shigaBoxModeH hu₀_cont hu₀_tem hh_meas hh_summ
          hh_sum hφ.continuous hsupp hφR (s := s) htT z
        have h2_eq : (∫ r in Set.Ioc s t,
              ∑' k : ℕ, (shigaBoxModeH T R u₀ h φ k r z) ^ 2 ∂nnvolume) =
            ∫ r in Set.Ioc s t, ∑' k : ℕ, (shigaLimPhi2 u₀ h φ r z k) ^ 2 ∂nnvolume :=
          setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ tsum_congr fun k ↦
            congrArg (· ^ 2) (shigaBoxModeH_of_mem_globalGood hu₀_cont hu₀_tem hh_meas hh_bdd
              hφ.continuous hsupp hφR ((NNReal.coe_le_coe.2 hr.2).trans htT) k hz)
        rw [h2_eq] at h2
        exact h1.add h2
    refine le_of_tendsto hFK_lim (.of_forall fun K ↦ ?_)
    rw [hFK_eq K]
    exact hlower_K K
  -- Upper bound: for every ε > 0, pick K from eventually_integral_mul_shigaCanMart_sq_sub_le.
  have hle_high : ∫ z, gM z ∂(P : Measure ShigaPathSpace) ≤
      ∫ z, gBr z ∂(P : Measure ShigaPathSpace) := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨K, hev_full⟩ := eventually_integral_mul_shigaCanMart_sq_sub_le hγ₁ hγ₂ hu₀_cont hu₀_nn
      hu₀_tem b hh_meas hh_summ hh_sum hφ hsupp hst hF_fac hF_nn hF_bdd hε
    have hev_sub := hφ_mono.tendsto_atTop.eventually hev_full
    have hrhs_lim : Tendsto (fun j ↦
        (∫ ω, G (proj (shigaCanonMap γ u₀ b h M_h hu₀_cont hu₀_nn hh_meas hh_bdd (φ_sub j) ω)) *
            (∫ r in Set.Ioc s t, shigaCanQuad γ u₀ b h M_h (φ_sub j) φ r ω ∂nnvolume)
          ∂shigaCoinMeasure) +
        (∑ k ∈ range K, ∫ ω,
          G (proj (shigaCanonMap γ u₀ b h M_h hu₀_cont hu₀_nn hh_meas hh_bdd (φ_sub j) ω)) *
            (∫ r in Set.Ioc s t,
              (shigaCanModeH γ u₀ b h M_h (φ_sub j) φ k r ω) ^ 2 ∂nnvolume)
          ∂shigaCoinMeasure) + ε) atTop
        (𝓝 ((∫ z, G (proj z) *
            (∫ r in Set.Ioc s t, shigaBoxQuad γ T R u₀ φ r z ∂nnvolume)
            ∂(P : Measure ShigaPathSpace)) +
          (∑ k ∈ range K, ∫ z, G (proj z) *
            (∫ r in Set.Ioc s t, (shigaBoxModeH T R u₀ h φ k r z) ^ 2 ∂nnvolume)
            ∂(P : Measure ShigaPathSpace)) + ε)) :=
      (hlim_boxQuad.add (tendsto_finsetSum (range K) fun k _ ↦ hlim_boxModeH_sq k)).add
        tendsto_const_nhds
    have hstep1 : ∫ z, gM z ∂(P : Measure ShigaPathSpace) ≤
        (∫ z, G (proj z) *
          (∫ r in Set.Ioc s t, shigaBoxQuad γ T R u₀ φ r z ∂nnvolume)
          ∂(P : Measure ShigaPathSpace)) +
        (∑ k ∈ range K, ∫ z, G (proj z) *
          (∫ r in Set.Ioc s t, (shigaBoxModeH T R u₀ h φ k r z) ^ 2 ∂nnvolume)
          ∂(P : Measure ShigaPathSpace)) + ε := by
      refine le_of_tendsto_of_tendsto hlim_gM hrhs_lim ?_
      filter_upwards [hev_sub] with j hj
      set n : ℕ := φ_sub j
      have hint_Q : Integrable (fun ω ↦
          G (proj (shigaCanonMap γ u₀ b h M_h hu₀_cont hu₀_nn hh_meas hh_bdd n ω)) *
            ∫ r in Set.Ioc s t, shigaCanQuad γ u₀ b h M_h n φ r ω ∂nnvolume)
          shigaCoinMeasure := by
        obtain ⟨Bi, hBi⟩ := (hquad_int n).1
        have hmeas : Measurable (fun ω ↦
            G (proj (shigaCanonMap γ u₀ b h M_h hu₀_cont hu₀_nn hh_meas hh_bdd n ω)) *
              ∫ r in Set.Ioc s t, shigaCanQuad γ u₀ b h M_h n φ r ω ∂nnvolume) := by
          have hrew : (fun ω ↦
              G (proj (shigaCanonMap γ u₀ b h M_h hu₀_cont hu₀_nn hh_meas hh_bdd n ω)) *
                ∫ r in Set.Ioc s t, shigaCanQuad γ u₀ b h M_h n φ r ω ∂nnvolume) =
              (fun z ↦ G (proj z) *
                ∫ r in Set.Ioc s t, shigaBoxQuad γ T R u₀ φ r z ∂nnvolume) ∘
                shigaCanonMap γ u₀ b h M_h hu₀_cont hu₀_nn hh_meas hh_bdd n := by
            ext ω; dsimp only [Function.comp_def]; congr 1
            refine setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ ?_
            rw [shigaBoxQuad_canonMap hγ0 hu₀_cont hu₀_nn hu₀_tem b hh_meas hh_bdd
              hφ.continuous hsupp hφR ((NNReal.coe_le_coe.2 hr.2).trans htT) n ω]
          rw [hrew]
          exact ((G.continuous.comp hproj_cont).mul
            (continuous_setIntegral_shigaBoxQuad hγ0 hu₀_cont hu₀_tem T R
              hφ.continuous hsupp s t)).measurable.comp
            (measurable_shigaCanonMap γ u₀ b h M_h hu₀_cont hu₀_nn hh_meas hh_bdd n)
        exact shiga_integrable_of_bdd_meas hmeas (C := ‖G‖ * Bi) fun ω ↦ by
          rw [abs_mul]; exact mul_le_mul (hF_bdd n ω) (hBi ω) (abs_nonneg _) (norm_nonneg _)
      have hint_H : ∀ k ∈ range K, Integrable (fun ω ↦
          G (proj (shigaCanonMap γ u₀ b h M_h hu₀_cont hu₀_nn hh_meas hh_bdd n ω)) *
            ∫ r in Set.Ioc s t, (shigaCanModeH γ u₀ b h M_h n φ k r ω) ^ 2 ∂nnvolume)
          shigaCoinMeasure := fun k _ ↦ by
        obtain ⟨Bi, hBi⟩ := (hmodeH_sq_int n k).1
        have hmeas : Measurable (fun ω ↦
            G (proj (shigaCanonMap γ u₀ b h M_h hu₀_cont hu₀_nn hh_meas hh_bdd n ω)) *
              ∫ r in Set.Ioc s t, (shigaCanModeH γ u₀ b h M_h n φ k r ω) ^ 2 ∂nnvolume) := by
          have hrew : (fun ω ↦
              G (proj (shigaCanonMap γ u₀ b h M_h hu₀_cont hu₀_nn hh_meas hh_bdd n ω)) *
                ∫ r in Set.Ioc s t, (shigaCanModeH γ u₀ b h M_h n φ k r ω) ^ 2 ∂nnvolume) =
              (fun z ↦ G (proj z) *
                ∫ r in Set.Ioc s t, (shigaBoxModeH T R u₀ h φ k r z) ^ 2 ∂nnvolume) ∘
                shigaCanonMap γ u₀ b h M_h hu₀_cont hu₀_nn hh_meas hh_bdd n := by
            ext ω; dsimp only [Function.comp_def]; congr 1
            refine setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ ?_
            rw [shigaBoxModeH_canonMap (γ := γ) hu₀_cont hu₀_nn hu₀_tem b hh_meas hh_bdd
              hφ.continuous hsupp hφR ((NNReal.coe_le_coe.2 hr.2).trans htT) n k ω]
          rw [hrew]
          exact ((G.continuous.comp hproj_cont).mul
            (continuous_setIntegral_sq_shigaBoxModeH hu₀_cont hu₀_tem hh_meas hh_bdd T R
              hφ.continuous hsupp k s t)).measurable.comp
            (measurable_shigaCanonMap γ u₀ b h M_h hu₀_cont hu₀_nn hh_meas hh_bdd n)
        exact shiga_integrable_of_bdd_meas hmeas (C := ‖G‖ * Bi) fun ω ↦ by
          rw [abs_mul]; exact mul_le_mul (hF_bdd n ω) (hBi ω) (abs_nonneg _) (norm_nonneg _)
      have hrhs_eq :
          (∫ ω, G (proj (shigaCanonMap γ u₀ b h M_h hu₀_cont hu₀_nn hh_meas hh_bdd n ω)) *
              (∫ r in Set.Ioc s t, shigaCanQuad γ u₀ b h M_h n φ r ω ∂nnvolume)
            ∂shigaCoinMeasure) +
          (∑ k ∈ range K, ∫ ω,
            G (proj (shigaCanonMap γ u₀ b h M_h hu₀_cont hu₀_nn hh_meas hh_bdd n ω)) *
              (∫ r in Set.Ioc s t, (shigaCanModeH γ u₀ b h M_h n φ k r ω) ^ 2 ∂nnvolume)
            ∂shigaCoinMeasure) =
          ∫ ω, G (proj (shigaCanonMap γ u₀ b h M_h hu₀_cont hu₀_nn hh_meas hh_bdd n ω)) *
            (∫ r in Set.Ioc s t, shigaCanQuad γ u₀ b h M_h n φ r ω ∂nnvolume +
             ∑ k ∈ range K,
                ∫ r in Set.Ioc s t, (shigaCanModeH γ u₀ b h M_h n φ k r ω) ^ 2 ∂nnvolume)
            ∂shigaCoinMeasure := by
        rw [← integral_finsetSum (range K) hint_H,
          ← integral_add hint_Q (integrable_finsetSum (range K) hint_H)]
        refine integral_congr_ae (.of_forall fun ω ↦ ?_)
        simp only [mul_add, Finset.mul_sum]
      rw [hrhs_eq]
      simpa only [← hgM_canon] using hj
    have hP_int_Q : Integrable (fun z ↦ G (proj z) *
        ∫ r in Set.Ioc s t, shigaBoxQuad γ T R u₀ φ r z ∂nnvolume)
        (P : Measure ShigaPathSpace) := by
      refine (hB1t_int.const_mul ‖G‖).mono'
        (((G.continuous.comp hproj_cont).mul
          (continuous_setIntegral_shigaBoxQuad hγ0 hu₀_cont hu₀_tem T R
            hφ.continuous hsupp s t)).aestronglyMeasurable) ?_
      filter_upwards [hgood] with z hz
      have hcont_q := continuous_shigaLimQuad_of_mem_globalGood hγ0 hu₀_cont hu₀_nn hu₀_tem
        hφ.continuous hsupp hz
      have heq_I : ∫ r in Set.Ioc s t, shigaBoxQuad γ T R u₀ φ r z ∂nnvolume =
          ∫ r in Set.Ioc s t, shigaLimQuad γ u₀ φ r z ∂nnvolume :=
        setIntegral_congr_fun measurableSet_Ioc fun r hr ↦
          shigaBoxQuad_of_mem_globalGood hγ0 hu₀_cont hu₀_tem hφ.continuous hsupp hφR
            ((NNReal.coe_le_coe.2 hr.2).trans htT) hz
      rw [heq_I, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (setIntegral_nonneg measurableSet_Ioc
          fun r _ ↦ shigaLimQuad_nonneg hu₀_nn φ r z)]
      refine mul_le_mul (by rw [← Real.norm_eq_abs]; exact G.norm_coe_le_norm _) ?_
        (setIntegral_nonneg measurableSet_Ioc fun r _ ↦ shigaLimQuad_nonneg hu₀_nn φ r z)
        (norm_nonneg _)
      rw [cylindricalBracket_apply]
      calc ∫ r in Set.Ioc s t, shigaLimQuad γ u₀ φ r z ∂nnvolume
          ≤ ∫ r in Set.Ioc (0 : ℝ≥0) t, shigaLimQuad γ u₀ φ r z ∂nnvolume :=
            setIntegral_mono_set
              ((hcont_q.continuousOn.integrableOn_compact isCompact_Icc).mono_set
                Set.Ioc_subset_Icc_self)
              (.of_forall fun r ↦ shigaLimQuad_nonneg hu₀_nn φ r z)
              (.of_forall fun _ hr ↦ ⟨lt_of_le_of_lt (zero_le : (0 : ℝ≥0) ≤ s) hr.1, hr.2⟩)
        _ = ∫ r in Set.Ioc (0 : ℝ≥0) t,
              ∑' k : ℕ, (shigaLimPhi1 γ u₀ b φ r z k) ^ 2 ∂nnvolume :=
            setIntegral_congr_fun measurableSet_Ioc fun r _ ↦
              (tsum_sq_shigaLimPhi1_eq_shigaLimQuad hγ0 hu₀_cont hu₀_nn hu₀_tem b
                hφ.continuous hsupp r z).symm
    have hgBr_int : Integrable gBr (P : Measure ShigaPathSpace) := by
      have hae : gBr =ᵐ[(P : Measure ShigaPathSpace)]
          fun z ↦ G (proj z) *
            ((cylindricalBracket (shigaLimPhi1 γ u₀ b φ) t z -
              cylindricalBracket (shigaLimPhi1 γ u₀ b φ) s z) +
             (cylindricalBracket (shigaLimPhi2 u₀ h φ) t z -
              cylindricalBracket (shigaLimPhi2 u₀ h φ) s z)) := by
        filter_upwards [hgood] with z hz
        dsimp only [gBr]
        have hunion : Set.Ioc (0 : ℝ≥0) t = Set.Ioc (0 : ℝ≥0) s ∪ Set.Ioc s t :=
          (Set.Ioc_union_Ioc_eq_Ioc (zero_le : (0 : ℝ≥0) ≤ s) hst).symm
        have hcont_q := continuous_shigaLimQuad_of_mem_globalGood hγ0 hu₀_cont hu₀_nn hu₀_tem
          hφ.continuous hsupp hz
        have hq_int1 : IntegrableOn
            (fun r : ℝ≥0 ↦ ∑' k : ℕ, (shigaLimPhi1 γ u₀ b φ r z k) ^ 2)
            (Set.Ioc (0 : ℝ≥0) t) nnvolume := by
          have heq : (fun r : ℝ≥0 ↦ ∑' k : ℕ, (shigaLimPhi1 γ u₀ b φ r z k) ^ 2) =
              fun r ↦ shigaLimQuad γ u₀ φ r z :=
            funext fun r ↦ tsum_sq_shigaLimPhi1_eq_shigaLimQuad hγ0 hu₀_cont hu₀_nn hu₀_tem b
              hφ.continuous hsupp r z
          rw [heq]
          exact (hcont_q.continuousOn.integrableOn_compact isCompact_Icc).mono_set
            Set.Ioc_subset_Icc_self
        have hq_int2 := integrableOn_tsum_sq_shigaLimPhi2_of_mem_globalGood hu₀_cont hu₀_nn
          hu₀_tem hh_meas hh_summ hh_sum hφ.continuous hsupp t hz
        have hs1 : cylindricalBracket (shigaLimPhi1 γ u₀ b φ) t z =
            cylindricalBracket (shigaLimPhi1 γ u₀ b φ) s z +
            ∫ r in Set.Ioc s t, ∑' k : ℕ, (shigaLimPhi1 γ u₀ b φ r z k) ^ 2 ∂nnvolume := by
          rw [cylindricalBracket_apply, cylindricalBracket_apply, hunion,
            setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
              (hq_int1.mono_set (Set.Ioc_subset_Ioc_right hst))
              (hq_int1.mono_set fun _ hr ↦
                ⟨lt_of_le_of_lt (zero_le : (0 : ℝ≥0) ≤ s) hr.1, hr.2⟩)]
        have hs2 : cylindricalBracket (shigaLimPhi2 u₀ h φ) t z =
            cylindricalBracket (shigaLimPhi2 u₀ h φ) s z +
            ∫ r in Set.Ioc s t, ∑' k : ℕ, (shigaLimPhi2 u₀ h φ r z k) ^ 2 ∂nnvolume := by
          rw [cylindricalBracket_apply, cylindricalBracket_apply, hunion,
            setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
              (hq_int2.mono_set (Set.Ioc_subset_Ioc_right hst))
              (hq_int2.mono_set fun _ hr ↦
                ⟨lt_of_le_of_lt (zero_le : (0 : ℝ≥0) ≤ s) hr.1, hr.2⟩)]
        rw [hs1, hs2]; ring
      exact (((hB1t_int.sub hB1s_int).add (hB2t_int.sub hB2s_int)).bdd_mul
        (G.continuous.comp hproj_cont).aestronglyMeasurable
        (.of_forall fun z ↦ G.norm_coe_le_norm (proj z))).congr hae.symm
    have hstep2 :
        (∫ z, G (proj z) *
          (∫ r in Set.Ioc s t, shigaBoxQuad γ T R u₀ φ r z ∂nnvolume)
          ∂(P : Measure ShigaPathSpace)) +
        (∑ k ∈ range K, ∫ z, G (proj z) *
          (∫ r in Set.Ioc s t, (shigaBoxModeH T R u₀ h φ k r z) ^ 2 ∂nnvolume)
          ∂(P : Measure ShigaPathSpace)) ≤
        ∫ z, gBr z ∂(P : Measure ShigaPathSpace) := by
      rw [← integral_finsetSum (range K) fun k _ ↦ hP_int_H k,
        ← integral_add hP_int_Q (integrable_finsetSum (range K) fun k _ ↦ hP_int_H k)]
      refine integral_mono_ae
        (hP_int_Q.add (integrable_finsetSum (range K) fun k _ ↦ hP_int_H k)) hgBr_int ?_
      filter_upwards [hgood] with z hz
      dsimp only [gBr]
      have hlhs : G (proj z) * (∫ r in Set.Ioc s t, shigaBoxQuad γ T R u₀ φ r z ∂nnvolume) +
          ∑ k ∈ range K, G (proj z) *
            ∫ r in Set.Ioc s t, (shigaBoxModeH T R u₀ h φ k r z) ^ 2 ∂nnvolume =
          G (proj z) *
            ((∫ r in Set.Ioc s t, shigaBoxQuad γ T R u₀ φ r z ∂nnvolume) +
             ∑ k ∈ range K,
                ∫ r in Set.Ioc s t, (shigaBoxModeH T R u₀ h φ k r z) ^ 2 ∂nnvolume) := by
        simp only [mul_add, Finset.mul_sum]
      rw [hlhs]
      refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (hG_nn _)
      · refine le_of_eq (setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ ?_)
        rw [shigaBoxQuad_of_mem_globalGood hγ0 hu₀_cont hu₀_tem hφ.continuous hsupp hφR
            ((NNReal.coe_le_coe.2 hr.2).trans htT) hz,
          tsum_sq_shigaLimPhi1_eq_shigaLimQuad hγ0 hu₀_cont hu₀_nn hu₀_tem b
            hφ.continuous hsupp r z]
      · have hint_q := integrableOn_tsum_sq_shigaLimPhi2_of_mem_globalGood hu₀_cont hu₀_nn
          hu₀_tem hh_meas hh_summ hh_sum hφ.continuous hsupp t hz
        have hsum_eq : ∑ k ∈ range K,
            ∫ r in Set.Ioc s t, (shigaBoxModeH T R u₀ h φ k r z) ^ 2 ∂nnvolume =
            ∫ r in Set.Ioc s t, ∑ k ∈ range K, (shigaLimPhi2 u₀ h φ r z k) ^ 2 ∂nnvolume := by
          rw [← integral_finsetSum (range K) fun k _ ↦
            show IntegrableOn (fun r ↦ (shigaBoxModeH T R u₀ h φ k r z) ^ 2)
                (Set.Ioc s t) nnvolume from
              (((continuous_pow 2).comp (continuous_shigaBoxSum_time hu₀_cont hu₀_tem T R
                zero_lt_one (integrable_env_mul_test hh_meas hh_bdd hφ.continuous hsupp k) z))
                |>.continuousOn.integrableOn_compact isCompact_Icc).mono_set
                Set.Ioc_subset_Icc_self]
          refine setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ Finset.sum_congr rfl fun k _ ↦
            by rw [shigaBoxModeH_of_mem_globalGood hu₀_cont hu₀_tem hh_meas hh_bdd hφ.continuous
              hsupp hφR ((NNReal.coe_le_coe.2 hr.2).trans htT) k hz]
        rw [hsum_eq]
        refine setIntegral_mono_on
          ((continuous_finsetSum (range K) fun k _ ↦
            (continuous_shigaLimPhi2_of_mem_globalGood hu₀_cont hu₀_nn hu₀_tem hh_meas
              hh_bdd hφ.continuous hsupp k hz).pow 2).continuousOn.integrableOn_compact
            isCompact_Icc |>.mono_set Set.Ioc_subset_Icc_self)
          (hint_q.mono_set fun _ hr ↦ ⟨lt_of_le_of_lt (zero_le : (0 : ℝ≥0) ≤ s) hr.1, hr.2⟩)
          measurableSet_Ioc fun r _ ↦ ?_
        exact (summable_sq_shigaLimPhi2_of_mem_globalGood hu₀_cont hu₀_tem hh_meas hh_summ
          hh_sum hφ.continuous hsupp r hz).sum_le_tsum (range K) fun _ _ ↦ sq_nonneg _
    linarith
  have heq_M_Br : ∫ z, gM z ∂(P : Measure ShigaPathSpace) =
      ∫ z, gBr z ∂(P : Measure ShigaPathSpace) := le_antisymm hle_high hle_low
  have hint_X : Integrable (fun z ↦ G (proj z) * ((shigaLimMart u₀ φ t z) ^ 2 -
      (cylindricalBracket (shigaLimPhi1 γ u₀ b φ) t z +
       cylindricalBracket (shigaLimPhi2 u₀ h φ) t z))) (P : Measure ShigaPathSpace) :=
    hXt_int.bdd_mul (G.continuous.comp hproj_cont).aestronglyMeasurable
      (.of_forall fun z ↦ G.norm_coe_le_norm (proj z))
  have hint_Y : Integrable (fun z ↦ G (proj z) * Y_box z) (P : Measure ShigaPathSpace) :=
    hY_int.bdd_mul (G.continuous.comp hproj_cont).aestronglyMeasurable
      (.of_forall fun z ↦ G.norm_coe_le_norm (proj z))
  have hgM_int : Integrable gM (P : Measure ShigaPathSpace) := by
    have hae : gM =ᵐ[(P : Measure ShigaPathSpace)]
        fun z ↦ G (proj z) * ((shigaLimMart u₀ φ t z) ^ 2 - (shigaLimMart u₀ φ s z) ^ 2) := by
      filter_upwards [hgood] with z hz
      dsimp only [gM]
      rw [shigaBoxMart_of_mem_globalGood hu₀_cont hu₀_tem hφ hsupp hφR htT hz,
        shigaBoxMart_of_mem_globalGood hu₀_cont hu₀_tem hφ hsupp hφR hsT hz]
    exact ((hMt_sq_int.sub hMs_sq_int).bdd_mul (G.continuous.comp hproj_cont).aestronglyMeasurable
      (.of_forall fun z ↦ G.norm_coe_le_norm (proj z))).congr hae.symm
  have hdiff_ae : (fun z ↦ G (proj z) * ((shigaLimMart u₀ φ t z) ^ 2 -
        (cylindricalBracket (shigaLimPhi1 γ u₀ b φ) t z +
         cylindricalBracket (shigaLimPhi2 u₀ h φ) t z)) - G (proj z) * Y_box z) =ᵐ[
        (P : Measure ShigaPathSpace)] fun z ↦ gM z - gBr z := by
    filter_upwards [hgood, hY_ae] with z hz hYz
    dsimp only [gM, gBr]
    rw [hYz, shigaBoxMart_of_mem_globalGood hu₀_cont hu₀_tem hφ hsupp hφR htT hz,
      shigaBoxMart_of_mem_globalGood hu₀_cont hu₀_tem hφ hsupp hφR hsT hz]
    have hunion : Set.Ioc (0 : ℝ≥0) t = Set.Ioc (0 : ℝ≥0) s ∪ Set.Ioc s t :=
      (Set.Ioc_union_Ioc_eq_Ioc (zero_le : (0 : ℝ≥0) ≤ s) hst).symm
    have hcont_q := continuous_shigaLimQuad_of_mem_globalGood hγ0 hu₀_cont hu₀_nn hu₀_tem
      hφ.continuous hsupp hz
    have hq_int1 : IntegrableOn
        (fun r : ℝ≥0 ↦ ∑' k : ℕ, (shigaLimPhi1 γ u₀ b φ r z k) ^ 2)
        (Set.Ioc (0 : ℝ≥0) t) nnvolume := by
      have heq : (fun r : ℝ≥0 ↦ ∑' k : ℕ, (shigaLimPhi1 γ u₀ b φ r z k) ^ 2) =
          fun r ↦ shigaLimQuad γ u₀ φ r z :=
        funext fun r ↦ tsum_sq_shigaLimPhi1_eq_shigaLimQuad hγ0 hu₀_cont hu₀_nn hu₀_tem b
          hφ.continuous hsupp r z
      rw [heq]
      exact (hcont_q.continuousOn.integrableOn_compact isCompact_Icc).mono_set
        Set.Ioc_subset_Icc_self
    have hq_int2 := integrableOn_tsum_sq_shigaLimPhi2_of_mem_globalGood hu₀_cont hu₀_nn
      hu₀_tem hh_meas hh_summ hh_sum hφ.continuous hsupp t hz
    have hs1 : cylindricalBracket (shigaLimPhi1 γ u₀ b φ) t z =
        cylindricalBracket (shigaLimPhi1 γ u₀ b φ) s z +
        ∫ r in Set.Ioc s t, ∑' k : ℕ, (shigaLimPhi1 γ u₀ b φ r z k) ^ 2 ∂nnvolume := by
      rw [cylindricalBracket_apply, cylindricalBracket_apply, hunion,
        setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
          (hq_int1.mono_set (Set.Ioc_subset_Ioc_right hst))
          (hq_int1.mono_set fun _ hr ↦ ⟨lt_of_le_of_lt (zero_le : (0 : ℝ≥0) ≤ s) hr.1, hr.2⟩)]
    have hs2 : cylindricalBracket (shigaLimPhi2 u₀ h φ) t z =
        cylindricalBracket (shigaLimPhi2 u₀ h φ) s z +
        ∫ r in Set.Ioc s t, ∑' k : ℕ, (shigaLimPhi2 u₀ h φ r z k) ^ 2 ∂nnvolume := by
      rw [cylindricalBracket_apply, cylindricalBracket_apply, hunion,
        setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
          (hq_int2.mono_set (Set.Ioc_subset_Ioc_right hst))
          (hq_int2.mono_set fun _ hr ↦ ⟨lt_of_le_of_lt (zero_le : (0 : ℝ≥0) ≤ s) hr.1, hr.2⟩)]
    rw [hs1, hs2]; ring
  have hsub_zero : ∫ z, G (proj z) * ((shigaLimMart u₀ φ t z) ^ 2 -
        (cylindricalBracket (shigaLimPhi1 γ u₀ b φ) t z +
         cylindricalBracket (shigaLimPhi2 u₀ h φ) t z)) ∂(P : Measure ShigaPathSpace) -
      ∫ z, G (proj z) * Y_box z ∂(P : Measure ShigaPathSpace) = 0 := by
    rw [← integral_sub hint_X hint_Y, integral_congr_ae hdiff_ae, integral_sub hgM_int]
    · linarith [heq_M_Br]
    · have hae : gBr =ᵐ[(P : Measure ShigaPathSpace)]
          fun z ↦ G (proj z) *
            ((cylindricalBracket (shigaLimPhi1 γ u₀ b φ) t z -
              cylindricalBracket (shigaLimPhi1 γ u₀ b φ) s z) +
             (cylindricalBracket (shigaLimPhi2 u₀ h φ) t z -
              cylindricalBracket (shigaLimPhi2 u₀ h φ) s z)) := by
        filter_upwards [hgood] with z hz
        dsimp only [gBr]
        have hunion : Set.Ioc (0 : ℝ≥0) t = Set.Ioc (0 : ℝ≥0) s ∪ Set.Ioc s t :=
          (Set.Ioc_union_Ioc_eq_Ioc (zero_le : (0 : ℝ≥0) ≤ s) hst).symm
        have hcont_q := continuous_shigaLimQuad_of_mem_globalGood hγ0 hu₀_cont hu₀_nn hu₀_tem
          hφ.continuous hsupp hz
        have hq_int1 : IntegrableOn
            (fun r : ℝ≥0 ↦ ∑' k : ℕ, (shigaLimPhi1 γ u₀ b φ r z k) ^ 2)
            (Set.Ioc (0 : ℝ≥0) t) nnvolume := by
          have heq : (fun r : ℝ≥0 ↦ ∑' k : ℕ, (shigaLimPhi1 γ u₀ b φ r z k) ^ 2) =
              fun r ↦ shigaLimQuad γ u₀ φ r z :=
            funext fun r ↦ tsum_sq_shigaLimPhi1_eq_shigaLimQuad hγ0 hu₀_cont hu₀_nn hu₀_tem b
              hφ.continuous hsupp r z
          rw [heq]
          exact (hcont_q.continuousOn.integrableOn_compact isCompact_Icc).mono_set
            Set.Ioc_subset_Icc_self
        have hq_int2 := integrableOn_tsum_sq_shigaLimPhi2_of_mem_globalGood hu₀_cont hu₀_nn
          hu₀_tem hh_meas hh_summ hh_sum hφ.continuous hsupp t hz
        have hs1 : cylindricalBracket (shigaLimPhi1 γ u₀ b φ) t z =
            cylindricalBracket (shigaLimPhi1 γ u₀ b φ) s z +
            ∫ r in Set.Ioc s t, ∑' k : ℕ, (shigaLimPhi1 γ u₀ b φ r z k) ^ 2 ∂nnvolume := by
          rw [cylindricalBracket_apply, cylindricalBracket_apply, hunion,
            setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
              (hq_int1.mono_set (Set.Ioc_subset_Ioc_right hst))
              (hq_int1.mono_set fun _ hr ↦
                ⟨lt_of_le_of_lt (zero_le : (0 : ℝ≥0) ≤ s) hr.1, hr.2⟩)]
        have hs2 : cylindricalBracket (shigaLimPhi2 u₀ h φ) t z =
            cylindricalBracket (shigaLimPhi2 u₀ h φ) s z +
            ∫ r in Set.Ioc s t, ∑' k : ℕ, (shigaLimPhi2 u₀ h φ r z k) ^ 2 ∂nnvolume := by
          rw [cylindricalBracket_apply, cylindricalBracket_apply, hunion,
            setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
              (hq_int2.mono_set (Set.Ioc_subset_Ioc_right hst))
              (hq_int2.mono_set fun _ hr ↦
                ⟨lt_of_le_of_lt (zero_le : (0 : ℝ≥0) ≤ s) hr.1, hr.2⟩)]
        rw [hs1, hs2]; ring
      exact (((hB1t_int.sub hB1s_int).add (hB2t_int.sub hB2s_int)).bdd_mul
        (G.continuous.comp hproj_cont).aestronglyMeasurable
        (.of_forall fun z ↦ G.norm_coe_le_norm (proj z))).congr hae.symm
  linarith

end LimitQuadraticVariation

end ProbabilityTheory.Shiga
