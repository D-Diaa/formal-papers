module

public import PaperLib.Probability.SingularSPDE.WholeLineSHE.TrotterGrid
import PaperLib.Probability.SingularSPDE.WholeLineSHE.DuhamelCutoff
import PaperLib.Probability.SingularSPDE.WholeLineSHE.WalshIntegral
import PaperLib.Probability.SingularSPDE.WholeLineSHE.WalshShift
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Independence.Integration

/-!
# Exponential Trotter Splitting for the Whole-Line Stochastic Heat Equation

This module establishes the discrete exponential Trotter splitting scheme for the whole-line
multiplicative stochastic heat equation (SHE):

$$U_{k+1}(\omega, x) = \int_{\mathbb{R}} G_\alpha(\Delta t, x - y) M_k(\omega, y)
U_k(\omega, y)\,dy,$$

where $M_k(\omega, y) = \exp((\lambda / h) W_{k,j}(\omega) - \sigma^2 / 2)$ on spatial cells
$I_j$ of width $h = \sqrt{\Delta t}$ covering $(-L_N, L_N]$ and $M_k = 1$ outside.

## Main declarations

* `exists_trotterSplitting`: constructs the strictly adapted, everywhere nonnegative discrete
  Trotter scheme with $N$-independent exponential-weight $L^2$ bound and exact discrete Walsh
  Duhamel decomposition with $O(\sigma^2)$ remainder.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace ProbabilityTheory

section TrotterScheme

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

private lemma trotter_ortho_sum_sq {μ : Measure Ω}
    {ℱ : Filtration ℝ mΩ} {T : ℝ} (hT : 0 < T)
    {W : (ℝ × ℝ → ℝ) → Ω → ℝ} {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ}
    (hJ : IsLineWalshIntegralFor μ ℱ T W J)
    (N m : ℕ)
    {Wcell : (k : ℕ) → Fin (2 * (N + 1)) → Ω → ℝ}
    (hWcell_m : ∀ k < m, ∀ j, Measurable[ℱ (trotterTime T N (k + 1))] (Wcell k j))
    (hWcell_ae : ∀ k < m, ∀ j, W (trotterKernel T N k j) =ᵐ[μ] Wcell k j)
    {φ : ℝ → ℝ} (hφm : Measurable φ)
    {v : ℝ}
    (hφ_zero : ∀ k < m, ∀ j, ∫ om, φ (Wcell k j om) ∂μ = 0)
    (hφ_sq : ∀ k < m, ∀ j, MemLp (fun om ↦ φ (Wcell k j om)) 2 μ ∧
      ∫ om, φ (Wcell k j om) ^ 2 ∂μ ≤ v)
    {A : (k : ℕ) → Fin (2 * (N + 1)) → Ω → ℝ}
    (hAm : ∀ k < m, ∀ j, Measurable[ℱ (trotterTime T N k)] (A k j))
    (hAlp : ∀ k < m, ∀ j, MemLp (A k j) 2 μ) :
    MemLp (fun om ↦ ∑ k ∈ Finset.range m, ∑ j : Fin (2 * (N + 1)),
      φ (Wcell k j om) * A k j om) 2 μ ∧
    ∫ om, (∑ k ∈ Finset.range m, ∑ j : Fin (2 * (N + 1)),
      φ (Wcell k j om) * A k j om) ^ 2 ∂μ ≤
      v * ∑ k ∈ Finset.range m, ∑ j : Fin (2 * (N + 1)), ∫ om, A k j om ^ 2 ∂μ := by
  let X : ℕ → Fin (2 * (N + 1)) → Ω → ℝ := fun k j om ↦ φ (Wcell k j om) * A k j om
  have hX_lp : ∀ k < m, ∀ j, MemLp (X k j) 2 μ ∧
      ∫ om, X k j om ^ 2 ∂μ ≤ v * ∫ om, A k j om ^ 2 ∂μ := fun k hk j ↦ by
    have hindW : IndepFun (W (trotterKernel T N k j)) (A k j) μ :=
      indepFun_of_indepFun_indicator (hAm k hk j)
        (hJ.indep_future (trotterTime T N k) (trotterTime_nonneg hT N k) (trotterKernel T N k j)
          (trotterKernel_memLp T N k j) fun z hz ↦
            trotterKernel_eq_zero_of_notMem_Ioc N k j fun hm ↦ not_lt.mpr hz hm.1)
    have hind : IndepFun (fun om ↦ φ (Wcell k j om)) (A k j) μ :=
      (hindW.congr (hWcell_ae k hk j) .rfl).comp hφm measurable_id
    have hsq_ind : IndepFun (fun om ↦ φ (Wcell k j om) ^ 2) (fun om ↦ A k j om ^ 2) μ :=
      hind.comp (continuous_pow 2).measurable (continuous_pow 2).measurable
    have hlp : MemLp (X k j) 2 μ := by
      refine (memLp_two_iff_integrable_sq (f := X k j)
        ((hφ_sq k hk j).1.aestronglyMeasurable.mul (hAlp k hk j).aestronglyMeasurable)).mpr ?_
      have heq : (fun om ↦ X k j om ^ 2) = fun om ↦ φ (Wcell k j om) ^ 2 * A k j om ^ 2 := by
        ext om; dsimp only [X]; ring
      rw [heq]
      exact hsq_ind.integrable_mul (hφ_sq k hk j).1.integrable_sq (hAlp k hk j).integrable_sq
    refine ⟨hlp, ?_⟩
    have heq : (fun om ↦ X k j om ^ 2) = fun om ↦ φ (Wcell k j om) ^ 2 * A k j om ^ 2 := by
      ext om; dsimp only [X]; ring
    rw [heq, hsq_ind.integral_fun_mul_eq_mul_integral
      (hφ_sq k hk j).1.integrable_sq.aestronglyMeasurable
      (hAlp k hk j).integrable_sq.aestronglyMeasurable]
    exact mul_le_mul_of_nonneg_right (hφ_sq k hk j).2 (integral_nonneg fun _ ↦ sq_nonneg _)
  have hsum_lp : MemLp (fun om ↦ ∑ k ∈ Finset.range m, ∑ j : Fin (2 * (N + 1)), X k j om) 2 μ :=
    memLp_finsetSum _ fun k hk ↦ memLp_finsetSum _ fun j _ ↦
      (hX_lp k (Finset.mem_range.mp hk) j).1
  have hortho_lt : ∀ k₁ k₂, k₁ < k₂ → k₂ < m → ∀ j₁ j₂,
      ∫ om, X k₁ j₁ om * X k₂ j₂ om ∂μ = 0 := fun k₁ k₂ hlt hk₂ j₁ j₂ ↦ by
    have hk₁ : k₁ < m := hlt.trans hk₂
    have hle : trotterTime T N (k₁ + 1) ≤ trotterTime T N k₂ := by
      rw [trotterTime_def, trotterTime_def]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hlt) (trotterDt_pos hT N).le
    have hpast_m : Measurable[ℱ (trotterTime T N k₂)] (fun om ↦ X k₁ j₁ om * A k₂ j₂ om) := by
      have hX1m : Measurable[ℱ (trotterTime T N (k₁ + 1))] (X k₁ j₁) :=
        (hφm.comp (hWcell_m k₁ hk₁ j₁)).mul
          ((hAm k₁ hk₁ j₁).mono (ℱ.mono (by rw [trotterTime_succ]; linarith [trotterDt_pos hT N]))
            le_rfl)
      exact (hX1m.mono (ℱ.mono hle) le_rfl).mul (hAm k₂ hk₂ j₂)
    have hindW : IndepFun (W (trotterKernel T N k₂ j₂)) (fun om ↦ X k₁ j₁ om * A k₂ j₂ om) μ :=
      indepFun_of_indepFun_indicator hpast_m
        (hJ.indep_future (trotterTime T N k₂) (trotterTime_nonneg hT N k₂)
          (trotterKernel T N k₂ j₂) (trotterKernel_memLp T N k₂ j₂) fun z hz ↦
            trotterKernel_eq_zero_of_notMem_Ioc N k₂ j₂ fun hm ↦ not_lt.mpr hz hm.1)
    have hind : IndepFun (fun om ↦ φ (Wcell k₂ j₂ om)) (fun om ↦ X k₁ j₁ om * A k₂ j₂ om) μ :=
      (hindW.congr (hWcell_ae k₂ hk₂ j₂) .rfl).comp hφm measurable_id
    have heq : (fun om ↦ X k₁ j₁ om * X k₂ j₂ om) =
        fun om ↦ φ (Wcell k₂ j₂ om) * (X k₁ j₁ om * A k₂ j₂ om) := by
      ext om; dsimp only [X]; ring
    rw [heq, hind.integral_fun_mul_eq_mul_integral
      (hφ_sq k₂ hk₂ j₂).1.aestronglyMeasurable
      ((hX_lp k₁ hk₁ j₁).1.aestronglyMeasurable.mul (hAlp k₂ hk₂ j₂).aestronglyMeasurable),
      hφ_zero k₂ hk₂ j₂, zero_mul]
  have hortho : ∀ k₁ < m, ∀ j₁, ∀ k₂ < m, ∀ j₂, (k₁, j₁) ≠ (k₂, j₂) →
      ∫ om, X k₁ j₁ om * X k₂ j₂ om ∂μ = 0 := by
    intro k₁ hk₁ j₁ k₂ hk₂ j₂ hne
    rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
    · exact hortho_lt k₁ k₂ hlt hk₂ j₁ j₂
    · have hne_j : j₁ ≠ j₂ := fun h ↦ hne (by rw [h])
      have hind_pair := indepFun_future_pair_past hJ (trotterTime_nonneg hT N k₁)
        (trotterKernel_memLp T N k₁ j₁) (trotterKernel_memLp T N k₁ j₂)
        (fun z hz ↦ trotterKernel_eq_zero_of_notMem_Ioc N k₁ j₁ fun hm ↦ not_lt.mpr hz hm.1)
        (fun z hz ↦ trotterKernel_eq_zero_of_notMem_Ioc N k₁ j₂ fun hm ↦ not_lt.mpr hz hm.1)
        ((hAm k₁ hk₁ j₁).mul (hAm k₁ hk₁ j₂))
      have hae_pair :
          (fun om ↦ (W (trotterKernel T N k₁ j₁) om, W (trotterKernel T N k₁ j₂) om)) =ᵐ[μ]
            fun om ↦ (Wcell k₁ j₁ om, Wcell k₁ j₂ om) := by
        filter_upwards [hWcell_ae k₁ hk₁ j₁, hWcell_ae k₁ hk₁ j₂] with om h1 h2
        exact Prod.ext h1 h2
      have hind_prod : IndepFun (fun om ↦ φ (Wcell k₁ j₁ om) * φ (Wcell k₁ j₂ om))
          (fun om ↦ A k₁ j₁ om * A k₁ j₂ om) μ :=
        (hind_pair.congr hae_pair .rfl).comp
          ((hφm.comp measurable_fst).mul (hφm.comp measurable_snd)) measurable_id
      have hind_j : IndepFun (fun om ↦ φ (Wcell k₁ j₁ om)) (fun om ↦ φ (Wcell k₁ j₂ om)) μ := by
        have hor := indepFun_ortho_whiteNoise hJ.whiteNoise (trotterKernel_memLp T N k₁ j₁)
          (trotterKernel_memLp T N k₁ j₂)
          (integral_eq_zero_of_ae (.of_forall fun z ↦
            trotterKernel_mul_eq_zero_of_ne hT N k₁ hne_j z))
        exact (hor.congr (hWcell_ae k₁ hk₁ j₁) (hWcell_ae k₁ hk₁ j₂)).comp hφm hφm
      have heq : (fun om ↦ X k₁ j₁ om * X k₁ j₂ om) =
          fun om ↦ (φ (Wcell k₁ j₁ om) * φ (Wcell k₁ j₂ om)) * (A k₁ j₁ om * A k₁ j₂ om) := by
        ext om; dsimp only [X]; ring
      rw [heq, hind_prod.integral_fun_mul_eq_mul_integral
        ((hφ_sq k₁ hk₁ j₁).1.aestronglyMeasurable.mul (hφ_sq k₁ hk₁ j₂).1.aestronglyMeasurable)
        ((hAlp k₁ hk₁ j₁).aestronglyMeasurable.mul (hAlp k₁ hk₁ j₂).aestronglyMeasurable),
        hind_j.integral_fun_mul_eq_mul_integral
          (hφ_sq k₁ hk₁ j₁).1.aestronglyMeasurable (hφ_sq k₁ hk₁ j₂).1.aestronglyMeasurable,
        hφ_zero k₁ hk₁ j₁, zero_mul, zero_mul]
    · have heq : (fun om ↦ X k₁ j₁ om * X k₂ j₂ om) = fun om ↦ X k₂ j₂ om * X k₁ j₁ om := by
        ext om; ring
      rw [heq]; exact hortho_lt k₂ k₁ hgt hk₁ j₂ j₁
  refine ⟨hsum_lp, ?_⟩
  let S : Finset (ℕ × Fin (2 * (N + 1))) := Finset.range m ×ˢ Finset.univ
  have hsum_eq : ∀ om, (∑ k ∈ Finset.range m, ∑ j : Fin (2 * (N + 1)), X k j om) ^ 2 =
      ∑ p ∈ S, ∑ q ∈ S, X p.1 p.2 om * X q.1 q.2 om := fun om ↦ by
    rw [sq, ← Finset.sum_product', Finset.sum_mul]
    simp_rw [Finset.mul_sum]; dsimp only [S]
  change ∫ om, (∑ k ∈ Finset.range m, ∑ j : Fin (2 * (N + 1)), X k j om) ^ 2 ∂μ ≤ _
  simp_rw [hsum_eq]
  have hmul_int : ∀ p ∈ S, ∀ q ∈ S,
      Integrable (fun om ↦ X p.1 p.2 om * X q.1 q.2 om) μ := fun p hp q hq ↦
    (hX_lp p.1 (Finset.mem_range.mp (Finset.mem_product.mp hp).1) p.2).1.integrable_mul
      (hX_lp q.1 (Finset.mem_range.mp (Finset.mem_product.mp hq).1) q.2).1
  rw [integral_finsetSum S fun p hp ↦ integrable_finsetSum S fun q hq ↦ hmul_int p hp q hq]
  have hdiag : ∀ p ∈ S, ∫ om, (∑ q ∈ S, X p.1 p.2 om * X q.1 q.2 om) ∂μ =
      ∫ om, X p.1 p.2 om ^ 2 ∂μ := fun p hp ↦ by
    rw [integral_finsetSum S fun q hq ↦ hmul_int p hp q hq]
    rw [Finset.sum_eq_single p]
    · simp only [sq]
    · intro q hq hne
      exact hortho p.1 (Finset.mem_range.mp (Finset.mem_product.mp hp).1) p.2
        q.1 (Finset.mem_range.mp (Finset.mem_product.mp hq).1) q.2 hne.symm
    · intro hnp; exact (hnp hp).elim
  rw [Finset.sum_congr rfl hdiag]
  calc ∑ p ∈ S, ∫ om, X p.1 p.2 om ^ 2 ∂μ
      ≤ ∑ p ∈ S, (v * ∫ om, A p.1 p.2 om ^ 2 ∂μ) :=
        Finset.sum_le_sum fun p hp ↦
          (hX_lp p.1 (Finset.mem_range.mp (Finset.mem_product.mp hp).1) p.2).2
    _ = v * ∑ p ∈ S, ∫ om, A p.1 p.2 om ^ 2 ∂μ := (Finset.mul_sum _ _ _).symm
    _ = v * ∑ k ∈ Finset.range m, ∑ j : Fin (2 * (N + 1)), ∫ om, A k j om ^ 2 ∂μ := by
        dsimp only [S]; rw [Finset.sum_product]

private lemma trotter_stage1_step {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℝ mΩ} {α r c : ℝ} (hα : 0 < α) (hr : 0 < r) (hc : 0 ≤ c)
    {t B σsq : ℝ} (hB : 0 ≤ B)
    {M : Ω × ℝ → ℝ} (hMm : Measurable M)
    (hM_ind : ∀ y : ℝ, ∀ Y : Ω → ℝ, Measurable[ℱ t] Y → IndepFun (fun om ↦ M (om, y)) Y μ)
    (hM_bd : ∀ y : ℝ, MemLp (fun om ↦ M (om, y)) 2 μ ∧
      ∫ om, M (om, y) ^ 2 ∂μ ≤ Real.exp σsq)
    {U : Ω × ℝ → ℝ}
    (hUm : @Measurable (Ω × ℝ) ℝ ((ℱ t).prod inferInstance) inferInstance U)
    (hU_bd : ∀ y : ℝ, MemLp (fun om ↦ U (om, y)) 2 μ ∧
      ∫ om, U (om, y) ^ 2 ∂μ ≤ B * Real.exp (c * |y|))
    (x : ℝ) :
    let Unext : Ω → ℝ := fun om ↦ ∫ y : ℝ, lineHeatKernel α r (x - y) * (M (om, y) * U (om, y))
    MemLp Unext 2 μ ∧
    ∫ om, Unext om ^ 2 ∂μ ≤
      (2 * Real.exp σsq * Real.exp (c ^ 2 * α * r / 2) * B) * Real.exp (c * |x|) ∧
    (∀ᵐ om ∂μ, Integrable (fun y : ℝ ↦ lineHeatKernel α r (x - y) * (M (om, y) * U (om, y)))) := by
  intro Unext
  have hUm' : Measurable U := hUm.mono (MeasurableSpace.prod_mono (ℱ.le _) le_rfl) le_rfl
  have hUnext_m : Measurable Unext :=
    measurable_integral_right
      (((measurable_lineHeatKernel α).comp
        (measurable_const.prodMk (measurable_const.sub measurable_snd))).mul (hMm.mul hUm'))
  have hU_m_y : ∀ y : ℝ, Measurable[ℱ t] (fun om ↦ U (om, y)) := fun y ↦ by
    have h1 := @measurable_id Ω (ℱ t)
    have h2 := @measurable_const ℝ Ω inferInstance (ℱ t) y
    exact hUm.comp (h1.prodMk h2)
  have hMU_sq : ∀ y : ℝ,
      ∫⁻ om, ENNReal.ofReal (M (om, y) ^ 2 * U (om, y) ^ 2) ∂μ ≤
        ENNReal.ofReal (Real.exp σsq * B * Real.exp (c * |y|)) := fun y ↦ by
    have hind : IndepFun (fun om ↦ M (om, y) ^ 2) (fun om ↦ U (om, y) ^ 2) μ :=
      (hM_ind y _ (hU_m_y y)).comp (continuous_pow 2).measurable (continuous_pow 2).measurable
    have hint : Integrable (fun om ↦ M (om, y) ^ 2 * U (om, y) ^ 2) μ :=
      hind.integrable_mul (hM_bd y).1.integrable_sq (hU_bd y).1.integrable_sq
    rw [← ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ ↦ by positivity),
      hind.integral_fun_mul_eq_mul_integral
        (hM_bd y).1.integrable_sq.aestronglyMeasurable
        (hU_bd y).1.integrable_sq.aestronglyMeasurable]
    refine ENNReal.ofReal_le_ofReal ?_
    calc (∫ om, M (om, y) ^ 2 ∂μ) * ∫ om, U (om, y) ^ 2 ∂μ
        ≤ Real.exp σsq * (B * Real.exp (c * |y|)) :=
          mul_le_mul (hM_bd y).2 (hU_bd y).2 (integral_nonneg fun _ ↦ sq_nonneg _) (by positivity)
      _ = _ := by ring
  let Bnext : ℝ := 2 * Real.exp σsq * Real.exp (c ^ 2 * α * r / 2) * B
  have hF_meas : Measurable (fun p : Ω × ℝ ↦
      lineHeatKernel α r (x - p.2) * (M (p.1, p.2) * U (p.1, p.2)) ^ 2) :=
    ((measurable_lineHeatKernel α).comp
      (measurable_const.prodMk (measurable_const.sub measurable_snd))).mul
      ((hMm.mul hUm').pow_const 2)
  have hdouble_lint : ∫⁻ om, (∫⁻ y : ℝ, ENNReal.ofReal
      (lineHeatKernel α r (x - y) * (M (om, y) * U (om, y)) ^ 2)) ∂μ ≤
      ENNReal.ofReal (Bnext * Real.exp (c * |x|)) := by
    have hsw : AEMeasurable (Function.uncurry fun (om : Ω) (y : ℝ) ↦
        ENNReal.ofReal (lineHeatKernel α r (x - y) *
          (M (om, y) * U (om, y)) ^ 2)) (μ.prod volume) :=
      hF_meas.ennreal_ofReal.aemeasurable
    rw [lintegral_lintegral_swap hsw]
    have hinner : ∀ y : ℝ, ∫⁻ om, ENNReal.ofReal
        (lineHeatKernel α r (x - y) * (M (om, y) * U (om, y)) ^ 2) ∂μ ≤
        ENNReal.ofReal (Real.exp σsq * B *
          (lineHeatKernel α r (x - y) * Real.exp (c * |y|))) := fun y ↦ by
      have heq : (fun om ↦ ENNReal.ofReal (lineHeatKernel α r (x - y) *
          (M (om, y) * U (om, y)) ^ 2)) = fun om ↦
          ENNReal.ofReal (lineHeatKernel α r (x - y)) *
            ENNReal.ofReal (M (om, y) ^ 2 * U (om, y) ^ 2) := by
        ext om; rw [mul_pow, ENNReal.ofReal_mul (lineHeatKernel_nonneg _ _ _)]
      have hm_y : Measurable (fun om ↦ M (om, y) ^ 2 * U (om, y) ^ 2) :=
        ((hMm.comp (measurable_id.prodMk measurable_const)).pow_const 2).mul
          ((hUm'.comp (measurable_id.prodMk measurable_const)).pow_const 2)
      rw [heq, lintegral_const_mul _ hm_y.ennreal_ofReal]
      calc ENNReal.ofReal (lineHeatKernel α r (x - y)) *
            ∫⁻ om, ENNReal.ofReal (M (om, y) ^ 2 * U (om, y) ^ 2) ∂μ
          ≤ ENNReal.ofReal (lineHeatKernel α r (x - y)) *
              ENNReal.ofReal (Real.exp σsq * B * Real.exp (c * |y|)) :=
            mul_le_mul_of_nonneg_left (hMU_sq y) zero_le
        _ = ENNReal.ofReal (Real.exp σsq * B *
              (lineHeatKernel α r (x - y) * Real.exp (c * |y|))) := by
            rw [← ENNReal.ofReal_mul (lineHeatKernel_nonneg _ _ _)]; congr 1; ring
    calc ∫⁻ y : ℝ, ∫⁻ om, ENNReal.ofReal (lineHeatKernel α r (x - y) *
            (M (om, y) * U (om, y)) ^ 2) ∂μ
        ≤ ∫⁻ y : ℝ, ENNReal.ofReal (Real.exp σsq * B *
            (lineHeatKernel α r (x - y) * Real.exp (c * |y|))) :=
          lintegral_mono hinner
      _ = ENNReal.ofReal (Real.exp σsq * B *
            ∫ y : ℝ, lineHeatKernel α r (x - y) * Real.exp (c * |y|)) := by
          rw [← integral_const_mul, ← ofReal_integral_eq_lintegral_ofReal
            ((integrable_lineHeatKernel_mul_exp_abs hα hr c x).const_mul _)
            (.of_forall fun _ ↦ mul_nonneg (by positivity)
              (mul_nonneg (lineHeatKernel_nonneg _ _ _) (by positivity)))]
      _ ≤ ENNReal.ofReal (Bnext * Real.exp (c * |x|)) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hker := integral_lineHeatKernel_mul_exp_abs_le hα hr hc x
          dsimp only [Bnext]
          have := mul_le_mul_of_nonneg_left hker (by positivity : 0 ≤ Real.exp σsq * B)
          linarith
  have hae_fin : ∀ᵐ om ∂μ, ∫⁻ y : ℝ, ENNReal.ofReal
      (lineHeatKernel α r (x - y) * (M (om, y) * U (om, y)) ^ 2) < ∞ :=
    ae_lt_top (Measurable.lintegral_prod_right' hF_meas.ennreal_ofReal)
      (hdouble_lint.trans_lt ENNReal.ofReal_lt_top).ne
  have hae_int : ∀ᵐ om ∂μ,
      Integrable (fun y : ℝ ↦ lineHeatKernel α r (x - y) * (M (om, y) * U (om, y))) := by
    filter_upwards [hae_fin] with om hfin
    have hsq_int : Integrable (fun y : ℝ ↦ lineHeatKernel α r (x - y) *
        (M (om, y) * U (om, y)) ^ 2) := by
      refine ⟨(hF_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal (.of_forall fun _ ↦
        mul_nonneg (lineHeatKernel_nonneg _ _ _) (sq_nonneg _))]
      exact hfin
    exact (sq_integral_lineHeatKernel_mul_le hα hr x
      ((hMm.mul hUm').comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable hsq_int).1
  have hUnext_lint : ∫⁻ om, ENNReal.ofReal (Unext om ^ 2) ∂μ ≤
      ENNReal.ofReal (Bnext * Real.exp (c * |x|)) := by
    refine (lintegral_mono_ae (hae_fin.mono fun om hfin ↦ ?_)).trans hdouble_lint
    have hsq_int : Integrable (fun y : ℝ ↦ lineHeatKernel α r (x - y) *
        (M (om, y) * U (om, y)) ^ 2) := by
      refine ⟨(hF_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal (.of_forall fun _ ↦
        mul_nonneg (lineHeatKernel_nonneg _ _ _) (sq_nonneg _))]
      exact hfin
    have hcs := (sq_integral_lineHeatKernel_mul_le hα hr x
      ((hMm.mul hUm').comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable hsq_int).2
    rw [← ofReal_integral_eq_lintegral_ofReal hsq_int (.of_forall fun _ ↦
      mul_nonneg (lineHeatKernel_nonneg _ _ _) (sq_nonneg _))]
    exact ENNReal.ofReal_le_ofReal hcs
  have hlp : MemLp Unext 2 μ := by
    refine (memLp_two_iff_integrable_sq (f := Unext) hUnext_m.aestronglyMeasurable).mpr ?_
    refine ⟨(hUnext_m.pow_const 2).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (.of_forall fun _ ↦ sq_nonneg _)]
    exact hUnext_lint.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hlp, ?_, hae_int⟩
  have hof := ofReal_integral_eq_lintegral_ofReal hlp.integrable_sq (.of_forall fun _ ↦ sq_nonneg _)
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp (hof.symm ▸ hUnext_lint)

private lemma trotter_fubini_propagator {μ : Measure Ω} [IsProbabilityMeasure μ]
    {α r₁ r₂ B c : ℝ} (hα : 0 < α) (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hB : 0 ≤ B) (hc : 0 ≤ c)
    {F : Ω × ℝ → ℝ} (hFm : Measurable F)
    (hF_bd : ∀ y : ℝ, MemLp (fun om ↦ F (om, y)) 2 μ ∧
      ∫ om, F (om, y) ^ 2 ∂μ ≤ B * Real.exp (c * |y|))
    (S : Set ℝ) (x : ℝ) :
    ∀ᵐ om ∂μ,
      Integrable (fun z : ℝ ↦ lineHeatKernel α r₁ (x - z) *
        (∫ y in S, lineHeatKernel α r₂ (z - y) * F (om, y))) ∧
      (∫ z : ℝ, lineHeatKernel α r₁ (x - z) *
          (∫ y in S, lineHeatKernel α r₂ (z - y) * F (om, y))) =
        ∫ y in S, lineHeatKernel α (r₁ + r₂) (x - y) * F (om, y) := by
  have hF_L1 : ∀ y : ℝ, ∫ om, |F (om, y)| ∂μ ≤ √B * Real.exp (c / 2 * |y|) := fun y ↦ by
    have h1 := (integral_abs_le_sqrt_integral_sq (hF_bd y).1).trans (Real.sqrt_le_sqrt (hF_bd y).2)
    rwa [Real.sqrt_mul hB, Real.sqrt_eq_rpow (Real.exp _), ← Real.exp_mul,
      show c * |y| * (1 / 2 : ℝ) = c / 2 * |y| by ring] at h1
  let K : ℝ × ℝ → ℝ := fun p ↦ lineHeatKernel α r₁ (x - p.1) * lineHeatKernel α r₂ (p.1 - p.2)
  have hKm : Measurable K :=
    ((measurable_lineHeatKernel α).comp
      (measurable_const.prodMk (measurable_const.sub measurable_fst))).mul
      ((measurable_lineHeatKernel α).comp
        (measurable_const.prodMk (measurable_fst.sub measurable_snd)))
  have hjoint_m : Measurable (fun q : Ω × (ℝ × ℝ) ↦ K q.2 * F (q.1, q.2.2)) :=
    (hKm.comp measurable_snd).mul
      (hFm.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))
  let ρ : Measure (ℝ × ℝ) := (volume : Measure ℝ).prod (volume.restrict S)
  have hlint : ∫⁻ om, ∫⁻ p, ENNReal.ofReal |K p * F (om, p.2)| ∂ρ ∂μ ≤
      ENNReal.ofReal (2 * Real.exp ((c / 2) ^ 2 * α * (r₁ + r₂) / 2) * √B *
        Real.exp (c / 2 * |x|)) := by
    have hsw : AEMeasurable (Function.uncurry fun (om : Ω) (p : ℝ × ℝ) ↦
        ENNReal.ofReal |K p * F (om, p.2)|) (μ.prod ρ) :=
      (continuous_abs.measurable.comp hjoint_m).ennreal_ofReal.aemeasurable
    rw [lintegral_lintegral_swap hsw]
    have hinner : ∀ p : ℝ × ℝ, ∫⁻ om, ENNReal.ofReal |K p * F (om, p.2)| ∂μ ≤
        ENNReal.ofReal (K p * (√B * Real.exp (c / 2 * |p.2|))) := fun p ↦ by
      have hKnn : 0 ≤ K p := mul_nonneg (lineHeatKernel_nonneg _ _ _) (lineHeatKernel_nonneg _ _ _)
      have hi := ((hF_bd p.2).1.integrable one_le_two).abs.const_mul (K p)
      have heq : (fun om ↦ ENNReal.ofReal |K p * F (om, p.2)|) =
          fun om ↦ ENNReal.ofReal (K p * |F (om, p.2)|) := by
        ext om; rw [abs_mul, abs_of_nonneg hKnn]
      rw [heq, ← ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun _ ↦ by positivity),
        integral_const_mul]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hF_L1 p.2) hKnn)
    calc ∫⁻ p, ∫⁻ om, ENNReal.ofReal |K p * F (om, p.2)| ∂μ ∂ρ
        ≤ ∫⁻ p, ENNReal.ofReal (K p * (√B * Real.exp (c / 2 * |p.2|))) ∂ρ :=
          lintegral_mono hinner
      _ = ∫⁻ y in S, ∫⁻ z : ℝ, ENNReal.ofReal (K (z, y) * (√B * Real.exp (c / 2 * |y|))) := by
          dsimp only [ρ]
          have hmK : AEMeasurable (fun p : ℝ × ℝ ↦
              ENNReal.ofReal (K p * (√B * Real.exp (c / 2 * |p.2|))))
              ((volume : Measure ℝ).prod (volume.restrict S)) :=
            (hKm.mul (measurable_const.mul (Real.continuous_exp.measurable.comp
              (measurable_const.mul (continuous_abs.measurable.comp
                measurable_snd))))).ennreal_ofReal.aemeasurable
          exact lintegral_prod_symm _ hmK
      _ = ∫⁻ y in S, ENNReal.ofReal (lineHeatKernel α (r₁ + r₂) (x - y) *
            (√B * Real.exp (c / 2 * |y|))) := by
          refine lintegral_congr fun y ↦ ?_
          have hconv : ∫ z : ℝ, lineHeatKernel α r₁ (x - z) * lineHeatKernel α r₂ (z - y) =
              lineHeatKernel α (r₁ + r₂) (x - y) := by
            have h1 := lineHeatKernel_convolution hα hr₁ hr₂ (x - y)
            have h2 := integral_sub_right_eq_self (μ := volume)
              (fun z ↦ lineHeatKernel α r₁ ((x - y) - z) * lineHeatKernel α r₂ z) y
            rw [← h2] at h1
            refine (integral_congr_ae (.of_forall fun z ↦ ?_)).trans h1
            rw [show x - y - (z - y) = x - z by ring]
          have hint_z : Integrable (fun z : ℝ ↦ lineHeatKernel α r₁ (x - z) *
              lineHeatKernel α r₂ (z - y)) := by
            have hbd : ∀ z, ‖lineHeatKernel α r₁ (x - z) * lineHeatKernel α r₂ (z - y)‖ ≤
                ((2 * Real.pi * α * r₂) ^ (-(1 / 2 : ℝ))) * lineHeatKernel α r₁ (x - z) := by
              intro z
              rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (lineHeatKernel_nonneg _ _ _)
                (lineHeatKernel_nonneg _ _ _)), mul_comm]
              exact mul_le_mul_of_nonneg_right (lineHeatKernel_le hα hr₂ _)
                (lineHeatKernel_nonneg _ _ _)
            exact ((integrable_lineHeatKernel_sub_left hα hr₁ x).const_mul _).mono'
              (hKm.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
              (.of_forall hbd)
          rw [← ofReal_integral_eq_lintegral_ofReal (hint_z.mul_const _)
            (.of_forall fun z ↦ mul_nonneg (mul_nonneg (lineHeatKernel_nonneg _ _ _)
              (lineHeatKernel_nonneg _ _ _)) (by positivity)), integral_mul_const, hconv]
      _ ≤ ∫⁻ y : ℝ, ENNReal.ofReal (lineHeatKernel α (r₁ + r₂) (x - y) *
            (√B * Real.exp (c / 2 * |y|))) := setLIntegral_le_lintegral S _
      _ = ENNReal.ofReal (√B * ∫ y : ℝ, lineHeatKernel α (r₁ + r₂) (x - y) *
            Real.exp (c / 2 * |y|)) := by
          have hcongr : (∫⁻ y : ℝ, ENNReal.ofReal (lineHeatKernel α (r₁ + r₂) (x - y) *
              (√B * Real.exp (c / 2 * |y|)))) =
              ∫⁻ y : ℝ, ENNReal.ofReal
                (√B * (lineHeatKernel α (r₁ + r₂) (x - y) * Real.exp (c / 2 * |y|))) :=
            lintegral_congr fun y ↦ by congr 1; ring
          rw [hcongr, ← integral_const_mul, ← ofReal_integral_eq_lintegral_ofReal
            ((integrable_lineHeatKernel_mul_exp_abs hα (add_pos hr₁ hr₂) (c / 2) x).const_mul _)
            (.of_forall fun _ ↦ mul_nonneg (Real.sqrt_nonneg B)
              (mul_nonneg (lineHeatKernel_nonneg _ _ _) (Real.exp_pos _).le))]
      _ ≤ ENNReal.ofReal (2 * Real.exp ((c / 2) ^ 2 * α * (r₁ + r₂) / 2) * √B *
            Real.exp (c / 2 * |x|)) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hker := integral_lineHeatKernel_mul_exp_abs_le hα (add_pos hr₁ hr₂)
            (by positivity : 0 ≤ c / 2) x
          calc √B * ∫ y : ℝ, lineHeatKernel α (r₁ + r₂) (x - y) * Real.exp (c / 2 * |y|)
              ≤ √B * (2 * Real.exp ((c / 2) ^ 2 * α * (r₁ + r₂) / 2) *
                  Real.exp (c / 2 * |x|)) := mul_le_mul_of_nonneg_left hker (Real.sqrt_nonneg B)
            _ = _ := by ring
  have hae_fin : ∀ᵐ om ∂μ, ∫⁻ p, ENNReal.ofReal |K p * F (om, p.2)| ∂ρ < ∞ :=
    ae_lt_top
      (Measurable.lintegral_prod_right' (continuous_abs.measurable.comp hjoint_m).ennreal_ofReal)
      (hlint.trans_lt ENNReal.ofReal_lt_top).ne
  filter_upwards [hae_fin] with om hfin
  have hint_p : Integrable (fun p : ℝ × ℝ ↦ K p * F (om, p.2)) ρ := by
    refine ⟨(hjoint_m.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable, ?_⟩
    change ∫⁻ p, ‖K p * F (om, p.2)‖ₑ ∂ρ < ∞
    simpa only [Real.eNorm_eq_ofReal_abs] using hfin
  have hfn : (fun z : ℝ ↦ lineHeatKernel α r₁ (x - z) *
      (∫ y in S, lineHeatKernel α r₂ (z - y) * F (om, y))) =
      fun z : ℝ ↦ ∫ y in S, K (z, y) * F (om, y) := by
    ext z; rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun y ↦ ?_); dsimp only [K]; ring
  refine ⟨hfn.symm ▸ hint_p.integral_prod_left, ?_⟩
  rw [hfn, integral_integral_swap hint_p]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  have hconv : ∫ z : ℝ, lineHeatKernel α r₁ (x - z) * lineHeatKernel α r₂ (z - y) =
      lineHeatKernel α (r₁ + r₂) (x - y) := by
    have h1' := lineHeatKernel_convolution hα hr₁ hr₂ (x - y)
    have h2' := integral_sub_right_eq_self (μ := volume)
      (fun z ↦ lineHeatKernel α r₁ ((x - y) - z) * lineHeatKernel α r₂ z) y
    rw [← h2'] at h1'
    refine (integral_congr_ae (.of_forall fun z ↦ ?_)).trans h1'
    rw [show x - y - (z - y) = x - z by ring]
  dsimp only [K]; rw [integral_mul_const, hconv]

private lemma trotter_cell_int_memLp {μ : Measure Ω} [IsProbabilityMeasure μ]
    {α r B c : ℝ} (hα : 0 < α) (hr : 0 < r)
    {a b : ℝ} (hab : a < b) {U : Ω × ℝ → ℝ} (hUm : Measurable U)
    (hU_bd : ∀ y : ℝ, MemLp (fun om ↦ U (om, y)) 2 μ ∧
      ∫ om, U (om, y) ^ 2 ∂μ ≤ B * Real.exp (c * |y|)) (x : ℝ) :
    MemLp (fun om ↦ ∫ y in Ioc a b, lineHeatKernel α r (x - y) * U (om, y)) 2 μ ∧
    ∫ om, (∫ y in Ioc a b, lineHeatKernel α r (x - y) * U (om, y)) ^ 2 ∂μ ≤
      (b - a) * ∫ y in Ioc a b, lineHeatKernel α r (x - y) ^ 2 * ∫ om, U (om, y) ^ 2 ∂μ := by
  have hlen : 0 < b - a := sub_pos.mpr hab
  have hK_meas : Measurable (fun p : Ω × ℝ ↦ lineHeatKernel α r (x - p.2) * U (p.1, p.2)) :=
    ((measurable_lineHeatKernel α).comp
      (measurable_const.prodMk (measurable_const.sub measurable_snd))).mul hUm
  have hA_meas : Measurable (fun om ↦ ∫ y in Ioc a b, lineHeatKernel α r (x - y) * U (om, y)) :=
    measurable_integral_right (ν := volume.restrict (Ioc a b)) hK_meas
  have hIy_int : IntegrableOn (fun y : ℝ ↦ lineHeatKernel α r (x - y) ^ 2 *
      ∫ om, U (om, y) ^ 2 ∂μ) (Ioc a b) volume := by
    refine ((integrable_lineHeatKernel_sq_mul_exp_abs hα hr c x).const_mul B).integrableOn.mono'
      ((((measurable_lineHeatKernel α).comp
        (measurable_const.prodMk (measurable_const.sub measurable_id))).pow_const 2).mul
        (measurable_integral_right (ν := μ) (f := fun p : ℝ × Ω ↦ U (p.2, p.1) ^ 2)
          ((hUm.comp measurable_swap).pow_const 2))).aestronglyMeasurable
      (.of_forall fun y ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _)
      (integral_nonneg fun _ ↦ sq_nonneg _))]
    calc lineHeatKernel α r (x - y) ^ 2 * ∫ om, U (om, y) ^ 2 ∂μ
        ≤ lineHeatKernel α r (x - y) ^ 2 * (B * Real.exp (c * |y|)) :=
          mul_le_mul_of_nonneg_left (hU_bd y).2 (sq_nonneg _)
      _ = B * (lineHeatKernel α r (x - y) ^ 2 * Real.exp (c * |y|)) := by ring
  have hdouble : ∫⁻ om, (∫⁻ y in Ioc a b, ENNReal.ofReal
      ((lineHeatKernel α r (x - y) * U (om, y)) ^ 2)) ∂μ =
      ENNReal.ofReal (∫ y in Ioc a b, lineHeatKernel α r (x - y) ^ 2 *
        ∫ om, U (om, y) ^ 2 ∂μ) := by
    have hsw : AEMeasurable (Function.uncurry fun (om : Ω) (y : ℝ) ↦
        ENNReal.ofReal ((lineHeatKernel α r (x - y) * U (om, y)) ^ 2))
        (μ.prod (volume.restrict (Ioc a b))) := (hK_meas.pow_const 2).ennreal_ofReal.aemeasurable
    rw [lintegral_lintegral_swap hsw]
    have hinner : ∀ y : ℝ, ∫⁻ om, ENNReal.ofReal ((lineHeatKernel α r (x - y) * U (om, y)) ^ 2) ∂μ =
        ENNReal.ofReal (lineHeatKernel α r (x - y) ^ 2 * ∫ om, U (om, y) ^ 2 ∂μ) := fun y ↦ by
      have hcongr : (∫⁻ om, ENNReal.ofReal ((lineHeatKernel α r (x - y) * U (om, y)) ^ 2) ∂μ) =
          ∫⁻ om, ENNReal.ofReal (lineHeatKernel α r (x - y) ^ 2 * U (om, y) ^ 2) ∂μ :=
        lintegral_congr fun om ↦ by congr 1; ring
      rw [hcongr, ← integral_const_mul, ← ofReal_integral_eq_lintegral_ofReal
        ((hU_bd y).1.integrable_sq.const_mul _) (.of_forall fun _ ↦ by positivity)]
    simp_rw [hinner]
    exact (ofReal_integral_eq_lintegral_ofReal hIy_int
      (.of_forall fun _ ↦ mul_nonneg (sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _))).symm
  have hae_fin : ∀ᵐ om ∂μ, ∫⁻ y in Ioc a b,
      ENNReal.ofReal ((lineHeatKernel α r (x - y) * U (om, y)) ^ 2) < ∞ :=
    ae_lt_top (Measurable.lintegral_prod_right' (hK_meas.pow_const 2).ennreal_ofReal)
      (by rw [hdouble]; exact ENNReal.ofReal_ne_top)
  have hlint : ∫⁻ om, ENNReal.ofReal
      ((∫ y in Ioc a b, lineHeatKernel α r (x - y) * U (om, y)) ^ 2) ∂μ ≤
      ENNReal.ofReal ((b - a) * ∫ y in Ioc a b,
        lineHeatKernel α r (x - y) ^ 2 * ∫ om, U (om, y) ^ 2 ∂μ) := by
    have hpt : ∀ᵐ om ∂μ, ENNReal.ofReal
        ((∫ y in Ioc a b, lineHeatKernel α r (x - y) * U (om, y)) ^ 2) ≤
        ENNReal.ofReal (b - a) * ∫⁻ y in Ioc a b,
          ENNReal.ofReal ((lineHeatKernel α r (x - y) * U (om, y)) ^ 2) := by
      filter_upwards [hae_fin] with om hfin
      have hsq_int : IntegrableOn (fun y ↦ (lineHeatKernel α r (x - y) * U (om, y)) ^ 2)
          (Ioc a b) volume := by
        refine ⟨((hK_meas.pow_const 2).comp
          (measurable_const.prodMk measurable_id)).aestronglyMeasurable, ?_⟩
        rw [hasFiniteIntegral_iff_ofReal (.of_forall fun _ ↦ sq_nonneg _)]
        exact hfin
      have hcs := (sq_setIntegral_Ioc_le hab
        (f := fun y ↦ lineHeatKernel α r (x - y) * U (om, y))
        (hK_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable hsq_int).2
      refine (ENNReal.ofReal_le_ofReal hcs).trans (le_of_eq ?_)
      rw [ENNReal.ofReal_mul hlen.le,
        ofReal_integral_eq_lintegral_ofReal hsq_int (.of_forall fun _ ↦ sq_nonneg _)]
    calc _ ≤ ∫⁻ om, (ENNReal.ofReal (b - a) * ∫⁻ y in Ioc a b,
              ENNReal.ofReal ((lineHeatKernel α r (x - y) * U (om, y)) ^ 2)) ∂μ :=
            lintegral_mono_ae hpt
      _ = ENNReal.ofReal (b - a) * ∫⁻ om, (∫⁻ y in Ioc a b,
              ENNReal.ofReal ((lineHeatKernel α r (x - y) * U (om, y)) ^ 2)) ∂μ :=
            lintegral_const_mul _ (Measurable.lintegral_prod_right'
              (hK_meas.pow_const 2).ennreal_ofReal)
      _ = ENNReal.ofReal ((b - a) * ∫ y in Ioc a b,
              lineHeatKernel α r (x - y) ^ 2 * ∫ om, U (om, y) ^ 2 ∂μ) := by
            rw [hdouble, ENNReal.ofReal_mul hlen.le]
  have hlp : MemLp (fun om ↦ ∫ y in Ioc a b, lineHeatKernel α r (x - y) * U (om, y)) 2 μ := by
    refine (memLp_two_iff_integrable_sq
      (f := fun om ↦ ∫ y in Ioc a b, lineHeatKernel α r (x - y) * U (om, y))
      hA_meas.aestronglyMeasurable).mpr ?_
    refine ⟨(hA_meas.pow_const 2).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (.of_forall fun _ ↦ sq_nonneg _)]
    exact hlint.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hlp, ?_⟩
  have hof := ofReal_integral_eq_lintegral_ofReal hlp.integrable_sq (.of_forall fun _ ↦ sq_nonneg _)
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hlen.le (setIntegral_nonneg measurableSet_Ioc
    fun _ _ ↦ mul_nonneg (sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _)))).mp
    (hof.symm ▸ hlint)

private lemma trotter_sum_cells_le_integral {α r B c : ℝ} (hα : 0 < α) (hr : 0 < r)
    {T : ℝ} (hT : 0 < T) (N : ℕ) (x : ℝ)
    {g : ℝ → ℝ} (hgm : Measurable g) (hg_nn : ∀ y, 0 ≤ g y)
    (hg_bd : ∀ y, g y ≤ B * Real.exp (c * |y|)) :
    ∑ j : Fin (2 * (N + 1)), ∫ y in trotterCell T N j, lineHeatKernel α r (x - y) ^ 2 * g y ≤
      ∫ y : ℝ, lineHeatKernel α r (x - y) ^ 2 * g y := by
  have hint : Integrable (fun y : ℝ ↦ lineHeatKernel α r (x - y) ^ 2 * g y) := by
    refine ((integrable_lineHeatKernel_sq_mul_exp_abs hα hr c x).const_mul B).mono'
      ((((measurable_lineHeatKernel α).comp
        (measurable_const.prodMk (measurable_const.sub measurable_id))).pow_const 2).mul
        hgm).aestronglyMeasurable (.of_forall fun y ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (hg_nn y))]
    calc lineHeatKernel α r (x - y) ^ 2 * g y
        ≤ lineHeatKernel α r (x - y) ^ 2 * (B * Real.exp (c * |y|)) :=
          mul_le_mul_of_nonneg_left (hg_bd y) (sq_nonneg _)
      _ = B * (lineHeatKernel α r (x - y) ^ 2 * Real.exp (c * |y|)) := by ring
  rw [← integral_biUnion_finset (s := fun j ↦ trotterCell T N j) Finset.univ
    (fun j _ ↦ (measurableSet_Ioc : MeasurableSet (trotterCell T N j)))
    (fun j₁ _ j₂ _ hne ↦ trotterCell_pairwiseDisjoint hT N hne)
    (fun j _ ↦ hint.integrableOn)]
  exact setIntegral_le_integral hint (.of_forall fun y ↦ mul_nonneg (sq_nonneg _) (hg_nn y))

private lemma trotter_duhamel_unroll {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℝ mΩ} {α T C₀ c : ℝ} (hα : 0 < α) (hT : 0 < T) (hC₀ : 0 ≤ C₀) (hc : 0 ≤ c)
    (N : ℕ) {B : ℕ → ℝ} (hB_nn : ∀ k, 0 ≤ B k)
    {Ecell : ℕ → Fin (2 * (N + 1)) → Ω → ℝ}
    (hE_m : ∀ k j, Measurable (Ecell k j))
    {M U : ℕ → Ω × ℝ → ℝ}
    (hM_eq : ∀ k p, M k p =
      1 + ∑ j : Fin (2 * (N + 1)), (trotterCell T N j).indicator (fun _ ↦ Ecell k j p.1 - 1) p.2)
    (hU_succ : ∀ k p, U (k + 1) p =
      ∫ y : ℝ, lineHeatKernel α (trotterDt T N) (p.2 - y) * (M k (p.1, y) * U k (p.1, y)))
    (hU_meas : ∀ k, @Measurable (Ω × ℝ) ℝ
      ((ℱ (trotterTime T N k)).prod inferInstance) inferInstance (U k))
    (hU0_bd : ∀ y : ℝ, MemLp (fun om ↦ U 0 (om, y)) 2 μ ∧
      ∫ om, U 0 (om, y) ^ 2 ∂μ ≤ C₀ * Real.exp (c * |y|))
    (hStage1 : ∀ k (x : ℝ), MemLp (fun om ↦ U k (om, x)) 2 μ ∧
      ∫ om, U k (om, x) ^ 2 ∂μ ≤ B k * Real.exp (c * |x|)) :
    ∀ m (x : ℝ), 1 ≤ m →
      (fun om ↦ U m (om, x)) =ᵐ[μ] fun om ↦
        lineHeatPropagator α (trotterTime T N m) (fun y ↦ U 0 (om, y)) x +
        ∑ k ∈ Finset.range m, ∑ j : Fin (2 * (N + 1)),
          (Ecell k j om - 1) * ∫ y in trotterCell T N j,
            lineHeatKernel α (trotterTime T N m - trotterTime T N k) (x - y) * U k (om, y) := by
  have hdt_pos := trotterDt_pos hT N
  intro m
  induction m with
  | zero => intro _ h0; omega
  | succ m ih =>
    intro x _
    have hUm_m' : Measurable (U m) :=
      (hU_meas m).mono (MeasurableSpace.prod_mono (ℱ.le _) le_rfl) le_rfl
    have hInt_Um : ∀ᵐ om ∂μ,
        Integrable (fun y : ℝ ↦ lineHeatKernel α (trotterDt T N) (x - y) * U m (om, y)) := by
      have hst := (trotter_stage1_step hα hdt_pos hc (hB_nn m) (σsq := 0)
        (M := fun _ ↦ (1 : ℝ)) measurable_const (fun _ _ _ ↦ indepFun_const_left 1 _)
        (fun _ ↦ ⟨memLp_const 1, by simp⟩) (hU_meas m) (hStage1 m) x).2.2
      simpa only [one_mul] using hst
    have hStep_split : ∀ᵐ om ∂μ, U (m + 1) (om, x) =
        (∫ z : ℝ, lineHeatKernel α (trotterDt T N) (x - z) * U m (om, z)) +
        ∑ j : Fin (2 * (N + 1)), (Ecell m j om - 1) *
          ∫ y in trotterCell T N j, lineHeatKernel α (trotterDt T N) (x - y) * U m (om, y) := by
      filter_upwards [hInt_Um] with om hI
      rw [hU_succ]
      have hdecomp : (fun y : ℝ ↦
          lineHeatKernel α (trotterDt T N) (x - y) * (M m (om, y) * U m (om, y))) =
          fun y ↦ lineHeatKernel α (trotterDt T N) (x - y) * U m (om, y) +
            ∑ j : Fin (2 * (N + 1)), (trotterCell T N j).indicator
              (fun y ↦ (Ecell m j om - 1) *
                (lineHeatKernel α (trotterDt T N) (x - y) * U m (om, y))) y := by
        ext y; rw [hM_eq m (om, y), add_mul, one_mul, mul_add, Finset.sum_mul, Finset.mul_sum]
        congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hy : y ∈ trotterCell T N j
        · rw [indicator_of_mem hy, indicator_of_mem hy]; ring
        · rw [indicator_of_notMem hy, indicator_of_notMem hy, zero_mul, mul_zero]
      have hj_int : ∀ j : Fin (2 * (N + 1)), Integrable (fun y ↦ (trotterCell T N j).indicator
          (fun y ↦ (Ecell m j om - 1) *
            (lineHeatKernel α (trotterDt T N) (x - y) * U m (om, y))) y) :=
        fun j ↦ (hI.const_mul (Ecell m j om - 1)).indicator measurableSet_Ioc
      rw [hdecomp, integral_add hI (integrable_finsetSum _ fun j _ ↦ hj_int j),
        integral_finsetSum _ fun j _ ↦ hj_int j]
      have hm_cell : ∀ j : Fin (2 * (N + 1)), MeasurableSet (trotterCell T N j) := fun j ↦ by
        rw [trotterCell_def]; exact measurableSet_Ioc
      congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [integral_indicator (hm_cell j), integral_const_mul]
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · filter_upwards [hStep_split] with om hsp
      change U 1 (om, x) = _
      have h1 : trotterTime T N 1 = trotterDt T N := by simp [trotterTime_def]
      rw [Finset.range_one, Finset.sum_singleton, trotterTime_zero, sub_zero, h1,
        lineHeatPropagator_def]
      exact hsp
    · have hU0_m' : Measurable (U 0) :=
        (hU_meas 0).mono (MeasurableSpace.prod_mono (ℱ.le _) le_rfl) le_rfl
      have hIH_ae_z : ∀ᵐ om ∂μ, ∀ᵐ z : ℝ, U m (om, z) =
          lineHeatPropagator α (trotterTime T N m) (fun y ↦ U 0 (om, y)) z +
          ∑ k ∈ Finset.range m, ∑ j : Fin (2 * (N + 1)),
            (Ecell k j om - 1) * ∫ y in trotterCell T N j,
              lineHeatKernel α (trotterTime T N m - trotterTime T N k) (z - y) *
                U k (om, y) := by
        let RHS : Ω × ℝ → ℝ := fun p ↦
          lineHeatPropagator α (trotterTime T N m) (fun y ↦ U 0 (p.1, y)) p.2 +
          ∑ k ∈ Finset.range m, ∑ j : Fin (2 * (N + 1)),
            (Ecell k j p.1 - 1) * ∫ y in trotterCell T N j,
              lineHeatKernel α (trotterTime T N m - trotterTime T N k) (p.2 - y) *
                U k (p.1, y)
        have hRHS_m : Measurable RHS := by
          dsimp only [RHS]
          have hP0 : Measurable (fun p : Ω × ℝ ↦
              lineHeatPropagator α (trotterTime T N m) (fun y ↦ U 0 (p.1, y)) p.2) := by
            simp_rw [lineHeatPropagator_def]
            exact measurable_integral_right
              (((measurable_lineHeatKernel α).comp
                (measurable_const.prodMk
                  ((measurable_snd.comp measurable_fst).sub measurable_snd))).mul
                (hU0_m'.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)))
          refine hP0.add (Finset.measurable_sum _ fun k _ ↦ Finset.measurable_sum _ fun j _ ↦ ?_)
          have hUk_m' : Measurable (U k) :=
            (hU_meas k).mono (MeasurableSpace.prod_mono (ℱ.le _) le_rfl) le_rfl
          have hEm : Measurable (fun p : Ω × ℝ ↦ Ecell k j p.1 - 1) :=
            ((hE_m k j).sub measurable_const).comp measurable_fst
          refine hEm.mul (measurable_integral_right (ν := volume.restrict (trotterCell T N j))
            (((measurable_lineHeatKernel α).comp
              (measurable_const.prodMk
                ((measurable_snd.comp measurable_fst).sub measurable_snd))).mul
              (hUk_m'.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))))
        have hS_meas : MeasurableSet {p : Ω × ℝ | U m p ≠ RHS p} :=
          (measurableSet_eq_fun hUm_m' hRHS_m).compl
        have hprod0 : (μ.prod (volume : Measure ℝ)) {p : Ω × ℝ | U m p ≠ RHS p} = 0 := by
          rw [Measure.prod_apply_symm hS_meas]
          refine (lintegral_eq_zero_iff (measurable_measure_prodMk_right hS_meas)).mpr
            (.of_forall fun z ↦ ae_iff.mp (ih z hm_pos))
        have hzero : ∫⁻ om, volume (Prod.mk om ⁻¹' {p : Ω × ℝ | U m p ≠ RHS p}) ∂μ = 0 := by
          rwa [Measure.prod_apply hS_meas] at hprod0
        have hae0 := (lintegral_eq_zero_iff (measurable_measure_prodMk_left hS_meas)).mp hzero
        exact hae0.mono fun om hom ↦ ae_iff.mpr hom
      have hFub0 : ∀ᵐ om ∂μ,
          Integrable (fun z : ℝ ↦ lineHeatKernel α (trotterDt T N) (x - z) *
            lineHeatPropagator α (trotterTime T N m) (fun y ↦ U 0 (om, y)) z) ∧
          (∫ z : ℝ, lineHeatKernel α (trotterDt T N) (x - z) *
            lineHeatPropagator α (trotterTime T N m) (fun y ↦ U 0 (om, y)) z) =
            lineHeatPropagator α (trotterTime T N (m + 1)) (fun y ↦ U 0 (om, y)) x := by
        have hf := trotter_fubini_propagator hα hdt_pos (r₂ := trotterTime T N m)
          (by rw [trotterTime_def]; exact mul_pos (Nat.cast_pos.mpr hm_pos) hdt_pos)
          hC₀ hc hU0_m' hU0_bd Set.univ x
        filter_upwards [hf] with om hom
        simp only [Measure.restrict_univ] at hom
        rw [lineHeatPropagator_def, show trotterTime T N (m + 1) =
          trotterDt T N + trotterTime T N m by rw [trotterTime_succ]; ring]
        simpa only [lineHeatPropagator_def] using hom
      have hFub_kj : ∀ k ∈ Finset.range m, ∀ j : Fin (2 * (N + 1)), ∀ᵐ om ∂μ,
          Integrable (fun z : ℝ ↦ lineHeatKernel α (trotterDt T N) (x - z) *
            (∫ y in trotterCell T N j,
              lineHeatKernel α (trotterTime T N m - trotterTime T N k) (z - y) * U k (om, y))) ∧
          (∫ z : ℝ, lineHeatKernel α (trotterDt T N) (x - z) *
            (∫ y in trotterCell T N j,
              lineHeatKernel α (trotterTime T N m - trotterTime T N k) (z - y) * U k (om, y))) =
          ∫ y in trotterCell T N j,
            lineHeatKernel α (trotterTime T N (m + 1) - trotterTime T N k) (x - y) *
              U k (om, y) := fun k hk j ↦ by
        have hk_lt : k < m := Finset.mem_range.mp hk
        have hr₂ : 0 < trotterTime T N m - trotterTime T N k := by
          rw [trotterTime_sub N m k hk_lt.le]
          exact mul_pos (Nat.cast_pos.mpr (by omega)) hdt_pos
        have hUk_m' : Measurable (U k) :=
          (hU_meas k).mono (MeasurableSpace.prod_mono (ℱ.le _) le_rfl) le_rfl
        have hf := trotter_fubini_propagator hα hdt_pos hr₂ (hB_nn k) hc
          hUk_m' (hStage1 k) (trotterCell T N j) x
        filter_upwards [hf] with om hom
        rw [show trotterTime T N (m + 1) - trotterTime T N k =
          trotterDt T N + (trotterTime T N m - trotterTime T N k) by rw [trotterTime_succ]; ring]
        exact hom
      have hFub_all : ∀ᵐ om ∂μ, ∀ k ∈ Finset.range m, ∀ j : Fin (2 * (N + 1)),
          Integrable (fun z : ℝ ↦ lineHeatKernel α (trotterDt T N) (x - z) *
            (∫ y in trotterCell T N j,
              lineHeatKernel α (trotterTime T N m - trotterTime T N k) (z - y) * U k (om, y))) ∧
          (∫ z : ℝ, lineHeatKernel α (trotterDt T N) (x - z) *
            (∫ y in trotterCell T N j,
              lineHeatKernel α (trotterTime T N m - trotterTime T N k) (z - y) * U k (om, y))) =
          ∫ y in trotterCell T N j,
            lineHeatKernel α (trotterTime T N (m + 1) - trotterTime T N k) (x - y) *
              U k (om, y) :=
        (ae_ball_iff (Finset.countable_toSet _)).mpr fun k hk ↦
          ae_all_iff.mpr fun j ↦ hFub_kj k hk j
      filter_upwards [hStep_split, hIH_ae_z, hFub0, hFub_all] with om hsp hih hf0 hfall
      rw [hsp]
      have hconv_eq : (∫ z : ℝ, lineHeatKernel α (trotterDt T N) (x - z) * U m (om, z)) =
          lineHeatPropagator α (trotterTime T N (m + 1)) (fun y ↦ U 0 (om, y)) x +
          ∑ k ∈ Finset.range m, ∑ j : Fin (2 * (N + 1)), (Ecell k j om - 1) *
            ∫ y in trotterCell T N j,
              lineHeatKernel α (trotterTime T N (m + 1) - trotterTime T N k) (x - y) *
                U k (om, y) := by
        have hae_z : (fun z : ℝ ↦ lineHeatKernel α (trotterDt T N) (x - z) * U m (om, z)) =ᵐ[volume]
            fun z ↦ lineHeatKernel α (trotterDt T N) (x - z) *
              lineHeatPropagator α (trotterTime T N m) (fun y ↦ U 0 (om, y)) z +
              ∑ k ∈ Finset.range m, ∑ j : Fin (2 * (N + 1)), (Ecell k j om - 1) *
                (lineHeatKernel α (trotterDt T N) (x - z) *
                  ∫ y in trotterCell T N j,
                    lineHeatKernel α (trotterTime T N m - trotterTime T N k) (z - y) *
                      U k (om, y)) := by
          filter_upwards [hih] with z hz
          rw [hz, mul_add, Finset.mul_sum]
          congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
        rw [integral_congr_ae hae_z,
          integral_add hf0.1 (integrable_finsetSum _ fun k hk ↦
            integrable_finsetSum _ fun j _ ↦ (hfall k hk j).1.const_mul _),
          hf0.2,
          integral_finsetSum _ fun k hk ↦
            integrable_finsetSum _ fun j _ ↦ (hfall k hk j).1.const_mul _]
        congr 1; refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [integral_finsetSum _ fun j _ ↦ (hfall k hk j).1.const_mul _]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [integral_const_mul, (hfall k hk j).2]
      rw [hconv_eq, add_assoc, Finset.sum_range_succ]
      congr 2; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [show trotterTime T N (m + 1) - trotterTime T N m = trotterDt T N by
        rw [trotterTime_succ]; ring]

/-- **Exponential Trotter Splitting Theorem**: given a strictly
$(\mathcal{F}_0 \otimes \mathcal{B}(\mathbb{R}))$-measurable nonnegative initial profile $U_0$
satisfying $\mathbb{E}[U_0(y)^2] \le C_0 e^{c |y|}$, there exist $N$-independent constants
$C_{\mathrm{unif}}, C_{\mathrm{rem}} \ge 0$ such that for every $N$ with
$\sigma^2 = \lambda^2 \sqrt{T / (N + 1)} \le 1$, the discrete exponential Trotter scheme
$U_0, U_1, \dots, U_{N+1}$ is strictly adapted, everywhere nonnegative, satisfies the uniform $L^2$
bound $\mathbb{E}[U_k(x)^2] \le C_{\mathrm{unif}} e^{c |x|}$, and admits an exact discrete Walsh
Duhamel decomposition with remainder bounded by $C_{\mathrm{rem}} \sigma^2 e^{c |x|}$. -/
public theorem exists_trotterSplitting {μ : Measure Ω} {ℱ : Filtration ℝ mΩ}
    {T α lam C₀ c : ℝ} (hα : 0 < α) (hT : 0 < T) (hC₀ : 0 ≤ C₀) (hc : 0 ≤ c)
    {W : (ℝ × ℝ → ℝ) → Ω → ℝ} {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ}
    (hJ : IsLineWalshIntegralFor μ ℱ T W J)
    {U₀ : Ω × ℝ → ℝ}
    (hU₀_m : @Measurable (Ω × ℝ) ℝ ((ℱ 0).prod inferInstance) inferInstance U₀)
    (hU₀_nn : ∀ p : Ω × ℝ, 0 ≤ U₀ p)
    (hU₀_bd : ∀ y : ℝ, MemLp (fun om ↦ U₀ (om, y)) 2 μ ∧
      ∫ om, U₀ (om, y) ^ 2 ∂μ ≤ C₀ * Real.exp (c * |y|)) :
    ∃ (Cunif Crem : ℝ), 0 ≤ Cunif ∧ 0 ≤ Crem ∧
      ∀ (N : ℕ), trotterSigmaSq lam T N ≤ 1 →
        ∃ U : ℕ → Ω × ℝ → ℝ,
          (∀ k ≤ N + 1, @Measurable (Ω × ℝ) ℝ
            ((ℱ (trotterTime T N k)).prod inferInstance) inferInstance (U k)) ∧
          (∀ k ≤ N + 1, ∀ p : Ω × ℝ, 0 ≤ U k p) ∧
          U 0 = U₀ ∧
          (∀ k ≤ N + 1, ∀ x : ℝ, MemLp (fun om ↦ U k (om, x)) 2 μ ∧
            ∫ om, U k (om, x) ^ 2 ∂μ ≤ Cunif * Real.exp (c * |x|)) ∧
          (∀ m ≤ N + 1, 1 ≤ m → ∀ x : ℝ,
            let Hdisc : ℝ × ℝ → Ω → ℝ := fun z om ↦
              ∑ k ∈ Finset.range m, ∑ j : Fin (2 * (N + 1)),
                trotterKernel T N k j z * ((lam / trotterH T N) *
                  ∫ y in trotterCell T N j,
                    lineHeatKernel α (trotterTime T N m - trotterTime T N k) (x - y) *
                      U k (om, y))
            ∃ Rem : Ω → ℝ,
              IsLinePredictableWalshIntegrand μ ℱ T Hdisc ∧
              MemLp Rem 2 μ ∧
              ∫ om, Rem om ^ 2 ∂μ ≤ Crem * trotterSigmaSq lam T N * Real.exp (c * |x|) ∧
              (fun om ↦ U m (om, x)) =ᵐ[μ] fun om ↦
                lineHeatPropagator α (trotterTime T N m) (fun y ↦ U₀ (om, y)) x +
                  J Hdisc om + Rem om) := by
  have : IsProbabilityMeasure μ := hJ.whiteNoise.isProbabilityMeasure
  let Kker : ℝ := Real.exp (c ^ 2 * α * T / 4) / √(Real.pi * α)
  let β : ℝ := (40 * lam ^ 2 * Kker + 1) ^ 2
  have hβ_pos : 0 < β := by positivity
  have hβ_sqrt : √β = 40 * lam ^ 2 * Kker + 1 := Real.sqrt_sq (by positivity)
  let M₀ : ℝ := 4 * C₀ * Real.exp (c ^ 2 * α * T / 2)
  let Cunif : ℝ := 2 * M₀ * Real.exp (β * T)
  let Crem : ℝ := lam ^ 2 * Cunif * Kker * (2 * √T)
  refine ⟨Cunif, Crem, by positivity, by positivity, fun N hσ1 ↦ ?_⟩
  let Δt : ℝ := trotterDt T N
  let h : ℝ := trotterH T N
  let σsq : ℝ := trotterSigmaSq lam T N
  have hdt_pos : 0 < Δt := trotterDt_pos hT N
  have hh_pos : 0 < h := trotterH_pos hT N
  have hh_sq : h ^ 2 = Δt := trotterH_sq hT N
  have hσ_nn : 0 ≤ σsq := by dsimp only [σsq]; rw [trotterSigmaSq_def]; positivity
  -- Strictly adapted cell white noise modifications
  have hWcell_ex : ∀ (k : ℕ) (j : Fin (2 * (N + 1))),
      ∃ Wc : Ω → ℝ, Measurable[ℱ (trotterTime T N (k + 1))] Wc ∧
        W (trotterKernel T N k j) =ᵐ[μ] Wc := fun k j ↦
    hJ.causal_past (trotterTime T N (k + 1)) (trotterTime_nonneg hT N (k + 1))
      (trotterKernel T N k j) (trotterKernel_memLp T N k j) fun z hz ↦
        trotterKernel_eq_zero_of_notMem_Ioc N k j fun hm ↦ not_le.mpr hz hm.2
  choose Wcell hWcell_m hWcell_ae using hWcell_ex
  let Gcell : ℕ → Fin (2 * (N + 1)) → Ω → ℝ := fun k j om ↦ (lam / h) * Wcell k j om
  let Ecell : ℕ → Fin (2 * (N + 1)) → Ω → ℝ := fun k j om ↦ Real.exp (Gcell k j om - σsq / 2)
  let M : ℕ → Ω × ℝ → ℝ := fun k p ↦
    1 + ∑ j : Fin (2 * (N + 1)), (trotterCell T N j).indicator (fun _ ↦ Ecell k j p.1 - 1) p.2
  have hG_law : ∀ k j, HasLaw (Gcell k j) (gaussianReal 0 σsq.toNNReal) μ := fun k j ↦ by
    have hψ_lp : MemLp ((lam / h) • trotterKernel T N k j) 2 posHalfLineSpaceTimeMeasure :=
      (trotterKernel_memLp T N k j).const_smul _
    have hv_eq : ∫ z, ((lam / h) • trotterKernel T N k j) z *
        ((lam / h) • trotterKernel T N k j) z ∂posHalfLineSpaceTimeMeasure = σsq := by
      have hfact : (fun z ↦ ((lam / h) • trotterKernel T N k j) z *
          ((lam / h) • trotterKernel T N k j) z) = fun z ↦
          (lam / h) ^ 2 * (trotterKernel T N k j z * trotterKernel T N k j z) := by
        ext z; simp only [Pi.smul_apply, smul_eq_mul]; ring
      rw [hfact, integral_const_mul, trotterKernel_integral_sq hT N k j]
      dsimp only [σsq, Δt, h]; rw [trotterSigmaSq_def]
      rw [← trotterH_sq hT N]; field_simp [(trotterH_pos hT N).ne']
    have hlawW := whiteNoise_hasLaw_gaussianReal hJ.whiteNoise hψ_lp hv_eq
    have hae : W ((lam / h) • trotterKernel T N k j) =ᵐ[μ] Gcell k j := by
      filter_upwards [hJ.whiteNoise.map_smul (lam / h) (trotterKernel T N k j)
        (trotterKernel_memLp T N k j), hWcell_ae k j] with om h1 h2
      have h1' : W ((lam / h) • trotterKernel T N k j) om =
          (lam / h) * W (trotterKernel T N k j) om := h1
      dsimp only [Gcell]; rw [h1', h2]
    exact hlawW.congr hae.symm
  have hWick : ∀ k j,
      MemLp (Ecell k j) 2 μ ∧ (∫ om, Ecell k j om ∂μ = 1) ∧
      (∫ om, Ecell k j om ^ 2 ∂μ = Real.exp σsq) ∧
      (∫ om, (Ecell k j om - 1) ∂μ = 0) ∧
      (∫ om, (Ecell k j om - 1) ^ 2 ∂μ = Real.exp σsq - 1) ∧
      (∫ om, (Ecell k j om - 1 - Gcell k j om) ∂μ = 0) ∧
      (∫ om, (Ecell k j om - 1 - Gcell k j om) ^ 2 ∂μ = Real.exp σsq - 1 - σsq) :=
    fun k j ↦ gaussian_wick_moments hσ_nn (hG_law k j)
  have hM_nn : ∀ k p, 0 ≤ M k p := fun k p ↦ by
    dsimp only [M]
    by_cases hy : ∃ j : Fin (2 * (N + 1)), p.2 ∈ trotterCell T N j
    · rcases hy with ⟨j₀, hj₀⟩
      rw [Finset.sum_eq_single j₀]
      · rw [indicator_of_mem hj₀]; linarith [Real.exp_pos (Gcell k j₀ p.1 - σsq / 2)]
      · intro j _ hne
        exact indicator_of_notMem
          (Set.disjoint_left.mp (trotterCell_pairwiseDisjoint hT N hne.symm) hj₀) _
      · intro hn; exact (hn (Finset.mem_univ _)).elim
    · rw [Finset.sum_eq_zero fun j _ ↦ indicator_of_notMem (fun hj ↦ hy ⟨j, hj⟩) _, add_zero]
      exact zero_le_one
  have hM_meas : ∀ k, @Measurable (Ω × ℝ) ℝ
      ((ℱ (trotterTime T N (k + 1))).prod inferInstance) inferInstance (M k) := fun k ↦ by
    dsimp only [M]
    let mk1 := (ℱ (trotterTime T N (k + 1))).prod (inferInstance : MeasurableSpace ℝ)
    have h1 : @Measurable (Ω × ℝ) ℝ mk1 inferInstance (fun _ ↦ (1 : ℝ)) :=
      @measurable_const ℝ (Ω × ℝ) inferInstance mk1 1
    have hterm : ∀ j : Fin (2 * (N + 1)), @Measurable (Ω × ℝ) ℝ mk1 inferInstance
        (fun p ↦ (trotterCell T N j).indicator (fun _ ↦ Ecell k j p.1 - 1) p.2) := fun j ↦ by
      have hE_m : @Measurable (Ω × ℝ) ℝ mk1 inferInstance (fun p ↦ Ecell k j p.1 - 1) := by
        have hm1 : Measurable[ℱ (trotterTime T N (k + 1))] (fun om ↦ Ecell k j om - 1) :=
          (Real.continuous_exp.measurable.comp
            ((measurable_const.mul (hWcell_m k j)).sub measurable_const)).sub measurable_const
        exact hm1.comp (@measurable_fst Ω ℝ (ℱ (trotterTime T N (k + 1))) inferInstance)
      have heq : (fun p : Ω × ℝ ↦
          (trotterCell T N j).indicator (fun _ ↦ Ecell k j p.1 - 1) p.2) =
          ((univ : Set Ω) ×ˢ trotterCell T N j).indicator (fun p ↦ Ecell k j p.1 - 1) := by
        ext ⟨om, y⟩
        by_cases hy : y ∈ trotterCell T N j
        · rw [indicator_of_mem hy, indicator_of_mem (Set.mk_mem_prod (Set.mem_univ om) hy)]
        · have hn : (om, y) ∉ (univ : Set Ω) ×ˢ trotterCell T N j := fun hm ↦ hy hm.2
          rw [indicator_of_notMem hy, indicator_of_notMem hn]
      rw [heq]
      exact hE_m.indicator (@MeasurableSet.prod Ω ℝ (ℱ (trotterTime T N (k + 1))) inferInstance
        _ _ MeasurableSet.univ measurableSet_Ioc)
    have hsum : @Measurable (Ω × ℝ) ℝ mk1 inferInstance (fun p ↦ ∑ j : Fin (2 * (N + 1)),
        (trotterCell T N j).indicator (fun _ ↦ Ecell k j p.1 - 1) p.2) := by
      have hfn : (fun p : Ω × ℝ ↦ ∑ j : Fin (2 * (N + 1)),
          (trotterCell T N j).indicator (fun _ ↦ Ecell k j p.1 - 1) p.2) =
          ∑ j : Fin (2 * (N + 1)), fun p : Ω × ℝ ↦
            (trotterCell T N j).indicator (fun _ ↦ Ecell k j p.1 - 1) p.2 := by
        ext p; simp
      rw [hfn]
      exact Finset.sum_induction _ (fun g ↦ @Measurable (Ω × ℝ) ℝ mk1 inferInstance g)
        (fun _ _ ha hb ↦ ha.add hb) (@measurable_const ℝ (Ω × ℝ) inferInstance mk1 0)
        fun j _ ↦ hterm j
    exact h1.add hsum
  have hM_ind : ∀ k (y : ℝ) (Y : Ω → ℝ), Measurable[ℱ (trotterTime T N k)] Y →
      IndepFun (fun om ↦ M k (om, y)) Y μ := fun k y Y hYm ↦ by
    by_cases hy : ∃ j : Fin (2 * (N + 1)), y ∈ trotterCell T N j
    · rcases hy with ⟨j₀, hj₀⟩
      have heq : (fun om ↦ M k (om, y)) = Ecell k j₀ := by
        ext om; dsimp only [M]
        rw [Finset.sum_eq_single j₀ (fun j _ hne ↦ indicator_of_notMem
          (Set.disjoint_left.mp (trotterCell_pairwiseDisjoint hT N hne.symm) hj₀) _)
          (fun hn ↦ (hn (Finset.mem_univ _)).elim), indicator_of_mem hj₀]
        ring
      rw [heq]
      have hindW : IndepFun (W (trotterKernel T N k j₀)) Y μ :=
        indepFun_of_indepFun_indicator hYm
          (hJ.indep_future (trotterTime T N k) (trotterTime_nonneg hT N k)
            (trotterKernel T N k j₀) (trotterKernel_memLp T N k j₀) fun z hz ↦
              trotterKernel_eq_zero_of_notMem_Ioc N k j₀ fun hm ↦ not_lt.mpr hz hm.1)
      exact (hindW.congr (hWcell_ae k j₀) .rfl).comp
        (Real.continuous_exp.measurable.comp
          ((measurable_const.mul measurable_id).sub measurable_const)) measurable_id
    · have heq : (fun om ↦ M k (om, y)) = fun _ ↦ (1 : ℝ) := by
        ext om; dsimp only [M]
        rw [Finset.sum_eq_zero fun j _ ↦ indicator_of_notMem (fun hj ↦ hy ⟨j, hj⟩) _, add_zero]
      rw [heq]; exact indepFun_const_left (1 : ℝ) Y
  have hM_bd : ∀ k (y : ℝ), MemLp (fun om ↦ M k (om, y)) 2 μ ∧
      ∫ om, M k (om, y) ^ 2 ∂μ ≤ Real.exp σsq := fun k y ↦ by
    by_cases hy : ∃ j : Fin (2 * (N + 1)), y ∈ trotterCell T N j
    · rcases hy with ⟨j₀, hj₀⟩
      have heq : ∀ om, M k (om, y) = Ecell k j₀ om := fun om ↦ by
        dsimp only [M]
        rw [Finset.sum_eq_single j₀ (fun j _ hne ↦ indicator_of_notMem
          (Set.disjoint_left.mp (trotterCell_pairwiseDisjoint hT N hne.symm) hj₀) _)
          (fun hn ↦ (hn (Finset.mem_univ _)).elim), indicator_of_mem hj₀]
        ring
      simp_rw [heq]; exact ⟨(hWick k j₀).1, (hWick k j₀).2.2.1.le⟩
    · have heq : ∀ om, M k (om, y) = (1 : ℝ) := fun om ↦ by
        dsimp only [M]
        rw [Finset.sum_eq_zero fun j _ ↦ indicator_of_notMem (fun hj ↦ hy ⟨j, hj⟩) _, add_zero]
      simp_rw [heq]
      refine ⟨memLp_const 1, ?_⟩
      simp only [one_pow, integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one,
        smul_eq_mul, mul_one]
      exact Real.one_le_exp hσ_nn
  -- Recursive definition of the discrete Trotter scheme
  let U : ℕ → Ω × ℝ → ℝ := Nat.rec U₀ fun k Uk p ↦
    ∫ y : ℝ, lineHeatKernel α Δt (p.2 - y) * (M k (p.1, y) * Uk (p.1, y))
  have hU_zero : U 0 = U₀ := rfl
  have hU_succ : ∀ k p, U (k + 1) p =
      ∫ y : ℝ, lineHeatKernel α Δt (p.2 - y) * (M k (p.1, y) * U k (p.1, y)) := fun _ _ ↦ rfl
  have hU_meas : ∀ k, @Measurable (Ω × ℝ) ℝ
      ((ℱ (trotterTime T N k)).prod inferInstance) inferInstance (U k) := by
    intro k
    induction k with
    | zero => rw [hU_zero, trotterTime_zero]; exact hU₀_m
    | succ k ih =>
      have hUk_up : @Measurable (Ω × ℝ) ℝ
          ((ℱ (trotterTime T N (k + 1))).prod inferInstance) inferInstance (U k) :=
        ih.mono (MeasurableSpace.prod_mono
          (ℱ.mono (by rw [trotterTime_succ]; linarith [hdt_pos])) le_rfl) le_rfl
      let m₁ := (ℱ (trotterTime T N (k + 1))).prod (inferInstance : MeasurableSpace ℝ)
      have hF : @Measurable ((Ω × ℝ) × ℝ) ℝ (m₁.prod inferInstance) inferInstance
          (fun q ↦ lineHeatKernel α Δt (q.1.2 - q.2) * (M k (q.1.1, q.2) * U k (q.1.1, q.2))) := by
        have hc1 := @measurable_const ℝ ((Ω × ℝ) × ℝ) inferInstance (m₁.prod inferInstance) Δt
        have hq12 := ((@measurable_snd Ω ℝ (ℱ (trotterTime T N (k + 1))) inferInstance).comp
          (@measurable_fst (Ω × ℝ) ℝ m₁ inferInstance)).sub
          (@measurable_snd (Ω × ℝ) ℝ m₁ inferInstance)
        have hK := (measurable_lineHeatKernel α).comp (hc1.prodMk hq12)
        have hq11 := (@measurable_fst Ω ℝ (ℱ (trotterTime T N (k + 1))) inferInstance).comp
          (@measurable_fst (Ω × ℝ) ℝ m₁ inferInstance)
        have hq2 := @measurable_snd (Ω × ℝ) ℝ m₁ inferInstance
        have hproj := hq11.prodMk hq2
        exact hK.mul (((hM_meas k).comp hproj).mul (hUk_up.comp hproj))
      exact @measurable_integral_right (Ω × ℝ) ℝ m₁ inferInstance volume _ _ hF
  have hU_nn : ∀ k p, 0 ≤ U k p := by
    intro k
    induction k with
    | zero => exact hU₀_nn
    | succ k ih =>
      intro p; rw [hU_succ]
      exact integral_nonneg fun y ↦
        mul_nonneg (lineHeatKernel_nonneg _ _ _) (mul_nonneg (hM_nn k _) (ih _))
  -- Stage 1: crude per-N L2 growth bound
  let rStep : ℝ := 2 * Real.exp σsq * Real.exp (c ^ 2 * α * Δt / 2)
  have hStage1 : ∀ k (x : ℝ), MemLp (fun om ↦ U k (om, x)) 2 μ ∧
      ∫ om, U k (om, x) ^ 2 ∂μ ≤ (C₀ * rStep ^ k) * Real.exp (c * |x|) := by
    intro k
    induction k with
    | zero => simpa [hU_zero] using hU₀_bd
    | succ k ih =>
      intro x
      have hst := trotter_stage1_step hα hdt_pos hc (by positivity : 0 ≤ C₀ * rStep ^ k)
        (σsq := σsq) ((hM_meas k).mono (MeasurableSpace.prod_mono (ℱ.le _) le_rfl) le_rfl)
        (hM_ind k) (hM_bd k) (hU_meas k) ih x
      refine ⟨hst.1, hst.2.1.trans (le_of_eq ?_)⟩
      dsimp only [rStep]; rw [pow_succ]; ring
  -- Exact a.e. discrete Duhamel identity
  have hDuhamel : ∀ m (x : ℝ), 1 ≤ m →
      (fun om ↦ U m (om, x)) =ᵐ[μ] fun om ↦
        lineHeatPropagator α (trotterTime T N m) (fun y ↦ U₀ (om, y)) x +
        ∑ k ∈ Finset.range m, ∑ j : Fin (2 * (N + 1)),
          (Ecell k j om - 1) * ∫ y in trotterCell T N j,
            lineHeatKernel α (trotterTime T N m - trotterTime T N k) (x - y) * U k (om, y) := by
    have hE_m : ∀ k j, Measurable (Ecell k j) := fun k j ↦
      Real.continuous_exp.measurable.comp
        ((measurable_const.mul ((hWcell_m k j).mono (ℱ.le _) le_rfl)).sub measurable_const)
    exact trotter_duhamel_unroll hα hT hC₀ hc N (fun k ↦ by positivity : ∀ k, 0 ≤ C₀ * rStep ^ k)
      hE_m (fun _ _ ↦ rfl) hU_succ hU_meas hU₀_bd hStage1
  -- Reusable measurability and bound for cell integrals A_{m,x,k,j}
  have hA_meas : ∀ (m : ℕ) (x : ℝ) (k : ℕ) (j : Fin (2 * (N + 1))),
      Measurable[ℱ (trotterTime T N k)] fun om ↦
        ∫ y in trotterCell T N j,
          lineHeatKernel α (trotterTime T N m - trotterTime T N k) (x - y) * U k (om, y) := by
    intro m x k j
    have hc1 := @measurable_const ℝ (Ω × ℝ) inferInstance
      ((ℱ (trotterTime T N k)).prod inferInstance) (trotterTime T N m - trotterTime T N k)
    have hxy := (@measurable_const ℝ (Ω × ℝ) inferInstance
      ((ℱ (trotterTime T N k)).prod inferInstance) x).sub
      (@measurable_snd Ω ℝ (ℱ (trotterTime T N k)) inferInstance)
    have hK := (measurable_lineHeatKernel α).comp (hc1.prodMk hxy)
    exact @measurable_integral_right Ω ℝ (ℱ (trotterTime T N k)) inferInstance
      (volume.restrict (trotterCell T N j)) _ _ (hK.mul (hU_meas k))
  have hA_sum_bd : ∀ {m : ℕ} (hmT : m ≤ N + 1) {k : ℕ} (hkm : k < m) (x : ℝ) {Bk : ℝ} (hBk : 0 ≤ Bk)
      (hUk : ∀ y : ℝ, ∫ om, U k (om, y) ^ 2 ∂μ ≤ Bk * Real.exp (c * |y|)),
      (∀ j : Fin (2 * (N + 1)), MemLp (fun om ↦ ∫ y in trotterCell T N j,
        lineHeatKernel α (trotterTime T N m - trotterTime T N k) (x - y) * U k (om, y)) 2 μ) ∧
      ∑ j : Fin (2 * (N + 1)), ∫ om, (∫ y in trotterCell T N j,
        lineHeatKernel α (trotterTime T N m - trotterTime T N k) (x - y) * U k (om, y)) ^ 2 ∂μ ≤
        h * Bk * (Kker / √(trotterTime T N m - trotterTime T N k)) * Real.exp (c * |x|) := by
    intro m hmT k hkm x Bk hBk hUk
    have hr : 0 < trotterTime T N m - trotterTime T N k := by
      rw [trotterTime_sub N m k hkm.le]
      exact mul_pos (Nat.cast_pos.mpr (by omega)) hdt_pos
    have hrT : trotterTime T N m - trotterTime T N k ≤ T := by
      have := trotterTime_le_T hT hmT
      have := trotterTime_nonneg hT N k
      linarith
    have hUk_m' : Measurable (U k) :=
      (hU_meas k).mono (MeasurableSpace.prod_mono (ℱ.le _) le_rfl) le_rfl
    have hcell_lp : ∀ j : Fin (2 * (N + 1)),
        MemLp (fun om ↦ ∫ y in trotterCell T N j,
          lineHeatKernel α (trotterTime T N m - trotterTime T N k) (x - y) * U k (om, y)) 2 μ ∧
        ∫ om, (∫ y in trotterCell T N j,
          lineHeatKernel α (trotterTime T N m - trotterTime T N k) (x - y) * U k (om, y)) ^ 2 ∂μ ≤
          h * ∫ y in trotterCell T N j,
            lineHeatKernel α (trotterTime T N m - trotterTime T N k) (x - y) ^ 2 *
              ∫ om, U k (om, y) ^ 2 ∂μ := fun j ↦ by
      have hres := trotter_cell_int_memLp hα hr (a := trotterCellLeft T N j)
        (b := trotterCellLeft T N j + h) (by linarith) hUk_m'
        (fun y ↦ ⟨(hStage1 k y).1, hUk y⟩) x
      simpa only [trotterCell_def, add_sub_cancel_left] using hres
    refine ⟨fun j ↦ (hcell_lp j).1, ?_⟩
    have hg_m : Measurable (fun y : ℝ ↦ ∫ om, U k (om, y) ^ 2 ∂μ) :=
      measurable_integral_right (ν := μ) (f := fun p : ℝ × Ω ↦ U k (p.2, p.1) ^ 2)
        ((hUk_m'.comp measurable_swap).pow_const 2)
    have hsum_cells := trotter_sum_cells_le_integral hα hr hT N x hg_m
      (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) hUk
    have hint_g : Integrable (fun y : ℝ ↦
        lineHeatKernel α (trotterTime T N m - trotterTime T N k) (x - y) ^ 2 *
          ∫ om, U k (om, y) ^ 2 ∂μ) := by
      refine ((integrable_lineHeatKernel_sq_mul_exp_abs hα hr c x).const_mul Bk).mono'
        ((((measurable_lineHeatKernel α).comp
          (measurable_const.prodMk (measurable_const.sub measurable_id))).pow_const 2).mul
          hg_m).aestronglyMeasurable (.of_forall fun y ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _)
        (integral_nonneg fun _ ↦ sq_nonneg _))]
      calc lineHeatKernel α (trotterTime T N m - trotterTime T N k) (x - y) ^ 2 *
            ∫ om, U k (om, y) ^ 2 ∂μ
          ≤ lineHeatKernel α (trotterTime T N m - trotterTime T N k) (x - y) ^ 2 *
              (Bk * Real.exp (c * |y|)) := mul_le_mul_of_nonneg_left (hUk y) (sq_nonneg _)
        _ = Bk * (lineHeatKernel α (trotterTime T N m - trotterTime T N k) (x - y) ^ 2 *
              Real.exp (c * |y|)) := by ring
    have hker := integral_lineHeatKernel_sq_mul_exp_abs_le hα hr hc x
    have hker_T : Real.exp (c ^ 2 * α * (trotterTime T N m - trotterTime T N k) / 4) /
        √(Real.pi * α * (trotterTime T N m - trotterTime T N k)) ≤
        Kker / √(trotterTime T N m - trotterTime T N k) := by
      dsimp only [Kker]
      rw [Real.sqrt_mul (by positivity : 0 ≤ Real.pi * α), div_div]
      refine div_le_div_of_nonneg_right (Real.exp_le_exp.mpr ?_) (by positivity)
      have h1 : 0 ≤ c ^ 2 * α := by positivity
      nlinarith
    calc ∑ j : Fin (2 * (N + 1)), ∫ om, (∫ y in trotterCell T N j,
            lineHeatKernel α (trotterTime T N m - trotterTime T N k) (x - y) * U k (om, y)) ^ 2 ∂μ
        ≤ ∑ j : Fin (2 * (N + 1)), h * ∫ y in trotterCell T N j,
            lineHeatKernel α (trotterTime T N m - trotterTime T N k) (x - y) ^ 2 *
              ∫ om, U k (om, y) ^ 2 ∂μ := Finset.sum_le_sum fun j _ ↦ (hcell_lp j).2
      _ = h * ∑ j : Fin (2 * (N + 1)), ∫ y in trotterCell T N j,
            lineHeatKernel α (trotterTime T N m - trotterTime T N k) (x - y) ^ 2 *
              ∫ om, U k (om, y) ^ 2 ∂μ := (Finset.mul_sum _ _ _).symm
      _ ≤ h * ∫ y : ℝ, lineHeatKernel α (trotterTime T N m - trotterTime T N k) (x - y) ^ 2 *
            ∫ om, U k (om, y) ^ 2 ∂μ := mul_le_mul_of_nonneg_left hsum_cells hh_pos.le
      _ ≤ h * ∫ y : ℝ, Bk * (lineHeatKernel α (trotterTime T N m - trotterTime T N k) (x - y) ^ 2 *
            Real.exp (c * |y|)) := by
          refine mul_le_mul_of_nonneg_left (integral_mono hint_g
            ((integrable_lineHeatKernel_sq_mul_exp_abs hα hr c x).const_mul Bk) fun y ↦ ?_)
            hh_pos.le
          have := mul_le_mul_of_nonneg_left (hUk y) (sq_nonneg
            (lineHeatKernel α (trotterTime T N m - trotterTime T N k) (x - y)))
          linarith
      _ = h * Bk * ∫ y : ℝ,
            lineHeatKernel α (trotterTime T N m - trotterTime T N k) (x - y) ^ 2 *
              Real.exp (c * |y|) := by rw [integral_const_mul]; ring
      _ ≤ h * Bk * ((Real.exp (c ^ 2 * α * (trotterTime T N m - trotterTime T N k) / 4) /
            √(Real.pi * α * (trotterTime T N m - trotterTime T N k))) * Real.exp (c * |x|)) :=
          mul_le_mul_of_nonneg_left hker (by positivity)
      _ ≤ h * Bk * (Kker / √(trotterTime T N m - trotterTime T N k)) * Real.exp (c * |x|) := by
          rw [mul_assoc (h * Bk)]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hker_T (Real.exp_pos _).le) (mul_nonneg hh_pos.le hBk)
  -- Stage 2: uniform-in-N weighted L2 contraction
  let Sval : Set ℝ := {v : ℝ | ∃ k ≤ N + 1, ∃ x : ℝ,
    v = Real.exp (-β * trotterTime T N k - c * |x|) * ∫ om, U k (om, x) ^ 2 ∂μ}
  have hSval_ne : Sval.Nonempty := ⟨_, 0, Nat.zero_le _, 0, rfl⟩
  let Bcrude : ℝ := C₀ * max 1 rStep ^ (N + 1)
  have hSval_bdd : BddAbove Sval := ⟨Bcrude, by
    rintro v ⟨k, hk, x, rfl⟩
    have hle1 : rStep ^ k ≤ max 1 rStep ^ (N + 1) :=
      (pow_le_pow_left₀ (by positivity) (le_max_right _ _) k).trans
        (pow_le_pow_right₀ (le_max_left _ _) hk)
    have hexp_le : Real.exp (-β * trotterTime T N k - c * |x|) * Real.exp (c * |x|) ≤ 1 := by
      rw [← Real.exp_add, show -β * trotterTime T N k - c * |x| + c * |x| =
        -(β * trotterTime T N k) by ring]
      exact Real.exp_le_one_iff.mpr (by have := trotterTime_nonneg hT N k; nlinarith)
    calc Real.exp (-β * trotterTime T N k - c * |x|) * ∫ om, U k (om, x) ^ 2 ∂μ
        ≤ Real.exp (-β * trotterTime T N k - c * |x|) * ((C₀ * rStep ^ k) * Real.exp (c * |x|)) :=
          mul_le_mul_of_nonneg_left (hStage1 k x).2 (by positivity)
      _ = (C₀ * rStep ^ k) * (Real.exp (-β * trotterTime T N k - c * |x|) * Real.exp (c * |x|)) :=
          by ring
      _ ≤ (C₀ * rStep ^ k) * 1 := mul_le_mul_of_nonneg_left hexp_le (by positivity)
      _ ≤ Bcrude := by dsimp only [Bcrude]; rw [mul_one]; exact mul_le_mul_of_nonneg_left hle1 hC₀⟩
  let MN : ℝ := sSup Sval
  have hMN_nn : 0 ≤ MN :=
    (mul_nonneg (by positivity) (integral_nonneg fun _ ↦ sq_nonneg _)).trans
      (le_csSup hSval_bdd ⟨0, Nat.zero_le _, 0, rfl⟩)
  have hU_MN : ∀ k ≤ N + 1, ∀ x : ℝ,
      ∫ om, U k (om, x) ^ 2 ∂μ ≤ (MN * Real.exp (β * trotterTime T N k)) * Real.exp (c * |x|) := by
    intro k hk x
    have hmem := le_csSup hSval_bdd ⟨k, hk, x, rfl⟩
    have hmul := mul_le_mul_of_nonneg_left hmem (Real.exp_pos (β * trotterTime T N k + c * |x|)).le
    rw [← mul_assoc, ← Real.exp_add,
      show β * trotterTime T N k + c * |x| + (-β * trotterTime T N k - c * |x|) = 0 by ring,
      Real.exp_zero, one_mul, Real.exp_add] at hmul
    linarith
  have hMN_contr : MN ≤ M₀ + MN / 2 := by
    refine csSup_le hSval_ne ?_
    rintro v ⟨m, hmT, x, rfl⟩
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · have hexp_one : Real.exp (-β * trotterTime T N 0 - c * |x|) * Real.exp (c * |x|) = 1 := by
        rw [trotterTime_zero, ← Real.exp_add]; ring_nf; exact Real.exp_zero
      have hC0_le : C₀ ≤ M₀ := by
        dsimp only [M₀]
        have he : 1 ≤ Real.exp (c ^ 2 * α * T / 2) := Real.one_le_exp (by positivity)
        nlinarith
      calc Real.exp (-β * trotterTime T N 0 - c * |x|) * ∫ om, U 0 (om, x) ^ 2 ∂μ
          ≤ Real.exp (-β * trotterTime T N 0 - c * |x|) * (C₀ * Real.exp (c * |x|)) :=
            mul_le_mul_of_nonneg_left (hU₀_bd x).2 (by positivity)
        _ = C₀ * (Real.exp (-β * trotterTime T N 0 - c * |x|) * Real.exp (c * |x|)) := by ring
        _ = C₀ := by rw [hexp_one, mul_one]
        _ ≤ M₀ + MN / 2 := by linarith
    · have htm_pos : 0 < trotterTime T N m := by
        rw [trotterTime_def]; exact mul_pos (Nat.cast_pos.mpr hm_pos) hdt_pos
      have htm_le : trotterTime T N m ≤ T := trotterTime_le_T hT hmT
      let P0 : Ω → ℝ := fun om ↦ lineHeatPropagator α (trotterTime T N m) (fun y ↦ U₀ (om, y)) x
      have hP0_st : MemLp P0 2 μ ∧ ∫ om, P0 om ^ 2 ∂μ ≤ (M₀ / 2) * Real.exp (c * |x|) := by
        have hst := trotter_stage1_step hα htm_pos hc hC₀ (t := 0) (σsq := 0)
          (M := fun _ ↦ (1 : ℝ)) measurable_const (fun _ _ _ ↦ indepFun_const_left 1 _)
          (fun _ ↦ ⟨memLp_const 1, by simp⟩) hU₀_m hU₀_bd x
        have hP0_eq : P0 = fun om ↦
            ∫ y : ℝ, lineHeatKernel α (trotterTime T N m) (x - y) * (1 * U₀ (om, y)) := by
          ext om; simp [P0, lineHeatPropagator_def]
        refine ⟨hP0_eq ▸ hst.1, ?_⟩
        rw [hP0_eq]
        refine hst.2.1.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
        rw [Real.exp_zero, mul_one]
        dsimp only [M₀]
        have he : Real.exp (c ^ 2 * α * trotterTime T N m / 2) ≤ Real.exp (c ^ 2 * α * T / 2) :=
          Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left htm_le (by positivity)) (by norm_num))
        nlinarith
      let φ₁ : ℝ → ℝ := fun u ↦ Real.exp ((lam / h) * u - σsq / 2) - 1
      have hφ₁_m : Measurable φ₁ :=
        (Real.continuous_exp.measurable.comp
          ((measurable_const.mul measurable_id).sub measurable_const)).sub measurable_const
      let A : ℕ → Fin (2 * (N + 1)) → Ω → ℝ := fun k j om ↦
        ∫ y in trotterCell T N j,
          lineHeatKernel α (trotterTime T N m - trotterTime T N k) (x - y) * U k (om, y)
      have hor := trotter_ortho_sum_sq hT hJ N m (fun k _ j ↦ hWcell_m k j)
        (fun k _ j ↦ hWcell_ae k j) hφ₁_m (v := 2 * σsq)
        (fun k _ j ↦ (hWick k j).2.2.2.1)
        (fun k _ j ↦ ⟨(hWick k j).1.sub (memLp_const 1),
          (hWick k j).2.2.2.2.1.trans_le (exp_sub_one_le_two_mul hσ_nn hσ1)⟩)
        (fun k _ j ↦ hA_meas m x k j)
        (fun k hk j ↦ (hA_sum_bd hmT hk x (by positivity) (hU_MN k (hk.le.trans hmT))).1 j)
      let Ssum : Ω → ℝ := fun om ↦
        ∑ k ∈ Finset.range m, ∑ j : Fin (2 * (N + 1)), φ₁ (Wcell k j om) * A k j om
      have hU_sq_le : ∫ om, U m (om, x) ^ 2 ∂μ ≤
          2 * (∫ om, P0 om ^ 2 ∂μ) + 2 * ∫ om, Ssum om ^ 2 ∂μ := by
        have h1_int : Integrable (fun om ↦ 2 * P0 om ^ 2) μ := hP0_st.1.integrable_sq.const_mul 2
        have h2_int : Integrable (fun om ↦ 2 * Ssum om ^ 2) μ := hor.1.integrable_sq.const_mul 2
        have hae_le : ∀ᵐ om ∂μ, U m (om, x) ^ 2 ≤ 2 * P0 om ^ 2 + 2 * Ssum om ^ 2 := by
          filter_upwards [hDuhamel m x hm_pos] with om hom
          have heq : U m (om, x) = P0 om + Ssum om := hom
          rw [heq]; nlinarith [sq_nonneg (P0 om - Ssum om)]
        calc ∫ om, U m (om, x) ^ 2 ∂μ
            ≤ ∫ om, (2 * P0 om ^ 2 + 2 * Ssum om ^ 2) ∂μ :=
              integral_mono_ae (hStage1 m x).1.integrable_sq (h1_int.add h2_int) hae_le
          _ = 2 * (∫ om, P0 om ^ 2 ∂μ) + 2 * ∫ om, Ssum om ^ 2 ∂μ := by
              rw [integral_add h1_int h2_int, integral_const_mul, integral_const_mul]
      have hSsum_bd : ∫ om, Ssum om ^ 2 ∂μ ≤
          (2 * lam ^ 2 * Kker * MN * Real.exp (c * |x|)) *
            ∑ k ∈ Finset.range m, Δt * (Real.exp (β * trotterTime T N k) /
              √(trotterTime T N m - trotterTime T N k)) := by
        calc ∫ om, Ssum om ^ 2 ∂μ
            ≤ 2 * σsq * ∑ k ∈ Finset.range m, ∑ j : Fin (2 * (N + 1)), ∫ om, A k j om ^ 2 ∂μ :=
              hor.2
          _ ≤ 2 * σsq * ∑ k ∈ Finset.range m,
                h * (MN * Real.exp (β * trotterTime T N k)) *
                  (Kker / √(trotterTime T N m - trotterTime T N k)) * Real.exp (c * |x|) := by
              refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k hk ↦ ?_) (by positivity)
              have hk_lt : k < m := Finset.mem_range.mp hk
              exact (hA_sum_bd hmT hk_lt x (by positivity) (hU_MN k (hk_lt.le.trans hmT))).2
          _ = (2 * lam ^ 2 * Kker * MN * Real.exp (c * |x|)) *
                ∑ k ∈ Finset.range m, Δt * (Real.exp (β * trotterTime T N k) /
                  √(trotterTime T N m - trotterTime T N k)) := by
              rw [Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              have hσh : σsq * h = lam ^ 2 * Δt := by
                dsimp only [σsq, h, Δt]; rw [trotterSigmaSq_def]
                rw [mul_assoc, ← sq, hh_sq]
              calc 2 * σsq * (h * (MN * Real.exp (β * trotterTime T N k)) *
                      (Kker / √(trotterTime T N m - trotterTime T N k)) * Real.exp (c * |x|))
                  = 2 * (σsq * h) * MN * Kker * Real.exp (c * |x|) *
                      (Real.exp (β * trotterTime T N k) /
                        √(trotterTime T N m - trotterTime T N k)) := by ring
                _ = 2 * (lam ^ 2 * Δt) * MN * Kker * Real.exp (c * |x|) *
                      (Real.exp (β * trotterTime T N k) /
                        √(trotterTime T N m - trotterTime T N k)) := by rw [hσh]
                _ = _ := by ring
      have hreidx : Real.exp (-β * trotterTime T N m) *
          ∑ k ∈ Finset.range m, Δt * (Real.exp (β * trotterTime T N k) /
            √(trotterTime T N m - trotterTime T N k)) ≤ 5 / √β := by
        rw [Finset.mul_sum]
        have hbij : ∑ k ∈ Finset.range m,
            Real.exp (-β * trotterTime T N m) * (Δt * (Real.exp (β * trotterTime T N k) /
              √(trotterTime T N m - trotterTime T N k))) =
            ∑ r ∈ Finset.Icc 1 m, Δt * (Real.exp (-β * ((r : ℝ) * Δt)) / √((r : ℝ) * Δt)) := by
          refine Finset.sum_bij (fun k _ ↦ m - k) ?_ ?_ ?_ ?_
          · intro k hk; rw [Finset.mem_range] at hk; rw [Finset.mem_Icc]; omega
          · intro k₁ hk₁ k₂ hk₂ heq
            rw [Finset.mem_range] at hk₁ hk₂; omega
          · intro r hr; rw [Finset.mem_Icc] at hr
            exact ⟨m - r, Finset.mem_range.mpr (by omega), by omega⟩
          · intro k hk
            have hkm : k ≤ m := (Finset.mem_range.mp hk).le
            rw [trotterTime_sub N m k hkm]
            have hexp : Real.exp (-β * trotterTime T N m) * Real.exp (β * trotterTime T N k) =
                Real.exp (-β * (((m - k : ℕ) : ℝ) * Δt)) := by
              rw [← Real.exp_add, ← trotterTime_sub N m k hkm]
              congr 1; ring
            calc Real.exp (-β * trotterTime T N m) *
                    (Δt * (Real.exp (β * trotterTime T N k) / √(((m - k : ℕ) : ℝ) * Δt)))
                = Δt * ((Real.exp (-β * trotterTime T N m) * Real.exp (β * trotterTime T N k)) /
                    √(((m - k : ℕ) : ℝ) * Δt)) := by ring
              _ = Δt * (Real.exp (-β * (((m - k : ℕ) : ℝ) * Δt)) /
                    √(((m - k : ℕ) : ℝ) * Δt)) := by rw [hexp]
        rw [hbij]
        exact trotter_riemann_sum_exp_inv_sqrt_le hdt_pos hβ_pos m
      have hfactor_half : 4 * lam ^ 2 * Kker * (5 / √β) ≤ 1 / 2 := by
        rw [hβ_sqrt]
        have hpos : 0 < 40 * lam ^ 2 * Kker + 1 := by positivity
        rw [mul_div_assoc', div_le_iff₀ hpos]
        have : 0 ≤ lam ^ 2 * Kker := by positivity
        linarith
      have hexp_split : Real.exp (-β * trotterTime T N m - c * |x|) * Real.exp (c * |x|) =
          Real.exp (-β * trotterTime T N m) := by
        rw [← Real.exp_add]; congr 1; ring
      have hexp_le1 : Real.exp (-β * trotterTime T N m) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith)
      calc Real.exp (-β * trotterTime T N m - c * |x|) * ∫ om, U m (om, x) ^ 2 ∂μ
          ≤ Real.exp (-β * trotterTime T N m - c * |x|) *
              (2 * ((M₀ / 2) * Real.exp (c * |x|)) +
                2 * ((2 * lam ^ 2 * Kker * MN * Real.exp (c * |x|)) *
                  ∑ k ∈ Finset.range m, Δt * (Real.exp (β * trotterTime T N k) /
                    √(trotterTime T N m - trotterTime T N k)))) := by
            refine mul_le_mul_of_nonneg_left (hU_sq_le.trans ?_) (by positivity)
            linarith [hP0_st.2, hSsum_bd]
        _ = M₀ * (Real.exp (-β * trotterTime T N m - c * |x|) * Real.exp (c * |x|)) +
              (4 * lam ^ 2 * Kker * MN) *
                ((Real.exp (-β * trotterTime T N m - c * |x|) * Real.exp (c * |x|)) *
                  ∑ k ∈ Finset.range m, Δt * (Real.exp (β * trotterTime T N k) /
                    √(trotterTime T N m - trotterTime T N k))) := by ring
        _ = M₀ * Real.exp (-β * trotterTime T N m) +
              (4 * lam ^ 2 * Kker * MN) *
                (Real.exp (-β * trotterTime T N m) *
                  ∑ k ∈ Finset.range m, Δt * (Real.exp (β * trotterTime T N k) /
                    √(trotterTime T N m - trotterTime T N k))) := by rw [hexp_split]
        _ ≤ M₀ * 1 + (4 * lam ^ 2 * Kker * MN) * (5 / √β) := by
            refine add_le_add (mul_le_mul_of_nonneg_left hexp_le1 (by positivity))
              (mul_le_mul_of_nonneg_left hreidx (by positivity))
        _ = M₀ + (4 * lam ^ 2 * Kker * (5 / √β)) * MN := by ring
        _ ≤ M₀ + (1 / 2) * MN := by gcongr
        _ = M₀ + MN / 2 := by ring
  have hMN_le : MN ≤ 2 * M₀ := by linarith
  have hUnif : ∀ k ≤ N + 1, ∀ x : ℝ, MemLp (fun om ↦ U k (om, x)) 2 μ ∧
      ∫ om, U k (om, x) ^ 2 ∂μ ≤ Cunif * Real.exp (c * |x|) := fun k hk x ↦ by
    refine ⟨(hStage1 k x).1, (hU_MN k hk x).trans ?_⟩
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    dsimp only [Cunif]
    have he : Real.exp (β * trotterTime T N k) ≤ Real.exp (β * T) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (trotterTime_le_T hT hk) hβ_pos.le)
    exact mul_le_mul hMN_le he (by positivity) (by positivity)
  -- Assemble the final tuple: Walsh mild decomposition + O(σ²) remainder bound
  refine ⟨U, fun k _ ↦ hU_meas k, fun k _ ↦ hU_nn k, hU_zero, hUnif, ?_⟩
  intro m hmT hm_pos x Hdisc
  let A : ℕ → Fin (2 * (N + 1)) → Ω → ℝ := fun k j om ↦
    ∫ y in trotterCell T N j,
      lineHeatKernel α (trotterTime T N m - trotterTime T N k) (x - y) * U k (om, y)
  have hA_lp : ∀ k < m, ∀ j : Fin (2 * (N + 1)), MemLp (A k j) 2 μ := fun k hk j ↦
    (hA_sum_bd hmT hk x (by positivity : 0 ≤ Cunif) fun y ↦ (hUnif k (hk.le.trans hmT) y).2).1 j
  let Hkj : ℕ → Fin (2 * (N + 1)) → ℝ × ℝ → Ω → ℝ := fun k j z om ↦
    trotterKernel T N k j z * ((lam / h) * A k j om)
  have hHkj_pred : ∀ k ∈ Finset.range m, ∀ j : Fin (2 * (N + 1)),
      IsLinePredictableWalshIntegrand μ ℱ T (Hkj k j) := fun k hk j ↦ by
    have hk_lt : k < m := Finset.mem_range.mp hk
    exact isLinePredictableWalshIntegrand_of_L2_mul_L2 (trotterTime_nonneg hT N k)
      (by rw [trotterTime_succ]; linarith [hdt_pos])
      (trotterTime_le_T hT (by omega))
      (trotterKernel_memLp T N k j) (fun _ hz ↦ trotterKernel_eq_zero_of_notMem_Ioc N k j hz)
      (Y := fun om ↦ (lam / h) * A k j om)
      ((@measurable_const ℝ Ω inferInstance (ℱ (trotterTime T N k)) (lam / h)).mul
        (hA_meas m x k j)) ((hA_lp k hk_lt j).const_mul _)
  have hHdisc_eq : Hdisc = ∑ k ∈ Finset.range m, ∑ j : Fin (2 * (N + 1)), Hkj k j := by
    ext z om; simp [Hdisc, Hkj, A, h]
  have hHdisc_pred : IsLinePredictableWalshIntegrand μ ℱ T Hdisc := by
    rw [hHdisc_eq]
    exact IsLinePredictableWalshIntegrand.finset_sum _ fun k hk ↦
      IsLinePredictableWalshIntegrand.finset_sum _ fun j _ ↦ hHkj_pred k hk j
  have hJ_Hdisc : J Hdisc =ᵐ[μ] fun om ↦
      ∑ k ∈ Finset.range m, ∑ j : Fin (2 * (N + 1)), Gcell k j om * A k j om := by
    rw [hHdisc_eq]
    have hsum1 := hJ.map_finset_sum (Finset.range m) (H := fun k ↦ ∑ j : Fin (2 * (N + 1)), Hkj k j)
      (fun k hk ↦ IsLinePredictableWalshIntegrand.finset_sum _ fun j _ ↦ hHkj_pred k hk j)
    have hsum2 : ∀ k ∈ Finset.range m, J (∑ j : Fin (2 * (N + 1)), Hkj k j) =ᵐ[μ]
        fun om ↦ ∑ j : Fin (2 * (N + 1)), J (Hkj k j) om := fun k hk ↦
      hJ.map_finset_sum Finset.univ fun j _ ↦ hHkj_pred k hk j
    have hterm : ∀ k ∈ Finset.range m, ∀ j : Fin (2 * (N + 1)),
        J (Hkj k j) =ᵐ[μ] fun om ↦ Gcell k j om * A k j om := fun k hk j ↦ by
      have hk_lt : k < m := Finset.mem_range.mp hk
      have hmul := hJ.mul_L2_ae_eq (trotterTime_nonneg hT N k)
        (by rw [trotterTime_succ]; linarith [hdt_pos])
        (trotterTime_le_T hT (by omega))
        (trotterKernel_memLp T N k j) (fun _ hz ↦ trotterKernel_eq_zero_of_notMem_Ioc N k j hz)
        (Y := fun om ↦ (lam / h) * A k j om)
        ((@measurable_const ℝ Ω inferInstance (ℱ (trotterTime T N k)) (lam / h)).mul
          (hA_meas m x k j)) ((hA_lp k hk_lt j).const_mul _)
      filter_upwards [hmul, hWcell_ae k j] with om h1 h2
      have h1' : J (Hkj k j) om = ((lam / h) * A k j om) * W (trotterKernel T N k j) om := h1
      dsimp only [Gcell]; rw [h1', h2]; ring
    have hall2 : ∀ᵐ om ∂μ, ∀ k ∈ Finset.range m,
        J (∑ j : Fin (2 * (N + 1)), Hkj k j) om = ∑ j : Fin (2 * (N + 1)), J (Hkj k j) om :=
      (ae_ball_iff (Finset.countable_toSet _)).mpr hsum2
    have hall3 : ∀ᵐ om ∂μ, ∀ k ∈ Finset.range m, ∀ j : Fin (2 * (N + 1)),
        J (Hkj k j) om = Gcell k j om * A k j om :=
      (ae_ball_iff (Finset.countable_toSet _)).mpr fun k hk ↦ ae_all_iff.mpr fun j ↦ hterm k hk j
    filter_upwards [hsum1, hall2, hall3] with om h1 h2 h3
    have h1' : J (∑ k ∈ Finset.range m, ∑ j : Fin (2 * (N + 1)), Hkj k j) om =
        ∑ k ∈ Finset.range m, J (∑ j : Fin (2 * (N + 1)), Hkj k j) om := h1
    rw [h1']
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [h2 k hk]
    exact Finset.sum_congr rfl fun j _ ↦ h3 k hk j
  -- Remainder term and O(σ²) L2 bound
  let φ₂ : ℝ → ℝ := fun u ↦ Real.exp ((lam / h) * u - σsq / 2) - 1 - (lam / h) * u
  have hφ₂_m : Measurable φ₂ :=
    ((Real.continuous_exp.measurable.comp
      ((measurable_const.mul measurable_id).sub measurable_const)).sub measurable_const).sub
      (measurable_const.mul measurable_id)
  let Rem : Ω → ℝ := fun om ↦
    ∑ k ∈ Finset.range m, ∑ j : Fin (2 * (N + 1)), φ₂ (Wcell k j om) * A k j om
  have hor_rem := trotter_ortho_sum_sq hT hJ N m (fun k _ j ↦ hWcell_m k j)
    (fun k _ j ↦ hWcell_ae k j) hφ₂_m (v := σsq ^ 2)
    (fun k _ j ↦ (hWick k j).2.2.2.2.2.1)
    (fun k _ j ↦ ⟨((hWick k j).1.sub (memLp_const 1)).sub (hG_law k j).hasGaussianLaw.memLp_two,
      (hWick k j).2.2.2.2.2.2.trans_le (exp_sub_one_sub_le_sq hσ_nn hσ1)⟩)
    (fun k _ j ↦ hA_meas m x k j) hA_lp
  have hRem_bd : ∫ om, Rem om ^ 2 ∂μ ≤ Crem * σsq * Real.exp (c * |x|) := by
    have hriem : ∑ k ∈ Finset.range m, Δt / √(trotterTime T N m - trotterTime T N k) ≤ 2 * √T := by
      have hbij : ∑ k ∈ Finset.range m, Δt / √(trotterTime T N m - trotterTime T N k) =
          ∑ r ∈ Finset.Icc 1 m, Δt / √((r : ℝ) * Δt) := by
        refine Finset.sum_bij (fun k _ ↦ m - k) ?_ ?_ ?_ ?_
        · intro k hk; rw [Finset.mem_range] at hk; rw [Finset.mem_Icc]; omega
        · intro k₁ hk₁ k₂ hk₂ heq; rw [Finset.mem_range] at hk₁ hk₂; omega
        · intro r hr; rw [Finset.mem_Icc] at hr
          exact ⟨m - r, Finset.mem_range.mpr (by omega), by omega⟩
        · intro k hk; rw [trotterTime_sub N m k (Finset.mem_range.mp hk).le]
      rw [hbij]
      calc ∑ r ∈ Finset.Icc 1 m, Δt / √((r : ℝ) * Δt)
          ≤ 2 * √((m : ℝ) * Δt) := trotter_riemann_sum_inv_sqrt_le hdt_pos m
        _ ≤ 2 * √T := mul_le_mul_of_nonneg_left
            (Real.sqrt_le_sqrt (trotterTime_le_T hT hmT)) (by norm_num)
    have hσh : σsq ^ 2 * h = σsq * lam ^ 2 * Δt := by
      dsimp only [σsq, h, Δt]; rw [trotterSigmaSq_def]
      calc (lam ^ 2 * trotterH T N) ^ 2 * trotterH T N
          = (lam ^ 2 * trotterH T N) * lam ^ 2 * trotterH T N ^ 2 := by ring
        _ = (lam ^ 2 * trotterH T N) * lam ^ 2 * trotterDt T N := by rw [hh_sq]
    calc ∫ om, Rem om ^ 2 ∂μ
        ≤ σsq ^ 2 * ∑ k ∈ Finset.range m, ∑ j : Fin (2 * (N + 1)), ∫ om, A k j om ^ 2 ∂μ :=
          hor_rem.2
      _ ≤ σsq ^ 2 * ∑ k ∈ Finset.range m,
            h * Cunif * (Kker / √(trotterTime T N m - trotterTime T N k)) * Real.exp (c * |x|) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k hk ↦ ?_) (sq_nonneg _)
          have hk_lt : k < m := Finset.mem_range.mp hk
          exact (hA_sum_bd hmT hk_lt x (by positivity) fun y ↦ (hUnif k (hk_lt.le.trans hmT) y).2).2
      _ = (lam ^ 2 * Cunif * Kker * σsq * Real.exp (c * |x|)) *
            ∑ k ∈ Finset.range m, Δt / √(trotterTime T N m - trotterTime T N k) := by
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          calc σsq ^ 2 * (h * Cunif * (Kker / √(trotterTime T N m - trotterTime T N k)) *
                  Real.exp (c * |x|))
              = (σsq ^ 2 * h) * Cunif * Kker * Real.exp (c * |x|) /
                  √(trotterTime T N m - trotterTime T N k) := by ring
            _ = (σsq * lam ^ 2 * Δt) * Cunif * Kker * Real.exp (c * |x|) /
                  √(trotterTime T N m - trotterTime T N k) := by rw [hσh]
            _ = _ := by ring
      _ ≤ (lam ^ 2 * Cunif * Kker * σsq * Real.exp (c * |x|)) * (2 * √T) :=
          mul_le_mul_of_nonneg_left hriem (by positivity)
      _ = Crem * σsq * Real.exp (c * |x|) := by dsimp only [Crem]; ring
  refine ⟨Rem, hHdisc_pred, hor_rem.1, hRem_bd, ?_⟩
  filter_upwards [hDuhamel m x hm_pos, hJ_Hdisc] with om hduh hJd
  rw [hduh, hJd, add_assoc]
  congr 1
  dsimp only [Rem, φ₂, Ecell, Gcell, A]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

end TrotterScheme

end ProbabilityTheory
