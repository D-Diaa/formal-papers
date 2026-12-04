module

public import PaperLib.Probability.SingularSPDE.KpzColeHopf.SheKernelLimit
public import PaperLib.Probability.SingularSPDE.KpzColeHopf.SheChaosTightness
public import PaperLib.Probability.SingularSPDE.KpzColeHopf.MildShe
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# Uniform Convergence in Probability for the Mollified 1D Multiplicative SHE

This module proves that the classical solutions `classicalHeatSol (ξEps ε om) c_ε (w₀Eps ε)` of
the renormalized mollified 1D multiplicative SHE on $[0, T] \times \mathbb{T}^1$ converge
uniformly in probability as $\varepsilon \downarrow 0$ to the canonical mild Itô–Walsh solution
`mildTorusSheSol hW hT hw₀`.

Main results:

* `tendsto_lintegral_classicalHeatSol_sub_mildTorusSheSol`: pointwise $L^2(\mu)$ convergence for
  smooth initial data via Wiener chaos orthogonality and `tendsto_toLp_sheApproxChaosKernel`.
* `exists_lintegral_mildTorusSheSol_sub_pow48_le`: $L^{48}$ ($\beta = 3$) space-time increment
  bound for `mildTorusSheSol` with smooth initial data.
* `tendsto_measure_exists_classicalHeatSol_sub_mildTorusSheSol_ge_of_contDiff`: uniform
  convergence in probability on $[0, T] \times \mathbb{T}^1$ for fixed smooth initial data.
* `measure_exists_mildTorusSheSol_sub_heatFlow_ge_le`: explicit $L^{16}$ Kolmogorov supremum
  deviation bound for `mildTorusSheSol` around `torusHeatFlow1D` on any slab $[0, \Delta]$ with
  $0 < \Delta \le T$, uniform in the white noise `W`.
* `tendsto_measure_exists_classicalHeatSol_sub_mildTorusSheSol_ge`: full uniform convergence in
  probability for arbitrary continuous initial data $w_0 \in C(\mathbb{T}^1, \mathbb{R})$ and
  smooth uniform approximations $w_0^\varepsilon \to w_0$.
-/

open Filter MeasureTheory Set Topology UnitAddTorus
open scoped ENNReal NNReal ContDiff RealInnerProductSpace

namespace ProbabilityTheory.KpzColeHopf

section PointwiseL2

/-- Hilbert-space Parseval identity for the difference of two $L^2(\mu)$ Wiener chaos series
built from `orderedWienerIntegral`. -/
private lemma hasSum_norm_sub_sq_of_hasSum_orderedWienerIntegral
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {W : (ℝ × UnitAddTorus (Fin 1) → ℝ) → Ω → ℝ} (hW : IsTorusSpaceTimeWhiteNoise 1 μ W)
    (f g : ∀ n : ℕ, Lp ℝ 2 (orderedSimplexMeasure n)) (X Y : Lp ℝ 2 μ)
    (hX : HasSum (fun n ↦ orderedWienerIntegral hW n (f n)) X)
    (hY : HasSum (fun n ↦ orderedWienerIntegral hW n (g n)) Y) :
    HasSum (fun n : ℕ ↦ ‖f n - g n‖ ^ 2) (‖X - Y‖ ^ 2) := by
  have hXY : HasSum (fun n ↦ orderedWienerIntegral hW n (f n - g n)) (X - Y) := by
    have hsub := hX.sub hY
    have heq : (fun n ↦ orderedWienerIntegral hW n (f n) - orderedWienerIntegral hW n (g n)) =
        fun n ↦ orderedWienerIntegral hW n (f n - g n) :=
      funext fun n ↦ (map_sub (orderedWienerIntegral hW n) (f n) (g n)).symm
    rwa [heq] at hsub
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun _ ↦ sq_nonneg _)]
  have htend : Tendsto
      (fun N : ℕ ↦ ‖∑ n ∈ Finset.range N, orderedWienerIntegral hW n (f n - g n)‖ ^ 2)
      atTop (𝓝 (‖X - Y‖ ^ 2)) :=
    ((continuous_norm.pow 2).continuousAt.tendsto).comp hXY.tendsto_sum_nat
  refine htend.congr fun N ↦ ?_
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  rw [inner_sum, Finset.sum_eq_single n]
  · rw [real_inner_self_eq_norm_sq, LinearIsometry.norm_map]
  · intro m _ hmn
    exact orderedWienerIntegral_inner_eq_zero_of_ne hW hmn.symm (f n - g n) (f m - g m)
  · intro hnot; exact absurd hn hnot

private lemma lintegral_enorm_sq_eq_ofReal_norm_sq {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (Z : Lp ℝ 2 μ) :
    ∫⁻ om, ‖(Z : Ω → ℝ) om‖ₑ ^ (2 : ℝ) ∂μ = ENNReal.ofReal (‖Z‖ ^ 2) := by
  have h2_ne0 : (2 : ℝ≥0∞) ≠ 0 := by norm_num
  have h2_top : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num
  have hlt : eLpNorm (Z : Ω → ℝ) 2 μ ≠ ⊤ := (Lp.eLpNorm_lt_top Z).ne
  have hnorm : ‖Z‖ = (eLpNorm (Z : Ω → ℝ) 2 μ).toReal := Lp.norm_def Z
  have h2toReal : (2 : ℝ≥0∞).toReal = (2 : ℝ) := by norm_num
  have hrpow : (eLpNorm (Z : Ω → ℝ) 2 μ) ^ (2 : ℝ) =
      ∫⁻ om, ‖(Z : Ω → ℝ) om‖ₑ ^ (2 : ℝ) ∂μ := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal h2_ne0 h2_top (Lp.aestronglyMeasurable Z),
      h2toReal, ← ENNReal.rpow_mul, one_div_mul_cancel (by norm_num : (2 : ℝ) ≠ 0),
      ENNReal.rpow_one]
  rw [← hrpow, hnorm, ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hlt]
  have h2nat : (2 : ℝ) = ((2 : ℕ) : ℝ) := by norm_num
  rw [h2nat, ENNReal.rpow_natCast]

private lemma summable_rpow_half_div_rpow_factorial {R : ℝ} (hR : 0 ≤ R) :
    Summable fun n : ℕ ↦ R ^ ((n : ℝ) / 2) / (n.factorial : ℝ) ^ (1 / 4 : ℝ) :=
  (summable_pow_div_rpow_factorial (Real.sqrt R)).congr fun n ↦ by
    congr 1; rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (R ^ (1 / 2 : ℝ)) n, ← Real.rpow_mul hR]
    congr 1; ring

private lemma summable_sq_of_summable_nonneg {a : ℕ → ℝ} (ha_nn : ∀ n, 0 ≤ a n)
    (ha : Summable a) : Summable fun n ↦ a n ^ 2 := by
  have h0 : Tendsto a atTop (𝓝 0) := ha.tendsto_atTop_zero
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp h0 1 zero_lt_one
  refine (summable_nat_add_iff N).mp ?_
  refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun n ↦ ?_)
    ((summable_nat_add_iff N).mpr ha)
  have hlt : a (n + N) < 1 := by
    have h1 := hN (n + N) (Nat.le_add_left N n)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (ha_nn _)] at h1
    exact h1
  rw [sq]
  exact mul_le_of_le_one_left (ha_nn _) hlt.le

/-- **Pointwise $L^2(\mu)$ convergence** of the renormalized mollified classical SHE solution to
`mildTorusSheSol` for smooth initial data $w_0$. -/
public theorem tendsto_lintegral_classicalHeatSol_sub_mildTorusSheSol
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {W : (ℝ × UnitAddTorus (Fin 1) → ℝ) → Ω → ℝ} (hW : IsTorusSpaceTimeWhiteNoise 1 μ W)
    {ρ : ℝ × (Fin 1 → ℝ) → ℝ} (hρ : IsSpatiallyEvenMollifier 1 ρ)
    {T : ℝ} (hT : 0 < T) {w₀ : UnitAddTorus (Fin 1) → ℝ}
    (hw₀ : ContDiff ℝ ∞ fun y : Fin 1 → ℝ ↦ w₀ (torusQuotient 1 y))
    (ξEps : ℝ → Ω → ℝ × UnitAddTorus (Fin 1) → ℝ)
    (hξ : ∀ ε ∈ Ioc (0 : ℝ) 1, IsSmoothMollifiedWhiteNoiseFor 1 μ W ρ ε (ξEps ε))
    (z : Icc (0 : ℝ) T × UnitAddTorus (Fin 1)) :
    let hw₀_c : Continuous w₀ :=
      (isOpenQuotientMap_torusQuotient 1).isQuotientMap.continuous_iff.mpr hw₀.continuous
    Tendsto
      (fun ε : ℝ ↦
        ∫⁻ om, ‖classicalHeatSol (ξEps ε om) (kpzCounterterm (kpzC0 ρ) (kpzC1 ρ) ε) w₀
            (z.1.1, z.2) - mildTorusSheSol hW hT hw₀_c om z‖ₑ ^ (2 : ℝ) ∂μ)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  intro hw₀_c
  obtain ⟨M₀, hM₀⟩ := isCompact_univ.exists_bound_of_continuousOn hw₀_c.continuousOn
  let M : ℝ := max 0 M₀
  have hM_nn : 0 ≤ M := le_max_left 0 M₀
  have hM : ∀ y, |w₀ y| ≤ M := fun y ↦
    (Real.norm_eq_abs (w₀ y) ▸ hM₀ y (mem_univ y)).trans (le_max_right 0 M₀)
  obtain ⟨C_a, R_a, hCa_nn, hRa_nn, hbd_a⟩ := exists_norm_toLp_sheApproxChaosKernel_le hρ hT.le
  let g_eps : ℝ → ∀ n : ℕ, Lp ℝ 2 (orderedSimplexMeasure n) := fun ε n ↦
    (memLp_sheApproxChaosKernel hρ.1 ε z.1.2.1 hw₀_c z.2 n).toLp
      (sheApproxChaosKernel ρ ε w₀ n z.1.1 z.2)
  let g_lim : ∀ n : ℕ, Lp ℝ 2 (orderedSimplexMeasure n) := fun n ↦
    (memLp_sheChaosKernel hw₀_c hT.le z.1.2.1 z.1.2.2 z.2 n).toLp
      (sheChaosKernel w₀ z.1.1 z.2 n)
  let B : ℕ → ℝ := fun n ↦
    2 * ((M * C_a * R_a ^ n / (n.factorial : ℝ) ^ (1 / 4 : ℝ)) ^ 2 +
      (M * (sheChaosBase T * Real.sqrt T) ^ ((n : ℝ) / 2) /
        (n.factorial : ℝ) ^ (1 / 4 : ℝ)) ^ 2)
  have hB_nn : ∀ n, 0 ≤ B n := fun n ↦ by
    dsimp only [B]; positivity
  have hB_summ : Summable B := by
    have h1 : Summable fun n : ℕ ↦ (M * C_a * R_a ^ n / (n.factorial : ℝ) ^ (1 / 4 : ℝ)) ^ 2 := by
      refine summable_sq_of_summable_nonneg (fun n ↦ by positivity) ?_
      have hs := (summable_pow_div_rpow_factorial R_a).mul_left (M * C_a)
      exact hs.congr fun n ↦ by ring
    have h2 : Summable fun n : ℕ ↦
        (M * (sheChaosBase T * Real.sqrt T) ^ ((n : ℝ) / 2) /
          (n.factorial : ℝ) ^ (1 / 4 : ℝ)) ^ 2 := by
      refine summable_sq_of_summable_nonneg (fun n ↦ by
          have := sheChaosBase_pos T; positivity) ?_
      have hs := (summable_rpow_half_div_rpow_factorial
        (mul_nonneg (sheChaosBase_pos T).le (Real.sqrt_nonneg T))).mul_left M
      exact hs.congr fun n ↦ by ring
    exact (h1.add h2).mul_left 2
  have hdom : ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ n : ℕ, ‖g_eps ε n - g_lim n‖ ^ 2 ≤ B n := fun ε hε n ↦ by
    have ha : ‖g_eps ε n‖ ≤ M * C_a * R_a ^ n / (n.factorial : ℝ) ^ (1 / 4 : ℝ) :=
      hbd_a ε hε z.1.1 z.1.2 z.2 hw₀_c hM_nn hM n
    have hb : ‖g_lim n‖ ≤ M * (sheChaosBase T * Real.sqrt T) ^ ((n : ℝ) / 2) /
        (n.factorial : ℝ) ^ (1 / 4 : ℝ) := by
      refine (norm_toLp_sheChaosKernel_le hw₀_c hM_nn hM hT.le z.1.2.1 z.1.2.2 z.2 n).trans ?_
      refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hM_nn) (by positivity)
      exact Real.rpow_le_rpow (mul_nonneg (sheChaosBase_pos T).le (Real.sqrt_nonneg _))
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt z.1.2.2) (sheChaosBase_pos T).le)
        (by positivity)
    have htri : ‖g_eps ε n - g_lim n‖ ≤ ‖g_eps ε n‖ + ‖g_lim n‖ := norm_sub_le _ _
    have hsq1 : ‖g_eps ε n - g_lim n‖ ^ 2 ≤ 2 * (‖g_eps ε n‖ ^ 2 + ‖g_lim n‖ ^ 2) := by
      nlinarith [sq_nonneg (‖g_eps ε n‖ - ‖g_lim n‖), norm_nonneg (g_eps ε n - g_lim n)]
    have ha2 : ‖g_eps ε n‖ ^ 2 ≤ (M * C_a * R_a ^ n / (n.factorial : ℝ) ^ (1 / 4 : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) ha 2
    have hb2 : ‖g_lim n‖ ^ 2 ≤ (M * (sheChaosBase T * Real.sqrt T) ^ ((n : ℝ) / 2) /
        (n.factorial : ℝ) ^ (1 / 4 : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hb 2
    dsimp only [B]
    linarith
  have htsum_tend : Tendsto (fun ε : ℝ ↦ ∑' n : ℕ, ‖g_eps ε n - g_lim n‖ ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro η hη
    have htail_t : Tendsto (fun N : ℕ ↦ ∑' n : ℕ, B (n + N)) atTop (𝓝 0) := by
      have h1 := hB_summ.hasSum.tendsto_sum_nat
      have h2 : Tendsto (fun N : ℕ ↦ (∑' n, B n) - ∑ n ∈ Finset.range N, B n) atTop (𝓝 0) := by
        simpa only [sub_self] using (tendsto_const_nhds (x := ∑' n, B n)).sub h1
      refine h2.congr fun N ↦ ?_
      rw [← hB_summ.sum_add_tsum_nat_add N, add_sub_cancel_left]
    obtain ⟨N, hN⟩ := (htail_t.eventually (gt_mem_nhds (half_pos hη))).exists
    have hfin_t : Tendsto
        (fun ε : ℝ ↦ ∑ n ∈ Finset.range N, ‖g_eps ε n - g_lim n‖ ^ 2)
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hterm : ∀ n : ℕ, Tendsto (fun ε : ℝ ↦ ‖g_eps ε n - g_lim n‖ ^ 2)
          (𝓝[>] (0 : ℝ)) (𝓝 0) := fun n ↦ by
        have hn := tendsto_toLp_sheApproxChaosKernel hρ hT.le z.1.2.1 z.1.2.2 hw₀_c z.2 n
        simpa only [zero_pow (by norm_num : 2 ≠ 0)] using hn.pow 2
      have haux : ∀ k : ℕ, Tendsto
          (fun ε : ℝ ↦ ∑ n ∈ Finset.range k, ‖g_eps ε n - g_lim n‖ ^ 2)
          (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        intro k
        induction k with
        | zero => simp only [Finset.range_zero, Finset.sum_empty]; exact tendsto_const_nhds
        | succ m ih =>
          simp only [Finset.sum_range_succ]
          simpa only [add_zero] using ih.add (hterm m)
      exact haux N
    filter_upwards [Ioc_mem_nhdsGT zero_lt_one,
      hfin_t.eventually (gt_mem_nhds (half_pos hη))] with ε hε hfin
    have hs_eps : Summable fun n : ℕ ↦ ‖g_eps ε n - g_lim n‖ ^ 2 :=
      Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (hdom ε hε) hB_summ
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg fun _ ↦ sq_nonneg _),
      ← hs_eps.sum_add_tsum_nat_add N]
    have htail_le : ∑' n : ℕ, ‖g_eps ε (n + N) - g_lim (n + N)‖ ^ 2 ≤ ∑' n : ℕ, B (n + N) :=
      Summable.tsum_le_tsum (fun n ↦ hdom ε hε (n + N))
        ((summable_nat_add_iff N).mpr hs_eps) ((summable_nat_add_iff N).mpr hB_summ)
    linarith
  have hofReal_tend : Tendsto (fun ε : ℝ ↦ ENNReal.ofReal (∑' n : ℕ, ‖g_eps ε n - g_lim n‖ ^ 2))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal htsum_tend
  refine hofReal_tend.congr' ?_
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with ε hε
  obtain ⟨hmem_eps, hsum_eps⟩ := classicalHeatSol_memLp_and_hasSum_orderedWienerIntegral
    hW hρ hε.1 (hξ ε hε) hw₀ z.1.2.1 z.2
  let X : Lp ℝ 2 μ := hmem_eps.toLp _
  let Y : Lp ℝ 2 μ := ∑' n : ℕ, sheChaosTerm hW hw₀_c hT.le z.1.2.1 z.1.2.2 z.2 n
  have hsum_Y : HasSum (fun n : ℕ ↦ orderedWienerIntegral hW n (g_lim n)) Y :=
    (summable_sheChaosTerm hW hw₀_c hT.le z.1.2.1 z.1.2.2 z.2).hasSum.congr_fun fun n ↦
      (sheChaosTerm_def hW hw₀_c hT.le z.1.2.1 z.1.2.2 z.2 n).symm
  have hparseval := hasSum_norm_sub_sq_of_hasSum_orderedWienerIntegral hW
    (g_eps ε) g_lim X Y hsum_eps hsum_Y
  rw [hparseval.tsum_eq, ← lintegral_enorm_sq_eq_ofReal_norm_sq (X - Y)]
  refine lintegral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub X Y, hmem_eps.coeFn_toLp,
    mildTorusSheSol_ae_eq_tsum hW hT hw₀_c z] with om hsub hX_ae hY_ae
  rw [hsub, Pi.sub_apply, hX_ae, ← hY_ae]

end PointwiseL2

section MildL48Tightness

private lemma abs_torusHeatFlow1D_sub_squareMap_le {T : ℝ} (hT : 0 < T)
    {w₀ : UnitAddTorus (Fin 1) → ℝ}
    (hw₀ : ContDiff ℝ ∞ fun y : Fin 1 → ℝ ↦ w₀ (torusQuotient 1 y)) :
    ∃ K₀ : ℝ, 0 ≤ K₀ ∧ ∀ a b : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1,
      let za := squareMap T hT.le a
      let zb := squareMap T hT.le b
      |torusHeatFlow1D w₀ za.1.1 za.2 - torusHeatFlow1D w₀ zb.1.1 zb.2| ≤
        K₀ * squareDist a b ^ (1 / 4 : ℝ) := by
  have hw₀_c : Continuous w₀ :=
    (isOpenQuotientMap_torusQuotient 1).isQuotientMap.continuous_iff.mpr hw₀.continuous
  obtain ⟨L₀, hL₀_nn, hLip⟩ := exists_lipschitz_of_contDiff_torus hw₀
  refine ⟨L₀ * (1 + Real.sqrt (2 * T)), by positivity, fun a b ↦ ?_⟩
  intro za zb
  have hsd_nn : 0 ≤ squareDist a b := squareDist_nonneg a b
  have hsd_le1 : squareDist a b ≤ 1 := squareDist_le_one a b
  have hsd_ge_self : squareDist a b ≤ squareDist a b ^ (1 / 4 : ℝ) := by
    rcases eq_or_lt_of_le hsd_nn with h0 | hpos
    · rw [← h0, Real.zero_rpow (by norm_num)]
    · simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_ge hpos hsd_le1 (by norm_num : (1 / 4 : ℝ) ≤ 1)
  have hsd_half_le : squareDist a b ^ (1 / 2 : ℝ) ≤ squareDist a b ^ (1 / 4 : ℝ) := by
    rcases eq_or_lt_of_le hsd_nn with h0 | hpos
    · rw [← h0, Real.zero_rpow (by norm_num), Real.zero_rpow (by norm_num)]
    · exact Real.rpow_le_rpow_of_exponent_ge hpos hsd_le1 (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2)
  have hbm_int : ∀ (t : ℝ) (x : UnitAddTorus (Fin 1)),
      Integrable (fun om ↦ w₀ (torusBM x t om)) stdWienerInfinitePi := fun t x ↦ by
    obtain ⟨M₀, hM₀⟩ := isCompact_univ.exists_bound_of_continuousOn hw₀_c.continuousOn
    exact Integrable.of_bound
      (hw₀_c.measurable.comp (measurable_torusBM x t)).aestronglyMeasurable (max 0 M₀)
      (.of_forall fun om ↦ (hM₀ _ (mem_univ _)).trans (le_max_right 0 M₀))
  have hsp : |torusHeatFlow1D w₀ za.1.1 za.2 - torusHeatFlow1D w₀ za.1.1 zb.2| ≤
      L₀ * squareDist a b ^ (1 / 4 : ℝ) := by
    rw [← integral_torusBM_eq_torusHeatFlow1D za.1.2.1 hw₀_c za.2,
      ← integral_torusBM_eq_torusHeatFlow1D za.1.2.1 hw₀_c zb.2,
      ← integral_sub (hbm_int za.1.1 za.2) (hbm_int za.1.1 zb.2)]
    have hpt : ∀ om, |w₀ (torusBM za.2 za.1.1 om) - w₀ (torusBM zb.2 za.1.1 om)| ≤
        L₀ * |a.2.1 - b.2.1| := fun om ↦ by
      have hshift : torusBM za.2 za.1.1 om =
          torusBM zb.2 za.1.1 om + torusQuotient 1 fun _ ↦ a.2.1 - b.2.1 := by
        simp only [torusBM_apply, za, zb, squareMap_snd]
        rw [add_right_comm, ← torusQuotient_add]
        congr 1; congr 1; ext _; ring
      rw [hshift]
      exact hLip _ _
    have hnorm : |∫ om, (w₀ (torusBM za.2 za.1.1 om) - w₀ (torusBM zb.2 za.1.1 om))
        ∂stdWienerInfinitePi| ≤ L₀ * |a.2.1 - b.2.1| := by
      have h1 := norm_integral_le_integral_norm (μ := stdWienerInfinitePi)
        (fun om ↦ w₀ (torusBM za.2 za.1.1 om) - w₀ (torusBM zb.2 za.1.1 om))
      rw [Real.norm_eq_abs] at h1
      refine h1.trans ((integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _)
        (integrable_const _) (.of_forall fun om ↦ Real.norm_eq_abs _ ▸ hpt om)).trans ?_)
      rw [integral_const, probReal_univ, one_smul]
    have hx_le : |a.2.1 - b.2.1| ≤ squareDist a b := by
      rw [squareDist_eq]; exact le_max_right _ _
    exact hnorm.trans (mul_le_mul_of_nonneg_left (hx_le.trans hsd_ge_self) hL₀_nn)
  have htm : |torusHeatFlow1D w₀ za.1.1 zb.2 - torusHeatFlow1D w₀ zb.1.1 zb.2| ≤
      L₀ * Real.sqrt (2 * T) * squareDist a b ^ (1 / 4 : ℝ) := by
    rw [← integral_torusBM_eq_torusHeatFlow1D za.1.2.1 hw₀_c zb.2,
      ← integral_torusBM_eq_torusHeatFlow1D zb.1.2.1 hw₀_c zb.2,
      ← integral_sub (hbm_int za.1.1 zb.2) (hbm_int zb.1.1 zb.2)]
    let dB : (ℕ → C(unitInterval, ℝ)) → ℝ := fun om ↦
      gluedWienerProcess za.1.1.toNNReal om - gluedWienerProcess zb.1.1.toNNReal om
    have hdB_m : Measurable dB :=
      (measurable_gluedWienerProcess _).sub (measurable_gluedWienerProcess _)
    have hdB_sq : Integrable (fun om ↦ dB om ^ 2) stdWienerInfinitePi ∧
        ∫ om, dB om ^ 2 ∂stdWienerInfinitePi = |za.1.1 - zb.1.1| := by
      rcases le_total za.1.1 zb.1.1 with hle | hle
      · obtain ⟨hi, heq⟩ := integral_gluedWienerProcess_sub_sq za.1.2.1 hle
        have hsq_eq : (fun om ↦ dB om ^ 2) = fun om ↦
            (gluedWienerProcess zb.1.1.toNNReal om - gluedWienerProcess za.1.1.toNNReal om) ^ 2 :=
          funext fun om ↦ by dsimp only [dB]; ring
        rw [hsq_eq, abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]
        exact ⟨hi, heq⟩
      · obtain ⟨hi, heq⟩ := integral_gluedWienerProcess_sub_sq zb.1.2.1 hle
        rw [abs_of_nonneg (sub_nonneg.mpr hle)]
        exact ⟨hi, heq⟩
    have hdB_lp : MemLp (fun om ↦ |dB om|) 2 stdWienerInfinitePi := by
      have h_am : AEStronglyMeasurable (fun om ↦ |dB om|) stdWienerInfinitePi :=
        (continuous_abs.measurable.comp hdB_m).aestronglyMeasurable
      rw [memLp_two_iff_integrable_sq h_am]
      simpa only [sq_abs] using hdB_sq.1
    have hdB_int : Integrable (fun om ↦ |dB om|) stdWienerInfinitePi := hdB_lp.integrable one_le_two
    have hdB_le : ∫ om, |dB om| ∂stdWienerInfinitePi ≤ Real.sqrt |za.1.1 - zb.1.1| := by
      have hcs := integral_mul_le_sqrt_mul_sqrt (fun om ↦ abs_nonneg (dB om))
        (fun _ ↦ zero_le_one) hdB_lp (memLp_const 1)
      simp only [mul_one, sq_abs, one_pow, integral_const, probReal_univ, one_smul,
        Real.sqrt_one] at hcs
      rwa [hdB_sq.2] at hcs
    have hpt : ∀ om, |w₀ (torusBM zb.2 za.1.1 om) - w₀ (torusBM zb.2 zb.1.1 om)| ≤
        L₀ * Real.sqrt 2 * |dB om| := fun om ↦ by
      have hshift : torusBM zb.2 za.1.1 om =
          torusBM zb.2 zb.1.1 om + torusQuotient 1 fun _ ↦ Real.sqrt 2 * dB om := by
        simp only [torusBM_apply, dB]
        rw [add_assoc, ← torusQuotient_add]
        congr 1; congr 1; ext _; simp only [Pi.add_apply]; ring
      rw [hshift]
      refine (hLip _ _).trans_eq ?_
      rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg 2), mul_assoc]
    have hnorm : |∫ om, (w₀ (torusBM zb.2 za.1.1 om) - w₀ (torusBM zb.2 zb.1.1 om))
        ∂stdWienerInfinitePi| ≤ L₀ * Real.sqrt 2 * Real.sqrt |za.1.1 - zb.1.1| := by
      have h1 := norm_integral_le_integral_norm (μ := stdWienerInfinitePi)
        (fun om ↦ w₀ (torusBM zb.2 za.1.1 om) - w₀ (torusBM zb.2 zb.1.1 om))
      rw [Real.norm_eq_abs] at h1
      refine h1.trans ((integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _)
        (hdB_int.const_mul (L₀ * Real.sqrt 2))
        (.of_forall fun om ↦ by dsimp only; rw [Real.norm_eq_abs]; exact hpt om)).trans ?_)
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left hdB_le (by positivity)
    have hdt : |za.1.1 - zb.1.1| ≤ T * squareDist a b := by
      have hsub : za.1.1 - zb.1.1 = T * (a.1.1 - b.1.1) := by
        simp only [za, zb, squareMap_fst]; ring
      rw [hsub, abs_mul, abs_of_pos hT]
      exact mul_le_mul_of_nonneg_left (by rw [squareDist_eq]; exact le_max_left _ _) hT.le
    have hsqrt_le : Real.sqrt 2 * Real.sqrt |za.1.1 - zb.1.1| ≤
        Real.sqrt (2 * T) * squareDist a b ^ (1 / 4 : ℝ) := by
      calc Real.sqrt 2 * Real.sqrt |za.1.1 - zb.1.1|
          ≤ Real.sqrt 2 * Real.sqrt (T * squareDist a b) :=
            mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hdt) (Real.sqrt_nonneg 2)
        _ = Real.sqrt (2 * T) * squareDist a b ^ (1 / 2 : ℝ) := by
            rw [Real.sqrt_mul hT.le, ← mul_assoc, ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2),
              Real.sqrt_eq_rpow (squareDist a b)]
        _ ≤ Real.sqrt (2 * T) * squareDist a b ^ (1 / 4 : ℝ) :=
            mul_le_mul_of_nonneg_left hsd_half_le (Real.sqrt_nonneg _)
    calc |∫ om, (w₀ (torusBM zb.2 za.1.1 om) - w₀ (torusBM zb.2 zb.1.1 om)) ∂stdWienerInfinitePi|
        ≤ L₀ * (Real.sqrt 2 * Real.sqrt |za.1.1 - zb.1.1|) := by linarith
      _ ≤ L₀ * (Real.sqrt (2 * T) * squareDist a b ^ (1 / 4 : ℝ)) :=
          mul_le_mul_of_nonneg_left hsqrt_le hL₀_nn
      _ = L₀ * Real.sqrt (2 * T) * squareDist a b ^ (1 / 4 : ℝ) := by ring
  calc |torusHeatFlow1D w₀ za.1.1 za.2 - torusHeatFlow1D w₀ zb.1.1 zb.2|
      ≤ |torusHeatFlow1D w₀ za.1.1 za.2 - torusHeatFlow1D w₀ za.1.1 zb.2| +
          |torusHeatFlow1D w₀ za.1.1 zb.2 - torusHeatFlow1D w₀ zb.1.1 zb.2| :=
        abs_sub_le _ _ _
    _ ≤ L₀ * squareDist a b ^ (1 / 4 : ℝ) +
          L₀ * Real.sqrt (2 * T) * squareDist a b ^ (1 / 4 : ℝ) := add_le_add hsp htm
    _ = L₀ * (1 + Real.sqrt (2 * T)) * squareDist a b ^ (1 / 4 : ℝ) := by ring

private lemma lintegral_pow48_le_of_eLpNorm_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → ℝ} (hf : AEStronglyMeasurable f μ) {R : ℝ} (hR : 0 ≤ R)
    (hbd : eLpNorm f (48 : ℕ) μ ≤ ENNReal.ofReal R) :
    ∫⁻ om, ‖f om‖ₑ ^ (48 : ℝ) ∂μ ≤ ENNReal.ofReal (R ^ (48 : ℕ)) := by
  have h48_ne0 : ((48 : ℕ) : ℝ≥0∞) ≠ 0 := by norm_num
  have h48_top : ((48 : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top 48
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal h48_ne0 h48_top hf, ENNReal.toReal_natCast] at hbd
  have hcast : ((48 : ℕ) : ℝ) = (48 : ℝ) := by norm_num
  rw [hcast] at hbd
  have hr := ENNReal.rpow_le_rpow hbd (by norm_num : (0 : ℝ) ≤ 48)
  rw [← ENNReal.rpow_mul, one_div_mul_cancel (by norm_num : (48 : ℝ) ≠ 0), ENNReal.rpow_one,
    ENNReal.ofReal_rpow_of_nonneg hR (by norm_num : (0 : ℝ) ≤ 48), ← hcast,
    Real.rpow_natCast] at hr
  exact hr

/-- **$L^{48}$ ($\beta = 3$) space-time increment bound for `mildTorusSheSol`** with smooth
initial data $w_0$, matching the exponent in `exists_lintegral_classicalHeatSol_sub_pow48_le`. -/
public theorem exists_lintegral_mildTorusSheSol_sub_pow48_le
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {W : (ℝ × UnitAddTorus (Fin 1) → ℝ) → Ω → ℝ} (hW : IsTorusSpaceTimeWhiteNoise 1 μ W)
    {T : ℝ} (hT : 0 < T) {w₀ : UnitAddTorus (Fin 1) → ℝ}
    (hw₀ : ContDiff ℝ ∞ fun y : Fin 1 → ℝ ↦ w₀ (torusQuotient 1 y)) :
    let hw₀_c : Continuous w₀ :=
      (isOpenQuotientMap_torusQuotient 1).isQuotientMap.continuous_iff.mpr hw₀.continuous
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a b : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1,
      ∫⁻ om, ‖mildTorusSheSol hW hT hw₀_c om (squareMap T hT.le a) -
          mildTorusSheSol hW hT hw₀_c om (squareMap T hT.le b)‖ₑ ^ (48 : ℝ) ∂μ ≤
        ENNReal.ofReal (C * squareDist a b ^ (3 : ℝ)) := by
  intro hw₀_c
  obtain ⟨M₀, hM₀⟩ := isCompact_univ.exists_bound_of_continuousOn hw₀_c.continuousOn
  let M : ℝ := max 0 M₀
  have hM_nn : 0 ≤ M := le_max_left 0 M₀
  have hM : ∀ y, |w₀ y| ≤ M := fun y ↦
    (Real.norm_eq_abs (w₀ y) ▸ hM₀ y (mem_univ y)).trans (le_max_right 0 M₀)
  obtain ⟨K₀, hK₀_nn, hK₀⟩ := abs_torusHeatFlow1D_sub_squareMap_le hT hw₀
  let C₁ : ℝ := Real.sqrt 47 * M *
    (Real.sqrt 32 * T ^ (1 / 8 : ℝ) + Real.sqrt (3 + Real.sqrt T) * T ^ (1 / 4 : ℝ))
  have hC₁_nn : 0 ≤ C₁ := by dsimp only [C₁]; positivity
  have hbase_nn : 0 ≤ 47 * sheChaosBase T * Real.sqrt T := by
    have := sheChaosBase_pos T; positivity
  have hsumm_base : Summable fun n : ℕ ↦
      (47 * sheChaosBase T * Real.sqrt T) ^ ((n : ℝ) / 2) / (n.factorial : ℝ) ^ (1 / 4 : ℝ) :=
    summable_rpow_half_div_rpow_factorial hbase_nn
  let S : ℝ := ∑' n : ℕ,
    (47 * sheChaosBase T * Real.sqrt T) ^ ((n : ℝ) / 2) / (n.factorial : ℝ) ^ (1 / 4 : ℝ)
  have hS_nn : 0 ≤ S := tsum_nonneg fun n ↦ by positivity
  let K : ℝ := K₀ + C₁ * S
  have hK_nn : 0 ≤ K := by dsimp only [K]; positivity
  refine ⟨K ^ (48 : ℕ), by positivity, fun a b ↦ ?_⟩
  let za := squareMap T hT.le a
  let zb := squareMap T hT.le b
  let Xa : Lp ℝ 2 μ := ∑' n : ℕ, sheChaosTerm hW hw₀_c hT.le za.1.2.1 za.1.2.2 za.2 n
  let Xb : Lp ℝ 2 μ := ∑' n : ℕ, sheChaosTerm hW hw₀_c hT.le zb.1.2.1 zb.1.2.2 zb.2 n
  let diffK : ∀ n : ℕ, Lp ℝ 2 (orderedSimplexMeasure n) := fun n ↦
    (memLp_sheChaosKernel hw₀_c hT.le za.1.2.1 za.1.2.2 za.2 n).toLp _ -
    (memLp_sheChaosKernel hw₀_c hT.le zb.1.2.1 zb.1.2.2 zb.2 n).toLp _
  have hsum_diff : HasSum (fun n ↦ orderedWienerIntegral hW n (diffK n)) (Xa - Xb) := by
    have hsub := (summable_sheChaosTerm hW hw₀_c hT.le za.1.2.1 za.1.2.2 za.2).hasSum.sub
      (summable_sheChaosTerm hW hw₀_c hT.le zb.1.2.1 zb.1.2.2 zb.2).hasSum
    refine hsub.congr_fun fun n ↦ ?_
    dsimp only [diffK]
    rw [sheChaosTerm_def, sheChaosTerm_def, map_sub]
  have hnorm0 : ‖diffK 0‖ ≤ K₀ * squareDist a b ^ (1 / 4 : ℝ) := by
    have hsq : ‖diffK 0‖ ^ 2 =
        (torusHeatFlow1D w₀ za.1.1 za.2 - torusHeatFlow1D w₀ zb.1.1 zb.2) ^ 2 := by
      have hmem_sub := (memLp_sheChaosKernel hw₀_c hT.le za.1.2.1 za.1.2.2 za.2 0).sub
        (memLp_sheChaosKernel hw₀_c hT.le zb.1.2.1 zb.1.2.2 zb.2 0)
      have heq_toLp : diffK 0 = hmem_sub.toLp _ := by
        apply Lp.ext
        filter_upwards [Lp.coeFn_sub
            ((memLp_sheChaosKernel hw₀_c hT.le za.1.2.1 za.1.2.2 za.2 0).toLp _)
            ((memLp_sheChaosKernel hw₀_c hT.le zb.1.2.1 zb.1.2.2 zb.2 0).toLp _),
          (memLp_sheChaosKernel hw₀_c hT.le za.1.2.1 za.1.2.2 za.2 0).coeFn_toLp,
          (memLp_sheChaosKernel hw₀_c hT.le zb.1.2.1 zb.1.2.2 zb.2 0).coeFn_toLp,
          hmem_sub.coeFn_toLp] with z h1 h2 h3 h4
        rw [h1, Pi.sub_apply, h2, h3, h4, Pi.sub_apply]
      rw [heq_toLp, norm_sq_toLp_eq_integral_sq hmem_sub]
      have hpt : ∀ z : Fin 0 → ℝ × UnitAddTorus (Fin 1),
          (sheChaosKernel w₀ za.1.1 za.2 0 z - sheChaosKernel w₀ zb.1.1 zb.2 0 z) ^ 2 =
          (torusHeatFlow1D w₀ za.1.1 za.2 - torusHeatFlow1D w₀ zb.1.1 zb.2) ^ 2 := fun z ↦ by
        simp only [sheChaosKernel_zero]
      simp_rw [Pi.sub_apply, hpt]
      rw [integral_const]
      have hmeas0 : (orderedSimplexMeasure 0).real univ = 1 := by
        have hc : MemLp (fun _ : Fin 0 → ℝ × UnitAddTorus (Fin 1) ↦ (1 : ℝ)) 2
            (orderedSimplexMeasure 0) := by
          have := memLp_sheChaosKernel (continuous_const (y := (1 : ℝ))) hT.le le_rfl hT.le 0 0
          exact this.ae_eq (.of_forall fun z ↦ by rw [sheChaosKernel_zero, torusHeatFlow1D_const])
        have hnorm1 : ‖hc.toLp _‖ = 1 := by
          rw [← LinearIsometry.norm_map (orderedWienerIntegral hW 0)]
          have : IsProbabilityMeasure μ := hW.isProbabilityMeasure
          have hsq1 : ‖orderedWienerIntegral hW 0 (hc.toLp _)‖ ^ 2 = 1 := by
            rw [← real_inner_self_eq_norm_sq, L2.inner_def]
            have hae := orderedWienerIntegral_zero_const hW 1 hc
            rw [integral_congr_ae (g := fun _ ↦ (1 : ℝ)) (hae.mono fun om hom ↦ by simp [hom]),
              integral_const, probReal_univ, one_smul]
          nlinarith [norm_nonneg (orderedWienerIntegral hW 0 (hc.toLp _))]
        have hsq1 := norm_sq_toLp_eq_integral_sq hc
        rw [hnorm1, one_pow] at hsq1
        simpa only [one_pow, integral_const, smul_eq_mul, mul_one] using hsq1.symm
      rw [hmeas0, one_smul]
    have habs : ‖diffK 0‖ = |torusHeatFlow1D w₀ za.1.1 za.2 - torusHeatFlow1D w₀ zb.1.1 zb.2| := by
      have h1 := congrArg Real.sqrt hsq
      rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq_eq_abs] at h1
    rw [habs]
    exact hK₀ a b
  have hterm_succ : ∀ n : ℕ,
      (2 * (24 : ℕ) - 1 : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2) * ‖diffK (n + 1)‖ ≤
        C₁ * ((47 * sheChaosBase T * Real.sqrt T) ^ ((n : ℝ) / 2) /
          (n.factorial : ℝ) ^ (1 / 4 : ℝ)) * squareDist a b ^ (1 / 4 : ℝ) := fun n ↦ by
    have h47 : (2 * (24 : ℕ) - 1 : ℝ) = 47 := by norm_num
    rw [h47]
    have hbd := norm_toLp_sheChaosKernel_sub_squareMap_le hw₀_c hM_nn hM hT le_rfl a b n
    have hpow : (47 : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2) =
        Real.sqrt 47 * (47 : ℝ) ^ ((n : ℝ) / 2) := by
      rw [Nat.cast_add, Nat.cast_one, add_div, Real.rpow_add (by norm_num : (0 : ℝ) < 47),
        ← Real.sqrt_eq_rpow, mul_comm]
    have hmul_pow : (47 : ℝ) ^ ((n : ℝ) / 2) *
        (sheChaosBase T * Real.sqrt T) ^ ((n : ℝ) / 2) =
        (47 * sheChaosBase T * Real.sqrt T) ^ ((n : ℝ) / 2) := by
      rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 47)
        (mul_nonneg (sheChaosBase_pos T).le (Real.sqrt_nonneg T)), mul_assoc]
    calc (47 : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2) * ‖diffK (n + 1)‖
        ≤ (47 : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2) *
          (M * (Real.sqrt 32 * T ^ (1 / 8 : ℝ) + Real.sqrt (3 + Real.sqrt T) * T ^ (1 / 4 : ℝ)) *
            ((sheChaosBase T * Real.sqrt T) ^ ((n : ℝ) / 2) / (n.factorial : ℝ) ^ (1 / 4 : ℝ)) *
            squareDist a b ^ (1 / 4 : ℝ)) :=
          mul_le_mul_of_nonneg_left hbd (by positivity)
      _ = C₁ * ((47 * sheChaosBase T * Real.sqrt T) ^ ((n : ℝ) / 2) /
            (n.factorial : ℝ) ^ (1 / 4 : ℝ)) * squareDist a b ^ (1 / 4 : ℝ) := by
          dsimp only [C₁]; rw [hpow, ← hmul_pow]; ring
  let major : ℕ → ℝ
    | 0 => K₀ * squareDist a b ^ (1 / 4 : ℝ)
    | n + 1 => C₁ * ((47 * sheChaosBase T * Real.sqrt T) ^ ((n : ℝ) / 2) /
        (n.factorial : ℝ) ^ (1 / 4 : ℝ)) * squareDist a b ^ (1 / 4 : ℝ)
  have hmajor_summ : Summable major := by
    rw [← summable_nat_add_iff 1]
    have hs := (hsumm_base.mul_left C₁).mul_right (squareDist a b ^ (1 / 4 : ℝ))
    exact hs.congr fun n ↦ rfl
  have hmajor_le : ∀ n : ℕ, (2 * (24 : ℕ) - 1 : ℝ) ^ ((n : ℝ) / 2) * ‖diffK n‖ ≤ major n := by
    rintro (_ | n)
    · simpa only [Nat.cast_zero, zero_div, Real.rpow_zero, one_mul, major] using hnorm0
    · exact hterm_succ n
  have hsumm_w : Summable fun n : ℕ ↦ (2 * (24 : ℕ) - 1 : ℝ) ^ ((n : ℝ) / 2) * ‖diffK n‖ :=
    Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (Real.rpow_nonneg (by norm_num) _)
      (norm_nonneg _)) hmajor_le hmajor_summ
  have htsum_le : ∑' n : ℕ, (2 * (24 : ℕ) - 1 : ℝ) ^ ((n : ℝ) / 2) * ‖diffK n‖ ≤
      K * squareDist a b ^ (1 / 4 : ℝ) := by
    refine (Summable.tsum_le_tsum hmajor_le hsumm_w hmajor_summ).trans_eq ?_
    rw [hmajor_summ.tsum_eq_zero_add]
    dsimp only [major, K, S]
    rw [tsum_mul_right, tsum_mul_left]
    ring
  have hhyp := chaos_series_memLp_two_mul hW 24 (by norm_num) diffK (Xa - Xb) hsum_diff hsumm_w
  have heLp_le : eLpNorm ((Xa - Xb : Lp ℝ 2 μ) : Ω → ℝ) (48 : ℕ) μ ≤
      ENNReal.ofReal (K * squareDist a b ^ (1 / 4 : ℝ)) := by
    have h48 : 2 * 24 = 48 := by norm_num
    rw [← h48]
    exact hhyp.2.1.trans (ENNReal.ofReal_le_ofReal htsum_le)
  have hlint_X := lintegral_pow48_le_of_eLpNorm_le (Lp.aestronglyMeasurable _)
    (mul_nonneg hK_nn (Real.rpow_nonneg (squareDist_nonneg a b) _)) heLp_le
  have hpow_le : (K * squareDist a b ^ (1 / 4 : ℝ)) ^ (48 : ℕ) ≤
      K ^ (48 : ℕ) * squareDist a b ^ (3 : ℝ) := by
    rw [mul_pow, ← Real.rpow_natCast (_ ^ (1 / 4 : ℝ)) 48,
      ← Real.rpow_mul (squareDist_nonneg a b)]
    have hexp : (1 / 4 : ℝ) * (48 : ℕ) = 12 := by norm_num
    rw [hexp]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rcases eq_or_lt_of_le (squareDist_nonneg a b) with h0 | hpos
    · rw [← h0, Real.zero_rpow (by norm_num), Real.zero_rpow (by norm_num)]
    · exact Real.rpow_le_rpow_of_exponent_ge hpos (squareDist_le_one a b) (by norm_num)
  have hcongr : ∫⁻ om, ‖mildTorusSheSol hW hT hw₀_c om za -
        mildTorusSheSol hW hT hw₀_c om zb‖ₑ ^ (48 : ℝ) ∂μ =
      ∫⁻ om, ‖((Xa - Xb : Lp ℝ 2 μ) : Ω → ℝ) om‖ₑ ^ (48 : ℝ) ∂μ := by
    refine lintegral_congr_ae ?_
    filter_upwards [mildTorusSheSol_ae_eq_tsum hW hT hw₀_c za,
      mildTorusSheSol_ae_eq_tsum hW hT hw₀_c zb, Lp.coeFn_sub Xa Xb] with om ha hb hsub
    rw [hsub, Pi.sub_apply, ha, hb]
  rw [hcongr]
  exact hlint_X.trans (ENNReal.ofReal_le_ofReal hpow_le)

end MildL48Tightness

section SmoothUniformConvergence

private noncomputable def classicalHeatSolCont {Ω : Type*} {T : ℝ}
    (ξ : Ω → ℝ × UnitAddTorus (Fin 1) → ℝ) (c : ℝ) (w₀ : UnitAddTorus (Fin 1) → ℝ) (om : Ω) :
    C(Icc (0 : ℝ) T × UnitAddTorus (Fin 1), ℝ) := by
  classical
  exact if h : Continuous fun z : Icc (0 : ℝ) T × UnitAddTorus (Fin 1) ↦
      classicalHeatSol (ξ om) c w₀ (z.1.1, z.2)
    then ⟨fun z ↦ classicalHeatSol (ξ om) c w₀ (z.1.1, z.2), h⟩
    else 0

private lemma classicalHeatSolCont_ae_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {W : (ℝ × UnitAddTorus (Fin 1) → ℝ) → Ω → ℝ} {ρ : ℝ × (Fin 1 → ℝ) → ℝ} {ε : ℝ}
    {ξ : Ω → ℝ × UnitAddTorus (Fin 1) → ℝ}
    (hξ : IsSmoothMollifiedWhiteNoiseFor 1 μ W ρ ε ξ)
    (c : ℝ) {w₀ : UnitAddTorus (Fin 1) → ℝ}
    (hw₀ : ContDiff ℝ ∞ fun y : Fin 1 → ℝ ↦ w₀ (torusQuotient 1 y)) (T : ℝ) :
    ∀ᵐ om ∂μ, ∀ z : Icc (0 : ℝ) T × UnitAddTorus (Fin 1),
      classicalHeatSolCont ξ c w₀ om z = classicalHeatSol (ξ om) c w₀ (z.1.1, z.2) := by
  filter_upwards [hξ.1] with om hξ_om
  have hcont : Continuous fun z : Icc (0 : ℝ) T × UnitAddTorus (Fin 1) ↦
      classicalHeatSol (ξ om) c w₀ (z.1.1, z.2) := by
    have hsol := isClassicalLinearHeatSolution_classicalHeatSol hξ_om c hw₀ T
    exact hsol.1.comp_continuous (continuous_subtype_val.prodMap continuous_id)
      fun z ↦ ⟨z.1.2, mem_univ _⟩
  intro z
  dsimp only [classicalHeatSolCont]
  split_ifs
  rfl

/-- **Uniform convergence in probability on $[0, T] \times \mathbb{T}^1$ for smooth initial data**:
combining pointwise $L^2(\mu)$ convergence with uniform $L^{48}$ ($\beta = 3$) increment bounds
via `tendsto_measure_exists_sub_ge_of_L2_and_inc`. -/
public theorem tendsto_measure_exists_classicalHeatSol_sub_mildTorusSheSol_ge_of_contDiff
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {W : (ℝ × UnitAddTorus (Fin 1) → ℝ) → Ω → ℝ} (hW : IsTorusSpaceTimeWhiteNoise 1 μ W)
    {ρ : ℝ × (Fin 1 → ℝ) → ℝ} (hρ : IsSpatiallyEvenMollifier 1 ρ)
    {T : ℝ} (hT : 0 < T) {w₀ : UnitAddTorus (Fin 1) → ℝ}
    (hw₀ : ContDiff ℝ ∞ fun y : Fin 1 → ℝ ↦ w₀ (torusQuotient 1 y))
    (ξEps : ℝ → Ω → ℝ × UnitAddTorus (Fin 1) → ℝ)
    (hξ : ∀ ε ∈ Ioc (0 : ℝ) 1, IsSmoothMollifiedWhiteNoiseFor 1 μ W ρ ε (ξEps ε))
    {δ : ℝ} (hδ : 0 < δ) :
    let hw₀_c : Continuous w₀ :=
      (isOpenQuotientMap_torusQuotient 1).isQuotientMap.continuous_iff.mpr hw₀.continuous
    Tendsto
      (fun ε : ℝ ↦ μ {om : Ω | ∃ z : Icc (0 : ℝ) T × UnitAddTorus (Fin 1),
        δ ≤ |classicalHeatSol (ξEps ε om) (kpzCounterterm (kpzC0 ρ) (kpzC1 ρ) ε) w₀
            (z.1.1, z.2) - mildTorusSheSol hW hT hw₀_c om z|})
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  intro hw₀_c
  let wEps : ℝ → Ω → C(Icc (0 : ℝ) T × UnitAddTorus (Fin 1), ℝ) := fun ε ↦
    classicalHeatSolCont (ξEps ε) (kpzCounterterm (kpzC0 ρ) (kpzC1 ρ) ε) w₀
  let w := mildTorusSheSol hW hT hw₀_c
  obtain ⟨C_eps, hCeps_nn, hinc_eps0⟩ :=
    exists_lintegral_classicalHeatSol_sub_pow48_le hW hρ hT hw₀
  obtain ⟨C_w, hCw_nn, hinc_w0⟩ := exists_lintegral_mildTorusSheSol_sub_pow48_le hW hT hw₀
  let C : ℝ := max C_eps C_w
  have hC_nn : 0 ≤ C := le_trans hCeps_nn (le_max_left _ _)
  have hmeas_w : ∀ z, AEStronglyMeasurable (fun om ↦ w om z) μ := fun z ↦
    (measurable_mildTorusSheSol hW hT hw₀_c z).aestronglyMeasurable
  have hinc_w : ∀ a b : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1,
      ∫⁻ om, ‖w om (squareMap T hT.le a) - w om (squareMap T hT.le b)‖ₑ ^ ((48 : ℕ) : ℝ) ∂μ ≤
        ENNReal.ofReal (C * squareDist a b ^ (3 : ℝ)) := fun a b ↦ by
    have hcast : ((48 : ℕ) : ℝ) = (48 : ℝ) := by norm_num
    rw [hcast]
    exact (hinc_w0 a b).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (le_max_right _ _) (Real.rpow_nonneg (squareDist_nonneg a b) _)))
  have hmeas_eps : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ z, AEStronglyMeasurable (fun om ↦ wEps ε om z) μ := by
    filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with ε hε z
    obtain ⟨hmem, _⟩ := classicalHeatSol_memLp_and_hasSum_orderedWienerIntegral
      hW hρ hε.1 (hξ ε hε) hw₀ z.1.2.1 z.2
    exact hmem.aestronglyMeasurable.congr
      ((classicalHeatSolCont_ae_eq (hξ ε hε) (kpzCounterterm (kpzC0 ρ) (kpzC1 ρ) ε) hw₀ T).mono
        fun om hom ↦ (hom z).symm)
  have hinc_eps : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ a b : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1,
      ∫⁻ om, ‖wEps ε om (squareMap T hT.le a) -
          wEps ε om (squareMap T hT.le b)‖ₑ ^ ((48 : ℕ) : ℝ) ∂μ ≤
        ENNReal.ofReal (C * squareDist a b ^ (3 : ℝ)) := by
    filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with ε hε a b
    have hcast : ((48 : ℕ) : ℝ) = (48 : ℝ) := by norm_num
    rw [hcast]
    have hcongr : ∫⁻ om, ‖wEps ε om (squareMap T hT.le a) -
          wEps ε om (squareMap T hT.le b)‖ₑ ^ (48 : ℝ) ∂μ =
        ∫⁻ om, ‖classicalHeatSol (ξEps ε om) (kpzCounterterm (kpzC0 ρ) (kpzC1 ρ) ε) w₀
            ((squareMap T hT.le a).1.1, (squareMap T hT.le a).2) -
          classicalHeatSol (ξEps ε om) (kpzCounterterm (kpzC0 ρ) (kpzC1 ρ) ε) w₀
            ((squareMap T hT.le b).1.1, (squareMap T hT.le b).2)‖ₑ ^ (48 : ℝ) ∂μ :=
      lintegral_congr_ae
        ((classicalHeatSolCont_ae_eq (hξ ε hε) (kpzCounterterm (kpzC0 ρ) (kpzC1 ρ) ε) hw₀ T).mono
          fun om hom ↦ by dsimp only [wEps]; rw [hom _, hom _])
    rw [hcongr]
    exact (hinc_eps0 ε hε (hξ ε hε) a b).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (Real.rpow_nonneg (squareDist_nonneg a b) _)))
  have hL2 : ∀ z : Icc (0 : ℝ) T × UnitAddTorus (Fin 1),
      Tendsto (fun ε : ℝ ↦ ∫⁻ om, ‖wEps ε om z - w om z‖ₑ ^ (2 : ℝ) ∂μ)
        (𝓝[>] (0 : ℝ)) (𝓝 0) := fun z ↦ by
    refine (tendsto_lintegral_classicalHeatSol_sub_mildTorusSheSol hW hρ hT hw₀ ξEps hξ z).congr' ?_
    filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with ε hε
    exact lintegral_congr_ae
      ((classicalHeatSolCont_ae_eq (hξ ε hε) (kpzCounterterm (kpzC0 ρ) (kpzC1 ρ) ε) hw₀ T).mono
        fun om hom ↦ by dsimp only [wEps, w]; rw [hom z])
  have hcont_tend := tendsto_measure_exists_sub_ge_of_L2_and_inc hT wEps w (p := 48) (by norm_num)
    (β := 3) (by norm_num) hC_nn hmeas_w hinc_w hmeas_eps hinc_eps hL2 δ hδ
  refine hcont_tend.congr' ?_
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with ε hε
  have hae := classicalHeatSolCont_ae_eq (hξ ε hε)
    (kpzCounterterm (kpzC0 ρ) (kpzC1 ρ) ε) hw₀ T
  refine measure_congr ?_
  filter_upwards [hae] with om hom
  change (∃ z, δ ≤ |wEps ε om z - w om z|) ↔
    (∃ z, δ ≤ |classicalHeatSol (ξEps ε om) (kpzCounterterm (kpzC0 ρ) (kpzC1 ρ) ε) w₀
      (z.1.1, z.2) - w om z|)
  exact exists_congr fun z ↦ by rw [hom z]

end SmoothUniformConvergence

section GeneralInitialDatum

private lemma torusFunLaplacian_add {f g : UnitAddTorus (Fin 1) → ℝ}
    (hf : ContDiff ℝ ∞ fun y : Fin 1 → ℝ ↦ f (torusQuotient 1 y))
    (hg : ContDiff ℝ ∞ fun y : Fin 1 → ℝ ↦ g (torusQuotient 1 y))
    (x : UnitAddTorus (Fin 1)) :
    torusFunLaplacian (fun y ↦ f y + g y) x =
      torusFunLaplacian f x + torusFunLaplacian g x := by
  have h1d : ∀ {h : UnitAddTorus (Fin 1) → ℝ},
      (ContDiff ℝ ∞ fun y : Fin 1 → ℝ ↦ h (torusQuotient 1 y)) →
      ContDiff ℝ ∞ fun r : ℝ ↦ h (torusQuotient 1 fun _ ↦ r) := fun hh ↦
    hh.comp (contDiff_pi.mpr fun _ ↦ contDiff_id)
  have hf1 : ContDiff ℝ ∞ fun r : ℝ ↦ f (torusQuotient 1 fun _ ↦ r) := h1d hf
  have hg1 : ContDiff ℝ ∞ fun r : ℝ ↦ g (torusQuotient 1 fun _ ↦ r) := h1d hg
  have hx : x = torusQuotient 1 fun _ ↦ torusLift x 0 := by
    ext i
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    simpa only [torusQuotient_apply] using congrFun (torusQuotient_torusLift x).symm (0 : Fin 1)
  rw [torusFunLaplacian_eq_torusIterDeriv_two (hf1.add hg1) x,
    torusFunLaplacian_eq_torusIterDeriv_two hf1 x,
    torusFunLaplacian_eq_torusIterDeriv_two hg1 x, hx,
    torusIterDeriv_torusQuotient, torusIterDeriv_torusQuotient, torusIterDeriv_torusQuotient]
  set r := torusLift x 0
  have hd1 : deriv (fun u : ℝ ↦ f (torusQuotient 1 fun _ ↦ u) + g (torusQuotient 1 fun _ ↦ u)) =
      fun u ↦ deriv (fun v : ℝ ↦ f (torusQuotient 1 fun _ ↦ v)) u +
        deriv (fun v : ℝ ↦ g (torusQuotient 1 fun _ ↦ v)) u :=
    funext fun u ↦ deriv_add (hf1.differentiable (by simp) u) (hg1.differentiable (by simp) u)
  rw [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_succ, iteratedDeriv_one,
    iteratedDeriv_succ, iteratedDeriv_one, hd1]
  exact deriv_add ((contDiff_infty_iff_deriv.mp hf1).2.differentiable (by simp) r)
    ((contDiff_infty_iff_deriv.mp hg1).2.differentiable (by simp) r)

/-- Monotonicity of `classicalHeatSol` with respect to the smooth initial datum. -/
public lemma classicalHeatSol_mono {ξ : ℝ × UnitAddTorus (Fin 1) → ℝ}
    (hξ : ContDiff ℝ ∞ fun z : ℝ × (Fin 1 → ℝ) ↦ ξ (z.1, torusQuotient 1 z.2))
    (c : ℝ) {w₁ w₂ : UnitAddTorus (Fin 1) → ℝ}
    (hw₁ : ContDiff ℝ ∞ fun y : Fin 1 → ℝ ↦ w₁ (torusQuotient 1 y))
    (hw₂ : ContDiff ℝ ∞ fun y : Fin 1 → ℝ ↦ w₂ (torusQuotient 1 y))
    (hle : ∀ y, w₁ y ≤ w₂ y) {t : ℝ} (ht : 0 ≤ t) (x : UnitAddTorus (Fin 1)) :
    classicalHeatSol ξ c w₁ (t, x) ≤ classicalHeatSol ξ c w₂ (t, x) := by
  have hξ_c : Continuous ξ :=
    (IsOpenQuotientMap.id.prodMap
      (isOpenQuotientMap_torusQuotient 1)).isQuotientMap.continuous_iff.mpr hξ.continuous
  exact isClassicalLinearHeatSolution_mono ht hξ_c.continuousOn
    (isClassicalLinearHeatSolution_classicalHeatSol hξ c hw₁ t)
    (isClassicalLinearHeatSolution_classicalHeatSol hξ c hw₂ t)
    hle t ⟨ht, le_rfl⟩ x

/-- Scalar linearity of `classicalHeatSol` in the smooth initial datum. -/
public lemma classicalHeatSol_const_mul {ξ : ℝ × UnitAddTorus (Fin 1) → ℝ}
    (hξ : ContDiff ℝ ∞ fun z : ℝ × (Fin 1 → ℝ) ↦ ξ (z.1, torusQuotient 1 z.2))
    (c a : ℝ) {w₀ : UnitAddTorus (Fin 1) → ℝ}
    (hw₀ : ContDiff ℝ ∞ fun y : Fin 1 → ℝ ↦ w₀ (torusQuotient 1 y))
    {t : ℝ} (ht : 0 ≤ t) (x : UnitAddTorus (Fin 1)) :
    classicalHeatSol ξ c (fun y ↦ a * w₀ y) (t, x) = a * classicalHeatSol ξ c w₀ (t, x) := by
  rw [classicalHeatSol_eq_feynmanKac hξ c (contDiff_const.mul hw₀) ht x,
    classicalHeatSol_eq_feynmanKac hξ c hw₀ ht x, ← integral_const_mul]
  congr 1; ext om; ring

/-- Additivity of `classicalHeatSol` in the smooth initial datum. -/
public lemma classicalHeatSol_add {ξ : ℝ × UnitAddTorus (Fin 1) → ℝ}
    (hξ : ContDiff ℝ ∞ fun z : ℝ × (Fin 1 → ℝ) ↦ ξ (z.1, torusQuotient 1 z.2))
    (c : ℝ) {w₁ w₂ : UnitAddTorus (Fin 1) → ℝ}
    (hw₁ : ContDiff ℝ ∞ fun y : Fin 1 → ℝ ↦ w₁ (torusQuotient 1 y))
    (hw₂ : ContDiff ℝ ∞ fun y : Fin 1 → ℝ ↦ w₂ (torusQuotient 1 y))
    {t : ℝ} (ht : 0 ≤ t) (x : UnitAddTorus (Fin 1)) :
    classicalHeatSol ξ c (fun y ↦ w₁ y + w₂ y) (t, x) =
      classicalHeatSol ξ c w₁ (t, x) + classicalHeatSol ξ c w₂ (t, x) := by
  have hξ_c : Continuous ξ :=
    (IsOpenQuotientMap.id.prodMap
      (isOpenQuotientMap_torusQuotient 1)).isQuotientMap.continuous_iff.mpr hξ.continuous
  have hs₁ := isClassicalLinearHeatSolution_classicalHeatSol hξ c hw₁ t
  have hs₂ := isClassicalLinearHeatSolution_classicalHeatSol hξ c hw₂ t
  have hs_sum : IsClassicalLinearHeatSolution t c ξ (fun y ↦ w₁ y + w₂ y)
      (fun z ↦ classicalHeatSol ξ c w₁ z + classicalHeatSol ξ c w₂ z) := by
    refine ⟨hs₁.1.add hs₂.1, hs₁.2.1.add hs₂.2.1,
      fun y ↦ by dsimp only; rw [hs₁.2.2.1 y, hs₂.2.2.1 y], fun s hs y ↦ ?_⟩
    have hsp₁ : ContDiff ℝ ∞ fun u : Fin 1 → ℝ ↦ classicalHeatSol ξ c w₁ (s, torusQuotient 1 u) :=
      hs₁.2.1.comp_contDiff (contDiff_const.prodMk contDiff_id) fun _ ↦ ⟨hs, mem_univ _⟩
    have hsp₂ : ContDiff ℝ ∞ fun u : Fin 1 → ℝ ↦ classicalHeatSol ξ c w₂ (s, torusQuotient 1 u) :=
      hs₂.2.1.comp_contDiff (contDiff_const.prodMk contDiff_id) fun _ ↦ ⟨hs, mem_univ _⟩
    have hd := (hs₁.2.2.2 s hs y).add (hs₂.2.2.2 s hs y)
    have hrhs : torusFunLaplacian (fun u ↦ classicalHeatSol ξ c w₁ (s, u)) y +
          (ξ (s, y) - c) * classicalHeatSol ξ c w₁ (s, y) +
          (torusFunLaplacian (fun u ↦ classicalHeatSol ξ c w₂ (s, u)) y +
          (ξ (s, y) - c) * classicalHeatSol ξ c w₂ (s, y)) =
        torusFunLaplacian (fun u ↦ classicalHeatSol ξ c w₁ (s, u) +
          classicalHeatSol ξ c w₂ (s, u)) y +
          (ξ (s, y) - c) * (classicalHeatSol ξ c w₁ (s, y) + classicalHeatSol ξ c w₂ (s, y)) := by
      rw [torusFunLaplacian_add hsp₁ hsp₂ y]; ring
    rwa [hrhs] at hd
  exact isClassicalLinearHeatSolution_unique ht hξ_c.continuousOn
    (isClassicalLinearHeatSolution_classicalHeatSol hξ c (hw₁.add hw₂) t)
    hs_sum t ⟨ht, le_rfl⟩ x

/-- Maximum-principle difference bound: if $|w_1 - w_2| \le r$ everywhere on $\mathbb{T}^1$, then
$|w(t, x; w_1) - w(t, x; w_2)| \le r \cdot w(t, x; 1)$. -/
public lemma abs_classicalHeatSol_sub_le_mul_one {ξ : ℝ × UnitAddTorus (Fin 1) → ℝ}
    (hξ : ContDiff ℝ ∞ fun z : ℝ × (Fin 1 → ℝ) ↦ ξ (z.1, torusQuotient 1 z.2))
    (c : ℝ) {w₁ w₂ : UnitAddTorus (Fin 1) → ℝ}
    (hw₁ : ContDiff ℝ ∞ fun y : Fin 1 → ℝ ↦ w₁ (torusQuotient 1 y))
    (hw₂ : ContDiff ℝ ∞ fun y : Fin 1 → ℝ ↦ w₂ (torusQuotient 1 y))
    {r : ℝ} (hr : ∀ y, |w₁ y - w₂ y| ≤ r) {t : ℝ} (ht : 0 ≤ t) (x : UnitAddTorus (Fin 1)) :
    |classicalHeatSol ξ c w₁ (t, x) - classicalHeatSol ξ c w₂ (t, x)| ≤
      r * classicalHeatSol ξ c (fun _ ↦ 1) (t, x) := by
  have h1_cd : ContDiff ℝ ∞ fun _ : Fin 1 → ℝ ↦ (1 : ℝ) := contDiff_const
  have hr_cd : ContDiff ℝ ∞ fun _ : Fin 1 → ℝ ↦ r := contDiff_const
  have hrm_cd : ContDiff ℝ ∞ fun _ : Fin 1 → ℝ ↦ -r := contDiff_const
  have hupper : classicalHeatSol ξ c w₁ (t, x) ≤
      classicalHeatSol ξ c w₂ (t, x) + r * classicalHeatSol ξ c (fun _ ↦ 1) (t, x) := by
    have hle : ∀ y, w₁ y ≤ w₂ y + r := fun y ↦ by linarith [(abs_le.mp (hr y)).2]
    have hm := classicalHeatSol_mono hξ c hw₁ (hw₂.add hr_cd) hle ht x
    rw [classicalHeatSol_add hξ c hw₂ hr_cd ht x] at hm
    have hcr : classicalHeatSol ξ c (fun _ ↦ r) (t, x) =
        r * classicalHeatSol ξ c (fun _ ↦ 1) (t, x) := by
      simpa only [mul_one] using
        classicalHeatSol_const_mul hξ c r (w₀ := fun _ ↦ (1 : ℝ)) h1_cd ht x
    rwa [hcr] at hm
  have hlower : classicalHeatSol ξ c w₂ (t, x) - r * classicalHeatSol ξ c (fun _ ↦ 1) (t, x) ≤
      classicalHeatSol ξ c w₁ (t, x) := by
    have hle : ∀ y, w₂ y + (-r) ≤ w₁ y := fun y ↦ by linarith [(abs_le.mp (hr y)).1]
    have hm := classicalHeatSol_mono hξ c (hw₂.add hrm_cd) hw₁ hle ht x
    rw [classicalHeatSol_add hξ c hw₂ hrm_cd ht x] at hm
    have hcr : classicalHeatSol ξ c (fun _ ↦ -r) (t, x) =
        (-r) * classicalHeatSol ξ c (fun _ ↦ 1) (t, x) := by
      simpa only [mul_one] using
        classicalHeatSol_const_mul hξ c (-r) (w₀ := fun _ ↦ (1 : ℝ)) h1_cd ht x
    rw [hcr] at hm
    linarith
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma sheChaosKernel_sub {w₁ w₂ : UnitAddTorus (Fin 1) → ℝ}
    (hw₁ : Continuous w₁) (hw₂ : Continuous w₂) (t : ℝ) (x : UnitAddTorus (Fin 1)) (n : ℕ)
    (z : Fin n → ℝ × UnitAddTorus (Fin 1)) :
    sheChaosKernel (w₁ - w₂) t x n z =
      sheChaosKernel w₁ t x n z - sheChaosKernel w₂ t x n z := by
  induction n generalizing t x with
  | zero =>
    rw [sheChaosKernel_zero, sheChaosKernel_zero, sheChaosKernel_zero]
    have hsub : w₁ - w₂ = w₁ + (-1 : ℝ) • w₂ := funext fun y ↦ by
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [hsub, torusHeatFlow1D_add (hw₁.integrable_of_hasCompactSupport (.of_compactSpace _))
      ((hw₂.const_smul (-1 : ℝ)).integrable_of_hasCompactSupport (.of_compactSpace _)),
      torusHeatFlow1D_smul (-1) w₂ t x]
    ring
  | succ n ih =>
    rw [← Fin.snoc_init_self z, sheChaosKernel_succ_snoc, sheChaosKernel_succ_snoc,
      sheChaosKernel_succ_snoc]
    split_ifs with h
    · rw [ih (z (Fin.last n)).1 (z (Fin.last n)).2 (Fin.init z)]; ring
    · ring

/-- Almost-sure linearity of `mildTorusSheSol` with respect to subtraction of continuous initial
data. -/
public theorem mildTorusSheSol_sub_ae {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {W : (ℝ × UnitAddTorus (Fin 1) → ℝ) → Ω → ℝ} (hW : IsTorusSpaceTimeWhiteNoise 1 μ W)
    {T : ℝ} (hT : 0 < T) {w₁ w₂ : UnitAddTorus (Fin 1) → ℝ}
    (hw₁ : Continuous w₁) (hw₂ : Continuous w₂) :
    ∀ᵐ om ∂μ, ∀ z : Icc (0 : ℝ) T × UnitAddTorus (Fin 1),
      mildTorusSheSol hW hT (hw₁.sub hw₂) om z =
        mildTorusSheSol hW hT hw₁ om z - mildTorusSheSol hW hT hw₂ om z := by
  have hpt : ∀ z : Icc (0 : ℝ) T × UnitAddTorus (Fin 1),
      (fun om ↦ mildTorusSheSol hW hT (hw₁.sub hw₂) om z) =ᵐ[μ]
        fun om ↦ mildTorusSheSol hW hT hw₁ om z - mildTorusSheSol hW hT hw₂ om z := fun z ↦ by
    have hterm : ∀ n : ℕ,
        sheChaosTerm hW (hw₁.sub hw₂) hT.le z.1.2.1 z.1.2.2 z.2 n =
          sheChaosTerm hW hw₁ hT.le z.1.2.1 z.1.2.2 z.2 n -
          sheChaosTerm hW hw₂ hT.le z.1.2.1 z.1.2.2 z.2 n := fun n ↦ by
      rw [sheChaosTerm_def, sheChaosTerm_def, sheChaosTerm_def, ← map_sub]
      congr 1
      apply Lp.ext
      filter_upwards [(memLp_sheChaosKernel (hw₁.sub hw₂) hT.le z.1.2.1 z.1.2.2 z.2 n).coeFn_toLp,
        Lp.coeFn_sub ((memLp_sheChaosKernel hw₁ hT.le z.1.2.1 z.1.2.2 z.2 n).toLp _)
          ((memLp_sheChaosKernel hw₂ hT.le z.1.2.1 z.1.2.2 z.2 n).toLp _),
        (memLp_sheChaosKernel hw₁ hT.le z.1.2.1 z.1.2.2 z.2 n).coeFn_toLp,
        (memLp_sheChaosKernel hw₂ hT.le z.1.2.1 z.1.2.2 z.2 n).coeFn_toLp] with q h1 h2 h3 h4
      rw [h1, h2, Pi.sub_apply, h3, h4, sheChaosKernel_sub hw₁ hw₂]
    have htsum : (∑' n : ℕ, sheChaosTerm hW (hw₁.sub hw₂) hT.le z.1.2.1 z.1.2.2 z.2 n) =
        (∑' n : ℕ, sheChaosTerm hW hw₁ hT.le z.1.2.1 z.1.2.2 z.2 n) -
        (∑' n : ℕ, sheChaosTerm hW hw₂ hT.le z.1.2.1 z.1.2.2 z.2 n) := by
      simp_rw [hterm]
      exact (summable_sheChaosTerm hW hw₁ hT.le z.1.2.1 z.1.2.2 z.2).tsum_sub
        (summable_sheChaosTerm hW hw₂ hT.le z.1.2.1 z.1.2.2 z.2)
    filter_upwards [mildTorusSheSol_ae_eq_tsum hW hT (hw₁.sub hw₂) z,
      mildTorusSheSol_ae_eq_tsum hW hT hw₁ z,
      mildTorusSheSol_ae_eq_tsum hW hT hw₂ z,
      Lp.coeFn_sub (∑' n : ℕ, sheChaosTerm hW hw₁ hT.le z.1.2.1 z.1.2.2 z.2 n)
        (∑' n : ℕ, sheChaosTerm hW hw₂ hT.le z.1.2.1 z.1.2.2 z.2 n)] with om h0 h1 h2 hsub
    rw [h0, htsum, hsub, Pi.sub_apply, ← h1, ← h2]
  obtain ⟨D, hD_count, hD_dense⟩ :=
    TopologicalSpace.exists_countable_dense (Icc (0 : ℝ) T × UnitAddTorus (Fin 1))
  have hae_D : ∀ᵐ om ∂μ, ∀ z ∈ D,
      mildTorusSheSol hW hT (hw₁.sub hw₂) om z =
        mildTorusSheSol hW hT hw₁ om z - mildTorusSheSol hW hT hw₂ om z :=
    (ae_ball_iff hD_count).mpr fun z _ ↦ hpt z
  filter_upwards [hae_D] with om hom
  have heq : (fun z ↦ mildTorusSheSol hW hT (hw₁.sub hw₂) om z) =
      fun z ↦ mildTorusSheSol hW hT hw₁ om z - mildTorusSheSol hW hT hw₂ om z := by
    refine Continuous.ext_on hD_dense (mildTorusSheSol hW hT (hw₁.sub hw₂) om).continuous
      ((mildTorusSheSol hW hT hw₁ om).continuous.sub (mildTorusSheSol hW hT hw₂ om).continuous) hom
  exact congrFun heq

/-- Explicit $L^{16}$ Kolmogorov supremum deviation bound for `mildTorusSheSol` around the
deterministic heat flow `torusHeatFlow1D` on any slab $[0, \Delta] \times \mathbb{T}^1$ with
$0 < \Delta \le T$. The constant `kolmogorovConst 16 4 (sheIncConst M Δ T)` is completely explicit
and independent of the white noise `W`. -/
public theorem measure_exists_mildTorusSheSol_sub_heatFlow_ge_le
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {W : (ℝ × UnitAddTorus (Fin 1) → ℝ) → Ω → ℝ} (hW : IsTorusSpaceTimeWhiteNoise 1 μ W)
    {w₀ : UnitAddTorus (Fin 1) → ℝ} (hw₀ : Continuous w₀)
    {M : ℝ} (hM_nn : 0 ≤ M) (hM : ∀ y, |w₀ y| ≤ M)
    {Δ T : ℝ} (hΔ : 0 < Δ) (hΔT : Δ ≤ T) {δ : ℝ} (hδ : 0 < δ) :
    μ {om : Ω | ∃ z : Icc (0 : ℝ) Δ × UnitAddTorus (Fin 1),
        δ ≤ |mildTorusSheSol hW hΔ hw₀ om z - torusHeatFlow1D w₀ z.1.1 z.2|} ≤
      ENNReal.ofReal (kolmogorovConst 16 4 (sheIncConst M Δ T) / δ ^ (16 : ℕ)) := by
  have hhf_cont : Continuous fun z : Icc (0 : ℝ) Δ × UnitAddTorus (Fin 1) ↦
      torusHeatFlow1D w₀ z.1.1 z.2 := by
    have hcontOn : ContinuousOn (fun p : ℝ × UnitAddTorus (Fin 1) ↦ torusHeatFlow1D w₀ p.1 p.2)
        (Icc (0 : ℝ) Δ ×ˢ univ) :=
      (continuousOn_torusHeatFlow1D hw₀).mono (prod_mono Icc_subset_Ici_self Subset.rfl)
    exact hcontOn.comp_continuous (continuous_subtype_val.prodMap continuous_id)
      fun z ↦ ⟨z.1.2, mem_univ _⟩
  let v : Ω → C(Icc (0 : ℝ) Δ × UnitAddTorus (Fin 1), ℝ) := fun om ↦
    { toFun := fun z ↦ mildTorusSheSol hW hΔ hw₀ om z - torusHeatFlow1D w₀ z.1.1 z.2
      continuous_toFun := (mildTorusSheSol hW hΔ hw₀ om).continuous.sub hhf_cont }
  have hv_ae : ∀ z : Icc (0 : ℝ) Δ × UnitAddTorus (Fin 1),
      (fun om ↦ v om z) =ᵐ[μ]
        (sheStochLp hW hw₀ (hΔ.le.trans hΔT) z.1.2.1 (z.1.2.2.trans hΔT) z.2 : Ω → ℝ) := fun z ↦ by
    have hT : 0 ≤ T := hΔ.le.trans hΔT
    have hterm_eq : ∀ n : ℕ,
        sheChaosTerm hW hw₀ hΔ.le z.1.2.1 z.1.2.2 z.2 n =
          sheChaosTerm hW hw₀ hT z.1.2.1 (z.1.2.2.trans hΔT) z.2 n := fun n ↦ by
      rw [sheChaosTerm_def, sheChaosTerm_def]
    have hsum := summable_sheChaosTerm hW hw₀ hT z.1.2.1 (z.1.2.2.trans hΔT) z.2
    have htsum_eq : (∑' n : ℕ, sheChaosTerm hW hw₀ hΔ.le z.1.2.1 z.1.2.2 z.2 n) =
        sheChaosTerm hW hw₀ hT z.1.2.1 (z.1.2.2.trans hΔT) z.2 0 +
          sheStochLp hW hw₀ hT z.1.2.1 (z.1.2.2.trans hΔT) z.2 := by
      simp_rw [hterm_eq, sheStochLp_def]
      exact hsum.tsum_eq_zero_add
    filter_upwards [mildTorusSheSol_ae_eq_tsum hW hΔ hw₀ z,
      Lp.coeFn_add (sheChaosTerm hW hw₀ hT z.1.2.1 (z.1.2.2.trans hΔT) z.2 0)
        (sheStochLp hW hw₀ hT z.1.2.1 (z.1.2.2.trans hΔT) z.2),
      sheChaosTerm_zero_ae hW hw₀ hT z.1.2.1 (z.1.2.2.trans hΔT) z.2] with om h1 hadd h0
    dsimp only [v, ContinuousMap.coe_mk]
    rw [h1, htsum_eq, hadd, Pi.add_apply, h0, add_sub_cancel_left]
  have hv_meas : ∀ z, AEStronglyMeasurable (fun om ↦ v om z) μ := fun z ↦
    ((measurable_mildTorusSheSol hW hΔ hw₀ z).sub measurable_const).aestronglyMeasurable
  have hv_inc : ∀ a b : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1,
      ∫⁻ om, ‖v om (squareMap Δ hΔ.le a) - v om (squareMap Δ hΔ.le b)‖ₑ ^ ((16 : ℕ) : ℝ) ∂μ ≤
        ENNReal.ofReal (sheIncConst M Δ T * squareDist a b ^ (4 : ℝ)) := fun a b ↦ by
    have h16 : ((16 : ℕ) : ℝ) = (16 : ℝ) := by norm_num
    rw [h16]
    have hcongr : ∫⁻ om, ‖v om (squareMap Δ hΔ.le a) - v om (squareMap Δ hΔ.le b)‖ₑ ^ (16 : ℝ) ∂μ =
        ∫⁻ om, ‖(sheStochLp hW hw₀ (hΔ.le.trans hΔT) (squareMap Δ hΔ.le a).1.2.1
            ((squareMap Δ hΔ.le a).1.2.2.trans hΔT) (squareMap Δ hΔ.le a).2 : Ω → ℝ) om -
          (sheStochLp hW hw₀ (hΔ.le.trans hΔT) (squareMap Δ hΔ.le b).1.2.1
            ((squareMap Δ hΔ.le b).1.2.2.trans hΔT) (squareMap Δ hΔ.le b).2 : Ω → ℝ) om‖ₑ ^
            (16 : ℝ) ∂μ :=
      lintegral_congr_ae <| by
        filter_upwards [hv_ae (squareMap Δ hΔ.le a), hv_ae (squareMap Δ hΔ.le b)] with om ha hb
        rw [ha, hb]
    rw [hcongr]
    exact lintegral_sheStochLp_sub_pow16_le hW hw₀ hM_nn hM hΔ hΔT a b
  let z₀ : Icc (0 : ℝ) Δ × UnitAddTorus (Fin 1) := (⟨0, left_mem_Icc.mpr hΔ.le⟩, 0)
  have hv0_ae : ∀ᵐ om ∂μ, v om z₀ = 0 := by
    have hst0 : sheStochLp hW hw₀ (hΔ.le.trans hΔT) le_rfl (hΔ.le.trans hΔT) 0 = 0 :=
      sheStochLp_time_zero hW hw₀ (hΔ.le.trans hΔT) 0
    filter_upwards [hv_ae z₀, Lp.coeFn_zero ℝ 2 μ] with om h1 h2
    rw [h1]
    change (sheStochLp hW hw₀ (hΔ.le.trans hΔT) le_rfl (hΔ.le.trans hΔT) 0 : Ω → ℝ) om = 0
    rw [hst0]
    exact h2
  have hcongr_meas : μ {om : Ω | ∃ z : Icc (0 : ℝ) Δ × UnitAddTorus (Fin 1),
        δ ≤ |mildTorusSheSol hW hΔ hw₀ om z - torusHeatFlow1D w₀ z.1.1 z.2|} =
      μ {om : Ω | ∃ z : Icc (0 : ℝ) Δ × UnitAddTorus (Fin 1), δ ≤ |v om z - v om z₀|} := by
    refine measure_congr ?_
    filter_upwards [hv0_ae] with om hom
    exact exists_congr fun z ↦ by
      change (δ ≤ |v om z|) ↔ (δ ≤ |v om z - v om z₀|)
      rw [hom, sub_zero]
  rw [hcongr_meas]
  exact measure_exists_sub_zero_ge_le hΔ v (p := 16) (by norm_num) (β := 4) (by norm_num)
    (sheIncConst_nonneg hM_nn hΔ.le) hv_meas hv_inc hδ

private lemma sheIncConst_eq_pow_mul_one (M Δ T : ℝ) :
    sheIncConst M Δ T = M ^ (16 : ℕ) * sheIncConst 1 Δ T := by
  rw [sheIncConst_def M Δ T, sheIncConst_def 1 Δ T, ← mul_pow]
  congr 1; ring

/-- **Full uniform convergence in probability** of the renormalized mollified classical SHE
solution to `mildTorusSheSol` for arbitrary continuous initial data $w_0 \in C(\mathbb{T}^1,
\mathbb{R})$ and any smooth uniform approximation $w_0^\varepsilon \to w_0$. -/
public theorem tendsto_measure_exists_classicalHeatSol_sub_mildTorusSheSol_ge
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {W : (ℝ × UnitAddTorus (Fin 1) → ℝ) → Ω → ℝ} (hW : IsTorusSpaceTimeWhiteNoise 1 μ W)
    {ρ : ℝ × (Fin 1 → ℝ) → ℝ} (hρ : IsSpatiallyEvenMollifier 1 ρ)
    {T : ℝ} (hT : 0 < T) {w₀ : UnitAddTorus (Fin 1) → ℝ} (hw₀ : Continuous w₀)
    (w₀Eps : ℝ → UnitAddTorus (Fin 1) → ℝ)
    (hw₀_cd : ∀ ε ∈ Ioc (0 : ℝ) 1, ContDiff ℝ ∞ fun y : Fin 1 → ℝ ↦ w₀Eps ε (torusQuotient 1 y))
    (hw₀_unif : ∀ δ : ℝ, 0 < δ → ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ x : UnitAddTorus (Fin 1),
      |w₀Eps ε x - w₀ x| < δ)
    (ξEps : ℝ → Ω → ℝ × UnitAddTorus (Fin 1) → ℝ)
    (hξ : ∀ ε ∈ Ioc (0 : ℝ) 1, IsSmoothMollifiedWhiteNoiseFor 1 μ W ρ ε (ξEps ε))
    {δ : ℝ} (hδ : 0 < δ) :
    Tendsto
      (fun ε : ℝ ↦ μ {om : Ω | ∃ z : Icc (0 : ℝ) T × UnitAddTorus (Fin 1),
        δ ≤ |classicalHeatSol (ξEps ε om) (kpzCounterterm (kpzC0 ρ) (kpzC1 ρ) ε) (w₀Eps ε)
            (z.1.1, z.2) - mildTorusSheSol hW hT hw₀ om z|})
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro η hη
  let η₀ : ℝ := if η = ⊤ then 1 else η.toReal / 8
  have hη₀_pos : 0 < η₀ := by
    dsimp only [η₀]
    split_ifs with htop
    · exact zero_lt_one
    · exact div_pos (ENNReal.toReal_pos hη.ne' htop) (by norm_num)
  have h4η₀_le : ENNReal.ofReal (4 * η₀) ≤ η := by
    dsimp only [η₀]
    split_ifs with htop
    · rw [htop]; exact le_top
    · have hle : 4 * (η.toReal / 8) ≤ η.toReal := by linarith [ENNReal.toReal_nonneg (a := η)]
      exact (ENNReal.ofReal_le_ofReal hle).trans (ENNReal.ofReal_toReal_le)
  let K₁ : ℝ := kolmogorovConst 16 4 (sheIncConst 1 T T)
  have hK₁_nn : 0 ≤ K₁ := kolmogorovConst_nonneg (by norm_num) (by norm_num)
    (sheIncConst_nonneg zero_le_one hT.le)
  let R : ℝ := max 1 (K₁ / η₀ + 1)
  have hR_ge1 : 1 ≤ R := le_max_left _ _
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR_ge1
  have hR_tail : K₁ / R ^ (16 : ℕ) ≤ η₀ := by
    have hR_gt : K₁ / η₀ < R := lt_of_lt_of_le (lt_add_one _) (le_max_right _ _)
    have hR16 : R ≤ R ^ (16 : ℕ) := le_self_pow₀ hR_ge1 (by norm_num)
    have hR16_pos : 0 < R ^ (16 : ℕ) := pow_pos hR_pos 16
    rw [div_le_iff₀ hR16_pos]
    have hK_lt : K₁ < R * η₀ := (div_lt_iff₀ hη₀_pos).mp hR_gt
    nlinarith
  let r : ℝ := min 1 (min (δ / (6 * (R + 2))) (min (δ / 6) (η₀ * (δ / 6) ^ (16 : ℕ) / (K₁ + 1))))
  have hr_pos : 0 < r := by
    dsimp only [r]
    exact lt_min zero_lt_one (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  have hr_le1 : r ≤ 1 := min_le_left _ _
  have hr_R2 : r * (R + 2) < δ / 3 := by
    have hr_le : r ≤ δ / (6 * (R + 2)) := (min_le_right _ _).trans (min_le_left _ _)
    have hR2_pos : 0 < R + 2 := by linarith
    have hmul : r * (R + 2) ≤ δ / 6 := by
      calc r * (R + 2) ≤ δ / (6 * (R + 2)) * (R + 2) :=
            mul_le_mul_of_nonneg_right hr_le hR2_pos.le
        _ = δ / 6 := by field_simp [hR2_pos.ne']
    linarith
  have hr_d6 : r ≤ δ / 6 :=
    ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
  have hr_tail : kolmogorovConst 16 4 (sheIncConst r T T) / (δ / 6) ^ (16 : ℕ) ≤ η₀ := by
    have hr_le : r ≤ η₀ * (δ / 6) ^ (16 : ℕ) / (K₁ + 1) :=
      ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
    rw [sheIncConst_eq_pow_mul_one r T T, kolmogorovConst_mul]
    have hr16_le : r ^ (16 : ℕ) ≤ r := pow_le_of_le_one hr_pos.le hr_le1 (by norm_num)
    have hK_le : r ^ (16 : ℕ) * K₁ ≤ r * (K₁ + 1) := by nlinarith
    have hden : 0 < (δ / 6) ^ (16 : ℕ) := by positivity
    rw [div_le_iff₀ hden]
    have hK1_pos : 0 < K₁ + 1 := by linarith
    have hmul := (le_div_iff₀ hK1_pos).mp hr_le
    linarith
  obtain ⟨τ, hτ_unif, hτ_pos⟩ :=
    ((torusHeatFlow1D_tendsto_uniform hw₀ (half_pos hr_pos)).and
      self_mem_nhdsWithin).exists
  let wSmooth : UnitAddTorus (Fin 1) → ℝ := torusHeatFlow1D w₀ τ
  have hwS_cd : ContDiff ℝ ∞ fun y : Fin 1 → ℝ ↦ wSmooth (torusQuotient 1 y) :=
    torusHeatFlow1D_contDiff_space (hw₀.integrable_of_hasCompactSupport (.of_compactSpace _)) hτ_pos
  have hwS_c : Continuous wSmooth :=
    (isOpenQuotientMap_torusQuotient 1).isQuotientMap.continuous_iff.mpr hwS_cd.continuous
  have hwS_bd : ∀ y, |wSmooth y - w₀ y| ≤ r := fun y ↦ (hτ_unif y).le.trans (by linarith)
  have h1_cd : ContDiff ℝ ∞ fun _ : Fin 1 → ℝ ↦ (1 : ℝ) := contDiff_const
  have h1_c : Continuous (fun _ : UnitAddTorus (Fin 1) ↦ (1 : ℝ)) := continuous_const
  have hterm3 : μ {om : Ω | ∃ z : Icc (0 : ℝ) T × UnitAddTorus (Fin 1),
        δ / 3 ≤ |mildTorusSheSol hW hT hwS_c om z - mildTorusSheSol hW hT hw₀ om z|} ≤
      ENNReal.ofReal η₀ := by
    have hcongr : μ {om : Ω | ∃ z : Icc (0 : ℝ) T × UnitAddTorus (Fin 1),
          δ / 3 ≤ |mildTorusSheSol hW hT hwS_c om z - mildTorusSheSol hW hT hw₀ om z|} =
        μ {om : Ω | ∃ z : Icc (0 : ℝ) T × UnitAddTorus (Fin 1),
          δ / 3 ≤ |mildTorusSheSol hW hT (hwS_c.sub hw₀) om z|} := by
      refine measure_congr ?_
      filter_upwards [mildTorusSheSol_sub_ae hW hT hwS_c hw₀] with om hom
      exact exists_congr fun z ↦ by rw [hom z]
    rw [hcongr]
    have hsub : {om : Ω | ∃ z : Icc (0 : ℝ) T × UnitAddTorus (Fin 1),
          δ / 3 ≤ |mildTorusSheSol hW hT (hwS_c.sub hw₀) om z|} ⊆
        {om : Ω | ∃ z : Icc (0 : ℝ) T × UnitAddTorus (Fin 1),
          δ / 6 ≤ |mildTorusSheSol hW hT (hwS_c.sub hw₀) om z -
            torusHeatFlow1D (wSmooth - w₀) z.1.1 z.2|} := by
      rintro om ⟨z, hz⟩
      refine ⟨z, ?_⟩
      have hhf : |torusHeatFlow1D (wSmooth - w₀) z.1.1 z.2| ≤ r :=
        abs_torusHeatFlow1D_le
          ((hwS_c.sub hw₀).integrable_of_hasCompactSupport (.of_compactSpace _))
          hwS_bd z.1.1 z.2
      have htri := abs_sub_le (mildTorusSheSol hW hT (hwS_c.sub hw₀) om z)
        (torusHeatFlow1D (wSmooth - w₀) z.1.1 z.2) 0
      simp only [sub_zero] at htri
      linarith
    exact (measure_mono hsub).trans
      ((measure_exists_mildTorusSheSol_sub_heatFlow_ge_le hW (hwS_c.sub hw₀) hr_pos.le hwS_bd
        hT le_rfl (by positivity)).trans (ENNReal.ofReal_le_ofReal hr_tail))
  have hw1_tail : μ {om : Ω | ∃ z : Icc (0 : ℝ) T × UnitAddTorus (Fin 1),
        R ≤ |mildTorusSheSol hW hT h1_c om z - 1|} ≤ ENNReal.ofReal η₀ := by
    have heq : {om : Ω | ∃ z : Icc (0 : ℝ) T × UnitAddTorus (Fin 1),
          R ≤ |mildTorusSheSol hW hT h1_c om z - 1|} =
        {om : Ω | ∃ z : Icc (0 : ℝ) T × UnitAddTorus (Fin 1),
          R ≤ |mildTorusSheSol hW hT h1_c om z - torusHeatFlow1D (fun _ ↦ 1) z.1.1 z.2|} := by
      ext om; simp only [mem_ofPred_eq, torusHeatFlow1D_const]
    rw [heq]
    exact (measure_exists_mildTorusSheSol_sub_heatFlow_ge_le hW h1_c zero_le_one
      (fun _ ↦ by norm_num) hT le_rfl hR_pos).trans (ENNReal.ofReal_le_ofReal hR_tail)
  have htend_wS := tendsto_measure_exists_classicalHeatSol_sub_mildTorusSheSol_ge_of_contDiff
    hW hρ hT hwS_cd ξEps hξ (by positivity : 0 < δ / 3)
  have htend_1 := tendsto_measure_exists_classicalHeatSol_sub_mildTorusSheSol_ge_of_contDiff
    hW hρ hT (w₀ := fun _ ↦ (1 : ℝ)) h1_cd ξEps hξ zero_lt_one
  have hev_wS : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      μ {om : Ω | ∃ z : Icc (0 : ℝ) T × UnitAddTorus (Fin 1),
        δ / 3 ≤ |classicalHeatSol (ξEps ε om) (kpzCounterterm (kpzC0 ρ) (kpzC1 ρ) ε) wSmooth
          (z.1.1, z.2) - mildTorusSheSol hW hT hwS_c om z|} ≤ ENNReal.ofReal η₀ :=
    (ENNReal.tendsto_nhds_zero.mp htend_wS) (ENNReal.ofReal η₀) (ENNReal.ofReal_pos.mpr hη₀_pos)
  have hev_1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      μ {om : Ω | ∃ z : Icc (0 : ℝ) T × UnitAddTorus (Fin 1),
        1 ≤ |classicalHeatSol (ξEps ε om) (kpzCounterterm (kpzC0 ρ) (kpzC1 ρ) ε) (fun _ ↦ 1)
          (z.1.1, z.2) - mildTorusSheSol hW hT h1_c om z|} ≤ ENNReal.ofReal η₀ :=
    (ENNReal.tendsto_nhds_zero.mp htend_1) (ENNReal.ofReal η₀) (ENNReal.ofReal_pos.mpr hη₀_pos)
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one, hw₀_unif (r / 2) (half_pos hr_pos),
    hev_wS, hev_1] with ε hε hclose hmwS hm1
  have hdiff_r : ∀ y, |w₀Eps ε y - wSmooth y| ≤ r := fun y ↦ by
    have h1 := hclose y
    have h2 := hτ_unif y
    have htri := abs_sub_le (w₀Eps ε y) (w₀ y) (wSmooth y)
    rw [abs_sub_comm (w₀ y) (wSmooth y)] at htri
    linarith
  let c : ℝ := kpzCounterterm (kpzC0 ρ) (kpzC1 ρ) ε
  let A_bad : Set Ω := {om : Ω | ∃ z : Icc (0 : ℝ) T × UnitAddTorus (Fin 1),
    δ ≤ |classicalHeatSol (ξEps ε om) c (w₀Eps ε) (z.1.1, z.2) -
      mildTorusSheSol hW hT hw₀ om z|}
  let B₁ : Set Ω := {om : Ω | ∃ z : Icc (0 : ℝ) T × UnitAddTorus (Fin 1),
    1 ≤ |classicalHeatSol (ξEps ε om) c (fun _ ↦ 1) (z.1.1, z.2) -
      mildTorusSheSol hW hT h1_c om z|}
  let B₂ : Set Ω := {om : Ω | ∃ z : Icc (0 : ℝ) T × UnitAddTorus (Fin 1),
    R ≤ |mildTorusSheSol hW hT h1_c om z - 1|}
  let B₃ : Set Ω := {om : Ω | ∃ z : Icc (0 : ℝ) T × UnitAddTorus (Fin 1),
    δ / 3 ≤ |classicalHeatSol (ξEps ε om) c wSmooth (z.1.1, z.2) -
      mildTorusSheSol hW hT hwS_c om z|}
  let B₄ : Set Ω := {om : Ω | ∃ z : Icc (0 : ℝ) T × UnitAddTorus (Fin 1),
    δ / 3 ≤ |mildTorusSheSol hW hT hwS_c om z - mildTorusSheSol hW hT hw₀ om z|}
  let N_null : Set Ω := {om : Ω | ¬ ContDiff ℝ ∞ fun w : ℝ × (Fin 1 → ℝ) ↦
    ξEps ε om (w.1, torusQuotient 1 w.2)}
  have hN_zero : μ N_null = 0 := ae_iff.mp (hξ ε hε).1
  have hsub : A_bad ⊆ B₁ ∪ B₂ ∪ B₃ ∪ B₄ ∪ N_null := by
    intro om hom
    by_cases hsm : ContDiff ℝ ∞ fun w : ℝ × (Fin 1 → ℝ) ↦ ξEps ε om (w.1, torusQuotient 1 w.2)
    · by_contra hnot
      simp only [mem_union, not_or] at hnot
      obtain ⟨⟨⟨⟨hnot1, hnot2⟩, hnot3⟩, hnot4⟩, _⟩ := hnot
      obtain ⟨z, hz⟩ := hom
      have h1lt : |classicalHeatSol (ξEps ε om) c (fun _ ↦ 1) (z.1.1, z.2) -
          mildTorusSheSol hW hT h1_c om z| < 1 :=
        lt_of_not_ge fun hge ↦ hnot1 ⟨z, hge⟩
      have h2lt : |mildTorusSheSol hW hT h1_c om z - 1| < R :=
        lt_of_not_ge fun hge ↦ hnot2 ⟨z, hge⟩
      have h3lt : |classicalHeatSol (ξEps ε om) c wSmooth (z.1.1, z.2) -
          mildTorusSheSol hW hT hwS_c om z| < δ / 3 :=
        lt_of_not_ge fun hge ↦ hnot3 ⟨z, hge⟩
      have h4lt : |mildTorusSheSol hW hT hwS_c om z - mildTorusSheSol hW hT hw₀ om z| < δ / 3 :=
        lt_of_not_ge fun hge ↦ hnot4 ⟨z, hge⟩
      have hw1_le : classicalHeatSol (ξEps ε om) c (fun _ ↦ 1) (z.1.1, z.2) ≤ R + 2 := by
        have htri := abs_sub_le (classicalHeatSol (ξEps ε om) c (fun _ ↦ 1) (z.1.1, z.2))
          (mildTorusSheSol hW hT h1_c om z) 1
        have hle := (abs_le.mp htri).2
        linarith
      have hd1 : |classicalHeatSol (ξEps ε om) c (w₀Eps ε) (z.1.1, z.2) -
          classicalHeatSol (ξEps ε om) c wSmooth (z.1.1, z.2)| < δ / 3 := by
        have hfk := abs_classicalHeatSol_sub_le_mul_one hsm c (hw₀_cd ε hε) hwS_cd hdiff_r
          z.1.2.1 z.2
        have hmul : r * classicalHeatSol (ξEps ε om) c (fun _ ↦ 1) (z.1.1, z.2) ≤ r * (R + 2) :=
          mul_le_mul_of_nonneg_left hw1_le hr_pos.le
        linarith
      have htri1 := abs_sub_le (classicalHeatSol (ξEps ε om) c (w₀Eps ε) (z.1.1, z.2))
        (classicalHeatSol (ξEps ε om) c wSmooth (z.1.1, z.2)) (mildTorusSheSol hW hT hw₀ om z)
      have htri2 := abs_sub_le (classicalHeatSol (ξEps ε om) c wSmooth (z.1.1, z.2))
        (mildTorusSheSol hW hT hwS_c om z) (mildTorusSheSol hW hT hw₀ om z)
      linarith
    · exact Or.inr hsm
  have hle_sum : μ A_bad ≤ μ B₁ + μ B₂ + μ B₃ + μ B₄ + μ N_null := by
    calc μ A_bad ≤ μ (B₁ ∪ B₂ ∪ B₃ ∪ B₄ ∪ N_null) := measure_mono hsub
      _ ≤ μ (B₁ ∪ B₂ ∪ B₃ ∪ B₄) + μ N_null := measure_union_le _ _
      _ ≤ μ (B₁ ∪ B₂ ∪ B₃) + μ B₄ + μ N_null := add_le_add (measure_union_le _ _) le_rfl
      _ ≤ μ (B₁ ∪ B₂) + μ B₃ + μ B₄ + μ N_null :=
          add_le_add (add_le_add (measure_union_le _ _) le_rfl) le_rfl
      _ ≤ μ B₁ + μ B₂ + μ B₃ + μ B₄ + μ N_null :=
          add_le_add (add_le_add (add_le_add (measure_union_le _ _) le_rfl) le_rfl) le_rfl
  calc μ A_bad
      ≤ μ B₁ + μ B₂ + μ B₃ + μ B₄ + μ N_null := hle_sum
    _ ≤ ENNReal.ofReal η₀ + ENNReal.ofReal η₀ + ENNReal.ofReal η₀ + ENNReal.ofReal η₀ + 0 := by
        rw [hN_zero]
        exact add_le_add (add_le_add (add_le_add (add_le_add hm1 hw1_tail) hmwS) hterm3) le_rfl
    _ = ENNReal.ofReal (4 * η₀) := by
        rw [add_zero, ← ENNReal.ofReal_add hη₀_pos.le hη₀_pos.le,
          ← ENNReal.ofReal_add (by positivity) hη₀_pos.le,
          ← ENNReal.ofReal_add (by positivity) hη₀_pos.le]
        congr 1; ring
    _ ≤ η := h4η₀_le

end GeneralInitialDatum

end ProbabilityTheory.KpzColeHopf
