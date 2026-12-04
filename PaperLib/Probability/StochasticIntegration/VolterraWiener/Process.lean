module

public import PaperLib.Probability.StochasticIntegration.VolterraWiener.Defs
public import TauCeti.Probability.BrownianMotion.Filtered

import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import TauCeti.Probability.Process.Progressive

/-!
# Canonical $C^1$ Integration-by-Parts Process and Progressive $L^2$ Volterra Processes

This module develops the canonical pathwise `C¹` integration-by-parts process `volterraWienerIBP`,
polynomial / `C¹` density in `L²(Ioc 0 T)`, and the canonical progressively measurable Volterra
Wiener process `volterraWienerProcess` for arbitrary square-integrable kernels `K ∈ L²((0, T])`.

## Main declarations

* `ProbabilityTheory.volterraWienerIBP`,
  `ProbabilityTheory.volterraWienerIBP_def`,
  `ProbabilityTheory.volterraWienerIBP_zero`,
  `ProbabilityTheory.continuous_volterraWienerIBP`,
  `ProbabilityTheory.adapted_volterraWienerIBP`,
  `ProbabilityTheory.isProgressive_volterraWienerIBP`,
  `ProbabilityTheory.volterraWienerIBP_ae_eq_volterraWienerL2`: canonical pathwise `C¹` IBP
  process, path continuity, progressive measurability on arbitrary raw filtrations, and `a.e.`
  identification with `volterraWienerL2`.
* `ProbabilityTheory.memLp_restrict_Ioc_of_continuousOn`,
  `ProbabilityTheory.exists_contDiff_eLpNorm_sub_le`: polynomial / `C¹` density in `L²(Ioc 0 T)`.
* `ProbabilityTheory.volterraWienerProcess`,
  `ProbabilityTheory.volterraWienerProcess_def`,
  `ProbabilityTheory.isProgressive_volterraWienerProcess`,
  `ProbabilityTheory.volterraWienerProcess_ae_eq_volterraWienerL2`,
  `ProbabilityTheory.memLp_uncurry_volterraWienerProcess`,
  `ProbabilityTheory.eLpNorm_uncurry_volterraWienerProcess_le`,
  `ProbabilityTheory.integral_sq_uncurry_volterraWienerProcess_le`: canonical progressive
  `L²(timeMeasure T × P)` Volterra process for general `L²` kernels via convergent-locus limits of
  `volterraWienerIBP`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal Polynomial Topology

namespace ProbabilityTheory

/-! ### Left Riemann sums and $C^1$ density in `L²(Ioc 0 T)` -/

section DensityAndRiemann

private lemma tendsto_leftRiemannSum_intervalIntegral {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {t : ℝ≥0} {g : ℝ → E}
    (hg : ContinuousOn g (Icc 0 (t : ℝ))) :
    Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.range (n + 1),
      ((t : ℝ) / (n + 1)) • g ((k : ℝ) * t / (n + 1)))
      atTop (𝓝 (∫ u in (0 : ℝ)..t, g u)) := by
  rcases eq_or_lt_of_le t.coe_nonneg with ht0 | ht_pos
  · simp [← ht0]
  have huc : UniformContinuousOn g (Icc 0 (t : ℝ)) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hg
  rw [Metric.tendsto_nhds]
  intro ε hε
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ_pos, hδ⟩ := huc (ε / (2 * t)) (div_pos hε (by positivity))
  obtain ⟨N, hN⟩ := exists_nat_gt ((t : ℝ) / δ)
  filter_upwards [eventually_ge_atTop N] with n hn
  let M : ℕ := n + 1
  let τ : ℕ → ℝ := fun k ↦ (k : ℝ) * t / M
  have hM_pos : (0 : ℝ) < M := by positivity
  have hmesh : (t : ℝ) / M < δ := by
    rw [div_lt_iff₀ hM_pos]
    have h1 : (t : ℝ) < N * δ := (div_lt_iff₀ hδ_pos).mp hN
    have h2 : (N : ℝ) ≤ M := by exact_mod_cast hn.trans (Nat.le_succ n)
    exact h1.trans_le (by nlinarith)
  have hτ_mono : Monotone τ := fun i j hij ↦ by dsimp only [τ]; gcongr
  have hτ0 : τ 0 = 0 := by simp [τ]
  have hτM : τ M = t := by dsimp only [τ]; field_simp
  have hstep (k : ℕ) : τ (k + 1) - τ k = (t : ℝ) / M := by
    dsimp only [τ]; push_cast; ring
  have hsum_eq : (∑ k ∈ Finset.range M, ((t : ℝ) / M) • g (τ k)) =
      ∑ k ∈ Finset.range M, ∫ _ in τ k..τ (k + 1), g (τ k) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [intervalIntegral.integral_const, hstep k]
  have hint_split : ∫ u in (0 : ℝ)..t, g u =
      ∑ k ∈ Finset.range M, ∫ u in τ k..τ (k + 1), g u := by
    rw [← hτ0, ← hτM]
    refine (intervalIntegral.sum_integral_adjacent_intervals fun k hk ↦ ?_).symm
    have hk_le : k + 1 ≤ M := hk
    refine (hg.mono (Icc_subset_Icc (hτ0 ▸ hτ_mono (Nat.zero_le k))
      (hτM ▸ hτ_mono hk_le))).intervalIntegrable_of_Icc (hτ_mono (Nat.le_succ k))
  rw [dist_eq_norm]
  have hnorm_eq :
      ‖(∑ k ∈ Finset.range (n + 1), ((t : ℝ) / (n + 1)) • g ((k : ℝ) * t / (n + 1))) -
        ∫ u in (0 : ℝ)..t, g u‖ =
      ‖(∑ k ∈ Finset.range M, ((t : ℝ) / M) • g (τ k)) - ∫ u in (0 : ℝ)..t, g u‖ := by
    congr 2
    exact Finset.sum_congr rfl fun k _ ↦ by simp [M, τ]
  rw [hnorm_eq, hsum_eq, hint_split, ← Finset.sum_sub_distrib]
  have hcell (k : ℕ) (hk : k ∈ Finset.range M) :
      ‖(∫ _ in τ k..τ (k + 1), g (τ k)) - ∫ u in τ k..τ (k + 1), g u‖ ≤
        (ε / (2 * t)) * (τ (k + 1) - τ k) := by
    have hkM : k < M := Finset.mem_range.mp hk
    have hk_le : τ k ≤ τ (k + 1) := hτ_mono (Nat.le_succ k)
    have hτk_Icc : τ k ∈ Icc 0 (t : ℝ) :=
      ⟨hτ0 ▸ hτ_mono (Nat.zero_le k), hτM ▸ hτ_mono hkM.le⟩
    have hτk1_Icc : τ (k + 1) ∈ Icc 0 (t : ℝ) :=
      ⟨hτ0 ▸ hτ_mono (Nat.zero_le _), hτM ▸ hτ_mono hkM⟩
    have hint_diff : (∫ _ in τ k..τ (k + 1), g (τ k)) - ∫ u in τ k..τ (k + 1), g u =
        ∫ u in τ k..τ (k + 1), (g (τ k) - g u) :=
      (intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
        ((hg.mono (Icc_subset_Icc hτk_Icc.1 hτk1_Icc.2)).intervalIntegrable_of_Icc hk_le)).symm
    rw [hint_diff, ← abs_of_nonneg (sub_nonneg.mpr hk_le)]
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun u hu ↦ ?_
    rw [uIoc_of_le hk_le] at hu
    have hu_Icc : u ∈ Icc 0 (t : ℝ) := ⟨hτk_Icc.1.trans hu.1.le, hu.2.trans hτk1_Icc.2⟩
    have hdist : dist (τ k) u < δ := by
      rw [Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.mpr hu.1)]
      exact (sub_le_sub_right hu.2 _).trans_lt ((hstep k).symm ▸ hmesh)
    rw [← dist_eq_norm]
    exact (hδ (τ k) hτk_Icc u hu_Icc hdist).le
  calc ‖∑ k ∈ Finset.range M,
        ((∫ _ in τ k..τ (k + 1), g (τ k)) - ∫ u in τ k..τ (k + 1), g u)‖
    _ ≤ ∑ k ∈ Finset.range M,
        ‖(∫ _ in τ k..τ (k + 1), g (τ k)) - ∫ u in τ k..τ (k + 1), g u‖ := norm_sum_le _ _
    _ ≤ ∑ k ∈ Finset.range M, (ε / (2 * t)) * (τ (k + 1) - τ k) := Finset.sum_le_sum hcell
    _ = (ε / (2 * t)) * (τ M - τ 0) := by
      rw [← Finset.mul_sum, Finset.sum_range_sub τ]
    _ = ε / 2 := by rw [hτM, hτ0, sub_zero]; field_simp [ht_pos.ne']
    _ < ε := half_lt_self hε

/-- Continuous functions on `[0, T]` are square-integrable on `(0, T]` with respect to Lebesgue
measure. -/
theorem memLp_restrict_Ioc_of_continuousOn (T : ℝ≥0) {K : ℝ → ℝ}
    (hK : ContinuousOn K (Icc 0 (T : ℝ))) :
    MemLp K 2 (volume.restrict (Ioc 0 (T : ℝ))) := by
  obtain ⟨C, hC⟩ := (isCompact_Icc.image_of_continuousOn hK).isBounded.exists_norm_le
  have hmeas : AEStronglyMeasurable K (volume.restrict (Ioc 0 (T : ℝ))) :=
    (hK.aestronglyMeasurable measurableSet_Icc).mono_measure
      (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)
  refine MemLp.of_bound hmeas (max C 0) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  exact (hC (K s) ⟨s, Ioc_subset_Icc_self hs, rfl⟩).trans (le_max_left C 0)

/-- Density of smooth (`ContDiff ℝ 1`, in fact polynomial) functions in `L²(Ioc 0 T)`. -/
theorem exists_contDiff_eLpNorm_sub_le (T : ℝ≥0) {K : ℝ → ℝ}
    (hK : MemLp K 2 (volume.restrict (Ioc 0 (T : ℝ)))) {ε : ℝ} (hε : 0 < ε) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ 1 φ ∧
      eLpNorm (K - φ) 2 (volume.restrict (Ioc 0 (T : ℝ))) ≤ ENNReal.ofReal ε := by
  rcases eq_or_lt_of_le T.coe_nonneg with hT0 | hT_pos
  · refine ⟨0, contDiff_const, ?_⟩
    have hT' : (T : ℝ) = 0 := hT0.symm
    simp [hT']
  let μ : Measure ℝ := volume.restrict (Ioc 0 (T : ℝ))
  have hμ_fin : IsFiniteMeasure μ := ⟨by simp [μ, Real.volume_Ioc]⟩
  have hμ_reg : μ.WeaklyRegular :=
    Measure.WeaklyRegular.of_pseudoMetrizableSpace_of_isFiniteMeasure μ
  have hε2_pos : 0 < ε / 2 := half_pos hε
  obtain ⟨g, hg_eLp, -⟩ :=
    hK.exists_boundedContinuous_eLpNorm_sub_le (by norm_num) (ENNReal.ofReal_pos.mpr hε2_pos).ne'
  let δ : ℝ := ε / (2 * Real.sqrt T)
  have hδ_pos : 0 < δ := div_pos hε (by positivity)
  let s : Set ℝ := Icc 0 (T : ℝ)
  have hcomp_s : CompactSpace s := isCompact_iff_compactSpace.mp isCompact_Icc
  let g_s : C(s, ℝ) := g.toContinuousMap.restrict s
  have hmem_clos : g_s ∈ ((polynomialFunctions s).topologicalClosure : Set C(s, ℝ)) := by
    rw [polynomialFunctions.topologicalClosure s]
    trivial
  rw [Subalgebra.topologicalClosure_coe, Metric.mem_closure_iff] at hmem_clos
  obtain ⟨q_map, hq_mem, hq_dist⟩ := hmem_clos δ hδ_pos
  obtain ⟨p, -, rfl⟩ := hq_mem
  let φ : ℝ → ℝ := fun x ↦ p.aeval x
  have hφ_cont : ContDiff ℝ 1 φ := p.contDiff_aeval 1
  have hφ_bound : eLpNorm (⇑g - φ) 2 μ ≤ ENNReal.ofReal (ε / 2) := by
    have hmeas : AEStronglyMeasurable (⇑g - φ) μ :=
      (g.continuous.sub hφ_cont.continuous).aestronglyMeasurable
    have hae : ∀ᵐ x ∂μ, ‖(⇑g - φ) x‖ ≤ δ := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      have hx_s : x ∈ s := Ioc_subset_Icc_self hx
      have hpt := (ContinuousMap.dist_lt_iff hδ_pos).mp (dist_comm g_s _ ▸ hq_dist) ⟨x, hx_s⟩
      simpa [g_s, φ, Real.dist_eq, abs_sub_comm] using hpt.le
    calc eLpNorm (⇑g - φ) 2 μ
      _ ≤ ENNReal.ofReal δ * μ univ ^ (1 / (2 : ℝ)) := by
        have hle := eLpNorm_le_of_ae_bound (p := 2) hmeas hae
        simp only [ENNReal.toReal_ofNat, one_div] at hle ⊢
        exact hle.trans_eq (mul_comm _ _)
      _ = ENNReal.ofReal δ * ENNReal.ofReal (Real.sqrt T) := by
        congr 1
        simp only [μ, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero, Real.sqrt_eq_rpow]
        rw [ENNReal.ofReal_rpow_of_nonneg T.coe_nonneg (by positivity)]
      _ = ENNReal.ofReal (ε / 2) := by
        rw [← ENNReal.ofReal_mul hδ_pos.le]
        congr 1
        dsimp only [δ]
        field_simp [(Real.sqrt_pos.mpr hT_pos).ne']
  have hsub_eq : K - φ = (K - ⇑g) + (⇑g - φ) := by ext x; simp [sub_add_sub_cancel]
  refine ⟨φ, hφ_cont, ?_⟩
  rw [hsub_eq]
  refine (eLpNorm_add_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)).trans ?_
  calc eLpNorm (K - ⇑g) 2 μ + eLpNorm (⇑g - φ) 2 μ
    _ ≤ ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := add_le_add hg_eLp hφ_bound
    _ = ENNReal.ofReal ε := by rw [← ENNReal.ofReal_add hε2_pos.le hε2_pos.le, add_halves]

end DensityAndRiemann

/-! ### Canonical `C¹` pathwise IBP process (`volterraWienerIBP`) -/

section PathwiseIBP

variable {Ω : Type*}

/-- Canonical pathwise integration-by-parts Volterra process for a `C¹` kernel `K` and Brownian
path `W`: `volterraWienerIBP K W t ω = K 0 * W t ω + ∫ u in (0 : ℝ)..t, deriv K (t - u) * W u ω`. -/
def volterraWienerIBP (K : ℝ → ℝ) (W : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  K 0 * W t ω + ∫ u in (0 : ℝ)..t, deriv K ((t : ℝ) - u) * W u.toNNReal ω

/-- Definitional expansion of `volterraWienerIBP`. -/
theorem volterraWienerIBP_def (K : ℝ → ℝ) (W : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    volterraWienerIBP K W t ω =
      K 0 * W t ω + ∫ u in (0 : ℝ)..t, deriv K ((t : ℝ) - u) * W u.toNNReal ω := rfl

/-- At time `0`, `volterraWienerIBP K W 0 ω = K 0 * W 0 ω`. -/
@[simp, grind =]
theorem volterraWienerIBP_zero (K : ℝ → ℝ) (W : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    volterraWienerIBP K W 0 ω = K 0 * W 0 ω := by
  simp [volterraWienerIBP_def]

/-- Pathwise continuity of `t ↦ volterraWienerIBP K W t ω` for `ContDiff ℝ 1 K` and continuous
paths `t ↦ W t ω`. -/
theorem continuous_volterraWienerIBP {K : ℝ → ℝ} (hK : ContDiff ℝ 1 K)
    {W : ℝ≥0 → Ω → ℝ} {ω : Ω} (hW : Continuous (fun t ↦ W t ω)) :
    Continuous (fun t ↦ volterraWienerIBP K W t ω) := by
  refine continuous_iff_continuousAt.mpr fun t₀ ↦ ?_
  have h1 : ContinuousAt (fun t ↦ K 0 * W t ω) t₀ :=
    (continuous_const.mul hW).continuousAt
  have h2 : ContinuousAt
      (fun t : ℝ≥0 ↦ ∫ u in (0 : ℝ)..t, deriv K ((t : ℝ) - u) * W u.toNNReal ω) t₀ := by
    rw [Metric.continuousAt_iff]
    intro ε hε
    let R : ℝ := (t₀ : ℝ) + 1
    have hR_pos : 0 < R := by positivity
    have hK'_cont : Continuous (deriv K) := hK.continuous_deriv le_rfl
    have hW_cont : Continuous (fun u : ℝ ↦ W u.toNNReal ω) := hW.comp continuous_real_toNNReal
    obtain ⟨M₁_raw, hM₁_raw⟩ :=
      (isCompact_Icc (a := -R) (b := R)).image hK'_cont |>.isBounded.exists_norm_le
    obtain ⟨M₂_raw, hM₂_raw⟩ :=
      (isCompact_Icc (a := (0 : ℝ)) (b := R)).image hW_cont |>.isBounded.exists_norm_le
    let M₁ : ℝ := max M₁_raw 0 + 1
    let M₂ : ℝ := max M₂_raw 0 + 1
    have hM₁_pos : 0 < M₁ := by positivity
    have hM₂_pos : 0 < M₂ := by positivity
    have hM₁_bd {z : ℝ} (hz : z ∈ Icc (-R) R) : |deriv K z| ≤ M₁ := by
      have h := hM₁_raw (deriv K z) ⟨z, hz, rfl⟩
      rw [Real.norm_eq_abs] at h
      linarith [le_max_left M₁_raw 0]
    have hM₂_bd {u : ℝ} (hu : u ∈ Icc 0 R) : |W u.toNNReal ω| ≤ M₂ := by
      have h := hM₂_raw (W u.toNNReal ω) ⟨u, hu, rfl⟩
      rw [Real.norm_eq_abs] at h
      linarith [le_max_left M₂_raw 0]
    have huc := isCompact_Icc.uniformContinuousOn_of_continuous
      (hK'_cont.continuousOn (s := Icc (-R) R))
    rw [Metric.uniformContinuousOn_iff] at huc
    let η : ℝ := ε / (2 * ((t₀ : ℝ) + 1) * M₂)
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := huc η (div_pos hε (by positivity))
    let δ : ℝ := min 1 (min δ₁ (ε / (2 * M₁ * M₂)))
    have hδ_pos : 0 < δ := lt_min zero_lt_one (lt_min hδ₁_pos (div_pos hε (by positivity)))
    refine ⟨δ, hδ_pos, fun {t} ht ↦ ?_⟩
    have ht_dist : |(t : ℝ) - t₀| < δ := by simpa [NNReal.dist_eq, Real.dist_eq] using ht
    have ht_le_R : (t : ℝ) ≤ R := by
      have h := (abs_lt.mp (ht_dist.trans_le (min_le_left _ _))).2
      dsimp only [R]; linarith
    have ht₀_le_R : (t₀ : ℝ) ≤ R := by dsimp only [R]; linarith
    let f_t : ℝ → ℝ := fun u ↦ deriv K ((t : ℝ) - u) * W u.toNNReal ω
    let f_0 : ℝ → ℝ := fun u ↦ deriv K ((t₀ : ℝ) - u) * W u.toNNReal ω
    have hf_t_cont : Continuous f_t :=
      (hK'_cont.comp (continuous_const.sub continuous_id)).mul hW_cont
    have hf_0_cont : Continuous f_0 :=
      (hK'_cont.comp (continuous_const.sub continuous_id)).mul hW_cont
    have hsplit : ∫ u in (0 : ℝ)..t, f_t u =
        (∫ u in (0 : ℝ)..t₀, f_t u) + ∫ u in (t₀ : ℝ)..t, f_t u :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hf_t_cont.intervalIntegrable _ _) (hf_t_cont.intervalIntegrable _ _)).symm
    have hsub_eq : (∫ u in (0 : ℝ)..t, f_t u) - ∫ u in (0 : ℝ)..t₀, f_0 u =
        (∫ u in (0 : ℝ)..t₀, (f_t u - f_0 u)) + ∫ u in (t₀ : ℝ)..t, f_t u := by
      rw [hsplit, intervalIntegral.integral_sub (hf_t_cont.intervalIntegrable _ _)
        (hf_0_cont.intervalIntegrable _ _)]
      ring
    rw [Real.dist_eq, hsub_eq]
    have hterm1 : |∫ u in (0 : ℝ)..t₀, (f_t u - f_0 u)| < ε / 2 := by
      have hbd : ∀ u ∈ uIoc (0 : ℝ) t₀, ‖f_t u - f_0 u‖ ≤ η * M₂ := by
        intro u hu
        rw [uIoc_of_le t₀.coe_nonneg] at hu
        have hu_R : u ∈ Icc 0 R := ⟨hu.1.le, hu.2.trans ht₀_le_R⟩
        have htu_R : (t : ℝ) - u ∈ Icc (-R) R := ⟨by linarith [hu.2, t.coe_nonneg, ht₀_le_R],
          by linarith [hu.1, ht_le_R]⟩
        have ht₀u_R : (t₀ : ℝ) - u ∈ Icc (-R) R := ⟨by linarith [hu.2, t₀.coe_nonneg, ht₀_le_R],
          by linarith [hu.1, ht₀_le_R]⟩
        have hdist_diff : dist ((t : ℝ) - u) ((t₀ : ℝ) - u) < δ₁ := by
          rw [Real.dist_eq, sub_sub_sub_cancel_right]
          exact ht_dist.trans_le ((min_le_right _ _).trans (min_le_left _ _))
        have hd_lt : |deriv K ((t : ℝ) - u) - deriv K ((t₀ : ℝ) - u)| < η := by
          simpa only [Real.dist_eq] using hδ₁ _ htu_R _ ht₀u_R hdist_diff
        have hfac : f_t u - f_0 u =
            (deriv K ((t : ℝ) - u) - deriv K ((t₀ : ℝ) - u)) * W u.toNNReal ω := by
          dsimp only [f_t, f_0]; ring
        rw [Real.norm_eq_abs, hfac, abs_mul]
        exact mul_le_mul hd_lt.le (hM₂_bd hu_R) (abs_nonneg _) (by positivity)
      have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const hbd
      rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg t₀.coe_nonneg] at hnorm
      calc |∫ u in (0 : ℝ)..t₀, (f_t u - f_0 u)|
        _ ≤ η * M₂ * t₀ := hnorm
        _ < η * M₂ * ((t₀ : ℝ) + 1) := by
          have hηM : 0 < η * M₂ := mul_pos (div_pos hε (by positivity)) hM₂_pos
          exact mul_lt_mul_of_pos_left (lt_add_one _) hηM
        _ = ε / 2 := by dsimp only [η]; field_simp
    have hterm2 : |∫ u in (t₀ : ℝ)..t, f_t u| < ε / 2 := by
      have hbd : ∀ u ∈ uIoc (t₀ : ℝ) t, ‖f_t u‖ ≤ M₁ * M₂ := by
        intro u hu
        have hu_Icc : u ∈ Icc 0 R := by
          rcases le_total (t₀ : ℝ) t with h | h
          · rw [uIoc_of_le h] at hu
            exact ⟨t₀.coe_nonneg.trans hu.1.le, hu.2.trans ht_le_R⟩
          · rw [uIoc_of_ge h] at hu
            exact ⟨t.coe_nonneg.trans hu.1.le, hu.2.trans ht₀_le_R⟩
        have htu_R : (t : ℝ) - u ∈ Icc (-R) R :=
          ⟨by linarith [hu_Icc.2, t.coe_nonneg], by linarith [hu_Icc.1, ht_le_R]⟩
        rw [Real.norm_eq_abs]
        dsimp only [f_t]
        rw [abs_mul]
        exact mul_le_mul (hM₁_bd htu_R) (hM₂_bd hu_Icc) (abs_nonneg _) hM₁_pos.le
      have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const hbd
      rw [Real.norm_eq_abs] at hnorm
      have hlt_eps : M₁ * M₂ * |(t : ℝ) - t₀| < ε / 2 := by
        calc M₁ * M₂ * |(t : ℝ) - t₀|
          _ < M₁ * M₂ * (ε / (2 * M₁ * M₂)) :=
            mul_lt_mul_of_pos_left
              (ht_dist.trans_le ((min_le_right _ _).trans (min_le_right _ _))) (by positivity)
          _ = ε / 2 := by field_simp
      exact hnorm.trans_lt hlt_eps
    exact (abs_add_le _ _).trans_lt ((add_lt_add hterm1 hterm2).trans_eq (add_halves ε))
  exact h1.add h2

/-- `volterraWienerIBP K W` is adapted to `ℱ` whenever `W` is adapted to `ℱ` with everywhere
continuous paths and `ContDiff ℝ 1 K` (via left Riemann sums, requiring no completeness of `ℱ`). -/
theorem adapted_volterraWienerIBP {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {K : ℝ → ℝ} (hK : ContDiff ℝ 1 K) {W : ℝ≥0 → Ω → ℝ}
    (hW_adap : Adapted ℱ W) (hW_cont : ∀ ω, Continuous (fun t ↦ W t ω)) :
    Adapted ℱ (volterraWienerIBP K W) := by
  intro t
  let : MeasurableSpace Ω := ℱ t
  have h1 : Measurable[ℱ t] (fun ω ↦ K 0 * W t ω) :=
    measurable_const.mul (hW_adap t)
  let R : ℕ → Ω → ℝ := fun n ω ↦ ∑ k ∈ Finset.range (n + 1),
    ((t : ℝ) / (n + 1)) * (deriv K ((t : ℝ) - (k : ℝ) * t / (n + 1)) *
      W ((k : ℝ≥0) * t / (n + 1)) ω)
  have hR_meas (n : ℕ) : Measurable[ℱ t] (R n) := by
    refine Finset.measurable_sum _ fun k hk ↦ ?_
    have hk_le : k ≤ n + 1 := (Finset.mem_range.mp hk).le
    have hpt_le : (k : ℝ≥0) * t / (n + 1) ≤ t := by
      rw [div_le_iff₀ (by positivity : (0 : ℝ≥0) < n + 1)]
      calc (k : ℝ≥0) * t ≤ ((n + 1 : ℕ) : ℝ≥0) * t := by gcongr
        _ = t * (n + 1) := by push_cast; ring
    have hmW : Measurable[ℱ t] (W ((k : ℝ≥0) * t / (n + 1))) :=
      (hW_adap _).mono (ℱ.mono hpt_le) le_rfl
    exact measurable_const.mul (measurable_const.mul hmW)
  have hR_lim (ω : Ω) : Tendsto (fun n ↦ R n ω) atTop
      (𝓝 (∫ u in (0 : ℝ)..t, deriv K ((t : ℝ) - u) * W u.toNNReal ω)) := by
    let g : ℝ → ℝ := fun u ↦ deriv K ((t : ℝ) - u) * W u.toNNReal ω
    have hg : Continuous g :=
      ((hK.continuous_deriv le_rfl).comp (continuous_const.sub continuous_id)).mul
        ((hW_cont ω).comp continuous_real_toNNReal)
    refine (tendsto_leftRiemannSum_intervalIntegral (t := t) hg.continuousOn).congr fun n ↦ ?_
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hcoe : (((k : ℝ≥0) * t / (n + 1) : ℝ≥0) : ℝ) = (k : ℝ) * t / (n + 1) := by
      push_cast; ring
    dsimp only [g]
    rw [smul_eq_mul, ← hcoe, Real.toNNReal_coe]
  have h2 : Measurable[ℱ t] (fun ω ↦ ∫ u in (0 : ℝ)..t, deriv K ((t : ℝ) - u) * W u.toNNReal ω) :=
    measurable_of_tendsto_metrizable hR_meas (tendsto_pi_nhds.mpr hR_lim)
  exact h1.add h2

/-- `volterraWienerIBP K W` is progressively measurable with respect to `ℱ` whenever `W` is
adapted to `ℱ` with everywhere continuous paths and `ContDiff ℝ 1 K`. -/
theorem isProgressive_volterraWienerIBP {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {K : ℝ → ℝ} (hK : ContDiff ℝ 1 K) {W : ℝ≥0 → Ω → ℝ}
    (hW_adap : Adapted ℱ W) (hW_cont : ∀ ω, Continuous (fun t ↦ W t ω)) :
    IsProgressive ℱ (volterraWienerIBP K W) :=
  (adapted_volterraWienerIBP hK hW_adap hW_cont).isProgressive_of_isRightContinuous
    fun ω ↦ (continuous_volterraWienerIBP hK (hW_cont ω)).isRightContinuous

/-- For `ContDiff ℝ 1 K` and a continuous pre-Brownian motion `W`, `volterraWienerIBP K W t` agrees
`P`-almost surely with `hW.volterraWienerL2 K hK t ht` at every `t ≤ T`. -/
theorem volterraWienerIBP_ae_eq_volterraWienerL2 {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsPreBrownianReal W P) (hW_cont : ∀ ω, Continuous (fun t ↦ W t ω))
    {T : ℝ≥0} {K : ℝ → ℝ} (hK_diff : ContDiff ℝ 1 K)
    (hK : MemLp K 2 (volume.restrict (Ioc 0 (T : ℝ)))) {t : ℝ≥0} (ht : t ≤ T) :
    volterraWienerIBP K W t =ᵐ[P] hW.volterraWienerL2 K hK t ht := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let g : ℝ → Lp ℝ 2 P := fun u ↦ deriv K ((t : ℝ) - u) • hW.toL2 u.toNNReal
  have hg_cont : Continuous g :=
    ((hK_diff.continuous_deriv le_rfl).comp (continuous_const.sub continuous_id)).smul
      hW.continuous_toL2_toNNReal
  let S : ℕ → Lp ℝ 2 P := fun n ↦ ∑ k ∈ Finset.range (n + 1),
    ((t : ℝ) / (n + 1)) • g ((k : ℝ) * t / (n + 1))
  have hS_lim : Tendsto S atTop (𝓝 (∫ u in (0 : ℝ)..t, g u)) :=
    tendsto_leftRiemannSum_intervalIntegral (t := t) hg_cont.continuousOn
  have heLp : Tendsto (fun n ↦ eLpNorm (⇑(S n) - ⇑(∫ u in (0 : ℝ)..t, g u)) 2 P) atTop (𝓝 0) := by
    have hnorm : Tendsto (fun n ↦ ‖S n - ∫ u in (0 : ℝ)..t, g u‖) atTop (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.mp hS_lim
    have hcoe : (fun n ↦ ENNReal.ofReal ‖S n - ∫ u in (0 : ℝ)..t, g u‖) =
        fun n ↦ eLpNorm (⇑(S n) - ⇑(∫ u in (0 : ℝ)..t, g u)) 2 P := by
      ext n
      rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _),
        eLpNorm_congr_ae (Lp.coeFn_sub (S n) (∫ u in (0 : ℝ)..t, g u))]
    rw [← hcoe, ← ENNReal.ofReal_zero]
    exact (ENNReal.continuous_ofReal.tendsto 0).comp hnorm
  obtain ⟨ns, hns_mono, hns_ae⟩ :=
    (tendstoInMeasure_of_tendsto_eLpNorm (by norm_num) heLp).exists_seq_tendsto_ae
  have hae_eval : ∀ᵐ ω ∂P, ∀ (n k : ℕ),
      hW.toL2 ((k : ℝ≥0) * t / (n + 1)) ω = W ((k : ℝ≥0) * t / (n + 1)) ω :=
    ae_all_iff.mpr fun n ↦ ae_all_iff.mpr fun k ↦ hW.coeFn_toL2 _
  have hae_S : ∀ᵐ ω ∂P, ∀ n : ℕ, (S n) ω = ∑ k ∈ Finset.range (n + 1),
      ((t : ℝ) / (n + 1)) * (deriv K ((t : ℝ) - (k : ℝ) * t / (n + 1)) *
        (hW.toL2 ((k : ℝ≥0) * t / (n + 1)) ω)) := by
    rw [ae_all_iff]
    intro n
    have hcoe_sum := Lp.coeFn_finsetSum (s := Finset.range (n + 1))
      (fun k ↦ ((t : ℝ) / (n + 1)) • g ((k : ℝ) * t / (n + 1)))
    have hcoe_terms : ∀ᵐ ω ∂P, ∀ k ∈ Finset.range (n + 1),
        (((t : ℝ) / (n + 1)) • g ((k : ℝ) * t / (n + 1))) ω =
          ((t : ℝ) / (n + 1)) * (deriv K ((t : ℝ) - (k : ℝ) * t / (n + 1)) *
            (hW.toL2 ((k : ℝ≥0) * t / (n + 1)) ω)) := by
      refine eventually_all_finset (Finset.range (n + 1)) |>.mpr fun k _ ↦ ?_
      have hcoe_nn : (((k : ℝ≥0) * t / (n + 1) : ℝ≥0) : ℝ) = (k : ℝ) * t / (n + 1) := by
        push_cast; ring
      filter_upwards [Lp.coeFn_smul ((t : ℝ) / (n + 1)) (g ((k : ℝ) * t / (n + 1))),
        Lp.coeFn_smul (deriv K ((t : ℝ) - (k : ℝ) * t / (n + 1)))
          (hW.toL2 ((k : ℝ≥0) * t / (n + 1)))] with ω h1 h2
      rw [h1]
      simp only [Pi.smul_apply, smul_eq_mul, g, ← hcoe_nn, Real.toNNReal_coe] at h2 ⊢
      rw [h2]
    filter_upwards [hcoe_sum, hcoe_terms] with ω hsum hterms
    rw [hsum, Finset.sum_apply, Finset.sum_congr rfl hterms]
  have hibp := hW.volterraWienerL2_contDiff_eq K hK hK_diff t ht
  have hcoe_ibp : ⇑(hW.volterraWienerL2 K hK t ht) =ᵐ[P]
      fun ω ↦ K 0 * W t ω + (∫ u in (0 : ℝ)..t, g u) ω := by
    rw [hibp]
    filter_upwards [Lp.coeFn_add (K 0 • hW.toL2 t) (∫ u in (0 : ℝ)..t, g u),
      Lp.coeFn_smul (K 0) (hW.toL2 t), hW.coeFn_toL2 t] with ω hadd hsmul ht_eq
    rw [hadd, Pi.add_apply, hsmul, Pi.smul_apply, smul_eq_mul, ht_eq]
  filter_upwards [hcoe_ibp, hns_ae, hae_S, hae_eval] with ω hω_ibp hω_lim hω_S hω_eval
  have hpath_lim : Tendsto (fun j ↦ (S (ns j)) ω) atTop
      (𝓝 (∫ u in (0 : ℝ)..t, deriv K ((t : ℝ) - u) * W u.toNNReal ω)) := by
    let g_ω : ℝ → ℝ := fun u ↦ deriv K ((t : ℝ) - u) * W u.toNNReal ω
    have hg_ω : Continuous g_ω :=
      ((hK_diff.continuous_deriv le_rfl).comp (continuous_const.sub continuous_id)).mul
        ((hW_cont ω).comp continuous_real_toNNReal)
    have htend := (tendsto_leftRiemannSum_intervalIntegral (t := t) hg_ω.continuousOn).comp
      hns_mono.tendsto_atTop
    refine htend.congr fun j ↦ ?_
    rw [hω_S (ns j)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hcoe_nn : (((k : ℝ≥0) * t / (ns j + 1 : ℕ) : ℝ≥0) : ℝ) = (k : ℝ) * t / (ns j + 1) := by
      push_cast; ring
    have hcoe_nn' : ((k : ℝ≥0) * t / ((ns j : ℝ≥0) + 1) : ℝ≥0) =
        (k : ℝ≥0) * t / (ns j + 1 : ℕ) := by push_cast; rfl
    simp only [smul_eq_mul, g_ω, ← hcoe_nn, Real.toNNReal_coe]
    rw [hω_eval (ns j) k]
    simp [hcoe_nn']
  have hint_eq : (∫ u in (0 : ℝ)..t, g u) ω =
      ∫ u in (0 : ℝ)..t, deriv K ((t : ℝ) - u) * W u.toNNReal ω :=
    tendsto_nhds_unique hω_lim hpath_lim
  rw [hω_ibp, hint_eq, volterraWienerIBP_def]

end PathwiseIBP

/-! ### Canonical progressive `L²` process (`volterraWienerProcess`) -/

section VolterraProcess

private noncomputable def approxKernelSeq (T : ℝ≥0) (K : ℝ → ℝ)
    (hK : MemLp K 2 (volume.restrict (Ioc 0 (T : ℝ)))) (m : ℕ) : ℝ → ℝ :=
  (exists_contDiff_eLpNorm_sub_le T hK (by positivity : (0 : ℝ) < (4 : ℝ)⁻¹ ^ m)).choose

private lemma approxKernelSeq_contDiff (T : ℝ≥0) (K : ℝ → ℝ)
    (hK : MemLp K 2 (volume.restrict (Ioc 0 (T : ℝ)))) (m : ℕ) :
    ContDiff ℝ 1 (approxKernelSeq T K hK m) :=
  (exists_contDiff_eLpNorm_sub_le T hK (by positivity : (0 : ℝ) < (4 : ℝ)⁻¹ ^ m)).choose_spec.1

private lemma approxKernelSeq_eLpNorm_le (T : ℝ≥0) (K : ℝ → ℝ)
    (hK : MemLp K 2 (volume.restrict (Ioc 0 (T : ℝ)))) (m : ℕ) :
    eLpNorm (K - approxKernelSeq T K hK m) 2 (volume.restrict (Ioc 0 (T : ℝ))) ≤
      ENNReal.ofReal ((4 : ℝ)⁻¹ ^ m) :=
  (exists_contDiff_eLpNorm_sub_le T hK (by positivity : (0 : ℝ) < (4 : ℝ)⁻¹ ^ m)).choose_spec.2

private lemma approxKernelSeq_memLp (T : ℝ≥0) (K : ℝ → ℝ)
    (hK : MemLp K 2 (volume.restrict (Ioc 0 (T : ℝ)))) (m : ℕ) :
    MemLp (approxKernelSeq T K hK m) 2 (volume.restrict (Ioc 0 (T : ℝ))) :=
  memLp_restrict_Ioc_of_continuousOn T (approxKernelSeq_contDiff T K hK m).continuous.continuousOn

/-- Canonical progressively measurable Volterra Wiener process for a general kernel
`K ∈ L²((0, T])`, defined as the convergent-locus limit of `volterraWienerIBP (K_m) W` along a
fixed `C¹` approximating sequence `K_m` depending only on `(K, T)` (with `‖K - K_m‖_{L²} ≤ 4⁻ᵐ`). -/
def volterraWienerProcess {Ω : Type*} (K : ℝ → ℝ) {T : ℝ≥0}
    (hK : MemLp K 2 (volume.restrict (Ioc 0 (T : ℝ)))) (W : ℝ≥0 → Ω → ℝ)
    (t : ℝ≥0) (ω : Ω) : ℝ := by
  classical
  exact if ∃ L : ℝ, Tendsto (fun m ↦ volterraWienerIBP
      ((exists_contDiff_eLpNorm_sub_le T hK (by positivity : (0 : ℝ) < (4 : ℝ)⁻¹ ^ m)).choose)
      W t ω) atTop (𝓝 L) then
    limUnder atTop (fun m ↦ volterraWienerIBP
      ((exists_contDiff_eLpNorm_sub_le T hK (by positivity : (0 : ℝ) < (4 : ℝ)⁻¹ ^ m)).choose)
      W t ω)
  else 0

/-- Definitional expansion of `volterraWienerProcess`. -/
theorem volterraWienerProcess_def {Ω : Type*} (K : ℝ → ℝ) {T : ℝ≥0}
    (hK : MemLp K 2 (volume.restrict (Ioc 0 (T : ℝ)))) (W : ℝ≥0 → Ω → ℝ)
    (t : ℝ≥0) (ω : Ω) :
    volterraWienerProcess K hK W t ω = by
      classical
      exact if ∃ L : ℝ, Tendsto (fun m ↦ volterraWienerIBP
          ((exists_contDiff_eLpNorm_sub_le T hK (by positivity : (0 : ℝ) < (4 : ℝ)⁻¹ ^ m)).choose)
          W t ω) atTop (𝓝 L) then
        limUnder atTop (fun m ↦ volterraWienerIBP
          ((exists_contDiff_eLpNorm_sub_le T hK (by positivity : (0 : ℝ) < (4 : ℝ)⁻¹ ^ m)).choose)
          W t ω)
      else 0 := rfl

private lemma volterraWienerProcess_eq_ite_approx {Ω : Type*} (K : ℝ → ℝ) {T : ℝ≥0}
    (hK : MemLp K 2 (volume.restrict (Ioc 0 (T : ℝ)))) (W : ℝ≥0 → Ω → ℝ)
    (t : ℝ≥0) (ω : Ω) :
    volterraWienerProcess K hK W t ω = by
      classical
      exact if ∃ L : ℝ, Tendsto (fun m ↦ volterraWienerIBP (approxKernelSeq T K hK m) W t ω)
          atTop (𝓝 L) then
        limUnder atTop (fun m ↦ volterraWienerIBP (approxKernelSeq T K hK m) W t ω)
      else 0 := rfl

/-- `volterraWienerProcess K hK W` is progressively measurable with respect to `ℱ` whenever `W` is
adapted to `ℱ` and has everywhere continuous sample paths, without completeness or right-continuity
assumptions on `ℱ`. -/
theorem isProgressive_volterraWienerProcess {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} (K : ℝ → ℝ) {T : ℝ≥0}
    (hK : MemLp K 2 (volume.restrict (Ioc 0 (T : ℝ)))) {W : ℝ≥0 → Ω → ℝ}
    (hW_adap : Adapted ℱ W) (hW_cont : ∀ ω, Continuous (fun t ↦ W t ω)) :
    IsProgressive ℱ (volterraWienerProcess K hK W) := by
  classical
  intro t
  let : MeasurableSpace (Iic t × Ω) := Subtype.instMeasurableSpace.prod (ℱ t)
  let f : ℕ → Iic t × Ω → ℝ := fun m p ↦
    volterraWienerIBP (approxKernelSeq T K hK m) W p.1 p.2
  have hf_meas (m : ℕ) : Measurable (f m) :=
    isProgressive_volterraWienerIBP (approxKernelSeq_contDiff T K hK m) hW_adap hW_cont t
  let S : Set (Iic t × Ω) := {p | ∃ L : ℝ, Tendsto (fun m ↦ f m p) atTop (𝓝 L)}
  have hS_meas : MeasurableSet S := measurableSet_exists_tendsto hf_meas
  let g : ℕ → Iic t × Ω → ℝ := fun m p ↦ if p ∈ S then f m p else 0
  have hg_meas (m : ℕ) : Measurable (g m) :=
    Measurable.ite hS_meas (hf_meas m) measurable_const
  have hg_lim (p : Iic t × Ω) :
      Tendsto (fun m ↦ g m p) atTop (𝓝 (volterraWienerProcess K hK W p.1 p.2)) := by
    rw [volterraWienerProcess_eq_ite_approx]
    by_cases hp : p ∈ S
    · have ⟨L, hL⟩ := hp
      have hlim : limUnder atTop (fun m ↦ f m p) = L := hL.limUnder_eq
      have hp' : ∃ L : ℝ, Tendsto (fun m ↦ f m p) atTop (𝓝 L) := ⟨L, hL⟩
      have hite_lhs : (fun m ↦ g m p) = fun m ↦ f m p :=
        funext fun m ↦ by dsimp only [g]; simp only [hp, ↓reduceIte]
      have hite_rhs : (if ∃ L, Tendsto (fun m ↦ f m p) atTop (𝓝 L) then
          limUnder atTop (fun m ↦ f m p) else 0) = L := by
        simp only [hp', ↓reduceIte, hlim]
      change Tendsto (fun m ↦ g m p) atTop (𝓝 _)
      rw [hite_lhs, hite_rhs]
      exact hL
    · have hite_lhs : (fun m ↦ g m p) = fun _ ↦ 0 :=
        funext fun m ↦ by dsimp only [g]; simp only [hp, ↓reduceIte]
      have hnot : ¬∃ L : ℝ, Tendsto (fun m ↦ f m p) atTop (𝓝 L) := hp
      have hite_rhs : (if ∃ L, Tendsto (fun m ↦ f m p) atTop (𝓝 L) then
          limUnder atTop (fun m ↦ f m p) else 0) = 0 := by
        simp only [hnot, ↓reduceIte]
      change Tendsto (fun m ↦ g m p) atTop (𝓝 _)
      rw [hite_lhs, hite_rhs]
      exact tendsto_const_nhds
  exact measurable_of_tendsto_metrizable hg_meas (tendsto_pi_nhds.mpr hg_lim)

/-- At every `t ≤ T`, `volterraWienerProcess K hK W t` agrees `P`-almost surely with
`hW.volterraWienerL2 K hK t ht`. -/
theorem volterraWienerProcess_ae_eq_volterraWienerL2 {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ} (hW : IsPreBrownianReal W P)
    (hW_cont : ∀ ω, Continuous (fun t ↦ W t ω)) (K : ℝ → ℝ) {T : ℝ≥0}
    (hK : MemLp K 2 (volume.restrict (Ioc 0 (T : ℝ)))) {t : ℝ≥0} (ht : t ≤ T) :
    volterraWienerProcess K hK W t =ᵐ[P] hW.volterraWienerL2 K hK t ht := by
  classical
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let X_m (m : ℕ) := volterraWienerIBP (approxKernelSeq T K hK m) W t
  let Y := hW.volterraWienerL2 K hK t ht
  have hae_IBP : ∀ m, X_m m =ᵐ[P]
      hW.volterraWienerL2 (approxKernelSeq T K hK m) (approxKernelSeq_memLp T K hK m) t ht :=
    fun m ↦ volterraWienerIBP_ae_eq_volterraWienerL2 hW hW_cont
      (approxKernelSeq_contDiff T K hK m) (approxKernelSeq_memLp T K hK m) ht
  have hae_meas (m : ℕ) : AEMeasurable (fun ω ↦ ‖X_m m ω - Y ω‖ₑ) P := by
    have hae_eq : (fun ω ↦ X_m m ω - Y ω) =ᵐ[P]
        ⇑(hW.volterraWienerL2 (approxKernelSeq T K hK m)
          (approxKernelSeq_memLp T K hK m) t ht - Y) := by
      filter_upwards [hae_IBP m, Lp.coeFn_sub
        (hW.volterraWienerL2 (approxKernelSeq T K hK m) (approxKernelSeq_memLp T K hK m) t ht)
        Y] with ω h1 h2
      rw [h2, Pi.sub_apply, h1]
    exact ((Lp.stronglyMeasurable _).aemeasurable.congr hae_eq.symm).eNorm
  have hL1_le (m : ℕ) : ∫⁻ ω, ‖X_m m ω - Y ω‖ₑ ∂P ≤ ENNReal.ofReal ((4 : ℝ)⁻¹ ^ m) := by
    let Y_m := hW.volterraWienerL2 (approxKernelSeq T K hK m)
      (approxKernelSeq_memLp T K hK m) t ht
    have hae_diff : (fun ω ↦ ‖X_m m ω - Y ω‖ₑ) =ᵐ[P] fun ω ↦ ‖(Y_m - Y) ω‖ₑ := by
      filter_upwards [hae_IBP m, Lp.coeFn_sub Y_m Y] with ω h1 h2
      rw [h1, ← Pi.sub_apply, ← h2]
    rw [lintegral_congr_ae hae_diff,
      ← eLpNorm_one_eq_lintegral_eNorm (Lp.stronglyMeasurable _).aestronglyMeasurable]
    calc eLpNorm (⇑(Y_m - Y)) 1 P
      _ ≤ eLpNorm (⇑(Y_m - Y)) 2 P := eLpNorm_le_eLpNorm_of_exponent_le (by norm_num)
      _ = ENNReal.ofReal ‖Y_m - Y‖ := by
        rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
      _ ≤ ENNReal.ofReal ((4 : ℝ)⁻¹ ^ m) := by
        apply ENNReal.ofReal_le_ofReal
        dsimp only [Y_m, Y]
        rw [IsPreBrownianReal.volterraWienerL2_def, IsPreBrownianReal.volterraWienerL2_def,
          ← map_sub, hW.norm_wienerIntegralL2]
        calc ‖IsPreBrownianReal.volterraKernelLp (approxKernelSeq T K hK m)
              (approxKernelSeq_memLp T K hK m) t ht -
            IsPreBrownianReal.volterraKernelLp K hK t ht‖
          _ = ‖IsPreBrownianReal.volterraKernelLp K hK t ht -
              IsPreBrownianReal.volterraKernelLp (approxKernelSeq T K hK m)
                (approxKernelSeq_memLp T K hK m) t ht‖ := norm_sub_rev _ _
          _ ≤ (eLpNorm (K - approxKernelSeq T K hK m) 2
              (volume.restrict (Ioc 0 (T : ℝ)))).toReal :=
            IsPreBrownianReal.norm_volterraKernelLp_sub_le hK (approxKernelSeq_memLp T K hK m) ht
          _ ≤ (ENNReal.ofReal ((4 : ℝ)⁻¹ ^ m)).toReal :=
            ENNReal.toReal_mono ENNReal.ofReal_ne_top (approxKernelSeq_eLpNorm_le T K hK m)
          _ = (4 : ℝ)⁻¹ ^ m := ENNReal.toReal_ofReal (by positivity)
  have htsum_lt : ∫⁻ ω, (∑' m : ℕ, ‖X_m m ω - Y ω‖ₑ) ∂P < ∞ := by
    rw [lintegral_tsum hae_meas]
    calc ∑' m : ℕ, ∫⁻ ω, ‖X_m m ω - Y ω‖ₑ ∂P
      _ ≤ ∑' m : ℕ, ENNReal.ofReal ((4 : ℝ)⁻¹ ^ m) := tsum_le_tsum hL1_le
      _ < ∞ := by
        simp_rw [ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 4⁻¹)]
        rw [ENNReal.tsum_geometric]
        norm_num
  have hae_fin : ∀ᵐ ω ∂P, ∑' m : ℕ, ‖X_m m ω - Y ω‖ₑ < ∞ := ae_lt_top'
    (AEMeasurable.tsum hae_meas) htsum_lt.ne
  filter_upwards [hae_fin] with ω hω
  have htend_enorm : Tendsto (fun m ↦ ‖X_m m ω - Y ω‖ₑ) atTop (𝓝 0) :=
    ENNReal.tendsto_atTop_zero_of_tsum_ne_top hω.ne
  have htend_norm : Tendsto (fun m ↦ ‖X_m m ω - Y ω‖) atTop (𝓝 0) := by
    have h := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp htend_enorm
    simpa only [Function.comp_def, eNorm_eq_nnNorm, ENNReal.coe_toReal, coe_nnNorm,
      ENNReal.toReal_zero] using h
  have htend : Tendsto (fun m ↦ X_m m ω) atTop (𝓝 (Y ω)) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr htend_norm
  rw [volterraWienerProcess_eq_ite_approx, ite_eq_left_iff.mpr (fun h ↦ absurd ⟨Y ω, htend⟩ h)]
  exact htend.limUnder_eq

private lemma exists_lt_mem_Ioc {τ : ℕ → ℝ≥0} (hτ : Monotone τ) :
    ∀ {n : ℕ} {t : ℝ≥0}, t ∈ Ioc (τ 0) (τ n) → ∃ k < n, t ∈ Ioc (τ k) (τ (k + 1))
  | 0, _, ht => absurd (ht.1.trans_le ht.2) (lt_irrefl _)
  | n + 1, t, ht => by
    rcases le_or_gt t (τ n) with h | h
    · obtain ⟨k, hk, htk⟩ := exists_lt_mem_Ioc hτ ⟨ht.1, h⟩
      exact ⟨k, hk.trans (Nat.lt_succ_self n), htk⟩
    · exact ⟨n, Nat.lt_succ_self n, h, ht.2⟩

private lemma aestronglyMeasurable_uncurry_volterraWienerIBP {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ} (hW : IsPreBrownianReal W P)
    (hW_cont : ∀ ω, Continuous (fun t ↦ W t ω)) {T : ℝ≥0} {K : ℝ → ℝ}
    (hK_diff : ContDiff ℝ 1 K) (hK : MemLp K 2 (volume.restrict (Ioc 0 (T : ℝ)))) :
    AEStronglyMeasurable (Function.uncurry (volterraWienerIBP K W)) ((timeMeasure T).prod P) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ T) with rfl | hT_pos
  · simp only [timeMeasure_zero, Measure.zero_prod]
    exact aestronglyMeasurable_zero_measure _
  let τ : ℕ → ℕ → ℝ≥0 := fun n k ↦ (k : ℝ≥0) * T / (n + 1)
  have hτ_le (n k : ℕ) (hk : k ≤ n + 1) : τ n k ≤ T := by
    dsimp only [τ]
    rw [div_le_iff₀ (by positivity : (0 : ℝ≥0) < n + 1)]
    calc (k : ℝ≥0) * T ≤ ((n + 1 : ℕ) : ℝ≥0) * T := by gcongr
      _ = T * (n + 1) := by push_cast; ring
  let Y_nk (n k : ℕ) (hk : k ≤ n + 1) : Ω → ℝ :=
    hW.volterraWienerL2 K hK (τ n k) (hτ_le n k hk)
  let G : ℕ → ℝ≥0 × Ω → ℝ := fun n p ↦ ∑ k ∈ (Finset.range (n + 1)).attach,
    (Ioc (τ n k.1) (τ n (k.1 + 1))).indicator
      (fun _ ↦ Y_nk n (k.1 + 1) (Nat.succ_le_of_lt (Finset.mem_range.mp k.2)) p.2) p.1
  have hG_meas (n : ℕ) : StronglyMeasurable (G n) := by
    have hterm (k : Finset.range (n + 1)) : StronglyMeasurable (fun p : ℝ≥0 × Ω ↦
        (Ioc (τ n k.1) (τ n (k.1 + 1))).indicator
          (fun _ ↦ Y_nk n (k.1 + 1) (Nat.succ_le_of_lt (Finset.mem_range.mp k.2)) p.2) p.1) := by
      have hfst : StronglyMeasurable (fun p : ℝ≥0 × Ω ↦
          (Ioc (τ n k.1) (τ n (k.1 + 1))).indicator (fun _ ↦ (1 : ℝ)) p.1) :=
        (stronglyMeasurable_const.indicator measurableSet_Ioc).comp_measurable measurable_fst
      have hsnd : StronglyMeasurable (fun p : ℝ≥0 × Ω ↦
          Y_nk n (k.1 + 1) (Nat.succ_le_of_lt (Finset.mem_range.mp k.2)) p.2) :=
        (Lp.stronglyMeasurable _).comp_measurable measurable_snd
      convert hfst.mul hsnd using 1
      ext p
      by_cases hp : p.1 ∈ Ioc (τ n k.1) (τ n (k.1 + 1)) <;> simp [hp]
    change StronglyMeasurable (fun p ↦ ∑ k ∈ (Finset.range (n + 1)).attach, _)
    induction (Finset.range (n + 1)).attach using Finset.induction_on with
    | empty => simpa using stronglyMeasurable_const
    | insert a s ha ih =>
      convert (hterm a).add ih using 1
      ext p
      exact Finset.sum_insert ha
  have hae_nk : ∀ᵐ ω ∂P, ∀ (n k : ℕ) (hk : k < n + 1),
      volterraWienerIBP K W (τ n (k + 1)) ω = Y_nk n (k + 1) (Nat.succ_le_of_lt hk) ω :=
    ae_all_iff.mpr fun n ↦ ae_all_iff.mpr fun k ↦ by
      by_cases hk : k < n + 1
      · refine (volterraWienerIBP_ae_eq_volterraWienerL2 hW hW_cont hK_diff hK
            (hτ_le n (k + 1) (Nat.succ_le_of_lt hk))).mono fun ω hω _ ↦ hω
      · exact .of_forall fun ω h ↦ absurd h hk
  have hae_Ioc : ∀ᵐ s ∂timeMeasure T, s ∈ Ioc 0 T := by
    rw [timeMeasure_def]; exact ae_restrict_mem measurableSet_Ioc
  have hae_prod : ∀ᵐ p ∂((timeMeasure T).prod P), p.1 ∈ Ioc 0 T ∧
      ∀ (n k : ℕ) (hk : k < n + 1),
        volterraWienerIBP K W (τ n (k + 1)) p.2 = Y_nk n (k + 1) (Nat.succ_le_of_lt hk) p.2 :=
    (Measure.quasiMeasurePreserving_fst.ae hae_Ioc).and
      (Measure.quasiMeasurePreserving_snd.ae hae_nk)
  refine aestronglyMeasurable_of_tendsto_ae atTop (fun n ↦ (hG_meas n).aestronglyMeasurable) ?_
  filter_upwards [hae_prod] with ⟨t, ω⟩ ⟨ht_Ioc, hω_eq⟩
  have hpath_cont := continuous_volterraWienerIBP hK_diff (hW_cont ω)
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp (hpath_cont.continuousAt (x := t)) ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt ((T : ℝ) / δ)
  filter_upwards [eventually_ge_atTop N] with n hn
  have hτ_mono : Monotone (τ n) := fun i j hij ↦ by dsimp only [τ]; gcongr
  have hτ0 : τ n 0 = 0 := by simp [τ]
  have hτM : τ n (n + 1) = T := by
    ext; dsimp only [τ]; push_cast
    have hm : (n : ℝ) + 1 ≠ 0 := by positivity
    exact mul_div_cancel_left₀ (T : ℝ) hm
  have ht_mem : t ∈ Ioc (τ n 0) (τ n (n + 1)) := by rwa [hτ0, hτM]
  obtain ⟨k, hk_lt, htk⟩ := exists_lt_mem_Ioc hτ_mono ht_mem
  let k_att : Finset.range (n + 1) := ⟨k, Finset.mem_range.mpr hk_lt⟩
  have hG_val : G n (t, ω) = Y_nk n (k + 1) (Nat.succ_le_of_lt hk_lt) ω := by
    dsimp only [G]
    rw [Finset.sum_eq_single k_att]
    · exact Set.indicator_of_mem htk _
    · intro j _ hj_ne
      have hj_ne' : j.1 ≠ k := fun h ↦ hj_ne (Subtype.ext h)
      have hdisj : Disjoint (Ioc (τ n j.1) (τ n (j.1 + 1))) (Ioc (τ n k) (τ n (k + 1))) := by
        rcases lt_or_gt_of_ne hj_ne' with hlt | hlt
        · exact Set.disjoint_left.mpr fun s hs1 hs2 ↦
            hs2.1.not_ge (hs1.2.trans (hτ_mono (Nat.succ_le_of_lt hlt)))
        · exact Set.disjoint_left.mpr fun s hs1 hs2 ↦
            hs1.1.not_ge (hs2.2.trans (hτ_mono (Nat.succ_le_of_lt hlt)))
      exact Set.indicator_of_notMem (Set.disjoint_right.mp hdisj htk) _
    · intro hmem
      exact absurd (Finset.mem_attach _ _) hmem
  rw [hG_val, ← hω_eq n k hk_lt]
  apply hδ
  rw [NNReal.dist_eq, abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast htk.2))]
  have hstep : (τ n (k + 1) : ℝ) - (τ n k : ℝ) = (T : ℝ) / (n + 1 : ℕ) := by
    dsimp only [τ]; push_cast; ring
  have hmesh : (T : ℝ) / (n + 1 : ℕ) < δ := by
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (n + 1 : ℕ))]
    have h1 : (T : ℝ) < N * δ := (div_lt_iff₀ hδ_pos).mp hN
    have h2 : (N : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast hn.trans (Nat.le_succ n)
    exact h1.trans_le (by nlinarith)
  have hlt_k : (τ n k : ℝ) < t := by exact_mod_cast htk.1
  linarith

private lemma ae_tendsto_uncurry_approx {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ} (hW : IsPreBrownianReal W P)
    (hW_cont : ∀ ω, Continuous (fun t ↦ W t ω)) (K : ℝ → ℝ) {T : ℝ≥0}
    (hK : MemLp K 2 (volume.restrict (Ioc 0 (T : ℝ)))) :
    AEStronglyMeasurable (Function.uncurry (volterraWienerProcess K hK W))
        ((timeMeasure T).prod P) ∧
      ∀ᵐ p ∂((timeMeasure T).prod P),
        Tendsto (fun m ↦ Function.uncurry (volterraWienerIBP (approxKernelSeq T K hK m) W) p)
          atTop (𝓝 (Function.uncurry (volterraWienerProcess K hK W) p)) := by
  classical
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let X_m (m : ℕ) := Function.uncurry (volterraWienerIBP (approxKernelSeq T K hK m) W)
  let X := Function.uncurry (volterraWienerProcess K hK W)
  have hXm_meas (m : ℕ) : AEStronglyMeasurable (X_m m) ((timeMeasure T).prod P) :=
    aestronglyMeasurable_uncurry_volterraWienerIBP hW hW_cont
      (approxKernelSeq_contDiff T K hK m) (approxKernelSeq_memLp T K hK m)
  have hae_Ioc : ∀ᵐ t ∂timeMeasure T, t ∈ Ioc 0 T := by
    rw [timeMeasure_def]; exact ae_restrict_mem measurableSet_Ioc
  have hdiff (m : ℕ) : ∫⁻ p, ‖X_m (m + 1) p - X_m m p‖ₑ ∂((timeMeasure T).prod P) ≤
      (T : ℝ≥0∞) * ENNReal.ofReal ((4 : ℝ)⁻¹ ^ (m + 1) + (4 : ℝ)⁻¹ ^ m) := by
    rw [lintegral_prod (fun p ↦ ‖X_m (m + 1) p - X_m m p‖ₑ)
      ((hXm_meas (m + 1)).sub (hXm_meas m)).eNorm]
    refine (lintegral_mono_ae (hae_Ioc.mono fun t ht ↦ ?_)).trans_eq
      (by rw [lintegral_const, timeMeasure_univ, mul_comm])
    let Y₁ := hW.volterraWienerL2 (approxKernelSeq T K hK (m + 1))
      (approxKernelSeq_memLp T K hK (m + 1)) t ht.2
    let Y₀ := hW.volterraWienerL2 (approxKernelSeq T K hK m)
      (approxKernelSeq_memLp T K hK m) t ht.2
    have hae_diff : (fun ω ↦ ‖X_m (m + 1) (t, ω) - X_m m (t, ω)‖ₑ) =ᵐ[P]
        fun ω ↦ ‖(Y₁ - Y₀) ω‖ₑ := by
      filter_upwards [volterraWienerIBP_ae_eq_volterraWienerL2 hW hW_cont
          (approxKernelSeq_contDiff T K hK (m + 1)) (approxKernelSeq_memLp T K hK (m + 1)) ht.2,
        volterraWienerIBP_ae_eq_volterraWienerL2 hW hW_cont
          (approxKernelSeq_contDiff T K hK m) (approxKernelSeq_memLp T K hK m) ht.2,
        Lp.coeFn_sub Y₁ Y₀] with ω h1 h0 hsub
      rw [show X_m (m + 1) (t, ω) =
          volterraWienerIBP (approxKernelSeq T K hK (m + 1)) W t ω from rfl,
        show X_m m (t, ω) = volterraWienerIBP (approxKernelSeq T K hK m) W t ω from rfl,
        h1, h0, ← Pi.sub_apply, ← hsub]
    rw [lintegral_congr_ae hae_diff,
      ← eLpNorm_one_eq_lintegral_eNorm (Lp.stronglyMeasurable _).aestronglyMeasurable]
    calc eLpNorm (⇑(Y₁ - Y₀)) 1 P
      _ ≤ eLpNorm (⇑(Y₁ - Y₀)) 2 P := eLpNorm_le_eLpNorm_of_exponent_le (by norm_num)
      _ = ENNReal.ofReal ‖Y₁ - Y₀‖ := by
        rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
      _ ≤ ENNReal.ofReal ((4 : ℝ)⁻¹ ^ (m + 1) + (4 : ℝ)⁻¹ ^ m) := by
        apply ENNReal.ofReal_le_ofReal
        dsimp only [Y₁, Y₀]
        rw [IsPreBrownianReal.volterraWienerL2_def, IsPreBrownianReal.volterraWienerL2_def,
          ← map_sub, hW.norm_wienerIntegralL2]
        let k₁ := IsPreBrownianReal.volterraKernelLp (approxKernelSeq T K hK (m + 1))
          (approxKernelSeq_memLp T K hK (m + 1)) t ht.2
        let k₀ := IsPreBrownianReal.volterraKernelLp (approxKernelSeq T K hK m)
          (approxKernelSeq_memLp T K hK m) t ht.2
        let k := IsPreBrownianReal.volterraKernelLp K hK t ht.2
        refine (norm_sub_le_norm_sub_add_norm_sub k₁ k k₀).trans (add_le_add ?_ ?_)
        · rw [norm_sub_rev]
          calc ‖k - k₁‖
            _ ≤ (eLpNorm (K - approxKernelSeq T K hK (m + 1)) 2
                (volume.restrict (Ioc 0 (T : ℝ)))).toReal :=
              IsPreBrownianReal.norm_volterraKernelLp_sub_le hK _ ht.2
            _ ≤ (ENNReal.ofReal ((4 : ℝ)⁻¹ ^ (m + 1))).toReal :=
              ENNReal.toReal_mono ENNReal.ofReal_ne_top
                (approxKernelSeq_eLpNorm_le T K hK (m + 1))
            _ = (4 : ℝ)⁻¹ ^ (m + 1) := ENNReal.toReal_ofReal (by positivity)
        · calc ‖k - k₀‖
            _ ≤ (eLpNorm (K - approxKernelSeq T K hK m) 2
                (volume.restrict (Ioc 0 (T : ℝ)))).toReal :=
              IsPreBrownianReal.norm_volterraKernelLp_sub_le hK _ ht.2
            _ ≤ (ENNReal.ofReal ((4 : ℝ)⁻¹ ^ m)).toReal :=
              ENNReal.toReal_mono ENNReal.ofReal_ne_top (approxKernelSeq_eLpNorm_le T K hK m)
            _ = (4 : ℝ)⁻¹ ^ m := ENNReal.toReal_ofReal (by positivity)
  have htsum : ∫⁻ p, (∑' m : ℕ, ‖X_m (m + 1) p - X_m m p‖ₑ) ∂((timeMeasure T).prod P) < ∞ := by
    rw [lintegral_tsum (f := fun m p ↦ ‖X_m (m + 1) p - X_m m p‖ₑ)
      fun m ↦ ((hXm_meas (m + 1)).sub (hXm_meas m)).eNorm]
    refine (tsum_le_tsum hdiff).trans_lt ?_
    rw [ENNReal.tsum_mul_left]
    refine ENNReal.mul_lt_top ENNReal.coe_lt_top ?_
    have hbd (m : ℕ) : ENNReal.ofReal ((4 : ℝ)⁻¹ ^ (m + 1) + (4 : ℝ)⁻¹ ^ m) ≤
        ENNReal.ofReal (2 * (4 : ℝ)⁻¹ ^ m) := by
      apply ENNReal.ofReal_le_ofReal
      have hle : (4 : ℝ)⁻¹ ^ (m + 1) ≤ (4 : ℝ)⁻¹ ^ m :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ m)
      linarith
    refine (tsum_le_tsum hbd).trans_lt ?_
    simp_rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
      ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 4⁻¹), ENNReal.tsum_mul_left,
      ENNReal.tsum_geometric]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (by norm_num)
  have hae_fin : ∀ᵐ p ∂((timeMeasure T).prod P),
      ∑' m : ℕ, ‖X_m (m + 1) p - X_m m p‖ₑ < ∞ :=
    ae_lt_top' (AEMeasurable.tsum fun m ↦
      ((hXm_meas (m + 1)).sub (hXm_meas m)).eNorm) htsum.ne
  have hae_conv : ∀ᵐ p ∂((timeMeasure T).prod P), Tendsto (fun m ↦ X_m m p) atTop (𝓝 (X p)) := by
    filter_upwards [hae_fin] with ⟨t, ω⟩ hp
    have hsum : Summable (fun m : ℕ ↦ X_m (m + 1) (t, ω) - X_m m (t, ω)) :=
      Summable.of_eNorm hp.ne
    have htend_sum := hsum.hasSum.tendsto_sum_nat
    have htend_shift : Tendsto (fun N : ℕ ↦ X_m N (t, ω)) atTop
        (𝓝 ((∑' m : ℕ, (X_m (m + 1) (t, ω) - X_m m (t, ω))) + X_m 0 (t, ω))) := by
      have hsub : (fun N : ℕ ↦ ∑ m ∈ Finset.range N, (X_m (m + 1) (t, ω) - X_m m (t, ω))) =
          fun N : ℕ ↦ X_m N (t, ω) - X_m 0 (t, ω) :=
        funext fun N ↦ Finset.sum_range_sub (fun m ↦ X_m m (t, ω)) N
      rw [hsub] at htend_sum
      simpa only [sub_add_cancel] using htend_sum.add (tendsto_const_nhds (x := X_m 0 (t, ω)))
    have hX_eq : X (t, ω) =
        (∑' m : ℕ, (X_m (m + 1) (t, ω) - X_m m (t, ω))) + X_m 0 (t, ω) := by
      change volterraWienerProcess K hK W t ω = _
      rw [volterraWienerProcess_eq_ite_approx,
        ite_eq_left_iff.mpr (fun h ↦ absurd ⟨_, htend_shift⟩ h)]
      exact htend_shift.limUnder_eq
    rwa [hX_eq]
  exact ⟨aestronglyMeasurable_of_tendsto_ae atTop hXm_meas hae_conv, hae_conv⟩

private lemma eLpNorm_two_sq_eq_ofReal_integral {α : Type*} {mα : MeasurableSpace α}
    {μ : Measure α} {f : α → ℝ} (hf : MemLp f 2 μ) :
    eLpNorm f 2 μ ^ (2 : ℝ) = ENNReal.ofReal (∫ x, f x ^ 2 ∂μ) := by
  have hpow : eLpNorm f 2 μ ^ (2 : ℝ) = ∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂μ := by
    have h := eLpNorm_nnreal_pow_eq_lintegral (p := (2 : ℝ≥0)) (μ := μ) (by norm_num)
      hf.aestronglyMeasurable
    simpa only [ENNReal.coe_ofNat, NNReal.coe_ofNat] using h
  rw [hpow]
  have hsq (x : α) : ‖f x‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (f x ^ 2) := by
    rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num),
      Real.rpow_two, sq_abs]
  simp_rw [hsq]
  have hint : Integrable (fun x ↦ f x ^ 2) μ := by
    simpa only [Real.norm_eq_abs, sq_abs] using hf.integrable_norm_pow (by norm_num : 2 ≠ 0)
  exact (ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ ↦ sq_nonneg _)).symm

/-- Product `L²` norm bound:
`eLpNorm (Function.uncurry (volterraWienerProcess K hK W)) 2 ((timeMeasure T).prod P) ≤`
`ENNReal.ofReal (Real.sqrt T) * eLpNorm K 2 (volume.restrict (Ioc 0 T))`. -/
theorem eLpNorm_uncurry_volterraWienerProcess_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ} (hW : IsPreBrownianReal W P)
    (hW_cont : ∀ ω, Continuous (fun t ↦ W t ω)) (K : ℝ → ℝ) {T : ℝ≥0}
    (hK : MemLp K 2 (volume.restrict (Ioc 0 (T : ℝ)))) :
    eLpNorm (Function.uncurry (volterraWienerProcess K hK W)) 2 ((timeMeasure T).prod P) ≤
      ENNReal.ofReal (Real.sqrt T) * eLpNorm K 2 (volume.restrict (Ioc 0 (T : ℝ))) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let X_m (m : ℕ) := Function.uncurry (volterraWienerIBP (approxKernelSeq T K hK m) W)
  let X := Function.uncurry (volterraWienerProcess K hK W)
  have hXm_meas (m : ℕ) : AEStronglyMeasurable (X_m m) ((timeMeasure T).prod P) :=
    aestronglyMeasurable_uncurry_volterraWienerIBP hW hW_cont
      (approxKernelSeq_contDiff T K hK m) (approxKernelSeq_memLp T K hK m)
  obtain ⟨hX_meas, hae_conv⟩ := ae_tendsto_uncurry_approx hW hW_cont K hK
  have hae_Ioc : ∀ᵐ t ∂timeMeasure T, t ∈ Ioc 0 T := by
    rw [timeMeasure_def]; exact ae_restrict_mem measurableSet_Ioc
  have hfatou : (eLpNorm X 2 ((timeMeasure T).prod P)) ^ (2 : ℝ) ≤
      ENNReal.ofReal (T : ℝ) * (eLpNorm K 2 (volume.restrict (Ioc 0 (T : ℝ)))) ^ (2 : ℝ) := by
    have hpow2 : (eLpNorm X 2 ((timeMeasure T).prod P)) ^ (2 : ℝ) =
        ∫⁻ p, ‖X p‖ₑ ^ (2 : ℝ) ∂((timeMeasure T).prod P) := by
      have h := eLpNorm_nnreal_pow_eq_lintegral (p := (2 : ℝ≥0))
        (μ := (timeMeasure T).prod P) (by norm_num) hX_meas
      simpa only [ENNReal.coe_ofNat, NNReal.coe_ofNat] using h
    rw [hpow2]
    have hliminf_le : ∫⁻ p, ‖X p‖ₑ ^ (2 : ℝ) ∂((timeMeasure T).prod P) ≤
        liminf (fun m ↦ ∫⁻ p, ‖X_m m p‖ₑ ^ (2 : ℝ) ∂((timeMeasure T).prod P)) atTop := by
      have hae_lim : ∀ᵐ p ∂((timeMeasure T).prod P),
          Tendsto (fun m ↦ ‖X_m m p‖ₑ ^ (2 : ℝ)) atTop (𝓝 (‖X p‖ₑ ^ (2 : ℝ))) :=
        hae_conv.mono fun p hp ↦
          ((ENNReal.continuous_rpow_const.tendsto _).comp hp.eNorm)
      have hae_eq : (fun p ↦ ‖X p‖ₑ ^ (2 : ℝ)) =ᵐ[(timeMeasure T).prod P]
          fun p ↦ liminf (fun m ↦ ‖X_m m p‖ₑ ^ (2 : ℝ)) atTop :=
        hae_lim.mono fun p hp ↦ hp.liminf_eq.symm
      rw [lintegral_congr_ae hae_eq]
      exact lintegral_liminf_le' fun m ↦ ((hXm_meas m).eNorm.pow_const 2)
    refine hliminf_le.trans ?_
    have hm_bound (m : ℕ) : ∫⁻ p, ‖X_m m p‖ₑ ^ (2 : ℝ) ∂((timeMeasure T).prod P) ≤
        (T : ℝ≥0∞) * (eLpNorm (approxKernelSeq T K hK m) 2
          (volume.restrict (Ioc 0 (T : ℝ)))) ^ (2 : ℝ) := by
      rw [lintegral_prod _ ((hXm_meas m).eNorm.pow_const 2)]
      have hinner (t : ℝ≥0) (ht : t ∈ Ioc 0 T) :
          ∫⁻ ω, ‖X_m m (t, ω)‖ₑ ^ (2 : ℝ) ∂P ≤
            (eLpNorm (approxKernelSeq T K hK m) 2 (volume.restrict (Ioc 0 (T : ℝ)))) ^ (2 : ℝ) := by
        let Y_m := hW.volterraWienerL2 (approxKernelSeq T K hK m)
          (approxKernelSeq_memLp T K hK m) t ht.2
        have h_ae := volterraWienerIBP_ae_eq_volterraWienerL2 hW hW_cont
          (approxKernelSeq_contDiff T K hK m) (approxKernelSeq_memLp T K hK m) ht.2
        have hae_en : (fun ω ↦ ‖X_m m (t, ω)‖ₑ ^ (2 : ℝ)) =ᵐ[P] fun ω ↦ ‖Y_m ω‖ₑ ^ (2 : ℝ) :=
          h_ae.mono fun ω hω ↦ by dsimp only [X_m, Y_m]; rw [Function.uncurry_apply_pair, hω]
        rw [lintegral_congr_ae hae_en]
        have hY_norm : ∫⁻ ω, ‖Y_m ω‖ₑ ^ (2 : ℝ) ∂P = ENNReal.ofReal (‖Y_m‖ ^ 2) := by
          have hpow := eLpNorm_nnreal_pow_eq_lintegral (p := (2 : ℝ≥0)) (μ := P) (by norm_num)
            (Lp.stronglyMeasurable Y_m).aestronglyMeasurable
          simp only [ENNReal.coe_ofNat, NNReal.coe_ofNat] at hpow
          have hlhs : eLpNorm (⇑Y_m) 2 P ^ (2 : ℝ) = (ENNReal.ofReal ‖Y_m‖) ^ (2 : ℝ) := by
            rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
          rw [← hpow, hlhs, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by positivity),
            Real.rpow_two]
        rw [hY_norm, IsPreBrownianReal.norm_volterraWienerL2_sq]
        have hKm := approxKernelSeq_memLp T K hK m
        have hK_norm : (eLpNorm (approxKernelSeq T K hK m) 2
            (volume.restrict (Ioc 0 (T : ℝ)))) ^ (2 : ℝ) =
            ENNReal.ofReal (∫ s in (0 : ℝ)..T, (approxKernelSeq T K hK m s) ^ 2) := by
          rw [eLpNorm_two_sq_eq_ofReal_integral hKm,
            intervalIntegral.integral_of_le T.coe_nonneg]
        rw [hK_norm]
        apply ENNReal.ofReal_le_ofReal
        rw [intervalIntegral.integral_of_le t.coe_nonneg,
          intervalIntegral.integral_of_le T.coe_nonneg]
        refine setIntegral_mono_set ?_ (ae_of_all _ fun _ ↦ sq_nonneg _)
          (Eventually.of_forall (Ioc_subset_Ioc_right (by exact_mod_cast ht.2)))
        rw [IntegrableOn]
        simpa only [Real.norm_eq_abs, sq_abs] using hKm.integrable_norm_pow (by norm_num : 2 ≠ 0)
      calc ∫⁻ t, ∫⁻ ω, ‖X_m m (t, ω)‖ₑ ^ (2 : ℝ) ∂P ∂timeMeasure T
        _ ≤ ∫⁻ _, (eLpNorm (approxKernelSeq T K hK m) 2
              (volume.restrict (Ioc 0 (T : ℝ)))) ^ (2 : ℝ) ∂timeMeasure T :=
          lintegral_mono_ae (hae_Ioc.mono fun t ht ↦ hinner t ht)
        _ = (T : ℝ≥0∞) * (eLpNorm (approxKernelSeq T K hK m) 2
              (volume.restrict (Ioc 0 (T : ℝ)))) ^ (2 : ℝ) := by
          rw [lintegral_const, timeMeasure_univ, mul_comm]
    let μ := volume.restrict (Ioc 0 (T : ℝ))
    have hupper (m : ℕ) : (T : ℝ≥0∞) * (eLpNorm (approxKernelSeq T K hK m) 2 μ) ^ (2 : ℝ) ≤
        (T : ℝ≥0∞) * (eLpNorm K 2 μ + ENNReal.ofReal ((4 : ℝ)⁻¹ ^ m)) ^ (2 : ℝ) := by
      gcongr
      have hdecom : approxKernelSeq T K hK m = K + (approxKernelSeq T K hK m - K) := by
        ext x; simp [sub_eq_add_neg]
      calc eLpNorm (approxKernelSeq T K hK m) 2 μ
        _ ≤ eLpNorm K 2 μ + eLpNorm (approxKernelSeq T K hK m - K) 2 μ := by
          conv_lhs => rw [hdecom]
          exact eLpNorm_add_le (ε := ℝ) (by norm_num : (1 : ℝ≥0∞) ≤ 2)
        _ = eLpNorm K 2 μ + eLpNorm (K - approxKernelSeq T K hK m) 2 μ := by
          rw [show approxKernelSeq T K hK m - K = -(K - approxKernelSeq T K hK m) by
            ext x; simp [sub_eq_add_neg], eLpNorm_neg]
        _ ≤ eLpNorm K 2 μ + ENNReal.ofReal ((4 : ℝ)⁻¹ ^ m) :=
          add_le_add le_rfl (approxKernelSeq_eLpNorm_le T K hK m)
    have htend_rhs : Tendsto
        (fun m ↦ (T : ℝ≥0∞) * (eLpNorm K 2 μ + ENNReal.ofReal ((4 : ℝ)⁻¹ ^ m)) ^ (2 : ℝ))
        atTop (𝓝 ((T : ℝ≥0∞) * (eLpNorm K 2 μ) ^ (2 : ℝ))) := by
      have hpow : Tendsto (fun m : ℕ ↦ (4 : ℝ)⁻¹ ^ m) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      have hof : Tendsto (fun m : ℕ ↦ ENNReal.ofReal ((4 : ℝ)⁻¹ ^ m)) atTop (𝓝 0) := by
        simpa only [Function.comp_def, ENNReal.ofReal_zero] using
          (ENNReal.continuous_ofReal.tendsto 0).comp hpow
      have hadd : Tendsto (fun m ↦ eLpNorm K 2 μ + ENNReal.ofReal ((4 : ℝ)⁻¹ ^ m)) atTop
          (𝓝 (eLpNorm K 2 μ)) := by
        simpa only [add_zero] using (tendsto_const_nhds (x := eLpNorm K 2 μ)).add hof
      have hrpow : Tendsto (fun m ↦ (eLpNorm K 2 μ + ENNReal.ofReal ((4 : ℝ)⁻¹ ^ m)) ^ (2 : ℝ))
          atTop (𝓝 ((eLpNorm K 2 μ) ^ (2 : ℝ))) :=
        ENNReal.continuous_rpow_const.continuousAt.tendsto.comp hadd
      exact ENNReal.Tendsto.const_mul hrpow (Or.inr ENNReal.coe_ne_top)
    have hle_liminf : liminf (fun m ↦ ∫⁻ p, ‖X_m m p‖ₑ ^ (2 : ℝ) ∂((timeMeasure T).prod P)) atTop ≤
        liminf (fun m ↦ (T : ℝ≥0∞) * (eLpNorm K 2 μ + ENNReal.ofReal ((4 : ℝ)⁻¹ ^ m)) ^ (2 : ℝ))
          atTop :=
      liminf_le_liminf (.of_forall fun m ↦ (hm_bound m).trans (hupper m))
    simpa only [htend_rhs.liminf_eq, ENNReal.ofReal_coe_nnreal] using hle_liminf
  have h1 := ENNReal.rpow_le_rpow hfatou (by norm_num : (0 : ℝ) ≤ 1 / 2)
  rw [← ENNReal.rpow_mul, mul_one_div_cancel two_ne_zero, ENNReal.rpow_one,
    ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul,
    mul_one_div_cancel two_ne_zero, ENNReal.rpow_one,
    ENNReal.ofReal_rpow_of_nonneg T.coe_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
    ← Real.sqrt_eq_rpow] at h1
  exact h1

/-- `Function.uncurry (volterraWienerProcess K hK W)` belongs to
`MemLp · 2 ((timeMeasure T).prod P)` when `W` is a continuous pre-Brownian motion. -/
theorem memLp_uncurry_volterraWienerProcess {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ} (hW : IsPreBrownianReal W P)
    (hW_cont : ∀ ω, Continuous (fun t ↦ W t ω)) (K : ℝ → ℝ) {T : ℝ≥0}
    (hK : MemLp K 2 (volume.restrict (Ioc 0 (T : ℝ)))) :
    MemLp (Function.uncurry (volterraWienerProcess K hK W)) 2 ((timeMeasure T).prod P) :=
  (eLpNorm_uncurry_volterraWienerProcess_le hW hW_cont K hK).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hK.eLpNorm_lt_top)

/-- Product `L²` norm bound in `ℝ`:
`∫ p, (volterraWienerProcess K hK W p.1 p.2) ^ 2 ∂((timeMeasure T).prod P) ≤`
`T * ∫ s in 0..T, K s ^ 2`. -/
theorem integral_sq_uncurry_volterraWienerProcess_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ} (hW : IsPreBrownianReal W P)
    (hW_cont : ∀ ω, Continuous (fun t ↦ W t ω)) (K : ℝ → ℝ) {T : ℝ≥0}
    (hK : MemLp K 2 (volume.restrict (Ioc 0 (T : ℝ)))) :
    ∫ p, (Function.uncurry (volterraWienerProcess K hK W) p) ^ 2 ∂((timeMeasure T).prod P) ≤
      (T : ℝ) * ∫ s in (0 : ℝ)..T, K s ^ 2 := by
  have hmem := memLp_uncurry_volterraWienerProcess hW hW_cont K hK
  have hbound := eLpNorm_uncurry_volterraWienerProcess_le hW hW_cont K hK
  have hsq_bound := ENNReal.rpow_le_rpow hbound (by norm_num : (0 : ℝ) ≤ 2)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
    ENNReal.ofReal_rpow_of_nonneg (Real.sqrt_nonneg _) (by norm_num : (0 : ℝ) ≤ 2),
    Real.rpow_two, Real.sq_sqrt T.coe_nonneg] at hsq_bound
  rw [eLpNorm_two_sq_eq_ofReal_integral hmem,
    eLpNorm_two_sq_eq_ofReal_integral hK,
    ← intervalIntegral.integral_of_le T.coe_nonneg, ← ENNReal.ofReal_mul T.coe_nonneg] at hsq_bound
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg T.coe_nonneg
    (intervalIntegral.integral_nonneg T.coe_nonneg fun _ _ ↦ sq_nonneg _))).mp hsq_bound

end VolterraProcess

end ProbabilityTheory
