module

public import PaperLib.Analysis.CoronaCauchyBeltrami.AhlforsBersSmall

import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import TauCeti.Analysis.Complex.Conformal.EntireInjection
import TauCeti.Analysis.Complex.Conformal.LocalDegree

/-!
# Ahlfors–Bers Continuous Parameter Dependence for Beltrami Solutions

This module completes the pure-proof under standard Lean axioms of
`Complex.ahlforsBers_beltrami_continuity`:

1. `exists_smooth_compact_pair_ae_approx`: simultaneously approximates a pair `(μ₁, μ₂)` of global
   `k`-Beltrami coefficients with `‖μ₁ - μ₂‖_∞ ≤ δ` by smooth compactly supported sequences
   `(μ₁ₙ, μ₂ₙ)` satisfying `‖μ₁ₙ z - μ₂ₙ z‖ ≤ δ` everywhere and converging a.e. to `(μ₁, μ₂)`.
2. `identify_limit_eq_planarRestriction`: identifies any locally uniform limit `w` of smooth
   compactly supported normalized Beltrami approximations with `planarRestriction Φ` using
   `stoilow_local_differentiableOn_comp_symm`, `TendstoLocallyUniformlyOn.differentiableOn`,
   `TauCeti.deriv_ne_zero_of_injOn`, `HasDerivAt.of_local_left_inverse`, and
   `entire_injective_eq_id_of_zero_one`.
3. `ahlforsBers_beltrami_compact_part`: proves the uniform compact planar Lipschitz estimate
   via the composition `W_m = w_{2,m}⁻¹ ∘ w_{1,m}` and `exists_linear_bound_smoothBeltrami_small`.
4. `ahlforsBers_beltrami_spherical_part` and `ahlforsBers_beltrami_continuity_proof`: lifts the
   compact planar estimate to the Riemann sphere chordal metric by inversion at `0` on `{‖z‖ > 1}`.
-/

namespace Complex.AhlforsBers

open MeasureTheory Set Filter Metric Topology Function
open scoped ENNReal NNReal ContDiff ComplexConjugate

public section

/-! ### 1. Simultaneous Smooth Compactly Supported Approximation -/

private theorem ae_tendsto_of_eLpNorm_two_le_pow {g : ℕ → ℂ → ℂ} {g₀ : ℂ → ℂ}
    (hg_meas : ∀ n, AEStronglyMeasurable (g n) volume) (hg₀_meas : AEStronglyMeasurable g₀ volume)
    (hle : ∀ (R : ℕ) (N : ℕ), R ≤ N →
      eLpNorm (g N - g₀) 2 (volume.restrict (closedBall (0 : ℂ) (R : ℝ))) ≤
        ENNReal.ofReal ((2 : ℝ)⁻¹ ^ N)) :
    ∀ᵐ z : ℂ ∂volume, Tendsto (fun n ↦ g n z) atTop (𝓝 (g₀ z)) := by
  have hball : ∀ R : ℕ, ∀ᵐ z : ℂ ∂volume,
      z ∈ closedBall (0 : ℂ) (R : ℝ) → Tendsto (fun n ↦ g n z) atTop (𝓝 (g₀ z)) := by
    intro R
    rw [← ae_restrict_iff' measurableSet_closedBall]
    set μR : Measure ℂ := volume.restrict (closedBall (0 : ℂ) (R : ℝ))
    have hterm : ∀ j : ℕ,
        ∫⁻ z, ‖g (R + j) z - g₀ z‖ₑ ^ (2 : ℝ) ∂μR ≤ ENNReal.ofReal ((4 : ℝ)⁻¹ ^ j) := by
      intro j
      have h1 := hle R (R + j) (Nat.le_add_right R j)
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top
        ((hg_meas (R + j)).sub hg₀_meas).restrict] at h1
      have h2 := ENNReal.rpow_le_rpow h1 (by norm_num : (0 : ℝ) ≤ 2)
      rw [← ENNReal.rpow_mul] at h2
      simp only [ENNReal.toReal_ofNat] at h2
      have h3 : ∫⁻ z, ‖g (R + j) z - g₀ z‖ₑ ^ (2 : ℝ) ∂μR ≤
          (ENNReal.ofReal ((2 : ℝ)⁻¹ ^ (R + j))) ^ (2 : ℝ) := by
        simpa [one_div, inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0)] using h2
      refine h3.trans ?_
      have hpow_le : ((2 : ℝ)⁻¹ ^ (R + j)) ^ (2 : ℝ) ≤ (4 : ℝ)⁻¹ ^ j := by
        rw [Real.rpow_two, ← pow_mul, mul_comm (R + j) 2, pow_mul]
        have hsq : ((2 : ℝ)⁻¹) ^ 2 = (4 : ℝ)⁻¹ := by norm_num
        rw [hsq]
        exact pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.le_add_left j R)
      rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num)]
      exact ENNReal.ofReal_le_ofReal hpow_le
    have hmeas : ∀ j : ℕ, AEMeasurable (fun z : ℂ ↦ ‖g (R + j) z - g₀ z‖ₑ ^ (2 : ℝ)) μR :=
      fun j ↦ (((hg_meas (R + j)).sub hg₀_meas).restrict.eNorm).pow_const (2 : ℝ)
    have htsum_lt : ∫⁻ z, ∑' j : ℕ, ‖g (R + j) z - g₀ z‖ₑ ^ (2 : ℝ) ∂μR < ⊤ := by
      rw [lintegral_tsum hmeas]
      calc ∑' j : ℕ, ∫⁻ z, ‖g (R + j) z - g₀ z‖ₑ ^ (2 : ℝ) ∂μR
          ≤ ∑' j : ℕ, ENNReal.ofReal ((4 : ℝ)⁻¹ ^ j) := tsum_le_tsum hterm
        _ = ENNReal.ofReal (∑' j : ℕ, (4 : ℝ)⁻¹ ^ j) := by
            rw [ENNReal.ofReal_tsum_of_nonneg (fun j ↦ by positivity)
              (summable_geometric_of_lt_one (by positivity) (by norm_num))]
        _ < ⊤ := ENNReal.ofReal_lt_top
    have hae_fin := ae_lt_top' (AEMeasurable.tsum hmeas) htsum_lt.ne
    filter_upwards [hae_fin] with z hz
    have hsum : Summable (fun j : ℕ ↦ (‖g (R + j) z - g₀ z‖ₑ ^ (2 : ℝ)).toReal) :=
      ENNReal.summable_toReal hz.ne
    have hlim_sq : Tendsto (fun j : ℕ ↦ ‖g (R + j) z - g₀ z‖ ^ 2) atTop (𝓝 0) := by
      refine hsum.tendsto_atTop_zero.congr fun j ↦ ?_
      rw [← ofReal_norm,
        ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 2),
        ENNReal.toReal_ofReal (by positivity), Real.rpow_two]
    have hlim_norm : Tendsto (fun j : ℕ ↦ ‖g (R + j) z - g₀ z‖) atTop (𝓝 0) := by
      have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hlim_sq
      rw [Real.sqrt_zero] at hsqrt
      exact hsqrt.congr fun j ↦ Real.sqrt_sq (norm_nonneg _)
    have hlim_shift : Tendsto (fun j ↦ g (R + j) z) atTop (𝓝 (g₀ z)) :=
      tendsto_iff_norm_sub_tendsto_zero.2 hlim_norm
    exact (tendsto_add_atTop_iff_nat R).1 (by simpa [Nat.add_comm] using hlim_shift)
  filter_upwards [ae_all_iff.2 hball] with z hz
  exact hz (Nat.ceil ‖z‖) (by simpa [mem_closedBall, dist_zero_right] using Nat.le_ceil ‖z‖)

private theorem exists_smooth_compact_pair_ae_approx {k δ : ℝ} (hk : IsBeltramiCoeff k)
    (hδ : 0 ≤ δ) {μ₁ μ₂ : ℂ → ℂ} (hμ₁ : IsGlobalBeltramiCoeff k μ₁)
    (hμ₂ : IsGlobalBeltramiCoeff k μ₂)
    (hdiff : eLpNorm (μ₁ - μ₂) ⊤ volume ≤ ENNReal.ofReal δ) :
    ∃ μ₁n μ₂n : ℕ → ℂ → ℂ,
      (∀ n, ContDiff ℝ ∞ (μ₁n n) ∧ ContDiff ℝ ∞ (μ₂n n)) ∧
      (∀ n, IsGlobalBeltramiCoeff k (μ₁n n) ∧ IsGlobalBeltramiCoeff k (μ₂n n)) ∧
      (∀ n, support (μ₁n n) ⊆ closedBall 0 ((n : ℝ) + 1) ∧
        support (μ₂n n) ⊆ closedBall 0 ((n : ℝ) + 1)) ∧
      (∀ n z, ‖μ₁n n z - μ₂n n z‖ ≤ δ) ∧
      (∀ᵐ z ∂volume, Tendsto (fun n ↦ μ₁n n z) atTop (𝓝 (μ₁ z))) ∧
      (∀ᵐ z ∂volume, Tendsto (fun n ↦ μ₂n n z) atTop (𝓝 (μ₂ z))) := by
  have hdiff_ae : ∀ᵐ z : ℂ ∂volume, ‖μ₁ z - μ₂ z‖ ≤ δ := by
    rw [eLpNorm_exponent_top (hμ₁.aestronglyMeasurable.sub hμ₂.aestronglyMeasurable)] at hdiff
    filter_upwards [ae_le_eLpNormEssSup (f := μ₁ - μ₂) (μ := volume)] with z hz
    have hle : ‖μ₁ z - μ₂ z‖ₑ ≤ ENNReal.ofReal δ := hz.trans hdiff
    rwa [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff hδ] at hle
  let G : Set ℂ := {z : ℂ | ‖μ₁ z‖ ≤ k ∧ ‖μ₂ z‖ ≤ k ∧ ‖μ₁ z - μ₂ z‖ ≤ δ}
  have hG_ae : ∀ᵐ z : ℂ ∂volume, z ∈ G := by
    filter_upwards [hμ₁.ae_norm_le, hμ₂.ae_norm_le, hdiff_ae] with z h1 h2 h3
    exact ⟨h1, h2, h3⟩
  let ν₁₀ : ℂ → ℂ := G.indicator μ₁
  let ν₂₀ : ℂ → ℂ := G.indicator μ₂
  have hν₁₀_ae : ν₁₀ =ᵐ[volume] μ₁ := by
    filter_upwards [hG_ae] with z hz; exact indicator_of_mem hz _
  have hν₂₀_ae : ν₂₀ =ᵐ[volume] μ₂ := by
    filter_upwards [hG_ae] with z hz; exact indicator_of_mem hz _
  have hν₁₀_le : ∀ z, ‖ν₁₀ z‖ ≤ k := fun z ↦ by
    by_cases hz : z ∈ G
    · simp only [ν₁₀, indicator_of_mem hz]; exact hz.1
    · simp only [ν₁₀, indicator_of_notMem hz, norm_zero]; exact hk.nonneg
  have hν₂₀_le : ∀ z, ‖ν₂₀ z‖ ≤ k := fun z ↦ by
    by_cases hz : z ∈ G
    · simp only [ν₂₀, indicator_of_mem hz]; exact hz.2.1
    · simp only [ν₂₀, indicator_of_notMem hz, norm_zero]; exact hk.nonneg
  have hν_diff : ∀ z, ‖ν₁₀ z - ν₂₀ z‖ ≤ δ := fun z ↦ by
    by_cases hz : z ∈ G
    · simp only [ν₁₀, ν₂₀, indicator_of_mem hz]; exact hz.2.2
    · simp only [ν₁₀, ν₂₀, indicator_of_notMem hz, sub_self, norm_zero]; exact hδ
  let τ₁ : ℕ → ℂ → ℂ := fun N ↦ (closedBall (0 : ℂ) (N : ℝ)).indicator ν₁₀
  let τ₂ : ℕ → ℂ → ℂ := fun N ↦ (closedBall (0 : ℂ) (N : ℝ)).indicator ν₂₀
  have hτ₁_le : ∀ N z, ‖τ₁ N z‖ ≤ k := fun N z ↦ by
    by_cases hz : z ∈ closedBall (0 : ℂ) (N : ℝ)
    · simp only [τ₁, indicator_of_mem hz]; exact hν₁₀_le z
    · simp only [τ₁, indicator_of_notMem hz, norm_zero]; exact hk.nonneg
  have hτ₂_le : ∀ N z, ‖τ₂ N z‖ ≤ k := fun N z ↦ by
    by_cases hz : z ∈ closedBall (0 : ℂ) (N : ℝ)
    · simp only [τ₂, indicator_of_mem hz]; exact hν₂₀_le z
    · simp only [τ₂, indicator_of_notMem hz, norm_zero]; exact hk.nonneg
  have hτ_diff : ∀ N z, ‖τ₁ N z - τ₂ N z‖ ≤ δ := fun N z ↦ by
    by_cases hz : z ∈ closedBall (0 : ℂ) (N : ℝ)
    · simp only [τ₁, τ₂, indicator_of_mem hz]; exact hν_diff z
    · simp only [τ₁, τ₂, indicator_of_notMem hz, sub_self, norm_zero]; exact hδ
  have hτ₁_bel : ∀ N, IsGlobalBeltramiCoeff k (τ₁ N) := fun N ↦
    ⟨hk, (hμ₁.aestronglyMeasurable.congr hν₁₀_ae.symm).indicator measurableSet_closedBall,
      Eventually.of_forall (hτ₁_le N)⟩
  have hτ₂_bel : ∀ N, IsGlobalBeltramiCoeff k (τ₂ N) := fun N ↦
    ⟨hk, (hμ₂.aestronglyMeasurable.congr hν₂₀_ae.symm).indicator measurableSet_closedBall,
      Eventually.of_forall (hτ₂_le N)⟩
  have hτ₁_supp : ∀ N, support (τ₁ N) ⊆ closedBall 0 (N : ℝ) := fun N ↦ support_indicator_subset
  have hτ₂_supp : ∀ N, support (τ₂ N) ⊆ closedBall 0 (N : ℝ) := fun N ↦ support_indicator_subset
  -- Choose mollification index `m_N` so both `L²` errors are `≤ 2^(-N)`.
  have hex_m : ∀ N : ℕ, ∃ m : ℕ,
      eLpNorm (mollifyBeltrami k m (τ₁ N) - τ₁ N) 2 volume ≤ ENNReal.ofReal ((2 : ℝ)⁻¹ ^ N) ∧
      eLpNorm (mollifyBeltrami k m (τ₂ N) - τ₂ N) 2 volume ≤ ENNReal.ofReal ((2 : ℝ)⁻¹ ^ N) := by
    intro N
    have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal ((2 : ℝ)⁻¹ ^ N) :=
      ENNReal.ofReal_pos.2 (by positivity)
    have h1 := (tendsto_eLpNorm_mollifyBeltrami_sub (p := 2) (by norm_num) (hτ₁_bel N)
      (hτ₁_supp N)).eventually (gt_mem_nhds hpos)
    have h2 := (tendsto_eLpNorm_mollifyBeltrami_sub (p := 2) (by norm_num) (hτ₂_bel N)
      (hτ₂_supp N)).eventually (gt_mem_nhds hpos)
    obtain ⟨m, hm1, hm2⟩ := (h1.and h2).exists
    exact ⟨m, hm1.le, hm2.le⟩
  let mN : ℕ → ℕ := fun N ↦ Classical.choose (hex_m N)
  have hmN1 : ∀ N, eLpNorm (mollifyBeltrami k (mN N) (τ₁ N) - τ₁ N) 2 volume ≤
      ENNReal.ofReal ((2 : ℝ)⁻¹ ^ N) := fun N ↦ (Classical.choose_spec (hex_m N)).1
  have hmN2 : ∀ N, eLpNorm (mollifyBeltrami k (mN N) (τ₂ N) - τ₂ N) 2 volume ≤
      ENNReal.ofReal ((2 : ℝ)⁻¹ ^ N) := fun N ↦ (Classical.choose_spec (hex_m N)).2
  let μ₁n : ℕ → ℂ → ℂ := fun N ↦ mollifyBeltrami k (mN N) (τ₁ N)
  let μ₂n : ℕ → ℂ → ℂ := fun N ↦ mollifyBeltrami k (mN N) (τ₂ N)
  -- Pointwise difference bound `‖μ₁n N z - μ₂n N z‖ ≤ δ` by linearity of convolution.
  have hpair_diff : ∀ N z, ‖μ₁n N z - μ₂n N z‖ ≤ δ := fun N z ↦
    norm_mollifyBeltrami_sub_le (mN N) (hτ₁_bel N) (hτ₂_bel N) (hτ₁_le N) (hτ₂_le N)
      (hτ_diff N) z
  -- A.e. convergence `μ₁n N → μ₁` and `μ₂n N → μ₂`.
  have hae1 : ∀ᵐ z : ℂ ∂volume, Tendsto (fun N ↦ μ₁n N z) atTop (𝓝 (μ₁ z)) := by
    have hν := ae_tendsto_of_eLpNorm_two_le_pow
      (fun N ↦ (isGlobalBeltramiCoeff_mollifyBeltrami (hτ₁_bel N) (mN N)).aestronglyMeasurable)
      (hμ₁.aestronglyMeasurable.congr hν₁₀_ae.symm) fun R N hRN ↦ ?_
    · filter_upwards [hν, hν₁₀_ae] with z hz heq
      rwa [heq] at hz
    · have heq : ∀ᵐ z : ℂ ∂volume.restrict (closedBall (0 : ℂ) (R : ℝ)),
          (μ₁n N - ν₁₀) z = (μ₁n N - τ₁ N) z := by
        filter_upwards [ae_restrict_mem measurableSet_closedBall] with z hz
        have hzN : z ∈ closedBall (0 : ℂ) (N : ℝ) :=
          closedBall_subset_closedBall (Nat.cast_le.2 hRN) hz
        simp [τ₁, indicator_of_mem hzN]
      calc eLpNorm (μ₁n N - ν₁₀) 2 (volume.restrict (closedBall (0 : ℂ) (R : ℝ)))
          = eLpNorm (μ₁n N - τ₁ N) 2 (volume.restrict (closedBall (0 : ℂ) (R : ℝ))) :=
            eLpNorm_congr_ae heq
        _ ≤ eLpNorm (μ₁n N - τ₁ N) 2 volume := eLpNorm_mono_measure _ Measure.restrict_le_self
        _ ≤ ENNReal.ofReal ((2 : ℝ)⁻¹ ^ N) := hmN1 N
  have hae2 : ∀ᵐ z : ℂ ∂volume, Tendsto (fun N ↦ μ₂n N z) atTop (𝓝 (μ₂ z)) := by
    have hν := ae_tendsto_of_eLpNorm_two_le_pow
      (fun N ↦ (isGlobalBeltramiCoeff_mollifyBeltrami (hτ₂_bel N) (mN N)).aestronglyMeasurable)
      (hμ₂.aestronglyMeasurable.congr hν₂₀_ae.symm) fun R N hRN ↦ ?_
    · filter_upwards [hν, hν₂₀_ae] with z hz heq
      rwa [heq] at hz
    · have heq : ∀ᵐ z : ℂ ∂volume.restrict (closedBall (0 : ℂ) (R : ℝ)),
          (μ₂n N - ν₂₀) z = (μ₂n N - τ₂ N) z := by
        filter_upwards [ae_restrict_mem measurableSet_closedBall] with z hz
        have hzN : z ∈ closedBall (0 : ℂ) (N : ℝ) :=
          closedBall_subset_closedBall (Nat.cast_le.2 hRN) hz
        simp [τ₂, indicator_of_mem hzN]
      calc eLpNorm (μ₂n N - ν₂₀) 2 (volume.restrict (closedBall (0 : ℂ) (R : ℝ)))
          = eLpNorm (μ₂n N - τ₂ N) 2 (volume.restrict (closedBall (0 : ℂ) (R : ℝ))) :=
            eLpNorm_congr_ae heq
        _ ≤ eLpNorm (μ₂n N - τ₂ N) 2 volume := eLpNorm_mono_measure _ Measure.restrict_le_self
        _ ≤ ENNReal.ofReal ((2 : ℝ)⁻¹ ^ N) := hmN2 N
  exact ⟨μ₁n, μ₂n,
    fun N ↦ ⟨contDiff_mollifyBeltrami (hτ₁_bel N) (mN N),
      contDiff_mollifyBeltrami (hτ₂_bel N) (mN N)⟩,
    fun N ↦ ⟨isGlobalBeltramiCoeff_mollifyBeltrami (hτ₁_bel N) (mN N),
      isGlobalBeltramiCoeff_mollifyBeltrami (hτ₂_bel N) (mN N)⟩,
    fun N ↦ ⟨support_mollifyBeltrami_subset (hτ₁_supp N) (mN N),
      support_mollifyBeltrami_subset (hτ₂_supp N) (mN N)⟩,
    hpair_diff, hae1, hae2⟩

/-! ### 2. Identification of Locally Uniform Limits with `planarRestriction Φ` -/

/-- If `w_n : ℂ ≃ₜ ℂ` are `(0, 1)`-normalized `C¹` Beltrami diffeomorphisms with coefficients
`μ_n → μ` a.e. and `w_n → w`, `w_n⁻¹ → w⁻¹` uniformly on compacts, then `w = planarRestriction Φ`
for any normalized spherical `k`-Beltrami solution `Φ` for `μ`. -/
private theorem identify_limit_eq_planarRestriction {k : ℝ} (hk : IsBeltramiCoeff k)
    {μ : ℂ → ℂ} (hμ : IsGlobalBeltramiCoeff k μ)
    {Φ : OnePoint ℂ ≃ₜ OnePoint ℂ} (hΦ : IsNormalizedSphericalBeltramiSolution k μ Φ)
    {μn : ℕ → ℂ → ℂ} (hμn : ∀ n, IsGlobalBeltramiCoeff k (μn n))
    (hμn_ae : ∀ᵐ z ∂volume, Tendsto (fun n ↦ μn n z) atTop (𝓝 (μ z)))
    {wn : ℕ → (ℂ ≃ₜ ℂ)}
    (hwn_c1 : ∀ n, ∃ a : ℂ → ℂ, Continuous a ∧ (∀ z, a z ≠ 0) ∧ ContDiff ℝ 1 (wn n) ∧
      (∀ z, HasFDerivAt (wn n) (wirtingerCLM (a z) (μn n z * a z)) z) ∧
      wn n 0 = 0 ∧ wn n 1 = 1)
    {w : ℂ ≃ₜ ℂ}
    (hw_lim : ∀ K : Set ℂ, IsCompact K →
      TendstoUniformlyOn (fun n ↦ (wn n : ℂ → ℂ)) (w : ℂ → ℂ) atTop K) :
    ∀ z : ℂ, w z = planarRestriction Φ z := by
  have hw0 : w 0 = 0 := by
    have ht := (hw_lim {0} isCompact_singleton).tendsto_at (mem_singleton (0 : ℂ))
    have hconst : (fun n ↦ wn n 0) = fun _ ↦ (0 : ℂ) := by
      ext n; exact (hwn_c1 n).choose_spec.2.2.2.2.1
    rw [hconst] at ht
    exact tendsto_nhds_unique ht tendsto_const_nhds
  have hw1 : w 1 = 1 := by
    have ht := (hw_lim {1} isCompact_singleton).tendsto_at (mem_singleton (1 : ℂ))
    have hconst : (fun n ↦ wn n 1) = fun _ ↦ (1 : ℂ) := by
      ext n; exact (hwn_c1 n).choose_spec.2.2.2.2.2
    rw [hconst] at ht
    exact tendsto_nhds_unique ht tendsto_const_nhds
  let f : ℂ → ℂ := planarRestriction Φ
  let fe : ℂ ≃ₜ ℂ := planarHomeomorphOfFixInfty Φ hΦ.map_infty
  have hf_cont : Continuous f := fe.continuous
  have hf_inj : Injective f := fe.injective
  have hf0 : f 0 = 0 := hΦ.planarRestriction_zero
  have hf1 : f 1 = 1 := hΦ.planarRestriction_one
  have hdom : {z : ℂ | Φ z ≠ OnePoint.infty} = univ := by
    ext z
    simp only [mem_ofPred_eq, mem_univ, iff_true]
    intro h
    exact OnePoint.coe_ne_infty z (Φ.injective (h.trans hΦ.map_infty.symm))
  have hqc : IsQuasiconformalHomeomorphOn (maximalDilatation k) f univ (f '' univ) := by
    simpa only [f, hdom] using hΦ.1.2.1
  have hbel_f : ∀ᵐ z : ℂ ∂volume,
      planarWirtingerDerivBar f z = μ z * planarWirtingerDeriv f z := by
    simpa only [f, hdom, Measure.restrict_univ] using hΦ.1.2.2
  obtain ⟨p, hp2, _, hcontr_all⟩ := exists_beurlingLp_exponent_mul_norm_lt_one hk
  have : Fact (1 ≤ (p : ℝ≥0∞)) := fact_one_le_of_two_lt hp2
  have hcontr := hcontr_all
  -- Prove `f ∘ w.symm` is entire, hence `id` by `entire_injective_eq_id_of_zero_one`.
  have hhol : Differentiable ℂ (f ∘ w.symm) := by
    intro u₀
    set z₀ := w.symm u₀
    let N : ℕ := Nat.floor ‖z₀‖ + 1
    have hN_nn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
    have hz₀_ball : z₀ ∈ ball (0 : ℂ) (N : ℝ) := by
      simp only [mem_ball, dist_zero_right, N, Nat.cast_add, Nat.cast_one]
      exact Nat.lt_floor_add_one ‖z₀‖
    let Ω : TopologicalSpace.Opens ℂ := ⟨ball (0 : ℂ) (N : ℝ), isOpen_ball⟩
    let ν : ℂ → ℂ := (closedBall (0 : ℂ) (N : ℝ)).indicator μ
    let νn : ℕ → ℂ → ℂ := fun n ↦ (closedBall (0 : ℂ) (N : ℝ)).indicator (μn n)
    have hν : IsGlobalBeltramiCoeff k ν := by
      refine ⟨hk, hμ.aestronglyMeasurable.indicator measurableSet_closedBall, ?_⟩
      filter_upwards [hμ.ae_norm_le] with z hz
      by_cases hmem : z ∈ closedBall (0 : ℂ) (N : ℝ)
      · simp only [ν, indicator_of_mem hmem]; exact hz
      · simp only [ν, indicator_of_notMem hmem, norm_zero]; exact hk.nonneg
    have hνn : ∀ n, IsGlobalBeltramiCoeff k (νn n) := fun n ↦ by
      refine ⟨hk, (hμn n).aestronglyMeasurable.indicator measurableSet_closedBall, ?_⟩
      filter_upwards [(hμn n).ae_norm_le] with z hz
      by_cases hmem : z ∈ closedBall (0 : ℂ) (N : ℝ)
      · simp only [νn, indicator_of_mem hmem]; exact hz
      · simp only [νn, indicator_of_notMem hmem, norm_zero]; exact hk.nonneg
    have hsupp_ν : support ν ⊆ closedBall 0 (N : ℝ) := support_indicator_subset
    have hsupp_νn : ∀ n, support (νn n) ⊆ closedBall 0 (N : ℝ) := fun _ ↦ support_indicator_subset
    have hνn_ae : ∀ᵐ z ∂volume, Tendsto (fun n ↦ νn n z) atTop (𝓝 (ν z)) := by
      filter_upwards [hμn_ae] with z hz
      by_cases hmem : z ∈ closedBall (0 : ℂ) (N : ℝ)
      · simpa [νn, ν, indicator_of_mem hmem] using hz
      · simp [νn, ν, indicator_of_notMem hmem]
    let F := principalBeltramiHomeomorph hp2 hN_nn hν hsupp_ν hcontr
    let Fn : ℕ → (ℂ ≃ₜ ℂ) :=
      fun n ↦ principalBeltramiHomeomorph hp2 hN_nn (hνn n) (hsupp_νn n) hcontr
    have hFn_symm_lim : TendstoUniformly (fun n ↦ ((Fn n).symm : ℂ → ℂ)) (F.symm : ℂ → ℂ) atTop :=
      tendstoUniformly_principalBeltramiHomeomorph_symm_of_ae_tendsto hp2 hN_nn hνn hν
        hsupp_νn hsupp_ν hcontr hνn_ae
    -- Step A: `f ∘ F.symm` is holomorphic on `F '' Ω`.
    have hfF_hol : DifferentiableOn ℂ (f ∘ F.symm) (F '' (Ω : Set ℂ)) := by
      refine stoilow_local_differentiableOn_comp_symm hp2 hN_nn hν hsupp_ν hcontr
        hf_cont.continuousOn (hqc.isACLOn.mono (subset_univ _))
        (hqc.locallyIntegrableOn.mono_set (subset_univ _))
        (ae_restrict_of_ae_restrict_of_subset (subset_univ _) hqc.ae_differentiableAt) ?_
      filter_upwards [ae_restrict_of_ae hbel_f, ae_restrict_mem Ω.isOpen.measurableSet] with
        z hbz hz
      dsimp only [ν]
      rw [hbz, indicator_of_mem (ball_subset_closedBall hz)]
    -- Step B: `wn n ∘ (Fn n).symm` is holomorphic on `(Fn n) '' Ω` for every `n`.
    have hwnFn_hol : ∀ n, DifferentiableOn ℂ ((wn n) ∘ (Fn n).symm) ((Fn n) '' (Ω : Set ℂ)) := by
      intro n
      obtain ⟨an, _, _, hcd, hderiv, _, _⟩ := hwn_c1 n
      refine stoilow_local_differentiableOn_comp_symm hp2 hN_nn (hνn n) (hsupp_νn n) hcontr
        (wn n).continuous.continuousOn (isACLOn_of_contDiffOn hcd.contDiffOn)
        (((hcd.continuous_fderiv one_ne_zero).norm.pow 2).locallyIntegrable.locallyIntegrableOn _)
        (Eventually.of_forall fun z ↦ hcd.differentiable one_ne_zero z) ?_
      filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with z hz
      dsimp only [νn]
      rw [planarWirtingerDerivBar_of_hasFDerivAt_wirtingerCLM (hderiv z),
        planarWirtingerDeriv_of_hasFDerivAt_wirtingerCLM (hderiv z),
        indicator_of_mem (ball_subset_closedBall hz)]
    -- Step C: `w ∘ F.symm` is holomorphic on `F '' Ω` via `TendstoLocallyUniformlyOn`.
    have hFΩ_open : IsOpen (F '' (Ω : Set ℂ)) := F.isOpenMap _ Ω.isOpen
    have hwF_hol : DifferentiableOn ℂ (w ∘ F.symm) (F '' (Ω : Set ℂ)) := by
      intro y₀ hy₀
      obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.1 hFΩ_open y₀ hy₀
      let r₂ : ℝ := r / 2
      have hr₂_pos : 0 < r₂ := half_pos hr_pos
      have hcb_sub : closedBall y₀ r₂ ⊆ F '' (Ω : Set ℂ) :=
        (closedBall_subset_ball (half_lt_self hr_pos)).trans hr_sub
      -- Compact `F.symm '' closedBall y₀ r₂ ⊆ ball 0 N` stays at positive margin `δ₀` from `N`.
      have hne_cb : (closedBall y₀ r₂).Nonempty := ⟨y₀, mem_closedBall_self hr₂_pos.le⟩
      obtain ⟨y_max, hy_max_mem, hy_max⟩ := (isCompact_closedBall y₀ r₂).exists_isMaxOn hne_cb
        (F.symm.continuous.norm.continuousOn)
      have hmax_lt : ‖F.symm y_max‖ < (N : ℝ) := by
        obtain ⟨x, hx, hFx⟩ := hcb_sub hy_max_mem
        rw [← hFx, F.symm_apply_apply]
        simpa [Ω, mem_ball, dist_zero_right] using hx
      let δ₀ : ℝ := ((N : ℝ) - ‖F.symm y_max‖) / 2
      have hδ₀_pos : 0 < δ₀ := half_pos (sub_pos.2 hmax_lt)
      have hev_dom : ∀ᶠ n in atTop, closedBall y₀ r₂ ⊆ (Fn n) '' (Ω : Set ℂ) := by
        filter_upwards [Metric.tendstoUniformly_iff.1 hFn_symm_lim δ₀ hδ₀_pos] with n hn y hy
        have hdist : ‖(Fn n).symm y - F.symm y‖ < δ₀ := by
          rw [← dist_eq_norm, dist_comm]; exact hn y
        have hFy_le : ‖F.symm y‖ ≤ ‖F.symm y_max‖ := hy_max hy
        have hlt : ‖(Fn n).symm y‖ < (N : ℝ) := by
          have htri := norm_le_insert' ((Fn n).symm y) (F.symm y)
          dsimp only [δ₀] at hdist
          linarith
        refine ⟨(Fn n).symm y, ?_, (Fn n).apply_symm_apply y⟩
        simpa [Ω, mem_ball, dist_zero_right] using hlt
      have hev_hol : ∀ᶠ n in atTop, DifferentiableOn ℂ ((wn n) ∘ (Fn n).symm) (ball y₀ r₂) := by
        filter_upwards [hev_dom] with n hn
        exact (hwnFn_hol n).mono (ball_subset_closedBall.trans hn)
      have hunif_cb : TendstoUniformlyOn (fun n ↦ (wn n) ∘ (Fn n).symm) (w ∘ F.symm)
          atTop (closedBall y₀ r₂) := by
        rw [Metric.tendstoUniformlyOn_iff]
        intro ε hε
        let KF : Set ℂ := closedBall (0 : ℂ) (N : ℝ)
        have huc : UniformContinuousOn w KF :=
          (isCompact_closedBall (0 : ℂ) (N : ℝ)).uniformContinuousOn_of_continuous
            w.continuous.continuousOn
        rw [Metric.uniformContinuousOn_iff] at huc
        obtain ⟨η, hη_pos, hη⟩ := huc (ε / 2) (half_pos hε)
        have h1 := Metric.tendstoUniformly_iff.1 hFn_symm_lim η hη_pos
        have h2 := Metric.tendstoUniformlyOn_iff.1
          (hw_lim KF (isCompact_closedBall (0 : ℂ) (N : ℝ))) (ε / 2) (half_pos hε)
        filter_upwards [hev_dom, h1, h2] with n hdom_n h1n h2n y hy
        have hFy_mem : F.symm y ∈ KF := by
          obtain ⟨x, hx, hFx⟩ := hcb_sub hy
          rw [← hFx, F.symm_apply_apply]
          exact ball_subset_closedBall hx
        have hFny_mem : (Fn n).symm y ∈ KF := by
          obtain ⟨x, hx, hFx⟩ := hdom_n hy
          rw [← hFx, (Fn n).symm_apply_apply]
          exact ball_subset_closedBall hx
        have hd1 : dist (w (F.symm y)) (w ((Fn n).symm y)) < ε / 2 :=
          hη (F.symm y) hFy_mem ((Fn n).symm y) hFny_mem (h1n y)
        have hd2 : dist (w ((Fn n).symm y)) (wn n ((Fn n).symm y)) < ε / 2 :=
          h2n ((Fn n).symm y) hFny_mem
        calc dist ((w ∘ F.symm) y) (((wn n) ∘ (Fn n).symm) y)
            ≤ dist (w (F.symm y)) (w ((Fn n).symm y)) +
              dist (w ((Fn n).symm y)) (wn n ((Fn n).symm y)) := dist_triangle _ _ _
          _ < ε / 2 + ε / 2 := add_lt_add hd1 hd2
          _ = ε := add_halves ε
      have hdiff_ball : DifferentiableOn ℂ (w ∘ F.symm) (ball y₀ r₂) :=
        (hunif_cb.mono ball_subset_closedBall).tendstoLocallyUniformlyOn.differentiableOn
          hev_hol isOpen_ball
      exact (hdiff_ball.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hr₂_pos)))
        |>.differentiableWithinAt
    -- Step D: Invert `w ∘ F.symm` at `F z₀` and compose with `f ∘ F.symm`.
    have hFz₀_mem : F z₀ ∈ F '' (Ω : Set ℂ) := ⟨z₀, hz₀_ball, rfl⟩
    have hderiv_ne : deriv (w ∘ F.symm) (F z₀) ≠ 0 :=
      TauCeti.deriv_ne_zero_of_injOn hwF_hol hFΩ_open
        (w.injective.comp F.symm.injective).injOn hFz₀_mem
    have hhasDeriv : HasDerivAt (w ∘ F.symm) (deriv (w ∘ F.symm) (F z₀)) (F z₀) :=
      (hwF_hol.differentiableAt (hFΩ_open.mem_nhds hFz₀_mem)).hasDerivAt
    have hinv_diff : DifferentiableAt ℂ (F ∘ w.symm) u₀ := by
      have hleft : ∀ᶠ y in 𝓝 u₀, (w ∘ F.symm) ((F ∘ w.symm) y) = y :=
        Eventually.of_forall fun y ↦ by simp
      have hhd : HasDerivAt (F ∘ w.symm) (deriv (w ∘ F.symm) (F z₀))⁻¹ u₀ :=
        hhasDeriv.of_local_left_inverse (F.continuous.comp w.symm.continuous).continuousAt
          hderiv_ne hleft
      exact hhd.differentiableAt
    have hfF_at : DifferentiableAt ℂ (f ∘ F.symm) ((F ∘ w.symm) u₀) :=
      hfF_hol.differentiableAt (hFΩ_open.mem_nhds hFz₀_mem)
    have hcomp_eq : f ∘ w.symm = (f ∘ F.symm) ∘ (F ∘ w.symm) := by
      ext u; simp
    rw [hcomp_eq]
    exact hfF_at.comp u₀ hinv_diff
  have hcomp_id : ∀ u : ℂ, (f ∘ w.symm) u = u :=
    entire_injective_eq_id_of_zero_one hhol (hf_inj.comp w.symm.injective)
      (by simp [Function.comp_apply, w.symm_apply_eq.2 hw0.symm, hf0])
      (by simp [Function.comp_apply, w.symm_apply_eq.2 hw1.symm, hf1])
  intro z
  have h := hcomp_id (w z)
  simp only [Function.comp_apply, w.symm_apply_apply] at h
  exact h.symm

/-! ### 3. Compact Subsequence Extraction for a Smooth Approximating Pair -/

/-- Given a pair `(μ₁, μ₂)` with `‖μ₁ - μ₂‖_∞ ≤ δ` and normalized solutions `(Φ₁, Φ₂)`, extracts
smooth compactly supported sequences `(μ₁ₙ, μ₂ₙ)` with `‖μ₁ₙ z - μ₂ₙ z‖ ≤ δ` everywhere whose
`(0, 1)`-normalized `C¹` Beltrami diffeomorphisms `(w₁ₙ, w₂ₙ)` converge uniformly on compacts to
`(planarRestriction Φ₁, planarRestriction Φ₂)`. -/
private theorem exists_smooth_approx_pair {k δ : ℝ} (hk : IsBeltramiCoeff k) (hδ : 0 ≤ δ)
    {μ₁ μ₂ : ℂ → ℂ} {Φ₁ Φ₂ : OnePoint ℂ ≃ₜ OnePoint ℂ}
    (hμ₁ : IsGlobalBeltramiCoeff k μ₁) (hμ₂ : IsGlobalBeltramiCoeff k μ₂)
    (hΦ₁ : IsNormalizedSphericalBeltramiSolution k μ₁ Φ₁)
    (hΦ₂ : IsNormalizedSphericalBeltramiSolution k μ₂ Φ₂)
    (hdiff : eLpNorm (μ₁ - μ₂) ⊤ volume ≤ ENNReal.ofReal δ) :
    ∃ (μ₁n μ₂n : ℕ → ℂ → ℂ) (w₁n w₂n : ℕ → (ℂ ≃ₜ ℂ)) (a₁n a₂n : ℕ → ℂ → ℂ) (Rn : ℕ → ℝ),
      (∀ n, 0 ≤ Rn n) ∧
      (∀ n, ContDiff ℝ ∞ (μ₁n n) ∧ ContDiff ℝ ∞ (μ₂n n)) ∧
      (∀ n, IsGlobalBeltramiCoeff k (μ₁n n) ∧ IsGlobalBeltramiCoeff k (μ₂n n)) ∧
      (∀ n, support (μ₁n n) ⊆ closedBall 0 (Rn n) ∧ support (μ₂n n) ⊆ closedBall 0 (Rn n)) ∧
      (∀ n z, ‖μ₁n n z - μ₂n n z‖ ≤ δ) ∧
      (∀ n, Continuous (a₁n n) ∧ (∀ z, a₁n n z ≠ 0) ∧ ContDiff ℝ 1 (w₁n n) ∧
        ContDiff ℝ 1 (w₁n n).symm ∧
        (∀ z, HasFDerivAt (w₁n n) (wirtingerCLM (a₁n n z) (μ₁n n z * a₁n n z)) z) ∧
        w₁n n 0 = 0 ∧ w₁n n 1 = 1) ∧
      (∀ n, Continuous (a₂n n) ∧ (∀ z, a₂n n z ≠ 0) ∧ ContDiff ℝ 1 (w₂n n) ∧
        ContDiff ℝ 1 (w₂n n).symm ∧
        (∀ z, HasFDerivAt (w₂n n) (wirtingerCLM (a₂n n z) (μ₂n n z * a₂n n z)) z) ∧
        w₂n n 0 = 0 ∧ w₂n n 1 = 1) ∧
      (∀ z : ℂ, Tendsto (fun n ↦ w₁n n z) atTop (𝓝 (planarRestriction Φ₁ z)) ∧
        Tendsto (fun n ↦ w₂n n z) atTop (𝓝 (planarRestriction Φ₂ z))) := by
  obtain ⟨μ₁₀, μ₂₀, hsm, hbel, hsupp, hpair_diff, hae1, hae2⟩ :=
    exists_smooth_compact_pair_ae_approx hk hδ hμ₁ hμ₂ hdiff
  obtain ⟨p, hp2, _, hcontr_all⟩ := exists_beurlingLp_exponent_mul_norm_lt_one hk
  have : Fact (1 ≤ (p : ℝ≥0∞)) := fact_one_le_of_two_lt hp2
  have hcontr := hcontr_all
  let R₀ : ℕ → ℝ := fun n ↦ (n : ℝ) + 1
  have hR₀_nn : ∀ n, 0 ≤ R₀ n := fun n ↦ by positivity
  let w₁₀ : ℕ → (ℂ ≃ₜ ℂ) := fun n ↦
    normalizedBeltramiHomeomorph hp2 (hR₀_nn n) (hbel n).1 (hsupp n).1 hcontr
  let w₂₀ : ℕ → (ℂ ≃ₜ ℂ) := fun n ↦
    normalizedBeltramiHomeomorph hp2 (hR₀_nn n) (hbel n).2 (hsupp n).2 hcontr
  have hc1_1 : ∀ n, ∃ a : ℂ → ℂ, Continuous a ∧ (∀ z, a z ≠ 0) ∧ ContDiff ℝ 1 (w₁₀ n) ∧
      ContDiff ℝ 1 (w₁₀ n).symm ∧
      (∀ z, HasFDerivAt (w₁₀ n) (wirtingerCLM (a z) (μ₁₀ n z * a z)) z) ∧
      w₁₀ n 0 = 0 ∧ w₁₀ n 1 = 1 := fun n ↦ by
    obtain ⟨a, hac, hane, hcd, hscd, hderiv, _⟩ :=
      smooth_normalizedBeltramiHomeomorph_c1 hp2 (hR₀_nn n) (hbel n).1 (hsm n).1 (hsupp n).1 hcontr
    exact ⟨a, hac, hane, hcd, hscd, hderiv,
      normalizeHomeomorphZeroOne_zero _, normalizeHomeomorphZeroOne_one _⟩
  have hc1_2 : ∀ n, ∃ a : ℂ → ℂ, Continuous a ∧ (∀ z, a z ≠ 0) ∧ ContDiff ℝ 1 (w₂₀ n) ∧
      ContDiff ℝ 1 (w₂₀ n).symm ∧
      (∀ z, HasFDerivAt (w₂₀ n) (wirtingerCLM (a z) (μ₂₀ n z * a z)) z) ∧
      w₂₀ n 0 = 0 ∧ w₂₀ n 1 = 1 := fun n ↦ by
    obtain ⟨a, hac, hane, hcd, hscd, hderiv, _⟩ :=
      smooth_normalizedBeltramiHomeomorph_c1 hp2 (hR₀_nn n) (hbel n).2 (hsm n).2 (hsupp n).2 hcontr
    exact ⟨a, hac, hane, hcd, hscd, hderiv,
      normalizeHomeomorphZeroOne_zero _, normalizeHomeomorphZeroOne_one _⟩
  -- Extract a common subsequence along which `w₁₀, w₁₀.symm, w₂₀, w₂₀.symm` all converge uniformly
  -- on every compact subset of `ℂ`.
  have hbd_eq : ∀ (S : ℝ), 0 ≤ S →
      (∃ M > 0, ∀ n, ∀ z ∈ closedBall (0 : ℂ) S,
        (‖w₁₀ n z‖ ≤ M ∧ ‖(w₁₀ n).symm z‖ ≤ M) ∧ (‖w₂₀ n z‖ ≤ M ∧ ‖(w₂₀ n).symm z‖ ≤ M)) ∧
      (∀ ε > 0, ∃ δ' > 0, ∀ n, ∀ z₁ ∈ closedBall (0 : ℂ) S, ∀ z₂ ∈ closedBall (0 : ℂ) S,
        ‖z₁ - z₂‖ < δ' →
        (‖w₁₀ n z₁ - w₁₀ n z₂‖ < ε ∧ ‖(w₁₀ n).symm z₁ - (w₁₀ n).symm z₂‖ < ε) ∧
        (‖w₂₀ n z₁ - w₂₀ n z₂‖ < ε ∧ ‖(w₂₀ n).symm z₁ - (w₂₀ n).symm z₂‖ < ε)) := by
    intro S hS
    obtain ⟨⟨M, hM, hb⟩, heq⟩ := exists_uniform_bounds_equicontinuous_smoothBeltrami hk hS
    refine ⟨⟨M, hM, fun n z hz ↦ ?_⟩, fun ε hε ↦ ?_⟩
    · obtain ⟨a₁, _, ha₁, hcd₁, _, hd₁, h0₁, h1₁⟩ := hc1_1 n
      obtain ⟨a₂, _, ha₂, hcd₂, _, hd₂, h0₂, h1₂⟩ := hc1_2 n
      exact ⟨hb (μ₁₀ n) (w₁₀ n) a₁ (hbel n).1 (hsm n).1 ⟨R₀ n, hR₀_nn n, (hsupp n).1⟩
          hcd₁ ha₁ hd₁ h0₁ h1₁ z hz,
        hb (μ₂₀ n) (w₂₀ n) a₂ (hbel n).2 (hsm n).2 ⟨R₀ n, hR₀_nn n, (hsupp n).2⟩
          hcd₂ ha₂ hd₂ h0₂ h1₂ z hz⟩
    · obtain ⟨δ', hδ', hmod⟩ := heq ε hε
      refine ⟨δ', hδ', fun n z₁ hz₁ z₂ hz₂ hlt ↦ ?_⟩
      obtain ⟨a₁, _, ha₁, hcd₁, _, hd₁, h0₁, h1₁⟩ := hc1_1 n
      obtain ⟨a₂, _, ha₂, hcd₂, _, hd₂, h0₂, h1₂⟩ := hc1_2 n
      exact ⟨hmod (μ₁₀ n) (w₁₀ n) a₁ (hbel n).1 (hsm n).1 ⟨R₀ n, hR₀_nn n, (hsupp n).1⟩
          hcd₁ ha₁ hd₁ h0₁ h1₁ z₁ hz₁ z₂ hz₂ hlt,
        hmod (μ₂₀ n) (w₂₀ n) a₂ (hbel n).2 (hsm n).2 ⟨R₀ n, hR₀_nn n, (hsupp n).2⟩
          hcd₂ ha₂ hd₂ h0₂ h1₂ z₁ hz₁ z₂ hz₂ hlt⟩
  obtain ⟨φ₁, g₁, hφ₁, hg₁_cont, hg₁_lim⟩ :=
    exists_subseq_tendstoUniformlyOn_compact (fun n ↦ (w₁₀ n : ℂ → ℂ))
      (fun n ↦ (w₁₀ n).continuous)
      (fun S hS ↦ let ⟨⟨M, hM, hb⟩, _⟩ := hbd_eq S hS; ⟨M, hM, fun n z hz ↦ (hb n z hz).1.1⟩)
      (fun S hS ε hε ↦ let ⟨_, heq⟩ := hbd_eq S hS
        let ⟨δ', hδ', hm⟩ := heq ε hε
        ⟨δ', hδ', fun n z₁ hz₁ z₂ hz₂ hlt ↦ (hm n z₁ hz₁ z₂ hz₂ hlt).1.1⟩)
  obtain ⟨φ₂, g₁i, hφ₂, hg₁i_cont, hg₁i_lim⟩ :=
    exists_subseq_tendstoUniformlyOn_compact (fun n ↦ ((w₁₀ (φ₁ n)).symm : ℂ → ℂ))
      (fun n ↦ (w₁₀ (φ₁ n)).symm.continuous)
      (fun S hS ↦ let ⟨⟨M, hM, hb⟩, _⟩ := hbd_eq S hS; ⟨M, hM, fun n z hz ↦ (hb (φ₁ n) z hz).1.2⟩)
      (fun S hS ε hε ↦ let ⟨_, heq⟩ := hbd_eq S hS
        let ⟨δ', hδ', hm⟩ := heq ε hε
        ⟨δ', hδ', fun n z₁ hz₁ z₂ hz₂ hlt ↦ (hm (φ₁ n) z₁ hz₁ z₂ hz₂ hlt).1.2⟩)
  obtain ⟨φ₃, g₂, hφ₃, hg₂_cont, hg₂_lim⟩ :=
    exists_subseq_tendstoUniformlyOn_compact (fun n ↦ (w₂₀ (φ₁ (φ₂ n)) : ℂ → ℂ))
      (fun n ↦ (w₂₀ (φ₁ (φ₂ n))).continuous)
      (fun S hS ↦ let ⟨⟨M, hM, hb⟩, _⟩ := hbd_eq S hS
        ⟨M, hM, fun n z hz ↦ (hb (φ₁ (φ₂ n)) z hz).2.1⟩)
      (fun S hS ε hε ↦ let ⟨_, heq⟩ := hbd_eq S hS
        let ⟨δ', hδ', hm⟩ := heq ε hε
        ⟨δ', hδ', fun n z₁ hz₁ z₂ hz₂ hlt ↦ (hm (φ₁ (φ₂ n)) z₁ hz₁ z₂ hz₂ hlt).2.1⟩)
  obtain ⟨φ₄, g₂i, hφ₄, hg₂i_cont, hg₂i_lim⟩ :=
    exists_subseq_tendstoUniformlyOn_compact (fun n ↦ ((w₂₀ (φ₁ (φ₂ (φ₃ n)))).symm : ℂ → ℂ))
      (fun n ↦ (w₂₀ (φ₁ (φ₂ (φ₃ n)))).symm.continuous)
      (fun S hS ↦ let ⟨⟨M, hM, hb⟩, _⟩ := hbd_eq S hS
        ⟨M, hM, fun n z hz ↦ (hb (φ₁ (φ₂ (φ₃ n))) z hz).2.2⟩)
      (fun S hS ε hε ↦ let ⟨_, heq⟩ := hbd_eq S hS
        let ⟨δ', hδ', hm⟩ := heq ε hε
        ⟨δ', hδ', fun n z₁ hz₁ z₂ hz₂ hlt ↦ (hm (φ₁ (φ₂ (φ₃ n))) z₁ hz₁ z₂ hz₂ hlt).2.2⟩)
  let ψ : ℕ → ℕ := fun n ↦ φ₁ (φ₂ (φ₃ (φ₄ n)))
  have hψ_mono : StrictMono ψ := hφ₁.comp (hφ₂.comp (hφ₃.comp hφ₄))
  have hsub_unif : ∀ {f : ℕ → ℂ → ℂ} {g : ℂ → ℂ} {K : Set ℂ} {σ : ℕ → ℕ},
      TendstoUniformlyOn f g atTop K → StrictMono σ →
      TendstoUniformlyOn (fun n ↦ f (σ n)) g atTop K := fun h hσ ↦ by
    rw [Metric.tendstoUniformlyOn_iff] at h ⊢
    intro ε hε
    exact hσ.tendsto_atTop.eventually (h ε hε)
  have hg₁_ψ : ∀ K, IsCompact K →
      TendstoUniformlyOn (fun n ↦ (w₁₀ (ψ n) : ℂ → ℂ)) g₁ atTop K := fun K hK ↦
    hsub_unif (hg₁_lim K hK) (hφ₂.comp (hφ₃.comp hφ₄))
  have hg₁i_ψ : ∀ K, IsCompact K →
      TendstoUniformlyOn (fun n ↦ ((w₁₀ (ψ n)).symm : ℂ → ℂ)) g₁i atTop K := fun K hK ↦
    hsub_unif (hg₁i_lim K hK) (hφ₃.comp hφ₄)
  have hg₂_ψ : ∀ K, IsCompact K →
      TendstoUniformlyOn (fun n ↦ (w₂₀ (ψ n) : ℂ → ℂ)) g₂ atTop K := fun K hK ↦
    hsub_unif (hg₂_lim K hK) hφ₄
  have hg₂i_ψ : ∀ K, IsCompact K →
      TendstoUniformlyOn (fun n ↦ ((w₂₀ (ψ n)).symm : ℂ → ℂ)) g₂i atTop K := hg₂i_lim
  -- Build limit homeomorphisms `w₁, w₂ : ℂ ≃ₜ ℂ` from `(g₁, g₁i)` and `(g₂, g₂i)`.
  have hmk_homeo : ∀ {fn : ℕ → (ℂ ≃ₜ ℂ)} {g gi : ℂ → ℂ},
      Continuous g → Continuous gi →
      (∀ K, IsCompact K → TendstoUniformlyOn (fun n ↦ (fn n : ℂ → ℂ)) g atTop K) →
      (∀ K, IsCompact K → TendstoUniformlyOn (fun n ↦ ((fn n).symm : ℂ → ℂ)) gi atTop K) →
      ∃ e : ℂ ≃ₜ ℂ, (e : ℂ → ℂ) = g := by
    intro fn g gi hg hgi hlim hlimi
    have hleft : ∀ z : ℂ, gi (g z) = z := by
      intro z
      have h1 : Tendsto (fun n ↦ fn n z) atTop (𝓝 (g z)) :=
        (hlim {z} isCompact_singleton).tendsto_at (mem_singleton z)
      have hK : IsCompact (closedBall (g z) 1) := isCompact_closedBall _ _
      have h2 := Metric.tendstoUniformlyOn_iff.1 (hlimi _ hK)
      have hcomp : Tendsto (fun n ↦ (fn n).symm (fn n z)) atTop (𝓝 (gi (g z))) := by
        rw [Metric.tendsto_nhds]
        intro ε hε
        have hgi_at :=
          Metric.tendsto_nhds.1 (hgi.continuousAt (x := g z)).tendsto (ε / 2) (half_pos hε)
        have hmem_ball := h1.eventually (Metric.closedBall_mem_nhds (g z) one_pos)
        have hgi_ev := h1.eventually hgi_at
        filter_upwards [hmem_ball, hgi_ev, h2 (ε / 2) (half_pos hε)] with n hmn hgn hun
        have hd1 : dist ((fn n).symm (fn n z)) (gi (fn n z)) < ε / 2 := by
          rw [dist_comm]; exact hun (fn n z) hmn
        have hd2 : dist (gi (fn n z)) (gi (g z)) < ε / 2 := hgn
        exact (dist_triangle _ _ _).trans_lt (by linarith)
      have hconst : Tendsto (fun n ↦ (fn n).symm (fn n z)) atTop (𝓝 z) := by
        simp
      exact tendsto_nhds_unique hcomp hconst
    have hright : ∀ u : ℂ, g (gi u) = u := by
      intro u
      have h1 : Tendsto (fun n ↦ (fn n).symm u) atTop (𝓝 (gi u)) :=
        (hlimi {u} isCompact_singleton).tendsto_at (mem_singleton u)
      have hK : IsCompact (closedBall (gi u) 1) := isCompact_closedBall _ _
      have h2 := Metric.tendstoUniformlyOn_iff.1 (hlim _ hK)
      have hcomp : Tendsto (fun n ↦ fn n ((fn n).symm u)) atTop (𝓝 (g (gi u))) := by
        rw [Metric.tendsto_nhds]
        intro ε hε
        have hg_at :=
          Metric.tendsto_nhds.1 (hg.continuousAt (x := gi u)).tendsto (ε / 2) (half_pos hε)
        have hmem_ball := h1.eventually (Metric.closedBall_mem_nhds (gi u) one_pos)
        have hg_ev := h1.eventually hg_at
        filter_upwards [hmem_ball, hg_ev, h2 (ε / 2) (half_pos hε)] with n hmn hgn hun
        have hd1 : dist (fn n ((fn n).symm u)) (g ((fn n).symm u)) < ε / 2 := by
          rw [dist_comm]; exact hun ((fn n).symm u) hmn
        have hd2 : dist (g ((fn n).symm u)) (g (gi u)) < ε / 2 := hgn
        exact (dist_triangle _ _ _).trans_lt (by linarith)
      have hconst : Tendsto (fun n ↦ fn n ((fn n).symm u)) atTop (𝓝 u) := by
        simp
      exact tendsto_nhds_unique hcomp hconst
    exact ⟨⟨⟨g, gi, hleft, hright⟩, hg, hgi⟩, rfl⟩
  obtain ⟨w₁, hw₁_eq⟩ := hmk_homeo hg₁_cont hg₁i_cont hg₁_ψ hg₁i_ψ
  obtain ⟨w₂, hw₂_eq⟩ := hmk_homeo hg₂_cont hg₂i_cont hg₂_ψ hg₂i_ψ
  have hw₁_id : ∀ z, w₁ z = planarRestriction Φ₁ z :=
    identify_limit_eq_planarRestriction hk hμ₁ hΦ₁ (fun n ↦ (hbel (ψ n)).1)
      (by filter_upwards [hae1] with z hz; exact hz.comp hψ_mono.tendsto_atTop)
      (fun n ↦ let ⟨a, hac, hane, hcd, _, hd, h0, h1⟩ := hc1_1 (ψ n)
        ⟨a, hac, hane, hcd, hd, h0, h1⟩)
      (fun K hK ↦ by rw [hw₁_eq]; exact hg₁_ψ K hK)
  have hw₂_id : ∀ z, w₂ z = planarRestriction Φ₂ z :=
    identify_limit_eq_planarRestriction hk hμ₂ hΦ₂ (fun n ↦ (hbel (ψ n)).2)
      (by filter_upwards [hae2] with z hz; exact hz.comp hψ_mono.tendsto_atTop)
      (fun n ↦ let ⟨a, hac, hane, hcd, _, hd, h0, h1⟩ := hc1_2 (ψ n)
        ⟨a, hac, hane, hcd, hd, h0, h1⟩)
      (fun K hK ↦ by rw [hw₂_eq]; exact hg₂_ψ K hK)
  refine ⟨fun n ↦ μ₁₀ (ψ n), fun n ↦ μ₂₀ (ψ n), fun n ↦ w₁₀ (ψ n), fun n ↦ w₂₀ (ψ n),
    fun n ↦ Classical.choose (hc1_1 (ψ n)), fun n ↦ Classical.choose (hc1_2 (ψ n)),
    fun n ↦ R₀ (ψ n), fun n ↦ hR₀_nn (ψ n), fun n ↦ hsm (ψ n), fun n ↦ hbel (ψ n),
    fun n ↦ hsupp (ψ n), fun n z ↦ hpair_diff (ψ n) z,
    fun n ↦ Classical.choose_spec (hc1_1 (ψ n)), fun n ↦ Classical.choose_spec (hc1_2 (ψ n)),
    fun z ↦ ?_⟩
  refine ⟨?_, ?_⟩
  · have h := (hg₁_ψ {z} isCompact_singleton).tendsto_at (mem_singleton z)
    have heq : g₁ z = planarRestriction Φ₁ z := by rw [← hw₁_eq]; exact hw₁_id z
    rwa [heq] at h
  · have h := (hg₂_ψ {z} isCompact_singleton).tendsto_at (mem_singleton z)
    have heq : g₂ z = planarRestriction Φ₂ z := by rw [← hw₂_eq]; exact hw₂_id z
    rwa [heq] at h

/-! ### 4. Compact Planar Lipschitz Estimate -/

/-- Compact planar Lipschitz part of `Complex.ahlforsBers_beltrami_continuity`. -/
theorem ahlforsBers_beltrami_compact_part {k : ℝ} (hk : IsBeltramiCoeff k)
    (K : Set ℂ) (hK : IsCompact K) :
    ∃ C_K > 0, ∀ (μ₁ μ₂ : ℂ → ℂ) (Φ₁ Φ₂ : OnePoint ℂ ≃ₜ OnePoint ℂ) (δ : ℝ),
      0 ≤ δ → IsGlobalBeltramiCoeff k μ₁ → IsGlobalBeltramiCoeff k μ₂ →
      IsNormalizedSphericalBeltramiSolution k μ₁ Φ₁ →
      IsNormalizedSphericalBeltramiSolution k μ₂ Φ₂ →
      eLpNorm (μ₁ - μ₂) ⊤ volume ≤ ENNReal.ofReal δ →
      ∀ z ∈ K, ‖planarRestriction Φ₁ z - planarRestriction Φ₂ z‖ ≤ C_K * δ := by
  obtain ⟨R₀, hR₀⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
  let R : ℝ := max R₀ 1
  have hR_pos : 0 < R := lt_max_of_lt_right one_pos
  have hK_sub : K ⊆ closedBall (0 : ℂ) R :=
    hR₀.trans (closedBall_subset_closedBall (le_max_left R₀ 1))
  obtain ⟨⟨M, hM_pos, hM⟩, _⟩ :=
    exists_uniform_bounds_equicontinuous_smoothBeltrami hk hR_pos.le
  obtain ⟨C_lin, hClin_pos, hlin⟩ :=
    exists_linear_bound_smoothBeltrami_small (S := M) hM_pos.le
  have hk_sq : 0 < 1 - k ^ 2 := by nlinarith [hk.nonneg, hk.lt_one]
  let C_K : ℝ := max (4 * M / (1 - k ^ 2)) (C_lin / (1 - k ^ 2))
  have hCK_pos : 0 < C_K := lt_max_of_lt_left (div_pos (by positivity) hk_sq)
  have hk_half : IsBeltramiCoeff (1 / 2 : ℝ) := ⟨by norm_num, by norm_num⟩
  obtain ⟨p₁, hp₁2, _, hcontr₁_all⟩ := exists_beurlingLp_exponent_mul_norm_lt_one hk_half
  have : Fact (1 ≤ (p₁ : ℝ≥0∞)) := fact_one_le_of_two_lt hp₁2
  have hcontr₁ := hcontr₁_all
  refine ⟨C_K, hCK_pos, fun μ₁ μ₂ Φ₁ Φ₂ δ hδ hμ₁ hμ₂ hΦ₁ hΦ₂ hdiff z hz ↦ ?_⟩
  have hzR : z ∈ closedBall (0 : ℂ) R := hK_sub hz
  obtain ⟨μ₁n, μ₂n, w₁n, w₂n, a₁n, a₂n, Rn, hRn, hsm, hbel, hsupp, hpair_diff, hc1, hc2, hlim⟩ :=
    exists_smooth_approx_pair hk hδ hμ₁ hμ₂ hΦ₁ hΦ₂ hdiff
  -- Uniform bound `‖w₁n n z - w₂n n z‖ ≤ C_K * δ` for every `n`, then pass `n → ∞`.
  have hstep : ∀ n, ‖w₁n n z - w₂n n z‖ ≤ C_K * δ := by
    intro n
    obtain ⟨_, ha₁_ne, hw₁_cd, _, hw₁_deriv, hw₁0, hw₁1⟩ := hc1 n
    obtain ⟨ha₂_cont, ha₂_ne, hw₂_cd, hw₂_scd, hw₂_deriv, hw₂0, hw₂1⟩ := hc2 n
    have hw₁_le : ‖w₁n n z‖ ≤ M :=
      (hM (μ₁n n) (w₁n n) (a₁n n) (hbel n).1 (hsm n).1 ⟨Rn n, hRn n, (hsupp n).1⟩
        hw₁_cd ha₁_ne hw₁_deriv hw₁0 hw₁1 z hzR).1
    have hw₂_le : ‖w₂n n z‖ ≤ M :=
      (hM (μ₂n n) (w₂n n) (a₂n n) (hbel n).2 (hsm n).2 ⟨Rn n, hRn n, (hsupp n).2⟩
        hw₂_cd ha₂_ne hw₂_deriv hw₂0 hw₂1 z hzR).1
    by_cases hδ_big : (1 - k ^ 2) / 2 ≤ δ
    · have h1 : ‖w₁n n z - w₂n n z‖ ≤ 2 * M := by
        linarith [norm_sub_le (w₁n n z) (w₂n n z)]
      have h2 : 2 * M ≤ (4 * M / (1 - k ^ 2)) * δ := by
        have hmul : 2 * M * (1 - k ^ 2) ≤ 4 * M * δ := by nlinarith
        rw [div_mul_eq_mul_div, le_div_iff₀ hk_sq]
        exact hmul
      exact h1.trans (h2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hδ))
    · push Not at hδ_big
      let ε : ℝ := δ / (1 - k ^ 2)
      have hε_nn : 0 ≤ ε := div_nonneg hδ hk_sq.le
      have hε_lt : ε < 1 / 2 := by
        rw [div_lt_div_iff₀ hk_sq (by norm_num : (0 : ℝ) < 2)]
        linarith
      have hε_bel : IsBeltramiCoeff ε := ⟨hε_nn, hε_lt.trans (by norm_num)⟩
      -- Composition `W := (w₂n n).symm.trans (w₁n n)` has Beltrami coefficient `lam`
      -- with `‖lam‖ ≤ ε`.
      let W : ℂ ≃ₜ ℂ := (w₂n n).symm.trans (w₁n n)
      have hW_cd : ContDiff ℝ 1 W := hw₁_cd.comp hw₂_scd
      have hW0 : W 0 = 0 := by
        simp [W, (w₂n n).symm_apply_eq.2 hw₂0.symm, hw₁0]
      have hW1 : W 1 = 1 := by
        simp [W, (w₂n n).symm_apply_eq.2 hw₂1.symm, hw₁1]
      have hμ₁_le : ∀ x, ‖μ₁n n x‖ ≤ k :=
        norm_le_of_continuous_isGlobalBeltramiCoeff (hsm n).1.continuous (hbel n).1
      have hμ₂_le : ∀ x, ‖μ₂n n x‖ ≤ k :=
        norm_le_of_continuous_isGlobalBeltramiCoeff (hsm n).2.continuous (hbel n).2
      have hμ₂_lt1 : ∀ x, ‖μ₂n n x‖ < 1 := fun x ↦ (hμ₂_le x).trans_lt hk.lt_one
      let lam : ℂ → ℂ := fun u ↦
        let x := (w₂n n).symm u
        ((μ₁n n x - μ₂n n x) / (1 - conj (μ₂n n x) * μ₁n n x)) *
          (a₂n n x / conj (a₂n n x))
      have hden_ge : ∀ x, 1 - k ^ 2 ≤ ‖1 - conj (μ₂n n x) * μ₁n n x‖ := fun x ↦ by
        have hprod : ‖conj (μ₂n n x) * μ₁n n x‖ ≤ k ^ 2 := by
          rw [norm_mul, Complex.norm_conj]
          nlinarith [hμ₁_le x, hμ₂_le x, norm_nonneg (μ₁n n x), norm_nonneg (μ₂n n x)]
        have hrev := norm_sub_norm_le (1 : ℂ) (conj (μ₂n n x) * μ₁n n x)
        rw [norm_one] at hrev
        linarith
      have hden_ne : ∀ x, 1 - conj (μ₂n n x) * μ₁n n x ≠ 0 := fun x ↦
        norm_pos_iff.1 (hk_sq.trans_le (hden_ge x))
      have hlam_cont : Continuous lam := by
        have hc1' : Continuous (fun u ↦ μ₁n n ((w₂n n).symm u)) :=
          (hsm n).1.continuous.comp (w₂n n).symm.continuous
        have hc2' : Continuous (fun u ↦ μ₂n n ((w₂n n).symm u)) :=
          (hsm n).2.continuous.comp (w₂n n).symm.continuous
        have hca : Continuous (fun u ↦ a₂n n ((w₂n n).symm u)) :=
          ha₂_cont.comp (w₂n n).symm.continuous
        have hden_cont : Continuous (fun u ↦ 1 - conj (μ₂n n ((w₂n n).symm u)) *
            μ₁n n ((w₂n n).symm u)) :=
          continuous_const.sub ((Complex.conjCLE.continuous.comp hc2').mul hc1')
        refine ((hc1'.sub hc2').div hden_cont (fun u ↦ hden_ne _)).mul
          (hca.div (Complex.conjCLE.continuous.comp hca) fun u ↦
            (map_ne_zero (starRingEnd ℂ)).2 (ha₂_ne _))
      have hlam_norm : ∀ u, ‖lam u‖ ≤ ε := fun u ↦ by
        set x := (w₂n n).symm u
        have ha_div : ‖a₂n n x / conj (a₂n n x)‖ = 1 := by
          rw [norm_div, Complex.norm_conj, div_self (norm_ne_zero_iff.2 (ha₂_ne x))]
        change ‖((μ₁n n x - μ₂n n x) / (1 - conj (μ₂n n x) * μ₁n n x)) *
          (a₂n n x / conj (a₂n n x))‖ ≤ ε
        rw [norm_mul, ha_div, mul_one, norm_div]
        exact div_le_div₀ hδ (hpair_diff n x) hk_sq (hden_ge x)
      have hlam_ε : IsGlobalBeltramiCoeff ε lam :=
        ⟨hε_bel, hlam_cont.aestronglyMeasurable, Eventually.of_forall hlam_norm⟩
      have hlam_half : IsGlobalBeltramiCoeff (1 / 2) lam :=
        hlam_ε.mono hε_lt.le (by norm_num)
      -- Compact support of `lam`.
      have hK_img : IsCompact ((w₂n n) '' closedBall (0 : ℂ) (Rn n)) :=
        (isCompact_closedBall (0 : ℂ) (Rn n)).image (w₂n n).continuous
      obtain ⟨Rm₀, hRm₀⟩ := hK_img.isBounded.subset_closedBall (0 : ℂ)
      let Rm : ℝ := max Rm₀ 0
      have hRm_nn : 0 ≤ Rm := le_max_right Rm₀ 0
      have hsupp_lam : support lam ⊆ closedBall 0 Rm := by
        intro u hu
        have hmem_x : (w₂n n).symm u ∈ closedBall (0 : ℂ) (Rn n) := by
          by_contra hnot
          have h10 : μ₁n n ((w₂n n).symm u) = 0 := notMem_support.1 fun hm ↦ hnot ((hsupp n).1 hm)
          have h20 : μ₂n n ((w₂n n).symm u) = 0 := notMem_support.1 fun hm ↦ hnot ((hsupp n).2 hm)
          exact hu (by simp [lam, h10, h20])
        have hmem_img : u ∈ (w₂n n) '' closedBall (0 : ℂ) (Rn n) :=
          ⟨(w₂n n).symm u, hmem_x, (w₂n n).apply_symm_apply u⟩
        exact (hRm₀.trans (closedBall_subset_closedBall (le_max_left Rm₀ 0))) hmem_img
      -- Compute the Beltrami equation of `W` everywhere.
      have hw₂_symm_deriv :=
        (c1_homeomorph_symm_of_wirtingerCLM hw₂_cd ha₂_ne hμ₂_lt1 hw₂_deriv).2
      have hW_bel : ∀ u, planarWirtingerDerivBar W u = lam u * planarWirtingerDeriv W u := by
        intro u
        set x := (w₂n n).symm u
        let J : ℂ := (((1 - ‖μ₂n n x‖ ^ 2) * ‖a₂n n x‖ ^ 2 : ℝ) : ℂ)
        have hJ_pos : 0 < (1 - ‖μ₂n n x‖ ^ 2) * ‖a₂n n x‖ ^ 2 := by
          have h1 : 0 < 1 - ‖μ₂n n x‖ ^ 2 := by nlinarith [hμ₂_lt1 x, norm_nonneg (μ₂n n x)]
          have h2 : 0 < ‖a₂n n x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 (ha₂_ne x))
          positivity
        have hJ_ne : J ≠ 0 := Complex.ofReal_ne_zero.2 hJ_pos.ne'
        have hd_inv : HasFDerivAt (w₂n n).symm
            (wirtingerCLM (conj (a₂n n x) / J) (-(μ₂n n x * a₂n n x) / J)) u := by
          simpa [x, J, wirtingerCLE_symm_toContinuousLinearMap] using hw₂_symm_deriv u
        have hcomp : HasFDerivAt W
            ((wirtingerCLM (a₁n n x) (μ₁n n x * a₁n n x)).comp
              (wirtingerCLM (conj (a₂n n x) / J) (-(μ₂n n x * a₂n n x) / J))) u := by
          have hc : HasFDerivAt ((w₁n n) ∘ (w₂n n).symm)
              ((wirtingerCLM (a₁n n x) (μ₁n n x * a₁n n x)).comp
                (wirtingerCLM (conj (a₂n n x) / J) (-(μ₂n n x * a₂n n x) / J))) u :=
            (hw₁_deriv x).comp u hd_inv
          exact hc
        rw [wirtingerCLM_comp] at hcomp
        rw [planarWirtingerDeriv_of_hasFDerivAt_wirtingerCLM hcomp,
          planarWirtingerDerivBar_of_hasFDerivAt_wirtingerCLM hcomp]
        have hconj_J : conj J = J := Complex.conj_ofReal _
        have hca_ne : conj (a₂n n x) ≠ 0 := (map_ne_zero (starRingEnd ℂ)).2 (ha₂_ne x)
        have hd_ne : 1 - conj (μ₂n n x) * μ₁n n x ≠ 0 := hden_ne x
        have hd_ne' : 1 - μ₁n n x * conj (μ₂n n x) ≠ 0 := by rwa [mul_comm]
        have hlam_eq : lam u =
            ((μ₁n n x - μ₂n n x) / (1 - conj (μ₂n n x) * μ₁n n x)) *
              (a₂n n x / conj (a₂n n x)) := rfl
        rw [hlam_eq]
        simp only [map_div₀, map_neg, map_mul, Complex.conj_conj, hconj_J]
        field_simp [hJ_ne, hd_ne, hd_ne', hca_ne]
        ring
      -- Identify `W = normalizedBeltramiHomeomorph ... lam` via Stoïlow on `⊤`.
      let F_lam := principalBeltramiHomeomorph hp₁2 (by linarith : 0 ≤ Rm + 1) hlam_half
        (hsupp_lam.trans (closedBall_subset_closedBall (by linarith))) hcontr₁
      have hhol_on := stoilow_local_differentiableOn_comp_symm hp₁2 (by linarith : 0 ≤ Rm + 1)
        hlam_half (hsupp_lam.trans (closedBall_subset_closedBall (by linarith))) hcontr₁
        (Ω := ⊤) (f := W) hW_cd.continuous.continuousOn (isACLOn_of_contDiffOn hW_cd.contDiffOn)
        (((hW_cd.continuous_fderiv one_ne_zero).norm.pow 2).locallyIntegrable.locallyIntegrableOn _)
        (Eventually.of_forall fun u ↦ hW_cd.differentiable one_ne_zero u)
        (Eventually.of_forall hW_bel)
      have hhol_W : Differentiable ℂ (W ∘ F_lam.symm) := by
        rw [← differentiableOn_univ]
        have hsurj : (F_lam : ℂ → ℂ) '' ((⊤ : TopologicalSpace.Opens ℂ) : Set ℂ) = univ := by
          simp [TopologicalSpace.Opens.coe_top]
        rwa [hsurj] at hhol_on
      obtain ⟨α_c, β_c, _, haff⟩ :=
        hhol_W.exists_eq_mul_add_of_injective (W.injective.comp F_lam.symm.injective)
      have h0_eq : α_c * F_lam 0 + β_c = 0 := by
        have h := (haff (F_lam 0)).symm; simpa [Function.comp_apply, hW0] using h
      have h1_eq : α_c * F_lam 1 + β_c = 1 := by
        have h := (haff (F_lam 1)).symm; simpa [Function.comp_apply, hW1] using h
      have hD_ne : F_lam 1 - F_lam 0 ≠ 0 :=
        sub_ne_zero.2 fun h ↦ one_ne_zero (F_lam.injective h)
      have hW_eq : ∀ u, W u = (F_lam u - F_lam 0) / (F_lam 1 - F_lam 0) := by
        intro u
        have hα : α_c = (F_lam 1 - F_lam 0)⁻¹ :=
          eq_inv_of_mul_eq_one_left (by linear_combination h1_eq - h0_eq)
        have hβ : β_c = -α_c * F_lam 0 := by linear_combination h0_eq
        have h := haff (F_lam u)
        simp only [Function.comp_apply, F_lam.symm_apply_apply] at h
        rw [h, hβ, hα]
        field_simp [hD_ne]
        ring
      -- Approximate `lam` by smooth `lam_j` with `‖lam_j‖ ≤ ε` and apply `hlin`!
      obtain ⟨lam_j, hlamj_sm, hlamj_ε, hlamj_supp, hlamj_ae⟩ :=
        exists_smooth_beltrami_approx hlam_ε hsupp_lam
      have hlamj_half : ∀ j, IsGlobalBeltramiCoeff (1 / 2) (lam_j j) :=
        fun j ↦ (hlamj_ε j).mono hε_lt.le (by norm_num)
      have hlamj_le : ∀ j u, ‖lam_j j u‖ ≤ ε :=
        fun j u ↦ norm_le_of_continuous_isGlobalBeltramiCoeff (hlamj_sm j).continuous (hlamj_ε j) u
      let Fj : ℕ → (ℂ ≃ₜ ℂ) := fun j ↦
        principalBeltramiHomeomorph hp₁2 (by linarith : 0 ≤ Rm + 1)
          (hlamj_half j) (hlamj_supp j) hcontr₁
      have hFj_lim : TendstoUniformly (fun j ↦ (Fj j : ℂ → ℂ)) (F_lam : ℂ → ℂ) atTop :=
        tendstoUniformly_principalBeltramiMap_of_ae_tendsto hp₁2 (by linarith : 0 ≤ Rm + 1)
          hlamj_half hlam_half hlamj_supp
          (hsupp_lam.trans (closedBall_subset_closedBall (by linarith))) hcontr₁ hlamj_ae
      have hu_mem : w₂n n z ∈ closedBall (0 : ℂ) M := by
        simpa [mem_closedBall, dist_zero_right] using hw₂_le
      have hnorm_j : ∀ j,
          ‖(Fj j (w₂n n z) - Fj j 0) / (Fj j 1 - Fj j 0) - w₂n n z‖ ≤ C_lin * ε := fun j ↦ by
        have h := hlin hp₁2 hcontr₁ (by linarith : 0 ≤ Rm + 1) hε_nn (hlamj_half j) (hlamj_sm j)
          (hlamj_supp j) (hlamj_le j) (w₂n n z) hu_mem
        rwa [normalizedBeltramiHomeomorph_apply] at h
      have ht_u := hFj_lim.tendsto_at (w₂n n z)
      have ht_0 := hFj_lim.tendsto_at 0
      have ht_1 := hFj_lim.tendsto_at 1
      have ht_quot : Tendsto (fun j ↦ ‖(Fj j (w₂n n z) - Fj j 0) / (Fj j 1 - Fj j 0) - w₂n n z‖)
          atTop (𝓝 ‖(F_lam (w₂n n z) - F_lam 0) / (F_lam 1 - F_lam 0) - w₂n n z‖) :=
        (((ht_u.sub ht_0).div (ht_1.sub ht_0) hD_ne).sub tendsto_const_nhds).norm
      have hlim_le : ‖(F_lam (w₂n n z) - F_lam 0) / (F_lam 1 - F_lam 0) - w₂n n z‖ ≤ C_lin * ε :=
        le_of_tendsto ht_quot (Eventually.of_forall hnorm_j)
      have hW_eval : W (w₂n n z) = w₁n n z := by simp [W]
      rw [← hW_eq (w₂n n z), hW_eval] at hlim_le
      calc ‖w₁n n z - w₂n n z‖
          ≤ C_lin * (δ / (1 - k ^ 2)) := hlim_le
        _ = (C_lin / (1 - k ^ 2)) * δ := by ring
        _ ≤ C_K * δ := mul_le_mul_of_nonneg_right (le_max_right _ _) hδ
  have ht_diff : Tendsto (fun n ↦ ‖w₁n n z - w₂n n z‖) atTop
      (𝓝 ‖planarRestriction Φ₁ z - planarRestriction Φ₂ z‖) :=
    ((hlim z).1.sub (hlim z).2).norm
  exact le_of_tendsto ht_diff (Eventually.of_forall hstep)

/-! ### 5. Global Spherical Chordal Lipschitz Estimate and Main Proof -/

private theorem continuous_antipodalBeltramiPushforward_of_support {ν : ℂ → ℂ} {R : ℝ}
    (hR : 0 ≤ R) (hν_cont : Continuous ν) (hν_supp : support ν ⊆ closedBall 0 R) :
    Continuous (antipodalBeltramiPushforward ν) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx0 : x = 0
  · subst hx0
    have hr₀ : 0 < (R + 1)⁻¹ := inv_pos.2 (by linarith)
    have hev : antipodalBeltramiPushforward ν =ᶠ[𝓝 0] fun _ ↦ (0 : ℂ) := by
      filter_upwards [Metric.ball_mem_nhds 0 hr₀] with y hy
      by_cases hy0 : y = 0
      · simp [hy0]
      · have hy_lt : ‖y‖ < (R + 1)⁻¹ := by simpa [mem_ball, dist_zero_right] using hy
        have hinv_gt : R < ‖y⁻¹‖ := by
          rw [norm_inv]
          have h1 : R + 1 < ‖y‖⁻¹ :=
            (lt_inv_comm₀ (by linarith : (0 : ℝ) < R + 1) (norm_pos_iff.2 hy0)).2 hy_lt
          linarith
        have hν0 : ν y⁻¹ = 0 := notMem_support.1 fun hm ↦ by
          have hle : ‖y⁻¹‖ ≤ R := by simpa [mem_closedBall, dist_zero_right] using hν_supp hm
          linarith
        simp [antipodalBeltramiPushforward_of_ne_zero _ hy0, hν0]
    exact continuousAt_const.congr hev.symm
  · have hev : antipodalBeltramiPushforward ν =ᶠ[𝓝 x]
        fun y ↦ ν y⁻¹ * (y ^ 2 / conj (y ^ 2)) := by
      filter_upwards [isOpen_ne.mem_nhds hx0] with y hy
      exact antipodalBeltramiPushforward_of_ne_zero ν hy
    have hc_at : ContinuousAt (fun y : ℂ ↦ ν y⁻¹ * (y ^ 2 / conj (y ^ 2))) x :=
      (hν_cont.continuousAt.comp (continuousAt_inv₀ hx0)).mul
        ((continuousAt_id.pow 2).div
          (Complex.conjCLE.continuous.continuousAt.comp (continuousAt_id.pow 2))
          ((map_ne_zero (starRingEnd ℂ)).2 (pow_ne_zero 2 hx0)))
    exact hc_at.congr hev.symm

private theorem sphericalChordalDist_le_of_gt_one_smooth {k δ C₁ R : ℝ} (hk : IsBeltramiCoeff k)
    (hδ : 0 ≤ δ) (hR : 0 ≤ R)
    (hC₁ : ∀ (μ₁ μ₂ : ℂ → ℂ) (Φ₁ Φ₂ : OnePoint ℂ ≃ₜ OnePoint ℂ) (δ' : ℝ),
      0 ≤ δ' → IsGlobalBeltramiCoeff k μ₁ → IsGlobalBeltramiCoeff k μ₂ →
      IsNormalizedSphericalBeltramiSolution k μ₁ Φ₁ →
      IsNormalizedSphericalBeltramiSolution k μ₂ Φ₂ →
      eLpNorm (μ₁ - μ₂) ⊤ volume ≤ ENNReal.ofReal δ' →
      ∀ ζ ∈ closedBall (0 : ℂ) 1, ‖planarRestriction Φ₁ ζ - planarRestriction Φ₂ ζ‖ ≤ C₁ * δ')
    {μ₁ μ₂ : ℂ → ℂ} {w₁ w₂ : ℂ ≃ₜ ℂ} {a₁ a₂ : ℂ → ℂ}
    (hsm₁ : ContDiff ℝ ∞ μ₁) (hsm₂ : ContDiff ℝ ∞ μ₂)
    (hbel₁ : IsGlobalBeltramiCoeff k μ₁) (hbel₂ : IsGlobalBeltramiCoeff k μ₂)
    (hsupp₁ : support μ₁ ⊆ closedBall 0 R) (hsupp₂ : support μ₂ ⊆ closedBall 0 R)
    (hpair_diff : ∀ x, ‖μ₁ x - μ₂ x‖ ≤ δ)
    (ha₁_ne : ∀ x, a₁ x ≠ 0) (hw₁_cd : ContDiff ℝ 1 w₁)
    (hw₁_deriv : ∀ x, HasFDerivAt w₁ (wirtingerCLM (a₁ x) (μ₁ x * a₁ x)) x)
    (hw₁0 : w₁ 0 = 0) (hw₁1 : w₁ 1 = 1)
    (ha₂_ne : ∀ x, a₂ x ≠ 0) (hw₂_cd : ContDiff ℝ 1 w₂)
    (hw₂_deriv : ∀ x, HasFDerivAt w₂ (wirtingerCLM (a₂ x) (μ₂ x * a₂ x)) x)
    (hw₂0 : w₂ 0 = 0) (hw₂1 : w₂ 1 = 1)
    {z : ℂ} (hz_gt : 1 < ‖z‖) :
    sphericalChordalDist (w₁ z : OnePoint ℂ) (w₂ z : OnePoint ℂ) ≤ 2 * C₁ * δ := by
  have hz0 : z ≠ 0 := norm_pos_iff.1 (by linarith)
  let ζ : ℂ := z⁻¹
  have hζ_mem : ζ ∈ closedBall (0 : ℂ) 1 := by
    simp only [mem_closedBall, dist_zero_right, ζ, norm_inv]
    exact inv_le_one_of_one_le₀ hz_gt.le
  have hμ₁_le : ∀ x, ‖μ₁ x‖ ≤ k :=
    norm_le_of_continuous_isGlobalBeltramiCoeff hsm₁.continuous hbel₁
  have hμ₂_le : ∀ x, ‖μ₂ x‖ ≤ k :=
    norm_le_of_continuous_isGlobalBeltramiCoeff hsm₂.continuous hbel₂
  have hμ₁_lt1 : ∀ x, ‖μ₁ x‖ < 1 := fun x ↦ (hμ₁_le x).trans_lt hk.lt_one
  have hμ₂_lt1 : ∀ x, ‖μ₂ x‖ < 1 := fun x ↦ (hμ₂_le x).trans_lt hk.lt_one
  let w₁' := invertHomeomorphAtZero w₁ hw₁0
  let w₂' := invertHomeomorphAtZero w₂ hw₂0
  let μ₁' := antipodalBeltramiPushforward μ₁
  let μ₂' := antipodalBeltramiPushforward μ₂
  obtain ⟨a₁', _, ha₁'_ne, hw₁'_cd, _, hw₁'_deriv⟩ :=
    invertHomeomorphAtZero_c1 hw₁0 hR hw₁_cd ha₁_ne hμ₁_lt1 hsupp₁ hw₁_deriv
  obtain ⟨a₂', _, ha₂'_ne, hw₂'_cd, _, hw₂'_deriv⟩ :=
    invertHomeomorphAtZero_c1 hw₂0 hR hw₂_cd ha₂_ne hμ₂_lt1 hsupp₂ hw₂_deriv
  have hμ₁'_bel : IsGlobalBeltramiCoeff k μ₁' := by
    refine ⟨hk,
      (continuous_antipodalBeltramiPushforward_of_support hR hsm₁.continuous hsupp₁)
        |>.aestronglyMeasurable,
      Eventually.of_forall fun x ↦ ?_⟩
    by_cases hx0 : x = 0
    · simp [μ₁', hx0, hk.nonneg]
    · dsimp only [μ₁']
      rw [antipodalBeltramiPushforward_of_ne_zero _ hx0, norm_mul, norm_div,
        Complex.norm_conj, div_self (norm_ne_zero_iff.2 (pow_ne_zero 2 hx0)), mul_one]
      exact hμ₁_le x⁻¹
  have hμ₂'_bel : IsGlobalBeltramiCoeff k μ₂' := by
    refine ⟨hk,
      (continuous_antipodalBeltramiPushforward_of_support hR hsm₂.continuous hsupp₂)
        |>.aestronglyMeasurable,
      Eventually.of_forall fun x ↦ ?_⟩
    by_cases hx0 : x = 0
    · simp [μ₂', hx0, hk.nonneg]
    · dsimp only [μ₂']
      rw [antipodalBeltramiPushforward_of_ne_zero _ hx0, norm_mul, norm_div,
        Complex.norm_conj, div_self (norm_ne_zero_iff.2 (pow_ne_zero 2 hx0)), mul_one]
      exact hμ₂_le x⁻¹
  have hsol₁' : IsNormalizedSphericalBeltramiSolution k μ₁' (onePointHomeomorph w₁') :=
    isNormalizedSphericalBeltramiSolution_of_c1 hk hw₁'_cd ha₁'_ne hw₁'_deriv
      hμ₁'_bel.ae_norm_le (invertHomeomorphAtZero_zero _ hw₁0)
      (invertHomeomorphAtZero_one _ hw₁0 hw₁1)
  have hsol₂' : IsNormalizedSphericalBeltramiSolution k μ₂' (onePointHomeomorph w₂') :=
    isNormalizedSphericalBeltramiSolution_of_c1 hk hw₂'_cd ha₂'_ne hw₂'_deriv
      hμ₂'_bel.ae_norm_le (invertHomeomorphAtZero_zero _ hw₂0)
      (invertHomeomorphAtZero_one _ hw₂0 hw₂1)
  have hdiff' : eLpNorm (μ₁' - μ₂') ⊤ volume ≤ ENNReal.ofReal δ := by
    rw [eLpNorm_exponent_top
      (hμ₁'_bel.aestronglyMeasurable.sub hμ₂'_bel.aestronglyMeasurable)]
    refine eLpNormEssSup_le_of_ae_bound (Eventually.of_forall fun x ↦ ?_)
    by_cases hx0 : x = 0
    · simp [μ₁', μ₂', hx0, hδ]
    · have heq : (μ₁' - μ₂') x = (μ₁ x⁻¹ - μ₂ x⁻¹) * (x ^ 2 / conj (x ^ 2)) := by
        simp only [Pi.sub_apply, μ₁', μ₂', antipodalBeltramiPushforward_of_ne_zero _ hx0]
        ring
      rw [heq, norm_mul, norm_div, Complex.norm_conj,
        div_self (norm_ne_zero_iff.2 (pow_ne_zero 2 hx0)), mul_one]
      exact hpair_diff x⁻¹
  have hdist' : ‖w₁' ζ - w₂' ζ‖ ≤ C₁ * δ := by
    simpa [planarRestriction_onePointHomeomorph] using
      hC₁ μ₁' μ₂' (onePointHomeomorph w₁') (onePointHomeomorph w₂') δ hδ
        hμ₁'_bel hμ₂'_bel hsol₁' hsol₂' hdiff' ζ hζ_mem
  have hw₁z_ne : w₁ z ≠ 0 := fun h ↦ hz0 (w₁.injective (h.trans hw₁0.symm))
  have hw₂z_ne : w₂ z ≠ 0 := fun h ↦ hz0 (w₂.injective (h.trans hw₂0.symm))
  have hw₁'_eq : w₁' ζ = (w₁ z)⁻¹ := by
    rw [invertHomeomorphAtZero_of_ne_zero _ hw₁0 (inv_ne_zero hz0), inv_inv]
  have hw₂'_eq : w₂' ζ = (w₂ z)⁻¹ := by
    rw [invertHomeomorphAtZero_of_ne_zero _ hw₂0 (inv_ne_zero hz0), inv_inv]
  calc sphericalChordalDist (w₁ z : OnePoint ℂ) (w₂ z : OnePoint ℂ)
      = sphericalChordalDist (((w₁ z)⁻¹ : ℂ) : OnePoint ℂ)
          (((w₂ z)⁻¹ : ℂ) : OnePoint ℂ) :=
        (sphericalChordalDist_inv_coe hw₁z_ne hw₂z_ne).symm
    _ = sphericalChordalDist (w₁' ζ : OnePoint ℂ) (w₂' ζ : OnePoint ℂ) := by
        rw [hw₁'_eq, hw₂'_eq]
    _ ≤ 2 * ‖w₁' ζ - w₂' ζ‖ := sphericalChordalDist_coe_le _ _
    _ ≤ 2 * (C₁ * δ) := by linarith
    _ = 2 * C₁ * δ := by ring

/-- Global spherical chordal Lipschitz part of `Complex.ahlforsBers_beltrami_continuity`. -/
theorem ahlforsBers_beltrami_spherical_part {k : ℝ} (hk : IsBeltramiCoeff k) :
    ∃ C_sph > 0, ∀ (μ₁ μ₂ : ℂ → ℂ) (Φ₁ Φ₂ : OnePoint ℂ ≃ₜ OnePoint ℂ) (δ : ℝ),
      0 ≤ δ → IsGlobalBeltramiCoeff k μ₁ → IsGlobalBeltramiCoeff k μ₂ →
      IsNormalizedSphericalBeltramiSolution k μ₁ Φ₁ →
      IsNormalizedSphericalBeltramiSolution k μ₂ Φ₂ →
      eLpNorm (μ₁ - μ₂) ⊤ volume ≤ ENNReal.ofReal δ →
      ∀ p : OnePoint ℂ, sphericalChordalDist (Φ₁ p) (Φ₂ p) ≤ C_sph * δ := by
  obtain ⟨C₁, hC₁_pos, hC₁⟩ :=
    ahlforsBers_beltrami_compact_part hk (closedBall (0 : ℂ) 1) (isCompact_closedBall (0 : ℂ) 1)
  refine ⟨2 * C₁, by positivity, fun μ₁ μ₂ Φ₁ Φ₂ δ hδ hμ₁ hμ₂ hΦ₁ hΦ₂ hdiff p ↦ ?_⟩
  induction p using OnePoint.rec with
  | infty =>
    rw [hΦ₁.map_infty, hΦ₂.map_infty, sphericalChordalDist_self]
    positivity
  | coe z =>
    have hΦ₁_ne : Φ₁ (z : OnePoint ℂ) ≠ OnePoint.infty := fun h ↦
      OnePoint.coe_ne_infty z (Φ₁.injective (h.trans hΦ₁.map_infty.symm))
    have hΦ₂_ne : Φ₂ (z : OnePoint ℂ) ≠ OnePoint.infty := fun h ↦
      OnePoint.coe_ne_infty z (Φ₂.injective (h.trans hΦ₂.map_infty.symm))
    rw [← coe_planarRestriction_of_ne_infty hΦ₁_ne, ← coe_planarRestriction_of_ne_infty hΦ₂_ne]
    by_cases hz_le : ‖z‖ ≤ 1
    · have hmem : z ∈ closedBall (0 : ℂ) 1 := by simpa [mem_closedBall, dist_zero_right] using hz_le
      calc sphericalChordalDist (planarRestriction Φ₁ z : OnePoint ℂ)
              (planarRestriction Φ₂ z : OnePoint ℂ)
          ≤ 2 * ‖planarRestriction Φ₁ z - planarRestriction Φ₂ z‖ :=
            sphericalChordalDist_coe_le _ _
        _ ≤ 2 * (C₁ * δ) := by
            linarith [hC₁ μ₁ μ₂ Φ₁ Φ₂ δ hδ hμ₁ hμ₂ hΦ₁ hΦ₂ hdiff z hmem]
        _ = 2 * C₁ * δ := by ring
    · push Not at hz_le
      obtain ⟨μ₁n, μ₂n, w₁n, w₂n, a₁n, a₂n, Rn, hRn, hsm, hbel, hsupp, hpair_diff,
        hc1, hc2, hlim⟩ := exists_smooth_approx_pair hk hδ hμ₁ hμ₂ hΦ₁ hΦ₂ hdiff
      have hstep_sph : ∀ n,
          sphericalChordalDist (w₁n n z : OnePoint ℂ) (w₂n n z : OnePoint ℂ) ≤ 2 * C₁ * δ := by
        intro n
        obtain ⟨_, ha₁_ne, hw₁_cd, _, hw₁_deriv, hw₁0, hw₁1⟩ := hc1 n
        obtain ⟨_, ha₂_ne, hw₂_cd, _, hw₂_deriv, hw₂0, hw₂1⟩ := hc2 n
        exact sphericalChordalDist_le_of_gt_one_smooth hk hδ (hRn n) hC₁
          (hsm n).1 (hsm n).2 (hbel n).1 (hbel n).2 (hsupp n).1 (hsupp n).2 (hpair_diff n)
          ha₁_ne hw₁_cd hw₁_deriv hw₁0 hw₁1 ha₂_ne hw₂_cd hw₂_deriv hw₂0 hw₂1 hz_le
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      have h1 := Metric.tendsto_nhds.1 (hlim z).1 (ε / 4) (by positivity)
      have h2 := Metric.tendsto_nhds.1 (hlim z).2 (ε / 4) (by positivity)
      obtain ⟨n, hn1, hn2⟩ := (h1.and h2).exists
      have ht1 := sphericalChordalDist_triangle
        (planarRestriction Φ₁ z : OnePoint ℂ) (w₁n n z : OnePoint ℂ)
        (planarRestriction Φ₂ z : OnePoint ℂ)
      have ht2 := sphericalChordalDist_triangle
        (w₁n n z : OnePoint ℂ) (w₂n n z : OnePoint ℂ)
        (planarRestriction Φ₂ z : OnePoint ℂ)
      have hd1 : sphericalChordalDist (planarRestriction Φ₁ z : OnePoint ℂ)
          (w₁n n z : OnePoint ℂ) ≤ 2 * ‖planarRestriction Φ₁ z - w₁n n z‖ :=
        sphericalChordalDist_coe_le _ _
      have hd2 : sphericalChordalDist (w₂n n z : OnePoint ℂ)
          (planarRestriction Φ₂ z : OnePoint ℂ) ≤ 2 * ‖w₂n n z - planarRestriction Φ₂ z‖ :=
        sphericalChordalDist_coe_le _ _
      have hn1' : ‖planarRestriction Φ₁ z - w₁n n z‖ < ε / 4 := by
        rw [norm_sub_rev, ← dist_eq_norm]; exact hn1
      have hn2' : ‖w₂n n z - planarRestriction Φ₂ z‖ < ε / 4 := by
        rw [← dist_eq_norm]; exact hn2
      linarith [hstep_sph n]

/-- Pure-proof under standard Lean axioms of `Complex.ahlforsBers_beltrami_continuity`. -/
theorem ahlforsBers_beltrami_continuity_proof {k : ℝ} (hk : IsBeltramiCoeff k) :
    (∀ K : Set ℂ, IsCompact K →
      ∃ C_K > 0, ∀ (μ₁ μ₂ : ℂ → ℂ) (Φ₁ Φ₂ : OnePoint ℂ ≃ₜ OnePoint ℂ) (δ : ℝ),
        0 ≤ δ → IsGlobalBeltramiCoeff k μ₁ → IsGlobalBeltramiCoeff k μ₂ →
        IsNormalizedSphericalBeltramiSolution k μ₁ Φ₁ →
        IsNormalizedSphericalBeltramiSolution k μ₂ Φ₂ →
        eLpNorm (μ₁ - μ₂) ⊤ volume ≤ ENNReal.ofReal δ →
        ∀ z ∈ K, ‖planarRestriction Φ₁ z - planarRestriction Φ₂ z‖ ≤ C_K * δ) ∧
    (∃ C_sph > 0, ∀ (μ₁ μ₂ : ℂ → ℂ) (Φ₁ Φ₂ : OnePoint ℂ ≃ₜ OnePoint ℂ) (δ : ℝ),
      0 ≤ δ → IsGlobalBeltramiCoeff k μ₁ → IsGlobalBeltramiCoeff k μ₂ →
      IsNormalizedSphericalBeltramiSolution k μ₁ Φ₁ →
      IsNormalizedSphericalBeltramiSolution k μ₂ Φ₂ →
      eLpNorm (μ₁ - μ₂) ⊤ volume ≤ ENNReal.ofReal δ →
      ∀ p : OnePoint ℂ, sphericalChordalDist (Φ₁ p) (Φ₂ p) ≤ C_sph * δ) :=
  ⟨ahlforsBers_beltrami_compact_part hk, ahlforsBers_beltrami_spherical_part hk⟩

end

end Complex.AhlforsBers
