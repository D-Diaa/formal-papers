module

public import PaperLib.Analysis.FrequencyEnvelope.Commutator
public import PaperLib.Analysis.FrequencyEnvelope.Envelope

import PaperLib.Analysis.ParadifferentialPropagation.BonyDecomposition
import TauCeti.Analysis.Distribution.TemperedDistribution.LittlewoodPaley
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.SpecialFunctions.Pow.Real

/-!
# Frequency-Envelope Dyadic Bounds and Product Estimates

Building on the Littlewood–Paley frequency envelopes in
`PaperLib.Analysis.FrequencyEnvelope.Envelope` and the Sobolev algebra structure in
`PaperLib.Analysis.FrequencyEnvelope.Commutator`, this module proves:

1. **Fourier-side dyadic bounds**: `L²` contraction `‖P_k u‖_{L²} ≤ ‖inclusion hs u‖`,
   reverse Bernstein decay `‖P_k u‖_{L²} ≤ (2 / φ.rIn)^s 2^{-s k} ‖u‖_{H^s}`,
   and derivative Bernstein bound `‖P_k (∂_x u)‖_{L²} ≤ 2π φ.rOut 2^k ‖P_k u‖_{L²}`.
2. **Envelope product estimates**: Moser–Bony `L^∞` and `H^s` frequency-envelope product bounds
   for `mulCLM` (`0 < δ < σ`), plus the one-sided linear bound for `(1 + u) r = r + u r`.

## Main declarations

* `BesselPotentialSpace.norm_dyadicBlock_le_norm_inclusion`,
  `BesselPotentialSpace.norm_dyadicBlock_le_rpow_norm`,
  `BesselPotentialSpace.norm_dyadicBlock_derivCLM_le`: Fourier-side `L²` dyadic block bounds.
* `BesselPotentialSpace.exists_envelopeNorm_mulCLM_linfty_le`,
  `BesselPotentialSpace.exists_envelopeNorm_mulCLM_le`,
  `BesselPotentialSpace.exists_envelopeNorm_add_mulCLM_le`: envelope product estimates.
-/

public section

noncomputable section

open Distribution MeasureTheory FourierTransform TemperedDistribution Filter Topology Metric
  ContinuousLinearMap
open scoped ENNReal SchwartzMap BesselPotentialSpace Convolution ContDiff ZeroAtInfty LineDeriv

namespace BesselPotentialSpace


section DyadicFourierHelpers

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [CompleteSpace F]

private theorem lp_eq_of_toDistr_eq' {f g : Lp F 2 (volume : Measure E)}
    (h : (f : 𝓢'(E, F)) = (g : 𝓢'(E, F))) : f = g :=
  LinearMap.ker_eq_bot.1 Lp.ker_toTemperedDistributionCLM_eq_bot h

private theorem memLp_inhomogeneousLittlewoodPaley (φ : ContDiffBump (0 : E)) (k : ℕ) :
    MemLp (fun ξ : E ↦ (φ.inhomogeneousLittlewoodPaley k ξ : ℂ)) ∞ (volume : Measure E) :=
  memLp_top_of_bound
    (Complex.continuous_ofReal.comp
      (φ.contDiff_inhomogeneousLittlewoodPaley (n := 0) k).continuous).aestronglyMeasurable
    1 (.of_forall fun ξ ↦ by
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact φ.abs_inhomogeneousLittlewoodPaley_le_one k ξ)

private theorem fourier_dyadicBlock_ae (φ : ContDiffBump (0 : E)) {s : ℝ} (hs : 0 ≤ s)
    (k : ℕ)
    (u : H^{s}(E, F)) :
    (𝓕 (dyadicBlock φ k u) : Lp F 2 (volume : Measure E)) =ᵐ[volume]
      fun ξ : E ↦ (φ.inhomogeneousLittlewoodPaley k ξ : ℂ) •
        (𝓕 (inclusion hs u).toLp : Lp F 2 (volume : Measure E)) ξ := by
  have hm := memLp_inhomogeneousLittlewoodPaley φ k
  have hblk : dyadicBlock φ k u =
      Lp.fourierMultiplierCLM F (hm.toLp _) (inclusion hs u).toLp := by
    refine lp_eq_of_toDistr_eq' ?_
    rw [coe_dyadicBlock, ← toDistr_toLp_inclusion hs u, littlewoodPaleyBlock_apply]
    exact Lp.fourierMultiplierCLM_toTemperedDistribution_eq (inclusion hs u).toLp
      (φ.hasTemperateGrowth_ofReal_inhomogeneousLittlewoodPaley k) hm
  rw [hblk, Lp.fourier_fourierMultiplierCLM]
  filter_upwards [Lp.coeFn_lpSMul (r := 2) (hm.toLp _) (𝓕 (inclusion hs u).toLp),
    hm.coeFn_toLp] with ξ h₁ h₂
  rw [h₁, Pi.smul_apply', h₂]

/-- Each Littlewood–Paley block is an `L²` contraction: `‖P_k u‖_{L²} ≤ ‖inclusion hs u‖`. -/
theorem norm_dyadicBlock_le_norm_inclusion (φ : ContDiffBump (0 : E)) {s : ℝ} (hs : 0 ≤ s)
    (k : ℕ) (u : H^{s}(E, F)) :
    ‖dyadicBlock φ k u‖ ≤ ‖inclusion hs u‖ := by
  rw [← (Lp.fourierTransformₗᵢ E F).norm_map (dyadicBlock φ k u), ← norm_fourier_toLp_eq]
  change ‖𝓕 (dyadicBlock φ k u)‖ ≤ ‖𝓕 (inclusion hs u).toLp‖
  refine Lp.norm_le_norm_of_ae_le ?_
  filter_upwards [fourier_dyadicBlock_ae φ hs k u] with ξ hξ
  rw [hξ, norm_smul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_of_le_one_left (norm_nonneg _) (φ.abs_inhomogeneousLittlewoodPaley_le_one k ξ)

/-- Reverse Bernstein `L²` decay of nonzero-index Littlewood–Paley blocks on `H^{s}(E, F)`
(`s ≥ 0`): for `k ≥ 1`, `‖P_k u‖_{L²} ≤ (2 / φ.rIn)^s * 2^{-s k} * ‖u‖`. -/
theorem norm_dyadicBlock_le_rpow_norm (φ : ContDiffBump (0 : E)) {s : ℝ} (hs : 0 ≤ s)
    {k : ℕ} (hk : 1 ≤ k) (u : H^{s}(E, F)) :
    ‖dyadicBlock φ k u‖ ≤ (2 / φ.rIn) ^ s * (2 : ℝ) ^ (-s * k) * ‖u‖ := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_add_one.2 hk
  set C : ℝ := (2 / φ.rIn) ^ s * (2 : ℝ) ^ (-s * ((k' + 1 : ℕ) : ℝ))
  have hC0 : 0 ≤ C := mul_nonneg (Real.rpow_nonneg (div_nonneg zero_le_two φ.rIn_pos.le) s)
    (Real.rpow_nonneg zero_le_two _)
  rw [← (Lp.fourierTransformₗᵢ E F).norm_map (dyadicBlock φ (k' + 1) u),
    ← norm_fourier_toLp_eq u]
  change ‖𝓕 (dyadicBlock φ (k' + 1) u)‖ ≤ C * ‖𝓕 u.toLp‖
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [fourier_dyadicBlock_ae φ hs (k' + 1) u, fourier_toLp_inclusion hs u] with
    ξ h₁ h₂
  rw [h₁, h₂, smul_smul, norm_smul, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
  by_cases hξ : ‖ξ‖ ≤ (2 : ℝ) ^ k' * φ.rIn
  · rw [φ.inhomogeneousLittlewoodPaley_succ_eq_zero_of_norm_le hξ, abs_zero, zero_mul, zero_mul]
    exact mul_nonneg hC0 (norm_nonneg _)
  · push Not at hξ
    have hξ_pos : 0 < ‖ξ‖ := lt_trans (mul_pos (pow_pos two_pos _) φ.rIn_pos) hξ
    have hψ1 : |φ.inhomogeneousLittlewoodPaley (k' + 1) ξ| ≤ 1 :=
      φ.abs_inhomogeneousLittlewoodPaley_le_one _ _
    have hbessel : (1 + ‖ξ‖ ^ 2) ^ ((0 - s) / 2) ≤ C := by
      have h1 : (1 + ‖ξ‖ ^ 2) ^ ((0 - s) / 2) ≤ (‖ξ‖ ^ 2) ^ (-s / 2) := by
        rw [zero_sub]
        exact Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hξ_pos) (by linarith) (by linarith)
      have h2 : (‖ξ‖ ^ 2) ^ (-s / 2) = ‖ξ‖ ^ (-s) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg ξ)]; congr 1; push_cast; ring
      have h3 : ‖ξ‖ ^ (-s) ≤ ((2 : ℝ) ^ k' * φ.rIn) ^ (-s) :=
        Real.rpow_le_rpow_of_nonpos (mul_pos (pow_pos two_pos _) φ.rIn_pos) hξ.le (by linarith)
      have h4 : ((2 : ℝ) ^ k' * φ.rIn) ^ (-s) = C := by
        have hrIn : 0 < φ.rIn := φ.rIn_pos
        have h2k : (2 : ℝ) ^ k' * φ.rIn = (2 : ℝ) ^ ((k' + 1 : ℕ) : ℝ) * (φ.rIn / 2) := by
          rw [Nat.cast_add, Nat.cast_one, Real.rpow_add two_pos, Real.rpow_natCast,
            Real.rpow_one]
          ring
        rw [h2k, Real.mul_rpow (by positivity) (by positivity),
          ← Real.rpow_mul zero_le_two,
          show ((k' + 1 : ℕ) : ℝ) * -s = -s * ((k' + 1 : ℕ) : ℝ) by
            ring,
          Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity), inv_div, mul_comm]
      exact h1.trans (h2.le.trans (h3.trans h4.le))
    have hprod :
        |φ.inhomogeneousLittlewoodPaley (k' + 1) ξ| * (1 + ‖ξ‖ ^ 2) ^ ((0 - s) / 2) ≤
        C := (mul_le_of_le_one_left (by positivity) hψ1).trans hbessel
    exact mul_le_mul_of_nonneg_right hprod (norm_nonneg _)

/-- Bernstein `L²` derivative bound on dyadic blocks in 1D:
`‖P_k (∂_x u)‖_{L²} ≤ 2π * φ.rOut * 2^k * ‖P_k u‖_{L²}` for `s ≥ 1`. -/
theorem norm_dyadicBlock_derivCLM_le (φ : ContDiffBump (0 : ℝ)) {s : ℝ} (hs : 1 ≤ s)
    (k : ℕ)
    (u : H^{s}(ℝ)) :
    ‖dyadicBlock φ k (derivCLM s u)‖ ≤
      2 * Real.pi * φ.rOut * (2 : ℝ) ^ k * ‖dyadicBlock φ k u‖ := by
  set C : ℝ := 2 * Real.pi * φ.rOut * (2 : ℝ) ^ k
  have hC0 : 0 ≤ C := mul_nonneg (mul_nonneg (mul_nonneg zero_le_two Real.pi_pos.le)
    φ.rOut_pos.le) (by positivity)
  rw [← (Lp.fourierTransformₗᵢ ℝ ℂ).norm_map (dyadicBlock φ k (derivCLM s u)),
    ← (Lp.fourierTransformₗᵢ ℝ ℂ).norm_map (dyadicBlock φ k u)]
  change ‖𝓕 (dyadicBlock φ k (derivCLM s u))‖ ≤ C * ‖𝓕 (dyadicBlock φ k u)‖
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [fourier_dyadicBlock_ae φ (by linarith : (0 : ℝ) ≤ s - 1) k (derivCLM s u),
    fourier_dyadicBlock_ae φ (by linarith : (0 : ℝ) ≤ s) k u,
    fourier_toLp_inclusion (by linarith : (0 : ℝ) ≤ s - 1) (derivCLM s u),
    fourier_toLp_inclusion (by linarith : (0 : ℝ) ≤ s) u,
    fourier_toLp_derivCLM s u] with ξ h₁ h₂ h₃ h₄ hd
  rw [h₁, h₂, h₃, h₄, hd]
  by_cases hξ : (2 : ℝ) ^ k * φ.rOut ≤ ‖ξ‖
  · rw [φ.inhomogeneousLittlewoodPaley_eq_zero_of_le_norm hξ]; simp
  · push Not at hξ
    have hpow : (((1 + ‖ξ‖ ^ 2) ^ ((0 - (s - 1)) / 2) : ℝ) : ℂ) *
        (((1 + ξ ^ 2) ^ (-1 / 2 : ℝ) : ℝ) : ℂ) =
        (((1 + ‖ξ‖ ^ 2) ^ ((0 - s) / 2) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, show ξ ^ 2 = ‖ξ‖ ^ 2 by simp [Real.norm_eq_abs],
        ← Real.rpow_add (by positivity)]
      congr 2; ring
    have heq_f :
        (φ.inhomogeneousLittlewoodPaley k ξ : ℂ) •
          ((((1 + ‖ξ‖ ^ 2) ^ ((0 - (s - 1)) / 2) : ℝ) : ℂ) •
            ((2 * Real.pi * Complex.I * ((ξ * (1 + ξ ^ 2) ^ (-1 / 2 : ℝ) : ℝ) : ℂ)) •
              (𝓕 u.toLp : Lp ℂ 2 (volume : Measure ℝ)) ξ)) =
        (2 * Real.pi * Complex.I * (ξ : ℂ)) •
          ((φ.inhomogeneousLittlewoodPaley k ξ : ℂ) •
            ((((1 + ‖ξ‖ ^ 2) ^ ((0 - s) / 2) : ℝ) : ℂ) •
              (𝓕 u.toLp : Lp ℂ 2 (volume : Measure ℝ)) ξ)) := by
      simp only [smul_eq_mul, Complex.ofReal_mul]
      calc (φ.inhomogeneousLittlewoodPaley k ξ : ℂ) *
            ((((1 + ‖ξ‖ ^ 2) ^ ((0 - (s - 1)) / 2) : ℝ) : ℂ) *
              (2 * (Real.pi : ℂ) * Complex.I *
                ((ξ : ℂ) * (((1 + ξ ^ 2) ^ (-1 / 2 : ℝ) : ℝ) : ℂ)) *
                  (𝓕 u.toLp : Lp ℂ 2 (volume : Measure ℝ)) ξ))
          = (2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ)) *
              ((φ.inhomogeneousLittlewoodPaley k ξ : ℂ) *
                (((((1 + ‖ξ‖ ^ 2) ^ ((0 - (s - 1)) / 2) : ℝ) : ℂ) *
                  (((1 + ξ ^ 2) ^ (-1 / 2 : ℝ) : ℝ) : ℂ)) *
                  (𝓕 u.toLp : Lp ℂ 2 (volume : Measure ℝ)) ξ)) := by ring
        _ = _ := by rw [hpow]
    rw [heq_f, norm_smul]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one, Complex.norm_real]
    calc 2 * Real.pi * ‖ξ‖ ≤ 2 * Real.pi * ((2 : ℝ) ^ k * φ.rOut) := by gcongr
      _ = C := by dsimp only [C]; ring

/-- Uniform geometric-tail sum for slowly varying envelopes:
for `0 < δ < σ` and `L : ℕ`, the tail sum
`∑'_{j ≥ k - L} 2^{σ (k - j) + δ |j - k|}` is uniformly bounded independent of `k`. -/
private theorem exists_envelope_tail_sum_le {σ δ : ℝ} (hδ0 : 0 < δ) (hδσ : δ < σ)
    (L : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ k : ℕ,
      Summable (fun j : ℕ ↦ if k - L ≤ j then
        (2 : ℝ) ^ (σ * ((k : ℝ) - (j : ℝ))) *
          (2 : ℝ) ^ (δ * |(j : ℝ) - (k : ℝ)|) else 0) ∧
      (∑' j : ℕ, if k - L ≤ j then
        (2 : ℝ) ^ (σ * ((k : ℝ) - (j : ℝ))) *
          (2 : ℝ) ^ (δ * |(j : ℝ) - (k : ℝ)|) else 0) ≤ B := by
  have hgap : 0 < σ - δ := sub_pos.2 hδσ
  have hq_lt : (2 : ℝ) ^ (-(σ - δ)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  have hq_nn : 0 ≤ (2 : ℝ) ^ (-(σ - δ)) := by positivity
  set B : ℝ := (L : ℝ) * (2 : ℝ) ^ ((σ + δ) * L) + (1 - (2 : ℝ) ^ (-(σ - δ)))⁻¹
  refine ⟨B, by positivity [sub_pos.2 hq_lt], fun k ↦ ?_⟩
  let f : ℕ → ℝ := fun j ↦
    if k - L ≤ j then
      (2 : ℝ) ^ (σ * ((k : ℝ) - (j : ℝ))) * (2 : ℝ) ^ (δ * |(j : ℝ) - (k : ℝ)|)
    else 0
  have hshift_eq : ∀ d : ℕ, f (d + k) = ((2 : ℝ) ^ (-(σ - δ))) ^ d := fun d ↦ by
    dsimp only [f]
    rw [ite_eq_left (by omega : k - L ≤ d + k), ← Real.rpow_add two_pos, ← Real.rpow_natCast,
      ← Real.rpow_mul zero_le_two]
    congr 1
    have hkd : ((d + k : ℕ) : ℝ) - (k : ℝ) = (d : ℝ) := by push_cast; ring
    have hdk : (k : ℝ) - ((d + k : ℕ) : ℝ) = -(d : ℝ) := by push_cast; ring
    rw [hkd, hdk, abs_of_nonneg (Nat.cast_nonneg d)]
    ring
  have hsum_shift : Summable (fun d : ℕ ↦ f (d + k)) := by
    simp_rw [hshift_eq]
    exact summable_geometric_of_lt_one hq_nn hq_lt
  have hsum_f : Summable f := (summable_nat_add_iff k).1 hsum_shift
  refine ⟨hsum_f, ?_⟩
  rw [← hsum_f.sum_add_tsum_nat_add k]
  have htail : ∑' d : ℕ, f (d + k) = (1 - (2 : ℝ) ^ (-(σ - δ)))⁻¹ := by
    simp_rw [hshift_eq]
    exact tsum_geometric_of_lt_one hq_nn hq_lt
  have hhead : ∑ j ∈ Finset.range k, f j ≤ (L : ℝ) * (2 : ℝ) ^ ((σ + δ) * L) := by
    have hsub : ∑ j ∈ Finset.range k, f j = ∑ j ∈ Finset.Ico (k - L) k, f j := by
      refine (Finset.sum_subset (fun j hj ↦ Finset.mem_range.2 (Finset.mem_Ico.1 hj).2)
        fun j hj hnot ↦ ?_).symm
      have hjk : j < k := Finset.mem_range.1 hj
      have hlt : ¬ k - L ≤ j := fun hle ↦ hnot (Finset.mem_Ico.2 ⟨hle, hjk⟩)
      exact ite_eq_right hlt
    rw [hsub]
    calc ∑ j ∈ Finset.Ico (k - L) k, f j
        ≤ ∑ _j ∈ Finset.Ico (k - L) k, (2 : ℝ) ^ ((σ + δ) * L) := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          have hj' := Finset.mem_Ico.1 hj
          dsimp only [f]
          rw [ite_eq_left hj'.1, ← Real.rpow_add two_pos]
          refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
          have hkj_le : (k : ℝ) - (j : ℝ) ≤ (L : ℝ) := by
            have : k ≤ j + L := by omega
            have : (k : ℝ) ≤ (j : ℝ) + (L : ℝ) := by exact_mod_cast this
            linarith
          have hjk_neg : (j : ℝ) - (k : ℝ) ≤ 0 := by
            have : (j : ℝ) ≤ (k : ℝ) := by exact_mod_cast hj'.2.le
            linarith
          rw [abs_of_nonpos hjk_neg]
          nlinarith [hδ0, hδσ]
      _ = ((Finset.Ico (k - L) k).card : ℝ) * (2 : ℝ) ^ ((σ + δ) * L) := by simp
      _ ≤ (L : ℝ) * (2 : ℝ) ^ ((σ + δ) * L) := by
          gcongr
          rw [Nat.card_Ico]
          exact_mod_cast (by omega : k - (k - L) ≤ L)
  rw [htail]
  exact add_le_add_left hhead _


/-- Extracting a dyadic block norm bound from a distributionally convergent, norm-summable `L²`
block series `∑ w_j → u.toDistr`. -/
private theorem norm_dyadicBlock_le_tsum_of_tendsto (φ : ContDiffBump (0 : E)) {σ : ℝ}
    (u : H^{σ}(E)) {w : ℕ → Lp ℂ 2 (volume : Measure E)}
    (hlim : Tendsto (fun N ↦ ∑ j ∈ Finset.range N, (w j : 𝓢'(E, ℂ))) atTop
      (𝓝 u.toDistr))
    {g : ℕ → Lp ℂ 2 (volume : Measure E)} {k : ℕ}
    (hg : ∀ j, littlewoodPaleyBlock ℂ φ k (w j : 𝓢'(E, ℂ)) = (g j : 𝓢'(E, ℂ)))
    (hg_sum : Summable (fun j : ℕ ↦ ‖g j‖)) :
    ‖dyadicBlock φ k u‖ ≤ ∑' j : ℕ, ‖g j‖ := by
  have hlim_k : Tendsto (fun N ↦ ∑ j ∈ Finset.range N, (g j : 𝓢'(E, ℂ))) atTop
      (𝓝 (dyadicBlock φ k u : 𝓢'(E, ℂ))) := by
    have h1 := ((littlewoodPaleyBlock ℂ φ k).continuous.tendsto u.toDistr).comp hlim
    rw [← coe_dyadicBlock φ k u] at h1
    refine h1.congr fun N ↦ ?_
    simp only [Function.comp_apply, map_sum, hg]
  have hlim_lp : Tendsto (fun N ↦ ∑ j ∈ Finset.range N, g j) atTop (𝓝 (∑' j, g j)) :=
    hg_sum.of_norm.hasSum.tendsto_sum_nat
  have hlim_d : Tendsto (fun N ↦ ∑ j ∈ Finset.range N, (g j : 𝓢'(E, ℂ))) atTop
      (𝓝 ((∑' j, g j : Lp ℂ 2 (volume : Measure E)) : 𝓢'(E, ℂ))) := by
    have h1 := ((Lp.toTemperedDistributionCLM ℂ (volume : Measure E) 2).continuous.tendsto _).comp
      hlim_lp
    exact h1.congr fun N ↦ by simp
  have heq : dyadicBlock φ k u = ∑' j, g j :=
    lp_eq_of_toDistr_eq' (tendsto_nhds_unique hlim_k hlim_d)
  rw [heq]
  exact norm_tsum_le_tsum_norm hg_sum

/-- Extracting a dyadic block norm bound when only finitely many terms `j ∈ S` survive `P_k`. -/
private theorem norm_dyadicBlock_le_sum_of_tendsto_of_vanish (φ : ContDiffBump (0 : E)) {σ : ℝ}
    (u : H^{σ}(E)) {w : ℕ → Lp ℂ 2 (volume : Measure E)}
    (hlim : Tendsto (fun N ↦ ∑ j ∈ Finset.range N, (w j : 𝓢'(E, ℂ))) atTop
      (𝓝 u.toDistr))
    {g : ℕ → Lp ℂ 2 (volume : Measure E)} {k : ℕ}
    (hg : ∀ j, littlewoodPaleyBlock ℂ φ k (w j : 𝓢'(E, ℂ)) = (g j : 𝓢'(E, ℂ)))
    {S : Finset ℕ}
    (hvan : ∀ j, j ∉ S → littlewoodPaleyBlock ℂ φ k (w j : 𝓢'(E, ℂ)) = 0) :
    ‖dyadicBlock φ k u‖ ≤ ∑ j ∈ S, ‖g j‖ := by
  have hlim_k :
      Tendsto (fun N ↦ ∑ j ∈ Finset.range N, littlewoodPaleyBlock ℂ φ k (w j : 𝓢'(E, ℂ)))
      atTop (𝓝 (dyadicBlock φ k u : 𝓢'(E, ℂ))) := by
    have h1 := ((littlewoodPaleyBlock ℂ φ k).continuous.tendsto u.toDistr).comp hlim
    rw [← coe_dyadicBlock φ k u] at h1
    exact h1.congr fun N ↦ by simp only [Function.comp_apply, map_sum]
  obtain ⟨M, hM⟩ : ∃ M : ℕ, ∀ j ∈ S, j < M :=
    ⟨S.sup id + 1, fun j hj ↦ Nat.lt_succ_of_le (Finset.le_sup (f := id) hj)⟩
  have hconst :
      Tendsto (fun N ↦ ∑ j ∈ Finset.range N, littlewoodPaleyBlock ℂ φ k (w j : 𝓢'(E, ℂ)))
      atTop (𝓝 ((∑ j ∈ S, g j : Lp ℂ 2 (volume : Measure E)) : 𝓢'(E, ℂ))) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop M] with N hN
    rw [Lp.toTemperedDistribution_sum]
    calc ∑ j ∈ S, (g j : 𝓢'(E, ℂ))
        = ∑ j ∈ S, littlewoodPaleyBlock ℂ φ k (w j : 𝓢'(E, ℂ)) :=
          Finset.sum_congr rfl fun j _ ↦ (hg j).symm
      _ = ∑ j ∈ Finset.range N, littlewoodPaleyBlock ℂ φ k (w j : 𝓢'(E, ℂ)) :=
          Finset.sum_subset (fun j hj ↦ Finset.mem_range.2 ((hM j hj).trans_le hN))
            fun j _ hjS ↦ hvan j hjS
  have heq : dyadicBlock φ k u = ∑ j ∈ S, g j :=
    lp_eq_of_toDistr_eq' (tendsto_nhds_unique hlim_k hconst)
  rw [heq]
  exact norm_sum_le S g


end DyadicFourierHelpers

/-! ### 2. Frequency-Envelope Product Estimates -/

section EnvelopeProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Envelope bound on Bony's low-high paraproduct `T_f g` in `H^{σ}(E)`. -/
private theorem exists_dyadicProfile_paraproduct_le (φ : ContDiffBump (0 : E)) {σ δ : ℝ}
    (hδ0 : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {c : ℕ → ℝ}, IsSlowlyVaryingEnvelope δ c →
      ∀ (f_inf : Lp ℂ ∞ (volume : Measure E)) {g : H^{σ}(E)}, HasEnvelopeBound φ σ c g →
        ∀ k : ℕ, dyadicProfile φ σ
            (TauCeti.BesovSpace.equivBesselPotentialSpace ℂ φ σ
              (TauCeti.BesovSpace.paraproductLinftyCLM φ σ 2 2 (ContinuousLinearMap.mul ℂ ℂ) f_inf
                ((TauCeti.BesovSpace.equivBesselPotentialSpace ℂ φ σ).symm g))) k ≤
          C * ‖f_inf‖ * envelopeNorm φ σ c g * c k := by
  set c₁ : ℝ := (3 / 8 : ℝ) * φ.rIn
  set c₂ : ℝ := (5 / 4 : ℝ) * φ.rOut
  obtain ⟨L₁, _, hL_lo, hL_hi⟩ :=
    TauCeti.BesovSpace.exists_annular_overlap_offset (E := E) (c₁ := c₁) (c₂ := c₂)
      (mul_pos (by norm_num) φ.rIn_pos) φ
  obtain ⟨K, hK0, hK⟩ := Lp.exists_lp_block_norm_le (E := E) φ
  obtain ⟨K₀, hK₀, hlow⟩ := Lp.exists_norm_sum_block_toBesovSpaceCLM_le (E := E) φ
  set C : ℝ := (2 * L₁) * K * K₀ * (2 : ℝ) ^ ((|σ| + δ) * L₁)
  refine ⟨C, by positivity, fun {c} hc f_inf {g} hg k ↦ ?_⟩
  set gB := (TauCeti.BesovSpace.equivBesselPotentialSpace ℂ φ σ).symm g
  set T : H^{σ}(E) := TauCeti.BesovSpace.equivBesselPotentialSpace ℂ φ σ
    (TauCeti.BesovSpace.paraproductLinftyCLM φ σ 2 2 (ContinuousLinearMap.mul ℂ ℂ) f_inf gB)
  let u₀ := Lp.toBesovSpaceCLM ℂ φ ∞ f_inf
  let w : ℕ → Lp ℂ 2 (volume : Measure E) :=
    Lp.paraproductBlock φ (ContinuousLinearMap.mul ℂ ℂ) ∞ 2 2 u₀.block gB.block
  have hlim : Tendsto (fun N ↦ ∑ j ∈ Finset.range N, (w j : 𝓢'(E, ℂ))) atTop (𝓝 T.toDistr) := by
    have h1 := TauCeti.BesovSpace.tendsto_sum_paraproductBlock_linfty
      (ContinuousLinearMap.mul ℂ ℂ) f_inf gB
    simpa [T, w, u₀] using h1
  have hvan : ∀ j : ℕ, j ∉ Finset.Ico (k - L₁) (k + L₁) →
      littlewoodPaleyBlock ℂ φ k (w j : 𝓢'(E, ℂ)) = 0 := fun j hj ↦ by
    rcases eq_or_ne j 0 with rfl | hj0
    · simp [w]
    have hj1 : 1 ≤ j := Nat.one_le_iff_ne_zero.2 hj0
    have hloc := TemperedDistribution.isVanishingOn_fourier_paraproductBlock (p₁ := ∞) (p₂ := 2)
      (p := 2) φ (ContinuousLinearMap.mul ℂ ℂ) (fun m ↦ Lp.coe_block_toBesovSpaceCLM f_inf m)
      (fun m ↦ TauCeti.BesovSpace.coe_block gB m) j
    rw [Finset.mem_Ico, not_and_or, not_le, not_lt] at hj
    rw [littlewoodPaleyBlock_apply]
    refine TauCeti.BesovSpace.fourierMultiplierCLM_eq_zero_of_isVanishingOn hloc ?_
    refine (tsupport_comp_subset Complex.ofReal_zero _).trans ?_
    rcases hj with hlt | hge
    · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := Nat.exists_eq_add_one.2 (by omega)
      refine (φ.tsupport_inhomogeneousLittlewoodPaley_succ_subset k').trans fun ξ hξ ↦
        Or.inr fun hmem ↦ ?_
      have hgt := hL_hi (k' + 1) j hj1 (by omega)
      rw [Nat.add_sub_cancel] at hgt
      have hle : ‖ξ‖ ≤ c₂ * (2 : ℝ) ^ j := by
        simpa [c₂, mul_comm, mul_left_comm, mul_assoc] using mem_closedBall_zero_iff.1 hmem
      linarith [hξ.1]
    · exact (φ.tsupport_inhomogeneousLittlewoodPaley_subset_closedBall k).trans
        ((closedBall_subset_ball (hL_lo k j (by omega))).trans Set.subset_union_left)
  choose g_k hg_k hg_norm using fun j ↦ hK k (w j)
  have hblk_le : ‖dyadicBlock φ k T‖ ≤ ∑ j ∈ Finset.Ico (k - L₁) (k + L₁), ‖g_k j‖ :=
    norm_dyadicBlock_le_sum_of_tendsto_of_vanish φ T hlim hg_k hvan
  have hterm : ∀ j ∈ Finset.Ico (k - L₁) (k + L₁),
      (2 : ℝ) ^ (σ * k) * ‖g_k j‖ ≤
        K * K₀ * (2 : ℝ) ^ ((|σ| + δ) * L₁) * ‖f_inf‖ * envelopeNorm φ σ c g * c k := fun j hj ↦ by
    have hj' := Finset.mem_Ico.1 hj
    have hw_le : ‖w j‖ ≤ K₀ * ‖f_inf‖ * ‖dyadicBlock φ j g‖ := by
      dsimp only [w]
      by_cases hM : j < φ.bonyOffset
      · rw [Lp.paraproductBlock_of_lt _ _ hM, norm_zero]; positivity
      · rw [Lp.paraproductBlock_of_le _ _ (not_lt.1 hM), ContinuousLinearMap.holderL_apply_apply]
        have h1 := (ContinuousLinearMap.mul ℂ ℂ).norm_holder_apply_apply_le (p := ∞) (q := 2)
          (r := 2) (μ := volume) (∑ m ∈ Finset.range (j - φ.bonyOffset + 1), u₀.block m)
          (dyadicBlock φ j g)
        have hmul1 : ‖ContinuousLinearMap.mul ℂ ℂ‖ ≤ 1 := ContinuousLinearMap.opNorm_mul_le _ _
        have h2 : ‖∑ m ∈ Finset.range (j - φ.bonyOffset + 1), u₀.block m‖ ≤ K₀ * ‖f_inf‖ :=
          hlow (j - φ.bonyOffset) f_inf
        have h3 : gB.block j = dyadicBlock φ j g := (dyadicBlock_def φ j g).symm
        rw [h3]
        calc _ ≤ 1 * (K₀ * ‖f_inf‖) * ‖dyadicBlock φ j g‖ :=
              h1.trans (mul_le_mul_of_nonneg_right
                (mul_le_mul hmul1 h2 (norm_nonneg _) zero_le_one) (norm_nonneg _))
          _ = K₀ * ‖f_inf‖ * ‖dyadicBlock φ j g‖ := by ring
    have hrpow : (2 : ℝ) ^ (σ * k) ≤ (2 : ℝ) ^ (|σ| * L₁) * (2 : ℝ) ^ (σ * j) := by
      refine Real.rpow_mul_le_rpow_abs_mul_mul_rpow_mul one_le_two σ (abs_sub_le_iff.2 ⟨?_, ?_⟩)
      all_goals rw [sub_le_iff_le_add']; exact_mod_cast (by omega)
    have hcj : c j ≤ (2 : ℝ) ^ (δ * L₁) * c k := by
      refine (hc.ratio_le j k).trans (mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_le one_le_two ?_) (hc.nonneg k))
      have habs : |(j : ℝ) - (k : ℝ)| ≤ (L₁ : ℝ) := by
        rw [abs_sub_le_iff]; constructor <;> rw [sub_le_iff_le_add'] <;> exact_mod_cast (by omega)
      exact mul_le_mul_of_nonneg_left habs hδ0.le
    have hprof : (2 : ℝ) ^ (σ * j) * ‖dyadicBlock φ j g‖ ≤ envelopeNorm φ σ c g * c j := by
      rw [← dyadicProfile_def]; exact dyadicProfile_le_envelopeNorm_mul hc.pos hg j
    have hM0 : 0 ≤ envelopeNorm φ σ c g := envelopeNorm_nonneg hc.pos hg
    have hprof' : (2 : ℝ) ^ (σ * j) * ‖dyadicBlock φ j g‖ ≤
        envelopeNorm φ σ c g * ((2 : ℝ) ^ (δ * L₁) * c k) :=
      hprof.trans (mul_le_mul_of_nonneg_left hcj hM0)
    calc (2 : ℝ) ^ (σ * k) * ‖g_k j‖
        ≤ (2 : ℝ) ^ (σ * k) * (K * (K₀ * ‖f_inf‖ * ‖dyadicBlock φ j g‖)) :=
          mul_le_mul_of_nonneg_left ((hg_norm j).trans (mul_le_mul_of_nonneg_left hw_le hK0))
            (by positivity)
      _ ≤ ((2 : ℝ) ^ (|σ| * L₁) * (2 : ℝ) ^ (σ * j)) *
            (K * (K₀ * ‖f_inf‖ * ‖dyadicBlock φ j g‖)) := by gcongr
      _ = K * K₀ * (2 : ℝ) ^ (|σ| * L₁) * ‖f_inf‖ * ((2 : ℝ) ^ (σ * j) * ‖dyadicBlock φ j g‖) := by
          ring
      _ ≤ K * K₀ * (2 : ℝ) ^ (|σ| * L₁) * ‖f_inf‖ *
            (envelopeNorm φ σ c g * ((2 : ℝ) ^ (δ * L₁) * c k)) :=
          mul_le_mul_of_nonneg_left hprof' (by positivity)
      _ = K * K₀ * (2 : ℝ) ^ ((|σ| + δ) * L₁) * ‖f_inf‖ * envelopeNorm φ σ c g * c k := by
          rw [add_mul, Real.rpow_add two_pos]; ring
  rw [dyadicProfile_def]
  have hcard : ((Finset.Ico (k - L₁) (k + L₁)).card : ℝ) ≤ 2 * L₁ := by
    rw [Nat.card_Ico]; exact_mod_cast (by omega : k + L₁ - (k - L₁) ≤ 2 * L₁)
  calc (2 : ℝ) ^ (σ * k) * ‖dyadicBlock φ k T‖
      ≤ ∑ j ∈ Finset.Ico (k - L₁) (k + L₁), (2 : ℝ) ^ (σ * k) * ‖g_k j‖ := by
        rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left hblk_le (by positivity)
    _ ≤ ∑ _j ∈ Finset.Ico (k - L₁) (k + L₁),
          K * K₀ * (2 : ℝ) ^ ((|σ| + δ) * L₁) * ‖f_inf‖ * envelopeNorm φ σ c g * c k :=
        Finset.sum_le_sum hterm
    _ = ((Finset.Ico (k - L₁) (k + L₁)).card : ℝ) *
          (K * K₀ * (2 : ℝ) ^ ((|σ| + δ) * L₁) * ‖f_inf‖ * envelopeNorm φ σ c g * c k) := by simp
    _ ≤ (2 * L₁) *
          (K * K₀ * (2 : ℝ) ^ ((|σ| + δ) * L₁) * ‖f_inf‖ * envelopeNorm φ σ c g * c k) :=
        mul_le_mul_of_nonneg_right hcard
          (by positivity [envelopeNorm_nonneg hc.pos hg, hc.nonneg k])
    _ = C * ‖f_inf‖ * envelopeNorm φ σ c g * c k := by dsimp only [C]; ring

/-- Envelope bound on Bony's resonant remainder `R(f, g)` in `H^{σ}(E)` for `0 < δ < σ`. -/
private theorem exists_dyadicProfile_resonant_le (φ : ContDiffBump (0 : E)) {σ δ : ℝ}
    (hδ0 : 0 < δ) (hδσ : δ < σ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {c : ℕ → ℝ}, IsSlowlyVaryingEnvelope δ c →
      ∀ {f : H^{σ}(E)}, HasEnvelopeBound φ σ c f → ∀ (g_inf : Lp ℂ ∞ (volume : Measure E)),
        ∀ k : ℕ, dyadicProfile φ σ
            (TauCeti.BesovSpace.equivBesselPotentialSpace ℂ φ σ
              (TauCeti.BesovSpace.copyEquiv ℂ φ 2 2 (add_zero σ)
                (TauCeti.BesovSpace.resonantRemainderCLM φ (show 0 < σ + 0 by linarith) 2 ∞ 2 2 ∞ 2
                  (ContinuousLinearMap.mul ℂ ℂ)
                  ((TauCeti.BesovSpace.equivBesselPotentialSpace ℂ φ σ).symm f)
                  (Lp.toBesovSpaceCLM ℂ φ ∞ g_inf)))) k ≤
          C * ‖g_inf‖ * envelopeNorm φ σ c f * c k := by
  set M := φ.bonyOffset
  obtain ⟨L₂, _, _, hL_hi⟩ :=
    TauCeti.BesovSpace.exists_annular_overlap_offset (E := E)
      (c₁ := 1) (c₂ := (1 + (2 : ℝ) ^ M) * φ.rOut) one_pos φ
  obtain ⟨K, hK0, hK⟩ := Lp.exists_lp_block_norm_le (E := E) φ
  obtain ⟨K_inf, hK_inf, htoB⟩ := Lp.exists_norm_toBesovSpaceCLM_le (E := E) φ
  obtain ⟨B, hB0, hB⟩ := exists_envelope_tail_sum_le hδ0 hδσ (L₂ + 1)
  set C : ℝ := K * (2 * M) * K_inf * B
  refine ⟨C, by positivity, fun {c} hc {f} hf g_inf k ↦ ?_⟩
  set fB := (TauCeti.BesovSpace.equivBesselPotentialSpace ℂ φ σ).symm f
  set g₀ := Lp.toBesovSpaceCLM ℂ φ ∞ g_inf
  set R : H^{σ}(E) := TauCeti.BesovSpace.equivBesselPotentialSpace ℂ φ σ
    (TauCeti.BesovSpace.copyEquiv ℂ φ 2 2 (add_zero σ)
      (TauCeti.BesovSpace.resonantRemainderCLM φ (show 0 < σ + 0 by linarith) 2 ∞ 2 2 ∞ 2
        (ContinuousLinearMap.mul ℂ ℂ) fB g₀))
  let w : ℕ → Lp ℂ 2 (volume : Measure E) :=
    Lp.resonantBlock φ (ContinuousLinearMap.mul ℂ ℂ) 2 ∞ 2 fB.block g₀.block
  have hlim : Tendsto (fun N ↦ ∑ j ∈ Finset.range N, (w j : 𝓢'(E, ℂ))) atTop (𝓝 R.toDistr) := by
    have h1 := TauCeti.BesovSpace.tendsto_sum_resonantBlock (p₁ := 2) (p₂ := ∞) (p := 2)
      (q₁ := 2) (q₂ := ∞) (q := 2) (show 0 < σ + 0 by linarith)
      (ContinuousLinearMap.mul ℂ ℂ) fB g₀
    simpa [R, w] using h1
  have hvan : ∀ j : ℕ, j + (L₂ + 1) ≤ k →
      littlewoodPaleyBlock ℂ φ k (w j : 𝓢'(E, ℂ)) = 0 := fun j hjk ↦ by
    have hloc := TemperedDistribution.isVanishingOn_fourier_resonantBlock (p₁ := 2) (p₂ := ∞)
      (p := 2) φ (ContinuousLinearMap.mul ℂ ℂ) (fun m ↦ TauCeti.BesovSpace.coe_block fB m)
      (fun m ↦ Lp.coe_block_toBesovSpaceCLM g_inf m) j
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := Nat.exists_eq_add_one.2 (by omega)
    rw [littlewoodPaleyBlock_apply]
    refine TauCeti.BesovSpace.fourierMultiplierCLM_eq_zero_of_isVanishingOn hloc ?_
    refine (tsupport_comp_subset Complex.ofReal_zero _).trans ?_
    refine (φ.tsupport_inhomogeneousLittlewoodPaley_succ_subset k').trans fun ξ hξ hmem ↦ ?_
    have hgt : (1 + (2 : ℝ) ^ M) * (2 : ℝ) ^ j * φ.rOut < (2 : ℝ) ^ k' * φ.rIn := by
      have h1 := hL_hi (k' + 1) (j + 1) (Nat.succ_pos j) (by omega)
      rw [Nat.add_sub_cancel] at h1
      have hle : (1 + (2 : ℝ) ^ M) * (2 : ℝ) ^ j * φ.rOut ≤
          (1 + (2 : ℝ) ^ M) * φ.rOut * (2 : ℝ) ^ (j + 1) := by
        have hpos : 0 < (1 + (2 : ℝ) ^ M) * (2 : ℝ) ^ j * φ.rOut :=
          mul_pos (mul_pos (by positivity) (pow_pos two_pos j)) φ.rOut_pos
        have heq : (1 + (2 : ℝ) ^ M) * φ.rOut * (2 : ℝ) ^ (j + 1) =
            2 * ((1 + (2 : ℝ) ^ M) * (2 : ℝ) ^ j * φ.rOut) := by rw [pow_succ]; ring
        linarith
      linarith
    linarith [hξ.1, mem_closedBall_zero_iff.1 hmem]
  choose g_k hg_k hg_norm using fun j ↦ hK k (w j)
  have hg_zero : ∀ j : ℕ, j + (L₂ + 1) ≤ k → g_k j = 0 := fun j hjk ↦
    lp_eq_of_toDistr_eq'
      ((hg_k j).symm.trans ((hvan j hjk).trans Lp.toTemperedDistribution_zero.symm))
  have hw_sum : Summable (fun j : ℕ ↦ ‖w j‖) :=
    TauCeti.BesovSpace.summable_norm_resonantBlock (p₁ := 2) (p₂ := ∞) (p := 2)
      (q₁ := 2) (q₂ := ∞) (q := 2) (show 0 < σ + 0 by linarith)
      (ContinuousLinearMap.mul ℂ ℂ) fB g₀
  have hg_sum : Summable (fun j : ℕ ↦ ‖g_k j‖) :=
    (hw_sum.mul_left K).of_nonneg_of_le (fun _ ↦ norm_nonneg _) hg_norm
  have hblk_le : ‖dyadicBlock φ k R‖ ≤ ∑' j : ℕ, ‖g_k j‖ :=
    norm_dyadicBlock_le_tsum_of_tendsto φ R hlim hg_k hg_sum
  have hg₀_norm : ‖g₀‖ ≤ K_inf * ‖g_inf‖ := htoB g_inf
  have hw_bd : ∀ j : ℕ, ‖w j‖ ≤ (2 * M) * K_inf * ‖g_inf‖ * ‖dyadicBlock φ j f‖ := fun j ↦ by
    dsimp only [w]
    rw [Lp.resonantBlock_apply]
    have hcard : ((Finset.Ico (j + 1 - M) (j + M)).card : ℝ) ≤ 2 * M := by
      rw [Nat.card_Ico]; exact_mod_cast (by omega : j + M - (j + 1 - M) ≤ 2 * M)
    calc ‖∑ m ∈ Finset.Ico (j + 1 - M) (j + M),
            (ContinuousLinearMap.mul ℂ ℂ).holderL volume 2 ∞ 2 (fB.block j) (g₀.block m)‖
        ≤ ∑ m ∈ Finset.Ico (j + 1 - M) (j + M), ‖dyadicBlock φ j f‖ * (K_inf * ‖g_inf‖) := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ ↦ ?_)
          rw [ContinuousLinearMap.holderL_apply_apply]
          have h1 := (ContinuousLinearMap.mul ℂ ℂ).norm_holder_apply_apply_le (p := 2) (q := ∞)
            (r := 2) (μ := volume) (dyadicBlock φ j f) (g₀.block m)
          have hmul1 : ‖ContinuousLinearMap.mul ℂ ℂ‖ ≤ 1 := ContinuousLinearMap.opNorm_mul_le _ _
          have hm : ‖g₀.block m‖ ≤ ‖g₀‖ := by
            simpa using TauCeti.BesovSpace.rpow_mul_norm_block_le g₀ m
          have hfb : fB.block j = dyadicBlock φ j f := (dyadicBlock_def φ j f).symm
          rw [hfb]
          calc _ ≤ 1 * ‖dyadicBlock φ j f‖ * (K_inf * ‖g_inf‖) :=
                h1.trans (mul_le_mul (mul_le_mul_of_nonneg_right hmul1 (norm_nonneg _))
                  (hm.trans hg₀_norm) (norm_nonneg _) (by positivity))
            _ = ‖dyadicBlock φ j f‖ * (K_inf * ‖g_inf‖) := by ring
      _ = ((Finset.Ico (j + 1 - M) (j + M)).card : ℝ) *
            (‖dyadicBlock φ j f‖ * (K_inf * ‖g_inf‖)) := by simp
      _ ≤ (2 * M) * (‖dyadicBlock φ j f‖ * (K_inf * ‖g_inf‖)) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = (2 * M) * K_inf * ‖g_inf‖ * ‖dyadicBlock φ j f‖ := by ring
  have hM0 : 0 ≤ envelopeNorm φ σ c f := envelopeNorm_nonneg hc.pos hf
  have hterm : ∀ j : ℕ,
      (2 : ℝ) ^ (σ * k) * ‖g_k j‖ ≤
        (K * (2 * M) * K_inf * ‖g_inf‖ * envelopeNorm φ σ c f * c k) *
          (if k - (L₂ + 1) ≤ j then
            (2 : ℝ) ^ (σ * ((k : ℝ) - (j : ℝ))) * (2 : ℝ) ^ (δ * |(j : ℝ) - (k : ℝ)|)
          else 0) := fun j ↦ by
    by_cases hj : k - (L₂ + 1) ≤ j
    · rw [ite_eq_left hj]
      have hprof : (2 : ℝ) ^ (σ * j) * ‖dyadicBlock φ j f‖ ≤ envelopeNorm φ σ c f * c j := by
        rw [← dyadicProfile_def]; exact dyadicProfile_le_envelopeNorm_mul hc.pos hf j
      have hcj : c j ≤ (2 : ℝ) ^ (δ * |(j : ℝ) - (k : ℝ)|) * c k := hc.ratio_le j k
      have hprof' : (2 : ℝ) ^ (σ * j) * ‖dyadicBlock φ j f‖ ≤
          envelopeNorm φ σ c f * ((2 : ℝ) ^ (δ * |(j : ℝ) - (k : ℝ)|) * c k) :=
        hprof.trans (mul_le_mul_of_nonneg_left hcj hM0)
      calc (2 : ℝ) ^ (σ * k) * ‖g_k j‖
          ≤ (2 : ℝ) ^ (σ * k) * (K * ((2 * M) * K_inf * ‖g_inf‖ * ‖dyadicBlock φ j f‖)) :=
            mul_le_mul_of_nonneg_left ((hg_norm j).trans (mul_le_mul_of_nonneg_left (hw_bd j) hK0))
              (by positivity)
        _ = K * (2 * M) * K_inf * ‖g_inf‖ * (2 : ℝ) ^ (σ * ((k : ℝ) - (j : ℝ))) *
              ((2 : ℝ) ^ (σ * j) * ‖dyadicBlock φ j f‖) := by
            rw [mul_sub, Real.rpow_sub two_pos]; field_simp
        _ ≤ K * (2 * M) * K_inf * ‖g_inf‖ * (2 : ℝ) ^ (σ * ((k : ℝ) - (j : ℝ))) *
              (envelopeNorm φ σ c f * ((2 : ℝ) ^ (δ * |(j : ℝ) - (k : ℝ)|) * c k)) :=
            mul_le_mul_of_nonneg_left hprof' (by positivity)
        _ = _ := by ring
    · rw [ite_eq_right hj, mul_zero, hg_zero j (by omega), norm_zero, mul_zero]
  rw [dyadicProfile_def]
  have htsum := (hg_sum.mul_left ((2 : ℝ) ^ (σ * k))).tsum_le_tsum hterm ((hB k).1.mul_left _)
  rw [tsum_mul_left, tsum_mul_left] at htsum
  calc (2 : ℝ) ^ (σ * k) * ‖dyadicBlock φ k R‖
      ≤ (2 : ℝ) ^ (σ * k) * ∑' j : ℕ, ‖g_k j‖ :=
        mul_le_mul_of_nonneg_left hblk_le (by positivity)
    _ ≤ (K * (2 * M) * K_inf * ‖g_inf‖ * envelopeNorm φ σ c f * c k) *
          ∑' j : ℕ, if k - (L₂ + 1) ≤ j then
            (2 : ℝ) ^ (σ * ((k : ℝ) - (j : ℝ))) * (2 : ℝ) ^ (δ * |(j : ℝ) - (k : ℝ)|)
          else 0 := htsum
    _ ≤ (K * (2 * M) * K_inf * ‖g_inf‖ * envelopeNorm φ σ c f * c k) * B :=
        mul_le_mul_of_nonneg_left (hB k).2 (by positivity [hc.nonneg k])
    _ = C * ‖g_inf‖ * envelopeNorm φ σ c f * c k := by dsimp only [C]; ring

/-- **Moser–Bony `L^∞` frequency-envelope product estimate on `H^{σ}(E)`** (`dim E < 2 σ`,
`0 < δ < σ`):
`‖f · g‖_{H_c^σ} ≤ C * (‖f‖_{L^∞} ‖g‖_{H_c^σ} + ‖g‖_{L^∞} ‖f‖_{H_c^σ})`. -/
theorem exists_envelopeNorm_mulCLM_linfty_le (φ : ContDiffBump (0 : E)) {σ δ : ℝ}
    (hσ : (Module.finrank ℝ E : ℝ) < 2 * σ) (hδ0 : 0 < δ) (hδσ : δ < σ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {c : ℕ → ℝ}, IsSlowlyVaryingEnvelope δ c →
      ∀ {f g : H^{σ}(E)}, HasEnvelopeBound φ σ c f → HasEnvelopeBound φ σ c g →
        HasEnvelopeBound φ σ c (mulCLM hσ f g) ∧
          envelopeNorm φ σ c (mulCLM hσ f g) ≤
            C * (‖toLinftyCLM hσ f‖ * envelopeNorm φ σ c g +
              ‖toLinftyCLM hσ g‖ * envelopeNorm φ σ c f) := by
  obtain ⟨C₁, hC₁, hpara⟩ := exists_dyadicProfile_paraproduct_le (E := E) φ (σ := σ) hδ0
  obtain ⟨C₂, hC₂, hres⟩ := exists_dyadicProfile_resonant_le (E := E) φ hδ0 hδσ
  set C : ℝ := max C₁ (C₁ + C₂)
  refine ⟨C, le_max_of_le_left hC₁, fun {c} hc {f g} hf hg ↦ ?_⟩
  let e := TauCeti.BesovSpace.equivBesselPotentialSpace (E := E) ℂ φ σ
  let f_inf := toLinftyCLM hσ f
  let g_inf := toLinftyCLM hσ g
  let fB := e.symm f
  let gB := e.symm g
  have hf_d : (f_inf : 𝓢'(E, ℂ)) = fB.toDistr := by
    rw [toTemperedDistribution_toLinftyCLM,
      TauCeti.BesovSpace.toDistr_equivBesselPotentialSpace_symm]
  have hg_d : (g_inf : 𝓢'(E, ℂ)) = gB.toDistr := by
    rw [toTemperedDistribution_toLinftyCLM,
      TauCeti.BesovSpace.toDistr_equivBesselPotentialSpace_symm]
  let T₁ : H^{σ}(E) := e (TauCeti.BesovSpace.paraproductLinftyCLM φ σ 2 2
    (ContinuousLinearMap.mul ℂ ℂ) f_inf gB)
  let T₂ : H^{σ}(E) := e (TauCeti.BesovSpace.paraproductLinftyCLM φ σ 2 2
    (ContinuousLinearMap.mul ℂ ℂ) g_inf fB)
  let R : H^{σ}(E) := e (TauCeti.BesovSpace.copyEquiv ℂ φ 2 2 (add_zero σ)
    (TauCeti.BesovSpace.resonantRemainderCLM φ (show 0 < σ + 0 by linarith) 2 ∞ 2 2 ∞ 2
      (ContinuousLinearMap.mul ℂ ℂ) fB (Lp.toBesovSpaceCLM ℂ φ ∞ g_inf)))
  have hmul_eq : mulCLM hσ f g = T₁ + T₂ + R := by
    have hflip : (ContinuousLinearMap.mul ℂ ℂ).flip = ContinuousLinearMap.mul ℂ ℂ := by
      refine ContinuousLinearMap.ext fun a ↦ ContinuousLinearMap.ext fun b ↦ ?_
      exact mul_comm b a
    have hbony := TauCeti.BesovSpace.bonyDecomp_toDistr (by linarith : (0 : ℝ) < σ)
      (ContinuousLinearMap.mul ℂ ℂ) hf_d hg_d
    rw [hflip] at hbony
    have hprod_d : (mulCLM hσ f g).toDistr =
        (((ContinuousLinearMap.mul ℂ ℂ).holderL volume ∞ ∞ ∞ f_inf g_inf :
          Lp ℂ ∞ (volume : Measure E)) : 𝓢'(E, ℂ)) := by
      rw [← toTemperedDistribution_toLinftyCLM hσ (mulCLM hσ f g)]
      congr 1
      refine Lp.ext ?_
      rw [ContinuousLinearMap.holderL_apply_apply]
      filter_upwards [coeFn_toLinftyCLM hσ (mulCLM hσ f g),
        (ContinuousLinearMap.mul ℂ ℂ).coeFn_holder (p := ∞) (q := ∞) (r := ∞) (μ := volume)
          f_inf g_inf, coeFn_toLinftyCLM hσ f, coeFn_toLinftyCLM hσ g] with x h₁ h₂ h₃ h₄
      rw [h₁, h₂, h₃, h₄, mul_apply', toZeroAtInftyCLM_mulCLM]
    refine ext ?_
    rw [hprod_d, hbony, toDistr_add, toDistr_add]
    simp [T₁, T₂, R, e]
  have hpt : ∀ k : ℕ,
      dyadicProfile φ σ (mulCLM hσ f g) k ≤
        (C * (‖f_inf‖ * envelopeNorm φ σ c g + ‖g_inf‖ * envelopeNorm φ σ c f)) * c k := fun k ↦ by
    rw [hmul_eq]
    have h1 := hpara hc f_inf hg k
    have h2 := hpara hc g_inf hf k
    have h3 := hres hc hf g_inf k
    have htri : dyadicProfile φ σ (T₁ + T₂ + R) k ≤
        dyadicProfile φ σ T₁ k + dyadicProfile φ σ T₂ k + dyadicProfile φ σ R k := by
      linarith [dyadicProfile_add_le φ σ (T₁ + T₂) R k, dyadicProfile_add_le φ σ T₁ T₂ k]
    have hnn₁ : 0 ≤ ‖f_inf‖ * envelopeNorm φ σ c g * c k :=
      mul_nonneg (mul_nonneg (norm_nonneg _) (envelopeNorm_nonneg hc.pos hg)) (hc.nonneg k)
    have hnn₂ : 0 ≤ ‖g_inf‖ * envelopeNorm φ σ c f * c k :=
      mul_nonneg (mul_nonneg (norm_nonneg _) (envelopeNorm_nonneg hc.pos hf)) (hc.nonneg k)
    calc dyadicProfile φ σ (T₁ + T₂ + R) k
        ≤ C₁ * (‖f_inf‖ * envelopeNorm φ σ c g * c k) +
            (C₁ + C₂) * (‖g_inf‖ * envelopeNorm φ σ c f * c k) := by linarith
      _ ≤ C * (‖f_inf‖ * envelopeNorm φ σ c g * c k) +
            C * (‖g_inf‖ * envelopeNorm φ σ c f * c k) :=
          add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) hnn₁)
            (mul_le_mul_of_nonneg_right (le_max_right _ _) hnn₂)
      _ = _ := by ring
  refine ⟨hasEnvelopeBound_iff.2 ⟨_, mul_nonneg (le_max_of_le_left hC₁)
    (add_nonneg (mul_nonneg (norm_nonneg _) (envelopeNorm_nonneg hc.pos hg))
      (mul_nonneg (norm_nonneg _) (envelopeNorm_nonneg hc.pos hf))), hpt⟩,
    envelopeNorm_le_of_forall_le hc.pos hpt⟩

/-- **Frequency-envelope product estimate on `H^{σ}(E)`** (`dim E < 2 s`, `s ≤ σ`, `0 < δ < σ`):
`‖f · g‖_{H_c^σ} ≤ C * (‖f‖_{H^s} ‖g‖_{H_c^σ} + ‖g‖_{H^s} ‖f‖_{H_c^σ})`. -/
theorem exists_envelopeNorm_mulCLM_le (φ : ContDiffBump (0 : E)) {s σ δ : ℝ}
    (hs : (Module.finrank ℝ E : ℝ) < 2 * s) (hsσ : s ≤ σ) (hδ0 : 0 < δ) (hδσ : δ < σ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {c : ℕ → ℝ}, IsSlowlyVaryingEnvelope δ c →
      ∀ {f g : H^{σ}(E)}, HasEnvelopeBound φ σ c f → HasEnvelopeBound φ σ c g →
        HasEnvelopeBound φ σ c (mulCLM (by linarith) f g) ∧
          envelopeNorm φ σ c (mulCLM (by linarith) f g) ≤
            C * (‖inclusion hsσ f‖ * envelopeNorm φ σ c g +
              ‖inclusion hsσ g‖ * envelopeNorm φ σ c f) := by
  have hσ : (Module.finrank ℝ E : ℝ) < 2 * σ := by linarith
  obtain ⟨C₀, hC₀, hmul⟩ := exists_envelopeNorm_mulCLM_linfty_le φ hσ hδ0 hδσ
  refine ⟨C₀ * ‖toLinftyCLM (E := E) (F := ℂ) hs‖, by positivity, fun {c} hc {f g} hf hg ↦ ?_⟩
  obtain ⟨hbd, hle⟩ := hmul hc hf hg
  refine ⟨hbd, hle.trans ?_⟩
  have hf_inf : ‖toLinftyCLM hσ f‖ ≤ ‖toLinftyCLM (E := E) (F := ℂ) hs‖ * ‖inclusion hsσ f‖ := by
    rw [← toLinftyCLM_inclusion hs hsσ f]
    exact (toLinftyCLM (E := E) (F := ℂ) hs).le_opNorm _
  have hg_inf : ‖toLinftyCLM hσ g‖ ≤ ‖toLinftyCLM (E := E) (F := ℂ) hs‖ * ‖inclusion hsσ g‖ := by
    rw [← toLinftyCLM_inclusion hs hsσ g]
    exact (toLinftyCLM (E := E) (F := ℂ) hs).le_opNorm _
  have hMf : 0 ≤ envelopeNorm φ σ c f := envelopeNorm_nonneg hc.pos hf
  have hMg : 0 ≤ envelopeNorm φ σ c g := envelopeNorm_nonneg hc.pos hg
  calc C₀ * (‖toLinftyCLM hσ f‖ * envelopeNorm φ σ c g +
          ‖toLinftyCLM hσ g‖ * envelopeNorm φ σ c f)
      ≤ C₀ * (‖toLinftyCLM (E := E) (F := ℂ) hs‖ * ‖inclusion hsσ f‖ * envelopeNorm φ σ c g +
          ‖toLinftyCLM (E := E) (F := ℂ) hs‖ * ‖inclusion hsσ g‖ * envelopeNorm φ σ c f) := by
        gcongr
    _ = C₀ * ‖toLinftyCLM (E := E) (F := ℂ) hs‖ *
          (‖inclusion hsσ f‖ * envelopeNorm φ σ c g +
            ‖inclusion hsσ g‖ * envelopeNorm φ σ c f) := by ring

/-- **One-sided linear envelope estimate for `(1 + u) r = r + u · r`** on `H^{σ}(E)`
(`dim E < 2 s`, `s ≤ σ`, `0 < δ < σ`). -/
theorem exists_envelopeNorm_add_mulCLM_le (φ : ContDiffBump (0 : E)) {s σ δ : ℝ}
    (hs : (Module.finrank ℝ E : ℝ) < 2 * s) (hsσ : s ≤ σ) (hδ0 : 0 < δ) (hδσ : δ < σ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {c : ℕ → ℝ}, IsSlowlyVaryingEnvelope δ c →
      ∀ {u r : H^{σ}(E)}, HasEnvelopeBound φ σ c u → HasEnvelopeBound φ σ c r →
        HasEnvelopeBound φ σ c (r + mulCLM (by linarith) u r) ∧
          envelopeNorm φ σ c (r + mulCLM (by linarith) u r) ≤
            C * ((1 + ‖inclusion hsσ u‖) * envelopeNorm φ σ c r +
              ‖inclusion hsσ r‖ * envelopeNorm φ σ c u) := by
  obtain ⟨C₀, hC₀, hmul⟩ := exists_envelopeNorm_mulCLM_le φ hs hsσ hδ0 hδσ
  refine ⟨C₀ + 1, by linarith, fun {c} hc {u r} hu hr ↦ ?_⟩
  obtain ⟨hbd, hle⟩ := hmul hc hu hr
  refine ⟨hr.add hbd, (envelopeNorm_add_le hc.pos hr hbd).trans ?_⟩
  have hMu : 0 ≤ envelopeNorm φ σ c u := envelopeNorm_nonneg hc.pos hu
  have hMr : 0 ≤ envelopeNorm φ σ c r := envelopeNorm_nonneg hc.pos hr
  have hnu : 0 ≤ ‖inclusion hsσ u‖ := norm_nonneg _
  have hnr : 0 ≤ ‖inclusion hsσ r‖ := norm_nonneg _
  nlinarith

end EnvelopeProduct

end BesselPotentialSpace
