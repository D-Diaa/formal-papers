module

public import PaperLib.Analysis.FrequencyEnvelope.Commutator
public import PaperLib.Analysis.FrequencyEnvelope.Envelope

import PaperLib.Analysis.ParadifferentialPropagation.BonyDecomposition
import PaperLib.Analysis.ParadifferentialPropagation.KernelCommutator
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Distribution.TemperedDistribution.LittlewoodPaley
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.SpecialFunctions.Pow.Real

/-!
# Frequency-Envelope Dyadic Commutator Estimate

Building on the Littlewood–Paley frequency envelopes in
`PaperLib.Analysis.FrequencyEnvelope.Envelope` and the commutator operators in
`PaperLib.Analysis.FrequencyEnvelope.Commutator`, this module proves the sharp
gradient-controlled dyadic commutator estimate on `H^{σ}(ℝ)`:

* For `σ ≥ s > 3/2` and `0 < δ < σ`, there exists `C ≥ 0` (depending on `φ`, `s`, `σ`, `δ`)
  such that for any `δ`-slowly varying sequence `c`, any `f, g ∈ H^{σ}(ℝ)` with
  `HasEnvelopeBound φ σ c f` and `HasEnvelopeBound φ σ c g`, and every `k : ℕ`,
  `2^{σ k} ‖[P_k, f] ∂_x g‖_{L²}`
  `≤ C c_k (‖∂_x f‖_{L^∞} ‖g‖_{H_c^σ} + ‖∂_x g‖_{L^∞} ‖f‖_{H_c^σ})`.

## Main declarations

* `BesselPotentialSpace.exists_dyadicProfile_commutator_derivCLM_le`: envelope dyadic commutator
  estimate for `[P_k, f] ∂_x g`.
-/

public section

noncomputable section

open Distribution MeasureTheory FourierTransform TemperedDistribution Filter Topology Metric
  ContinuousLinearMap
open scoped ENNReal SchwartzMap BesselPotentialSpace Convolution ContDiff ZeroAtInfty LineDeriv

namespace BesselPotentialSpace

section CommutatorHelpers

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

private theorem norm_dyadicBlock_le_norm_inclusion_comm (φ : ContDiffBump (0 : E)) {s : ℝ}
    (hs : 0 ≤ s) (k : ℕ) (u : H^{s}(E, F)) :
    ‖dyadicBlock φ k u‖ ≤ ‖inclusion hs u‖ := by
  rw [← (Lp.fourierTransformₗᵢ E F).norm_map (dyadicBlock φ k u), ← norm_fourier_toLp_eq]
  change ‖𝓕 (dyadicBlock φ k u)‖ ≤ ‖𝓕 (inclusion hs u).toLp‖
  refine Lp.norm_le_norm_of_ae_le ?_
  filter_upwards [fourier_dyadicBlock_ae φ hs k u] with ξ hξ
  rw [hξ, norm_smul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_of_le_one_left (norm_nonneg _) (φ.abs_inhomogeneousLittlewoodPaley_le_one k ξ)

private theorem norm_dyadicBlock_derivCLM_le_comm (φ : ContDiffBump (0 : ℝ)) {s : ℝ}
    (hs : 1 ≤ s)
    (k : ℕ) (u : H^{s}(ℝ)) :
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

private theorem exists_envelope_tail_sum_le {σ δ : ℝ} (hδ0 : 0 < δ) (hδσ : δ < σ) (L : ℕ) :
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
  let f : ℕ → ℝ := fun j ↦ if k - L ≤ j then
    (2 : ℝ) ^ (σ * ((k : ℝ) - (j : ℝ))) * (2 : ℝ) ^ (δ * |(j : ℝ) - (k : ℝ)|) else 0
  have hshift_eq : ∀ d : ℕ, f (d + k) = ((2 : ℝ) ^ (-(σ - δ))) ^ d := fun d ↦ by
    dsimp only [f]
    rw [ite_eq_left (by omega : k - L ≤ d + k), ← Real.rpow_add two_pos, ← Real.rpow_natCast,
      ← Real.rpow_mul zero_le_two]
    congr 1
    have hkd : ((d + k : ℕ) : ℝ) - (k : ℝ) = (d : ℝ) := by push_cast; ring
    have hdk : (k : ℝ) - ((d + k : ℕ) : ℝ) = -(d : ℝ) := by push_cast; ring
    rw [hkd, hdk, abs_of_nonneg (Nat.cast_nonneg d)]; ring
  have hsum_shift : Summable (fun d : ℕ ↦ f (d + k)) := by
    simp_rw [hshift_eq]; exact summable_geometric_of_lt_one hq_nn hq_lt
  have hsum_f : Summable f := (summable_nat_add_iff k).1 hsum_shift
  refine ⟨hsum_f, ?_⟩
  rw [← hsum_f.sum_add_tsum_nat_add k]
  have htail : ∑' d : ℕ, f (d + k) = (1 - (2 : ℝ) ^ (-(σ - δ)))⁻¹ := by
    simp_rw [hshift_eq]; exact tsum_geometric_of_lt_one hq_nn hq_lt
  have hhead : ∑ j ∈ Finset.range k, f j ≤ (L : ℝ) * (2 : ℝ) ^ ((σ + δ) * L) := by
    have hsub : ∑ j ∈ Finset.range k, f j = ∑ j ∈ Finset.Ico (k - L) k, f j := by
      refine (Finset.sum_subset (fun j hj ↦ Finset.mem_range.2 (Finset.mem_Ico.1 hj).2)
        fun j hj hnot ↦ ?_).symm
      exact ite_eq_right fun hle ↦ hnot (Finset.mem_Ico.2 ⟨hle, Finset.mem_range.1 hj⟩)
    rw [hsub]
    calc ∑ j ∈ Finset.Ico (k - L) k, f j
        ≤ ∑ _j ∈ Finset.Ico (k - L) k, (2 : ℝ) ^ ((σ + δ) * L) := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          have hj' := Finset.mem_Ico.1 hj
          dsimp only [f]; rw [ite_eq_left hj'.1, ← Real.rpow_add two_pos]
          refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
          have hkj_le : (k : ℝ) - (j : ℝ) ≤ (L : ℝ) := by
            have : (k : ℝ) ≤ (j : ℝ) + (L : ℝ) := by exact_mod_cast (by omega : k ≤ j + L)
            linarith
          have hjk_neg : (j : ℝ) - (k : ℝ) ≤ 0 := by
            have : (j : ℝ) ≤ (k : ℝ) := by exact_mod_cast hj'.2.le
            linarith
          rw [abs_of_nonpos hjk_neg]; nlinarith [hδ0, hδσ]
      _ = ((Finset.Ico (k - L) k).card : ℝ) * (2 : ℝ) ^ ((σ + δ) * L) := by simp
      _ ≤ (L : ℝ) * (2 : ℝ) ^ ((σ + δ) * L) := by
          gcongr; rw [Nat.card_Ico]; exact_mod_cast (by omega : k - (k - L) ≤ L)
  rw [htail]; exact add_le_add_left hhead _

/-- High-pass `L²` envelope tail bound: for `0 < δ < σ` and any offset `L : ℕ`, there exists
`C ≥ 0` with `2^{σ k} * ‖inclusion hσ0 (highPassCLM φ σ (k - L) f)‖ ≤ C * ‖f‖_{H_c^σ} * c k`. -/
private theorem exists_norm_inclusion_highPassCLM_le_envelopeNorm (φ : ContDiffBump (0 : E))
    {σ δ : ℝ} (hδ0 : 0 < δ) (hδσ : δ < σ) (L : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {c : ℕ → ℝ}, IsSlowlyVaryingEnvelope δ c →
      ∀ {f : H^{σ}(E)}, HasEnvelopeBound φ σ c f → ∀ k : ℕ,
        (2 : ℝ) ^ (σ * k) *
            ‖inclusion (by linarith : (0 : ℝ) ≤ σ) (highPassCLM φ σ (k - L) f)‖ ≤
          C * envelopeNorm φ σ c f * c k := by
  obtain ⟨C₁, _, hC₁, _, hEq0⟩ :=
    exists_norm_sq_equiv_tsum_dyadicBlock (E := E) (F := ℂ) φ 0
  obtain ⟨L_hi, hL_hi⟩ := exists_dyadicBlock_highPassCLM_eq_zero (E := E) (F := ℂ) φ
  obtain ⟨Cblk, hCblk, hblk⟩ := exists_norm_dyadicBlock_lowPassCLM_le (E := E) (F := ℂ) φ
  obtain ⟨B, hB0, hB⟩ := exists_envelope_tail_sum_le (σ := 2 * σ) (δ := 2 * δ)
    (by linarith) (by linarith) (L + L_hi)
  set C : ℝ := Real.sqrt (C₁⁻¹ * (Cblk + 1) ^ 2 * B)
  refine ⟨C, Real.sqrt_nonneg _, fun {c} hc {f} hf k ↦ ?_⟩
  have hσ0 : (0 : ℝ) ≤ σ := by linarith
  let r : H^{σ}(E) := highPassCLM φ σ (k - L) f
  have hM0 : 0 ≤ envelopeNorm φ σ c f := envelopeNorm_nonneg hc.pos hf
  have hsq_lhs :
      C₁ * ((2 : ℝ) ^ (σ * k) * ‖inclusion hσ0 r‖) ^ 2 ≤
        (Cblk + 1) ^ 2 * (envelopeNorm φ σ c f) ^ 2 * (c k) ^ 2 * B := by
    have h0 := (hEq0 (inclusion hσ0 r)).1
    have hsum_r := summable_dyadicBlock_norm_sq φ (inclusion hσ0 r)
    have hsum_tail := (hB k).1
    have hterm : ∀ j : ℕ,
        ((2 : ℝ) ^ (σ * k)) ^ 2 *
            ((2 : ℝ) ^ ((0 : ℝ) * j) * ‖dyadicBlock φ j (inclusion hσ0 r)‖) ^ 2 ≤
          ((Cblk + 1) ^ 2 * (envelopeNorm φ σ c f) ^ 2 * (c k) ^ 2) *
            (if k - (L + L_hi) ≤ j then
              (2 : ℝ) ^ (2 * σ * ((k : ℝ) - (j : ℝ))) *
                (2 : ℝ) ^ (2 * δ * |(j : ℝ) - (k : ℝ)|)
            else 0) := fun j ↦ by
      rw [zero_mul, Real.rpow_zero, one_mul, dyadicBlock_inclusion]
      by_cases hj : k - (L + L_hi) ≤ j
      · rw [ite_eq_left hj]
        have htri : ‖dyadicBlock φ j r‖ ≤ (Cblk + 1) * ‖dyadicBlock φ j f‖ := by
          have hsub : dyadicBlock φ j r =
              dyadicBlock φ j f - dyadicBlock φ j (lowPassCLM φ σ σ (k - L) f) := by
            simp [r, highPassCLM_def]
          rw [hsub]
          exact (norm_sub_le _ _).trans
            ((add_le_add_right (hblk (k - L) j f) _).trans_eq (by ring))
        have hprof :
            (2 : ℝ) ^ (σ * j) * ‖dyadicBlock φ j f‖ ≤ envelopeNorm φ σ c f * c j := by
          rw [← dyadicProfile_def]; exact dyadicProfile_le_envelopeNorm_mul hc.pos hf j
        have hcj : c j ≤ (2 : ℝ) ^ (δ * |(j : ℝ) - (k : ℝ)|) * c k := hc.ratio_le j k
        have h1 : (2 : ℝ) ^ (σ * k) * ‖dyadicBlock φ j r‖ ≤
            (Cblk + 1) * envelopeNorm φ σ c f * c k *
              ((2 : ℝ) ^ (σ * ((k : ℝ) - (j : ℝ))) *
                (2 : ℝ) ^ (δ * |(j : ℝ) - (k : ℝ)|)) := by
          calc (2 : ℝ) ^ (σ * k) * ‖dyadicBlock φ j r‖
              ≤ (2 : ℝ) ^ (σ * k) * ((Cblk + 1) * ‖dyadicBlock φ j f‖) := by gcongr
            _ = (Cblk + 1) * (2 : ℝ) ^ (σ * ((k : ℝ) - (j : ℝ))) *
                  ((2 : ℝ) ^ (σ * j) * ‖dyadicBlock φ j f‖) := by
                rw [mul_sub, Real.rpow_sub two_pos]; field_simp
            _ ≤ (Cblk + 1) * (2 : ℝ) ^ (σ * ((k : ℝ) - (j : ℝ))) *
                  (envelopeNorm φ σ c f *
                    ((2 : ℝ) ^ (δ * |(j : ℝ) - (k : ℝ)|) * c k)) := by
                have h2 : (2 : ℝ) ^ (σ * j) * ‖dyadicBlock φ j f‖ ≤
                    envelopeNorm φ σ c f * ((2 : ℝ) ^ (δ * |(j : ℝ) - (k : ℝ)|) * c k) :=
                  hprof.trans (mul_le_mul_of_nonneg_left hcj hM0)
                gcongr
            _ = _ := by ring
        have hsq := pow_le_pow_left₀ (by positivity) h1 2
        have hpow_eq (x : ℝ) : ((2 : ℝ) ^ x) ^ 2 = (2 : ℝ) ^ (2 * x) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]; congr 1; push_cast; ring
        calc ((2 : ℝ) ^ (σ * k)) ^ 2 * ‖dyadicBlock φ j r‖ ^ 2
            = ((2 : ℝ) ^ (σ * k) * ‖dyadicBlock φ j r‖) ^ 2 := by ring
          _ ≤ ((Cblk + 1) * envelopeNorm φ σ c f * c k *
                ((2 : ℝ) ^ (σ * ((k : ℝ) - (j : ℝ))) *
                  (2 : ℝ) ^ (δ * |(j : ℝ) - (k : ℝ)|))) ^ 2 := hsq
          _ = ((Cblk + 1) ^ 2 * (envelopeNorm φ σ c f) ^ 2 * (c k) ^ 2) *
                (((2 : ℝ) ^ (σ * ((k : ℝ) - (j : ℝ)))) ^ 2 *
                  ((2 : ℝ) ^ (δ * |(j : ℝ) - (k : ℝ)|)) ^ 2) := by ring
          _ = _ := by
              rw [hpow_eq, hpow_eq, show 2 * (σ * ((k : ℝ) - (j : ℝ))) =
                2 * σ * ((k : ℝ) - (j : ℝ)) by ring,
                show 2 * (δ * |(j : ℝ) - (k : ℝ)|) = 2 * δ * |(j : ℝ) - (k : ℝ)| by ring]
      · rw [ite_eq_right hj, mul_zero]
        have hzero : dyadicBlock φ j r = 0 := hL_hi j (k - L) f (by omega)
        rw [hzero, norm_zero, zero_pow two_ne_zero, mul_zero]
    have htsum := (hsum_r.mul_left (((2 : ℝ) ^ (σ * k)) ^ 2)).tsum_le_tsum hterm
      (hsum_tail.mul_left _)
    rw [tsum_mul_left, tsum_mul_left] at htsum
    calc C₁ * ((2 : ℝ) ^ (σ * k) * ‖inclusion hσ0 r‖) ^ 2
        = ((2 : ℝ) ^ (σ * k)) ^ 2 * (C₁ * ‖inclusion hσ0 r‖ ^ 2) := by ring
      _ ≤ ((2 : ℝ) ^ (σ * k)) ^ 2 *
            ∑' j : ℕ, ((2 : ℝ) ^ ((0 : ℝ) * j) *
              ‖dyadicBlock φ j (inclusion hσ0 r)‖) ^ 2 := by
          gcongr
      _ ≤ ((Cblk + 1) ^ 2 * (envelopeNorm φ σ c f) ^ 2 * (c k) ^ 2) *
            ∑' j : ℕ, if k - (L + L_hi) ≤ j then
              (2 : ℝ) ^ (2 * σ * ((k : ℝ) - (j : ℝ))) *
                (2 : ℝ) ^ (2 * δ * |(j : ℝ) - (k : ℝ)|) else 0 := htsum
      _ ≤ (Cblk + 1) ^ 2 * (envelopeNorm φ σ c f) ^ 2 * (c k) ^ 2 * B := by
          gcongr; exact (hB k).2
  have hsq : ((2 : ℝ) ^ (σ * k) * ‖inclusion hσ0 r‖) ^ 2 ≤
      (C * envelopeNorm φ σ c f * c k) ^ 2 := by
    have hCsq : C ^ 2 = C₁⁻¹ * (Cblk + 1) ^ 2 * B := Real.sq_sqrt (by positivity)
    have h1 := (le_inv_mul_iff₀ hC₁).2 hsq_lhs
    calc ((2 : ℝ) ^ (σ * k) * ‖inclusion hσ0 r‖) ^ 2
        ≤ C₁⁻¹ * ((Cblk + 1) ^ 2 * (envelopeNorm φ σ c f) ^ 2 * (c k) ^ 2 * B) := h1
      _ = C ^ 2 * (envelopeNorm φ σ c f) ^ 2 * (c k) ^ 2 := by rw [hCsq]; ring
      _ = (C * envelopeNorm φ σ c f * c k) ^ 2 := by ring
  exact (pow_le_pow_iff_left₀ (by positivity) (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hM0)
    (hc.nonneg k)) two_ne_zero).1 hsq


/-- Pointwise bound `‖toZeroAtInftyCLM hs u x‖ ≤ ‖toLinftyCLM hs u‖`. -/
private theorem norm_toZeroAtInftyCLM_apply_le_norm_toLinftyCLM {s : ℝ}
    (hs : (Module.finrank ℝ E : ℝ) < 2 * s) (u : H^{s}(E, F)) (x : E) :
    ‖toZeroAtInftyCLM hs u x‖ ≤ ‖toLinftyCLM hs u‖ := by
  by_contra hlt
  push Not at hlt
  have hopen : IsOpen {y : E | ‖toLinftyCLM hs u‖ < ‖toZeroAtInftyCLM hs u y‖} :=
    isOpen_lt continuous_const (continuous_norm.comp (toZeroAtInftyCLM hs u).continuous)
  have hpos : 0 < volume {y : E | ‖toLinftyCLM hs u‖ < ‖toZeroAtInftyCLM hs u y‖} :=
    hopen.measure_pos volume ⟨x, hlt⟩
  have hae :
      ∀ᵐ y ∂(volume : Measure E), ‖toZeroAtInftyCLM hs u y‖ ≤ ‖toLinftyCLM hs u‖ := by
    have htop := ae_le_eLpNormEssSup (f := (toLinftyCLM hs u : E → F)) (μ := volume)
    have hne : eLpNormEssSup (toLinftyCLM hs u : E → F) volume ≠ (∞ : ℝ≥0∞) := by
      rw [← eLpNorm_exponent_top (Lp.aestronglyMeasurable _)]; exact Lp.eLpNorm_ne_top _
    filter_upwards [coeFn_toLinftyCLM hs u, htop] with y hy₁ hy₂
    rw [← hy₁, ← toReal_eNorm, Lp.norm_def, eLpNorm_exponent_top (Lp.aestronglyMeasurable _)]
    exact ENNReal.toReal_mono hne hy₂
  have hzero : volume {y : E | ‖toLinftyCLM hs u‖ < ‖toZeroAtInftyCLM hs u y‖} = 0 := by
    rw [ae_iff] at hae
    exact measure_mono_null (fun y hy ↦ not_le.2 hy) hae
  exact hpos.ne' hzero

/-- Classical Lipschitz bound for `toZeroAtInftyCLM hs a` in 1D (`s > 3/2`), with sharp constant
`‖toLinftyCLM hs1 (derivCLM s a)‖`. -/
private theorem norm_toZeroAtInftyCLM_sub_le {s : ℝ} (hs : (Module.finrank ℝ ℝ : ℝ) < 2 * s)
    (hs1 : (Module.finrank ℝ ℝ : ℝ) < 2 * (s - 1)) (a : H^{s}(ℝ)) (x y : ℝ) :
    ‖toZeroAtInftyCLM hs a x - toZeroAtInftyCLM hs a y‖ ≤
      ‖toLinftyCLM hs1 (derivCLM s a)‖ * ‖x - y‖ := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := toZeroAtInftyCLM hs a) (f' := toZeroAtInftyCLM hs1 (derivCLM s a))
    (s := Set.univ) (C := ‖toLinftyCLM hs1 (derivCLM s a)‖)
    (fun z _ ↦ (hasDerivAt_toZeroAtInftyCLM hs hs1 a z).hasDerivWithinAt)
    (fun z _ ↦ norm_toZeroAtInftyCLM_apply_le_norm_toLinftyCLM hs1 (derivCLM s a) z)
    convex_univ (Set.mem_univ y) (Set.mem_univ x)
  simpa using h


end CommutatorHelpers

/-- For `s > 1/2`, the `L²` part of `mulOfAbsLtCLM` at order `r = 0` is pointwise multiplication by
`toZeroAtInftyCLM hs a`. -/
private theorem toLp_mulOfAbsLtCLM_zero_ae {s : ℝ}
    (h : (Module.finrank ℝ ℝ : ℝ) + 2 * |(0 : ℝ)| < 2 * s) (a : H^{s}(ℝ))
    (v : H^{0}(ℝ)) :
    ((mulOfAbsLtCLM h a v).toLp : ℝ → ℂ) =ᵐ[volume]
      fun x : ℝ ↦ toZeroAtInftyCLM (by linarith [abs_nonneg (0 : ℝ)]) a x * v.toLp x := by
  have hs' : (Module.finrank ℝ ℝ : ℝ) < 2 * s := by linarith [abs_nonneg (0 : ℝ)]
  have hs0 : (0 : ℝ) ≤ s := by rw [Module.finrank_self, Nat.cast_one] at hs'; linarith
  have htoLp_cont : Continuous (fun w : H^{0}(ℝ) ↦ w.toLp) := by
    have heq : (fun w : H^{0}(ℝ) ↦ w.toLp) = ⇑(toLpₗᵢ ℝ ℂ 0 2) :=
      funext fun w ↦ (toLpₗᵢ_apply w).symm
    rw [heq]; exact (toLpₗᵢ ℝ ℂ 0 2).continuous
  let R_map : H^{0}(ℝ) → Lp ℂ 2 (volume : Measure ℝ) := fun w ↦
    (ContinuousLinearMap.mul ℂ ℂ).holderL volume ∞ 2 2 (toLinftyCLM hs' a) w.toLp
  have hL_cont : Continuous (fun w : H^{0}(ℝ) ↦ (mulOfAbsLtCLM h a w).toLp) :=
    htoLp_cont.comp (mulOfAbsLtCLM h a).continuous
  have hR_cont : Continuous R_map :=
    ((ContinuousLinearMap.mul ℂ ℂ).holderL volume ∞ 2 2 (toLinftyCLM hs' a)).continuous.comp
      htoLp_cont
  have heq : (mulOfAbsLtCLM h a v).toLp = R_map v := by
    refine congrFun ((SchwartzMap.denseRange_toBesselPotentialSpaceCLM (E := ℝ) (F := ℂ)
      (p := 2)
      (0 : ℝ) ENNReal.ofNat_ne_top).equalizer hL_cont hR_cont (funext fun ψ ↦ ?_)) v
    set ws : H^{s}(ℝ) := SchwartzMap.toBesselPotentialSpaceCLM s 2 ψ
    have hinc : SchwartzMap.toBesselPotentialSpaceCLM (0 : ℝ) 2 ψ = inclusion hs0 ws :=
      (inclusion_toBesselPotentialSpaceCLM hs0 ψ).symm
    change (mulOfAbsLtCLM h a (SchwartzMap.toBesselPotentialSpaceCLM 0 2 ψ)).toLp =
      R_map (SchwartzMap.toBesselPotentialSpaceCLM 0 2 ψ)
    rw [hinc, mulOfAbsLtCLM_inclusion h hs0 a ws]
    refine Lp.ext ?_
    dsimp only [R_map]
    rw [ContinuousLinearMap.holderL_apply_apply]
    filter_upwards [inclusion_toLp_ae_eq_toZeroAtInftyCLM hs' hs0 (mulCLM hs' a ws),
      (ContinuousLinearMap.mul ℂ ℂ).coeFn_holder (p := ∞) (q := 2) (r := 2) (μ := volume)
        (toLinftyCLM hs' a) (inclusion hs0 ws).toLp,
      coeFn_toLinftyCLM hs' a, inclusion_toLp_ae_eq_toZeroAtInftyCLM hs' hs0 ws] with
      x h₁ h₂ h₃ h₄
    rw [h₁, h₂, h₃, h₄, mul_apply', toZeroAtInftyCLM_mulCLM]
  rw [heq]
  dsimp only [R_map]
  rw [ContinuousLinearMap.holderL_apply_apply]
  filter_upwards [(ContinuousLinearMap.mul ℂ ℂ).coeFn_holder (p := ∞) (q := 2) (r := 2)
    (μ := volume) (toLinftyCLM hs' a) v.toLp, coeFn_toLinftyCLM hs' a] with x h₁ h₂
  rw [h₁, h₂, mul_apply']


section EnvelopeDyadicCommutator

private theorem lineDerivOp_littlewoodPaleyBlock_comm (φ : ContDiffBump (0 : ℝ)) (m : ℕ)
    (T : 𝓢'(ℝ, ℂ)) :
    ∂_{(1 : ℝ)} (littlewoodPaleyBlock ℂ φ m T) = littlewoodPaleyBlock ℂ φ m (∂_{(1 : ℝ)} T) := by
  have hF : (𝓕 (∂_{(1 : ℝ)} (littlewoodPaleyBlock ℂ φ m T)) : 𝓢'(ℝ, ℂ)) =
      (𝓕 (littlewoodPaleyBlock ℂ φ m (∂_{(1 : ℝ)} T)) : 𝓢'(ℝ, ℂ)) := by
    have h1 : ∀ u : 𝓢'(ℝ, ℂ),
        (𝓕 (littlewoodPaleyBlock ℂ φ m u) : 𝓢'(ℝ, ℂ)) =
          TemperedDistribution.smulLeftCLM ℂ (fun ξ ↦ (φ.inhomogeneousLittlewoodPaley m ξ : ℂ))
            (𝓕 u) := fun u ↦ by
      rw [littlewoodPaleyBlock_apply, TemperedDistribution.fourierMultiplierCLM_apply,
        FourierTransform.fourier_fourierInv_eq]
    rw [fourier_lineDerivOp_eq, h1, h1, fourier_lineDerivOp_eq, map_smul]
    congr 1
    ext ψ
    rw [TemperedDistribution.smulLeftCLM_apply_apply, TemperedDistribution.smulLeftCLM_apply_apply,
      TemperedDistribution.smulLeftCLM_apply_apply, TemperedDistribution.smulLeftCLM_apply_apply]
    congr 1
    ext ξ
    have hL := SchwartzMap.smulLeftCLM_apply_apply (F := ℂ)
      (φ.hasTemperateGrowth_ofReal_inhomogeneousLittlewoodPaley m)
    have hR := SchwartzMap.smulLeftCLM_apply_apply (F := ℂ)
      (g := fun x : ℝ ↦ ((inner ℝ x (1 : ℝ) : ℝ) : ℂ)) (by fun_prop)
    rw [hR, hL, hL, hR]
    simp only [smul_eq_mul]; ring
  calc ∂_{(1 : ℝ)} (littlewoodPaleyBlock ℂ φ m T)
      = 𝓕⁻ (𝓕 (∂_{(1 : ℝ)} (littlewoodPaleyBlock ℂ φ m T))) :=
        (FourierTransform.fourierInv_fourier_eq _).symm
    _ = 𝓕⁻ (𝓕 (littlewoodPaleyBlock ℂ φ m (∂_{(1 : ℝ)} T))) := by rw [hF]
    _ = littlewoodPaleyBlock ℂ φ m (∂_{(1 : ℝ)} T) := FourierTransform.fourierInv_fourier_eq _

/-- High-frequency part bound for `[P_k, f_hi] ∂_x g`. -/
private theorem dyadicComm_hi_bound (φ : ContDiffBump (0 : ℝ)) {s σ δ : ℝ}
    (hs : 3 < 2 * s) (hsσ : s ≤ σ)
    {K C_hi : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ (k : ℕ) (u : Lp ℂ ∞ (volume : Measure ℝ)),
      ∃ g : Lp ℂ ∞ (volume : Measure ℝ),
        littlewoodPaleyBlock ℂ φ k (u : 𝓢'(ℝ, ℂ)) = g ∧ ‖g‖ ≤ K * ‖u‖)
    (hhi : ∀ {c : ℕ → ℝ}, IsSlowlyVaryingEnvelope δ c →
      ∀ {f : H^{σ}(ℝ)}, HasEnvelopeBound φ σ c f → ∀ k : ℕ,
        (2 : ℝ) ^ (σ * k) *
            ‖inclusion (by linarith : (0 : ℝ) ≤ σ) (highPassCLM φ σ (k - φ.bonyOffset) f)‖ ≤
          C_hi * envelopeNorm φ σ c f * c k)
    {c : ℕ → ℝ} (hc : IsSlowlyVaryingEnvelope δ c) {f g : H^{σ}(ℝ)}
    (hf : HasEnvelopeBound φ σ c f) (k : ℕ) :
    let f_hi : H^{σ}(ℝ) := highPassCLM φ σ (k - φ.bonyOffset) f
    (2 : ℝ) ^ (σ * k) *
        ‖ofLp 0 (dyadicBlockCLM φ 0 k
            (inclusion (by linarith : (0 : ℝ) ≤ σ - 1)
              (mulCLM (by rw [Module.finrank_self, Nat.cast_one]; linarith)
                (inclusion (by linarith : σ - 1 ≤ σ) f_hi) (derivCLM σ g)))) -
          mulOfAbsLtCLM (by rw [Module.finrank_self, Nat.cast_one]; simp; linarith) f_hi
            (ofLp 0 (dyadicBlockCLM φ 0 k
              (inclusion (by linarith : (0 : ℝ) ≤ σ - 1) (derivCLM σ g))))‖ ≤
      ((1 + K) * C_hi) * c k *
        (‖toLinftyCLM (by rw [Module.finrank_self, Nat.cast_one]; linarith)
            (derivCLM s (inclusion hsσ g))‖ * envelopeNorm φ σ c f) := by
  intro f_hi
  have hσ' : (Module.finrank ℝ ℝ : ℝ) < 2 * σ := by rw [Module.finrank_self, Nat.cast_one]; linarith
  have hσ1' : (Module.finrank ℝ ℝ : ℝ) < 2 * (σ - 1) := by
    rw [Module.finrank_self, Nat.cast_one]; linarith
  have hs1' : (Module.finrank ℝ ℝ : ℝ) < 2 * (s - 1) := by
    rw [Module.finrank_self, Nat.cast_one]; linarith
  have hσ0 : (0 : ℝ) ≤ σ := by linarith
  have hσ10 : (0 : ℝ) ≤ σ - 1 := by linarith
  have hlow_mul : (Module.finrank ℝ ℝ : ℝ) + 2 * |(0 : ℝ)| < 2 * σ := by
    rw [Module.finrank_self, Nat.cast_one]; simp; linarith
  have hdg_inf :
      toLinftyCLM hσ1' (derivCLM σ g) = toLinftyCLM hs1' (derivCLM s (inclusion hsσ g)) := by
    rw [← inclusion_derivCLM hsσ g, toLinftyCLM_inclusion hs1' (by linarith)]
  have hterm1 : ‖ofLp 0 (dyadicBlockCLM φ 0 k
      (inclusion hσ10 (mulCLM hσ1' (inclusion (by linarith) f_hi) (derivCLM σ g))))‖ ≤
      ‖inclusion hσ0 f_hi‖ * ‖toLinftyCLM hσ1' (derivCLM σ g)‖ := by
    rw [← norm_toLp_eq, toLp_ofLp, dyadicBlockCLM_apply]
    calc ‖dyadicBlock φ k (inclusion hσ10
            (mulCLM hσ1' (inclusion (by linarith) f_hi) (derivCLM σ g)))‖
        ≤ ‖inclusion le_rfl (inclusion hσ10
            (mulCLM hσ1' (inclusion (by linarith) f_hi) (derivCLM σ g)))‖ :=
          norm_dyadicBlock_le_norm_inclusion_comm φ le_rfl k _
      _ = ‖(inclusion hσ10
            (mulCLM hσ1' (inclusion (by linarith) f_hi) (derivCLM σ g))).toLp‖ := by
          rw [inclusion_self, norm_toLp_eq]
      _ ≤ ‖inclusion hσ0 f_hi‖ * ‖toLinftyCLM hσ1' (derivCLM σ g)‖ := by
          have heq_lp :
              (inclusion hσ10 (mulCLM hσ1' (inclusion (by linarith) f_hi) (derivCLM σ g))).toLp =
                (ContinuousLinearMap.mul ℂ ℂ).holderL volume 2 ∞ 2
                  (inclusion hσ0 f_hi).toLp (toLinftyCLM hσ1' (derivCLM σ g)) := by
            refine Lp.ext ?_
            rw [ContinuousLinearMap.holderL_apply_apply]
            filter_upwards [inclusion_toLp_ae_eq_toZeroAtInftyCLM hσ1' hσ10
                (mulCLM hσ1' (inclusion (by linarith) f_hi) (derivCLM σ g)),
              (ContinuousLinearMap.mul ℂ ℂ).coeFn_holder (p := 2) (q := ∞) (r := 2) (μ := volume)
                (inclusion hσ0 f_hi).toLp (toLinftyCLM hσ1' (derivCLM σ g)),
              inclusion_toLp_ae_eq_toZeroAtInftyCLM hσ' hσ0 f_hi,
              coeFn_toLinftyCLM hσ1' (derivCLM σ g)] with x h₁ h₂ h₃ h₄
            rw [h₁, h₂, h₃, h₄, mul_apply', toZeroAtInftyCLM_mulCLM, toZeroAtInftyCLM_inclusion]
          rw [heq_lp, ContinuousLinearMap.holderL_apply_apply]
          have h1 := (ContinuousLinearMap.mul ℂ ℂ).norm_holder_apply_apply_le (p := 2) (q := ∞)
            (r := 2) (μ := volume) (inclusion hσ0 f_hi).toLp (toLinftyCLM hσ1' (derivCLM σ g))
          have hmul1 : ‖ContinuousLinearMap.mul ℂ ℂ‖ ≤ 1 := ContinuousLinearMap.opNorm_mul_le _ _
          calc _ ≤ 1 * ‖(inclusion hσ0 f_hi).toLp‖ * ‖toLinftyCLM hσ1' (derivCLM σ g)‖ :=
                h1.trans (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right hmul1 (norm_nonneg _)) (norm_nonneg _))
            _ = ‖inclusion hσ0 f_hi‖ * ‖toLinftyCLM hσ1' (derivCLM σ g)‖ := by
                rw [one_mul, norm_toLp_eq]
  have hterm2 : ‖mulOfAbsLtCLM hlow_mul f_hi
      (ofLp 0 (dyadicBlockCLM φ 0 k (inclusion hσ10 (derivCLM σ g))))‖ ≤
      K * ‖inclusion hσ0 f_hi‖ * ‖toLinftyCLM hσ1' (derivCLM σ g)‖ := by
    obtain ⟨dg_k, hdg_k_dist, hdg_k_norm⟩ := hK k (toLinftyCLM hσ1' (derivCLM σ g))
    have hdg_ae : (dyadicBlock φ k (derivCLM σ g) : ℝ → ℂ) =ᵐ[volume] (dg_k : ℝ → ℂ) := by
      refine Lp.ae_eq_of_toTemperedDistribution_apply_eq _
        ((Lp.memLp dg_k).locallyIntegrable le_top) fun ψ ↦ ?_
      rw [coe_dyadicBlock, ← toTemperedDistribution_toLinftyCLM hσ1' (derivCLM σ g),
        hdg_k_dist, Lp.toTemperedDistribution_apply]
    have heq_lp :
        (mulOfAbsLtCLM hlow_mul f_hi
          (ofLp 0 (dyadicBlockCLM φ 0 k (inclusion hσ10 (derivCLM σ g))))).toLp =
          (ContinuousLinearMap.mul ℂ ℂ).holderL volume 2 ∞ 2 (inclusion hσ0 f_hi).toLp dg_k := by
      refine Lp.ext ?_
      rw [ContinuousLinearMap.holderL_apply_apply]
      filter_upwards [toLp_mulOfAbsLtCLM_zero_ae hlow_mul f_hi _,
        (ContinuousLinearMap.mul ℂ ℂ).coeFn_holder (p := 2) (q := ∞) (r := 2) (μ := volume)
          (inclusion hσ0 f_hi).toLp dg_k,
        inclusion_toLp_ae_eq_toZeroAtInftyCLM hσ' hσ0 f_hi, hdg_ae] with x h₁ h₂ h₃ h₄
      rw [h₁, h₂, h₃, mul_apply', toLp_ofLp, dyadicBlockCLM_apply, dyadicBlock_inclusion, h₄]
    rw [← norm_toLp_eq, heq_lp, ContinuousLinearMap.holderL_apply_apply]
    have h1 := (ContinuousLinearMap.mul ℂ ℂ).norm_holder_apply_apply_le (p := 2) (q := ∞)
      (r := 2) (μ := volume) (inclusion hσ0 f_hi).toLp dg_k
    have hmul1 : ‖ContinuousLinearMap.mul ℂ ℂ‖ ≤ 1 := ContinuousLinearMap.opNorm_mul_le _ _
    calc _ ≤ 1 * ‖(inclusion hσ0 f_hi).toLp‖ * (K * ‖toLinftyCLM hσ1' (derivCLM σ g)‖) :=
          h1.trans (mul_le_mul (mul_le_mul_of_nonneg_right hmul1 (norm_nonneg _))
            hdg_k_norm (norm_nonneg _) (by positivity))
      _ = K * ‖inclusion hσ0 f_hi‖ * ‖toLinftyCLM hσ1' (derivCLM σ g)‖ := by
          rw [one_mul, norm_toLp_eq]; ring
  have hhi_bd := hhi hc hf k
  calc (2 : ℝ) ^ (σ * k) *
          ‖ofLp 0 (dyadicBlockCLM φ 0 k
              (inclusion hσ10 (mulCLM hσ1' (inclusion (by linarith) f_hi) (derivCLM σ g)))) -
            mulOfAbsLtCLM hlow_mul f_hi
              (ofLp 0 (dyadicBlockCLM φ 0 k (inclusion hσ10 (derivCLM σ g))))‖
      ≤ (2 : ℝ) ^ (σ * k) *
          ((1 + K) * ‖inclusion hσ0 f_hi‖ * ‖toLinftyCLM hσ1' (derivCLM σ g)‖) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact (norm_sub_le _ _).trans (by linarith [hterm1, hterm2])
    _ = (1 + K) * ((2 : ℝ) ^ (σ * k) * ‖inclusion hσ0 f_hi‖) *
          ‖toLinftyCLM hs1' (derivCLM s (inclusion hsσ g))‖ := by rw [hdg_inf]; ring
    _ ≤ (1 + K) * (C_hi * envelopeNorm φ σ c f * c k) *
          ‖toLinftyCLM hs1' (derivCLM s (inclusion hsσ g))‖ := by gcongr
    _ = ((1 + K) * C_hi) * c k *
          (‖toLinftyCLM hs1' (derivCLM s (inclusion hsσ g))‖ * envelopeNorm φ σ c f) := by ring

/-- Spectral localization of `[P_k, f_lo] (∂_x g)` to the dyadic window `j ∈ [k - L, k + L)`. -/
private theorem dyadicComm_lo_localize (φ : ContDiffBump (0 : ℝ)) {σ : ℝ} (hσ : 3 < 2 * σ)
    {L_lp L_ann : ℕ}
    (hL_lp : ∀ j k : ℕ, j + L_lp ≤ k →
      littlewoodPaleyBlock ℂ φ j ∘SL littlewoodPaleyBlock ℂ φ k = 0 ∧
      littlewoodPaleyBlock ℂ φ k ∘SL littlewoodPaleyBlock ℂ φ j = 0)
    (hL_lo : ∀ j k : ℕ, j + L_ann ≤ k → (2 : ℝ) ^ j * φ.rOut < (1 / 2 : ℝ) * φ.rIn * (2 : ℝ) ^ k)
    (hL_hi : ∀ j k : ℕ, 1 ≤ k → k + L_ann ≤ j →
      2 * φ.rOut * (2 : ℝ) ^ k < (2 : ℝ) ^ (j - 1) * φ.rIn)
    (f g : H^{σ}(ℝ)) {k : ℕ} (hkM : φ.bonyOffset < k) :
    let L : ℕ := max L_lp L_ann + 2
    let f_lo : H^{σ}(ℝ) := lowPassCLM φ σ σ (k - φ.bonyOffset) f
    let hσ' : (Module.finrank ℝ ℝ : ℝ) < 2 * σ := by
      rw [Module.finrank_self, Nat.cast_one]; linarith
    let hσ1' : (Module.finrank ℝ ℝ : ℝ) < 2 * (σ - 1) := by
      rw [Module.finrank_self, Nat.cast_one]; linarith
    let hσ10 : (0 : ℝ) ≤ σ - 1 := by linarith
    let hlow_mul : (Module.finrank ℝ ℝ : ℝ) + 2 * |(0 : ℝ)| < 2 * σ := by
      rw [Module.finrank_self, Nat.cast_one]; simp; linarith
    let g_mid : Lp ℂ 2 (volume : Measure ℝ) :=
      ∑ j ∈ Finset.Ico (k - L) (k + L), dyadicBlock φ j (derivCLM σ g)
    (ofLp 0 (dyadicBlockCLM φ 0 k
          (inclusion hσ10 (mulCLM hσ1' (inclusion (by linarith) f_lo) (derivCLM σ g)))) -
        mulOfAbsLtCLM hlow_mul f_lo
          (ofLp 0 (dyadicBlockCLM φ 0 k (inclusion hσ10 (derivCLM σ g))))).toLp =
      dyadicBlock φ k (ofLp 0 ((ContinuousLinearMap.mul ℂ ℂ).holderL volume ∞ 2 2
          (toLinftyCLM hσ' f_lo) g_mid)) -
        (ContinuousLinearMap.mul ℂ ℂ).holderL volume ∞ 2 2
          (toLinftyCLM hσ' f_lo) (dyadicBlock φ k (ofLp 0 g_mid)) := by
  intro L f_lo hσ' hσ1' hσ10 hlow_mul g_mid
  set M := φ.bonyOffset
  have hk1 : 1 ≤ k := by have := φ.two_le_bonyOffset; omega
  have hdg_lim : Tendsto (fun N ↦ ∑ j ∈ Finset.range N, dyadicBlock φ j (derivCLM σ g))
      atTop (𝓝 (inclusion hσ10 (derivCLM σ g)).toLp) := by
    have h1 := ((toLpₗᵢ ℝ ℂ 0 2).continuous.tendsto _).comp
      (tendsto_lowPassCLM φ (inclusion hσ10 (derivCLM σ g)))
    rw [toLpₗᵢ_apply] at h1
    refine h1.congr fun N ↦ lp_eq_of_toDistr_eq' ?_
    have htoD : ∀ v : H^{0}(ℝ), (v.toLp : 𝓢'(ℝ, ℂ)) = v.toDistr := fun v ↦ by simp
    simp only [Function.comp_apply, toLpₗᵢ_apply, htoD, toDistr_lowPassCLM,
      Lp.toTemperedDistribution_sum, coe_dyadicBlock, toDistr_inclusion]
  let mulLo : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
    (ContinuousLinearMap.mul ℂ ℂ).holderL volume ∞ 2 2 (toLinftyCLM hσ' f_lo)
  let toH0 : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] H^{0}(ℝ) :=
    (toLpₗᵢ ℝ ℂ 0 2).symm.toContinuousLinearEquiv.toContinuousLinearMap
  let T_comm : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
    (dyadicBlockCLM φ 0 k ∘L toH0 ∘L mulLo) - (mulLo ∘L dyadicBlockCLM φ 0 k ∘L toH0)
  have htoH0_eq (v : Lp ℂ 2 (volume : Measure ℝ)) : toH0 v = ofLp 0 v :=
    ext (by simp [toH0, toDistr_ofLp])
  have hT_f : T_comm (inclusion hσ10 (derivCLM σ g)).toLp =
      (ofLp 0 (dyadicBlockCLM φ 0 k
          (inclusion hσ10 (mulCLM hσ1' (inclusion (by linarith) f_lo) (derivCLM σ g)))) -
        mulOfAbsLtCLM hlow_mul f_lo
          (ofLp 0 (dyadicBlockCLM φ 0 k (inclusion hσ10 (derivCLM σ g))))).toLp := by
    rw [toLp_sub, toLp_ofLp]
    dsimp only [T_comm]
    rw [sub_apply, comp_apply, comp_apply, comp_apply, comp_apply,
      dyadicBlockCLM_apply, dyadicBlockCLM_apply, dyadicBlockCLM_apply, htoH0_eq, htoH0_eq]
    congr 1
    · refine dyadicBlock_eq_of_toDistr_eq φ ?_ k
      rw [toDistr_ofLp, neg_zero, besselPotential_zero, ContinuousLinearMap.id_apply,
        toDistr_inclusion, ← toDistr_toLp_inclusion hσ10]
      congr 1
      refine Lp.ext ?_
      dsimp only [mulLo]
      rw [ContinuousLinearMap.holderL_apply_apply]
      filter_upwards [(ContinuousLinearMap.mul ℂ ℂ).coeFn_holder (p := ∞) (q := 2) (r := 2)
          (μ := volume) (toLinftyCLM hσ' f_lo) (inclusion hσ10 (derivCLM σ g)).toLp,
        coeFn_toLinftyCLM hσ' f_lo,
        inclusion_toLp_ae_eq_toZeroAtInftyCLM hσ1' hσ10 (derivCLM σ g),
        inclusion_toLp_ae_eq_toZeroAtInftyCLM hσ1' hσ10
          (mulCLM hσ1' (inclusion (by linarith) f_lo) (derivCLM σ g))] with x h₁ h₂ h₃ h₄
      rw [h₁, h₂, h₃, h₄, mul_apply', toZeroAtInftyCLM_mulCLM, toZeroAtInftyCLM_inclusion]
    · have hblk_eq : dyadicBlock φ k (ofLp 0 (inclusion hσ10 (derivCLM σ g)).toLp) =
          dyadicBlock φ k (inclusion hσ10 (derivCLM σ g)) :=
        dyadicBlock_eq_of_toDistr_eq φ (by
          rw [toDistr_ofLp, neg_zero, besselPotential_zero, ContinuousLinearMap.id_apply,
            toDistr_toLp_inclusion hσ10, toDistr_inclusion]) k
      rw [hblk_eq]
      refine Lp.ext ?_
      dsimp only [mulLo]
      rw [ContinuousLinearMap.holderL_apply_apply]
      filter_upwards [(ContinuousLinearMap.mul ℂ ℂ).coeFn_holder (p := ∞) (q := 2) (r := 2)
          (μ := volume) (toLinftyCLM hσ' f_lo) _,
        coeFn_toLinftyCLM hσ' f_lo,
        toLp_mulOfAbsLtCLM_zero_ae hlow_mul f_lo _] with x h₁ h₂ h₃
      rw [h₁, h₂, h₃, mul_apply', toLp_ofLp, dyadicBlockCLM_apply]
  have hT_van : ∀ j : ℕ, j ∉ Finset.Ico (k - L) (k + L) →
      T_comm (dyadicBlock φ j (derivCLM σ g)) = 0 := fun j hj ↦ by
    rw [Finset.mem_Ico, not_and_or, not_le, not_lt] at hj
    dsimp only [T_comm]
    rw [sub_apply, comp_apply, comp_apply, comp_apply, comp_apply,
      dyadicBlockCLM_apply, dyadicBlockCLM_apply, htoH0_eq, htoH0_eq]
    have hpart2 : dyadicBlock φ k (ofLp 0 (dyadicBlock φ j (derivCLM σ g))) = 0 := by
      refine lp_eq_of_toDistr_eq' ?_
      rw [coe_dyadicBlock, Lp.toTemperedDistribution_zero, toDistr_ofLp, neg_zero,
        besselPotential_zero, ContinuousLinearMap.id_apply, coe_dyadicBlock]
      rcases hj with hlt | hge
      · exact congrArg (fun T : 𝓢'(ℝ, ℂ) →L[ℂ] 𝓢'(ℝ, ℂ) ↦ T (derivCLM σ g).toDistr)
          (hL_lp j k (by omega)).2
      · exact congrArg (fun T : 𝓢'(ℝ, ℂ) →L[ℂ] 𝓢'(ℝ, ℂ) ↦ T (derivCLM σ g).toDistr)
          (hL_lp k j (by omega)).1
    have hpart1 : dyadicBlock φ k (ofLp 0 (mulLo (dyadicBlock φ j (derivCLM σ g)))) = 0 := by
      refine lp_eq_of_toDistr_eq' ?_
      rw [coe_dyadicBlock, Lp.toTemperedDistribution_zero, toDistr_ofLp, neg_zero,
        besselPotential_zero, ContinuousLinearMap.id_apply, littlewoodPaleyBlock_apply]
      have hflo_van : IsVanishingOn
          (𝓕 ((toLinftyCLM hσ' f_lo : Lp ℂ ∞ (volume : Measure ℝ)) : 𝓢'(ℝ, ℂ)) : 𝓢'(ℝ, ℂ))
          (closedBall 0 ((2 : ℝ) ^ (k - M) * φ.rOut))ᶜ := by
        rw [toTemperedDistribution_toLinftyCLM, toDistr_lowPassCLM,
          show (𝓕 (∑ m ∈ Finset.range (k - M), littlewoodPaleyBlock ℂ φ m f.toDistr) :
            𝓢'(ℝ, ℂ)) =
            ∑ m ∈ Finset.range (k - M), (𝓕 (littlewoodPaleyBlock ℂ φ m f.toDistr) : 𝓢'(ℝ, ℂ))
            from map_sum (fourierCLM ℂ 𝓢'(ℝ, ℂ)) _ _]
        intro ψ hψ
        rw [_root_.sum_apply]
        refine Finset.sum_eq_zero fun m hm ↦ ?_
        have hmle : m ≤ k - M := (Finset.mem_range.1 hm).le
        exact (isVanishingOn_fourier_littlewoodPaleyBlock φ m f.toDistr).mono
          (Set.compl_subset_compl.2 (closedBall_subset_closedBall
            (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hmle) φ.rOut_pos.le)))
          ψ hψ
      have hR₁_le : (2 : ℝ) ^ (k - M) * φ.rOut ≤ (1 / 4 : ℝ) * ((2 : ℝ) ^ (k - 1) * φ.rIn) :=
        φ.two_pow_sub_bonyOffset_mul_rOut_le hkM.le
      rcases hj with hlt | hge
      · have hprod_van := TemperedDistribution.isVanishingOn_fourier_holderL_closedBall_compl
          (p₁ := (∞ : ℝ≥0∞)) (p₂ := (2 : ℝ≥0∞)) (p := (2 : ℝ≥0∞)) (ContinuousLinearMap.mul ℂ ℂ)
          (mul_pos (pow_pos two_pos _) φ.rOut_pos) (mul_pos (pow_pos two_pos _) φ.rOut_pos)
          hflo_van (coe_dyadicBlock φ j (derivCLM σ g) ▸
            isVanishingOn_fourier_littlewoodPaleyBlock φ j (derivCLM σ g).toDistr)
        refine TauCeti.BesovSpace.fourierMultiplierCLM_eq_zero_of_isVanishingOn hprod_van ?_
        obtain ⟨k', rfl⟩ := Nat.exists_eq_add_one.2 hk1
        refine (tsupport_comp_subset Complex.ofReal_zero _).trans
          ((φ.tsupport_inhomogeneousLittlewoodPaley_succ_subset k').trans fun ξ hξ hmem ↦ ?_)
        have h1 := hL_lo j k' (by omega)
        rw [Nat.add_sub_cancel] at hR₁_le
        have h1' : (2 : ℝ) ^ j * φ.rOut < (1 / 2 : ℝ) * ((2 : ℝ) ^ k' * φ.rIn) := by
          linarith [show (1 / 2 : ℝ) * φ.rIn * (2 : ℝ) ^ k' = (1 / 2 : ℝ) * ((2 : ℝ) ^ k' * φ.rIn)
            by ring]
        have hpos : 0 < (2 : ℝ) ^ k' * φ.rIn := mul_pos (pow_pos two_pos k') φ.rIn_pos
        have h2 := mem_closedBall_zero_iff.1 hmem
        linarith [hξ.1]
      · obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := Nat.exists_eq_add_one.2 (by omega)
        have hdg_out : IsVanishingOn
            (𝓕 ((dyadicBlock φ (j' + 1) (derivCLM σ g) : Lp ℂ 2 volume) : 𝓢'(ℝ, ℂ)) :
              𝓢'(ℝ, ℂ)) (closedBall 0 ((2 : ℝ) ^ (j' + 1) * φ.rOut))ᶜ := by
          rw [coe_dyadicBlock]
          exact isVanishingOn_fourier_littlewoodPaleyBlock φ (j' + 1) _
        have hdg_van : IsVanishingOn
            (𝓕 ((dyadicBlock φ (j' + 1) (derivCLM σ g) : Lp ℂ 2 volume) : 𝓢'(ℝ, ℂ)) :
              𝓢'(ℝ, ℂ)) (ball 0 ((2 : ℝ) ^ j' * φ.rIn)) := by
          rw [coe_dyadicBlock]
          refine (isVanishingOn_fourier_littlewoodPaleyBlock_succ φ j' _).mono fun _ hξ ↦ ?_
          simp only [Set.mem_compl_iff, Set.mem_sdiff]; exact fun h ↦ h.2 hξ
        have hrad_lt : (2 : ℝ) ^ (k - M) * φ.rOut < (2 : ℝ) ^ j' * φ.rIn := by
          have h1 := hL_hi (j' + 1) k hk1 (by omega)
          rw [Nat.add_sub_cancel] at h1
          have hle : (2 : ℝ) ^ (k - M) * φ.rOut ≤ (2 : ℝ) ^ k * φ.rOut :=
            mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two (Nat.sub_le k M))
              φ.rOut_pos.le
          have hle2 : (2 : ℝ) ^ k * φ.rOut ≤ 2 * φ.rOut * (2 : ℝ) ^ k := by
            nlinarith [pow_pos (two_pos (α := ℝ)) k, φ.rOut_pos]
          linarith
        have hprod_van := TemperedDistribution.isVanishingOn_fourier_holderL_ball
          (p₁ := ∞) (p₂ := 2) (p := 2) (ContinuousLinearMap.mul ℂ ℂ)
          (mul_pos (pow_pos two_pos _) φ.rOut_pos) (mul_pos (pow_pos two_pos _) φ.rOut_pos)
          hrad_lt hflo_van hdg_out hdg_van
        refine TauCeti.BesovSpace.fourierMultiplierCLM_eq_zero_of_isVanishingOn hprod_van ?_
        refine (tsupport_comp_subset Complex.ofReal_zero _).trans
          ((φ.tsupport_inhomogeneousLittlewoodPaley_subset_closedBall k).trans
            (closedBall_subset_ball ?_))
        have h1 := hL_hi (j' + 1) k hk1 (by omega)
        rw [Nat.add_sub_cancel] at h1
        have h2 : (2 : ℝ) ^ (k - M) * φ.rOut ≤ (2 : ℝ) ^ k * φ.rOut :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two (Nat.sub_le k M))
            φ.rOut_pos.le
        linarith
    rw [hpart1, hpart2, map_zero, sub_self]
  have hlim_T := (T_comm.continuous.tendsto _).comp hdg_lim
  have hconst_T : Tendsto (fun N ↦ T_comm (∑ j ∈ Finset.range N, dyadicBlock φ j (derivCLM σ g)))
      atTop (𝓝 (T_comm g_mid)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (k + L)] with N hN
    dsimp only [g_mid]
    rw [map_sum, map_sum]
    exact Finset.sum_subset
      (fun j hj ↦ Finset.mem_range.2 ((Finset.mem_Ico.1 hj).2.trans_le hN)) fun j _ hj ↦ hT_van j hj
  have heq_T :
      (ofLp 0 (dyadicBlockCLM φ 0 k
          (inclusion hσ10 (mulCLM hσ1' (inclusion (by linarith) f_lo) (derivCLM σ g)))) -
        mulOfAbsLtCLM hlow_mul f_lo
          (ofLp 0 (dyadicBlockCLM φ 0 k (inclusion hσ10 (derivCLM σ g))))).toLp =
        T_comm g_mid := by
    rw [← hT_f]
    exact tendsto_nhds_unique hlim_T hconst_T
  rw [heq_T]
  dsimp only [T_comm]
  rw [sub_apply, comp_apply, comp_apply, comp_apply, comp_apply,
    dyadicBlockCLM_apply, dyadicBlockCLM_apply, htoH0_eq, htoH0_eq]

/-- **Envelope dyadic commutator estimate**: for `s > 3/2`, `σ ≥ s`, and `0 < δ < σ`, there exists
`C ≥ 0` (depending only on `φ`, `s`, `σ`, `δ`) such that for any `δ`-slowly varying sequence `c`,
any `f, g ∈ H^{σ}(ℝ)` with `HasEnvelopeBound φ σ c f` and `HasEnvelopeBound φ σ c g`, and every
`k : ℕ`:
`2^{σ k} * ‖[P_k, f] ∂_x g‖_{L²} ≤`
`  C * c_k * (‖∂_x f‖_{L^∞} ‖g‖_{H_c^σ} + ‖∂_x g‖_{L^∞} ‖f‖_{H_c^σ})`. -/
theorem exists_dyadicProfile_commutator_derivCLM_le (φ : ContDiffBump (0 : ℝ)) {s σ δ : ℝ}
    (hs : 3 < 2 * s) (hsσ : s ≤ σ) (hδ0 : 0 < δ) (hδσ : δ < σ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {c : ℕ → ℝ}, IsSlowlyVaryingEnvelope δ c →
      ∀ {f g : H^{σ}(ℝ)}, HasEnvelopeBound φ σ c f → HasEnvelopeBound φ σ c g → ∀ k : ℕ,
        (2 : ℝ) ^ (σ * k) *
            ‖ofLp 0 (dyadicBlockCLM φ 0 k
                (inclusion (by linarith : (0 : ℝ) ≤ σ - 1)
                  (mulCLM (by rw [Module.finrank_self, Nat.cast_one]; linarith)
                    (inclusion (by linarith : σ - 1 ≤ σ) f) (derivCLM σ g)))) -
              mulOfAbsLtCLM (by rw [Module.finrank_self, Nat.cast_one]; simp; linarith) f
                (ofLp 0 (dyadicBlockCLM φ 0 k
                  (inclusion (by linarith : (0 : ℝ) ≤ σ - 1) (derivCLM σ g))))‖ ≤
          C * c k *
            (‖toLinftyCLM (by rw [Module.finrank_self, Nat.cast_one]; linarith)
                (derivCLM s (inclusion hsσ f))‖ * envelopeNorm φ σ c g +
              ‖toLinftyCLM (by rw [Module.finrank_self, Nat.cast_one]; linarith)
                (derivCLM s (inclusion hsσ g))‖ * envelopeNorm φ σ c f) := by
  set M := φ.bonyOffset
  obtain ⟨L_lp, hL_lp⟩ := exists_littlewoodPaleyBlock_compL_eq_zero (E := ℝ) (F := ℂ) φ φ
  obtain ⟨L_ann, _, hL_lo, hL_hi⟩ :=
    TauCeti.BesovSpace.exists_annular_overlap_offset (E := ℝ)
      (c₁ := (1 / 2 : ℝ) * φ.rIn) (c₂ := 2 * φ.rOut) (mul_pos (by norm_num) φ.rIn_pos) φ
  set L : ℕ := max L_lp L_ann + 2
  obtain ⟨C_comm, hC_comm, hcomm⟩ :=
    TauCeti.BesovSpace.exists_littlewoodPaleyBlock_commutator_le (E := ℝ) φ
  obtain ⟨K, hK0, hK⟩ := Lp.exists_lp_block_norm_le (E := ℝ) φ
  obtain ⟨K₀, hK₀, hlow⟩ := Lp.exists_norm_sum_block_toBesovSpaceCLM_le (E := ℝ) φ
  obtain ⟨C_hi, _, hhi⟩ :=
    exists_norm_inclusion_highPassCLM_le_envelopeNorm (E := ℝ) φ hδ0 hδσ M
  set C₁ : ℝ := (2 * L) * C_comm * K₀ * (2 * Real.pi * φ.rOut) * (2 : ℝ) ^ ((|σ - 1| + δ) * L)
  set C₂ : ℝ := (1 + K) * C_hi
  set C : ℝ := max C₁ C₂
  have hC₁0 : 0 ≤ C₁ := by
    dsimp only [C₁]
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hC_comm) hK₀)
      (mul_nonneg (mul_nonneg zero_le_two Real.pi_pos.le) φ.rOut_pos.le)) (by positivity)
  refine ⟨C, le_max_of_le_left hC₁0, fun {c} hc {f g} hf hg k ↦ ?_⟩
  have hσ' : (Module.finrank ℝ ℝ : ℝ) < 2 * σ := by rw [Module.finrank_self, Nat.cast_one]; linarith
  have hσ1' : (Module.finrank ℝ ℝ : ℝ) < 2 * (σ - 1) := by
    rw [Module.finrank_self, Nat.cast_one]; linarith
  have hs1' : (Module.finrank ℝ ℝ : ℝ) < 2 * (s - 1) := by
    rw [Module.finrank_self, Nat.cast_one]; linarith
  have hσ10 : (0 : ℝ) ≤ σ - 1 := by linarith
  have hlow_mul : (Module.finrank ℝ ℝ : ℝ) + 2 * |(0 : ℝ)| < 2 * σ := by
    rw [Module.finrank_self, Nat.cast_one]; simp; linarith
  set f_lo : H^{σ}(ℝ) := lowPassCLM φ σ σ (k - M) f
  set f_hi : H^{σ}(ℝ) := highPassCLM φ σ (k - M) f
  have hf_split : f = f_lo + f_hi := (lowPassCLM_add_highPassCLM φ (k - M) f).symm
  let commOp : H^{σ}(ℝ) → H^{0}(ℝ) := fun a ↦
    ofLp 0 (dyadicBlockCLM φ 0 k
        (inclusion hσ10 (mulCLM hσ1' (inclusion (by linarith) a) (derivCLM σ g)))) -
      mulOfAbsLtCLM hlow_mul a (ofLp 0 (dyadicBlockCLM φ 0 k (inclusion hσ10 (derivCLM σ g))))
  have hcomm_add : commOp f = commOp f_lo + commOp f_hi := by
    refine injective_toLp ℝ ℂ 0 2 ?_
    dsimp only [commOp]
    conv_lhs => rw [hf_split]
    simp only [map_add, add_apply, toLp_sub, toLp_add, toLp_ofLp]
    abel
  have hcomm_hi : (2 : ℝ) ^ (σ * k) * ‖commOp f_hi‖ ≤
      C₂ * c k * (‖toLinftyCLM hs1' (derivCLM s (inclusion hsσ g))‖ * envelopeNorm φ σ c f) :=
    dyadicComm_hi_bound φ hs hsσ hK0 (fun j u ↦ hK j u) hhi hc hf k
  have hcomm_lo : (2 : ℝ) ^ (σ * k) * ‖commOp f_lo‖ ≤
      C₁ * c k * (‖toLinftyCLM hs1' (derivCLM s (inclusion hsσ f))‖ * envelopeNorm φ σ c g) := by
    by_cases hkM : k ≤ M
    · have hflo0 : f_lo = 0 := by
        dsimp only [f_lo]; rw [Nat.sub_eq_zero_of_le hkM, lowPassCLM_zero, zero_apply]
      have h0 : commOp f_lo = 0 := by
        refine injective_toLp ℝ ℂ 0 2 ?_
        dsimp only [commOp]; rw [hflo0]; simp [toLp_ofLp]
      rw [h0, norm_zero, mul_zero]
      exact mul_nonneg (mul_nonneg hC₁0 (hc.nonneg k))
        (mul_nonneg (norm_nonneg _) (envelopeNorm_nonneg hc.pos hg))
    push Not at hkM
    have hN_pos : 1 ≤ k - M := by omega
    have hflo_lip : ∀ x y : ℝ,
        ‖toZeroAtInftyCLM hσ' f_lo x - toZeroAtInftyCLM hσ' f_lo y‖ ≤
          (K₀ * ‖toLinftyCLM hs1' (derivCLM s (inclusion hsσ f))‖) * ‖x - y‖ := fun x y ↦ by
      have hdf_inf : toLinftyCLM hσ1' (derivCLM σ f) =
          toLinftyCLM hs1' (derivCLM s (inclusion hsσ f)) := by
        rw [← inclusion_derivCLM hsσ f, toLinftyCLM_inclusion hs1' (by linarith)]
      have hd_flo : ‖toLinftyCLM hσ1' (derivCLM σ f_lo)‖ ≤
          K₀ * ‖toLinftyCLM hσ1' (derivCLM σ f)‖ := by
        obtain ⟨n, hn⟩ := Nat.exists_eq_add_one.2 hN_pos
        have hsum_eq : toLinftyCLM hσ1' (derivCLM σ f_lo) =
            ∑ m ∈ Finset.range (n + 1),
              (Lp.toBesovSpaceCLM ℂ φ ∞ (toLinftyCLM hσ1' (derivCLM σ f))).block m := by
          refine LinearMap.ker_eq_bot.1 Lp.ker_toTemperedDistributionCLM_eq_bot ?_
          simp only [ContinuousLinearMap.coe_coe, Lp.toTemperedDistributionCLM_apply,
            toTemperedDistribution_toLinftyCLM, Lp.toTemperedDistribution_sum,
            Lp.coe_block_toBesovSpaceCLM]
          rw [toDistr_derivCLM, toDistr_lowPassCLM, ← hn,
            show ∂_{(1 : ℝ)} (∑ m ∈ Finset.range (k - M), littlewoodPaleyBlock ℂ φ m f.toDistr) =
              ∑ m ∈ Finset.range (k - M), ∂_{(1 : ℝ)} (littlewoodPaleyBlock ℂ φ m f.toDistr) from
                map_sum (LineDeriv.lineDerivOpCLM ℂ 𝓢'(ℝ, ℂ) (1 : ℝ)) _ _]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [lineDerivOp_littlewoodPaleyBlock_comm, toDistr_derivCLM]
        rw [hsum_eq]
        exact hlow n (toLinftyCLM hσ1' (derivCLM σ f))
      rw [hdf_inf] at hd_flo
      exact (norm_toZeroAtInftyCLM_sub_le hσ' hσ1' f_lo x y).trans
        (mul_le_mul_of_nonneg_right hd_flo (norm_nonneg _))
    set g_mid : Lp ℂ 2 (volume : Measure ℝ) :=
      ∑ j ∈ Finset.Ico (k - L) (k + L), dyadicBlock φ j (derivCLM σ g)
    have hcomm_loc := dyadicComm_lo_localize φ (by linarith) hL_lp hL_lo hL_hi f g hkM
    have hg_mid_blk : littlewoodPaleyBlock ℂ φ k (g_mid : 𝓢'(ℝ, ℂ)) =
        (dyadicBlock φ k (ofLp 0 g_mid) : 𝓢'(ℝ, ℂ)) := by
      rw [coe_dyadicBlock, toDistr_ofLp, neg_zero, besselPotential_zero,
        ContinuousLinearMap.id_apply]
    have hflo_memLp : MemLp (toZeroAtInftyCLM hσ' f_lo : ℝ → ℂ) ∞ volume :=
      (toZeroAtInftyCLM hσ' f_lo).toBCF.memLp_top
    obtain ⟨w_comm, hw_dist, hw_norm⟩ := hcomm (F := ℂ) (p := 2) k hflo_memLp
      (mul_nonneg hK₀ (norm_nonneg _)) hflo_lip g_mid (dyadicBlock φ k (ofLp 0 g_mid)) hg_mid_blk
    have hcomm_eq_w : (commOp f_lo).toLp = w_comm := by
      refine lp_eq_of_toDistr_eq' ?_
      rw [hcomm_loc, Lp.toTemperedDistribution_sub, coe_dyadicBlock, toDistr_ofLp, neg_zero,
        besselPotential_zero, ContinuousLinearMap.id_apply, ← hw_dist]
      have hmul_eq (v : Lp ℂ 2 (volume : Measure ℝ)) :
          (ContinuousLinearMap.mul ℂ ℂ).holderL volume ∞ 2 2 (toLinftyCLM hσ' f_lo) v =
          (ContinuousLinearMap.lsmul ℂ ℂ).holderL volume ∞ 2 2
            (hflo_memLp.toLp (toZeroAtInftyCLM hσ' f_lo)) v := by
        refine Lp.ext ?_
        rw [ContinuousLinearMap.holderL_apply_apply, ContinuousLinearMap.holderL_apply_apply]
        filter_upwards [(ContinuousLinearMap.mul ℂ ℂ).coeFn_holder (p := ∞) (q := 2) (r := 2)
            (μ := volume) (toLinftyCLM hσ' f_lo) v,
          (ContinuousLinearMap.lsmul ℂ ℂ).coeFn_holder (p := ∞) (q := 2) (r := 2)
            (μ := volume) (hflo_memLp.toLp _) v,
          coeFn_toLinftyCLM hσ' f_lo, hflo_memLp.coeFn_toLp] with x h₁ h₂ h₃ h₄
        rw [h₁, h₂, h₃, h₄]; rfl
      rw [hmul_eq, hmul_eq]
    have hg_mid_norm : (2 : ℝ) ^ ((σ - 1) * k) * ‖g_mid‖ ≤
        (2 * L) * (2 * Real.pi * φ.rOut) * (2 : ℝ) ^ ((|σ - 1| + δ) * L) *
          envelopeNorm φ σ c g * c k := by
      have hcard : ((Finset.Ico (k - L) (k + L)).card : ℝ) ≤ 2 * L := by
        rw [Nat.card_Ico]; exact_mod_cast (by omega : k + L - (k - L) ≤ 2 * L)
      have hMg0 : 0 ≤ envelopeNorm φ σ c g := envelopeNorm_nonneg hc.pos hg
      calc (2 : ℝ) ^ ((σ - 1) * k) * ‖g_mid‖
          ≤ ∑ j ∈ Finset.Ico (k - L) (k + L),
              (2 : ℝ) ^ ((σ - 1) * k) * ‖dyadicBlock φ j (derivCLM σ g)‖ := by
            rw [← Finset.mul_sum]
            exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
        _ ≤ ∑ _j ∈ Finset.Ico (k - L) (k + L),
              (2 * Real.pi * φ.rOut) * (2 : ℝ) ^ ((|σ - 1| + δ) * L) *
                envelopeNorm φ σ c g * c k := by
            refine Finset.sum_le_sum fun j hj ↦ ?_
            have hj' := Finset.mem_Ico.1 hj
            have hB := norm_dyadicBlock_derivCLM_le_comm φ (by linarith) j g
            have hrpow : (2 : ℝ) ^ ((σ - 1) * k) ≤
                (2 : ℝ) ^ (|σ - 1| * L) * (2 : ℝ) ^ ((σ - 1) * j) := by
              refine Real.rpow_mul_le_rpow_abs_mul_mul_rpow_mul one_le_two (σ - 1)
                (abs_sub_le_iff.2 ⟨?_, ?_⟩)
              all_goals rw [sub_le_iff_le_add']; exact_mod_cast (by omega)
            have hcj : c j ≤ (2 : ℝ) ^ (δ * L) * c k := by
              refine (hc.ratio_le j k).trans (mul_le_mul_of_nonneg_right
                (Real.rpow_le_rpow_of_exponent_le one_le_two ?_) (hc.nonneg k))
              have habs : |(j : ℝ) - (k : ℝ)| ≤ (L : ℝ) := by
                rw [abs_sub_le_iff]
                constructor <;> rw [sub_le_iff_le_add'] <;> exact_mod_cast (by omega)
              exact mul_le_mul_of_nonneg_left habs hδ0.le
            have hprof : (2 : ℝ) ^ (σ * j) * ‖dyadicBlock φ j g‖ ≤ envelopeNorm φ σ c g * c j := by
              rw [← dyadicProfile_def]; exact dyadicProfile_le_envelopeNorm_mul hc.pos hg j
            have hprof' : (2 : ℝ) ^ (σ * j) * ‖dyadicBlock φ j g‖ ≤
                envelopeNorm φ σ c g * ((2 : ℝ) ^ (δ * L) * c k) :=
              hprof.trans (mul_le_mul_of_nonneg_left hcj hMg0)
            calc (2 : ℝ) ^ ((σ - 1) * k) * ‖dyadicBlock φ j (derivCLM σ g)‖
                ≤ ((2 : ℝ) ^ (|σ - 1| * L) * (2 : ℝ) ^ ((σ - 1) * j)) *
                    (2 * Real.pi * φ.rOut * (2 : ℝ) ^ j * ‖dyadicBlock φ j g‖) :=
                  mul_le_mul hrpow hB (norm_nonneg _) (by positivity)
              _ = (2 * Real.pi * φ.rOut) * (2 : ℝ) ^ (|σ - 1| * L) *
                    ((2 : ℝ) ^ (σ * j) * ‖dyadicBlock φ j g‖) := by
                  have h2j : (2 : ℝ) ^ ((σ - 1) * j) * (2 : ℝ) ^ j = (2 : ℝ) ^ (σ * j) := by
                    rw [← Real.rpow_natCast, ← Real.rpow_add two_pos]; congr 1; ring
                  calc _ = (2 * Real.pi * φ.rOut) * (2 : ℝ) ^ (|σ - 1| * L) *
                            (((2 : ℝ) ^ ((σ - 1) * j) * (2 : ℝ) ^ j) *
                              ‖dyadicBlock φ j g‖) := by ring
                    _ = _ := by rw [h2j]
              _ ≤ (2 * Real.pi * φ.rOut) * (2 : ℝ) ^ (|σ - 1| * L) *
                    (envelopeNorm φ σ c g * ((2 : ℝ) ^ (δ * L) * c k)) :=
                  mul_le_mul_of_nonneg_left hprof' (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two
                    Real.pi_pos.le) φ.rOut_pos.le) (by positivity))
              _ = (2 * Real.pi * φ.rOut) * (2 : ℝ) ^ ((|σ - 1| + δ) * L) *
                    envelopeNorm φ σ c g * c k := by
                  rw [add_mul, Real.rpow_add two_pos]; ring
        _ = ((Finset.Ico (k - L) (k + L)).card : ℝ) *
              ((2 * Real.pi * φ.rOut) * (2 : ℝ) ^ ((|σ - 1| + δ) * L) *
                envelopeNorm φ σ c g * c k) := by simp
        _ ≤ (2 * L) *
              ((2 * Real.pi * φ.rOut) * (2 : ℝ) ^ ((|σ - 1| + δ) * L) *
                envelopeNorm φ σ c g * c k) :=
            mul_le_mul_of_nonneg_right hcard (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
              (mul_nonneg zero_le_two Real.pi_pos.le) φ.rOut_pos.le) (by positivity)) hMg0)
              (hc.nonneg k))
        _ = (2 * L) * (2 * Real.pi * φ.rOut) * (2 : ℝ) ^ ((|σ - 1| + δ) * L) *
              envelopeNorm φ σ c g * c k := by ring
    rw [← norm_toLp_eq, hcomm_eq_w]
    have hpow_comb : (2 : ℝ) ^ (σ * k) * (2 : ℝ) ^ (-(k : ℝ)) = (2 : ℝ) ^ ((σ - 1) * k) := by
      rw [← Real.rpow_add two_pos]; congr 1; ring
    calc (2 : ℝ) ^ (σ * k) * ‖w_comm‖
        ≤ (2 : ℝ) ^ (σ * k) * (C_comm * (2 : ℝ) ^ (-(k : ℝ)) *
            (K₀ * ‖toLinftyCLM hs1' (derivCLM s (inclusion hsσ f))‖) * ‖g_mid‖) :=
          mul_le_mul_of_nonneg_left hw_norm (by positivity)
      _ = C_comm * K₀ * ‖toLinftyCLM hs1' (derivCLM s (inclusion hsσ f))‖ *
            ((2 : ℝ) ^ (σ * k) * (2 : ℝ) ^ (-(k : ℝ)) * ‖g_mid‖) := by ring
      _ = C_comm * K₀ * ‖toLinftyCLM hs1' (derivCLM s (inclusion hsσ f))‖ *
            ((2 : ℝ) ^ ((σ - 1) * k) * ‖g_mid‖) := by rw [hpow_comb]
      _ ≤ C_comm * K₀ * ‖toLinftyCLM hs1' (derivCLM s (inclusion hsσ f))‖ *
            ((2 * L) * (2 * Real.pi * φ.rOut) * (2 : ℝ) ^ ((|σ - 1| + δ) * L) *
              envelopeNorm φ σ c g * c k) := by gcongr
      _ = C₁ * c k * (‖toLinftyCLM hs1' (derivCLM s (inclusion hsσ f))‖ *
            envelopeNorm φ σ c g) := by dsimp only [C₁]; ring
  have hnn₁ : 0 ≤ c k * (‖toLinftyCLM hs1' (derivCLM s (inclusion hsσ f))‖ *
      envelopeNorm φ σ c g) :=
    mul_nonneg (hc.nonneg k) (mul_nonneg (norm_nonneg _) (envelopeNorm_nonneg hc.pos hg))
  have hnn₂ : 0 ≤ c k * (‖toLinftyCLM hs1' (derivCLM s (inclusion hsσ g))‖ *
      envelopeNorm φ σ c f) :=
    mul_nonneg (hc.nonneg k) (mul_nonneg (norm_nonneg _) (envelopeNorm_nonneg hc.pos hf))
  calc (2 : ℝ) ^ (σ * k) * ‖commOp f‖
      ≤ (2 : ℝ) ^ (σ * k) * ‖commOp f_lo‖ + (2 : ℝ) ^ (σ * k) * ‖commOp f_hi‖ := by
        rw [hcomm_add, ← mul_add]
        exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)
    _ ≤ C₁ * (c k * (‖toLinftyCLM hs1' (derivCLM s (inclusion hsσ f))‖ * envelopeNorm φ σ c g)) +
          C₂ * (c k * (‖toLinftyCLM hs1' (derivCLM s (inclusion hsσ g))‖ *
            envelopeNorm φ σ c f)) := by
        linarith [hcomm_lo, hcomm_hi]
    _ ≤ C * (c k * (‖toLinftyCLM hs1' (derivCLM s (inclusion hsσ f))‖ * envelopeNorm φ σ c g)) +
          C * (c k * (‖toLinftyCLM hs1' (derivCLM s (inclusion hsσ g))‖ * envelopeNorm φ σ c f)) :=
        add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) hnn₁)
          (mul_le_mul_of_nonneg_right (le_max_right _ _) hnn₂)
    _ = _ := by ring

end EnvelopeDyadicCommutator

end BesselPotentialSpace
