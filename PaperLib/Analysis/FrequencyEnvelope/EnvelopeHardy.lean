module

public import PaperLib.Analysis.FrequencyEnvelope.Commutator
public import PaperLib.Analysis.FrequencyEnvelope.Envelope

import TauCeti.Analysis.Distribution.TemperedDistribution.LittlewoodPaley
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.SpecialFunctions.Pow.Real

/-!
# Frequency-Envelope One-Sided Hardy Commutator Estimates

Building on the Littlewood–Paley frequency envelopes in
`PaperLib.Analysis.FrequencyEnvelope.Envelope` and the one-sided Hardy commutators in
`PaperLib.Analysis.FrequencyEnvelope.Commutator`, this module proves the frequency-envelope
one-sided Hardy commutator estimates on `H^{σ}(ℝ)`:

* For `σ ≥ s > 3/2` and `0 < δ < σ`, there exists `C ≥ 0` (depending on `φ`, `s`, `σ`, `δ`)
  such that for any `δ`-slowly varying sequence `c`, any `f ∈ H^{σ}(ℝ)` with
  `HasEnvelopeBound φ σ c f`, and any `g ∈ H^{s}(ℝ)`, the commutators
  `[P_+, f] ∂_x g` and `[P_-, f] ∂_x g` satisfy `HasEnvelopeBound φ σ c` with
  `‖[P_±, f] ∂_x g‖_{H_c^σ} ≤ C ‖f‖_{H_c^σ} ‖g‖_{H^s}`.

## Main declarations

* `BesselPotentialSpace.exists_envelopeNorm_hardyPosCommCLM_derivCLM_le`,
  `BesselPotentialSpace.exists_envelopeNorm_hardyNegCommCLM_derivCLM_le`: envelope one-sided Hardy
  commutator estimates for `[P_±, f] ∂_x g`.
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

/-- High-pass `L²` envelope tail bound: for `0 < δ < σ` and any offset `L : ℕ`, there exists
`C ≥ 0` such that
`2^{σ k} * ‖inclusion hσ0 (highPassCLM φ σ (k - L) f)‖ ≤ C * ‖f‖_{H_c^σ} * c k`. -/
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
end CommutatorHelpers

/-! ### Envelope One-Sided Hardy Commutator Estimates -/

section EnvelopeHardy

private theorem inclusion_hardyPosCommCLM_zero {σ r : ℝ} (hσ : 0 ≤ σ) (hr : 1 < 2 * r)
    (f : H^{σ}(ℝ)) (g : H^{r}(ℝ)) :
    inclusion hσ (hardyPosCommCLM hσ hr f g) =
      hardyPosCommCLM le_rfl hr (inclusion hσ f) g := by
  refine injective_toLp ℝ ℂ 0 2 ((Lp.fourierTransformₗᵢ ℝ ℂ).injective (Lp.ext ?_))
  filter_upwards [fourier_toLp_inclusion hσ (hardyPosCommCLM hσ hr f g),
    fourier_toLp_hardyPosCommCLM hσ hr f g,
    fourier_toLp_hardyPosCommCLM le_rfl hr (inclusion hσ f) g] with ξ h₁ h₂ h₃
  change (𝓕 (inclusion hσ (hardyPosCommCLM hσ hr f g)).toLp : Lp ℂ 2 volume) ξ =
    (𝓕 (hardyPosCommCLM le_rfl hr (inclusion hσ f) g).toLp : Lp ℂ 2 volume) ξ
  rw [h₁, smul_eq_mul, h₂, h₃, ← integral_const_mul]
  refine integral_congr_ae ?_
  have hf_sh := (Measure.measurePreserving_sub_left (volume : Measure ℝ) ξ
    ).quasiMeasurePreserving.ae (fourier_toLp_inclusion hσ f)
  filter_upwards [hf_sh] with η hη
  rw [hη, smul_eq_mul]
  have hcancel : (((1 + ‖ξ‖ ^ 2) ^ ((0 - σ) / 2) : ℝ) : ℂ) *
      (((1 + ‖ξ‖ ^ 2) ^ (σ / 2) : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Real.rpow_add (by positivity),
      show (0 - σ) / 2 + σ / 2 = 0 by ring, Real.rpow_zero, Complex.ofReal_one]
  simp only [neg_zero, zero_div, Real.rpow_zero, Complex.ofReal_one, one_mul, zero_sub]
  calc (((1 + ‖ξ‖ ^ 2) ^ (-σ / 2) : ℝ) : ℂ) *
        ((((1 + ‖ξ‖ ^ 2) ^ (σ / 2) : ℝ) : ℂ) * oppSign ξ η *
          ((((1 + ‖ξ - η‖ ^ 2) ^ (-σ / 2) : ℝ) : ℂ) * (𝓕 f.toLp : Lp ℂ 2 volume) (ξ - η)) *
          ((((1 + ‖η‖ ^ 2) ^ (-r / 2) : ℝ) : ℂ) * (𝓕 g.toLp : Lp ℂ 2 volume) η))
      = ((((1 + ‖ξ‖ ^ 2) ^ ((0 - σ) / 2) : ℝ) : ℂ) *
          (((1 + ‖ξ‖ ^ 2) ^ (σ / 2) : ℝ) : ℂ)) *
        (oppSign ξ η *
          ((((1 + ‖ξ - η‖ ^ 2) ^ (-σ / 2) : ℝ) : ℂ) * (𝓕 f.toLp : Lp ℂ 2 volume) (ξ - η)) *
          ((((1 + ‖η‖ ^ 2) ^ (-r / 2) : ℝ) : ℂ) * (𝓕 g.toLp : Lp ℂ 2 volume) η)) := by
        rw [zero_sub]; ring
    _ = _ := by rw [hcancel, one_mul]

/-- Opposite-sign spectral localization for `hardyPosCommCLM`: if `f_lo` has Fourier support in
`|ζ| ≤ R` and `|ξ| > R`, then `𝓕 (hardyPosCommCLM 0 r f_lo g) ξ = 0` a.e. via
`hardyPosCommCLM_eq_sub`. -/
private theorem fourier_hardyPosCommCLM_eq_zero_of_bandlimited {r : ℝ} (hr : 1 < 2 * r)
    {R : ℝ} (hR : 0 < R) {f : H^{r}(ℝ)}
    (hf_van : ∀ᵐ ζ ∂(volume : Measure ℝ), R < |ζ| →
      (𝓕 (inclusion (by linarith : (0 : ℝ) ≤ r) f).toLp : Lp ℂ 2 (volume : Measure ℝ)) ζ = 0)
    (g : H^{r}(ℝ)) :
    ∀ᵐ ξ ∂(volume : Measure ℝ), R < |ξ| →
      (𝓕 (hardyPosCommCLM le_rfl hr (inclusion (by linarith) f) g).toLp :
        Lp ℂ 2 (volume : Measure ℝ)) ξ = 0 := by
  have hr0 : (0 : ℝ) ≤ r := by linarith
  have hr' : (Module.finrank ℝ ℝ : ℝ) < 2 * r := by rw [Module.finrank_self, Nat.cast_one]; exact hr
  rw [← inclusion_hardyPosCommCLM_zero hr0 hr f g, hardyPosCommCLM_eq_sub hr f g]
  obtain ⟨f₁, hf₁, hf_rel⟩ := exists_fourier_toL1 hr' f
  obtain ⟨g₁, hg₁, hg_rel⟩ := exists_fourier_toL1 hr' g
  obtain ⟨gP, hgP, hgP_rel⟩ := exists_fourier_toL1 hr' (hardyPosCLM r g)
  obtain ⟨w₁, hw₁, hw₁_rel⟩ := exists_fourier_toL1 hr' (mulCLM hr' f g)
  obtain ⟨w₂, hw₂, hw₂_rel⟩ := exists_fourier_toL1 hr' (mulCLM hr' f (hardyPosCLM r g))
  have hconv₁ := fourier_mulCLM_eq_convolution hr' hf₁ hg₁
  have hconv₂ := fourier_mulCLM_eq_convolution hr' hf₁ hgP
  have hw₁_eq : w₁ = ((L1.integrable_coeFn f₁).integrable_convolution (mul ℂ ℂ)
      (L1.integrable_coeFn g₁)).toL1 _ :=
    LinearMap.ker_eq_bot.mp (Lp.ker_toTemperedDistributionCLM_eq_bot
      (F := ℂ) (μ := volume) (p := 1)) (by simpa using hw₁.symm.trans hconv₁)
  have hw₂_eq : w₂ = ((L1.integrable_coeFn f₁).integrable_convolution (mul ℂ ℂ)
      (L1.integrable_coeFn gP)).toL1 _ :=
    LinearMap.ker_eq_bot.mp (Lp.ker_toTemperedDistributionCLM_eq_bot
      (F := ℂ) (μ := volume) (p := 1)) (by simpa using hw₂.symm.trans hconv₂)
  have hf₁_van : ∀ᵐ ζ ∂(volume : Measure ℝ), R < |ζ| → (f₁ : ℝ → ℂ) ζ = 0 := by
    filter_upwards [hf_van, fourier_toLp_inclusion hr0 f, hf_rel] with ζ hvan hinc hrel hgt
    have h0 := hvan hgt
    rw [hinc, smul_eq_mul, hrel, ← mul_assoc, ← Complex.ofReal_mul, ← Real.rpow_add (by positivity),
      show (0 - r) / 2 + r / 2 = 0 by ring, Real.rpow_zero, Complex.ofReal_one, one_mul] at h0
    exact h0
  have hgP_ae : (gP : ℝ → ℂ) =ᵐ[volume] fun η ↦ (if 0 < η then (1 : ℂ) else 0) * g₁ η := by
    filter_upwards [fourier_toLp_hardyPosCLM r g, hg_rel, hgP_rel] with η hP h₁ h₂
    rw [h₂, h₁] at hP
    have hpos : (((1 + ‖η‖ ^ 2) ^ (r / 2) : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (by positivity : (0 : ℝ) < (1 + ‖η‖ ^ 2) ^ (r / 2)).ne'
    apply mul_left_cancel₀ hpos; rw [hP]; split_ifs <;> ring
  have hF_sub : 𝓕 (inclusion hr0 (hardyPosCLM r (mulCLM hr' f g) -
        mulCLM hr' f (hardyPosCLM r g))).toLp =
      𝓕 (inclusion hr0 (hardyPosCLM r (mulCLM hr' f g))).toLp -
        𝓕 (inclusion hr0 (mulCLM hr' f (hardyPosCLM r g))).toLp := by
    rw [map_sub, toLp_sub, sub_eq_add_neg, FourierTransform.fourier_add,
      FourierTransform.fourier_neg, ← sub_eq_add_neg]
  rw [hF_sub]
  filter_upwards [Lp.coeFn_sub (𝓕 (inclusion hr0 (hardyPosCLM r (mulCLM hr' f g))).toLp)
      (𝓕 (inclusion hr0 (mulCLM hr' f (hardyPosCLM r g))).toLp),
    fourier_toLp_inclusion hr0 (hardyPosCLM r (mulCLM hr' f g)),
    fourier_toLp_hardyPosCLM r (mulCLM hr' f g),
    fourier_toLp_inclusion hr0 (mulCLM hr' f (hardyPosCLM r g)),
    hw₁_rel, hw₂_rel,
    hw₁_eq ▸ ((L1.integrable_coeFn f₁).integrable_convolution (mul ℂ ℂ)
      (L1.integrable_coeFn g₁)).coeFn_toL1,
    hw₂_eq ▸ ((L1.integrable_coeFn f₁).integrable_convolution (mul ℂ ℂ)
      (L1.integrable_coeFn gP)).coeFn_toL1] with ξ hsub hinc1 hP hinc2 hw1 hw2 hwc1 hwc2 hgt
  rw [hsub, Pi.sub_apply, hinc1, hP, hinc2, hw1, hw2, hwc1, hwc2]
  have hcancel : (((1 + ‖ξ‖ ^ 2) ^ ((0 - r) / 2) : ℝ) : ℂ) *
      (((1 + ‖ξ‖ ^ 2) ^ (r / 2) : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Real.rpow_add (by positivity),
      show (0 - r) / 2 + r / 2 = 0 by ring, Real.rpow_zero, Complex.ofReal_one]
  have hsh := (Measure.measurePreserving_sub_left (volume : Measure ℝ) ξ
    ).quasiMeasurePreserving.ae hf₁_van
  have hconv_sub1 : ((f₁ : ℝ → ℂ) ⋆[mul ℂ ℂ] (g₁ : ℝ → ℂ)) ξ = ∫ η : ℝ, f₁ (ξ - η) * g₁ η := by
    rw [convolution_def, ← integral_sub_left_eq_self (fun η ↦ mul ℂ ℂ (f₁ η) (g₁ (ξ - η))) volume ξ]
    simp [mul_apply']
  have hconv_sub2 : ((f₁ : ℝ → ℂ) ⋆[mul ℂ ℂ] (gP : ℝ → ℂ)) ξ = ∫ η : ℝ, f₁ (ξ - η) * gP η := by
    rw [convolution_def, ← integral_sub_left_eq_self (fun η ↦ mul ℂ ℂ (f₁ η) (gP (ξ - η))) volume ξ]
    simp [mul_apply']
  by_cases hξ : 0 < ξ
  · rw [ite_eq_left hξ, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← mul_assoc, hcancel, one_mul,
      one_mul, hconv_sub1, hconv_sub2, sub_eq_zero]
    refine integral_congr_ae ?_
    filter_upwards [hsh, hgP_ae] with η hη₁ hη₂
    rw [hη₂]
    by_cases hη : 0 < η
    · rw [ite_eq_left hη, one_mul]
    · rw [ite_eq_right hη, zero_mul, mul_zero, hη₁ (by
        rw [abs_of_pos hξ] at hgt; rw [abs_of_pos (by linarith)]; linarith), zero_mul]
  · rw [ite_eq_right hξ, smul_zero, zero_sub, smul_eq_mul, ← mul_assoc, hcancel, one_mul,
      neg_eq_zero, hconv_sub2]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hsh, hgP_ae] with η hη₁ hη₂
    rw [hη₂, Pi.zero_apply]
    by_cases hη : 0 < η
    · rw [ite_eq_left hη, one_mul, hη₁ (by
        rw [abs_of_nonpos (not_lt.1 hξ)] at hgt; rw [abs_of_neg (by linarith)]; linarith), zero_mul]
    · rw [ite_eq_right hη, zero_mul, mul_zero]

/-- **Envelope one-sided positive Hardy commutator estimate (`[P_+, f] ∂_x g`)**:
for `s > 3/2`, `σ ≥ s`, and `0 < δ < σ`, there exists `C ≥ 0` such that for any `δ`-slowly
varying `c`, `f ∈ H^{σ}(ℝ)` with `HasEnvelopeBound φ σ c f`, and `g ∈ H^{s}(ℝ)`,
`hardyPosCommCLM _ _ f (derivCLM s g)` satisfies `HasEnvelopeBound φ σ c` with
`envelopeNorm φ σ c (...) ≤ C * envelopeNorm φ σ c f * ‖g‖`. -/
theorem exists_envelopeNorm_hardyPosCommCLM_derivCLM_le (φ : ContDiffBump (0 : ℝ)) {s σ δ : ℝ}
    (hs : 3 < 2 * s) (hsσ : s ≤ σ) (hδ0 : 0 < δ) (hδσ : δ < σ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {c : ℕ → ℝ}, IsSlowlyVaryingEnvelope δ c →
      ∀ {f : H^{σ}(ℝ)} (g : H^{s}(ℝ)), HasEnvelopeBound φ σ c f →
        HasEnvelopeBound φ σ c
            (hardyPosCommCLM (by linarith : (0 : ℝ) ≤ σ) (by linarith : 1 < 2 * (s - 1)) f
              (derivCLM s g)) ∧
          envelopeNorm φ σ c
              (hardyPosCommCLM (by linarith : (0 : ℝ) ≤ σ) (by linarith : 1 < 2 * (s - 1)) f
                (derivCLM s g)) ≤
            C * envelopeNorm φ σ c f * ‖g‖ := by
  obtain ⟨L₀, hL₀⟩ := pow_unbounded_of_one_lt (2 * φ.rOut / φ.rIn) (one_lt_two (α := ℝ))
  set L : ℕ := L₀ + 1
  have hL_rad : 2 * φ.rOut ≤ (2 : ℝ) ^ L * φ.rIn := by
    have h1 : 2 * φ.rOut < (2 : ℝ) ^ L₀ * φ.rIn := (div_lt_iff₀ φ.rIn_pos).1 hL₀
    have h2 : (2 : ℝ) ^ L₀ ≤ (2 : ℝ) ^ L := pow_le_pow_right₀ one_le_two (Nat.le_succ L₀)
    nlinarith [φ.rIn_pos]
  obtain ⟨C_hi, hC_hi, hhi⟩ :=
    exists_norm_inclusion_highPassCLM_le_envelopeNorm (E := ℝ) φ hδ0 hδσ L
  set C_H : ℝ :=
    2 * Real.pi * (eLpNorm (fun η : ℝ ↦ (1 + ‖η‖ ^ 2) ^ (-(s - 1) / 2)) 2 volume).toReal
  refine ⟨C_H * C_hi, by positivity, fun {c} hc {f} g hf ↦ ?_⟩
  have hσ0 : (0 : ℝ) ≤ σ := by linarith
  have hr : 1 < 2 * (s - 1) := by linarith
  have hpt : ∀ k : ℕ,
      dyadicProfile φ σ (hardyPosCommCLM hσ0 hr f (derivCLM s g)) k ≤
        (C_H * C_hi * envelopeNorm φ σ c f * ‖g‖) * c k := fun k ↦ by
    set f_lo : H^{σ}(ℝ) := lowPassCLM φ σ σ (k - L) f
    set f_hi : H^{σ}(ℝ) := highPassCLM φ σ (k - L) f
    have hf_split : f = f_lo + f_hi := (lowPassCLM_add_highPassCLM φ (k - L) f).symm
    have hlo_zero : dyadicBlock φ k (hardyPosCommCLM hσ0 hr f_lo (derivCLM s g)) = 0 := by
      by_cases hkL : k ≤ L
      · have hflo0 : f_lo = 0 := by
          dsimp only [f_lo]; rw [Nat.sub_eq_zero_of_le hkL, lowPassCLM_zero, zero_apply]
        rw [hflo0, map_zero, zero_apply, dyadicBlock_zero]
      push Not at hkL
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := Nat.exists_eq_add_one.2 (by omega)
      refine (Lp.fourierTransformₗᵢ ℝ ℂ).injective (Lp.ext ?_)
      change (𝓕 (dyadicBlock φ (k' + 1) (hardyPosCommCLM hσ0 hr f_lo (derivCLM s g))) :
          Lp ℂ 2 (volume : Measure ℝ)) =ᵐ[volume]
        (𝓕 (0 : Lp ℂ 2 (volume : Measure ℝ)) : Lp ℂ 2 (volume : Measure ℝ))
      rw [FourierTransform.fourier_zero]
      have hflo_fourier :
          (𝓕 (inclusion hσ0 f_lo).toLp : Lp ℂ 2 (volume : Measure ℝ)) =ᵐ[volume]
            fun ζ : ℝ ↦ (∑ m ∈ Finset.range (k' + 1 - L),
                (φ.inhomogeneousLittlewoodPaley m ζ : ℂ)) *
              (𝓕 (inclusion hσ0 f).toLp : Lp ℂ 2 (volume : Measure ℝ)) ζ := by
        have hsum_lp : (inclusion hσ0 f_lo).toLp =
            ∑ m ∈ Finset.range (k' + 1 - L), dyadicBlock φ m f := by
          refine lp_eq_of_toDistr_eq' ?_
          rw [toDistr_toLp_inclusion hσ0 f_lo, toDistr_lowPassCLM, Lp.toTemperedDistribution_sum]
          exact Finset.sum_congr rfl fun m _ ↦ (coe_dyadicBlock φ m f).symm
        have hF_sum : 𝓕 (inclusion hσ0 f_lo).toLp =
            ∑ m ∈ Finset.range (k' + 1 - L), 𝓕 (dyadicBlock φ m f) := by
          rw [hsum_lp]
          exact map_sum (Lp.fourierTransformₗᵢ ℝ ℂ).toLinearMap _ _
        rw [hF_sum]
        have hfin : ∀ᵐ ζ ∂(volume : Measure ℝ), ∀ m ∈ Finset.range (k' + 1 - L),
            (𝓕 (dyadicBlock φ m f) : Lp ℂ 2 volume) ζ =
              (φ.inhomogeneousLittlewoodPaley m ζ : ℂ) *
                (𝓕 (inclusion hσ0 f).toLp : Lp ℂ 2 volume) ζ := by
          rw [ae_all_iff]
          intro m
          by_cases hm : m ∈ Finset.range (k' + 1 - L)
          · filter_upwards [fourier_dyadicBlock_ae φ hσ0 m f] with ζ hζ _
            simpa [smul_eq_mul] using hζ
          · exact .of_forall fun _ hmem ↦ False.elim (hm hmem)
        have hcoe : ∀ (s : Finset ℕ),
            ((∑ m ∈ s, (𝓕 (dyadicBlock φ m f) : Lp ℂ 2 volume) : Lp ℂ 2 volume) : ℝ → ℂ) =ᵐ[volume]
              fun ζ ↦ ∑ m ∈ s, (𝓕 (dyadicBlock φ m f) : Lp ℂ 2 volume) ζ := by
          intro s
          induction s using Finset.induction with
          | empty =>
            rw [Finset.sum_empty]
            filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)] with ζ _
            simp
          | insert m s hm ih =>
            rw [Finset.sum_insert hm]
            filter_upwards [Lp.coeFn_add (𝓕 (dyadicBlock φ m f) : Lp ℂ 2 volume)
              (∑ x ∈ s, (𝓕 (dyadicBlock φ x f) : Lp ℂ 2 volume)), ih] with ζ h₁ h₂
            rw [h₁, Pi.add_apply, h₂, Finset.sum_insert hm]
        filter_upwards [hcoe (Finset.range (k' + 1 - L)), hfin] with ζ hsum hm
        rw [hsum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun m hmem ↦ hm m hmem
      have hflo_van_ae : ∀ᵐ ζ ∂(volume : Measure ℝ),
          (2 : ℝ) ^ k' * φ.rIn < |ζ| →
            (𝓕 (inclusion (by linarith : (0 : ℝ) ≤ s - 1)
              (inclusion (by linarith : s - 1 ≤ σ) f_lo)).toLp :
                Lp ℂ 2 (volume : Measure ℝ)) ζ = 0 := by
        rw [inclusion_inclusion]
        filter_upwards [hflo_fourier] with ζ hζ hgt
        rw [hζ]
        suffices h0 : ∑ m ∈ Finset.range (k' + 1 - L),
            (φ.inhomogeneousLittlewoodPaley m ζ : ℂ) = 0 by rw [h0, zero_mul]
        refine Finset.sum_eq_zero fun m hm ↦ ?_
        have hm_lt : m < k' + 1 - L := Finset.mem_range.1 hm
        have hle_norm : (2 : ℝ) ^ m * φ.rOut ≤ ‖ζ‖ := by
          rw [Real.norm_eq_abs]
          have hpow_le : (2 : ℝ) ^ (m + L) ≤ (2 : ℝ) ^ k' :=
            pow_le_pow_right₀ one_le_two (by omega)
          have h1 : (2 : ℝ) ^ m * (2 * φ.rOut) ≤ (2 : ℝ) ^ m * ((2 : ℝ) ^ L * φ.rIn) :=
            mul_le_mul_of_nonneg_left hL_rad (by positivity)
          have h2 : (2 : ℝ) ^ m * ((2 : ℝ) ^ L * φ.rIn) = (2 : ℝ) ^ (m + L) * φ.rIn := by
            rw [pow_add]; ring
          have h3 : (2 : ℝ) ^ (m + L) * φ.rIn ≤ (2 : ℝ) ^ k' * φ.rIn :=
            mul_le_mul_of_nonneg_right hpow_le φ.rIn_pos.le
          have h4 : (2 : ℝ) ^ m * φ.rOut ≤ (2 : ℝ) ^ m * (2 * φ.rOut) := by
            nlinarith [pow_pos (two_pos (α := ℝ)) m, φ.rOut_pos]
          linarith
        rw [φ.inhomogeneousLittlewoodPaley_eq_zero_of_le_norm hle_norm, Complex.ofReal_zero]
      have hvan_comm := fourier_hardyPosCommCLM_eq_zero_of_bandlimited hr
        (mul_pos (pow_pos two_pos k') φ.rIn_pos) hflo_van_ae (derivCLM s g)
      rw [inclusion_inclusion] at hvan_comm
      filter_upwards [fourier_dyadicBlock_ae φ hσ0 (k' + 1)
          (hardyPosCommCLM hσ0 hr f_lo (derivCLM s g)),
        Lp.coeFn_zero ℂ 2 (volume : Measure ℝ), hvan_comm] with ξ h₁ h₀ hcomm_van
      rw [h₁, h₀, Pi.zero_apply, inclusion_hardyPosCommCLM_zero, smul_eq_mul]
      by_cases hξ : ‖ξ‖ ≤ (2 : ℝ) ^ k' * φ.rIn
      · rw [φ.inhomogeneousLittlewoodPaley_succ_eq_zero_of_norm_le hξ,
          Complex.ofReal_zero, zero_mul]
      · push Not at hξ
        rw [Real.norm_eq_abs] at hξ
        rw [hcomm_van hξ, mul_zero]
    have hhi_bd : dyadicProfile φ σ (hardyPosCommCLM hσ0 hr f_hi (derivCLM s g)) k ≤
        (C_H * C_hi * envelopeNorm φ σ c f * ‖g‖) * c k := by
      rw [dyadicProfile_def]
      have h1 : ‖dyadicBlock φ k (hardyPosCommCLM hσ0 hr f_hi (derivCLM s g))‖ ≤
          ‖hardyPosCommCLM le_rfl hr (inclusion hσ0 f_hi) (derivCLM s g)‖ := by
        rw [← inclusion_hardyPosCommCLM_zero]
        exact norm_dyadicBlock_le_norm_inclusion_comm φ hσ0 k _
      have h2 := norm_hardyPosCommCLM_apply_le le_rfl hr (inclusion hσ0 f_hi) (derivCLM s g)
      have h3 := norm_derivCLM_apply_le s g
      have h4 := hhi hc hf k
      calc (2 : ℝ) ^ (σ * k) * ‖dyadicBlock φ k (hardyPosCommCLM hσ0 hr f_hi (derivCLM s g))‖
          ≤ (2 : ℝ) ^ (σ * k) *
              ((eLpNorm (fun η : ℝ ↦ (1 + ‖η‖ ^ 2) ^ (-(s - 1) / 2)) 2 volume).toReal *
                ‖inclusion hσ0 f_hi‖ * (2 * Real.pi * ‖g‖)) :=
            mul_le_mul_of_nonneg_left (h1.trans (h2.trans
              (mul_le_mul_of_nonneg_left h3 (mul_nonneg ENNReal.toReal_nonneg (norm_nonneg _)))))
              (by positivity)
        _ = C_H * ((2 : ℝ) ^ (σ * k) * ‖inclusion hσ0 f_hi‖) * ‖g‖ := by dsimp only [C_H]; ring
        _ ≤ C_H * (C_hi * envelopeNorm φ σ c f * c k) * ‖g‖ := by gcongr
        _ = (C_H * C_hi * envelopeNorm φ σ c f * ‖g‖) * c k := by ring
    have heq_blk : dyadicBlock φ k (hardyPosCommCLM hσ0 hr f (derivCLM s g)) =
        dyadicBlock φ k (hardyPosCommCLM hσ0 hr f_hi (derivCLM s g)) := by
      conv_lhs => rw [hf_split]
      rw [map_add, add_apply, dyadicBlock_add, hlo_zero, zero_add]
    rw [dyadicProfile_def, heq_blk, ← dyadicProfile_def]
    exact hhi_bd
  refine ⟨hasEnvelopeBound_iff.2 ⟨_, mul_nonneg (mul_nonneg (by positivity)
    (envelopeNorm_nonneg hc.pos hf)) (norm_nonneg g), hpt⟩,
    envelopeNorm_le_of_forall_le hc.pos hpt⟩

/-- **Envelope one-sided negative Hardy commutator estimate (`[P_-, f] ∂_x g`)**:
for `s > 3/2`, `σ ≥ s`, and `0 < δ < σ`, there exists `C ≥ 0` such that for any `δ`-slowly
varying `c`, `f ∈ H^{σ}(ℝ)` with `HasEnvelopeBound φ σ c f`, and `g ∈ H^{s}(ℝ)`,
`hardyNegCommCLM _ _ f (derivCLM s g)` satisfies `HasEnvelopeBound φ σ c` with
`envelopeNorm φ σ c (...) ≤ C * envelopeNorm φ σ c f * ‖g‖`. -/
theorem exists_envelopeNorm_hardyNegCommCLM_derivCLM_le (φ : ContDiffBump (0 : ℝ)) {s σ δ : ℝ}
    (hs : 3 < 2 * s) (hsσ : s ≤ σ) (hδ0 : 0 < δ) (hδσ : δ < σ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {c : ℕ → ℝ}, IsSlowlyVaryingEnvelope δ c →
      ∀ {f : H^{σ}(ℝ)} (g : H^{s}(ℝ)), HasEnvelopeBound φ σ c f →
        HasEnvelopeBound φ σ c
            (hardyNegCommCLM (by linarith : (0 : ℝ) ≤ σ) (by linarith : 1 < 2 * (s - 1)) f
              (derivCLM s g)) ∧
          envelopeNorm φ σ c
              (hardyNegCommCLM (by linarith : (0 : ℝ) ≤ σ) (by linarith : 1 < 2 * (s - 1)) f
                (derivCLM s g)) ≤
            C * envelopeNorm φ σ c f * ‖g‖ := by
  obtain ⟨C, hC, hpos⟩ := exists_envelopeNorm_hardyPosCommCLM_derivCLM_le φ hs hsσ hδ0 hδσ
  refine ⟨C, hC, fun {c} hc {f} g hf ↦ ?_⟩
  obtain ⟨hbd, hle⟩ := hpos hc g hf
  rw [hardyNegCommCLM_def, neg_apply, neg_apply]
  exact ⟨hbd.neg, by simpa using hle⟩

end EnvelopeHardy

end BesselPotentialSpace
