module

public import PaperLib.InformationTheory.MimoCapacity.DeterministicEquivalent

import PaperLib.InformationTheory.ChannelCapacity.MimoCapacity.CdsParameterCalculus
import PaperLib.InformationTheory.ChannelCapacity.MimoCapacity.CdsStability
import PaperLib.InformationTheory.ChannelCapacity.MimoCapacity.ErgodicRateCalculus
import PaperLib.InformationTheory.ChannelCapacity.MimoCapacity.WeichselbergerApproximation
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Asymptotic Couillet–Debbah–Silverstein Convergence for Weichselberger MIMO Channels

This module establishes the asymptotic deterministic-equivalent convergence of the ergodic sum-rate
for multi-user jointly-correlated (Weichselberger) MIMO multiple-access channels under both joint
decoding and independent decoding, unconditionally under standard Lean axioms:

1. **Per-antenna bounds, witness, and sharpness**: proves nonnegativity and the uniform `O(1)`
   per-antenna upper bound `N⁻¹ * ergodicJointSumRate ≤ σsq⁻¹ * K * cDim * cF² * cΩ * cQ`,
   nonnegativity of `N⁻¹ * cdsJointDE`, an unconditional regular-schedule witness, and a sharpness
   counterexample demonstrating divergence of `N⁻¹ * cdsJointDE` when the `O(1/N)` variance
   normalization `N * Ωtilde² ≤ cΩ` is dropped.
2. **Couillet–Debbah–Silverstein / Lu–Gao–Xiao convergence**: proves
   `InformationTheory.weichselberger_cds_ergodic_sum_rate_tendsto` for general-PSD transmit
   covariances under bounded spectral norms, bounded dimension ratios, and `O(1/N)` channel
   variance profiles via unitary transmit-basis reduction, exact `s`-parameter differentiation along
   `s ↦ (s : ℂ) • Q'`, uniform $O(N^{-1/2})$ Stein/Thompson derivative approximation, and the Mean
   Value Theorem on `[0, 1]`.
3. **Corollaries**: specializes the convergence to diagonalized eigenmode power allocations
   (`cdsJointDiagDE`) and derives the independent-decoding deterministic equivalent convergence
   `(N r)⁻¹ * (ergodicIndepSumRate - cdsIndepSumDE) → 0`.

## Main results

* `InformationTheory.ergodicJointSumRate_div_N_nonneg`: nonnegativity of
  `N⁻¹ * ergodicJointSumRate`.
* `InformationTheory.cdsJointDE_div_N_nonneg`: nonnegativity of `N⁻¹ * cdsJointDE`.
* `InformationTheory.ergodicJointSumRate_div_N_le`: uniform `O(1)` per-antenna upper bound under
  spectral-norm and `O(1/N)` variance-profile bounds.
* `InformationTheory.exists_weichselbergerAsymp_schedule_witness`: non-vacuity witness for a
  regular `K = 2` Weichselberger asymptotic schedule.
* `InformationTheory.exists_weichselbergerAsymp_unbounded_divergence`: sharpness counterexample
  showing divergence of `N⁻¹ * cdsJointDE` without `O(1/N)` variance normalization.
* `InformationTheory.weichselberger_cds_ergodic_sum_rate_tendsto`: Couillet–Debbah–Silverstein /
  Lu–Gao–Xiao normalized ergodic sum-rate convergence for general-PSD covariances.
* `InformationTheory.weichselberger_cds_joint_diag_sum_rate_tendsto`: diagonalized specialization
  to `cdsJointDiagDE`.
* `InformationTheory.weichselberger_cds_indep_sum_rate_tendsto`: independent-decoding sum-rate
  convergence `(N r)⁻¹ * (ergodicIndepSumRate - cdsIndepSumDE) → 0`.

## References

* R. Couillet, M. Debbah, and J. W. Silverstein, *A deterministic equivalent for the analysis of
  correlated MIMO multiple access channels*, IEEE Trans. Inf. Theory 57(6) (2011), 3493–3514.
* A.-A. Lu, X. Gao, and C. Xiao, *Free deterministic equivalents for the analysis of MIMO multiple
  access channel for arbitrary antenna configurations*, IEEE Trans. Inf. Theory 62(8) (2016),
  4604–4629.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ComplexOrder Matrix MatrixOrder Topology

open PaperLib.InformationTheory

namespace InformationTheory

/-! ### 1. Per-antenna bounds, regular-schedule witness, and sharpness counterexample -/

/-- Nonnegativity of the per-antenna joint-decoding ergodic sum-rate
`N⁻¹ * ergodicJointSumRate`. -/
theorem ergodicJointSumRate_div_N_nonneg {K L N : ℕ} {n : Fin K → ℕ}
    (FR : Fin K → Matrix (Fin L) (Fin N) ℂ)
    (UT : ∀ k : Fin K, Matrix (Fin (n k)) (Fin (n k)) ℂ)
    (Ωtilde : ∀ k : Fin K, Matrix (Fin N) (Fin (n k)) ℝ)
    {σsq : ℝ} (hσ : 0 < σsq)
    {Q : ∀ k : Fin K, Matrix (Fin (n k)) (Fin (n k)) ℂ}
    (hQ : ∀ k, (Q k).PosSemidef) :
    0 ≤ (N : ℝ)⁻¹ * ergodicJointSumRate FR UT Ωtilde σsq Q :=
  mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg N))
    (ergodicJointSumRate_nonneg FR UT Ωtilde hσ hQ)

/-- Nonnegativity of the per-antenna deterministic equivalent `N⁻¹ * cdsJointDE`. -/
theorem cdsJointDE_div_N_nonneg {K L N : ℕ} {n : Fin K → ℕ}
    (FR : Fin K → Matrix (Fin L) (Fin N) ℂ)
    (UT : ∀ k : Fin K, Matrix (Fin (n k)) (Fin (n k)) ℂ)
    {Ω : ∀ k : Fin K, Matrix (Fin N) (Fin (n k)) ℝ} (hΩ : ∀ k i m, 0 ≤ Ω k i m)
    {σsq : ℝ} (hσ : 0 < σsq)
    {Q : ∀ k : Fin K, Matrix (Fin (n k)) (Fin (n k)) ℂ} (hQ : ∀ k, (Q k).PosSemidef) :
    0 ≤ (N : ℝ)⁻¹ * cdsJointDE FR UT Ω σsq Q :=
  mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg N)) (cdsJointDE_nonneg FR UT hΩ hσ hQ)

private lemma integral_weichselberger_entry_norm_sq {K N : ℕ} {n : Fin K → ℕ}
    (k : Fin K) (i : Fin N) (j : Fin (n k)) :
    Integrable (fun sample : WeichselbergerSample K N n ↦ ‖sample k i j‖ ^ 2)
        (weichselbergerMeasure K N n) ∧
      ∫ sample : WeichselbergerSample K N n, ‖sample k i j‖ ^ 2
          ∂weichselbergerMeasure K N n = 1 := by
  have hlaw := hasLaw_col_standardComplexGaussianMatrixMeasure (Fin N) (Fin (n k)) j
  let E : Matrix (Fin N) (Fin N) ℂ := Matrix.diagonal (Pi.single i (1 : ℂ))
  have hint_vec : Integrable (fun z : Fin N → ℂ ↦ (star z ⬝ᵥ E *ᵥ z).re)
      (standardComplexGaussianVectorMeasure (Fin N)) :=
    (integrable_dotProduct_mulVec_standardComplexGaussianVector E).re
  have heq (z : Fin N → ℂ) : (star z ⬝ᵥ E *ᵥ z).re = ‖z i‖ ^ 2 := by
    have hdot : star z ⬝ᵥ E *ᵥ z = star (z i) * z i := by
      simp [E, dotProduct, Matrix.mulVec_diagonal, Pi.single_apply]
    rw [hdot, Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re,
      Complex.normSq_eq_norm_sq]
  simp_rw [heq] at hint_vec
  have hint_mat : Integrable (fun H : Matrix (Fin N) (Fin (n k)) ℂ ↦ ‖H i j‖ ^ 2)
      (standardComplexGaussianMatrixMeasure (Fin N) (Fin (n k))) :=
    hlaw.integrable_comp hint_vec
  have hint_val : ∫ H : Matrix (Fin N) (Fin (n k)) ℂ, ‖H i j‖ ^ 2
      ∂standardComplexGaussianMatrixMeasure (Fin N) (Fin (n k)) = 1 := by
    change (∫ H : Matrix (Fin N) (Fin (n k)) ℂ, ((fun z : Fin N → ℂ ↦ ‖z i‖ ^ 2) ∘
        fun H i' ↦ H i' j) H ∂standardComplexGaussianMatrixMeasure (Fin N) (Fin (n k))) = 1
    rw [hlaw.integral_comp hint_vec.aestronglyMeasurable]
    simp_rw [← heq]
    have hre := (Complex.reCLM : ℂ →L[ℝ] ℝ).integral_comp_comm
      (integrable_dotProduct_mulVec_standardComplexGaussianVector E)
    simp only [Complex.reCLM_apply] at hre
    rw [hre, integral_dotProduct_mulVec_standardComplexGaussianVector E]
    simp [E, Matrix.trace_diagonal]
  have hmp : MeasurePreserving (fun sample : WeichselbergerSample K N n ↦ sample k)
      (weichselbergerMeasure K N n)
      (standardComplexGaussianMatrixMeasure (Fin N) (Fin (n k))) :=
    measurePreserving_eval
      (fun k' ↦ standardComplexGaussianMatrixMeasure (Fin N) (Fin (n k'))) k
  have hmeas : Measurable (fun H : Matrix (Fin N) (Fin (n k)) ℂ ↦ ‖H i j‖ ^ 2) :=
    (continuous_norm.measurable.comp (Matrix.measurable_apply (i := i) (j := j))).pow_const 2
  exact ⟨hmp.integrable_comp_of_integrable hint_mat,
    (hmp.hasLaw.integral_comp hmeas.aestronglyMeasurable).trans hint_val⟩

/-- **Uniform `O(1)` per-antenna upper bound** on `N⁻¹ * ergodicJointSumRate` under bounded
spectral norms (`FRᴴ * FR ⪯ cF² • 1`, `Q ⪯ cQ • 1`), bounded antenna ratio `n k ≤ cDim * N`, and
`O(1/N)` variance normalization `N * Ωtilde² ≤ cΩ`. -/
theorem ergodicJointSumRate_div_N_le
    {K L N : ℕ} {n : Fin K → ℕ}
    (FR : Fin K → Matrix (Fin L) (Fin N) ℂ)
    (UT : ∀ k : Fin K, Matrix (Fin (n k)) (Fin (n k)) ℂ)
    (Ωtilde : ∀ k : Fin K, Matrix (Fin N) (Fin (n k)) ℝ)
    {σsq : ℝ} (hσ : 0 < σsq)
    (hN_pos : 1 ≤ N)
    {cDim : ℝ} (hn_le : ∀ k, (n k : ℝ) ≤ cDim * (N : ℝ))
    {cF : ℝ}
    (hFR_le : ∀ k, (((cF ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) -
      (FR k)ᴴ * FR k).PosSemidef)
    {cΩ : ℝ} (hcΩ : 0 ≤ cΩ)
    (hΩ_le : ∀ k i m, (N : ℝ) * (Ωtilde k i m) ^ 2 ≤ cΩ)
    {cQ : ℝ} (hcQ : 0 ≤ cQ)
    {Q : ∀ k : Fin K, Matrix (Fin (n k)) (Fin (n k)) ℂ}
    (hQ_psd : ∀ k, (Q k).PosSemidef)
    (hQ_le : ∀ k, ((cQ : ℂ) • (1 : Matrix (Fin (n k)) (Fin (n k)) ℂ) - Q k).PosSemidef)
    (hUT : ∀ k, UT k ∈ Matrix.unitaryGroup (Fin (n k)) ℂ) :
    (N : ℝ)⁻¹ * ergodicJointSumRate FR UT Ωtilde σsq Q ≤
      σsq⁻¹ * (K : ℝ) * cDim * cF ^ 2 * cΩ * cQ := by
  have hN_cast_pos : (0 : ℝ) < N := Nat.cast_pos.2 hN_pos
  have h_integrable :
      Integrable (fun sample : WeichselbergerSample K N n ↦
        Matrix.posLogDet ((σsq⁻¹ : ℂ) • ∑ k : Fin K,
          weichselbergerChannel (FR k) (UT k) (Ωtilde k) (sample k) * Q k *
            (weichselbergerChannel (FR k) (UT k) (Ωtilde k) (sample k))ᴴ))
        (weichselbergerMeasure K N n) :=
    integrable_posLogDet_weichselberger FR UT Ωtilde hσ hQ_psd
  let maj : WeichselbergerSample K N n → ℝ := fun sample ↦
    σsq⁻¹ * cF ^ 2 * cQ *
      ∑ k : Fin K, ∑ i : Fin N, ∑ m : Fin (n k), (Ωtilde k i m) ^ 2 * ‖sample k i m‖ ^ 2
  have hmaj_int : Integrable maj (weichselbergerMeasure K N n) := by
    refine Integrable.const_mul ?_ _
    exact integrable_finsetSum Finset.univ fun k _ ↦
      integrable_finsetSum Finset.univ fun i _ ↦
        integrable_finsetSum Finset.univ fun m _ ↦
          (integral_weichselberger_entry_norm_sq k i m).1.const_mul _
  have hpt (sample : WeichselbergerSample K N n) :
      Matrix.posLogDet ((σsq⁻¹ : ℂ) • ∑ k : Fin K,
        weichselbergerChannel (FR k) (UT k) (Ωtilde k) (sample k) * Q k *
          (weichselbergerChannel (FR k) (UT k) (Ωtilde k) (sample k))ᴴ) ≤ maj sample := by
    set M_rx : Matrix (Fin L) (Fin L) ℂ := (σsq⁻¹ : ℂ) • ∑ k : Fin K,
      weichselbergerChannel (FR k) (UT k) (Ωtilde k) (sample k) * Q k *
        (weichselbergerChannel (FR k) (UT k) (Ωtilde k) (sample k))ᴴ
    have hM_psd : M_rx.PosSemidef := by
      dsimp only [M_rx]
      rw [← Complex.ofReal_inv]
      exact (Matrix.posSemidef_sum Finset.univ fun k _ ↦
        (hQ_psd k).mul_mul_conjTranspose_same _).smul
          (RCLike.ofReal_nonneg.2 (inv_pos.mpr hσ).le)
    have hlog := hM_psd.posLogDet_le_re_trace
    have htr_M : M_rx.trace.re = σsq⁻¹ * ∑ k : Fin K,
        (weichselbergerChannel (FR k) (UT k) (Ωtilde k) (sample k) * Q k *
          (weichselbergerChannel (FR k) (UT k) (Ωtilde k) (sample k))ᴴ).trace.re := by
      dsimp only [M_rx]
      rw [← Complex.ofReal_inv, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul,
        Matrix.trace_sum, Complex.re_sum]
    have hterm (k : Fin K) :
        (weichselbergerChannel (FR k) (UT k) (Ωtilde k) (sample k) * Q k *
          (weichselbergerChannel (FR k) (UT k) (Ωtilde k) (sample k))ᴴ).trace.re ≤
          cF ^ 2 * cQ * ∑ i : Fin N, ∑ m : Fin (n k),
            (Ωtilde k i m) ^ 2 * ‖sample k i m‖ ^ 2 := by
      set G : Matrix (Fin N) (Fin (n k)) ℂ :=
        Matrix.of fun i m ↦ (Ωtilde k i m : ℂ) * sample k i m
      set Qtilde : Matrix (Fin (n k)) (Fin (n k)) ℂ := (UT k)ᴴ * Q k * UT k
      have hQtilde_psd : Qtilde.PosSemidef := (hQ_psd k).conjTranspose_mul_mul_same (UT k)
      have hGQG_psd : (G * Qtilde * Gᴴ).PosSemidef := hQtilde_psd.mul_mul_conjTranspose_same G
      have hcyc1 :
          (weichselbergerChannel (FR k) (UT k) (Ωtilde k) (sample k) * Q k *
            (weichselbergerChannel (FR k) (UT k) (Ωtilde k) (sample k))ᴴ).trace.re =
            ((G * Qtilde * Gᴴ) * ((FR k)ᴴ * FR k)).trace.re := by
        congr 1
        have hmat : weichselbergerChannel (FR k) (UT k) (Ωtilde k) (sample k) * Q k *
            (weichselbergerChannel (FR k) (UT k) (Ωtilde k) (sample k))ᴴ =
            FR k * (G * Qtilde * Gᴴ) * (FR k)ᴴ := by
          simp only [weichselbergerChannel_def, G, Qtilde, Matrix.conjTranspose_mul,
            Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
        rw [hmat, Matrix.trace_mul_comm _ (FR k)ᴴ,
          ← Matrix.mul_assoc (FR k)ᴴ (FR k) (G * Qtilde * Gᴴ),
          Matrix.trace_mul_comm ((FR k)ᴴ * FR k)]
      have hstep1 : ((G * Qtilde * Gᴴ) * ((FR k)ᴴ * FR k)).trace.re ≤
          cF ^ 2 * (G * Qtilde * Gᴴ).trace.re :=
        re_trace_mul_le_smul_of_posSemidef_le (hFR_le k) hGQG_psd
      have hcyc2 : (G * Qtilde * Gᴴ).trace.re = ((Gᴴ * G) * Qtilde).trace.re := by
        congr 1
        rw [Matrix.mul_assoc G Qtilde Gᴴ, Matrix.trace_mul_comm G (Qtilde * Gᴴ),
          Matrix.mul_assoc Qtilde Gᴴ G, Matrix.trace_mul_comm Qtilde (Gᴴ * G)]
      have hUU : (UT k)ᴴ * UT k = 1 := by
        simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.1 (hUT k)
      have hQtilde_le : ((cQ : ℂ) • (1 : Matrix (Fin (n k)) (Fin (n k)) ℂ) -
        Qtilde).PosSemidef := by
        have hconj := (hQ_le k).conjTranspose_mul_mul_same (UT k)
        have hdiff : (UT k)ᴴ * ((cQ : ℂ) • 1 - Q k) * UT k = (cQ : ℂ) • 1 - Qtilde := by
          rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hUU]
        rwa [hdiff] at hconj
      have hstep2 : ((Gᴴ * G) * Qtilde).trace.re ≤ cQ * (Gᴴ * G).trace.re :=
        re_trace_mul_le_smul_of_posSemidef_le hQtilde_le
          (Matrix.posSemidef_conjTranspose_mul_self G)
      have hGG_tr : (Gᴴ * G).trace.re =
          ∑ i : Fin N, ∑ m : Fin (n k), (Ωtilde k i m) ^ 2 * ‖sample k i m‖ ^ 2 := by
        have htr_comm : (Gᴴ * G).trace = (G * Gᴴ).trace := Matrix.trace_mul_comm Gᴴ G
        rw [htr_comm]
        simp only [G, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
          Matrix.of_apply, Complex.re_sum]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
        rw [star_mul, Complex.star_def, Complex.conj_ofReal]
        have hmul : ((Ωtilde k i m : ℂ) * sample k i m) *
            ((starRingEnd ℂ) (sample k i m) * (Ωtilde k i m : ℂ)) =
            (((Ωtilde k i m) ^ 2 : ℝ) : ℂ) * (sample k i m * (starRingEnd ℂ) (sample k i m)) := by
          push_cast; ring
        rw [hmul, Complex.mul_conj, ← Complex.ofReal_mul, Complex.ofReal_re,
          Complex.normSq_eq_norm_sq]
      calc (weichselbergerChannel (FR k) (UT k) (Ωtilde k) (sample k) * Q k *
            (weichselbergerChannel (FR k) (UT k) (Ωtilde k) (sample k))ᴴ).trace.re
          = ((G * Qtilde * Gᴴ) * ((FR k)ᴴ * FR k)).trace.re := hcyc1
        _ ≤ cF ^ 2 * (G * Qtilde * Gᴴ).trace.re := hstep1
        _ = cF ^ 2 * ((Gᴴ * G) * Qtilde).trace.re := by rw [hcyc2]
        _ ≤ cF ^ 2 * (cQ * (Gᴴ * G).trace.re) := mul_le_mul_of_nonneg_left hstep2 (sq_nonneg _)
        _ = cF ^ 2 * cQ * ∑ i : Fin N, ∑ m : Fin (n k),
              (Ωtilde k i m) ^ 2 * ‖sample k i m‖ ^ 2 := by rw [hGG_tr]; ring
    calc Matrix.posLogDet M_rx ≤ M_rx.trace.re := hlog
      _ = σsq⁻¹ * ∑ k : Fin K,
            (weichselbergerChannel (FR k) (UT k) (Ωtilde k) (sample k) * Q k *
              (weichselbergerChannel (FR k) (UT k) (Ωtilde k) (sample k))ᴴ).trace.re := htr_M
      _ ≤ σsq⁻¹ * ∑ k : Fin K, cF ^ 2 * cQ * ∑ i : Fin N, ∑ m : Fin (n k),
            (Ωtilde k i m) ^ 2 * ‖sample k i m‖ ^ 2 :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ hterm k) (inv_nonneg.2 hσ.le)
      _ = maj sample := by dsimp only [maj]; rw [← Finset.mul_sum]; ring
  have hint_le : ergodicJointSumRate FR UT Ωtilde σsq Q ≤
      σsq⁻¹ * cF ^ 2 * cQ * ∑ k : Fin K, ∑ i : Fin N, ∑ m : Fin (n k), (Ωtilde k i m) ^ 2 := by
    rw [ergodicJointSumRate_def]
    refine (integral_mono h_integrable hmaj_int hpt).trans_eq ?_
    dsimp only [maj]
    rw [integral_const_mul, integral_finsetSum Finset.univ fun k _ ↦
      integrable_finsetSum Finset.univ fun i _ ↦
        integrable_finsetSum Finset.univ fun m _ ↦
          (integral_weichselberger_entry_norm_sq k i m).1.const_mul _]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [integral_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun m _ ↦
        (integral_weichselberger_entry_norm_sq k i m).1.const_mul _]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum Finset.univ fun m _ ↦
      (integral_weichselberger_entry_norm_sq k i m).1.const_mul _]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [integral_const_mul, (integral_weichselberger_entry_norm_sq k i m).2, mul_one]
  have hω_sum (k : Fin K) :
      ∑ i : Fin N, ∑ m : Fin (n k), (Ωtilde k i m) ^ 2 ≤ cDim * cΩ * (N : ℝ) := by
    have hpt_le (i : Fin N) (m : Fin (n k)) : (Ωtilde k i m) ^ 2 ≤ cΩ / (N : ℝ) := by
      have h1 := hΩ_le k i m
      exact (le_div_iff₀' hN_cast_pos).2 h1
    have hsum1 : ∑ i : Fin N, ∑ m : Fin (n k), (Ωtilde k i m) ^ 2 ≤
        ∑ _i : Fin N, ∑ _m : Fin (n k), (cΩ / (N : ℝ)) :=
      Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun m _ ↦ hpt_le i m
    have hcard : (∑ _i : Fin N, ∑ _m : Fin (n k), (cΩ / (N : ℝ))) =
        (n k : ℝ) * cΩ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hN_cast_pos.ne']
    calc ∑ i : Fin N, ∑ m : Fin (n k), (Ωtilde k i m) ^ 2 ≤ (n k : ℝ) * cΩ := hsum1.trans_eq hcard
      _ ≤ (cDim * (N : ℝ)) * cΩ := mul_le_mul_of_nonneg_right (hn_le k) hcΩ
      _ = cDim * cΩ * (N : ℝ) := by ring
  have hsum_all :
      (∑ k : Fin K, ∑ i : Fin N, ∑ m : Fin (n k), (Ωtilde k i m) ^ 2) ≤
        (K : ℝ) * (cDim * cΩ * (N : ℝ)) := by
    calc (∑ k : Fin K, ∑ i : Fin N, ∑ m : Fin (n k), (Ωtilde k i m) ^ 2)
        ≤ ∑ _k : Fin K, (cDim * cΩ * (N : ℝ)) := Finset.sum_le_sum fun k _ ↦ hω_sum k
      _ = (K : ℝ) * (cDim * cΩ * (N : ℝ)) := by simp [nsmul_eq_mul]
  calc (N : ℝ)⁻¹ * ergodicJointSumRate FR UT Ωtilde σsq Q
      ≤ (N : ℝ)⁻¹ * (σsq⁻¹ * cF ^ 2 * cQ *
          ∑ k : Fin K, ∑ i : Fin N, ∑ m : Fin (n k), (Ωtilde k i m) ^ 2) :=
        mul_le_mul_of_nonneg_left hint_le (inv_nonneg.2 hN_cast_pos.le)
    _ ≤ (N : ℝ)⁻¹ * (σsq⁻¹ * cF ^ 2 * cQ * ((K : ℝ) * (cDim * cΩ * (N : ℝ)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum_all (by positivity))
          (inv_nonneg.2 hN_cast_pos.le)
    _ = σsq⁻¹ * (K : ℝ) * cDim * cF ^ 2 * cΩ * cQ := by
        field_simp [hN_cast_pos.ne']

/-- **Non-vacuity witness for the Weichselberger asymptotic schedule**: exhibits an explicit
`K = 2` sequence with `L r = N r = n r k = r + 1`, `FR = 1`, `UT = 1`, `Q = 1`, `σsq = 1`, and
`Ωtilde r k i m = (Real.sqrt (r + 1))⁻¹` satisfying every hypothesis of
`weichselberger_cds_ergodic_sum_rate_tendsto` (`cDim = cF = cΩ = cQ = 1`). -/
theorem exists_weichselbergerAsymp_schedule_witness :
    let K : ℕ := 2
    let L : ℕ → ℕ := fun r ↦ r + 1
    let N : ℕ → ℕ := fun r ↦ r + 1
    let n : ℕ → Fin K → ℕ := fun r _ ↦ r + 1
    let FR : ∀ r : ℕ, Fin K → Matrix (Fin (L r)) (Fin (N r)) ℂ := fun _ _ ↦ 1
    let UT : ∀ r : ℕ, ∀ k : Fin K, Matrix (Fin (n r k)) (Fin (n r k)) ℂ := fun _ _ ↦ 1
    let Ωtilde : ∀ r : ℕ, ∀ k : Fin K, Matrix (Fin (N r)) (Fin (n r k)) ℝ :=
      fun r _ ↦ Matrix.of fun _ _ ↦ (Real.sqrt ((r + 1 : ℕ) : ℝ))⁻¹
    let Q : ∀ r : ℕ, ∀ k : Fin K, Matrix (Fin (n r k)) (Fin (n r k)) ℂ := fun _ _ ↦ 1
    let σsq : ℝ := 1
    0 < σsq ∧ (∀ r, 1 ≤ N r) ∧
      Filter.Tendsto (fun r ↦ (N r : ℝ)) Filter.atTop Filter.atTop ∧
      (∀ r, (L r : ℝ) ≤ 1 * (N r : ℝ)) ∧ (∀ r k, (n r k : ℝ) ≤ 1 * (N r : ℝ)) ∧
      (∀ r k, UT r k ∈ Matrix.unitaryGroup (Fin (n r k)) ℂ) ∧
      (∀ r k, (((1 ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin (N r)) (Fin (N r)) ℂ) -
        (FR r k)ᴴ * FR r k).PosSemidef) ∧
      (∀ r k i m, 0 ≤ Ωtilde r k i m) ∧
      (∀ r k i m, (N r : ℝ) * (Ωtilde r k i m) ^ 2 ≤ 1) ∧
      (∀ r k, (Q r k).PosSemidef) ∧
      (∀ r k, ((1 : ℂ) • (1 : Matrix (Fin (n r k)) (Fin (n r k)) ℂ) - Q r k).PosSemidef) := by
  dsimp only
  refine ⟨zero_lt_one, fun r ↦ Nat.succ_pos r, ?_, fun r ↦ by simp, fun r k ↦ by simp,
    fun r k ↦ Submonoid.one_mem _, fun r k ↦ ?_,
    fun r k i m ↦ by simp only [Matrix.of_apply]; exact inv_nonneg.2 (Real.sqrt_nonneg _),
    fun r k i m ↦ ?_, fun r k ↦ Matrix.PosSemidef.one, fun r k ↦ ?_⟩
  · exact tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  · simp [Matrix.PosSemidef.zero]
  · have hpos : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) := Nat.cast_pos.2 (Nat.succ_pos r)
    simp only [Matrix.of_apply]
    rw [inv_pow, Real.sq_sqrt hpos.le, mul_inv_cancel₀ hpos.ne']
  · simp [Matrix.PosSemidef.zero]

/-- **Sharpness counterexample (`O(1/N)` variance normalization is necessary)**: without the bound
`(N r : ℝ) * (Ωtilde r k i m) ^ 2 ≤ cΩ`, setting `K = 1`, `L r = N r = n r 0 = r + 1`,
`FR = 1`, `UT = 1`, `Q = 1`, `σsq = 1`, and `Ωtilde r 0 i j = √((r + 2)(r + 3))` on the diagonal
forces `(N r : ℝ)⁻¹ * cdsJointDE ... = 2 * Real.log (r + 3) - (r + 2) / (r + 3) → +∞`. -/
theorem exists_weichselbergerAsymp_unbounded_divergence :
    let K : ℕ := 1
    let L : ℕ → ℕ := fun r ↦ r + 1
    let N : ℕ → ℕ := fun r ↦ r + 1
    let n : ℕ → Fin K → ℕ := fun r _ ↦ r + 1
    let FR : ∀ r : ℕ, Fin K → Matrix (Fin (L r)) (Fin (N r)) ℂ := fun _ _ ↦ 1
    let UT : ∀ r : ℕ, ∀ k : Fin K, Matrix (Fin (n r k)) (Fin (n r k)) ℂ := fun _ _ ↦ 1
    let Ωtilde : ∀ r : ℕ, ∀ k : Fin K, Matrix (Fin (N r)) (Fin (n r k)) ℝ :=
      fun r _ ↦ Matrix.of fun i j ↦
        if i = j then Real.sqrt (((r + 2 : ℕ) : ℝ) * ((r + 3 : ℕ) : ℝ)) else 0
    let Q : ∀ r : ℕ, ∀ k : Fin K, Matrix (Fin (n r k)) (Fin (n r k)) ℂ := fun _ _ ↦ 1
    Filter.Tendsto
      (fun r ↦ (N r : ℝ)⁻¹ *
        cdsJointDE (FR r) (UT r) (fun k ↦ Matrix.of fun i m ↦ (Ωtilde r k i m) ^ 2) 1 (Q r))
      Filter.atTop Filter.atTop := by
  dsimp only
  have hval (r : ℕ) :
      ((r + 1 : ℕ) : ℝ)⁻¹ *
          cdsJointDE (fun _ : Fin 1 ↦ (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ))
            (fun _ ↦ 1) (fun _ ↦ Matrix.of fun i m : Fin (r + 1) ↦
              ((Matrix.of fun i' j' : Fin (r + 1) ↦
                if i' = j' then Real.sqrt (((r + 2 : ℕ) : ℝ) * ((r + 3 : ℕ) : ℝ)) else 0) i m) ^ 2)
            1 (fun _ ↦ 1) =
        2 * Real.log ((r : ℝ) + 3) - ((r : ℝ) + 2) / ((r : ℝ) + 3) := by
    let kR : ℝ := ((r + 2 : ℕ) : ℝ)
    let cR : ℝ := kR * (kR + 1)
    have hkR_pos : 0 < kR := by positivity
    let F1 : Fin 1 → Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ := fun _ ↦ 1
    let UT1 : ∀ _ : Fin 1, Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ := fun _ ↦ 1
    let Ω1 : ∀ _ : Fin 1, Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ :=
      fun _ ↦ Matrix.of fun i m ↦ if i = m then cR else 0
    let p1 : ∀ _ : Fin 1, Fin (r + 1) → ℝ := fun _ _ ↦ 1
    let Q1 : ∀ _ : Fin 1, Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ := fun _ ↦ 1
    have hΩ_eq : (fun (_ : Fin 1) ↦ Matrix.of fun i m : Fin (r + 1) ↦
        ((Matrix.of fun i' j' : Fin (r + 1) ↦
          if i' = j' then Real.sqrt (((r + 2 : ℕ) : ℝ) * ((r + 3 : ℕ) : ℝ)) else 0) i m) ^ 2) =
        Ω1 := by
      ext _ i m
      simp only [Ω1, Matrix.of_apply]
      by_cases him : i = m
      · subst him
        have hmul_eq : (((r + 2 : ℕ) : ℝ) * ((r + 3 : ℕ) : ℝ)) = cR := by
          dsimp only [cR, kR]; push_cast; ring
        simp only [ite_true, hmul_eq, Real.sq_sqrt (by positivity : 0 ≤ cR)]
      · simp [him]
    rw [hΩ_eq]
    have hΩ_nn : ∀ k i m, 0 ≤ Ω1 k i m := fun _ i m ↦ by
      by_cases him : i = m
      · simp only [Ω1, Matrix.of_apply, him, ite_true]; positivity
      · simp only [Ω1, Matrix.of_apply, him, ite_false, le_refl]
    have hp_nn : ∀ k m, 0 ≤ p1 k m := fun _ _ ↦ zero_le_one
    have hQ_eq : Q1 = fun k ↦ UT1 k * Matrix.diagonal (fun m ↦ (p1 k m : ℂ)) * (UT1 k)ᴴ := by
      ext k i j; fin_cases k; simp [Q1, UT1, p1]
    change ((r + 1 : ℕ) : ℝ)⁻¹ * cdsJointDE F1 UT1 Ω1 1 Q1 = _
    rw [hQ_eq, cdsJointDE_eq_diag F1 (fun _ ↦ Submonoid.one_mem _) hΩ_nn zero_lt_one hp_nn]
    let x : ℝ := (kR + 1)⁻¹
    have hcx : cR * x = kR := by dsimp only [cR, x]; field_simp [show kR + 1 ≠ 0 by positivity]
    have hsum_col (m : Fin (r + 1)) : (∑ j : Fin (r + 1), Ω1 0 j m * x) = kR := by
      have h1 : ∀ j, Ω1 0 j m * x = if j = m then cR * x else 0 := fun j ↦ by
        by_cases hjm : j = m <;> simp [Ω1, hjm]
      simp_rw [h1, Finset.sum_ite_eq', Finset.mem_univ, ite_true, hcx]
    have hsum_row (a : Fin (r + 1)) : (∑ m : Fin (r + 1), Ω1 0 a m * x) = kR := by
      have h1 : ∀ m, Ω1 0 a m * x = if m = a then cR * x else 0 := fun m ↦ by
        by_cases hma : m = a
        · subst hma; simp [Ω1]
        · simp [Ω1, hma, Ne.symm hma]
      simp_rw [h1, Finset.sum_ite_eq', Finset.mem_univ, ite_true, hcx]
    have hψ_const : ∀ m : Fin (r + 1), cdsDiagPsi p1 Ω1 (fun _ _ ↦ x) 0 m = x := fun m ↦ by
      rw [cdsDiagPsi_def, cdsGain_def, hsum_col m]
      simp [p1, x, add_comm 1 kR]
    have hR : cdsRMat F1 Ω1 1 (cdsDiagPsi p1 Ω1 (fun _ _ ↦ x)) = (kR : ℂ) • 1 := by
      rw [cdsRMat_def, Fin.sum_univ_one, rank1Cov_def]
      have hdiag : (Matrix.diagonal fun i : Fin (r + 1) ↦
          ∑ m : Fin (r + 1), ((Ω1 0 i m : ℝ) : ℂ) *
            ((cdsDiagPsi p1 Ω1 (fun _ _ ↦ x) 0 m : ℝ) : ℂ)) = (kR : ℂ) • 1 := by
        ext a b; by_cases hab : a = b
        · subst hab
          have hsm : ∑ m : Fin (r + 1), Ω1 0 a m * cdsDiagPsi p1 Ω1 (fun _ _ ↦ x) 0 m = kR := by
            simp_rw [hψ_const]; exact hsum_row a
          simp only [Matrix.diagonal_apply_eq, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
            mul_one, ← Complex.ofReal_mul, ← Complex.ofReal_sum, hsm]
        · simp [hab]
      simpa [F1] using hdiag
    have hPinv : (cdsPsiMat F1 Ω1 1 (cdsDiagPsi p1 Ω1 (fun _ _ ↦ x)))⁻¹ =
        ((x : ℝ) : ℂ) • (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ) := by
      rw [cdsPsiMat_def, hR]; refine Matrix.inv_eq_right_inv ?_
      have h1k : (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ) + (kR : ℂ) • 1 =
          ((1 + kR : ℝ) : ℂ) • 1 := by
        ext a b; by_cases hab : a = b <;> simp [hab]
      rw [h1k, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
        ← Complex.ofReal_mul]
      have hx1 : (1 + kR) * x = 1 := by
        dsimp only [x]; rw [add_comm 1 kR, mul_inv_cancel₀ (by positivity)]
      rw [hx1, Complex.ofReal_one, one_smul]
    have hfp : cdsDiagFixedPoint F1 Ω1 1 p1 = fun _ _ ↦ x := by
      have hcand : (∀ (k : Fin 1) (i : Fin (r + 1)), 0 ≤ x) ∧
          ∀ (k : Fin 1) (i : Fin (r + 1)), x = (1 : ℝ)⁻¹ * (star ((F1 k).col i) ⬝ᵥ
            ((cdsPsiMat F1 Ω1 1 (cdsDiagPsi p1 Ω1 (fun _ _ ↦ x)))⁻¹ *ᵥ (F1 k).col i)).re := by
        refine ⟨fun _ _ ↦ by positivity, fun k i ↦ ?_⟩
        fin_cases k
        rw [hPinv, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul,
          Complex.re_ofReal_mul]
        have hcol : star ((F1 0).col i) ⬝ᵥ (F1 0).col i = 1 := by
          simp only [dotProduct, Pi.star_apply, Matrix.col_apply, F1]
          rw [Finset.sum_eq_single i]
          · simp
          · intro j _ hji; simp [hji]
          · simp
        rw [hcol, Complex.one_re, mul_one, inv_one, one_mul]
      exact (existsUnique_cdsDiagFixedPoint F1 hΩ_nn zero_lt_one hp_nn).unique
        ⟨cdsDiagFixedPoint_nonneg F1 hΩ_nn zero_lt_one hp_nn,
          cdsDiagFixedPoint_eq F1 hΩ_nn zero_lt_one hp_nn⟩ hcand
    have hψ_fp : cdsDiagPsiFixedPoint F1 Ω1 1 p1 = fun _ _ ↦ x := by
      ext k m
      have hk : k = 0 := Subsingleton.elim k 0
      subst hk
      rw [cdsDiagPsiFixedPoint_def, hfp, hψ_const m]
    have hR_fp : cdsRMat F1 Ω1 1 (cdsDiagPsiFixedPoint F1 Ω1 1 p1) =
        Matrix.diagonal fun _ : Fin (r + 1) ↦ (kR : ℂ) := by
      rw [cdsRMat_def, Fin.sum_univ_one, hψ_fp, rank1Cov_def]
      have hdiag : (Matrix.diagonal fun a : Fin (r + 1) ↦
          ∑ m : Fin (r + 1), ((Ω1 0 a m : ℝ) : ℂ) * ((x : ℝ) : ℂ)) =
          Matrix.diagonal fun _ : Fin (r + 1) ↦ (kR : ℂ) := by
        congr 1; funext a
        simp_rw [← Complex.ofReal_mul, ← Complex.ofReal_sum, hsum_row a]
      simpa [F1] using hdiag
    rw [cdsJointDiagDE_def, hR_fp, Matrix.posLogDet_diagonal (fun _ ↦ hkR_pos.le), hfp, hψ_fp]
    have hgain (m : Fin (r + 1)) : cdsGain Ω1 (fun _ _ ↦ x) 0 m = kR := by
      rw [cdsGain_def]; exact hsum_col m
    have hbilin : (∑ k : Fin 1, ∑ i : Fin (r + 1), ∑ m : Fin (r + 1), x * Ω1 k i m * x) =
        ((r + 1 : ℕ) : ℝ) * (kR / (kR + 1)) := by
      rw [Fin.sum_univ_one]
      have hrow (i : Fin (r + 1)) : (∑ m : Fin (r + 1), x * Ω1 0 i m * x) = kR / (kR + 1) := by
        have hmul : (∑ m : Fin (r + 1), x * Ω1 0 i m * x) =
          x * ∑ m : Fin (r + 1), Ω1 0 i m * x := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ by ring
        rw [hmul, hsum_row i]; dsimp only [x]; ring
      simp [hrow, nsmul_eq_mul]
    simp only [Fin.sum_univ_one, hgain, p1, mul_one, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, hbilin]
    have hN0 : ((r + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hkR_cast : kR = (r : ℝ) + 2 := by dsimp only [kR]; push_cast; ring
    have hlog_eq : 1 + kR = (r : ℝ) + 3 := by rw [hkR_cast]; ring
    rw [hlog_eq, hkR_cast]
    have h2 : (r : ℝ) + 2 + 1 = (r : ℝ) + 3 := by ring
    rw [h2]
    field_simp [hN0]
    ring
  simp_rw [hval]
  have hlow : ∀ᶠ r : ℕ in Filter.atTop,
      2 * Real.log ((r : ℝ) + 3) - 1 ≤
        2 * Real.log ((r : ℝ) + 3) - ((r : ℝ) + 2) / ((r : ℝ) + 3) :=
    Filter.Eventually.of_forall fun r : ℕ ↦ by
      have hdiv : ((r : ℝ) + 2) / ((r : ℝ) + 3) ≤ 1 :=
        (div_le_one (by positivity : (0 : ℝ) < (r : ℝ) + 3)).2 (by linarith)
      linarith
  refine Filter.tendsto_atTop_mono' Filter.atTop hlow ?_
  have hlog_top : Filter.Tendsto (fun r : ℕ ↦ Real.log ((r : ℝ) + 3)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp
      (Filter.tendsto_atTop_add_const_right Filter.atTop 3 tendsto_natCast_atTop_atTop)
  exact (hlog_top.const_mul_atTop (by norm_num : (0 : ℝ) < 2)).atTop_add tendsto_const_nhds

/-! ### 2. Couillet–Debbah–Silverstein / Lu–Gao–Xiao asymptotic convergence -/

/-- **Couillet–Debbah–Silverstein / Lu–Gao–Xiao deterministic equivalent convergence for multi-user
Weichselberger MIMO channels** (R. Couillet, M. Debbah, and J. W. Silverstein, *IEEE Trans. Inf.
Theory* 57(6) (2011), 3493–3514, Theorem 1 & Proposition 2; A.-A. Lu, X. Gao, and C. Xiao,
*IEEE Trans. Inf. Theory* 62(8) (2016), 4604–4629, Theorem 1).

For a fixed user count `K` and fixed noise variance `σsq > 0`, along any sequence of Weichselberger
channels with `N r → ∞`, bounded antenna ratios `L r ≤ cDim * N r` and `n r k ≤ cDim * N r`,
unitary transmit eigenbases `UT r k`, bounded receive spectral norms `(FR r k)ᴴ * FR r k ⪯ cF² • 1`,
`O(1/N)` channel coupling variance profiles `N r * (Ωtilde r k i m)² ≤ cΩ`, and bounded PSD
transmit covariances `0 ⪯ Q r k ⪯ cQ • 1`, the normalized ergodic joint sum-rate discrepancy
`(N r)⁻¹ * (ergodicJointSumRate - cdsJointDE)` converges to `0` as `r → ∞`. -/
theorem weichselberger_cds_ergodic_sum_rate_tendsto
    {K : ℕ} {L N : ℕ → ℕ} {n : ℕ → Fin K → ℕ}
    (FR : ∀ r : ℕ, Fin K → Matrix (Fin (L r)) (Fin (N r)) ℂ)
    (UT : ∀ r : ℕ, ∀ k : Fin K, Matrix (Fin (n r k)) (Fin (n r k)) ℂ)
    (Ωtilde : ∀ r : ℕ, ∀ k : Fin K, Matrix (Fin (N r)) (Fin (n r k)) ℝ)
    (Q : ∀ r : ℕ, ∀ k : Fin K, Matrix (Fin (n r k)) (Fin (n r k)) ℂ)
    {σsq : ℝ} (hσ : 0 < σsq)
    (hN_pos : ∀ r, 1 ≤ N r)
    (hN_top : Filter.Tendsto (fun r ↦ (N r : ℝ)) Filter.atTop Filter.atTop)
    {cDim : ℝ} (hcDim : 0 ≤ cDim)
    (_hL_le : ∀ r, (L r : ℝ) ≤ cDim * (N r : ℝ))
    (hn_le : ∀ r k, (n r k : ℝ) ≤ cDim * (N r : ℝ))
    (hUT : ∀ r k, UT r k ∈ Matrix.unitaryGroup (Fin (n r k)) ℂ)
    {cF : ℝ} (hcF : 0 ≤ cF)
    (hFR_le : ∀ r k, (((cF ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin (N r)) (Fin (N r)) ℂ) -
      (FR r k)ᴴ * FR r k).PosSemidef)
    {cΩ : ℝ} (hcΩ : 0 ≤ cΩ)
    (_hΩ_nonneg : ∀ r k i m, 0 ≤ Ωtilde r k i m)
    (hΩ_le : ∀ r k i m, (N r : ℝ) * (Ωtilde r k i m) ^ 2 ≤ cΩ)
    {cQ : ℝ} (hcQ : 0 ≤ cQ)
    (hQ_psd : ∀ r k, (Q r k).PosSemidef)
    (hQ_le : ∀ r k, ((cQ : ℂ) • (1 : Matrix (Fin (n r k)) (Fin (n r k)) ℂ) - Q r k).PosSemidef) :
    Filter.Tendsto
      (fun r ↦ (N r : ℝ)⁻¹ *
        (ergodicJointSumRate (FR r) (UT r) (Ωtilde r) σsq (Q r) -
          cdsJointDE (FR r) (UT r)
            (fun k ↦ Matrix.of fun i m ↦ (Ωtilde r k i m) ^ 2) σsq (Q r)))
      Filter.atTop (nhds 0) := by
  let M_R : ℝ := σsq⁻¹ * (K : ℝ) * cDim * cΩ * cQ * cF ^ 2
  let M_A : ℝ := cQ * cΩ * σsq⁻¹ * cF ^ 2
  let C₁ : ℝ := (1 + M_R) * σsq⁻¹ * (K : ℝ) * cF ^ 2 * cDim * cΩ *
    Real.sqrt (2 * (K : ℝ) * σsq⁻¹ * cΩ * cF ^ 2 * cQ ^ 3)
  let C₂ : ℝ := (1 + M_A) * cQ * cΩ *
    Real.sqrt (2 * (K : ℝ) * σsq⁻¹ ^ 3 * cΩ * cF ^ 6 * cQ)
  let C_tot : ℝ := (K : ℝ) * cDim * cΩ * (2 * (K : ℝ) * σsq⁻¹ ^ 2 * cΩ * cF ^ 4 * cQ ^ 2 +
    σsq⁻¹ * cF ^ 2 * cQ * (16 * (1 + M_A) * (C₁ + C₂) + 2 * C₂))
  have hMA_nn : 0 ≤ M_A := by dsimp only [M_A]; positivity
  have hsqN_top : Filter.Tendsto (fun r ↦ Real.sqrt (N r : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_sqrt_atTop.comp hN_top
  have hdiv_zero (c : ℝ) :
      Filter.Tendsto (fun r ↦ c / Real.sqrt (N r : ℝ)) Filter.atTop (nhds 0) := by
    simpa only [div_eq_mul_inv, mul_zero, Function.comp_apply] using
      (tendsto_inv_atTop_zero.comp hsqN_top).const_mul c
  have hthresh_ev : ∀ᶠ r in Filter.atTop,
      4 * (C₁ + C₂) / Real.sqrt (N r : ℝ) ≤ min (1 / 2) ((2 * (1 + M_A))⁻¹) := by
    have hpos : 0 < min (1 / 2) ((2 * (1 + M_A))⁻¹) :=
      lt_min (by norm_num) (inv_pos.2 (by linarith))
    exact ((hdiv_zero (4 * (C₁ + C₂))).eventually (Iio_mem_nhds hpos)).mono fun r hr ↦ hr.le
  refine squeeze_zero_norm' (a := fun r ↦ C_tot / Real.sqrt (N r : ℝ)) ?_ (hdiv_zero C_tot)
  filter_upwards [hthresh_ev] with r hr
  let Ω : ∀ k : Fin K, Matrix (Fin (N r)) (Fin (n r k)) ℝ :=
    fun k ↦ Matrix.of fun i m ↦ (Ωtilde r k i m) ^ 2
  have hΩ_nn : ∀ k i m, 0 ≤ Ω k i m := fun _ _ _ ↦ sq_nonneg _
  let Q' : ∀ k : Fin K, Matrix (Fin (n r k)) (Fin (n r k)) ℂ :=
    fun k ↦ (UT r k)ᴴ * Q r k * UT r k
  have hQ'_psd : ∀ k, (Q' k).PosSemidef := fun k ↦
    (hQ_psd r k).conjTranspose_mul_mul_same (UT r k)
  have hQ'_le : ∀ k, ((cQ : ℂ) • (1 : Matrix (Fin (n r k)) (Fin (n r k)) ℂ) -
      Q' k).PosSemidef := fun k ↦ by
    have hUU : (UT r k)ᴴ * UT r k = 1 := by
      simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.1 (hUT r k)
    have hconj := (hQ_le r k).conjTranspose_mul_mul_same (UT r k)
    have hdiff : (UT r k)ᴴ * ((cQ : ℂ) • 1 - Q r k) * UT r k = (cQ : ℂ) • 1 - Q' k := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hUU]
    rwa [hdiff] at hconj
  let f : ℝ → ℝ := fun t ↦ (N r : ℝ)⁻¹ *
    (ergodicJointSumRate (FR r) (fun _ ↦ 1) (Ωtilde r) σsq (fun k ↦ (t : ℂ) • Q' k) -
      cdsJointDE (FR r) (fun _ ↦ 1) Ω σsq (fun k ↦ (t : ℂ) • Q' k))
  let f' : ℝ → ℝ := fun s ↦ (N r : ℝ)⁻¹ *
    (s⁻¹ * (∫ H, ((1 : Matrix (Fin (L r)) (Fin (L r)) ℂ) -
        weichselbergerRes (FR r) (Ωtilde r) σsq (fun k ↦ (s : ℂ) • Q' k) H).trace.re
          ∂weichselbergerMeasure K (N r) (n r)) -
      s⁻¹ * ∑ k : Fin K, ∑ i : Fin (N r), ∑ m : Fin (n r k), Ω k i m *
        cdsGammaFixedPoint (FR r) (fun _ ↦ 1) Ω σsq (fun k' ↦ (s : ℂ) • Q' k') k i *
        cdsPsiFixedPoint (FR r) (fun _ ↦ 1) Ω σsq (fun k' ↦ (s : ℂ) • Q' k') k m)
  have hf_zero : f 0 = 0 := by
    dsimp only [f]
    rw [show (fun k ↦ ((0 : ℝ) : ℂ) • Q' k) = 0 by funext k; simp,
      ergodicJointSumRate_zero_cov, cdsJointDE_zero_cov, sub_self, mul_zero]
  have hf_one : f 1 = (N r : ℝ)⁻¹ *
      (ergodicJointSumRate (FR r) (UT r) (Ωtilde r) σsq (Q r) -
        cdsJointDE (FR r) (UT r) Ω σsq (Q r)) := by
    dsimp only [f]
    rw [show (fun k ↦ ((1 : ℝ) : ℂ) • Q' k) = Q' by funext k; simp,
      ergodicJointSumRate_eq_unitary_conj (FR r) (UT r) (Ωtilde r) σsq (Q r),
      cdsJointDE_eq_unitary_conj (FR r) (hUT r) hΩ_nn hσ (hQ_psd r)]
  have hf_cont : ContinuousOn f (Set.Icc 0 1) :=
    ((continuousOn_ergodicJointSumRate_smul (FR r) (Ωtilde r) hσ hQ'_psd).sub
      ((continuousOn_cdsJointDE_smul (FR r) (fun _ ↦ 1) hΩ_nn hσ hQ'_psd).mono
        Set.Icc_subset_Ici_self)).const_mul _
  have hf_deriv : ∀ s ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt f (f' s) s := fun s hs ↦ by
    have hd1 := hasDerivAt_ergodicJointSumRate_smul (FR r) (Ωtilde r) hσ hQ'_psd hs.1
    have hd2 := hasDerivAt_cdsJointDE_smul (FR r) (fun _ ↦ 1) hΩ_nn hσ hQ'_psd hs.1
    simpa only [f, f', weichselbergerRes_def, weichselbergerGram_def, weichselbergerChannel_def,
      weichselbergerHadamard_def, Matrix.conjTranspose_one, Matrix.mul_one,
      Matrix.conjTranspose_mul, Matrix.mul_assoc, Pi.sub_apply] using
      (hd1.sub hd2).const_mul (N r : ℝ)⁻¹
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f f' zero_lt_one hf_cont hf_deriv
  rw [hf_zero, sub_zero, sub_zero, div_one, hf_one] at hslope
  rw [Real.norm_eq_abs, ← hslope]
  exact abs_weichselberger_deriv_discrepancy_le (FR r) (Ωtilde r) Q' hσ (hN_pos r) hcDim
    (hn_le r) hcF (hFR_le r) hcΩ (hΩ_le r) hcQ hQ'_psd hQ'_le hc.1 hc.2.le hr

/-! ### 3. Corollaries: diagonalized power allocations and independent decoding -/

/-- **Diagonalized joint-decoding CDS convergence**: when each transmit covariance diagonalizes as
`Q r k = UT r k * diagonal (p r k) * (UT r k)ᴴ` with `0 ≤ p r k m ≤ cP`, the normalized joint
ergodic sum-rate discrepancy against `cdsJointDiagDE` converges to `0`. -/
theorem weichselberger_cds_joint_diag_sum_rate_tendsto
    {K : ℕ} {L N : ℕ → ℕ} {n : ℕ → Fin K → ℕ}
    (FR : ∀ r : ℕ, Fin K → Matrix (Fin (L r)) (Fin (N r)) ℂ)
    (UT : ∀ r : ℕ, ∀ k : Fin K, Matrix (Fin (n r k)) (Fin (n r k)) ℂ)
    (Ωtilde : ∀ r : ℕ, ∀ k : Fin K, Matrix (Fin (N r)) (Fin (n r k)) ℝ)
    (p : ∀ r : ℕ, ∀ k : Fin K, Fin (n r k) → ℝ)
    {σsq : ℝ} (hσ : 0 < σsq)
    (hN_pos : ∀ r, 1 ≤ N r)
    (hN_top : Filter.Tendsto (fun r ↦ (N r : ℝ)) Filter.atTop Filter.atTop)
    {cDim : ℝ} (hcDim : 0 ≤ cDim)
    (hL_le : ∀ r, (L r : ℝ) ≤ cDim * (N r : ℝ))
    (hn_le : ∀ r k, (n r k : ℝ) ≤ cDim * (N r : ℝ))
    (hUT : ∀ r k, UT r k ∈ Matrix.unitaryGroup (Fin (n r k)) ℂ)
    {cF : ℝ} (hcF : 0 ≤ cF)
    (hFR_le : ∀ r k, (((cF ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin (N r)) (Fin (N r)) ℂ) -
      (FR r k)ᴴ * FR r k).PosSemidef)
    {cΩ : ℝ} (hcΩ : 0 ≤ cΩ)
    (hΩ_nonneg : ∀ r k i m, 0 ≤ Ωtilde r k i m)
    (hΩ_le : ∀ r k i m, (N r : ℝ) * (Ωtilde r k i m) ^ 2 ≤ cΩ)
    {cP : ℝ} (hcP : 0 ≤ cP)
    (hp_nonneg : ∀ r k m, 0 ≤ p r k m)
    (hp_le : ∀ r k m, p r k m ≤ cP) :
    let Q : ∀ r : ℕ, ∀ k : Fin K, Matrix (Fin (n r k)) (Fin (n r k)) ℂ :=
      fun r k ↦ UT r k * Matrix.diagonal (fun m ↦ (p r k m : ℂ)) * (UT r k)ᴴ
    Filter.Tendsto
      (fun r ↦ (N r : ℝ)⁻¹ *
        (ergodicJointSumRate (FR r) (UT r) (Ωtilde r) σsq (Q r) -
          cdsJointDiagDE (FR r) (fun k ↦ Matrix.of fun i m ↦ (Ωtilde r k i m) ^ 2)
            σsq (p r)))
      Filter.atTop (nhds 0) := by
  intro Q
  have hQ_psd : ∀ r k, (Q r k).PosSemidef := fun r k ↦
    (Matrix.posSemidef_diagonal_iff.2 fun m ↦
      RCLike.ofReal_nonneg.2 (hp_nonneg r k m)).mul_mul_conjTranspose_same (UT r k)
  have hQ_le : ∀ r k, ((cP : ℂ) • (1 : Matrix (Fin (n r k)) (Fin (n r k)) ℂ) - Q r k).PosSemidef :=
    fun r k ↦ by
      have hUU : UT r k * (UT r k)ᴴ = 1 := by
        simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.1 (hUT r k)
      have hdiag : (Matrix.diagonal fun m : Fin (n r k) ↦ ((cP - p r k m : ℝ) : ℂ)).PosSemidef :=
        Matrix.posSemidef_diagonal_iff.2 fun m ↦ RCLike.ofReal_nonneg.2 (sub_nonneg.2 (hp_le r k m))
      have hsub : (cP : ℂ) • (1 : Matrix (Fin (n r k)) (Fin (n r k)) ℂ) - Q r k =
          UT r k * (Matrix.diagonal fun m ↦ ((cP - p r k m : ℝ) : ℂ)) * (UT r k)ᴴ := by
        have hdiag_sub :
            (cP : ℂ) • (1 : Matrix (Fin (n r k)) (Fin (n r k)) ℂ) -
              Matrix.diagonal (fun m ↦ (p r k m : ℂ)) =
              Matrix.diagonal fun m ↦ ((cP - p r k m : ℝ) : ℂ) := by
          ext i j; by_cases hij : i = j <;> simp [hij]
        rw [← hdiag_sub, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
          Matrix.mul_one, hUU]
      rw [hsub]; exact hdiag.mul_mul_conjTranspose_same (UT r k)
  have hlim := weichselberger_cds_ergodic_sum_rate_tendsto FR UT Ωtilde Q hσ hN_pos hN_top
    hcDim hL_le hn_le hUT hcF hFR_le hcΩ hΩ_nonneg hΩ_le hcP hQ_psd hQ_le
  refine hlim.congr fun r ↦ ?_
  have hΩ_nn : ∀ k i m, 0 ≤ (Matrix.of fun i m ↦ (Ωtilde r k i m) ^ 2) i m :=
    fun _ _ _ ↦ sq_nonneg _
  rw [cdsJointDE_eq_diag (FR r) (hUT r) hΩ_nn hσ (hp_nonneg r)]

/-- **Independent-decoding CDS convergence**: under the regular Weichselberger asymptotic
schedule, the normalized independent-decoding ergodic sum-rate discrepancy
`(N r)⁻¹ * (ergodicIndepSumRate - cdsIndepSumDE)` converges to `0` as `r → ∞`. -/
theorem weichselberger_cds_indep_sum_rate_tendsto
    {K : ℕ} {L N : ℕ → ℕ} {n : ℕ → Fin K → ℕ}
    (FR : ∀ r : ℕ, Fin K → Matrix (Fin (L r)) (Fin (N r)) ℂ)
    (UT : ∀ r : ℕ, ∀ k : Fin K, Matrix (Fin (n r k)) (Fin (n r k)) ℂ)
    (Ωtilde : ∀ r : ℕ, ∀ k : Fin K, Matrix (Fin (N r)) (Fin (n r k)) ℝ)
    (Q : ∀ r : ℕ, ∀ k : Fin K, Matrix (Fin (n r k)) (Fin (n r k)) ℂ)
    {σsq : ℝ} (hσ : 0 < σsq)
    (hN_pos : ∀ r, 1 ≤ N r)
    (hN_top : Filter.Tendsto (fun r ↦ (N r : ℝ)) Filter.atTop Filter.atTop)
    {cDim : ℝ} (hcDim : 0 ≤ cDim)
    (hL_le : ∀ r, (L r : ℝ) ≤ cDim * (N r : ℝ))
    (hn_le : ∀ r k, (n r k : ℝ) ≤ cDim * (N r : ℝ))
    (hUT : ∀ r k, UT r k ∈ Matrix.unitaryGroup (Fin (n r k)) ℂ)
    {cF : ℝ} (hcF : 0 ≤ cF)
    (hFR_le : ∀ r k, (((cF ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin (N r)) (Fin (N r)) ℂ) -
      (FR r k)ᴴ * FR r k).PosSemidef)
    {cΩ : ℝ} (hcΩ : 0 ≤ cΩ)
    (hΩ_nonneg : ∀ r k i m, 0 ≤ Ωtilde r k i m)
    (hΩ_le : ∀ r k i m, (N r : ℝ) * (Ωtilde r k i m) ^ 2 ≤ cΩ)
    {cQ : ℝ} (hcQ : 0 ≤ cQ)
    (hQ_psd : ∀ r k, (Q r k).PosSemidef)
    (hQ_le : ∀ r k, ((cQ : ℂ) • (1 : Matrix (Fin (n r k)) (Fin (n r k)) ℂ) - Q r k).PosSemidef) :
    Filter.Tendsto
      (fun r ↦ (N r : ℝ)⁻¹ *
        (ergodicIndepSumRate (FR r) (UT r) (Ωtilde r) σsq (Q r) -
          cdsIndepSumDE (FR r) (UT r)
            (fun k ↦ Matrix.of fun i m ↦ (Ωtilde r k i m) ^ 2) σsq (Q r)))
      Filter.atTop (nhds 0) := by
  have hfull := weichselberger_cds_ergodic_sum_rate_tendsto FR UT Ωtilde Q hσ hN_pos hN_top
    hcDim hL_le hn_le hUT hcF hFR_le hcΩ hΩ_nonneg hΩ_le hcQ hQ_psd hQ_le
  have hloo (k : Fin K) :
      Filter.Tendsto
        (fun r ↦ (N r : ℝ)⁻¹ *
          (ergodicJointSumRate (FR r) (UT r) (Ωtilde r) σsq (Function.update (Q r) k 0) -
            cdsJointDE (FR r) (UT r) (fun k' ↦ Matrix.of fun i m ↦ (Ωtilde r k' i m) ^ 2)
              σsq (Function.update (Q r) k 0)))
        Filter.atTop (nhds 0) := by
    refine weichselberger_cds_ergodic_sum_rate_tendsto FR UT Ωtilde
      (fun r ↦ Function.update (Q r) k 0) hσ hN_pos hN_top hcDim hL_le hn_le hUT hcF hFR_le
      hcΩ hΩ_nonneg hΩ_le hcQ (fun r j ↦ ?_) (fun r j ↦ ?_)
    · by_cases hj : j = k
      · subst hj; simpa using Matrix.PosSemidef.zero
      · simpa [hj] using hQ_psd r j
    · by_cases hj : j = k
      · subst hj
        simpa using (Matrix.PosSemidef.one.smul (RCLike.ofReal_nonneg.2 hcQ) :
          ((cQ : ℂ) • (1 : Matrix (Fin (n r j)) (Fin (n r j)) ℂ)).PosSemidef)
      · simpa [hj] using hQ_le r j
  have hterm (k : Fin K) :
      Filter.Tendsto
        (fun r ↦ (N r : ℝ)⁻¹ *
          (ergodicIndepUserRate (FR r) (UT r) (Ωtilde r) σsq (Q r) k -
            cdsIndepUserDE (FR r) (UT r) (fun k' ↦ Matrix.of fun i m ↦ (Ωtilde r k' i m) ^ 2)
              σsq (Q r) k))
        Filter.atTop (nhds 0) := by
    have hsub := hfull.sub (hloo k)
    rw [sub_zero] at hsub
    refine hsub.congr fun r ↦ ?_
    rw [ergodicIndepUserRate_def, cdsIndepUserDE_def]
    ring
  have hsum_fin : ∀ s : Finset (Fin K),
      Filter.Tendsto
        (fun r ↦ ∑ k ∈ s, (N r : ℝ)⁻¹ *
          (ergodicIndepUserRate (FR r) (UT r) (Ωtilde r) σsq (Q r) k -
            cdsIndepUserDE (FR r) (UT r) (fun k' ↦ Matrix.of fun i m ↦ (Ωtilde r k' i m) ^ 2)
              σsq (Q r) k))
        Filter.atTop (nhds 0) := by
    intro s; induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      simpa only [zero_add] using (hterm a).add ih
  refine (hsum_fin Finset.univ).congr fun r ↦ ?_
  rw [ergodicIndepSumRate_def, cdsIndepSumDE_def, ← Finset.sum_sub_distrib, ← Finset.mul_sum]

end InformationTheory
