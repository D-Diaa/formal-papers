/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.InformationTheory.ChannelCapacity.GmiRandomCoding

import PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds
import Mathlib.Probability.Distributions.Gaussian.Real
import TauCeti.InformationTheory.KullbackLeibler.ChainRule

/-!
# Product KL Tensorization, Fano Converse, and Operational GMI Capacity Bounds

This module proves finite-product Kullback–Leibler divergence tensorization `klDiv_pi_pi`,
memoryless channel mutual-information subadditivity `channelMutualInfo_kernelPi_le_sum`, a
non-asymptotic and asymptotic Fano converse over arbitrary measurable output spaces via event data
processing (`binaryKL`), the capacity hierarchy ordering `gmi`, operational metric capacities,
unconstrained operational capacities, and single-letter information capacity
`channelInfoCapacityNats`, together with a positive-rate benchmark example on a continuous-output
binary Gaussian channel.

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main results

* `PaperLib.InformationTheory.klDiv_pi_pi`: finite-product KL tensorization
  $D_{\mathrm{KL}}(\bigotimes_i \mu_i \Vert \bigotimes_i \nu_i) = \sum_i D_{\mathrm{KL}}(\mu_i
  \Vert \nu_i)$.
* `PaperLib.InformationTheory.channelMutualInfo_kernelPi_le_sum`: memoryless channel
  mutual-information subadditivity $I(\mu, W^n) \le \sum_i I(\mu_i, W)$.
* `PaperLib.InformationTheory.one_sub_kernelAvgBlockError_mul_log_le`: non-asymptotic
  measurable-output Fano inequality $(1 - \overline{\varepsilon}(W, C)) \log M \le
  \sum_i I(p_i, W)_{\mathbb{R}} + \log 2$.
* `PaperLib.InformationTheory.le_channelInfoCapacityNats_of_tendsto_kernelAvgBlockError`,
  `PaperLib.InformationTheory.IsKernelAchievableAvgRate.le_channelInfoCapacityNats`,
  `PaperLib.InformationTheory.bddAbove_isKernelAchievableAvgRate`: asymptotic Fano converse.
* `PaperLib.InformationTheory.gmi_le_operationalMetricMaxCapacity`,
  `PaperLib.InformationTheory.operationalMetricMaxCapacity_le_operationalKernelMaxCapacity`,
  `PaperLib.InformationTheory.operationalMetricAvgCapacity_le_operationalKernelAvgCapacity`,
  `PaperLib.InformationTheory.operationalKernelMaxCapacity_le_operationalKernelAvgCapacity`,
  `PaperLib.InformationTheory.operationalKernelAvgCapacity_le_channelInfoCapacityNats`:
  complete operational capacity chain.

## References

* I. Csiszár and J. Körner, *Information Theory: Coding Theorems for Discrete Memoryless Systems*,
  2nd ed., Cambridge University Press, 2011, ISBN 978-0-521-19681-9.
* T. M. Cover and J. A. Thomas, *Elements of Information Theory*, 2nd ed., Wiley-Interscience,
  Hoboken, NJ, 2006, doi:10.1002/047174882x, ISBN 978-0-471-24195-9.
* R. G. Gallager, *Information Theory and Reliable Communication*, John Wiley & Sons, New York,
  1968, ISBN 978-0-471-29048-3.
* N. Merhav, G. Kaplan, A. Lapidoth, and S. Shamai, *On information rates for mismatched decoders*,
  IEEE Trans. Inf. Theory **40** (1994), no. 6, 1953–1967, doi:10.1109/18.340469.
* J. Scarlett, A. Martinez, and A. Guillén i Fàbregas, *Mismatched decoding: Error exponents,
  second-order rates and saddlepoint approximations*, IEEE Trans. Inf. Theory **60** (2014), no. 5,
  2647–2666, doi:10.1109/TIT.2014.2310453.
* Y. Polyanskiy, H. V. Poor, and S. Verdú, *Channel coding rate in the finite blocklength regime*,
  IEEE Trans. Inf. Theory **56** (2010), no. 5, 2307–2359, doi:10.1109/TIT.2010.2043769.

## Tags

Kullback–Leibler divergence, tensorization, Fano inequality, generalized mutual information,
channel capacity, mismatched decoding
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open Filter MeasureTheory ProbabilityTheory Set InformationTheory

namespace PaperLib.InformationTheory

section Converse

private lemma klDiv_pi_pi_aux : ∀ (n : ℕ) {α : Fin n → Type*} [∀ i, MeasurableSpace (α i)]
    (μ ν : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    [∀ i, IsProbabilityMeasure (ν i)],
    klDiv (Measure.pi μ) (Measure.pi ν) = ∑ i : Fin n, klDiv (μ i) (ν i)
  | 0, _, _, μ, ν, _, _ => by
      have heq : Measure.pi μ = Measure.pi ν :=
        Measure.pi_eq fun s _ ↦ by simp
      rw [heq, klDiv_self]
      simp
  | n + 1, α, _, μ, ν, _, _ => by
      let e := MeasurableEquiv.piFinSuccAbove α 0
      have hback_μ : ((Measure.pi μ).map e).map e.symm = Measure.pi μ := by
        rw [Measure.map_map e.symm.measurable e.measurable, e.symm_comp_self, Measure.map_id]
      have hback_ν : ((Measure.pi ν).map e).map e.symm = Measure.pi ν := by
        rw [Measure.map_map e.symm.measurable e.measurable, e.symm_comp_self, Measure.map_id]
      have hmap : klDiv (Measure.pi μ) (Measure.pi ν) =
          klDiv ((Measure.pi μ).map e) ((Measure.pi ν).map e) := by
        refine le_antisymm ?_ (klDiv_map_le _ _ e.measurable)
        calc klDiv (Measure.pi μ) (Measure.pi ν)
            = klDiv (((Measure.pi μ).map e).map e.symm) (((Measure.pi ν).map e).map e.symm) := by
              rw [hback_μ, hback_ν]
          _ ≤ klDiv ((Measure.pi μ).map e) ((Measure.pi ν).map e) :=
              klDiv_map_le _ _ e.symm.measurable
      have hmp_μ := (measurePreserving_piFinSuccAbove μ 0).map_eq
      have hmp_ν := (measurePreserving_piFinSuccAbove ν 0).map_eq
      dsimp only [e] at hmap
      rw [hmap, hmp_μ, hmp_ν, TauCeti.klDiv_prod_prod]
      have ih := klDiv_pi_pi_aux n (fun j ↦ μ (Fin.succAbove 0 j))
        (fun j ↦ ν (Fin.succAbove 0 j))
      have hsum_succ : (∑ i : Fin n, klDiv (μ (Fin.succAbove 0 i)) (ν (Fin.succAbove 0 i))) =
          ∑ i : Fin n, klDiv (μ i.succ) (ν i.succ) := rfl
      rw [ih, hsum_succ]
      exact (Fin.sum_univ_succ (fun i ↦ klDiv (μ i) (ν i))).symm

/-- **Tensorization of Kullback–Leibler divergence on finite products**:
`klDiv (Measure.pi μ) (Measure.pi ν) = ∑ i : Fin n, klDiv (μ i) (ν i)`. -/
theorem klDiv_pi_pi {n : ℕ} {α : Fin n → Type*} [∀ i, MeasurableSpace (α i)]
    (μ ν : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    [∀ i, IsProbabilityMeasure (ν i)] :
    klDiv (Measure.pi μ) (Measure.pi ν) = ∑ i : Fin n, klDiv (μ i) (ν i) :=
  klDiv_pi_pi_aux n μ ν

section Subadditivity

variable {X : Type*} {Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- **Memoryless channel mutual-information subadditivity**: for any input probability measure
`μ` on `Fin n → X`, `channelMutualInfo μ (kernelPi n W) ≤ ∑ i : Fin n, channelMutualInfo
(μ.map (· i)) W`. -/
theorem channelMutualInfo_kernelPi_le_sum [Finite X] (n : ℕ) (μ : Measure (Fin n → X))
    [IsProbabilityMeasure μ] (W : Kernel X Y) [IsMarkovKernel W] :
    channelMutualInfo μ (kernelPi n W) ≤ ∑ i : Fin n, channelMutualInfo (μ.map (· i)) W := by
  let νi : Fin n → Measure Y := fun i ↦ W ∘ₘ (μ.map (· i))
  let ν : Measure (Fin n → Y) := Measure.pi νi
  have hkl : ∀ x : Fin n → X, klDiv (kernelPi n W x) ν = ∑ i : Fin n, klDiv (W (x i)) (νi i) :=
    fun x ↦ by
      rw [kernelPi_apply]
      exact klDiv_pi_pi (fun i ↦ W (x i)) νi
  calc channelMutualInfo μ (kernelPi n W)
      ≤ ∫⁻ x, klDiv (kernelPi n W x) ν ∂μ :=
        channelMutualInfo_le_lintegral_klDiv μ (kernelPi n W) ν
    _ = ∫⁻ x, (∑ i : Fin n, klDiv (W (x i)) (νi i)) ∂μ := lintegral_congr hkl
    _ = ∑ i : Fin n, ∫⁻ x, klDiv (W (x i)) (νi i) ∂μ :=
        lintegral_finsetSum Finset.univ fun i _ ↦
          (Kernel.measurable_klDiv W (Kernel.const X (νi i))).comp (measurable_pi_apply i)
    _ = ∑ i : Fin n, ∫⁻ a, klDiv (W a) (νi i) ∂(μ.map (· i)) :=
        Finset.sum_congr rfl fun i _ ↦ by
          have hmeas : Measurable (fun a : X ↦ klDiv (W a) (νi i)) :=
            Kernel.measurable_klDiv W (Kernel.const X (νi i))
          exact (lintegral_map hmeas (measurable_pi_apply i)).symm
    _ = ∑ i : Fin n, channelMutualInfo (μ.map (· i)) W :=
        Finset.sum_congr rfl fun i _ ↦
          (channelMutualInfo_eq_lintegral_klDiv (μ.map (· i)) W).symm

end Subadditivity

section FanoAndCapacities

section BlockErrorBounds

private lemma kernelAvgBlockError_nonneg {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (W : Kernel X Y) [IsMarkovKernel W] {n M : ℕ} (C : MeasurableBlockCode X Y n M) :
    0 ≤ kernelAvgBlockError W C := by
  rw [kernelAvgBlockError_def]
  exact div_nonneg (Finset.sum_nonneg fun m _ ↦ by
    rw [kernelCodeWordError_def]
    exact measureReal_nonneg) (Nat.cast_nonneg M)

private lemma kernelAvgBlockError_le_one {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (W : Kernel X Y) [IsMarkovKernel W] {n M : ℕ} [NeZero M] (C : MeasurableBlockCode X Y n M) :
    kernelAvgBlockError W C ≤ 1 := by
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne M))
  rw [kernelAvgBlockError_def, div_le_one hM_pos]
  calc ∑ m : Fin M, kernelCodeWordError W C m
      ≤ ∑ _m : Fin M, (1 : ℝ) := Finset.sum_le_sum fun m _ ↦ by
        rw [kernelCodeWordError_def]
        exact measureReal_le_one
    _ = (M : ℝ) := by simp

end BlockErrorBounds

section FanoSingle

variable {X : Type*} {Y : Type*} [Finite X] [MeasurableSpace X] [MeasurableSpace Y]

private lemma neg_log_two_le_mul_log_add_mul_log (e : ℝ) (he0 : 0 ≤ e) (he1 : e ≤ 1) :
    -Real.log 2 ≤ e * Real.log e + (1 - e) * Real.log (1 - e) := by
  rcases eq_or_lt_of_le he0 with rfl | he_pos
  · simp [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)]
  · rcases eq_or_lt_of_le he1 with rfl | he_lt1
    · simp [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)]
    · have h1e_pos : 0 < 1 - e := sub_pos.mpr he_lt1
      have h2e : 0 < (2 * e)⁻¹ := inv_pos.mpr (mul_pos (by norm_num) he_pos)
      have h21e : 0 < (2 * (1 - e))⁻¹ := inv_pos.mpr (mul_pos (by norm_num) h1e_pos)
      have hlog1 := Real.log_le_sub_one_of_pos h2e
      have hlog2 := Real.log_le_sub_one_of_pos h21e
      rw [Real.log_inv, Real.log_mul (by norm_num) he_pos.ne'] at hlog1
      rw [Real.log_inv, Real.log_mul (by norm_num) h1e_pos.ne'] at hlog2
      have hm1 := mul_le_mul_of_nonneg_left hlog1 he0
      have hm2 := mul_le_mul_of_nonneg_left hlog2 h1e_pos.le
      have hc1 : e * (2 * e)⁻¹ = 2⁻¹ := by field_simp [he_pos.ne']
      have hc2 : (1 - e) * (2 * (1 - e))⁻¹ = 2⁻¹ := by field_simp [h1e_pos.ne']
      rw [mul_sub, mul_one, hc1] at hm1
      rw [mul_sub, mul_one, hc2] at hm2
      linarith

private lemma mutualInfo_blockCode_le_sum (W : Kernel X Y) [IsMarkovKernel W] {n M : ℕ}
    [NeZero M] (C : MeasurableBlockCode X Y n M) :
    let U : PMF (Fin M) := PMF.uniformFintype (Fin M)
    let κ_enc : Kernel (Fin M) (Fin n → Y) :=
      (kernelPi n W).comap C.encoder (measurable_of_finite C.encoder)
    let σ : Measure (Fin M × (Fin n → Y)) := U.toMeasure ⊗ₘ κ_enc
    let ρ : Measure (Fin M × Fin M) := σ.map (Prod.map id C.decoder)
    mutualInfo ρ ≤
      ∑ i : Fin n,
        channelMutualInfo ((PMF.uniformFintype (Fin M)).map (fun m ↦ C.encoder m i)).toMeasure W :=
  by
  intro U κ_enc σ ρ
  let p_marg : Fin n → PMF X := fun i ↦ U.map (fun m ↦ C.encoder m i)
  let ν : Measure (Fin n → Y) := Measure.pi fun i : Fin n ↦ W ∘ₘ (p_marg i).toMeasure
  have hκ : IsMarkovKernel κ_enc :=
    ⟨fun m ↦ by simp only [κ_enc, Kernel.comap_apply]; infer_instance⟩
  calc mutualInfo ρ
      ≤ mutualInfo σ := mutualInfo_map_prodMap_le σ measurable_id C.measurable_decoder
    _ ≤ klDiv σ (σ.fst.prod ν) := mutualInfo_le_klDiv_fst_prod σ ν
    _ = ∫⁻ m : Fin M, klDiv (κ_enc m) ν ∂U.toMeasure := by
        rw [Measure.fst_compProd, ← Measure.compProd_const]
        exact TauCeti.klDiv_compProd_right
    _ = ∫⁻ x : Fin n → X, klDiv (kernelPi n W x) ν ∂(U.toMeasure.map C.encoder) := by
        have hmeas : Measurable (fun x : Fin n → X ↦ klDiv (kernelPi n W x) ν) :=
          Kernel.measurable_klDiv (kernelPi n W) (Kernel.const _ ν)
        rw [lintegral_map hmeas (measurable_of_finite C.encoder)]
        rfl
    _ = ∑ i : Fin n, ∫⁻ x : Fin n → X, klDiv (W (x i)) (W ∘ₘ (p_marg i).toMeasure)
          ∂(U.toMeasure.map C.encoder) := by
        have hcongr : ∀ x : Fin n → X, klDiv (kernelPi n W x) ν =
            ∑ i : Fin n, klDiv (W (x i)) (W ∘ₘ (p_marg i).toMeasure) := fun x ↦ by
          rw [kernelPi_apply]
          exact klDiv_pi_pi (fun i ↦ W (x i)) (fun i ↦ W ∘ₘ (p_marg i).toMeasure)
        simp_rw [hcongr]
        exact lintegral_finsetSum Finset.univ fun i _ ↦
          (Kernel.measurable_klDiv W (Kernel.const X (W ∘ₘ (p_marg i).toMeasure))).comp
            (measurable_pi_apply i)
    _ = ∑ i : Fin n, channelMutualInfo (p_marg i).toMeasure W := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hm_eq : (U.toMeasure.map C.encoder).map (fun x : Fin n → X ↦ x i) =
            (p_marg i).toMeasure := by
          rw [Measure.map_map (measurable_pi_apply i) (measurable_of_finite C.encoder)]
          exact PMF.toMeasure_map (fun m ↦ C.encoder m i) U
            ((measurable_pi_apply i).comp (measurable_of_finite C.encoder))
        have hmeas : Measurable (fun a : X ↦ klDiv (W a) (W ∘ₘ (p_marg i).toMeasure)) :=
          Kernel.measurable_klDiv W (Kernel.const X (W ∘ₘ (p_marg i).toMeasure))
        have hmap_int : ∫⁻ x : Fin n → X, klDiv (W (x i)) (W ∘ₘ (p_marg i).toMeasure)
              ∂(U.toMeasure.map C.encoder) =
            ∫⁻ a : X, klDiv (W a) (W ∘ₘ (p_marg i).toMeasure) ∂(p_marg i).toMeasure := by
          have h := lintegral_map (μ := U.toMeasure.map C.encoder) hmeas (measurable_pi_apply i)
          rw [hm_eq] at h
          exact h.symm
        rw [hmap_int, ← channelMutualInfo_eq_lintegral_klDiv]

section FanoMain

variable [MeasurableSingletonClass X]

/-- **Non-asymptotic Fano inequality on arbitrary measurable output spaces**: for every measurable
`(n, M)` block code `C` with `1 ≤ M`,
`(1 - kernelAvgBlockError W C) * Real.log M ≤ ∑ i, (channelMutualInfo (p_i).toMeasure W).toReal +
Real.log 2`. -/
theorem one_sub_kernelAvgBlockError_mul_log_le (W : Kernel X Y) [IsMarkovKernel W] {n M : ℕ}
    [NeZero M] (C : MeasurableBlockCode X Y n M) :
    (1 - kernelAvgBlockError W C) * Real.log M ≤
      (∑ i : Fin n, (channelMutualInfo
        ((PMF.uniformFintype (Fin M)).map (fun m ↦ C.encoder m i)).toMeasure W).toReal) +
        Real.log 2 := by
  have hM : 1 ≤ M := Nat.pos_of_ne_zero (NeZero.ne M)
  let U : PMF (Fin M) := PMF.uniformFintype (Fin M)
  let p_marg : Fin n → PMF X := fun i ↦ U.map (fun m ↦ C.encoder m i)
  have hcap_fin : ∀ i : Fin n, channelMutualInfo (p_marg i).toMeasure W ≠ ∞ := fun i ↦
    channelMutualInfo_ne_top_of_finite (p_marg i) W
  have hsum_nn : 0 ≤ ∑ i : Fin n, (channelMutualInfo (p_marg i).toMeasure W).toReal :=
    Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg
  rcases Nat.eq_or_lt_of_le hM with hM1 | hM2
  · have hM_one : (M : ℝ) = 1 := by exact_mod_cast hM1.symm
    rw [hM_one, Real.log_one, mul_zero]
    linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)]
  · -- Step 1: Construct the joint encoder-channel-decoder distribution `ρ` and bound `I(ρ)`
    let κ_enc : Kernel (Fin M) (Fin n → Y) :=
      (kernelPi n W).comap C.encoder (measurable_of_finite C.encoder)
    have hκ : IsMarkovKernel κ_enc :=
      ⟨fun m ↦ by simp only [κ_enc, Kernel.comap_apply]; infer_instance⟩
    let σ : Measure (Fin M × (Fin n → Y)) := U.toMeasure ⊗ₘ κ_enc
    let ρ : Measure (Fin M × Fin M) := σ.map (Prod.map id C.decoder)
    have hρ_fst : ρ.fst = U.toMeasure := by
      rw [Measure.fst, Measure.map_map measurable_fst (measurable_id.prodMap C.measurable_decoder),
        show Prod.fst ∘ Prod.map id C.decoder = Prod.fst from rfl, ← Measure.fst,
        Measure.fst_compProd]
    have hmi_le_sum : mutualInfo ρ ≤ ∑ i : Fin n, channelMutualInfo (p_marg i).toMeasure W :=
      mutualInfo_blockCode_le_sum W C
    -- Step 2: Compute the error-event probability under `ρ` and under `ρ.fst × ρ.snd`
    let E : Set (Fin M × Fin M) := {z : Fin M × Fin M | z.1 ≠ z.2}
    have hE_meas : MeasurableSet E := (Set.toFinite E).measurableSet
    have hρ_E : ρ.real E = kernelAvgBlockError W C := by
      have hpre : (Prod.map id C.decoder) ⁻¹' E =
          {z : Fin M × (Fin n → Y) | C.decoder z.2 ≠ z.1} := by
        ext ⟨m, y⟩
        simp [E, ne_comm]
      have hm_pre : MeasurableSet {z : Fin M × (Fin n → Y) | C.decoder z.2 ≠ z.1} :=
        hpre ▸ hE_meas.preimage (measurable_id.prodMap C.measurable_decoder)
      rw [measureReal_def, Measure.map_apply (measurable_id.prodMap C.measurable_decoder) hE_meas,
        hpre, Measure.compProd_apply hm_pre, lintegral_fintype]
      have hsum : (∑ m : Fin M, (κ_enc m)
            (Prod.mk m ⁻¹' {z : Fin M × (Fin n → Y) | C.decoder z.2 ≠ z.1}) *
              U.toMeasure {m}) =
          ∑ m : Fin M, (M : ℝ≥0∞)⁻¹ * kernelPi n W (C.encoder m) {y | C.decoder y ≠ m} := by
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [mul_comm, PMF.toMeasure_apply_singleton U m (measurableSet_singleton m),
          PMF.uniformFintype_apply]
        simp only [κ_enc, Kernel.comap_apply, Fintype.card_fin]
        rfl
      rw [hsum, ENNReal.toReal_sum fun m _ ↦ ENNReal.mul_ne_top
        (ENNReal.inv_ne_top.mpr (by positivity)) (measure_ne_top _ _)]
      simp_rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast]
      rw [← Finset.mul_sum, kernelAvgBlockError_def, div_eq_inv_mul]
      simp_rw [kernelCodeWordError_def, measureReal_def]
    have hprod_E : (ρ.fst.prod ρ.snd).real E = 1 - (M : ℝ)⁻¹ := by
      have hprod_val : (ρ.fst.prod ρ.snd).real E =
          ∑ m₂ : Fin M, (ρ.snd).real {m₂} * (1 - (M : ℝ)⁻¹) := by
        have hind_sum : E = ⋃ m₂ ∈ (Finset.univ : Finset (Fin M)),
            ({m₂} : Set (Fin M))ᶜ ×ˢ ({m₂} : Set (Fin M)) := by
          ext ⟨m₁, m₂⟩
          simp [E]
        rw [hind_sum, measureReal_biUnion_finset (fun m₂ _ m₂' _ hne ↦
            Set.disjoint_left.mpr fun ⟨_, y⟩ h₁ h₂ ↦ hne (by
              have h1 : y = m₂ := h₁.2
              have h2 : y = m₂' := h₂.2
              exact h1.symm.trans h2))
          fun m₂ _ ↦ (measurableSet_singleton m₂).compl.prod (measurableSet_singleton m₂)]
        refine Finset.sum_congr rfl fun m₂ _ ↦ ?_
        rw [measureReal_prod_prod, hρ_fst, probReal_compl_eq_one_sub (measurableSet_singleton m₂),
          Measure.real_def, PMF.toMeasure_apply_singleton U m₂ (measurableSet_singleton m₂),
          PMF.uniformFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast, Fintype.card_fin]
        ring
      rw [hprod_val, ← Finset.sum_mul]
      have hsum_snd : ∑ m₂ : Fin M, (ρ.snd).real {m₂} = 1 := by
        rw [← measureReal_biUnion_finset (fun a _ b _ h ↦ Set.disjoint_singleton.mpr h)
          fun a _ ↦ measurableSet_singleton a]
        have huniv : (⋃ a ∈ (Finset.univ : Finset (Fin M)), ({a} : Set (Fin M))) = Set.univ := by
          ext a; simp
        rw [huniv, probReal_univ]
      rw [hsum_snd, one_mul]
    -- Step 3: Apply binary KL event contraction `binaryKL_measureReal_le_klDiv`
    have hbin := binaryKL_measureReal_le_klDiv ρ (ρ.fst.prod ρ.snd) hE_meas
    rw [← mutualInfo_def] at hbin
    have hq0 : 0 < (1 - (M : ℝ)⁻¹) := by
      have h1 : (M : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hM2)
      linarith
    have hq1 : (1 - (M : ℝ)⁻¹) < 1 := by
      have hpos : (0 : ℝ) < (M : ℝ)⁻¹ := inv_pos.mpr (by positivity)
      linarith
    have hbin_eq := binaryKL_of_pos_of_lt_one ⟨ρ.real E, by simp⟩
      (q := ⟨(ρ.fst.prod ρ.snd).real E, by simp⟩) (by simpa [hprod_E] using hq0)
      (by simpa [hprod_E] using hq1)
    have hle_fin : binaryKL ⟨ρ.real E, by simp⟩ ⟨(ρ.fst.prod ρ.snd).real E, by simp⟩ ≤
        ∑ i : Fin n, channelMutualInfo (p_marg i).toMeasure W :=
      hbin.trans hmi_le_sum
    have hsum_ne_top : ∑ i : Fin n, channelMutualInfo (p_marg i).toMeasure W ≠ ∞ :=
      ENNReal.sum_ne_top.mpr fun i _ ↦ hcap_fin i
    rw [hbin_eq] at hle_fin
    have hreal_le := (ENNReal.ofReal_le_iff_le_toReal hsum_ne_top).mp hle_fin
    dsimp only at hreal_le
    rw [ENNReal.toReal_sum fun i _ ↦ hcap_fin i, hρ_E, hprod_E] at hreal_le
    -- Step 4: Unfold binary relative entropy and bound binary entropy by `log 2`
    let e : ℝ := kernelAvgBlockError W C
    let q₀ : ℝ := 1 - (M : ℝ)⁻¹
    have he0 : 0 ≤ e := kernelAvgBlockError_nonneg W C
    have he1 : e ≤ 1 := kernelAvgBlockError_le_one W C
    have h1q : 1 - q₀ = (M : ℝ)⁻¹ := by dsimp [q₀]; ring
    have hterm1 : (1 - e) * Real.log M - Real.log 2 ≤
        e * Real.log (e / q₀) + (1 - e) * Real.log ((1 - e) / (1 - q₀)) := by
      have hlogq : e * Real.log q₀ ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos he0 (Real.log_nonpos hq0.le hq1.le)
      have hpart1 : e * Real.log (e / q₀) = e * Real.log e - e * Real.log q₀ := by
        rcases eq_or_lt_of_le he0 with he_zero | he_pos
        · simp [← he_zero]
        · rw [Real.log_div he_pos.ne' hq0.ne', mul_sub]
      have hpart2 : (1 - e) * Real.log ((1 - e) / (1 - q₀)) =
          (1 - e) * Real.log (1 - e) + (1 - e) * Real.log M := by
        rcases eq_or_lt_of_le he1 with he_one | he_lt1
        · simp [he_one]
        · rw [h1q, Real.log_div (sub_pos.mpr he_lt1).ne' (inv_ne_zero (by positivity)),
            Real.log_inv, sub_neg_eq_add, mul_add]
      rw [hpart1, hpart2]
      linarith [neg_log_two_le_mul_log_add_mul_log e he0 he1]
    have hfinal : (1 - e) * Real.log M ≤
        e * Real.log (e / q₀) + (1 - e) * Real.log ((1 - e) / (1 - q₀)) + Real.log 2 := by
      linarith
    exact hfinal.trans (by linarith)

end FanoMain

end FanoSingle

section FiniteCapacities

variable {X : Type*} {Y : Type*} [Finite X] [MeasurableSpace X] [MeasurableSingletonClass X]
  [MeasurableSpace Y]

/-- **Asymptotic Fano converse on arbitrary measurable output spaces**: if a rate `R` is achieved
along measurable codes `C n` with `R ≤ Real.log (M n) / n` and `kernelAvgBlockError W (C n) → 0`,
then `R ≤ channelInfoCapacityNats W`. -/
theorem le_channelInfoCapacityNats_of_tendsto_kernelAvgBlockError (W : Kernel X Y)
    [IsMarkovKernel W] {M : ℕ → ℕ} (C : ∀ n, MeasurableBlockCode X Y n (M n)) {R : ℝ}
    (hR_rate : ∀ n, 1 ≤ n → 1 ≤ M n ∧ R ≤ Real.log (M n) / (n : ℝ))
    (herr : Tendsto (fun n ↦ kernelAvgBlockError W (C n)) atTop (𝓝 0)) :
    R ≤ channelInfoCapacityNats W := by
  have hfinX : Fintype X := Fintype.ofFinite X
  have hb : BddAbove (Set.range fun p : PMF X ↦ (channelMutualInfo p.toMeasure W).toReal) := by
    refine ⟨Real.log (Fintype.card X : ℝ), ?_⟩
    rintro _ ⟨p, rfl⟩
    have hle := ENNReal.toReal_mono ENNReal.ofReal_ne_top (channelMutualInfo_le_log_card p W)
    by_cases hne : IsEmpty X
    · exact False.elim (hne.false p.support_nonempty.choose)
    · have hneX : Nonempty X := not_isEmpty_iff.mp hne
      exact hle.trans (le_of_eq (ENNReal.toReal_ofReal
        (Real.log_nonneg (Nat.one_le_cast.mpr Fintype.card_pos))))
  have hbound : ∀ n, 1 ≤ n →
      (1 - kernelAvgBlockError W (C n)) * R ≤
        channelInfoCapacityNats W + Real.log 2 / (n : ℝ) := fun n hn ↦ by
    have hnzM : NeZero (M n) := ⟨Nat.ne_of_gt (hR_rate n hn).1⟩
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
    have hfano := one_sub_kernelAvgBlockError_mul_log_le W (C n)
    have hsum_le :
        (∑ i : Fin n, (channelMutualInfo
          ((PMF.uniformFintype (Fin (M n))).map (fun m ↦ (C n).encoder m i)).toMeasure W).toReal) ≤
          (n : ℝ) * channelInfoCapacityNats W := by
      calc ∑ i : Fin n, (channelMutualInfo
            ((PMF.uniformFintype (Fin (M n))).map (fun m ↦ (C n).encoder m i)).toMeasure
              W).toReal
          ≤ ∑ _i : Fin n, channelInfoCapacityNats W := by
            rw [channelInfoCapacityNats_def]
            exact Finset.sum_le_sum fun i _ ↦ le_csSup hb ⟨_, rfl⟩
        _ = (n : ℝ) * channelInfoCapacityNats W := by simp
    have h1 : (1 - kernelAvgBlockError W (C n)) * Real.log (M n) ≤
        (n : ℝ) * channelInfoCapacityNats W + Real.log 2 := by linarith
    have he_le : 0 ≤ 1 - kernelAvgBlockError W (C n) :=
      sub_nonneg.mpr (kernelAvgBlockError_le_one W (C n))
    have hrate_n : (n : ℝ) * R ≤ Real.log (M n) := by
      simpa [mul_comm] using (le_div_iff₀ hn_pos).mp (hR_rate n hn).2
    have h2 : (1 - kernelAvgBlockError W (C n)) * ((n : ℝ) * R) ≤
        (n : ℝ) * channelInfoCapacityNats W + Real.log 2 :=
      (mul_le_mul_of_nonneg_left hrate_n he_le).trans h1
    have hdiv := (div_le_div_iff_of_pos_right hn_pos).mpr h2
    calc (1 - kernelAvgBlockError W (C n)) * R
        = ((1 - kernelAvgBlockError W (C n)) * ((n : ℝ) * R)) / (n : ℝ) := by
          field_simp [hn_pos.ne']
      _ ≤ ((n : ℝ) * channelInfoCapacityNats W + Real.log 2) / (n : ℝ) := hdiv
      _ = channelInfoCapacityNats W + Real.log 2 / (n : ℝ) := by
          rw [add_div, mul_div_cancel_left₀ _ hn_pos.ne']
  have hlhs : Tendsto (fun n : ℕ ↦ (1 - kernelAvgBlockError W (C n)) * R) atTop (𝓝 R) := by
    have hlim := (tendsto_const_nhds (x := (1 : ℝ)).sub herr).mul_const R
    simpa only [sub_zero, one_mul] using hlim
  have hrhs : Tendsto (fun n : ℕ ↦ channelInfoCapacityNats W + Real.log 2 / (n : ℝ))
      atTop (𝓝 (channelInfoCapacityNats W)) := by
    have hdiv0 : Tendsto (fun n : ℕ ↦ Real.log 2 / (n : ℝ)) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using
        (tendsto_const_nhds (x := Real.log 2)).mul tendsto_inv_atTop_nhds_zero_nat
    simpa using tendsto_const_nhds.add hdiv0
  exact le_of_tendsto_of_tendsto hlhs hrhs (eventually_ge_atTop 1 |>.mono hbound)

/-- Every average-error achievable rate is bounded above by `channelInfoCapacityNats W`. -/
theorem IsKernelAchievableAvgRate.le_channelInfoCapacityNats {W : Kernel X Y} [IsMarkovKernel W]
    {R : ℝ} (h : IsKernelAchievableAvgRate W R) :
    R ≤ channelInfoCapacityNats W := by
  obtain ⟨_, M, C, hM, herr⟩ := isKernelAchievableAvgRate_iff.mp h
  exact le_channelInfoCapacityNats_of_tendsto_kernelAvgBlockError W C hM herr

/-- `BddAbove` certificate for `{R : ℝ | IsKernelAchievableAvgRate W R}`. -/
theorem bddAbove_isKernelAchievableAvgRate (W : Kernel X Y) [IsMarkovKernel W] :
    BddAbove {R : ℝ | IsKernelAchievableAvgRate W R} :=
  ⟨channelInfoCapacityNats W,
    fun _ hR ↦ IsKernelAchievableAvgRate.le_channelInfoCapacityNats hR⟩

/-- `operationalMetricMaxCapacity W q ≤ operationalKernelMaxCapacity W`. -/
theorem operationalMetricMaxCapacity_le_operationalKernelMaxCapacity [Nonempty X]
    (W : Kernel X Y) [IsMarkovKernel W] (q : X → Y → ℝ) :
    operationalMetricMaxCapacity W q ≤ operationalKernelMaxCapacity W := by
  rw [operationalMetricMaxCapacity_def, operationalKernelMaxCapacity_def]
  exact csSup_le_csSup
    ((bddAbove_isKernelAchievableAvgRate W).mono fun _ h ↦ h.isKernelAchievableAvgRate)
    ⟨0, isMetricAchievableMaxRate_zero W q⟩
    fun _ h ↦ h.isKernelAchievableMaxRate

/-- `operationalMetricAvgCapacity W q ≤ operationalKernelAvgCapacity W`. -/
theorem operationalMetricAvgCapacity_le_operationalKernelAvgCapacity [Nonempty X]
    (W : Kernel X Y) [IsMarkovKernel W] (q : X → Y → ℝ) :
    operationalMetricAvgCapacity W q ≤ operationalKernelAvgCapacity W := by
  rw [operationalMetricAvgCapacity_def, operationalKernelAvgCapacity_def]
  exact csSup_le_csSup (bddAbove_isKernelAchievableAvgRate W)
    ⟨0, isMetricAchievableAvgRate_zero W q⟩
    fun _ h ↦ h.isKernelAchievableAvgRate

/-- `operationalKernelMaxCapacity W ≤ operationalKernelAvgCapacity W`. -/
theorem operationalKernelMaxCapacity_le_operationalKernelAvgCapacity [Nonempty X]
    (W : Kernel X Y) [IsMarkovKernel W] :
    operationalKernelMaxCapacity W ≤ operationalKernelAvgCapacity W := by
  rw [operationalKernelMaxCapacity_def, operationalKernelAvgCapacity_def]
  exact csSup_le_csSup (bddAbove_isKernelAchievableAvgRate W)
    ⟨0, isKernelAchievableMaxRate_zero W⟩
    fun _ h ↦ h.isKernelAchievableAvgRate

/-- **Operational average-error capacity converse**:
`operationalKernelAvgCapacity W ≤ channelInfoCapacityNats W`. -/
theorem operationalKernelAvgCapacity_le_channelInfoCapacityNats [Nonempty X]
    (W : Kernel X Y) [IsMarkovKernel W] :
    operationalKernelAvgCapacity W ≤ channelInfoCapacityNats W := by
  rw [operationalKernelAvgCapacity_def]
  exact csSup_le ⟨0, isKernelAchievableAvgRate_zero W⟩
    fun _ h ↦ IsKernelAchievableAvgRate.le_channelInfoCapacityNats h

end FiniteCapacities

/-- `gmi p W q ≤ operationalMetricMaxCapacity W q` under metric positivity, measurability, and
log-integrability. -/
theorem gmi_le_operationalMetricMaxCapacity {X : Type*} {Y : Type*} [Fintype X] [Nonempty X]
    [MeasurableSpace X] [MeasurableSingletonClass X] [MeasurableSpace Y] (p : PMF X)
    (W : Kernel X Y) [IsMarkovKernel W] (q : X → Y → ℝ) (hq : ∀ x y, 0 < q x y)
    (hqm : ∀ x', Measurable (q x'))
    (hInt : ∀ x x', p x ≠ 0 → p x' ≠ 0 → Integrable (fun y ↦ Real.log (q x' y)) (W x)) :
    gmi p W q ≤ operationalMetricMaxCapacity W q := by
  refine le_of_forall_lt_imp_le_of_dense fun r hr ↦ ?_
  have hbdd : BddAbove {R : ℝ | IsMetricAchievableMaxRate W q R} :=
    (bddAbove_isKernelAchievableAvgRate W).mono fun _ h ↦
      h.isMetricAchievableAvgRate.isKernelAchievableAvgRate
  rw [operationalMetricMaxCapacity_def]
  rcases lt_or_ge r 0 with hr_neg | hr0
  · exact hr_neg.le.trans (le_csSup hbdd (isMetricAchievableMaxRate_zero W q))
  · exact le_csSup hbdd (isMetricAchievableMaxRate_of_lt_gmi p W q hq hqm hInt hr0 hr)

end FanoAndCapacities

end Converse

section Witness

private lemma gaussianReal_abs_sub_ge_two_le_quarter (μ : ℝ) :
    (gaussianReal μ 1).real {y : ℝ | (2 : ℝ) ≤ |y - μ|} ≤ 1 / 4 := by
  have hmem : MemLp (id : ℝ → ℝ) 2 (gaussianReal μ 1) :=
    ProbabilityTheory.memLp_id_gaussianReal 2
  have hcheb := ProbabilityTheory.meas_ge_le_variance_div_sq hmem (by norm_num : (0 : ℝ) < 2)
  have hmean : (gaussianReal μ 1)[(id : ℝ → ℝ)] = μ := integral_id_gaussianReal
  have hvar : variance (id : ℝ → ℝ) (gaussianReal μ 1) = 1 := by
    simp [variance_id_gaussianReal]
  rw [hmean, hvar] at hcheb
  calc (gaussianReal μ 1).real {y : ℝ | (2 : ℝ) ≤ |y - μ|}
      ≤ (ENNReal.ofReal ((1 : ℝ) / 2 ^ 2)).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hcheb
    _ = 1 / 4 := by rw [ENNReal.toReal_ofReal (by norm_num)]; norm_num

private lemma gaussianReal_score_integral_ge {μ : ℝ} {S : Set ℝ} (hS : MeasurableSet S)
    {g : ℝ → ℝ} (hg : ∀ y, Real.log (2 / 3 : ℝ) + S.indicator (fun _ ↦ Real.log 2) y = g y)
    (htail : (gaussianReal μ 1).real Sᶜ ≤ 1 / 4) :
    (3 / 4 : ℝ) * Real.log 2 + Real.log (2 / 3) ≤ ∫ y, g y ∂(gaussianReal μ 1) := by
  simp_rw [← hg]
  rw [integral_add (integrable_const _) ((integrable_const _).indicator hS),
    integral_const, probReal_univ, smul_eq_mul, one_mul,
    integral_indicator hS, setIntegral_const, smul_eq_mul]
  have hp : 3 / 4 ≤ (gaussianReal μ 1).real S := by
    rw [← compl_compl S, probReal_compl_eq_one_sub hS.compl]
    linarith
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  linarith [mul_le_mul_of_nonneg_right hp hlog2]

/-- Concrete positive-rate benchmark example on a continuous-output binary Gaussian channel
with hard-decision mismatched decoding: `W true = gaussianReal 2 1`, `W false = gaussianReal (-2)
1`, uniform `Bool` input, and sign-threshold metric `q b y` (2 on matching sign, 1 otherwise) gives
`1 / 12 < gmi p W q` and `IsMetricAchievableMaxRate W q (1 / 12)`. -/
example :
    ∃ (p : PMF Bool) (W : Kernel Bool ℝ) (_ : IsMarkovKernel W) (q : Bool → ℝ → ℝ),
      (∀ x y, 0 < q x y) ∧ (∀ x', Measurable (q x')) ∧
        1 / 12 < gmi p W q ∧
        gmi p W q ≤ (channelMutualInfo p.toMeasure W).toReal ∧
        IsMetricAchievableMaxRate W q (1 / 12) := by
  let p : PMF Bool := PMF.uniformFintype Bool
  let W : Kernel Bool ℝ :=
    { toFun := fun b ↦ if b then gaussianReal 2 1 else gaussianReal (-2) 1
      measurable' := Measurable.of_discrete }
  have hW : IsMarkovKernel W := ⟨fun b ↦ by dsimp [W]; split_ifs <;> infer_instance⟩
  let q : Bool → ℝ → ℝ := fun b y ↦
    if 0 ≤ y then (if b then 2 else 1) else (if b then 1 else 2)
  have hq : ∀ x y, 0 < q x y := fun x y ↦ by dsimp [q]; split_ifs <;> norm_num
  have hqm : ∀ x', Measurable (q x') := fun x' ↦
    Measurable.ite (measurableSet_Ici) measurable_const measurable_const
  have hInt : ∀ x x', p x ≠ 0 → p x' ≠ 0 → Integrable (fun y ↦ Real.log (q x' y)) (W x) :=
    fun x x' _ _ ↦ by
      refine Integrable.of_bound
        ((Real.measurable_log.comp (hqm x')).aestronglyMeasurable) (Real.log 2)
        (Eventually.of_forall fun y ↦ ?_)
      dsimp [q]
      have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      by_cases hy : 0 ≤ y <;> by_cases hx : x' = true <;>
        simp [hy, hx, abs_of_nonneg hlog2, hlog2]
  have hcheb_true : (gaussianReal 2 1).real (Set.Iio 0) ≤ 1 / 4 := by
    have hsub : Set.Iio (0 : ℝ) ⊆ {y : ℝ | (2 : ℝ) ≤ |y - 2|} := fun y hy ↦ by
      simp only [Set.mem_Iio, Set.mem_ofPred_eq] at hy ⊢
      exact (by linarith : (2 : ℝ) ≤ -(y - 2)).trans (neg_le_abs _)
    exact (measureReal_mono hsub).trans (gaussianReal_abs_sub_ge_two_le_quarter 2)
  have hcheb_false : (gaussianReal (-2) 1).real (Set.Ici 0) ≤ 1 / 4 := by
    have hsub : Set.Ici (0 : ℝ) ⊆ {y : ℝ | (2 : ℝ) ≤ |y - -2|} := fun y hy ↦ by
      simp only [Set.mem_Ici, Set.mem_ofPred_eq] at hy ⊢
      exact (by linarith : (2 : ℝ) ≤ y - -2).trans (le_abs_self _)
    exact (measureReal_mono hsub).trans (gaussianReal_abs_sub_ge_two_le_quarter (-2))
  have hgmi_1 : 1 / 12 < gmiObjective p W q 1 := by
    have hscore_true : ∀ y : ℝ,
        Real.log (2 / 3 : ℝ) + (Set.Ici (0 : ℝ)).indicator (fun _ ↦ Real.log 2) y =
          gmiScore p q 1 true y := fun y ↦ by
      rw [gmiScore_uniform q hq 1 true y, Fintype.sum_bool, Fintype.card_bool, Nat.cast_ofNat]
      by_cases hy : 0 ≤ y
      · simp only [Set.indicator_of_mem (Set.mem_Ici.mpr hy), q, hy, ↓reduceIte,
          Real.rpow_one, one_mul]
        norm_num
        rw [Real.log_div (by norm_num) (by norm_num)]
        ring
      · simp only [Set.indicator_of_notMem (Set.mem_Ici.not.mpr hy), q, hy, ↓reduceIte,
          Real.rpow_one, one_mul]
        norm_num
        rw [Real.log_div (by norm_num) (by norm_num)]
    have hscore_false : ∀ y : ℝ,
        Real.log (2 / 3 : ℝ) + (Set.Iio (0 : ℝ)).indicator (fun _ ↦ Real.log 2) y =
          gmiScore p q 1 false y := fun y ↦ by
      rw [gmiScore_uniform q hq 1 false y, Fintype.sum_bool, Fintype.card_bool, Nat.cast_ofNat]
      by_cases hy : 0 ≤ y
      · have hnot : ¬ y < 0 := not_lt.mpr hy
        simp only [Set.indicator_of_notMem (Set.mem_Iio.not.mpr hnot), q, hy, ↓reduceIte,
          Real.rpow_one, one_mul]
        norm_num
        rw [Real.log_div (by norm_num) (by norm_num)]
      · have hlt : y < 0 := lt_of_not_ge hy
        simp only [Set.indicator_of_mem (Set.mem_Iio.mpr hlt), q, hy, ↓reduceIte,
          Real.rpow_one, one_mul]
        norm_num
        rw [Real.log_div (by norm_num) (by norm_num)]
        ring
    have hint_t : (3 / 4 : ℝ) * Real.log 2 + Real.log (2 / 3) ≤
        ∫ y, gmiScore p q 1 true y ∂(W true) := by
      rw [show W true = gaussianReal 2 1 by simp [W]]
      exact gaussianReal_score_integral_ge measurableSet_Ici hscore_true (by
        have hcomp : (Set.Ici (0 : ℝ))ᶜ = Set.Iio 0 := by ext y; simp
        simpa [hcomp] using hcheb_true)
    have hint_f : (3 / 4 : ℝ) * Real.log 2 + Real.log (2 / 3) ≤
        ∫ y, gmiScore p q 1 false y ∂(W false) := by
      rw [show W false = gaussianReal (-2) 1 by simp [W]]
      exact gaussianReal_score_integral_ge measurableSet_Iio hscore_false (by
        have hcomp : (Set.Iio (0 : ℝ))ᶜ = Set.Ici 0 := by ext y; simp
        simpa [hcomp] using hcheb_false)
    have hobj : (3 / 4 : ℝ) * Real.log 2 + Real.log (2 / 3) ≤ gmiObjective p W q 1 := by
      rw [gmiObjective_eq_sum_integral p W q hq hqm hInt 1, Fintype.sum_bool]
      have hunif : (p true).toReal = 1 / 2 ∧ (p false).toReal = 1 / 2 := by
        simp [p, PMF.uniformFintype_apply]
      rw [hunif.1, hunif.2]
      linarith
    have hexp_13 : Real.exp (1 / 3 : ℝ) < 128 / 81 := by
      have h1 : 1 - (1 / 3 : ℝ) ≤ Real.exp (-(1 / 3 : ℝ)) := by
        have h := Real.add_one_le_exp (-(1 / 3 : ℝ))
        linarith
      rw [Real.exp_neg] at h1
      have h2 : Real.exp (1 / 3 : ℝ) ≤ 3 / 2 := by
        have h1' : (2 / 3 : ℝ) * Real.exp (1 / 3 : ℝ) ≤ 1 := by
          calc (2 / 3 : ℝ) * Real.exp (1 / 3 : ℝ)
              ≤ (Real.exp (1 / 3 : ℝ))⁻¹ * Real.exp (1 / 3 : ℝ) :=
                mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
            _ = 1 := inv_mul_cancel₀ (Real.exp_pos _).ne'
        linarith
      linarith
    have hlog_13 : 1 / 3 < Real.log (128 / 81 : ℝ) := by
      rw [← Real.log_exp (1 / 3 : ℝ)]
      exact Real.log_lt_log (Real.exp_pos _) hexp_13
    have hcomb_eq : 1 / 4 * Real.log (128 / 81 : ℝ) =
        (3 / 4 : ℝ) * Real.log 2 + Real.log (2 / 3) := by
      have h128 : (128 : ℝ) = 2 ^ 7 := by norm_num
      have h81 : (81 : ℝ) = 3 ^ 4 := by norm_num
      rw [Real.log_div (by norm_num) (by norm_num), h128, h81, Real.log_pow, Real.log_pow,
        Real.log_div (by norm_num) (by norm_num)]
      push_cast
      ring
    linarith
  have hgmi_gt : 1 / 12 < gmi p W q :=
    hgmi_1.trans_le (gmiObjective_le_gmi (bddAbove_gmiObjective p W q hq hqm hInt) zero_le_one)
  refine ⟨p, W, hW, q, hq, hqm, hgmi_gt,
    gmi_le_channelMutualInfo p W q hq hqm hInt,
    isMetricAchievableMaxRate_of_lt_gmi p W q hq hqm hInt (by norm_num) hgmi_gt⟩

end Witness

end PaperLib.InformationTheory

end
