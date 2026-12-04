/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.InformationTheory.RateDistortion.Defs

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Binary Bernoulli Rate-Distortion under Hamming Distortion and Binary Entropy Bounds

This module evaluates Shannon's single-letter rate-distortion function for an arbitrary binary
Bernoulli source `p : PMF (Fin 2)` under single-letter Hamming distortion
`hammingDistortion (Fin 2)` (measured in nats) across all distortion thresholds `0 ≤ D`, together
with elementary derivative and secant increment bounds for `Real.binEntropy` on
`[a, b] ⊂ (0, 1 / 2)`. All results are proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main results

* `InformationTheory.pmfShannonEntropyReal_fin2`: natural-base discrete Shannon entropy of a binary
  source `p : PMF (Fin 2)` equals `Real.binEntropy (p 1).toReal`.
* `InformationTheory.rateDistortion_hamming_fin2_eq_zero_of_le`,
  `InformationTheory.rateDistortion_hamming_fin2_eq_zero_of_half_le`: zero-rate distortion regimes
  when `min (p 0).toReal (p 1).toReal ≤ D` and in particular when `1 / 2 ≤ D`.
* `InformationTheory.channelMutualInfoNat_ge_sub_binEntropy_hamming_fin2`: converse lower bound
  `Real.binEntropy (p 1).toReal - Real.binEntropy D ≤ channelMutualInfoNat p W` for feasible binary
  channels at distortion level `D ∈ [0, 1 / 2]`.
* `InformationTheory.rateDistortion_hamming_fin2_eq`,
  `InformationTheory.rateDistortion_hamming_fin2_eq_max`: Shannon's binary Bernoulli rate-distortion
  formula in the nontrivial regime `D ≤ (p 1).toReal ≤ 1 - D` and globally on `[0, 1 / 2]` as
  `max 0 (Real.binEntropy (p 1).toReal - Real.binEntropy D)`.
* `InformationTheory.deriv_binEntropy_ge_of_mem_Icc`,
  `InformationTheory.deriv_binEntropy_le_of_mem_Icc`: derivative bounds for `Real.binEntropy` on
  `[a, b] ⊂ (0, 1)`.
* `InformationTheory.binEntropy_sub_ge_of_mem_Icc`,
  `InformationTheory.binEntropy_sub_le_of_mem_Icc`: mean-value secant increment bounds for
  `Real.binEntropy` on `[a, b] ⊂ (0, 1 / 2)`.

## References

* [C. E. Shannon, *A Mathematical Theory of Communication*][shannon1948] (1948), *The Bell System
  Technical Journal* **27**, no. 3, 379–423, Part I, Section 6,
  doi:10.1002/j.1538-7305.1948.tb01338.x.
* C. E. Shannon, *Coding theorems for a discrete source with a fidelity criterion*, *IRE National
  Convention Record* **7** (1959), part 4, 142–163.
* [T. M. Cover and J. A. Thomas, *Elements of Information Theory*][cover_thomas_2006] (2006),
  2nd ed., Wiley-Interscience, Hoboken, NJ, Chapter 2 and Chapter 10 (Section 10.3.1),
  doi:10.1002/047174882X, ISBN 978-0-471-24195-9.

## Tags

rate-distortion theory, binary Bernoulli source, Hamming distortion, binary entropy,
backward binary symmetric channel
-/

public section

noncomputable section

namespace InformationTheory

/-! ### Binary source entropy and zero-rate regime under Hamming distortion -/

section ZeroRate

private lemma sum_fin2_toReal (p : PMF (Fin 2)) : (p 0).toReal + (p 1).toReal = 1 := by
  have hsum := p.sum_toReal_eq_one
  rwa [Fin.sum_univ_two] at hsum

/-- Natural-base discrete Shannon entropy of any binary source `p : PMF (Fin 2)` equals
`Real.binEntropy (p 1).toReal`. -/
theorem pmfShannonEntropyReal_fin2 (p : PMF (Fin 2)) :
    pmfShannonEntropyReal p = Real.binEntropy (p 1).toReal := by
  have hp0 : (p 0).toReal = 1 - (p 1).toReal := by linarith [sum_fin2_toReal p]
  rw [pmfShannonEntropyReal_def, Fin.sum_univ_two, hp0,
    Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, add_comm]

private lemma expectedDistortion_hamming_fin2 (p : PMF (Fin 2))
    (W : DiscreteChannel (Fin 2) (Fin 2)) :
    expectedDistortion p W (hammingDistortion (Fin 2)) =
      (p 0).toReal * (W 0 1).toReal + (p 1).toReal * (W 1 0).toReal := by
  rw [expectedDistortion_def, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  simp

private lemma rateDistortion_hamming_fin2_eq_zero_of_pure (p : PMF (Fin 2)) {D : ℝ} (y₀ : Fin 2)
    (hD : (p (1 - y₀)).toReal ≤ D) :
    rateDistortion p (hammingDistortion (Fin 2)) D = 0 := by
  let W : DiscreteChannel (Fin 2) (Fin 2) := fun _ ↦ PMF.pure y₀
  have hdist : expectedDistortion p W (hammingDistortion (Fin 2)) = (p (1 - y₀)).toReal := by
    rw [expectedDistortion_hamming_fin2]
    fin_cases y₀ <;> simp [W, PMF.pure_apply]
  have hfeas : W ∈ rdFeasibleChannels p (hammingDistortion (Fin 2)) D := by
    rw [mem_rdFeasibleChannels_iff, hdist]
    exact hD
  have hmi : channelMutualInfoNat p W = 0 := by
    have hout : channelOutputPMF p W = PMF.pure y₀ := by
      ext y
      rw [channelOutputPMF_def, PMF.bind_const]
    rw [channelMutualInfoNat_eq_sub_pmfShannonEntropyReal, hout, pmfShannonEntropyReal_pure]
    simp [W, pmfShannonEntropyReal_pure]
  exact le_antisymm ((rateDistortion_le_of_mem_rdFeasibleChannels hfeas).trans_eq hmi)
    (rateDistortion_nonneg ⟨W, hfeas⟩)

/-- Whenever `D` is at least `(p 1).toReal` or `(p 0).toReal`, the constant deterministic
reconstruction achieves distortion at most `D` with zero rate, so
`rateDistortion p (hammingDistortion (Fin 2)) D = 0`. -/
theorem rateDistortion_hamming_fin2_eq_zero_of_le (p : PMF (Fin 2)) {D : ℝ}
    (hD : (p 1).toReal ≤ D ∨ (p 0).toReal ≤ D) :
    rateDistortion p (hammingDistortion (Fin 2)) D = 0 := by
  rcases hD with h | h
  · exact rateDistortion_hamming_fin2_eq_zero_of_pure p 0 (by simpa using h)
  · exact rateDistortion_hamming_fin2_eq_zero_of_pure p 1 (by simpa using h)

/-- For every binary source `p : PMF (Fin 2)` and distortion threshold `1 / 2 ≤ D`,
`rateDistortion p (hammingDistortion (Fin 2)) D = 0`. -/
theorem rateDistortion_hamming_fin2_eq_zero_of_half_le (p : PMF (Fin 2)) {D : ℝ}
    (hD : 1 / 2 ≤ D) : rateDistortion p (hammingDistortion (Fin 2)) D = 0 := by
  have hsum := sum_fin2_toReal p
  refine rateDistortion_hamming_fin2_eq_zero_of_le p ?_
  rcases le_total (p 1).toReal (1 / 2) with h1 | h1
  · exact Or.inl (h1.trans hD)
  · exact Or.inr (by linarith)

end ZeroRate

/-! ### Shannon's binary Bernoulli rate-distortion theorem under Hamming distortion -/

section BinaryRateDistortion

private lemma toReal_channelOutputPMF_fin2 (p : PMF (Fin 2))
    (W : DiscreteChannel (Fin 2) (Fin 2)) (y : Fin 2) :
    (channelOutputPMF p W y).toReal =
      (p y).toReal * (W y y).toReal + (p (1 - y)).toReal * (W (1 - y) y).toReal := by
  rw [toReal_channelOutputPMF_apply, Fin.sum_univ_two]
  fin_cases y <;> simp [add_comm]

private lemma toReal_channelOutputPMF_mul_div (p : PMF (Fin 2))
    (W : DiscreteChannel (Fin 2) (Fin 2)) (y : Fin 2) :
    (channelOutputPMF p W y).toReal *
        (((p (1 - y)).toReal * (W (1 - y) y).toReal) / (channelOutputPMF p W y).toReal) =
      (p (1 - y)).toReal * (W (1 - y) y).toReal := by
  rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := channelOutputPMF p W y)) with hq0 | hq_pos
  · have hqy := toReal_channelOutputPMF_fin2 p W y
    have h1 : 0 ≤ (p y).toReal * (W y y).toReal := by positivity
    have h2 : 0 ≤ (p (1 - y)).toReal * (W (1 - y) y).toReal := by positivity
    have hb0 : (p (1 - y)).toReal * (W (1 - y) y).toReal = 0 := by linarith
    simp [← hq0, hb0]
  · exact mul_div_cancel₀ _ hq_pos.ne'

private lemma fin2_channelMutualInfoNat_eq_binEntropy_sub (p : PMF (Fin 2))
    (W : DiscreteChannel (Fin 2) (Fin 2)) :
    channelMutualInfoNat p W =
      Real.binEntropy (p 1).toReal -
        (pmfShannonEntropyReal (channelJointPMF p W) -
          pmfShannonEntropyReal (channelOutputPMF p W)) := by
  rw [channelMutualInfoNat_eq_sub_pmfShannonEntropyReal, pmfShannonEntropyReal_channelJointPMF,
    pmfShannonEntropyReal_fin2 p]
  ring

private lemma fin2_cond_joint_sub_output (p : PMF (Fin 2))
    (W : DiscreteChannel (Fin 2) (Fin 2)) :
    let q := channelOutputPMF p W
    let α : Fin 2 → ℝ := fun y ↦ ((p (1 - y)).toReal * (W (1 - y) y).toReal) / (q y).toReal
    pmfShannonEntropyReal (channelJointPMF p W) - pmfShannonEntropyReal q =
      ∑ y : Fin 2, (q y).toReal * Real.binEntropy (α y) := by
  intro q α
  have hjoint : pmfShannonEntropyReal (channelJointPMF p W) =
      ∑ y : Fin 2, (Real.negMulLog ((p y).toReal * (W y y).toReal) +
        Real.negMulLog ((p (1 - y)).toReal * (W (1 - y) y).toReal)) := by
    rw [pmfShannonEntropyReal_def, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    simp_rw [channelJointPMF_apply, ENNReal.toReal_mul]
    fin_cases y <;> simp [Fin.sum_univ_two, add_comm]
  have hterm (y : Fin 2) :
      Real.negMulLog ((p y).toReal * (W y y).toReal) +
          Real.negMulLog ((p (1 - y)).toReal * (W (1 - y) y).toReal) =
        Real.negMulLog (q y).toReal + (q y).toReal * Real.binEntropy (α y) := by
    have hqy := toReal_channelOutputPMF_fin2 p W y
    have ha_eq : (p (1 - y)).toReal * (W (1 - y) y).toReal = (q y).toReal * α y :=
      (toReal_channelOutputPMF_mul_div p W y).symm
    have h1 : 0 ≤ (p y).toReal * (W y y).toReal := by positivity
    have h2 : 0 ≤ (p (1 - y)).toReal * (W (1 - y) y).toReal := by positivity
    rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := q y)) with hq0 | hq_pos
    · have ha0 : (p y).toReal * (W y y).toReal = 0 := by linarith
      have hb0 : (p (1 - y)).toReal * (W (1 - y) y).toReal = 0 := by linarith
      simp [← hq0, ha0, hb0]
    · rw [show (p y).toReal * (W y y).toReal = (q y).toReal * (1 - α y) by linarith, ha_eq,
        Real.negMulLog_mul, Real.negMulLog_mul, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
      ring
  rw [hjoint, pmfShannonEntropyReal_def]
  simp_rw [hterm, Finset.sum_add_distrib]
  ring

/-- **Information-theoretic converse for binary sources under Hamming distortion**: for any
`p : PMF (Fin 2)` and any channel `W : DiscreteChannel (Fin 2) (Fin 2)` with expected Hamming
distortion at most `D ∈ [0, 1 / 2]`,
`Real.binEntropy (p 1).toReal - Real.binEntropy D ≤ channelMutualInfoNat p W`. -/
theorem channelMutualInfoNat_ge_sub_binEntropy_hamming_fin2 (p : PMF (Fin 2))
    {W : DiscreteChannel (Fin 2) (Fin 2)} {D : ℝ} (hD0 : 0 ≤ D) (hD1 : D ≤ 1 / 2)
    (hW : expectedDistortion p W (hammingDistortion (Fin 2)) ≤ D) :
    Real.binEntropy (p 1).toReal - Real.binEntropy D ≤ channelMutualInfoNat p W := by
  let q := channelOutputPMF p W
  let α : Fin 2 → ℝ := fun y ↦ ((p (1 - y)).toReal * (W (1 - y) y).toReal) / (q y).toReal
  have hα_mem (y : Fin 2) : α y ∈ Set.Icc (0 : ℝ) 1 := by
    have hqy := toReal_channelOutputPMF_fin2 p W y
    have h1 : 0 ≤ (p (1 - y)).toReal * (W (1 - y) y).toReal := by positivity
    have h2 : 0 ≤ (p y).toReal * (W y y).toReal := by positivity
    exact ⟨div_nonneg h1 ENNReal.toReal_nonneg,
      div_le_one_of_le₀ (by linarith) ENNReal.toReal_nonneg⟩
  let δ : ℝ := ∑ y : Fin 2, (q y).toReal * α y
  have hδ_eq : δ = expectedDistortion p W (hammingDistortion (Fin 2)) := by
    dsimp only [δ, q, α]
    simp_rw [toReal_channelOutputPMF_mul_div p W, Fin.sum_univ_two,
      expectedDistortion_hamming_fin2]
    norm_num
    ring
  have hδ_le_D : δ ≤ D := hδ_eq ▸ hW
  have hδ_nn : 0 ≤ δ := Finset.sum_nonneg fun y _ ↦ mul_nonneg ENNReal.toReal_nonneg (hα_mem y).1
  have hconc : (∑ y : Fin 2, (q y).toReal * Real.binEntropy (α y)) ≤ Real.binEntropy δ := by
    have hsum_q := q.sum_toReal_eq_one
    rw [Fin.sum_univ_two] at hsum_q
    simpa [smul_eq_mul, δ, Fin.sum_univ_two] using Real.strictConcave_binEntropy.concaveOn.2
      (hα_mem 0) (hα_mem 1) ENNReal.toReal_nonneg ENNReal.toReal_nonneg hsum_q
  have hcond_xy : pmfShannonEntropyReal (channelJointPMF p W) - pmfShannonEntropyReal q ≤
      Real.binEntropy D := (fin2_cond_joint_sub_output p W).symm ▸
    hconc.trans (Real.binEntropy_strictMonoOn.monotoneOn
      ⟨hδ_nn, hδ_le_D.trans (by linarith)⟩ ⟨hD0, by linarith⟩ hδ_le_D)
  rw [fin2_channelMutualInfoNat_eq_binEntropy_sub]
  linarith

/-- **Shannon's binary Bernoulli rate-distortion formula in the nontrivial regime**: for any
`p : PMF (Fin 2)` and `0 ≤ D < 1 / 2` with `D ≤ (p 1).toReal ≤ 1 - D`,
`rateDistortion p (hammingDistortion (Fin 2)) D = Real.binEntropy (p 1).toReal - Real.binEntropy D`.
-/
theorem rateDistortion_hamming_fin2_eq (p : PMF (Fin 2)) {D : ℝ} (hD0 : 0 ≤ D) (hD1 : D < 1 / 2)
    (hp0 : D ≤ (p 1).toReal) (hp1 : (p 1).toReal ≤ 1 - D) :
    rateDistortion p (hammingDistortion (Fin 2)) D =
      Real.binEntropy (p 1).toReal - Real.binEntropy D := by
  -- Step 1: Handle the zero-distortion boundary `D = 0`.
  rcases eq_or_lt_of_le hD0 with rfl | hD_pos
  · simp [rateDistortion_hamming_fin2_zero_eq, pmfShannonEntropyReal_fin2]
  -- Step 2: Construct the backward binary symmetric weights `qfun * dfun` and test channel `W`.
  have hsum_p := sum_fin2_toReal p
  have hp_zero : (p 0).toReal = 1 - (p 1).toReal := by linarith
  have h1_2D : 0 < 1 - 2 * D := by linarith
  have hp0_pos : 0 < (p 0).toReal := by linarith
  have hp1_pos : 0 < (p 1).toReal := by linarith
  let q₁ : ℝ := ((p 1).toReal - D) / (1 - 2 * D)
  let q₀ : ℝ := 1 - q₁
  let qfun : Fin 2 → ℝ := fun y ↦ if y = 0 then q₀ else q₁
  let dfun : Fin 2 → Fin 2 → ℝ := fun x y ↦ if x = y then 1 - D else D
  have hq₁_nn : 0 ≤ q₁ := div_nonneg (by linarith) h1_2D.le
  have hq₁_le : q₁ ≤ 1 := (div_le_one h1_2D).mpr (by linarith)
  have hq₀_nn : 0 ≤ q₀ := sub_nonneg.mpr hq₁_le
  have hqfun_nn (y : Fin 2) : 0 ≤ qfun y := by fin_cases y <;> simpa [qfun]
  have hdfun_nn (x y : Fin 2) : 0 ≤ dfun x y := by
    fin_cases x <;> fin_cases y <;> simp [dfun] <;> linarith
  have hq₁_mul : q₁ * (1 - 2 * D) = (p 1).toReal - D := div_mul_cancel₀ _ h1_2D.ne'
  have hrow_sum (x : Fin 2) : ∑ y : Fin 2, qfun y * dfun x y = (p x).toReal := by
    fin_cases x <;> simp [Fin.sum_univ_two, qfun, dfun, q₀] <;> linarith
  let W : DiscreteChannel (Fin 2) (Fin 2) := fun x ↦
    PMF.ofFintype (fun y ↦ ENNReal.ofReal (qfun y * dfun x y / (p x).toReal)) (by
      have hx_pos : 0 < (p x).toReal := by fin_cases x <;> assumption
      rw [← ENNReal.ofReal_sum_of_nonneg (fun y _ ↦
        div_nonneg (mul_nonneg (hqfun_nn y) (hdfun_nn x y)) hx_pos.le)]
      rw [← Finset.sum_div, hrow_sum x, div_self hx_pos.ne', ENNReal.ofReal_one])
  -- Step 3: Verify distortion feasibility and output marginal `channelOutputPMF p W = qfun`.
  have hW_toReal (x y : Fin 2) : (W x y).toReal = qfun y * dfun x y / (p x).toReal := by
    have hx_pos : 0 < (p x).toReal := by fin_cases x <;> assumption
    exact ENNReal.toReal_ofReal (div_nonneg (mul_nonneg (hqfun_nn y) (hdfun_nn x y)) hx_pos.le)
  have hpW_mul (x y : Fin 2) : (p x).toReal * (W x y).toReal = qfun y * dfun x y := by
    have hx_pos : 0 < (p x).toReal := by fin_cases x <;> assumption
    rw [hW_toReal, mul_div_cancel₀ _ hx_pos.ne']
  have hdist : expectedDistortion p W (hammingDistortion (Fin 2)) = D := by
    rw [expectedDistortion_hamming_fin2, hpW_mul, hpW_mul]
    simp [dfun, qfun, q₀]
    ring
  have hW_feas : W ∈ rdFeasibleChannels p (hammingDistortion (Fin 2)) D := by
    rw [mem_rdFeasibleChannels_iff, hdist]
  have hout (y : Fin 2) : (channelOutputPMF p W y).toReal = qfun y := by
    rw [toReal_channelOutputPMF_apply, Fin.sum_univ_two, hpW_mul, hpW_mul]
    fin_cases y <;> simp [dfun] <;> ring
  -- Step 4: Evaluate `channelMutualInfoNat p W` and combine with the converse lower bound.
  have hcond_W : pmfShannonEntropyReal (channelJointPMF p W) -
      pmfShannonEntropyReal (channelOutputPMF p W) = Real.binEntropy D := by
    rw [fin2_cond_joint_sub_output p W]
    have hterm (y : Fin 2) :
        (channelOutputPMF p W y).toReal *
            Real.binEntropy (((p (1 - y)).toReal * (W (1 - y) y).toReal) /
              (channelOutputPMF p W y).toReal) =
          qfun y * Real.binEntropy D := by
      rw [hout y, hpW_mul]
      have hflip : dfun (1 - y) y = D := by fin_cases y <;> simp [dfun]
      rw [hflip]
      rcases eq_or_ne (qfun y) 0 with hqy0 | hqy_ne
      · simp [hqy0]
      · rw [mul_div_cancel_left₀ _ hqy_ne]
    simp_rw [hterm, Fin.sum_univ_two]
    simp [qfun, q₀]
    ring
  have hmi_W : channelMutualInfoNat p W = Real.binEntropy (p 1).toReal - Real.binEntropy D := by
    rw [fin2_channelMutualInfoNat_eq_binEntropy_sub, hcond_W]
  refine le_antisymm ((rateDistortion_le_of_mem_rdFeasibleChannels hW_feas).trans_eq hmi_W) ?_
  rw [rateDistortion_def]
  refine le_csInf ⟨_, W, hW_feas, rfl⟩ ?_
  rintro _ ⟨W', hW', rfl⟩
  exact channelMutualInfoNat_ge_sub_binEntropy_hamming_fin2 p hD_pos.le hD1.le hW'

/-- **Shannon's complete binary Bernoulli rate-distortion formula on `[0, 1 / 2]`**: for any
binary source `p : PMF (Fin 2)` and distortion threshold `0 ≤ D ≤ 1 / 2`,
`rateDistortion p (hammingDistortion (Fin 2)) D =
  max 0 (Real.binEntropy (p 1).toReal - Real.binEntropy D)`. -/
theorem rateDistortion_hamming_fin2_eq_max (p : PMF (Fin 2)) {D : ℝ} (hD0 : 0 ≤ D)
    (hD1 : D ≤ 1 / 2) :
    rateDistortion p (hammingDistortion (Fin 2)) D =
      max 0 (Real.binEntropy (p 1).toReal - Real.binEntropy D) := by
  -- Step 1: Handle the boundary `D = 1 / 2`.
  rcases hD1.eq_or_lt with rfl | hD_lt
  · have hhalf : Real.binEntropy (1 / 2 : ℝ) = Real.log 2 := by simp
    have hle : Real.binEntropy (p 1).toReal - Real.binEntropy (1 / 2 : ℝ) ≤ 0 := by
      linarith [Real.binEntropy_le_log_two (p := (p 1).toReal)]
    rw [rateDistortion_hamming_fin2_eq_zero_of_half_le p le_rfl, max_eq_left hle]
  -- Step 2: Handle the zero-rate threshold cases `(p 1).toReal ≤ D` and `(p 0).toReal ≤ D`.
  have hsum_p := sum_fin2_toReal p
  by_cases hp_low : (p 1).toReal ≤ D
  · have hmono : Real.binEntropy (p 1).toReal ≤ Real.binEntropy D :=
      Real.binEntropy_strictMonoOn.monotoneOn ⟨ENNReal.toReal_nonneg, by linarith⟩
        ⟨hD0, by linarith⟩ hp_low
    rw [rateDistortion_hamming_fin2_eq_zero_of_le p (Or.inl hp_low),
      max_eq_left (sub_nonpos.mpr hmono)]
  by_cases hp_high : (p 0).toReal ≤ D
  · have hmono : Real.binEntropy (p 0).toReal ≤ Real.binEntropy D :=
      Real.binEntropy_strictMonoOn.monotoneOn ⟨ENNReal.toReal_nonneg, by linarith⟩
        ⟨hD0, by linarith⟩ hp_high
    have hsym : Real.binEntropy (p 1).toReal = Real.binEntropy (p 0).toReal := by
      rw [show (p 1).toReal = 1 - (p 0).toReal by linarith, Real.binEntropy_one_sub]
    rw [rateDistortion_hamming_fin2_eq_zero_of_le p (Or.inr hp_high), hsym,
      max_eq_left (sub_nonpos.mpr hmono)]
  -- Step 3: Apply the interior formula when `D ≤ (p 1).toReal ≤ 1 - D`.
  have hp0 : D ≤ (p 1).toReal := le_of_not_ge hp_low
  have hp1 : (p 1).toReal ≤ 1 - D := by linarith
  have hEq := rateDistortion_hamming_fin2_eq p hD0 hD_lt hp0 hp1
  have hfeas : (fun x : Fin 2 ↦ PMF.pure x) ∈
      rdFeasibleChannels p (hammingDistortion (Fin 2)) D := by
    rw [mem_rdFeasibleChannels_iff, expectedDistortion_idChannel]
    simpa [hammingDistortion_self] using hD0
  have hnn : 0 ≤ Real.binEntropy (p 1).toReal - Real.binEntropy D :=
    hEq ▸ rateDistortion_nonneg ⟨_, hfeas⟩
  rw [hEq, max_eq_right hnn]

end BinaryRateDistortion

/-! ### Derivative and secant bounds for `Real.binEntropy` -/

section BinaryEntropyBounds

private lemma deriv_binEntropy_eq_log_div {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    deriv Real.binEntropy x = Real.log ((1 - x) / x) := by
  rw [Real.deriv_binEntropy, Real.log_div (sub_pos.mpr hx1).ne' hx0.ne']

private lemma differentiableOn_binEntropy_interior_Icc {a b : ℝ} (ha : 0 < a) (hb : b < 1) :
    DifferentiableOn ℝ Real.binEntropy (interior (Set.Icc a b)) := by
  intro x hx
  rw [interior_Icc] at hx
  exact (Real.differentiableAt_binEntropy (ha.trans hx.1).ne'
    (hx.2.trans hb).ne).differentiableWithinAt

/-- Lower derivative bound for `Real.binEntropy` on `[a, b] ⊂ (0, 1)`:
`Real.log ((1 - b) / b) ≤ deriv Real.binEntropy x` for all `x ∈ [a, b]`. -/
theorem deriv_binEntropy_ge_of_mem_Icc {a b x : ℝ} (ha : 0 < a) (hb : b < 1)
    (hax : a ≤ x) (hxb : x ≤ b) :
    Real.log ((1 - b) / b) ≤ deriv Real.binEntropy x := by
  have hx0 : 0 < x := ha.trans_le hax
  have hx1 : x < 1 := hxb.trans_lt hb
  have hb0 : 0 < b := ha.trans_le (hax.trans hxb)
  rw [deriv_binEntropy_eq_log_div hx0 hx1]
  refine Real.log_le_log (div_pos (sub_pos.mpr hb) hb0) ?_
  rw [div_le_div_iff₀ hb0 hx0]
  nlinarith

/-- Upper derivative bound for `Real.binEntropy` on `[a, b] ⊂ (0, 1)`:
`deriv Real.binEntropy x ≤ Real.log ((1 - a) / a)` for all `x ∈ [a, b]`. -/
theorem deriv_binEntropy_le_of_mem_Icc {a b x : ℝ} (ha : 0 < a) (hb : b < 1)
    (hax : a ≤ x) (hxb : x ≤ b) :
    deriv Real.binEntropy x ≤ Real.log ((1 - a) / a) := by
  have hx0 : 0 < x := ha.trans_le hax
  have hx1 : x < 1 := hxb.trans_lt hb
  rw [deriv_binEntropy_eq_log_div hx0 hx1]
  refine Real.log_le_log (div_pos (sub_pos.mpr hx1) hx0) ?_
  rw [div_le_div_iff₀ hx0 ha]
  nlinarith

/-- Lower secant bound for `Real.binEntropy` on `[a, b] ⊂ (0, 1 / 2)`:
`(q - p) * Real.log ((1 - b) / b) ≤ Real.binEntropy q - Real.binEntropy p`
whenever `0 < a ≤ p ≤ q ≤ b < 1 / 2`. -/
theorem binEntropy_sub_ge_of_mem_Icc {a b p q : ℝ} (ha : 0 < a) (hb : b < 1 / 2)
    (hp : a ≤ p) (hpq : p ≤ q) (hq : q ≤ b) :
    (q - p) * Real.log ((1 - b) / b) ≤ Real.binEntropy q - Real.binEntropy p := by
  have hb1 : b < 1 := hb.trans (by norm_num)
  have hderiv : ∀ x ∈ interior (Set.Icc a b),
      Real.log ((1 - b) / b) ≤ deriv Real.binEntropy x := fun x hx ↦ by
    rw [interior_Icc] at hx
    exact deriv_binEntropy_ge_of_mem_Icc ha hb1 hx.1.le hx.2.le
  have hres := (convex_Icc a b).mul_sub_le_image_sub_of_le_deriv
    Real.binEntropy_continuous.continuousOn
    (differentiableOn_binEntropy_interior_Icc ha hb1) hderiv p
    ⟨hp, hpq.trans hq⟩ q ⟨hp.trans hpq, hq⟩ hpq
  rwa [mul_comm] at hres

/-- Upper secant bound for `Real.binEntropy` on `[a, b] ⊂ (0, 1 / 2)`:
`Real.binEntropy q - Real.binEntropy p ≤ (q - p) * Real.log ((1 - a) / a)`
whenever `0 < a ≤ p ≤ q ≤ b < 1 / 2`. -/
theorem binEntropy_sub_le_of_mem_Icc {a b p q : ℝ} (ha : 0 < a) (hb : b < 1 / 2)
    (hp : a ≤ p) (hpq : p ≤ q) (hq : q ≤ b) :
    Real.binEntropy q - Real.binEntropy p ≤ (q - p) * Real.log ((1 - a) / a) := by
  have hb1 : b < 1 := hb.trans (by norm_num)
  have hderiv : ∀ x ∈ interior (Set.Icc a b),
      deriv Real.binEntropy x ≤ Real.log ((1 - a) / a) := fun x hx ↦ by
    rw [interior_Icc] at hx
    exact deriv_binEntropy_le_of_mem_Icc ha hb1 hx.1.le hx.2.le
  have hres := (convex_Icc a b).image_sub_le_mul_sub_of_deriv_le
    Real.binEntropy_continuous.continuousOn
    (differentiableOn_binEntropy_interior_Icc ha hb1) hderiv p
    ⟨hp, hpq.trans hq⟩ q ⟨hp.trans hpq, hq⟩ hpq
  rwa [mul_comm] at hres

end BinaryEntropyBounds

end InformationTheory

end
