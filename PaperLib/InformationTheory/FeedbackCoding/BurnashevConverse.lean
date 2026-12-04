module

public import PaperLib.InformationTheory.FeedbackCoding.BscFeedbackFano

import PaperLib.InformationTheory.KullbackLeibler.JointConvexity
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import TauCeti.InformationTheory.KullbackLeibler.ChainRule
import TauCeti.InformationTheory.KullbackLeibler.Variational

/-!
# Burnashev's Variable-Length BSC(p) Feedback Converse

This module proves Burnashev's non-asymptotic variable-length converse bound for coding over a
binary symmetric channel $\mathrm{BSC}(p)$ with noiseless feedback, following Burnashev (1976),
*Data transmission over a discrete channel with feedback. Random transmission time*, *Problemy
Peredachi Informatsii* 12(4), 10–30, and Berlin, Nakiboğlu, Rimoldi, and Telatar (2009), *A simple
converse of Burnashev's reliability function*, *IEEE Trans. Inf. Theory* 55(9), 4074–4080, under
standard Lean axioms.

## Main declarations

* `InformationTheory.BscFeedbackCode.burnashev_expectedLength_gt`: Burnashev's strict two-phase
  lower bound on `C.expectedLength p` for every randomized $\mathrm{BSC}(p)$ feedback code `C` over
  $n \ge 2$ messages with $p \in (0, 1/2)$ and finite expected length.
* `InformationTheory.uncodedBscFeedbackTwo_burnashev_witness`: interior non-vacuity witness at
  $p = 1/4$ on `InformationTheory.uncodedBscFeedbackTwo`.
* `InformationTheory.uncodedBscFeedbackTwo_noiseless_rate_witness`: noiseless-rate sharpness
  witness at $p = 0$ on `InformationTheory.uncodedBscFeedbackTwo`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal unitInterval

namespace InformationTheory

/-! ### Binary KL Chain Rule, BSC Mixture Convexity, and Variational Tangent Bound -/

section BinaryKLChain

private lemma bernoulliMeasure_bool_lintegral (u : unitInterval) (f : Bool → ℝ≥0∞) :
    ∫⁻ b, f b ∂(bernoulliMeasure true false u) =
      (unitInterval.toNNReal u : ℝ≥0∞) * f true +
        (unitInterval.toNNReal (unitInterval.symm u) : ℝ≥0∞) * f false := by
  rw [bernoulliMeasure_def, lintegral_add_measure, lintegral_smul_measure,
    lintegral_smul_measure, lintegral_dirac, lintegral_dirac]
  simp only [ENNReal.smul_def, smul_eq_mul]

private lemma bernoulliMeasure_bool_of_real_true {μ : Measure Bool} [IsProbabilityMeasure μ]
    {u : unitInterval} (hu : μ.real {true} = (u : ℝ)) :
    μ = bernoulliMeasure true false u := by
  refine eq_bernoulliMeasure ?_ ?_ ?_ ?_
  · intro s _ ht hf
    rw [(Set.eq_univ_iff_forall (s := s)).mpr fun b ↦ by cases b <;> assumption, measure_univ]
  · intro s _ ht hf
    have hst : s = {true} := Set.ext fun b ↦ by cases b <;> simp [ht, hf]
    rw [hst, ← ENNReal.ofReal_toReal (measure_ne_top μ {true}), ← measureReal_def, hu]
    exact ENNReal.ofReal_eq_coe_nnreal u.2.1
  · intro s _ ht hf
    have hsf : s = {true}ᶜ := Set.ext fun b ↦ by cases b <;> simp [ht, hf]
    have h1 : μ {true} = ENNReal.ofReal (u : ℝ) := by
      rw [← ENNReal.ofReal_toReal (measure_ne_top μ {true}), ← measureReal_def, hu]
    rw [hsf, prob_compl_eq_one_sub (measurableSet_singleton true), h1, ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_sub _ u.2.1, ← unitInterval.coe_symm_eq]
    exact ENNReal.ofReal_eq_coe_nnreal (unitInterval.symm u).2.1
  · intro s _ ht hf
    rw [(Set.eq_empty_iff_forall_notMem (s := s)).mpr fun b ↦ by cases b <;> assumption,
      measure_empty]

private lemma binaryKL_mix_le (u₁ v₁ : unitInterval) (u₂ v₂ : Bool → unitInterval)
    (uMix vMix : unitInterval)
    (hu : (uMix : ℝ) = (u₁ : ℝ) * (u₂ true : ℝ) + (1 - (u₁ : ℝ)) * (u₂ false : ℝ))
    (hv : (vMix : ℝ) = (v₁ : ℝ) * (v₂ true : ℝ) + (1 - (v₁ : ℝ)) * (v₂ false : ℝ)) :
    binaryKL uMix vMix ≤
      binaryKL u₁ v₁ +
        (unitInterval.toNNReal u₁ : ℝ≥0∞) * binaryKL (u₂ true) (v₂ true) +
        (unitInterval.toNNReal (unitInterval.symm u₁) : ℝ≥0∞) * binaryKL (u₂ false) (v₂ false) := by
  let μ₁ := bernoulliMeasure true false u₁
  let ν₁ := bernoulliMeasure true false v₁
  let κU : Kernel Bool Bool := Kernel.ofFunOfCountable fun b ↦ bernoulliMeasure true false (u₂ b)
  let κV : Kernel Bool Bool := Kernel.ofFunOfCountable fun b ↦ bernoulliMeasure true false (v₂ b)
  have hκU : IsMarkovKernel κU :=
    ⟨fun b ↦ show IsProbabilityMeasure (bernoulliMeasure true false (u₂ b)) from inferInstance⟩
  have hκV : IsMarkovKernel κV :=
    ⟨fun b ↦ show IsProbabilityMeasure (bernoulliMeasure true false (v₂ b)) from inferInstance⟩
  have hPμ : IsProbabilityMeasure (μ₁ ⊗ₘ κU) := ⟨by rw [Measure.compProd_apply_univ, measure_univ]⟩
  have hPν : IsProbabilityMeasure (ν₁ ⊗ₘ κV) := ⟨by rw [Measure.compProd_apply_univ, measure_univ]⟩
  have hPμ_snd : IsProbabilityMeasure ((μ₁ ⊗ₘ κU).map Prod.snd) :=
    (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).mpr inferInstance
  have hPν_snd : IsProbabilityMeasure ((ν₁ ⊗ₘ κV).map Prod.snd) :=
    (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).mpr inferInstance
  have hreal_mix (w₀ : unitInterval) (w : Bool → unitInterval) (κ : Kernel Bool Bool)
      [IsMarkovKernel κ] (hκ : ∀ b, κ b = bernoulliMeasure true false (w b)) :
      (((bernoulliMeasure true false w₀) ⊗ₘ κ).map Prod.snd).real {true} =
        (w₀ : ℝ) * (w true : ℝ) + (1 - (w₀ : ℝ)) * (w false : ℝ) := by
    have hset : (Prod.snd : Bool × Bool → Bool) ⁻¹' {true} = Set.univ ×ˢ {true} := by
      ext ⟨a, b⟩; simp
    rw [measureReal_def, Measure.map_apply measurable_snd (measurableSet_singleton true), hset,
      Measure.compProd_apply_prod MeasurableSet.univ (measurableSet_singleton true),
      setLIntegral_univ, bernoulliMeasure_bool_lintegral, hκ true, hκ false,
      bernoulliMeasure_apply_of_mem_of_notMem _ (measurableSet_singleton true) rfl (by simp),
      bernoulliMeasure_apply_of_mem_of_notMem _ (measurableSet_singleton true) rfl (by simp),
      ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.coe_ne_top)
        (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.coe_ne_top),
      ENNReal.toReal_mul, ENNReal.toReal_mul]
    simp [unitInterval.coe_symm_eq]
  have hmapU : (μ₁ ⊗ₘ κU).map Prod.snd = bernoulliMeasure true false uMix :=
    bernoulliMeasure_bool_of_real_true (by rw [hreal_mix u₁ u₂ κU (fun _ ↦ rfl), hu])
  have hmapV : (ν₁ ⊗ₘ κV).map Prod.snd = bernoulliMeasure true false vMix :=
    bernoulliMeasure_bool_of_real_true (by rw [hreal_mix v₁ v₂ κV (fun _ ↦ rfl), hv])
  have hchain := TauCeti.klDiv_compProd_eq_add_lintegral (μ := μ₁) (ν := ν₁) (κ := κU) (η := κV)
  have hdp := klDiv_map_le (μ₁ ⊗ₘ κU) (ν₁ ⊗ₘ κV) measurable_snd
  rw [hmapU, hmapV] at hdp
  have hU (b : Bool) : κU b = bernoulliMeasure true false (u₂ b) := rfl
  have hV (b : Bool) : κV b = bernoulliMeasure true false (v₂ b) := rfl
  have hcongr : ∫⁻ b, klDiv (κU b) (κV b) ∂μ₁ =
      (unitInterval.toNNReal u₁ : ℝ≥0∞) * binaryKL (u₂ true) (v₂ true) +
        (unitInterval.toNNReal (unitInterval.symm u₁) : ℝ≥0∞) *
          binaryKL (u₂ false) (v₂ false) := by
    rw [bernoulliMeasure_bool_lintegral, hU, hV, hU, hV, ← binaryKL_def, ← binaryKL_def]
  rw [binaryKL_def]
  refine hdp.trans_eq ?_
  rw [hchain, ← binaryKL_def, hcongr, add_assoc]

private lemma binaryKL_bscLh_convex_le {n : ℕ} (p : unitInterval) {qAlt : Fin n → ℝ}
    (hq : IsBscSimplex qAlt) (x : Fin n → Bool) (m₁ : Fin n) :
    binaryKL
        ⟨bscLh p (x m₁) true, bscLh_nonneg p _ _, bscLh_le_one p _ _⟩
        ⟨bscBayesWeight p qAlt x true, bscBayesWeight_nonneg p hq x _,
          bscBayesWeight_le_one p hq x _⟩ ≤
      binaryKL p (unitInterval.symm p) := by
  let γ : ℝ := ∑ m : Fin n, if x m = true then qAlt m else 0
  have hγ_nn : 0 ≤ γ := Finset.sum_nonneg fun m _ ↦ by
    split_ifs <;> [exact hq.nonneg m; exact le_rfl]
  have hγ_le : γ ≤ 1 :=
    (Finset.sum_le_sum fun m _ ↦ by split_ifs <;> [exact le_rfl; exact hq.nonneg m]).trans_eq
      hq.sum_eq_one
  have hcomp : (∑ m : Fin n, if x m = false then qAlt m else 0) = 1 - γ := by
    have hadd : (∑ m : Fin n, if x m = true then qAlt m else 0) +
        (∑ m : Fin n, if x m = false then qAlt m else 0) = ∑ m : Fin n, qAlt m := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun m _ ↦ by cases x m <;> simp
    linarith [hq.sum_eq_one]
  let a : ℝ≥0 := ⟨γ, hγ_nn⟩
  let b : ℝ≥0 := ⟨1 - γ, sub_nonneg.mpr hγ_le⟩
  have hab : a + b = 1 := NNReal.coe_injective (by change γ + (1 - γ) = 1; ring)
  let νMix : Measure Bool :=
    a • bernoulliMeasure true false (unitInterval.symm p) + b • bernoulliMeasure true false p
  have hνMix : IsProbabilityMeasure νMix := ⟨by simp [νMix, ← ENNReal.coe_add, hab]⟩
  have hν_real : νMix.real {true} = bscBayesWeight p qAlt x true := by
    have hbw : bscBayesWeight p qAlt x true = γ * (1 - (p : ℝ)) + (1 - γ) * (p : ℝ) := by
      rw [bscBayesWeight_def, ← hcomp, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun m _ ↦ by cases x m <;> simp [bscLh_def]
    rw [hbw, measureReal_def, add_apply, smul_apply, smul_apply, ENNReal.smul_def, ENNReal.smul_def,
      smul_eq_mul, smul_eq_mul,
      bernoulliMeasure_apply_of_mem_of_notMem _ (measurableSet_singleton true) rfl (by simp),
      bernoulliMeasure_apply_of_mem_of_notMem _ (measurableSet_singleton true) rfl (by simp),
      ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.coe_ne_top)
        (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.coe_ne_top),
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.coe_toReal a, ENNReal.coe_toReal b]
    simp [unitInterval.coe_symm_eq]; rfl
  have hν_eq : νMix = bernoulliMeasure true false ⟨bscBayesWeight p qAlt x true,
      bscBayesWeight_nonneg p hq x _, bscBayesWeight_le_one p hq x _⟩ :=
    bernoulliMeasure_bool_of_real_true hν_real
  have ha_le : (a : ℝ≥0∞) ≤ 1 := ENNReal.coe_le_one_iff.mpr (NNReal.coe_le_coe.mp hγ_le)
  have hb_le : (b : ℝ≥0∞) ≤ 1 :=
    ENNReal.coe_le_one_iff.mpr (NNReal.coe_le_coe.mp (by change 1 - γ ≤ 1; linarith))
  cases hxm : x m₁
  · rw [show (⟨bscLh p false true, bscLh_nonneg p _ _, bscLh_le_one p _ _⟩ : unitInterval) = p
        from Subtype.ext (by simp [bscLh_def]), binaryKL_def, ← hν_eq]
    refine (klDiv_smul_add_smul_right_le hab).trans ?_
    simpa [← binaryKL_def] using mul_le_mul_of_nonneg_right ha_le bot_le
  · have hsymm : klDiv (bernoulliMeasure true false (unitInterval.symm p))
        (bernoulliMeasure true false p) = binaryKL p (unitInterval.symm p) := by
      have h := binaryKL_symm p (unitInterval.symm p)
      rw [unitInterval.symm_symm] at h; simpa only [binaryKL_def] using h
    rw [show (⟨bscLh p true true, bscLh_nonneg p _ _, bscLh_le_one p _ _⟩ : unitInterval) =
        unitInterval.symm p from Subtype.ext (by simp [unitInterval.coe_symm_eq]),
      binaryKL_def, ← hν_eq]
    refine (klDiv_smul_add_smul_right_le hab).trans ?_
    simpa [hsymm] using mul_le_mul_of_nonneg_right hb_le bot_le

private lemma binaryKL_tangent_le {u v : unitInterval} {θ R : ℝ} (hθ₀ : 0 < θ) (hR : 0 ≤ R)
    (hkl : binaryKL u v ≤ ENNReal.ofReal R) :
    (u : ℝ) * Real.log (1 / θ) - (v : ℝ) / θ ≤ R := by
  let t := Real.log (1 / θ)
  have hvar := TauCeti.ofReal_mul_measureReal_sub_le_klDiv
    (μ := bernoulliMeasure true false u) (ν := bernoulliMeasure true false v) (s := {true}) t
  rw [bernoulliMeasure_real_apply_of_mem_of_notMem _ (measurableSet_singleton true) rfl (by simp),
    bernoulliMeasure_real_apply_of_mem_of_notMem _ (measurableSet_singleton true) rfl (by simp),
    ← binaryKL_def] at hvar
  have hreal := (ENNReal.ofReal_le_ofReal_iff hR).mp (hvar.trans hkl)
  rw [Real.exp_log (div_pos one_pos hθ₀)] at hreal
  linarith [v.2.1, show t * (u : ℝ) - (1 / θ - 1) * (v : ℝ) =
    (u : ℝ) * Real.log (1 / θ) - (v : ℝ) / θ + (v : ℝ) by dsimp only [t]; ring]

end BinaryKLChain

/-! ### Deterministic Hypothesis Testing Along the Continuation Tree -/

section HypothesisTesting

private def diracSimplex {n : ℕ} (m₁ : Fin n) : Fin n → ℝ := fun m ↦ if m = m₁ then 1 else 0

private lemma isBscSimplex_diracSimplex {n : ℕ} (m₁ : Fin n) :
    IsBscSimplex (diracSimplex m₁) := (isBscSimplex_iff (diracSimplex m₁)).mpr
  ⟨fun m ↦ by dsimp only [diracSimplex]; split_ifs <;> norm_num, by simp [diracSimplex]⟩

private lemma isBscFiniteOnSupport_diracSimplex {n : ℕ} {W : Type*} {p : unitInterval}
    {C₀ : DetBscFeedbackCode n W} {m₁ : Fin n}
    (hfin : ∫⁻ z, (C₀.stoppingTime m₁ z : ℝ≥0∞) ∂(bscNoiseMeasure p) ≠ ⊤) :
    IsBscFiniteOnSupport p C₀ (diracSimplex m₁) :=
  (isBscFiniteOnSupport_iff p C₀ (diracSimplex m₁)).mpr fun m hm ↦ by
    by_cases hmm : m = m₁
    · subst hmm; exact hfin
    · simp [diracSimplex, hmm] at hm

private lemma msg_stoppingTime_step {n : ℕ} [NeZero n] {W : Type*} {p : unitInterval}
    (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1 / 2)
    (C₀ : DetBscFeedbackCode n W) (h0 : C₀.initDecide = none) (m₁ : Fin n)
    (hfin : ∫⁻ z, (C₀.stoppingTime m₁ z : ℝ≥0∞) ∂(bscNoiseMeasure p) ≠ ⊤) :
    (∀ b : Bool,
      ∫⁻ z, ((C₀.stepChild b).stoppingTime m₁ z : ℝ≥0∞) ∂(bscNoiseMeasure p) ≠ ⊤) ∧
    (∫⁻ z, (C₀.stoppingTime m₁ z : ℝ≥0∞) ∂(bscNoiseMeasure p)).toReal =
      1 + bscLh p (C₀.firstInput m₁) true *
          (∫⁻ z, ((C₀.stepChild true).stoppingTime m₁ z : ℝ≥0∞) ∂(bscNoiseMeasure p)).toReal +
        bscLh p (C₀.firstInput m₁) false *
          (∫⁻ z, ((C₀.stepChild false).stoppingTime m₁ z : ℝ≥0∞) ∂(bscNoiseMeasure p)).toReal := by
  obtain ⟨hfin_child, hlen, _, _⟩ := det_initDecide_none_step p C₀ h0 (isBscSimplex_diracSimplex m₁)
    (isBscFiniteOnSupport_diracSimplex hfin) 0
  have hmin : 0 < min (p : ℝ) (1 - (p : ℝ)) := lt_min hp₀ (sub_pos.mpr (by linarith))
  have hwb (b : Bool) : bscBayesWeight p (diracSimplex m₁) C₀.firstInput b =
      bscLh p (C₀.firstInput m₁) b := by rw [bscBayesWeight_def]; simp [diracSimplex]
  have hwb_pos (b : Bool) : 0 < bscBayesWeight p (diracSimplex m₁) C₀.firstInput b := by
    rw [hwb b]; exact lt_of_lt_of_le hmin (min_le_bscLh p _ _)
  have hbpost (b : Bool) : bscBayesPost p (diracSimplex m₁) C₀.firstInput b = diracSimplex m₁ := by
    ext m; rw [bscBayesPost_apply, ite_eq_right_iff.mpr fun h ↦ absurd h (hwb_pos b).ne', hwb b]
    by_cases hmm : m = m₁
    · subst hmm; simp [diracSimplex, div_self (lt_of_lt_of_le hmin (min_le_bscLh p _ _)).ne']
    · simp [diracSimplex, hmm]
  refine ⟨fun b ↦ ?_, ?_⟩
  · have := (isBscFiniteOnSupport_iff p (C₀.stepChild b) _).mp (hfin_child b (hwb_pos b).ne') m₁
    rw [hbpost b] at this; exact this (by simp [diracSimplex])
  · simp only [bscDetExpectedLength_def, hbpost, hwb, diracSimplex, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hlen
    exact hlen

private noncomputable def hitProb {n : ℕ} [NeZero n] {W : Type*} (p : unitInterval) (K : ℕ)
    (C₀ : DetBscFeedbackCode n W) (m m₁ : Fin n) : ℝ :=
  (bscNoiseMeasure p).real {z | C₀.stoppingTime m z ≤ (K : ℕ∞) ∧ C₀.estimate m z = m₁}

private noncomputable def mixHitProb {n : ℕ} [NeZero n] {W : Type*} (p : unitInterval) (K : ℕ)
    (C₀ : DetBscFeedbackCode n W) (q : Fin n → ℝ) (m₁ : Fin n) : ℝ :=
  ∑ m : Fin n, q m * hitProb p K C₀ m m₁

private lemma mixHitProb_nonneg {n : ℕ} [NeZero n] {W : Type*} (p : unitInterval) (K : ℕ)
    (C₀ : DetBscFeedbackCode n W) {q : Fin n → ℝ} (hq : IsBscSimplex q) (m₁ : Fin n) :
    0 ≤ mixHitProb p K C₀ q m₁ :=
  Finset.sum_nonneg fun m _ ↦ mul_nonneg (hq.nonneg m) measureReal_nonneg

private lemma mixHitProb_le_one {n : ℕ} [NeZero n] {W : Type*} (p : unitInterval) (K : ℕ)
    (C₀ : DetBscFeedbackCode n W) {q : Fin n → ℝ} (hq : IsBscSimplex q) (m₁ : Fin n) :
    mixHitProb p K C₀ q m₁ ≤ 1 :=
  (Finset.sum_le_sum fun m _ ↦
    mul_le_mul_of_nonneg_left measureReal_le_one (hq.nonneg m)).trans_eq (by simp [hq.sum_eq_one])

private lemma hitProb_initDecide_some {n : ℕ} [NeZero n] {W : Type*} (p : unitInterval) (K : ℕ)
    (C₀ : DetBscFeedbackCode n W) {d : Fin n} (hd : C₀.initDecide = some d) (m m₁ : Fin n) :
    hitProb p K C₀ m m₁ = if d = m₁ then 1 else 0 := by
  have hst0 (z : ℕ → Bool) : C₀.stoppingTime m z = 0 :=
    (C₀.stoppingTime_zero_iff m z).mpr (by rw [hd]; rfl)
  have hest (z : ℕ → Bool) : C₀.estimate m z = d := by
    have hsome := C₀.estimate_eq_of_stoppingTime_le m z (hst0 z).le
    rw [DetBscFeedbackCode.decisionAt_zero, hd] at hsome; exact (Option.some.inj hsome).symm
  by_cases hdm : d = m₁
  · rw [hitProb, show {z : ℕ → Bool | C₀.stoppingTime m z ≤ (K : ℕ∞) ∧ C₀.estimate m z = m₁} =
        Set.univ by ext z; simp [hst0 z, hest z, hdm], probReal_univ,
      ite_eq_left_iff.mpr fun h ↦ absurd hdm h]
  · rw [hitProb, show {z : ℕ → Bool | C₀.stoppingTime m z ≤ (K : ℕ∞) ∧ C₀.estimate m z = m₁} =
        ∅ by ext z; simp [hst0 z, hest z, hdm], measureReal_empty,
      ite_eq_right_iff.mpr fun h ↦ absurd h hdm]

private lemma hitProb_initDecide_none_zero {n : ℕ} [NeZero n] {W : Type*} (p : unitInterval)
    (C₀ : DetBscFeedbackCode n W) (h0 : C₀.initDecide = none) (m m₁ : Fin n) :
    hitProb p 0 C₀ m m₁ = 0 := by
  rw [hitProb, show {z : ℕ → Bool | C₀.stoppingTime m z ≤ ((0 : ℕ) : ℕ∞) ∧ C₀.estimate m z = m₁} =
      ∅ by ext z; simp [C₀.stoppingTime_zero_iff, h0], measureReal_empty]

private lemma hitProb_initDecide_none_succ {n : ℕ} [NeZero n] {W : Type*} (p : unitInterval)
    (K : ℕ) (C₀ : DetBscFeedbackCode n W) (h0 : C₀.initDecide = none) (m m₁ : Fin n) :
    hitProb p (K + 1) C₀ m m₁ =
      bscLh p (C₀.firstInput m) true * hitProb p K (C₀.stepChild true) m m₁ +
        bscLh p (C₀.firstInput m) false * hitProb p K (C₀.stepChild false) m m₁ := by
  let S : Bool → Set (ℕ → Bool) := fun z₀ ↦
    {z' | (C₀.stepChild (xor (C₀.firstInput m) z₀)).stoppingTime m z' ≤ (K : ℕ∞)} ∩
      {z' | (C₀.stepChild (xor (C₀.firstInput m) z₀)).estimate m z' = m₁}
  have hS (z₀ : Bool) : MeasurableSet (S z₀) :=
    ((C₀.stepChild (xor (C₀.firstInput m) z₀)).measurable_stoppingTime m
      (MeasurableSet.of_discrete (s := {k : ℕ∞ | k ≤ (K : ℕ∞)}))).inter
      ((C₀.stepChild (xor (C₀.firstInput m) z₀)).measurable_estimate m
        (MeasurableSet.of_discrete (s := {m₁})))
  have heq : {z : ℕ → Bool | C₀.stoppingTime m z ≤ ((K + 1 : ℕ) : ℕ∞) ∧ C₀.estimate m z = m₁} =
      {z : ℕ → Bool | (fun j ↦ z (j + 1)) ∈ S (z 0)} := by
    ext z; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, S, C₀.stepChild_stoppingTime h0 m z,
      C₀.stepChild_estimate h0 m z]
    cases (C₀.stepChild (xor (C₀.firstInput m) (z 0))).stoppingTime m (fun i ↦ z (i + 1)) with
    | top => simp
    | coe a => norm_cast; omega
  rw [hitProb, heq, bscNoiseMeasure_real_step p hS]
  exact bscLh_xor_combine p (C₀.firstInput m) fun b ↦ hitProb p K (C₀.stepChild b) m m₁

private lemma mixHitProb_initDecide_none_succ {n : ℕ} [NeZero n] {W : Type*} (p : unitInterval)
    (K : ℕ) (C₀ : DetBscFeedbackCode n W) (h0 : C₀.initDecide = none)
    {q : Fin n → ℝ} (hq : IsBscSimplex q) (m₁ : Fin n) :
    mixHitProb p (K + 1) C₀ q m₁ =
      bscBayesWeight p q C₀.firstInput true *
          mixHitProb p K (C₀.stepChild true) (bscBayesPost p q C₀.firstInput true) m₁ +
        bscBayesWeight p q C₀.firstInput false *
          mixHitProb p K (C₀.stepChild false) (bscBayesPost p q C₀.firstInput false) m₁ := by
  simp only [mixHitProb, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [hitProb_initDecide_none_succ p K C₀ h0 m m₁, mul_add, ← mul_assoc, ← mul_assoc,
    ← bscBayesWeight_mul_bscBayesPost p hq C₀.firstInput true m,
    ← bscBayesWeight_mul_bscBayesPost p hq C₀.firstInput false m, mul_assoc, mul_assoc]

private lemma binaryKL_hitProb_le {n : ℕ} [NeZero n] {W : Type*} {p : unitInterval}
    (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1 / 2) (m₁ : Fin n) :
    ∀ (K : ℕ) (C₀ : DetBscFeedbackCode n W) {qAlt : Fin n → ℝ} (hq : IsBscSimplex qAlt),
      ∫⁻ z, (C₀.stoppingTime m₁ z : ℝ≥0∞) ∂(bscNoiseMeasure p) ≠ ⊤ →
      binaryKL ⟨hitProb p K C₀ m₁ m₁, measureReal_nonneg, measureReal_le_one⟩
          ⟨mixHitProb p K C₀ qAlt m₁, mixHitProb_nonneg p K C₀ hq m₁,
            mixHitProb_le_one p K C₀ hq m₁⟩ ≤
        ENNReal.ofReal ((bscSymmetricKLBits p * Real.log 2) *
          (∫⁻ z, (C₀.stoppingTime m₁ z : ℝ≥0∞) ∂(bscNoiseMeasure p)).toReal)
  | 0, C₀, qAlt, hq, _ => by
    have heq : (⟨hitProb p 0 C₀ m₁ m₁, measureReal_nonneg, measureReal_le_one⟩ : unitInterval) =
        ⟨mixHitProb p 0 C₀ qAlt m₁, mixHitProb_nonneg p 0 C₀ hq m₁,
          mixHitProb_le_one p 0 C₀ hq m₁⟩ := by
      ext; cases hinit : C₀.initDecide with
      | some d => simp [mixHitProb, hitProb_initDecide_some p 0 C₀ hinit, hq.sum_eq_one]
      | none => simp [mixHitProb, hitProb_initDecide_none_zero p C₀ hinit]
    rw [heq, binaryKL_self]; exact bot_le
  | K + 1, C₀, qAlt, hq, hfin => by
    cases hinit : C₀.initDecide with
    | some d =>
      have heq : (⟨hitProb p (K + 1) C₀ m₁ m₁, measureReal_nonneg, measureReal_le_one⟩ :
          unitInterval) = ⟨mixHitProb p (K + 1) C₀ qAlt m₁, mixHitProb_nonneg p (K + 1) C₀ hq m₁,
            mixHitProb_le_one p (K + 1) C₀ hq m₁⟩ := by
        ext; simp [mixHitProb, hitProb_initDecide_some p (K + 1) C₀ hinit, hq.sum_eq_one]
      rw [heq, binaryKL_self]; exact bot_le
    | none =>
      obtain ⟨hfin_child, hlen_step⟩ := msg_stoppingTime_step hp₀ hp₁ C₀ hinit m₁ hfin
      let u₁ : unitInterval :=
        ⟨bscLh p (C₀.firstInput m₁) true, bscLh_nonneg p _ _, bscLh_le_one p _ _⟩
      let v₁ : unitInterval := ⟨bscBayesWeight p qAlt C₀.firstInput true,
        bscBayesWeight_nonneg p hq _ _, bscBayesWeight_le_one p hq _ _⟩
      let u₂ : Bool → unitInterval := fun b ↦
        ⟨hitProb p K (C₀.stepChild b) m₁ m₁, measureReal_nonneg, measureReal_le_one⟩
      let v₂ : Bool → unitInterval := fun b ↦
        ⟨mixHitProb p K (C₀.stepChild b) (bscBayesPost p qAlt C₀.firstInput b) m₁,
          mixHitProb_nonneg p K _ (isBscSimplex_bscBayesPost p hq _ _) m₁,
          mixHitProb_le_one p K _ (isBscSimplex_bscBayesPost p hq _ _) m₁⟩
      have hu_mix : hitProb p (K + 1) C₀ m₁ m₁ = (u₁ : ℝ) * (u₂ true : ℝ) +
          (1 - (u₁ : ℝ)) * (u₂ false : ℝ) := by
        rw [hitProb_initDecide_none_succ p K C₀ hinit m₁ m₁,
          show 1 - (u₁ : ℝ) = bscLh p (C₀.firstInput m₁) false by
            linarith [bscLh_add p (C₀.firstInput m₁)]]
      have hv_mix : mixHitProb p (K + 1) C₀ qAlt m₁ = (v₁ : ℝ) * (v₂ true : ℝ) +
          (1 - (v₁ : ℝ)) * (v₂ false : ℝ) := by
        rw [mixHitProb_initDecide_none_succ p K C₀ hinit hq m₁,
          show 1 - (v₁ : ℝ) = bscBayesWeight p qAlt C₀.firstInput false by
            linarith [bscBayesWeight_add p hq C₀.firstInput]]
      have hC1_pos : 0 < bscSymmetricKLBits p * Real.log 2 :=
        mul_pos (bscSymmetricKLBits_pos hp₀ hp₁) (Real.log_pos (by norm_num))
      have hkl_eq : binaryKL p (unitInterval.symm p) =
          ENNReal.ofReal (bscSymmetricKLBits p * Real.log 2) := by
        rw [bscSymmetricKLBits_eq_binaryKL hp₀ (by linarith),
          div_mul_cancel₀ _ (Real.log_pos (by norm_num)).ne',
          ENNReal.ofReal_toReal (binaryKL_ne_top_of_pos_of_lt_one p
            (by rw [unitInterval.coe_symm_eq]; linarith)
            (by rw [unitInterval.coe_symm_eq]; linarith))]
      have ih_b (b : Bool) := binaryKL_hitProb_le hp₀ hp₁ m₁ K (C₀.stepChild b)
        (isBscSimplex_bscBayesPost p hq C₀.firstInput b) (hfin_child b)
      have hu1_coe : (unitInterval.toNNReal u₁ : ℝ≥0∞) =
          ENNReal.ofReal (bscLh p (C₀.firstInput m₁) true) :=
        (ENNReal.ofReal_eq_coe_nnreal u₁.2.1).symm
      have hu0_coe : (unitInterval.toNNReal (unitInterval.symm u₁) : ℝ≥0∞) =
          ENNReal.ofReal (bscLh p (C₀.firstInput m₁) false) := by
        refine (ENNReal.ofReal_eq_coe_nnreal (unitInterval.symm u₁).2.1).symm.trans ?_
        rw [unitInterval.coe_symm_eq]; congr 1; linarith [bscLh_add p (C₀.firstInput m₁)]
      have hterm_nn (b : Bool) : 0 ≤ bscLh p (C₀.firstInput m₁) b *
          (bscSymmetricKLBits p * Real.log 2 *
            (∫⁻ z, ((C₀.stepChild b).stoppingTime m₁ z : ℝ≥0∞) ∂(bscNoiseMeasure p)).toReal) :=
        mul_nonneg (bscLh_nonneg p _ b) (mul_nonneg hC1_pos.le ENNReal.toReal_nonneg)
      refine (binaryKL_mix_le u₁ v₁ u₂ v₂ _ _ hu_mix hv_mix).trans ?_
      refine (add_le_add (add_le_add (binaryKL_bscLh_convex_le p hq C₀.firstInput m₁)
        (mul_le_mul_of_nonneg_left (ih_b true) bot_le))
        (mul_le_mul_of_nonneg_left (ih_b false) bot_le)).trans_eq ?_
      rw [hkl_eq, hu1_coe, hu0_coe, ← ENNReal.ofReal_mul (bscLh_nonneg p _ true),
        ← ENNReal.ofReal_mul (bscLh_nonneg p _ false),
        ← ENNReal.ofReal_add hC1_pos.le (hterm_nn true),
        ← ENNReal.ofReal_add (add_nonneg hC1_pos.le (hterm_nn true)) (hterm_nn false), hlen_step]
      congr 1; ring

private lemma det_hyp_test_bound {n : ℕ} [NeZero n] {W : Type*} {p : unitInterval}
    (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1 / 2) {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ ≤ 1)
    (C₀ : DetBscFeedbackCode n W) (m₁ : Fin n) {qAlt : Fin n → ℝ} (hq : IsBscSimplex qAlt)
    (hfin : ∫⁻ z, (C₀.stoppingTime m₁ z : ℝ≥0∞) ∂(bscNoiseMeasure p) ≠ ⊤) :
    (1 - (bscNoiseMeasure p).real {z | C₀.estimate m₁ z ≠ m₁}) * Real.log (1 / θ) -
        (∑ m : Fin n, qAlt m * (bscNoiseMeasure p).real {z | C₀.estimate m z = m₁}) / θ ≤
      (bscSymmetricKLBits p * Real.log 2) *
        (∫⁻ z, (C₀.stoppingTime m₁ z : ℝ≥0∞) ∂(bscNoiseMeasure p)).toReal := by
  have hqDirac := isBscSimplex_diracSimplex m₁
  have hfinDirac := isBscFiniteOnSupport_diracSimplex hfin
  have hlen_dirac : bscDetExpectedLength p C₀ (diracSimplex m₁) =
      (∫⁻ z, (C₀.stoppingTime m₁ z : ℝ≥0∞) ∂(bscNoiseMeasure p)).toReal := by
    rw [bscDetExpectedLength_def]; simp [diracSimplex]
  rw [← hlen_dirac]
  have hC1_pos : 0 < bscSymmetricKLBits p * Real.log 2 :=
    mul_pos (bscSymmetricKLBits_pos hp₀ hp₁) (Real.log_pos (by norm_num))
  have hlog_nn : 0 ≤ Real.log (1 / θ) := Real.log_nonneg ((one_le_div hθ₀).mpr hθ₁)
  have hR_nn : 0 ≤ (bscSymmetricKLBits p * Real.log 2) *
      (∫⁻ z, (C₀.stoppingTime m₁ z : ℝ≥0∞) ∂(bscNoiseMeasure p)).toReal :=
    mul_nonneg hC1_pos.le ENNReal.toReal_nonneg
  refine le_of_forall_sub_tail_le p C₀ hqDirac hfinDirac hlog_nn fun K ↦ ?_
  rw [hlen_dirac]
  let α := (bscNoiseMeasure p).real {z | C₀.estimate m₁ z ≠ m₁}
  let β := ∑ m : Fin n, qAlt m * (bscNoiseMeasure p).real {z | C₀.estimate m z = m₁}
  have hα_nn : 0 ≤ α := measureReal_nonneg
  have hβ_nn : 0 ≤ β := Finset.sum_nonneg fun m _ ↦ mul_nonneg (hq.nonneg m) measureReal_nonneg
  rcases K with _ | K
  · rw [bscDetTailProb_zero p C₀ hqDirac, mul_one]
    linarith [mul_nonneg hα_nn hlog_nn, div_nonneg hβ_nn hθ₀.le, show (1 - α) * Real.log (1 / θ) -
      β / θ - Real.log (1 / θ) = -(α * Real.log (1 / θ)) - β / θ by ring]
  · have htail_eq : bscDetTailProb p (K + 1) C₀ (diracSimplex m₁) =
        (bscNoiseMeasure p).real {z | ((K + 1 : ℕ) : ℕ∞) ≤ C₀.stoppingTime m₁ z} := by
      rw [bscDetTailProb_def]; simp [diracSimplex]
    have hcov : {z : ℕ → Bool | C₀.estimate m₁ z = m₁} ⊆
        {z : ℕ → Bool | C₀.stoppingTime m₁ z ≤ (K : ℕ∞) ∧ C₀.estimate m₁ z = m₁} ∪
          {z : ℕ → Bool | ((K + 1 : ℕ) : ℕ∞) ≤ C₀.stoppingTime m₁ z} := by
      intro z hz; cases hst : C₀.stoppingTime m₁ z with
      | top => exact Or.inr (by simp [hst])
      | coe a =>
        by_cases ha : a ≤ K
        · exact Or.inl ⟨by simp [hst, ha], hz⟩
        · exact Or.inr (by
            change ((K + 1 : ℕ) : ℕ∞) ≤ _; rw [hst]; exact_mod_cast (by omega : K + 1 ≤ a))
    have hcomp_eq : 1 - α = (bscNoiseMeasure p).real {z | C₀.estimate m₁ z = m₁} := by
      have hprob := measureReal_compl (C₀.measurable_estimate m₁ (measurableSet_singleton m₁))
        (μ := bscNoiseMeasure p)
      rw [probReal_univ] at hprob
      change (bscNoiseMeasure p).real {z | C₀.estimate m₁ z ≠ m₁} =
        1 - (bscNoiseMeasure p).real {z | C₀.estimate m₁ z = m₁} at hprob
      linarith
    have h1a_le : 1 - α ≤ hitProb p K C₀ m₁ m₁ +
        bscDetTailProb p (K + 1) C₀ (diracSimplex m₁) := by
      rw [hcomp_eq, hitProb, htail_eq]
      exact (measureReal_mono hcov).trans (measureReal_union_le _ _)
    have hV_le : mixHitProb p K C₀ qAlt m₁ ≤ β := by
      rw [mixHitProb]; exact Finset.sum_le_sum fun m _ ↦
        mul_le_mul_of_nonneg_left (measureReal_mono fun z hz ↦ hz.2) (hq.nonneg m)
    have htang := binaryKL_tangent_le hθ₀ hR_nn (binaryKL_hitProb_le hp₀ hp₁ m₁ K C₀ hq hfin)
    have h1 := mul_le_mul_of_nonneg_right (by linarith :
      1 - α - bscDetTailProb p (K + 1) C₀ (diracSimplex m₁) ≤ hitProb p K C₀ m₁ m₁) hlog_nn
    have h2 := div_le_div_of_nonneg_right hV_le hθ₀.le
    linarith

private lemma det_concentrated_prior_bound {n : ℕ} [NeZero n] {W : Type*} {p : unitInterval}
    (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1 / 2) {η θ : ℝ}
    (hη₀ : 0 < η) (hη₁ : η ≤ 1 / 2) (hθ₀ : 0 < θ) (hθ₁ : θ ≤ 1)
    (C₀ : DetBscFeedbackCode n W) {q : Fin n → ℝ} (hq : IsBscSimplex q)
    (hfin : IsBscFiniteOnSupport p C₀ q) (m₁ : Fin n)
    (hq_hi : 1 - η ≤ q m₁) (hq_lo : (p : ℝ) * η ≤ 1 - q m₁) :
    (1 - η) * Real.log (1 / θ) -
        ((1 - η) * Real.log (1 / θ) / η + (1 - η) / ((p : ℝ) * η * θ)) *
          bscDetErrorProb p C₀ q ≤
      (bscSymmetricKLBits p * Real.log 2) * bscDetExpectedLength p C₀ q := by
  have h1m_pos : 0 < 1 - q m₁ := lt_of_lt_of_le (mul_pos hp₀ hη₀) hq_lo
  have h1η_pos : 0 < 1 - η := by linarith
  have hqm1_pos : 0 < q m₁ := lt_of_lt_of_le h1η_pos hq_hi
  let qAlt : Fin n → ℝ := fun m ↦ if m = m₁ then 0 else q m / (1 - q m₁)
  have hqAlt : IsBscSimplex qAlt := by
    refine (isBscSimplex_iff qAlt).mpr ⟨fun m ↦ ?_, ?_⟩
    · dsimp only [qAlt]; split_ifs <;> [exact le_rfl; exact div_nonneg (hq.nonneg m) h1m_pos.le]
    · have hsum_erase : ∑ m ∈ Finset.univ.erase m₁, q m = 1 - q m₁ := by
        linarith [Finset.add_sum_erase Finset.univ q (Finset.mem_univ m₁), hq.sum_eq_one]
      rw [← Finset.add_sum_erase Finset.univ qAlt (Finset.mem_univ m₁),
        show qAlt m₁ = 0 by simp [qAlt], zero_add]
      calc ∑ m ∈ Finset.univ.erase m₁, qAlt m = ∑ m ∈ Finset.univ.erase m₁, q m / (1 - q m₁) :=
            Finset.sum_congr rfl fun m hm ↦ by simp [qAlt, (Finset.mem_erase.mp hm).1]
        _ = (∑ m ∈ Finset.univ.erase m₁, q m) / (1 - q m₁) := (Finset.sum_div _ _ _).symm
        _ = 1 := by rw [hsum_erase, div_self h1m_pos.ne']
  have hht := det_hyp_test_bound hp₀ hp₁ hθ₀ hθ₁ C₀ m₁ hqAlt (hfin.apply hqm1_pos.ne')
  let E₁ := (∫⁻ z, (C₀.stoppingTime m₁ z : ℝ≥0∞) ∂(bscNoiseMeasure p)).toReal
  let α := (bscNoiseMeasure p).real {z | C₀.estimate m₁ z ≠ m₁}
  let β := ∑ m : Fin n, qAlt m * (bscNoiseMeasure p).real {z | C₀.estimate m z = m₁}
  have hα_nn : 0 ≤ α := measureReal_nonneg
  have hβ_nn : 0 ≤ β := Finset.sum_nonneg fun m _ ↦ mul_nonneg (hqAlt.nonneg m) measureReal_nonneg
  have hlen_ge : (1 - η) * E₁ ≤ bscDetExpectedLength p C₀ q := by
    rw [bscDetExpectedLength_def]
    exact (mul_le_mul_of_nonneg_right hq_hi ENNReal.toReal_nonneg).trans
      (Finset.single_le_sum (f := fun m ↦
        q m * (∫⁻ z, (C₀.stoppingTime m z : ℝ≥0∞) ∂(bscNoiseMeasure p)).toReal)
        (fun m _ ↦ mul_nonneg (hq.nonneg m) ENNReal.toReal_nonneg) (Finset.mem_univ m₁))
  have herr_ge : (1 - η) * α + ((p : ℝ) * η) * β ≤ bscDetErrorProb p C₀ q := by
    rw [bscDetErrorProb_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ m₁)]
    have hsum_alt : (1 - q m₁) * β =
        ∑ m ∈ Finset.univ.erase m₁, q m * (bscNoiseMeasure p).real {z | C₀.estimate m z = m₁} := by
      dsimp only [β]
      rw [Finset.mul_sum, ← Finset.add_sum_erase Finset.univ
        (fun m ↦ (1 - q m₁) * (qAlt m * (bscNoiseMeasure p).real {z | C₀.estimate m z = m₁}))
        (Finset.mem_univ m₁),
        show (1 - q m₁) * (qAlt m₁ * (bscNoiseMeasure p).real {z | C₀.estimate m₁ z = m₁}) = 0
          by simp [qAlt], zero_add]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      dsimp only [qAlt]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.mem_erase.mp hm).1, ← mul_assoc,
        mul_div_cancel₀ _ h1m_pos.ne']
    have herr_erase : (1 - q m₁) * β ≤
        ∑ m ∈ Finset.univ.erase m₁, q m * (bscNoiseMeasure p).real {z | C₀.estimate m z ≠ m} := by
      rw [hsum_alt]
      refine Finset.sum_le_sum fun m hm ↦ mul_le_mul_of_nonneg_left
        (measureReal_mono fun z hz ↦ by
          simp only [Set.mem_ofPred_eq] at hz ⊢; rw [hz]; exact (Finset.mem_erase.mp hm).1.symm)
        (hq.nonneg m)
    nlinarith [mul_le_mul_of_nonneg_right hq_hi hα_nn, mul_le_mul_of_nonneg_right hq_lo hβ_nn]
  let Λ := (1 - η) * Real.log (1 / θ) / η + (1 - η) / ((p : ℝ) * η * θ)
  have hlog_nn : 0 ≤ Real.log (1 / θ) := Real.log_nonneg ((one_le_div hθ₀).mpr hθ₁)
  have hΛ_alpha : (1 - η) * Real.log (1 / θ) ≤ Λ * (1 - η) := by
    have h1 := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity) :
      (1 - η) * Real.log (1 / θ) / η ≤ Λ) h1η_pos.le
    have h2 := le_mul_of_one_le_left (mul_nonneg h1η_pos.le hlog_nn)
      ((one_le_div hη₀).mpr (by linarith : η ≤ 1 - η))
    linarith [show ((1 - η) / η) * ((1 - η) * Real.log (1 / θ)) =
      (1 - η) * Real.log (1 / θ) / η * (1 - η) by ring]
  have hΛ_beta : (1 - η) / θ ≤ Λ * ((p : ℝ) * η) := by
    have h1 : (1 - η) / ((p : ℝ) * η * θ) * ((p : ℝ) * η) ≤ Λ * ((p : ℝ) * η) :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (by positivity)
    linarith [show (1 - η) / ((p : ℝ) * η * θ) * ((p : ℝ) * η) = (1 - η) / θ by
      field_simp [hp₀.ne', hη₀.ne', hθ₀.ne']]
  have hcomb : (1 - η) * α * Real.log (1 / θ) + (1 - η) * β / θ ≤ Λ * bscDetErrorProb p C₀ q := by
    have ha := mul_le_mul_of_nonneg_right hΛ_alpha hα_nn
    have hb := mul_le_mul_of_nonneg_right hΛ_beta hβ_nn
    have hlin := mul_le_mul_of_nonneg_left herr_ge (by dsimp only [Λ]; positivity : 0 ≤ Λ)
    linarith [show (1 - η) / θ * β = (1 - η) * β / θ by ring]
  have hC1_pos : 0 < bscSymmetricKLBits p * Real.log 2 :=
    mul_pos (bscSymmetricKLBits_pos hp₀ hp₁) (Real.log_pos (by norm_num))
  have hscale := mul_le_mul_of_nonneg_left hht h1η_pos.le
  have hlen_scale := mul_le_mul_of_nonneg_left hlen_ge hC1_pos.le
  linarith [show (1 - η) * ((1 - α) * Real.log (1 / θ) - β / θ) =
    (1 - η) * Real.log (1 / θ) - ((1 - η) * α * Real.log (1 / θ) + (1 - η) * β / θ) by ring]

end HypothesisTesting

/-! ### Jump-Invariant Horizon Induction and Burnashev's Converse -/

section BurnashevMain

private def JumpInv {n : ℕ} (p : unitInterval) (η : ℝ) (q : Fin n → ℝ) : Prop :=
  ∀ m : Fin n, 1 - η ≤ q m → (p : ℝ) * η ≤ 1 - q m

private lemma bscBayesWeight_pos_of_pos {n : ℕ} {p : unitInterval} (hp₀ : 0 < (p : ℝ))
    (hp₁ : (p : ℝ) < 1 / 2) {q : Fin n → ℝ} (hq : IsBscSimplex q) (x : Fin n → Bool) (b : Bool) :
    0 < bscBayesWeight p q x b := by
  have hp_le (c : Bool) : (p : ℝ) ≤ bscLh p c b :=
    (min_eq_left (by linarith : (p : ℝ) ≤ 1 - (p : ℝ))) ▸ min_le_bscLh p c b
  rw [bscBayesWeight_def]
  calc 0 < (p : ℝ) := hp₀
    _ = ∑ m : Fin n, q m * (p : ℝ) := by rw [← Finset.sum_mul, hq.sum_eq_one, one_mul]
    _ ≤ ∑ m : Fin n, q m * bscLh p (x m) b := Finset.sum_le_sum fun m _ ↦
        mul_le_mul_of_nonneg_left (hp_le (x m)) (hq.nonneg m)

private lemma jumpInv_bayesPost {n : ℕ} {p : unitInterval} (hp₀ : 0 < (p : ℝ))
    (hp₁ : (p : ℝ) < 1 / 2) {η : ℝ} (hη₀ : 0 ≤ η) {q : Fin n → ℝ} (hq : IsBscSimplex q)
    (hlt : ∀ m : Fin n, q m < 1 - η) (x : Fin n → Bool) (b : Bool) :
    JumpInv p η (bscBayesPost p q x b) := by
  have hw_pos := bscBayesWeight_pos_of_pos hp₀ hp₁ hq x b
  have hp_le (c : Bool) : (p : ℝ) ≤ bscLh p c b :=
    (min_eq_left (by linarith : (p : ℝ) ≤ 1 - (p : ℝ))) ▸ min_le_bscLh p c b
  intro m _
  have h1q : 1 - bscBayesPost p q x b m =
      (bscBayesWeight p q x b - q m * bscLh p (x m) b) / bscBayesWeight p q x b := by
    rw [bscBayesPost_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hw_pos.ne']
    field_simp [hw_pos.ne']
  have hsum_erase : bscBayesWeight p q x b - q m * bscLh p (x m) b =
      ∑ j ∈ Finset.univ.erase m, q j * bscLh p (x j) b := by
    rw [bscBayesWeight_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ m)]; ring
  have hsum_q : ∑ j ∈ Finset.univ.erase m, q j = 1 - q m := by
    linarith [Finset.add_sum_erase Finset.univ q (Finset.mem_univ m), hq.sum_eq_one]
  have hnum : (p : ℝ) * η ≤ bscBayesWeight p q x b - q m * bscLh p (x m) b := by
    rw [hsum_erase]
    calc (p : ℝ) * η ≤ (p : ℝ) * (1 - q m) := mul_le_mul_of_nonneg_left (by linarith [hlt m]) hp₀.le
      _ = ∑ j ∈ Finset.univ.erase m, q j * (p : ℝ) := by rw [← Finset.sum_mul, hsum_q, mul_comm]
      _ ≤ ∑ j ∈ Finset.univ.erase m, q j * bscLh p (x j) b := Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_left (hp_le (x j)) (hq.nonneg j)
  rw [h1q, le_div_iff₀ hw_pos]
  exact le_trans (mul_le_mul_of_nonneg_left (bscBayesWeight_le_one p hq x b)
    (mul_nonneg hp₀.le hη₀)) (by linarith [hnum])

private lemma det_burnashev_horizon {n : ℕ} [NeZero n] {W : Type*} {p : unitInterval}
    (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1 / 2) {η θ : ℝ}
    (hη₀ : 0 < η) (hη₁ : η ≤ 1 / 2) (hθ₀ : 0 < θ) (hθ₁ : θ ≤ 1) :
    let Cnat := bscCapacityBits p * Real.log 2
    let C1nat := bscSymmetricKLBits p * Real.log 2
    let Λ := (1 - η) * Real.log (1 / θ) / η + (1 - η) / ((p : ℝ) * η * θ)
    let Φ := (1 - η) * Real.log (1 / θ) / C1nat
    ∀ (K : ℕ) (C₀ : DetBscFeedbackCode n W) {q : Fin n → ℝ},
      IsBscSimplex q → IsBscFiniteOnSupport p C₀ q → JumpInv p η q →
      (bscSimplexEntropy q - Real.log 2 - η * Real.log (n : ℝ)) / Cnat + Φ -
          (Real.log (n : ℝ) / Cnat + Λ / C1nat) * bscDetErrorProb p C₀ q -
          (Real.log (n : ℝ) / Cnat + Φ) * bscDetTailProb p K C₀ q ≤
        bscDetExpectedLength p C₀ q := by
  intro Cnat C1nat Λ Φ K
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hCnat_pos : 0 < Cnat := mul_pos (bscCapacityBits_pos hp₁) hlog2_pos
  have hC1nat_pos : 0 < C1nat := mul_pos (bscSymmetricKLBits_pos hp₀ hp₁) hlog2_pos
  have hlog_nn : 0 ≤ Real.log (1 / θ) := Real.log_nonneg ((one_le_div hθ₀).mpr hθ₁)
  have hΛ_nn : 0 ≤ Λ := add_nonneg (div_nonneg (mul_nonneg (by linarith) hlog_nn) hη₀.le)
    (div_nonneg (by linarith) (mul_nonneg (mul_nonneg hp₀.le hη₀.le) hθ₀.le))
  have hΦ_nn : 0 ≤ Φ := div_nonneg (mul_nonneg (by linarith) hlog_nn) hC1nat_pos.le
  have hlogn_nn : 0 ≤ Real.log (n : ℝ) := Real.log_natCast_nonneg n
  induction K with
  | zero =>
    intro C₀ q hq _ _
    have hH_div : (bscSimplexEntropy q - Real.log (n : ℝ)) / Cnat ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (bscSimplexEntropy_le_log hq)) hCnat_pos.le
    have herr_nn : 0 ≤ (Real.log (n : ℝ) / Cnat + Λ / C1nat) * bscDetErrorProb p C₀ q :=
      mul_nonneg (add_nonneg (div_nonneg hlogn_nn hCnat_pos.le) (div_nonneg hΛ_nn hC1nat_pos.le))
        (bscDetErrorProb_nonneg p C₀ hq)
    have hpad_nn : 0 ≤ (Real.log 2 + η * Real.log (n : ℝ)) / Cnat :=
      div_nonneg (add_nonneg hlog2_pos.le (mul_nonneg hη₀.le hlogn_nn)) hCnat_pos.le
    rw [bscDetTailProb_zero p C₀ hq, mul_one]
    linarith [bscDetExpectedLength_nonneg p C₀ hq, show (bscSimplexEntropy q - Real.log 2 -
        η * Real.log (n : ℝ)) / Cnat + Φ - (Real.log (n : ℝ) / Cnat + Λ / C1nat) *
        bscDetErrorProb p C₀ q - (Real.log (n : ℝ) / Cnat + Φ) = (bscSimplexEntropy q -
        Real.log (n : ℝ)) / Cnat - (Real.log 2 + η * Real.log (n : ℝ)) / Cnat -
        (Real.log (n : ℝ) / Cnat + Λ / C1nat) * bscDetErrorProb p C₀ q by ring]
  | succ K ih =>
    intro C₀ q hq hfin hj
    by_cases hconc : ∃ m₁ : Fin n, 1 - η ≤ q m₁
    · obtain ⟨m₁, hm₁⟩ := hconc
      have hht := det_concentrated_prior_bound hp₀ hp₁ hη₀ hη₁ hθ₀ hθ₁ C₀ hq hfin m₁ hm₁
        (hj m₁ hm₁)
      have hht_div : Φ - (Λ / C1nat) * bscDetErrorProb p C₀ q ≤ bscDetExpectedLength p C₀ q := by
        have hdiv := (div_le_div_iff_of_pos_right hC1nat_pos).mpr hht
        rw [mul_div_cancel_left₀ _ hC1nat_pos.ne'] at hdiv
        linarith [show ((1 - η) * Real.log (1 / θ) - ((1 - η) * Real.log (1 / θ) / η +
            (1 - η) / ((p : ℝ) * η * θ)) * bscDetErrorProb p C₀ q) / C1nat =
          Φ - (Λ / C1nat) * bscDetErrorProb p C₀ q by dsimp only [Φ, Λ]; ring]
      have hH_div : (bscSimplexEntropy q - Real.log 2 - η * Real.log (n : ℝ)) / Cnat ≤ 0 := by
        have h1 := bscSimplexEntropy_le_log_two_add hq m₁
        have h2 := mul_le_mul_of_nonneg_right (show 1 - q m₁ ≤ η by linarith) hlogn_nn
        exact div_nonpos_of_nonpos_of_nonneg (by linarith) hCnat_pos.le
      have herr_nn : 0 ≤ (Real.log (n : ℝ) / Cnat) * bscDetErrorProb p C₀ q :=
        mul_nonneg (div_nonneg hlogn_nn hCnat_pos.le) (bscDetErrorProb_nonneg p C₀ hq)
      have htail_nn : 0 ≤ (Real.log (n : ℝ) / Cnat + Φ) * bscDetTailProb p (K + 1) C₀ q :=
        mul_nonneg (add_nonneg (div_nonneg hlogn_nn hCnat_pos.le) hΦ_nn)
          (bscDetTailProb_nonneg p (K + 1) C₀ hq)
      linarith
    · push Not at hconc
      cases hinit : C₀.initDecide with
      | some d =>
        obtain ⟨hlen, herr, htail⟩ := det_initDecide_some p C₀ hinit hq K
        rw [hlen, herr, htail, mul_zero, sub_zero]
        have hH_div : (bscSimplexEntropy q - Real.log 2 - η * Real.log (n : ℝ)) / Cnat -
            (Real.log (n : ℝ) / Cnat) * (1 - q d) ≤ 0 := by
          have h1 := bscSimplexEntropy_le_log_two_add hq d
          have h2 := mul_nonneg hη₀.le hlogn_nn
          have hdiv := div_nonpos_of_nonpos_of_nonneg (by linarith : bscSimplexEntropy q -
            Real.log 2 - η * Real.log (n : ℝ) - (1 - q d) * Real.log (n : ℝ) ≤ 0) hCnat_pos.le
          linarith [show (bscSimplexEntropy q - Real.log 2 - η * Real.log (n : ℝ) -
              (1 - q d) * Real.log (n : ℝ)) / Cnat = (bscSimplexEntropy q - Real.log 2 -
              η * Real.log (n : ℝ)) / Cnat - (Real.log (n : ℝ) / Cnat) * (1 - q d) by ring]
        have hΛ_ge : (1 - η) * Real.log (1 / θ) ≤ Λ * η := by
          have h1 : (1 - η) * Real.log (1 / θ) / η ≤ Λ :=
            le_add_of_nonneg_right (div_nonneg (by linarith) (by positivity))
          simpa [div_mul_cancel₀ _ hη₀.ne'] using mul_le_mul_of_nonneg_right h1 hη₀.le
        have hΦ_le : Φ - (Λ / C1nat) * (1 - q d) ≤ 0 := by
          have hΛ_qd := hΛ_ge.trans (mul_le_mul_of_nonneg_left
            (by linarith [hconc d] : η ≤ 1 - q d) hΛ_nn)
          have hdiv := (div_le_div_iff_of_pos_right hC1nat_pos).mpr hΛ_qd
          dsimp only [Φ]; linarith [show Λ * (1 - q d) / C1nat = (Λ / C1nat) * (1 - q d) by ring]
        linarith
      | none =>
        obtain ⟨hfin_child, hlen, herr, htail⟩ := det_initDecide_none_step p C₀ hinit hq hfin K
        have hwb_pos (b : Bool) := bscBayesWeight_pos_of_pos hp₀ hp₁ hq C₀.firstInput b
        let wt := bscBayesWeight p q C₀.firstInput true
        let wf := bscBayesWeight p q C₀.firstInput false
        let qt := bscBayesPost p q C₀.firstInput true
        let qf := bscBayesPost p q C₀.firstInput false
        have hw_sum : wt + wf = 1 := bscBayesWeight_add p hq C₀.firstInput
        have ih_b (b : Bool) := mul_le_mul_of_nonneg_left (ih (C₀.stepChild b)
          (isBscSimplex_bscBayesPost p hq C₀.firstInput b) (hfin_child b (hwb_pos b).ne')
          (jumpInv_bayesPost hp₀ hp₁ hη₀.le hq hconc C₀.firstInput b)) (hwb_pos b).le
        have hsum := add_le_add (ih_b true) (ih_b false)
        have hdrop := bscSimplexEntropy_bayes_step p hq C₀.firstInput
        have hbin_wt : Real.binEntropy wt ≤ Real.log 2 := Real.binEntropy_le_log_two
        have hCnat_eq : Cnat = Real.log 2 - Real.binEntropy (p : ℝ) := by
          dsimp only [Cnat]; rw [bscCapacityBits_def]; field_simp [hlog2_pos.ne']
        have hH_div : (bscSimplexEntropy q - Real.log 2 - η * Real.log (n : ℝ)) / Cnat - 1 ≤
            (wt * bscSimplexEntropy qt + wf * bscSimplexEntropy qf - Real.log 2 -
              η * Real.log (n : ℝ)) / Cnat := by
          have hdiv := div_le_div_of_nonneg_right (by linarith : bscSimplexEntropy q - Real.log 2 -
            η * Real.log (n : ℝ) - Cnat ≤ wt * bscSimplexEntropy qt + wf * bscSimplexEntropy qf -
            Real.log 2 - η * Real.log (n : ℝ)) hCnat_pos.le
          linarith [show (bscSimplexEntropy q - Real.log 2 - η * Real.log (n : ℝ) - Cnat) / Cnat =
            (bscSimplexEntropy q - Real.log 2 - η * Real.log (n : ℝ)) / Cnat - 1 by
            field_simp [hCnat_pos.ne']]
        have hcalc : wt * ((bscSimplexEntropy qt - Real.log 2 - η * Real.log (n : ℝ)) / Cnat + Φ -
              (Real.log (n : ℝ) / Cnat + Λ / C1nat) * bscDetErrorProb p (C₀.stepChild true) qt -
              (Real.log (n : ℝ) / Cnat + Φ) * bscDetTailProb p K (C₀.stepChild true) qt) +
            wf * ((bscSimplexEntropy qf - Real.log 2 - η * Real.log (n : ℝ)) / Cnat + Φ -
              (Real.log (n : ℝ) / Cnat + Λ / C1nat) * bscDetErrorProb p (C₀.stepChild false) qf -
              (Real.log (n : ℝ) / Cnat + Φ) * bscDetTailProb p K (C₀.stepChild false) qf) =
            (wt * bscSimplexEntropy qt + wf * bscSimplexEntropy qf - Real.log 2 -
              η * Real.log (n : ℝ)) / Cnat + Φ -
              (Real.log (n : ℝ) / Cnat + Λ / C1nat) * bscDetErrorProb p C₀ q -
              (Real.log (n : ℝ) / Cnat + Φ) * bscDetTailProb p (K + 1) C₀ q := by
          rw [herr, htail]
          linear_combination (Φ - (Real.log 2 + η * Real.log (n : ℝ)) / Cnat) * hw_sum
        linarith

private lemma det_burnashev_bound {n : ℕ} [NeZero n] {W : Type*} (hn : 2 ≤ n) {p : unitInterval}
    (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1 / 2) {η θ : ℝ}
    (hη₀ : 0 < η) (hη₁ : η < 1 / 3) (hθ₀ : 0 < θ) (hθ₁ : θ ≤ 1)
    (C₀ : DetBscFeedbackCode n W)
    (hfin : ∀ m : Fin n, ∫⁻ z, (C₀.stoppingTime m z : ℝ≥0∞) ∂(bscNoiseMeasure p) ≠ ⊤) :
    let Cnat := bscCapacityBits p * Real.log 2
    let C1nat := bscSymmetricKLBits p * Real.log 2
    let Λ := (1 - η) * Real.log (1 / θ) / η + (1 - η) / ((p : ℝ) * η * θ)
    let Φ := (1 - η) * Real.log (1 / θ) / C1nat
    (Real.log (n : ℝ) - Real.log 2 - η * Real.log (n : ℝ)) / Cnat + Φ -
        (Real.log (n : ℝ) / Cnat + Λ / C1nat) * bscDetErrorProb p C₀ (uniformBscPrior n) ≤
      bscDetExpectedLength p C₀ (uniformBscPrior n) := by
  intro Cnat C1nat Λ Φ
  have hq0 := isBscSimplex_uniformBscPrior n
  have hfin_q0 : IsBscFiniteOnSupport p C₀ (uniformBscPrior n) :=
    (isBscFiniteOnSupport_iff p C₀ (uniformBscPrior n)).mpr fun m _ ↦ hfin m
  have hj_q0 : JumpInv p η (uniformBscPrior n) := fun m hm ↦ by
    rw [uniformBscPrior_apply] at hm
    have hinv : (n : ℝ)⁻¹ ≤ 1 / 2 := by
      rw [inv_eq_one_div]
      exact div_le_div_of_nonneg_left zero_le_one (by norm_num) (by exact_mod_cast hn)
    linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hB_nn : 0 ≤ Real.log (n : ℝ) / Cnat + Φ := add_nonneg
    (div_nonneg (Real.log_natCast_nonneg n) (mul_pos (bscCapacityBits_pos hp₁) hlog2_pos).le)
    (div_nonneg (mul_nonneg (by linarith) (Real.log_nonneg ((one_le_div hθ₀).mpr hθ₁)))
      (mul_pos (bscSymmetricKLBits_pos hp₀ hp₁) hlog2_pos).le)
  refine le_of_forall_sub_tail_le p C₀ hq0 hfin_q0 hB_nn fun K ↦ ?_
  have hstep := det_burnashev_horizon hp₀ hp₁ hη₀ (by linarith) hθ₀ hθ₁ K C₀ hq0 hfin_q0 hj_q0
  rwa [bscSimplexEntropy_uniformPrior n] at hstep

namespace BscFeedbackCode

/-- **Burnashev's variable-length $\mathrm{BSC}(p)$ feedback converse**: for any randomized
feedback code `C` on $n \ge 2$ messages with crossover probability $0 < p < 1/2$ and finite
expected length,
$\frac{(1 - P_e)\log_2 n}{C(p)} + \frac{\log_2(1/P_e) - \log_2 \log_2(n/P_e)}{C_1(p)} - K(p)
< \mathbb{E}[\tau]$. -/
theorem burnashev_expectedLength_gt {n : ℕ} [NeZero n] (hn : 2 ≤ n) (C : BscFeedbackCode n)
    {p : unitInterval} (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1 / 2)
    (hfin : C.IsFiniteExpectedLength p) :
    Real.logb 2 (n : ℝ) / bscCapacityBits p +
        Real.logb 2 (1 / C.errorProb p) / bscSymmetricKLBits p -
        Real.logb 2 (Real.logb 2 ((n : ℝ) / C.errorProb p)) / bscSymmetricKLBits p -
        C.errorProb p * Real.logb 2 (n : ℝ) / bscCapacityBits p -
        burnashevConverseConst p <
      C.expectedLength p := by
  let Pe := C.errorProb p
  change Real.logb 2 (n : ℝ) / bscCapacityBits p + Real.logb 2 (1 / Pe) / bscSymmetricKLBits p -
      Real.logb 2 (Real.logb 2 ((n : ℝ) / Pe)) / bscSymmetricKLBits p -
      Pe * Real.logb 2 (n : ℝ) / bscCapacityBits p - burnashevConverseConst p <
    C.expectedLength p
  have hPe_pos : 0 < Pe := C.errorProb_pos hn hp₀ (by linarith) hfin
  have hPe_le1 : Pe ≤ 1 := C.errorProb_le_one p
  have hC_pos : 0 < bscCapacityBits p := bscCapacityBits_pos hp₁
  have hC1_pos : 0 < bscSymmetricKLBits p := bscSymmetricKLBits_pos hp₀ hp₁
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hlog_nPe_ge1 : 1 ≤ Real.logb 2 ((n : ℝ) / Pe) := by
    rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num)
      ((le_div_iff₀ hPe_pos).mpr (by nlinarith))
  have hlog_nPe_pos : 0 < Real.logb 2 ((n : ℝ) / Pe) := by linarith
  let η := (Real.logb 2 ((n : ℝ) / Pe))⁻¹
  let r := η / Pe
  have hη_pos : 0 < η := inv_pos.mpr hlog_nPe_pos
  have hη_le1 : η ≤ 1 := inv_le_one_of_one_le₀ hlog_nPe_ge1
  have hr_pos : 0 < r := div_pos hη_pos hPe_pos
  have hr_eq : Real.logb 2 (1 / Pe) - Real.logb 2 (Real.logb 2 ((n : ℝ) / Pe)) = Real.logb 2 r := by
    rw [show r = (1 / Pe) / Real.logb 2 ((n : ℝ) / Pe) by dsimp only [r, η]; ring]
    exact (Real.logb_div (div_pos one_pos hPe_pos).ne' hlog_nPe_pos.ne').symm
  have hK_eq := burnashevConverseConst_def p
  by_cases hsmall : r ≤ 2 / (p : ℝ)
  · have hfano := C.fano_expectedLength_ge hp₁ hfin
    change ((1 - Pe) * Real.logb 2 (n : ℝ) - 1) / bscCapacityBits p ≤ C.expectedLength p at hfano
    have hlog_r_le : Real.logb 2 r ≤ 1 + Real.logb 2 (1 / (p : ℝ)) := by
      have h1 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hr_pos hsmall
      rwa [show (2 / (p : ℝ)) = 2 * (1 / (p : ℝ)) by ring, Real.logb_mul (by norm_num)
        (div_pos one_pos hp₀).ne', Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] at h1
    have hdiv_r := div_le_div_of_nonneg_right hlog_r_le hC1_pos.le
    have hgap : (1 - Pe) * Real.logb 2 (n : ℝ) / bscCapacityBits p +
        Real.logb 2 r / bscSymmetricKLBits p - burnashevConverseConst p <
        ((1 - Pe) * Real.logb 2 (n : ℝ) - 1) / bscCapacityBits p := by
      rw [hK_eq]
      have h1 : ((1 - Pe) * Real.logb 2 (n : ℝ) - 1) / bscCapacityBits p =
          (1 - Pe) * Real.logb 2 (n : ℝ) / bscCapacityBits p - 1 / bscCapacityBits p := by ring
      have h2 : (1 + Real.logb 2 (1 / (p : ℝ))) / bscSymmetricKLBits p - (2 / bscCapacityBits p +
          (Real.logb 2 (1 / (p : ℝ)) + 1 + 2 / Real.log 2) / bscSymmetricKLBits p) =
          -(2 * (1 / bscCapacityBits p)) - (2 / Real.log 2) / bscSymmetricKLBits p := by ring
      linarith [div_pos one_pos hC_pos,
        div_pos (div_pos (by norm_num : (0 : ℝ) < 2) hlog2_pos) hC1_pos]
    rw [show Real.logb 2 (n : ℝ) / bscCapacityBits p + Real.logb 2 (1 / Pe) / bscSymmetricKLBits p -
        Real.logb 2 (Real.logb 2 ((n : ℝ) / Pe)) / bscSymmetricKLBits p - Pe * Real.logb 2 (n : ℝ) /
        bscCapacityBits p = (1 - Pe) * Real.logb 2 (n : ℝ) / bscCapacityBits p +
        Real.logb 2 r / bscSymmetricKLBits p by rw [← hr_eq]; ring]
    exact hgap.trans_le hfano
  · push Not at hsmall
    have hPe_lt_half_p : Pe < (p : ℝ) / 2 := by
      have h1 : 1 / r < (p : ℝ) / 2 := by
        simpa [one_div_div] using one_div_lt_one_div_of_lt (div_pos (by norm_num) hp₀) hsmall
      have hPe_le : Pe ≤ 1 / r := by
        rw [show r = η / Pe from rfl, one_div_div]
        exact (le_div_iff₀ hη_pos).mpr (mul_le_of_le_one_right hPe_pos.le hη_le1)
      exact hPe_le.trans_lt h1
    have hlog_nPe_gt3 : 3 < Real.logb 2 ((n : ℝ) / Pe) := by
      have h8 : Real.logb 2 (8 : ℝ) = 3 := by
        rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, Real.logb_pow]; simp
      rw [← h8]
      exact Real.logb_lt_logb (by norm_num) (by norm_num) ((lt_div_iff₀ hPe_pos).mpr (by nlinarith))
    have hη_lt_third : η < 1 / 3 := by
      rw [show η = (Real.logb 2 ((n : ℝ) / Pe))⁻¹ from rfl, ← one_div]
      exact one_div_lt_one_div_of_lt (by norm_num) hlog_nPe_gt3
    let θ := ((p : ℝ) * r)⁻¹
    have hpr_gt2 : 2 < (p : ℝ) * r := (div_lt_iff₀' hp₀).mp hsmall
    have hθ_pos : 0 < θ := inv_pos.mpr (by linarith)
    let Cnat := bscCapacityBits p * Real.log 2
    let C1nat := bscSymmetricKLBits p * Real.log 2
    let Λ := (1 - η) * Real.log (1 / θ) / η + (1 - η) / ((p : ℝ) * η * θ)
    let Φ := (1 - η) * Real.log (1 / θ) / C1nat
    obtain ⟨hae_fin, hint_len, hint_err, hval_len, hval_err⟩ := C.joint_decomposition p hfin
    have hae_le : ∀ᵐ ω₀ ∂C.μ₀,
        (Real.log (n : ℝ) - Real.log 2 - η * Real.log (n : ℝ)) / Cnat + Φ -
            (Real.log (n : ℝ) / Cnat + Λ / C1nat) *
              bscDetErrorProb p (C.scheme ω₀) (uniformBscPrior n) ≤
          bscDetExpectedLength p (C.scheme ω₀) (uniformBscPrior n) := by
      filter_upwards [hae_fin] with ω₀ hfin_ω
      exact det_burnashev_bound hn hp₀ hp₁ hη_pos hη_lt_third hθ_pos
        (by rw [show θ = ((p : ℝ) * r)⁻¹ from rfl, ← one_div]; exact
          (one_div_lt_one_div_of_lt (by norm_num) hpr_gt2).le.trans (by norm_num))
        (C.scheme ω₀) hfin_ω
    have hint_ineq := integral_mono_ae ((integrable_const _).sub (hint_err.const_mul _)) hint_len
      hae_le
    dsimp only [Pi.sub_apply] at hint_ineq
    rw [hval_len, integral_sub (integrable_const _) (hint_err.const_mul _),
      integral_const, probReal_univ, one_smul, integral_const_mul, hval_err] at hint_ineq
    have hinv_θ : 1 / θ = (p : ℝ) * r := by dsimp only [θ]; rw [one_div, inv_inv]
    have hcap_rewrite : (Real.log (n : ℝ) - Real.log 2 - η * Real.log (n : ℝ)) / Cnat -
          (Real.log (n : ℝ) / Cnat) * Pe =
        ((1 - Pe - η) * Real.logb 2 (n : ℝ) - 1) / bscCapacityBits p := by
      dsimp only [Cnat]; rw [Real.logb]; field_simp [hC_pos.ne', hlog2_pos.ne']; ring
    have hexp_rewrite : Φ - (Λ / C1nat) * Pe =
        ((1 - η) * (1 - 1 / r) * Real.logb 2 ((p : ℝ) * r) - (1 - η) / Real.log 2) /
          bscSymmetricKLBits p := by
      have hΛPe : Λ * Pe = (1 - η) * Real.log ((p : ℝ) * r) / r + (1 - η) := by
        dsimp only [Λ]; rw [hinv_θ]
        have hr_def : r = η / Pe := rfl; have hθ_def : θ = ((p : ℝ) * r)⁻¹ := rfl
        field_simp [hη_pos.ne', hPe_pos.ne', hp₀.ne', hr_pos.ne', hθ_pos.ne']
        rw [hθ_def, hr_def]; field_simp [hη_pos.ne', hPe_pos.ne', hp₀.ne']
      have h1 : Φ - (Λ / C1nat) * Pe = ((1 - η) * Real.log ((p : ℝ) * r) - Λ * Pe) /
          (bscSymmetricKLBits p * Real.log 2) := by dsimp only [Φ, C1nat]; rw [hinv_θ]; ring
      rw [h1, hΛPe, Real.logb]; field_simp [hC1_pos.ne', hlog2_pos.ne', hr_pos.ne']; ring
    have hbound_main : ((1 - Pe - η) * Real.logb 2 (n : ℝ) - 1) / bscCapacityBits p +
          ((1 - η) * (1 - 1 / r) * Real.logb 2 ((p : ℝ) * r) - (1 - η) / Real.log 2) /
            bscSymmetricKLBits p ≤ C.expectedLength p := by linarith
    have hη_logn : η * Real.logb 2 (n : ℝ) ≤ 1 := by
      have h1 := mul_le_mul_of_nonneg_left (Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
        hn_pos (le_div_self hn_pos.le hPe_pos hPe_le1)) hη_pos.le
      rwa [show η * Real.logb 2 ((n : ℝ) / Pe) = 1 by
        dsimp only [η]; exact inv_mul_cancel₀ hlog_nPe_pos.ne'] at h1
    have hη_log_pr : η * Real.logb 2 ((p : ℝ) * r) < 1 := by
      have hpr_lt : (p : ℝ) * r < (n : ℝ) / Pe := by
        rw [show (p : ℝ) * r = (p : ℝ) * η / Pe by dsimp only [r]; ring]
        exact div_lt_div_of_pos_right (by nlinarith) hPe_pos
      have h1 := mul_lt_mul_of_pos_left
        (Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by linarith) hpr_lt) hη_pos
      rwa [show η * Real.logb 2 ((n : ℝ) / Pe) = 1 by
        dsimp only [η]; exact inv_mul_cancel₀ hlog_nPe_pos.ne'] at h1
    have hr_log_pr : (1 / r) * Real.logb 2 ((p : ℝ) * r) < 1 / Real.log 2 := by
      have hlog_lt := lt_of_le_of_lt (Real.log_le_sub_one_of_pos (by linarith : 0 < (p : ℝ) * r))
        (by linarith : (p : ℝ) * r - 1 < (p : ℝ) * r)
      rw [Real.logb]
      have h1 := mul_lt_mul_of_pos_left (div_lt_div_of_pos_right hlog_lt hlog2_pos)
        (one_div_pos.mpr hr_pos)
      have h2 : (1 / r) * (((p : ℝ) * r) / Real.log 2) = (p : ℝ) / Real.log 2 := by
        field_simp [hr_pos.ne']
      have h3 : (p : ℝ) / Real.log 2 < 1 / Real.log 2 := div_lt_div_of_pos_right (by linarith)
        hlog2_pos
      linarith
    have hlog_pr_pos : 0 < Real.logb 2 ((p : ℝ) * r) := Real.logb_pos (by norm_num) (by linarith)
    have hprod_ge : 1 - η - 1 / r ≤ (1 - η) * (1 - 1 / r) := by
      linarith [div_nonneg hη_pos.le hr_pos.le,
        show (1 - η) * (1 - 1 / r) = 1 - η - 1 / r + η / r by ring]
    have hexp_split : Real.logb 2 ((p : ℝ) * r) = Real.logb 2 r - Real.logb 2 (1 / (p : ℝ)) := by
      rw [Real.logb_mul hp₀.ne' hr_pos.ne', one_div, Real.logb_inv]; ring
    have h1η_div : (1 - η) / Real.log 2 < 1 / Real.log 2 := div_lt_div_of_pos_right (by linarith)
      hlog2_pos
    have hcap_ge : Real.logb 2 (n : ℝ) / bscCapacityBits p - Pe * Real.logb 2 (n : ℝ) /
        bscCapacityBits p - 2 / bscCapacityBits p ≤
        ((1 - Pe - η) * Real.logb 2 (n : ℝ) - 1) / bscCapacityBits p := by
      have hdiv := div_le_div_of_nonneg_right (by linarith :
        (1 - Pe) * Real.logb 2 (n : ℝ) - 2 ≤ (1 - Pe - η) * Real.logb 2 (n : ℝ) - 1) hC_pos.le
      linarith [show ((1 - Pe) * Real.logb 2 (n : ℝ) - 2) / bscCapacityBits p =
        Real.logb 2 (n : ℝ) / bscCapacityBits p - Pe * Real.logb 2 (n : ℝ) / bscCapacityBits p -
          2 / bscCapacityBits p by ring]
    have hexp_gt : Real.logb 2 r - (Real.logb 2 (1 / (p : ℝ)) + 1 + 2 / Real.log 2) <
        (1 - η) * (1 - 1 / r) * Real.logb 2 ((p : ℝ) * r) - (1 - η) / Real.log 2 := by
      have h1 := mul_le_mul_of_nonneg_right hprod_ge hlog_pr_pos.le
      linarith [show (1 - η - 1 / r) * Real.logb 2 ((p : ℝ) * r) = Real.logb 2 ((p : ℝ) * r) -
        η * Real.logb 2 ((p : ℝ) * r) - (1 / r) * Real.logb 2 ((p : ℝ) * r) by ring,
        show 2 / Real.log 2 = 1 / Real.log 2 + 1 / Real.log 2 by ring]
    have hexp_div_gt := div_lt_div_of_pos_right hexp_gt hC1_pos
    rw [hK_eq, ← hr_eq] at *
    linarith [show (Real.logb 2 (1 / Pe) - Real.logb 2 (Real.logb 2 ((n : ℝ) / Pe)) -
          (Real.logb 2 (1 / (p : ℝ)) + 1 + 2 / Real.log 2)) / bscSymmetricKLBits p =
        Real.logb 2 (1 / Pe) / bscSymmetricKLBits p -
          Real.logb 2 (Real.logb 2 ((n : ℝ) / Pe)) / bscSymmetricKLBits p -
          (Real.logb 2 (1 / (p : ℝ)) + 1 + 2 / Real.log 2) / bscSymmetricKLBits p by ring]

end BscFeedbackCode

end BurnashevMain

/-! ### Concrete Non-Vacuity and Noiseless-Rate Witnesses -/

section ConcreteWitnesses

/-- Interior non-vacuity witness at `p = 1 / 4` on `uncodedBscFeedbackTwo`, verifying
nontriviality, finite expected length, exact error probability `1 / 4`, the Fano lower bound, and
Burnashev's strict variable-length converse simultaneously. -/
theorem uncodedBscFeedbackTwo_burnashev_witness :
    let p : unitInterval := ⟨1 / 4, by norm_num, by norm_num⟩
    Nontrivial (Fin 2) ∧ uncodedBscFeedbackTwo.IsFiniteExpectedLength p ∧
      uncodedBscFeedbackTwo.expectedLength p = 1 ∧
      uncodedBscFeedbackTwo.errorProb p = 1 / 4 ∧ 0 < uncodedBscFeedbackTwo.errorProb p ∧
      ((1 - uncodedBscFeedbackTwo.errorProb p) * Real.logb 2 2 - 1) / bscCapacityBits p ≤
        uncodedBscFeedbackTwo.expectedLength p ∧
      Real.logb 2 2 / bscCapacityBits p +
          Real.logb 2 (1 / uncodedBscFeedbackTwo.errorProb p) / bscSymmetricKLBits p -
          Real.logb 2 (Real.logb 2 (2 / uncodedBscFeedbackTwo.errorProb p)) /
            bscSymmetricKLBits p -
          uncodedBscFeedbackTwo.errorProb p * Real.logb 2 2 / bscCapacityBits p -
          burnashevConverseConst p < uncodedBscFeedbackTwo.expectedLength p := by
  let p : unitInterval := ⟨1 / 4, by norm_num, by norm_num⟩
  have hp₀ : 0 < (p : ℝ) := by norm_num [p]
  have hp₁ : (p : ℝ) < 1 / 2 := by norm_num [p]
  obtain ⟨hnt, herr⟩ := uncodedBscFeedbackTwo_errorProb p
  obtain ⟨hfin, hlen⟩ := uncodedBscFeedbackTwo_expectedLength p
  have hfano := uncodedBscFeedbackTwo.fano_expectedLength_ge hp₁ hfin
  have hburn := uncodedBscFeedbackTwo.burnashev_expectedLength_gt (by decide) hp₀ hp₁ hfin
  norm_num [p] at herr
  refine ⟨hnt, hfin, hlen, herr, ?_, hfano, hburn⟩
  rw [herr]; norm_num

/-- Noiseless-rate sharpness witness at `p = 0` on `uncodedBscFeedbackTwo`, showing
`((1 - P_e) * log_2 2) / C(0) = 1 = L(uncoded, 0)`. -/
theorem uncodedBscFeedbackTwo_noiseless_rate_witness :
    bscCapacityBits 0 = 1 ∧ uncodedBscFeedbackTwo.errorProb 0 = 0 ∧
      uncodedBscFeedbackTwo.IsFiniteExpectedLength 0 ∧
      uncodedBscFeedbackTwo.expectedLength 0 = 1 ∧
      (1 - uncodedBscFeedbackTwo.errorProb 0) * Real.logb 2 2 / bscCapacityBits 0 =
        uncodedBscFeedbackTwo.expectedLength 0 := by
  obtain ⟨_, herr⟩ := uncodedBscFeedbackTwo_errorProb 0
  obtain ⟨hfin, hlen⟩ := uncodedBscFeedbackTwo_expectedLength 0
  have herr0 : uncodedBscFeedbackTwo.errorProb 0 = 0 := by simpa using herr
  have hlog2 : Real.logb 2 2 = 1 := Real.logb_self_eq_one (by norm_num)
  refine ⟨bscCapacityBits_zero, herr0, hfin, hlen, ?_⟩
  rw [bscCapacityBits_zero, herr0, hlen, hlog2]; norm_num

end ConcreteWitnesses

end InformationTheory
