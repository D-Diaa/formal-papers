module

public import PaperLib.Analysis.NonlinearKineticDecoupling.GuoCutoffData

/-!
# Smooth Compactly Supported Moment-Zero Initial Data Approximation

Constructs a sequence `h0Seq` of smooth (`C^∞`) compactly supported perturbations approximating an
admissible initial datum `hh₀ : IsVillaniGuoInitialPerturbation N δN h₀`:
1. Each `h0Seq n` vanishes outside a velocity ball and has all conserved moments zero against
   `guoBasis d j`.
2. `h0Seq n → h₀` in every Sobolev norm `phaseNormSq d k` and uniformly with all phase-space
   derivatives `phasePartialDeriv α β`.
-/

@[expose] public section

open Real Filter Set
open scoped ENNReal ContDiff RealInnerProductSpace Topology

namespace MeasureTheory

section MomentCorrectionAndApproxSeq

variable {d : ℕ}

private noncomputable def corrFun0 (v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  velUnitBump v

private noncomputable def corrFunEn (v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ‖v‖ ^ 2 * velUnitBump v

private noncomputable def corrFunCoord (i : Fin d) (v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  v i * velUnitBump v

private lemma contDiff_corrFun0 : ContDiff ℝ ∞ (corrFun0 (d := d)) :=
  contDiff_velUnitBump

private lemma contDiff_corrFunEn : ContDiff ℝ ∞ (corrFunEn (d := d)) := by
  have hsq : ContDiff ℝ ∞ (fun v : EuclideanSpace ℝ (Fin d) ↦ ‖v‖ ^ 2) := by
    have heq : (fun v : EuclideanSpace ℝ (Fin d) ↦ ‖v‖ ^ 2) = fun v ↦ inner ℝ v v :=
      funext fun v ↦ (real_inner_self_eq_norm_sq v).symm
    rw [heq]; exact contDiff_inner.comp (contDiff_id.prodMk contDiff_id)
  exact hsq.mul contDiff_velUnitBump

private lemma contDiff_corrFunCoord (i : Fin d) : ContDiff ℝ ∞ (corrFunCoord (d := d) i) := by
  have hci : ContDiff ℝ ∞ (fun v : EuclideanSpace ℝ (Fin d) ↦ v i) :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i).comp
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).toContinuousLinearMap
      ).contDiff.of_le le_top
  exact hci.mul contDiff_velUnitBump

private lemma integrable_compact_mul_guoBasis {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_cont : Continuous f) (hf_supp : ∀ v, 2 < ‖v‖ → f v = 0) (j : Fin (d + 2)) :
    Integrable (fun v : EuclideanSpace ℝ (Fin d) ↦ f v * guoBasis d j v) volume := by
  have hcont : Continuous (fun v : EuclideanSpace ℝ (Fin d) ↦ f v * guoBasis d j v) := by
    refine hf_cont.mul ?_
    have hM := (contDiff_sqrt_standardMaxwellian d).continuous
    by_cases hj0 : j.val = 0
    · have hj : guoBasis d j = fun v ↦ Real.sqrt (standardMaxwellian d v) := by
        ext v
        rw [show j = (0 : Fin (d + 2)) from Fin.ext hj0, guoBasis_zero]
      rw [hj]
      exact hM
    · by_cases hj_le : j.val ≤ d
      · have hjpos : 0 < j.val := Nat.pos_of_ne_zero hj0
        have hk : j.val - 1 < d := by omega
        have hj : guoBasis d j =
            fun v ↦ v ⟨j.val - 1, hk⟩ * Real.sqrt (standardMaxwellian d v) := by
          ext v
          have hj_eq : j = ⟨(⟨j.val - 1, hk⟩ : Fin d).val + 1, by omega⟩ := by
            ext; dsimp; omega
          conv_lhs => rw [hj_eq]
          rw [guoBasis_coord]
        rw [hj]
        exact (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) _).mul hM
      · have hj : guoBasis d j =
            fun v ↦ ((‖v‖ ^ 2 - (d : ℝ)) / Real.sqrt (2 * (d : ℝ))) *
              Real.sqrt (standardMaxwellian d v) := by
          ext v
          have hj_eq : j = ⟨d + 1, by omega⟩ := by ext; dsimp; omega
          rw [hj_eq, guoBasis_energy]
        rw [hj]
        exact (((continuous_norm.pow 2).sub continuous_const).div_const _).mul hM
  refine hcont.integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 2) fun v hv ↦ ?_)
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra hlt; push Not at hlt
  exact hv (by simp [hf_supp v hlt])

private lemma flipCoord_apply_velUnitBump {i : Fin d} (v : EuclideanSpace ℝ (Fin d)) :
    velUnitBump (WithLp.toLp 2 (fun k ↦ if k = i then -v k else v k)) = velUnitBump v := by
  have hnorm : ‖(WithLp.toLp 2 (fun k ↦ if k = i then -v k else v k) :
      EuclideanSpace ℝ (Fin d))‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    change |if k = i then -v k else v k| ^ 2 = |v k| ^ 2
    split_ifs <;> simp
  simp only [velUnitBump_apply, hnorm]

private lemma integral_flipCoord_eq_self (i : Fin d)
    (F : EuclideanSpace ℝ (Fin d) → ℝ) :
    (∫ v : EuclideanSpace ℝ (Fin d),
      F (WithLp.toLp 2 (fun k ↦ if k = i then -v k else v k))) =
      ∫ v : EuclideanSpace ℝ (Fin d), F v := by
  let U : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) :=
    { toFun := fun v ↦ WithLp.toLp 2 (fun k ↦ if k = i then -v k else v k)
      invFun := fun v ↦ WithLp.toLp 2 (fun k ↦ if k = i then -v k else v k)
      left_inv := fun v ↦ by ext k; dsimp; split_ifs <;> simp
      right_inv := fun v ↦ by ext k; dsimp; split_ifs <;> simp
      map_add' := fun u v ↦ by
        ext k
        change (if k = i then -(u k + v k) else u k + v k) =
          (if k = i then -u k else u k) + (if k = i then -v k else v k)
        split_ifs <;> ring
      map_smul' := fun c v ↦ by
        ext k
        change (if k = i then -(c * v k) else c * v k) = c * (if k = i then -v k else v k)
        split_ifs <;> ring
      norm_map' := fun v ↦ by
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
          EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        change |if k = i then -v k else v k| ^ 2 = |v k| ^ 2
        split_ifs <;> simp }
  let U_me : EuclideanSpace ℝ (Fin d) ≃ᵐ EuclideanSpace ℝ (Fin d) :=
    U.toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv
  have hU_mp : MeasurePreserving U_me volume volume :=
    measurePreserving_linearIsometryEquiv_vol U
  exact hU_mp.integral_comp' F

private lemma integral_ball_pos_of_continuous_nonneg {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_cont : Continuous f) (hf_nn : ∀ v, 0 ≤ f v)
    (hf_int : Integrable f volume) {w0 : EuclideanSpace ℝ (Fin d)} (hw0 : 0 < f w0) :
    0 < ∫ v : EuclideanSpace ℝ (Fin d), f v := by
  have hopen : IsOpen {v : EuclideanSpace ℝ (Fin d) | f w0 / 2 < f v} :=
    isOpen_lt continuous_const hf_cont
  have hmem : w0 ∈ {v : EuclideanSpace ℝ (Fin d) | f w0 / 2 < f v} := by
    dsimp; linarith
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hopen w0 hmem
  have hball_lt_top : volume (Metric.ball w0 r) < ⊤ := measure_ball_lt_top
  have hball_pos : 0 < (volume (Metric.ball w0 r)).toReal :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume w0 hr_pos).ne' hball_lt_top.ne
  have hset_le : (f w0 / 2) * (volume (Metric.ball w0 r)).toReal ≤
      ∫ v in Metric.ball w0 r, f v := by
    have hconst_le : ∫ _ in Metric.ball w0 r, (f w0 / 2) ≤ ∫ v in Metric.ball w0 r, f v := by
      refine setIntegral_mono_on (integrableOn_const (hs := hball_lt_top.ne))
        hf_int.integrableOn measurableSet_ball fun v hv ↦ (hr_sub hv).le
    simpa [setIntegral_const, smul_eq_mul, mul_comm, Measure.real] using hconst_le
  have hfull_le : ∫ v in Metric.ball w0 r, f v ≤ ∫ v, f v :=
    setIntegral_le_integral hf_int (.of_forall hf_nn)
  have hpos : 0 < (f w0 / 2) * (volume (Metric.ball w0 r)).toReal :=
    mul_pos (by linarith) hball_pos
  linarith

private noncomputable def corrDet (d : ℕ) : ℝ :=
  (∫ v : EuclideanSpace ℝ (Fin d), corrFun0 v * guoBasis d 0 v) *
    (∫ v : EuclideanSpace ℝ (Fin d), corrFunEn v * guoBasis d ⟨d + 1, by omega⟩ v) -
  (∫ v : EuclideanSpace ℝ (Fin d), corrFunEn v * guoBasis d 0 v) *
    (∫ v : EuclideanSpace ℝ (Fin d), corrFun0 v * guoBasis d ⟨d + 1, by omega⟩ v)

private lemma corrDet_pos {d : ℕ} (hd : 2 ≤ d) : 0 < corrDet d := by
  let w : EuclideanSpace ℝ (Fin d) → ℝ := fun v ↦
    velUnitBump v * Real.sqrt (standardMaxwellian d v)
  have hw_cont : Continuous w :=
    contDiff_velUnitBump.continuous.mul (contDiff_sqrt_standardMaxwellian d).continuous
  have hw_nn : ∀ v, 0 ≤ w v := fun v ↦
    mul_nonneg (velUnitBump_nonneg v) (sqrt_standardMaxwellian_pos v).le
  have hw0_int : Integrable w volume := by
    simpa [w, corrFun0, guoBasis_zero] using
      integrable_compact_mul_guoBasis (d := d) contDiff_corrFun0.continuous
        (fun v hv ↦ velUnitBump_eq_zero hv.le) 0
  have hw2_int : Integrable (fun v ↦ ‖v‖ ^ 2 * w v) volume := by
    simpa [w, corrFunEn, guoBasis_zero, mul_assoc] using
      integrable_compact_mul_guoBasis (d := d) contDiff_corrFunEn.continuous
        (fun v hv ↦ by simp [corrFunEn, velUnitBump_eq_zero hv.le]) 0
  have hw4_int : Integrable (fun v ↦ ‖v‖ ^ 4 * w v) volume := by
    have hc4 : Continuous (fun v : EuclideanSpace ℝ (Fin d) ↦ ‖v‖ ^ 4 * w v) :=
      (continuous_norm.pow 4).mul hw_cont
    refine hc4.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 2) fun v hv ↦ ?_)
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra hlt; push Not at hlt
    exact hv (by simp [w, velUnitBump_eq_zero hlt.le])
  have ha0_pos : 0 < ∫ v, w v := by
    refine integral_ball_pos_of_continuous_nonneg hw_cont hw_nn hw0_int (w0 := 0) ?_
    simp only [w, velUnitBump_eq_one (by norm_num : ‖(0 : EuclideanSpace ℝ (Fin d))‖ ≤ 1),
      one_mul]
    exact sqrt_standardMaxwellian_pos _
  let a0 := ∫ v, w v
  let b0 := ∫ v, ‖v‖ ^ 2 * w v
  let c0 := ∫ v, ‖v‖ ^ 4 * w v
  let lam := b0 / a0
  have hquad_int : Integrable (fun v ↦ (‖v‖ ^ 2 - lam) ^ 2 * w v) volume := by
    have heq : (fun v : EuclideanSpace ℝ (Fin d) ↦ (‖v‖ ^ 2 - lam) ^ 2 * w v) =
        fun v ↦ ‖v‖ ^ 4 * w v - (2 * lam) * (‖v‖ ^ 2 * w v) + lam ^ 2 * w v := by
      ext v; ring
    rw [heq]
    exact (hw4_int.sub (hw2_int.const_mul (2 * lam))).add (hw0_int.const_mul (lam ^ 2))
  have hquad_val : (∫ v, (‖v‖ ^ 2 - lam) ^ 2 * w v) = c0 - b0 ^ 2 / a0 := by
    have heq : (fun v : EuclideanSpace ℝ (Fin d) ↦ (‖v‖ ^ 2 - lam) ^ 2 * w v) =
        fun v ↦ ‖v‖ ^ 4 * w v - (2 * lam) * (‖v‖ ^ 2 * w v) + lam ^ 2 * w v := by
      ext v; ring
    have h12 : Integrable (fun v ↦ ‖v‖ ^ 4 * w v - (2 * lam) * (‖v‖ ^ 2 * w v)) volume :=
      hw4_int.sub (hw2_int.const_mul (2 * lam))
    have h3 : Integrable (fun v ↦ lam ^ 2 * w v) volume := hw0_int.const_mul (lam ^ 2)
    rw [heq, integral_add h12 h3, integral_sub hw4_int (hw2_int.const_mul (2 * lam)),
      integral_const_mul, integral_const_mul]
    change c0 - 2 * lam * b0 + lam ^ 2 * a0 = c0 - b0 ^ 2 / a0
    dsimp only [lam]
    field_simp [ha0_pos.ne']
    ring
  have hquad_pos : 0 < ∫ v, (‖v‖ ^ 2 - lam) ^ 2 * w v := by
    let p0 : EuclideanSpace ℝ (Fin d) := 0
    let p1 : EuclideanSpace ℝ (Fin d) :=
      (1 / 2 : ℝ) • EuclideanSpace.single ⟨0, by omega⟩ 1
    have hp0_norm : ‖p0‖ = 0 := norm_zero
    have hp1_norm : ‖p1‖ = 1 / 2 := by
      simp [p1, norm_smul, PiLp.norm_single]
    have hpick : ∃ p : EuclideanSpace ℝ (Fin d), ‖p‖ ≤ 1 ∧ ‖p‖ ^ 2 - lam ≠ 0 := by
      by_cases hlam0 : lam = 0
      · exact ⟨p1, by rw [hp1_norm]; norm_num, by rw [hp1_norm, hlam0]; norm_num⟩
      · exact ⟨p0, by rw [hp0_norm]; norm_num, by rw [hp0_norm]; simpa using hlam0⟩
    obtain ⟨p, hp_le, hp_ne⟩ := hpick
    refine integral_ball_pos_of_continuous_nonneg
      (((continuous_norm.pow 2).sub continuous_const).pow 2 |>.mul hw_cont)
      (fun v ↦ mul_nonneg (sq_nonneg _) (hw_nn v)) hquad_int (w0 := p) ?_
    have hw_p : 0 < w p := by
      dsimp only [w]
      rw [velUnitBump_eq_one hp_le, one_mul]
      exact sqrt_standardMaxwellian_pos p
    exact mul_pos (sq_pos_iff.mpr hp_ne) hw_p
  have hc_det : corrDet d = (a0 * c0 - b0 ^ 2) / Real.sqrt (2 * d) := by
    dsimp only [corrDet]
    have h1 : (∫ v, corrFun0 v * guoBasis d 0 v) = a0 := by
      simp [corrFun0, guoBasis_zero, w, a0]
    have h2 : (∫ v, corrFunEn v * guoBasis d 0 v) = b0 := by
      refine integral_congr_ae (.of_forall fun v ↦ ?_)
      simp [corrFunEn, guoBasis_zero, w]; ring
    have h3 : (∫ v, corrFun0 v * guoBasis d ⟨d + 1, by omega⟩ v) =
        (b0 - d * a0) / Real.sqrt (2 * d) := by
      have heq : (fun v : EuclideanSpace ℝ (Fin d) ↦
            corrFun0 v * guoBasis d ⟨d + 1, by omega⟩ v) =
          fun v ↦ (Real.sqrt (2 * d))⁻¹ * (‖v‖ ^ 2 * w v - (d : ℝ) * w v) := by
        ext v; simp [corrFun0, guoBasis_energy, w]; ring
      rw [heq, integral_const_mul, integral_sub hw2_int (hw0_int.const_mul _),
        integral_const_mul]
      change (Real.sqrt (2 * d))⁻¹ * (b0 - d * a0) = _
      ring
    have h4 : (∫ v, corrFunEn v * guoBasis d ⟨d + 1, by omega⟩ v) =
        (c0 - d * b0) / Real.sqrt (2 * d) := by
      have heq : (fun v : EuclideanSpace ℝ (Fin d) ↦
            corrFunEn v * guoBasis d ⟨d + 1, by omega⟩ v) =
          fun v ↦ (Real.sqrt (2 * d))⁻¹ *
            (‖v‖ ^ 4 * w v - (d : ℝ) * (‖v‖ ^ 2 * w v)) := by
        ext v; simp [corrFunEn, guoBasis_energy, w]; ring
      rw [heq, integral_const_mul, integral_sub hw4_int (hw2_int.const_mul _),
        integral_const_mul]
      change (Real.sqrt (2 * d))⁻¹ * (c0 - d * b0) = _
      ring
    rw [h1, h2, h3, h4]
    ring
  rw [hc_det]
  have hsq2d : 0 < Real.sqrt (2 * d) := Real.sqrt_pos.mpr (by positivity)
  have hnum : 0 < a0 * c0 - b0 ^ 2 := by
    have heq : a0 * c0 - b0 ^ 2 = a0 * (c0 - b0 ^ 2 / a0) := by
      rw [mul_sub, mul_div_cancel₀ _ ha0_pos.ne']
    rw [heq, ← hquad_val]
    exact mul_pos ha0_pos hquad_pos
  exact div_pos hnum hsq2d

private lemma corrDiag_pos {d : ℕ} (i : Fin d) :
    0 < ∫ v : EuclideanSpace ℝ (Fin d),
      corrFunCoord i v * guoBasis d ⟨i.1 + 1, by omega⟩ v := by
  let f : EuclideanSpace ℝ (Fin d) → ℝ := fun v ↦
    (v i) ^ 2 * velUnitBump v * Real.sqrt (standardMaxwellian d v)
  have hf_cont : Continuous f :=
    (((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).pow 2).mul
      contDiff_velUnitBump.continuous).mul (contDiff_sqrt_standardMaxwellian d).continuous
  have hf_nn : ∀ v, 0 ≤ f v := fun v ↦
    mul_nonneg (mul_nonneg (sq_nonneg _) (velUnitBump_nonneg v))
      (sqrt_standardMaxwellian_pos v).le
  have hf_eq : (fun v ↦ corrFunCoord i v * guoBasis d ⟨i.1 + 1, by omega⟩ v) = f := by
    ext v; simp only [corrFunCoord, guoBasis_coord, f]; ring
  have hf_int : Integrable f volume := by
    rw [← hf_eq]
    exact integrable_compact_mul_guoBasis (d := d) (contDiff_corrFunCoord i).continuous
      (fun v hv ↦ by simp [corrFunCoord, velUnitBump_eq_zero hv.le]) ⟨i.1 + 1, by omega⟩
  rw [hf_eq]
  refine integral_ball_pos_of_continuous_nonneg hf_cont hf_nn hf_int
    (w0 := (1 / 2 : ℝ) • EuclideanSpace.single i 1) ?_
  have hnorm : ‖(1 / 2 : ℝ) • EuclideanSpace.single i (1 : ℝ)‖ ≤ 1 := by
    simp [norm_smul, PiLp.norm_single]; norm_num
  have hvi : ((1 / 2 : ℝ) • EuclideanSpace.single i (1 : ℝ)) i = 1 / 2 := by
    simp [PiLp.smul_apply]
  dsimp only [f]
  rw [velUnitBump_eq_one hnorm, hvi]
  exact mul_pos (mul_pos (by norm_num) (by norm_num)) (sqrt_standardMaxwellian_pos _)

private lemma corrOrthog (d : ℕ) :
    (∀ i : Fin d,
      (∫ v : EuclideanSpace ℝ (Fin d),
        corrFun0 v * guoBasis d ⟨i.1 + 1, by omega⟩ v) = 0 ∧
      (∫ v : EuclideanSpace ℝ (Fin d),
        corrFunEn v * guoBasis d ⟨i.1 + 1, by omega⟩ v) = 0 ∧
      (∫ v : EuclideanSpace ℝ (Fin d), corrFunCoord i v * guoBasis d 0 v) = 0 ∧
      (∫ v : EuclideanSpace ℝ (Fin d),
        corrFunCoord i v * guoBasis d ⟨d + 1, by omega⟩ v) = 0) ∧
    (∀ i k : Fin d, i ≠ k →
      (∫ v : EuclideanSpace ℝ (Fin d),
        corrFunCoord i v * guoBasis d ⟨k.1 + 1, by omega⟩ v) = 0) := by
  have hflip_zero : ∀ (i : Fin d) (F : EuclideanSpace ℝ (Fin d) → ℝ),
      (∀ v, F (WithLp.toLp 2 (fun k ↦ if k = i then -v k else v k)) = -F v) →
      (∫ v, F v) = 0 := by
    intro i F hodd
    have hs := integral_flipCoord_eq_self i F
    simp_rw [hodd] at hs
    rw [integral_neg] at hs
    linarith
  have hnorm_flip : ∀ (i : Fin d) (v : EuclideanSpace ℝ (Fin d)),
      ‖(WithLp.toLp 2 (fun k ↦ if k = i then -v k else v k) :
        EuclideanSpace ℝ (Fin d))‖ = ‖v‖ := by
    intro i v
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
      EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    change |if k = i then -v k else v k| ^ 2 = |v k| ^ 2
    split_ifs <;> simp
  have hM_flip : ∀ (i : Fin d) (v : EuclideanSpace ℝ (Fin d)),
      standardMaxwellian d (WithLp.toLp 2 (fun k ↦ if k = i then -v k else v k)) =
        standardMaxwellian d v := by
    intro i v
    rw [standardMaxwellian_apply, standardMaxwellian_apply, globalMaxwellian_apply,
      globalMaxwellian_apply]
    simp only [sub_zero, hnorm_flip i v]
  refine ⟨fun i ↦ ⟨?_, ?_, ?_, ?_⟩, fun i k hik ↦ ?_⟩
  · refine hflip_zero i _ fun v ↦ ?_
    simp only [corrFun0, guoBasis_coord, flipCoord_apply_velUnitBump, hM_flip]
    simp
  · refine hflip_zero i _ fun v ↦ ?_
    simp only [corrFunEn, guoBasis_coord, flipCoord_apply_velUnitBump, hnorm_flip, hM_flip]
    simp
  · refine hflip_zero i _ fun v ↦ ?_
    simp only [corrFunCoord, guoBasis_zero, flipCoord_apply_velUnitBump, hM_flip]
    simp
  · refine hflip_zero i _ fun v ↦ ?_
    simp only [corrFunCoord, guoBasis_energy, flipCoord_apply_velUnitBump, hnorm_flip, hM_flip]
    simp
  · refine hflip_zero i _ fun v ↦ ?_
    simp only [corrFunCoord, guoBasis_coord, flipCoord_apply_velUnitBump, hM_flip]
    have hki : k ≠ i := hik.symm
    simp [hki]

private noncomputable def approxCorr {d : ℕ}
    (h₀ : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) (n : ℕ)
    (v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  let I : Fin (d + 2) → ℝ := fun j ↦
    ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
      (velRadCutoff (n + 4 : ℝ) q.2 * h₀ q.1 q.2) * guoBasis d j q.2
  let m00 := ∫ w : EuclideanSpace ℝ (Fin d), corrFun0 w * guoBasis d 0 w
  let m01 := ∫ w : EuclideanSpace ℝ (Fin d), corrFunEn w * guoBasis d 0 w
  let m10 := ∫ w : EuclideanSpace ℝ (Fin d), corrFun0 w * guoBasis d ⟨d + 1, by omega⟩ w
  let m11 := ∫ w : EuclideanSpace ℝ (Fin d), corrFunEn w * guoBasis d ⟨d + 1, by omega⟩ w
  let a0 := (m11 * I 0 - m01 * I ⟨d + 1, by omega⟩) / corrDet d
  let a1 := (m00 * I ⟨d + 1, by omega⟩ - m10 * I 0) / corrDet d
  a0 * corrFun0 v + a1 * corrFunEn v +
    ∑ i : Fin d,
      (I ⟨i.1 + 1, by omega⟩ /
        ∫ w : EuclideanSpace ℝ (Fin d),
          corrFunCoord i w * guoBasis d ⟨i.1 + 1, by omega⟩ w) *
        corrFunCoord i v

private lemma integrable_phase_mul_guoBasis_cutoff {d : ℕ}
    {f : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_sm : IsPhaseSmooth d ∞ f)
    (hf_fin : ∀ k : ℕ, phaseSobolevENorm k f < ⊤)
    (g : EuclideanSpace ℝ (Fin d) → ℝ) (hg_cont : Continuous g)
    (hg_bd : ∀ v, |g v| ≤ 1) (j : Fin (d + 2)) :
    Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (g q.2 * f q.1 q.2) * guoBasis d j q.2) (volume.prod volume) := by
  have hbdd := HasPhaseBoundedDerivs.of_phaseSobolevENorm_lt_top (N := d + 3) (k := 0)
    (by omega) (hf_sm.of_infty (k := d + 3)) (hf_fin (d + 3))
  have hf_int := integrable_phase_mul_guoBasis hbdd j
  refine hf_int.abs.mono' ?_ (.of_forall fun q ↦ ?_)
  · exact (((hg_cont.comp continuous_snd).aestronglyMeasurable.mul
      (hf_sm.of_infty (k := 0)).continuous.aestronglyMeasurable).mul
      ((measurable_guoBasis d j).comp measurable_snd).aestronglyMeasurable)
  · rw [Real.norm_eq_abs, abs_mul, abs_mul]
    calc |g q.2| * |f q.1 q.2| * |guoBasis d j q.2|
        ≤ 1 * |f q.1 q.2| * |guoBasis d j q.2| :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (hg_bd q.2) (abs_nonneg _)) (abs_nonneg _)
      _ = |f q.1 q.2 * guoBasis d j q.2| := by rw [one_mul, abs_mul]

private lemma tendsto_finset_sum_zero' {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (nhds 0)) :
    Tendsto (fun n ↦ ∑ i ∈ s, f i n) atTop (nhds 0) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    have hsum : (fun n ↦ ∑ i ∈ insert a s, f i n) = fun n ↦ f a n + ∑ i ∈ s, f i n :=
      funext fun n ↦ Finset.sum_insert ha
    rw [hsum, show (0 : ℝ) = 0 + 0 by ring]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum' {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ x, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    have hf' : ∀ i ∈ s, Integrable (f i) μ := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hsum : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x :=
      funext fun x ↦ Finset.sum_insert ha
    have hint_s : Integrable (fun x ↦ ∑ i ∈ s, f i x) μ :=
      integrable_finset_sum_macro s hf'
    rw [hsum, integral_add (hf a (Finset.mem_insert_self a s)) hint_s,
      Finset.sum_insert ha, ih hf']

private lemma tendsto_velRadCutoff_mul_guoBasis_integral {d : ℕ}
    {h₀ : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hh₀_sm : IsPhaseSmooth d ∞ h₀)
    (hh₀_fin : ∀ k : ℕ, phaseSobolevENorm k h₀ < ⊤)
    (hh₀_zero : ∀ j : Fin (d + 2),
      (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
        h₀ q.1 q.2 * guoBasis d j q.2) = 0)
    (j : Fin (d + 2)) :
    Tendsto (fun n : ℕ ↦
      ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
        (velRadCutoff (n + 4 : ℝ) q.2 * h₀ q.1 q.2) * guoBasis d j q.2)
      atTop (nhds 0) := by
    have hbdd := HasPhaseBoundedDerivs.of_phaseSobolevENorm_lt_top (N := d + 3) (k := 0)
      (by omega) hh₀_sm.of_infty (hh₀_fin (d + 3))
    have hint0 := integrable_phase_mul_guoBasis hbdd j
    have hsub_eq : ∀ n, (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
        (velRadCutoff (n + 4 : ℝ) q.2 * h₀ q.1 q.2) * guoBasis d j q.2) =
        ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
          (velRadCutoff (n + 4 : ℝ) q.2 * h₀ q.1 q.2 - h₀ q.1 q.2) *
            guoBasis d j q.2 := by
      intro n
      have hint_cut := integrable_phase_mul_guoBasis_cutoff hh₀_sm hh₀_fin
        (velRadCutoff (n + 4 : ℝ)) (contDiff_velRadCutoff _).continuous (fun v ↦ by
          rw [abs_of_nonneg (velRadCutoff_nonneg _)]; exact velRadCutoff_le_one _) j
      have heq_f : (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          (velRadCutoff (n + 4 : ℝ) q.2 * h₀ q.1 q.2 - h₀ q.1 q.2) * guoBasis d j q.2) =
          fun q ↦ (velRadCutoff (n + 4 : ℝ) q.2 * h₀ q.1 q.2) * guoBasis d j q.2 -
            h₀ q.1 q.2 * guoBasis d j q.2 := by ext q; ring
      rw [heq_f, Measure.volume_eq_prod, integral_sub hint_cut hint0,
        ← Measure.volume_eq_prod, hh₀_zero j, sub_zero]
    simp_rw [hsub_eq]
    have hcut0 := tendsto_phaseNormSq_velRadCutoff_sub hh₀_sm hh₀_fin 0
    have hcut_l2 : Tendsto (fun n : ℕ ↦
        ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
          (velRadCutoff (n + 4 : ℝ) q.2 * h₀ q.1 q.2 - h₀ q.1 q.2) ^ 2)
        atTop (nhds 0) := by
      have h0 : (0, 0) ∈ phaseMultiIndices d 0 := mem_phaseMultiIndices.mpr (by simp)
      have hle : ∀ n : ℕ, ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
          (velRadCutoff (n + 4 : ℝ) q.2 * h₀ q.1 q.2 - h₀ q.1 q.2) ^ 2 ≤
          phaseNormSq d 0 (fun x v ↦ velRadCutoff (n + 4 : ℝ) v * h₀ x v - h₀ x v) := by
        intro n
        have hterm : (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
            (velRadCutoff (n + 4 : ℝ) q.2 * h₀ q.1 q.2 - h₀ q.1 q.2) ^ 2) =
            ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
              (phasePartialDeriv 0 0
                (fun x v ↦ velRadCutoff (n + 4 : ℝ) v * h₀ x v - h₀ x v) q.1 q.2) ^ 2 := by
          simp_rw [phasePartialDeriv_zero_zero]
        rw [hterm, phaseNormSq_def]
        exact Finset.single_le_sum
          (f := fun p : (Fin d → ℕ) × (Fin d → ℕ) ↦
            ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
              (phasePartialDeriv p.1 p.2
                (fun x v ↦ velRadCutoff (n + 4 : ℝ) v * h₀ x v - h₀ x v) q.1 q.2) ^ 2)
          (fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) h0
      have h0_le : ∀ n : ℕ, 0 ≤ ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
          (velRadCutoff (n + 4 : ℝ) q.2 * h₀ q.1 q.2 - h₀ q.1 q.2) ^ 2 :=
        fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hcut0
        (Eventually.of_forall h0_le) (Eventually.of_forall hle)
    have hbasis_sq : Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (guoBasis d j q.2) ^ 2) (volume.prod volume) := by
      have h1 : Integrable (fun v ↦ (guoBasis d j v) ^ 2) volume := by
        obtain ⟨C, _, hC⟩ := guoBasis_abs_le d j
        refine ((integrable_rpow_norm_standardMaxwellian d 2).const_mul (4 * C ^ 2)).mono'
          (((measurable_guoBasis d j).pow_const 2).aestronglyMeasurable)
          (.of_forall fun v ↦ ?_)
        have hMnn : 0 ≤ standardMaxwellian d v :=
          (globalMaxwellian_pos (u := 0) one_pos one_pos v).le
        rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
        have h4 : (1 + ‖v‖) ^ 4 ≤ 4 * (1 + ‖v‖ ^ 2) ^ 2 := by
          have hlin : (1 + ‖v‖) ^ 2 ≤ 2 * (1 + ‖v‖ ^ 2) := by
            nlinarith [sq_nonneg (‖v‖ - 1)]
          calc (1 + ‖v‖) ^ 4 = ((1 + ‖v‖) ^ 2) ^ 2 := by ring
            _ ≤ (2 * (1 + ‖v‖ ^ 2)) ^ 2 := pow_le_pow_left₀ (by positivity) hlin 2
            _ = 4 * (1 + ‖v‖ ^ 2) ^ 2 := by ring
        calc |guoBasis d j v| ^ 2
            ≤ (C * (1 + ‖v‖) ^ 2 * Real.sqrt (standardMaxwellian d v)) ^ 2 :=
              pow_le_pow_left₀ (abs_nonneg _) (hC v) 2
          _ = C ^ 2 * (1 + ‖v‖) ^ 4 * standardMaxwellian d v := by
              rw [mul_pow, mul_pow, Real.sq_sqrt hMnn]; ring
          _ ≤ C ^ 2 * (4 * (1 + ‖v‖ ^ 2) ^ 2) * standardMaxwellian d v := by gcongr
          _ = (4 * C ^ 2) * ((1 + ‖v‖ ^ 2) ^ (2 : ℝ) * standardMaxwellian d v) := by
              rw [show (1 + ‖v‖ ^ 2) ^ (2 : ℝ) = (1 + ‖v‖ ^ 2) ^ (2 : ℕ) by norm_num]
              ring
      have hfub : Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          (1 : ℝ) * (guoBasis d j q.2) ^ 2)
          ((volume : Measure (UnitAddTorus (Fin d))).prod volume) :=
        Integrable.mul_prod (integrable_const (1 : ℝ)) h1
      simpa [Measure.volume_eq_prod] using hfub
    rw [Metric.tendsto_atTop]
    intro ε hε
    let B := 1 + ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
      (guoBasis d j q.2) ^ 2
    have hB_pos : 0 < B := by
      have : 0 ≤ ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
          (guoBasis d j q.2) ^ 2 :=
        integral_nonneg fun _ ↦ sq_nonneg _
      linarith
    let r : ℝ := ε / (2 * B)
    have hr_pos : 0 < r := div_pos hε (by linarith)
    obtain ⟨N0, hN0⟩ := (Metric.tendsto_atTop.mp hcut_l2) (r * ε / 2) (by positivity)
    refine ⟨N0, fun n hn ↦ ?_⟩
    rw [Real.dist_eq, sub_zero]
    have hint_gn : Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (velRadCutoff (n + 4 : ℝ) q.2 * h₀ q.1 q.2 - h₀ q.1 q.2) ^ 2)
        (volume.prod volume) := by
      have hcut_sm : IsPhaseSmooth d ∞ (fun x v ↦ velRadCutoff (n + 4 : ℝ) v * h₀ x v) :=
        IsPhaseSmooth.mul (fun _ ↦ (contDiff_velRadCutoff _).comp contDiff_snd) hh₀_sm
      have hsm_gn : IsPhaseSmooth d ∞
          (fun x v ↦ velRadCutoff (n + 4 : ℝ) v * h₀ x v - h₀ x v) :=
        hcut_sm.sub hh₀_sm
      have h0_l2 := integrable_sq_phasePartialDeriv_of_phaseSobolevENorm_lt_top
        (hh₀_sm.of_infty (k := 0)) (hh₀_fin 0) (α := 0) (β := 0) (by simp)
      refine (h0_l2.const_mul 4).mono'
        (((hsm_gn.of_infty (k := 0)).continuous.pow 2).aestronglyMeasurable)
        (.of_forall fun y ↦ ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _), phasePartialDeriv_zero_zero]
      have hbd1 : |velRadCutoff (n + 4 : ℝ) y.2| ≤ 1 := by
        rw [abs_of_nonneg (velRadCutoff_nonneg _)]
        exact velRadCutoff_le_one _
      have hbd2 : |velRadCutoff (n + 4 : ℝ) y.2 - 1| ≤ 2 := by
        have h01 : |(0 : ℝ) - 1| = 1 := by norm_num
        have htri := abs_sub_le (velRadCutoff (n + 4 : ℝ) y.2) 0 1
        rw [sub_zero, h01] at htri
        linarith
      have hsq_le : (velRadCutoff (n + 4 : ℝ) y.2 - 1) ^ 2 ≤ 4 := by
        calc (velRadCutoff (n + 4 : ℝ) y.2 - 1) ^ 2
            = |velRadCutoff (n + 4 : ℝ) y.2 - 1| ^ 2 := (sq_abs _).symm
          _ ≤ 2 ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hbd2 2
          _ = 4 := by norm_num
      calc (velRadCutoff (n + 4 : ℝ) y.2 * h₀ y.1 y.2 - h₀ y.1 y.2) ^ 2
          = (velRadCutoff (n + 4 : ℝ) y.2 - 1) ^ 2 * (h₀ y.1 y.2) ^ 2 := by ring
        _ ≤ 4 * (h₀ y.1 y.2) ^ 2 := mul_le_mul_of_nonneg_right hsq_le (sq_nonneg _)
    have hcs : |∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
        (velRadCutoff (n + 4 : ℝ) q.2 * h₀ q.1 q.2 - h₀ q.1 q.2) * guoBasis d j q.2| ≤
        (r⁻¹ * ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
            (velRadCutoff (n + 4 : ℝ) q.2 * h₀ q.1 q.2 - h₀ q.1 q.2) ^ 2) +
          r * ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
            (guoBasis d j q.2) ^ 2 := by
      have hint_prod : Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          (velRadCutoff (n + 4 : ℝ) q.2 * h₀ q.1 q.2 - h₀ q.1 q.2) * guoBasis d j q.2)
          (volume.prod volume) := by
        have hcut_i := integrable_phase_mul_guoBasis_cutoff hh₀_sm hh₀_fin
          (velRadCutoff (n + 4 : ℝ)) (contDiff_velRadCutoff _).continuous (fun v ↦ by
            rw [abs_of_nonneg (velRadCutoff_nonneg _)]; exact velRadCutoff_le_one _) j
        have heq : (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
            (velRadCutoff (n + 4 : ℝ) q.2 * h₀ q.1 q.2 - h₀ q.1 q.2) * guoBasis d j q.2) =
            fun q ↦ (velRadCutoff (n + 4 : ℝ) q.2 * h₀ q.1 q.2) * guoBasis d j q.2 -
              h₀ q.1 q.2 * guoBasis d j q.2 := by ext q; ring
        rw [heq]; exact hcut_i.sub hint0
      have hpt : ∀ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
          |(velRadCutoff (n + 4 : ℝ) q.2 * h₀ q.1 q.2 - h₀ q.1 q.2) * guoBasis d j q.2| ≤
          r⁻¹ * (velRadCutoff (n + 4 : ℝ) q.2 * h₀ q.1 q.2 - h₀ q.1 q.2) ^ 2 +
            r * (guoBasis d j q.2) ^ 2 := by
        intro q
        rw [abs_mul]
        let a := |velRadCutoff (n + 4 : ℝ) q.2 * h₀ q.1 q.2 - h₀ q.1 q.2|
        let b := |guoBasis d j q.2|
        have h0 : 0 ≤ (Real.sqrt r⁻¹ * a - Real.sqrt r * b) ^ 2 := sq_nonneg _
        have hid : (Real.sqrt r⁻¹ * a - Real.sqrt r * b) ^ 2 =
            r⁻¹ * a ^ 2 + r * b ^ 2 - 2 * a * b := by
          calc (Real.sqrt r⁻¹ * a - Real.sqrt r * b) ^ 2
              = (Real.sqrt r⁻¹) ^ 2 * a ^ 2 + (Real.sqrt r) ^ 2 * b ^ 2 -
                  2 * (Real.sqrt r⁻¹ * Real.sqrt r) * a * b := by ring
            _ = r⁻¹ * a ^ 2 + r * b ^ 2 - 2 * a * b := by
                rw [Real.sq_sqrt (inv_nonneg.mpr hr_pos.le), Real.sq_sqrt hr_pos.le,
                  ← Real.sqrt_mul (inv_nonneg.mpr hr_pos.le),
                  inv_mul_cancel₀ hr_pos.ne', Real.sqrt_one]; ring
        have hab : 0 ≤ a * b := mul_nonneg (abs_nonneg _) (abs_nonneg _)
        have hsq_a : a ^ 2 = (velRadCutoff (n + 4 : ℝ) q.2 * h₀ q.1 q.2 - h₀ q.1 q.2) ^ 2 :=
          sq_abs _
        have hsq_b : b ^ 2 = (guoBasis d j q.2) ^ 2 := sq_abs _
        change a * b ≤ _
        rw [← hsq_a, ← hsq_b]
        linarith
      have h1 : |∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
            (velRadCutoff (n + 4 : ℝ) q.2 * h₀ q.1 q.2 - h₀ q.1 q.2) * guoBasis d j q.2| ≤
          ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
            |(velRadCutoff (n + 4 : ℝ) q.2 * h₀ q.1 q.2 - h₀ q.1 q.2) * guoBasis d j q.2| :=
        abs_integral_le_integral_abs
      have h2 : ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
          |(velRadCutoff (n + 4 : ℝ) q.2 * h₀ q.1 q.2 - h₀ q.1 q.2) * guoBasis d j q.2| ≤
          ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
            r⁻¹ * (velRadCutoff (n + 4 : ℝ) q.2 * h₀ q.1 q.2 - h₀ q.1 q.2) ^ 2 +
            r * (guoBasis d j q.2) ^ 2 := by
        rw [Measure.volume_eq_prod]
        exact integral_mono hint_prod.abs ((hint_gn.const_mul _).add (hbasis_sq.const_mul _)) hpt
      rw [Measure.volume_eq_prod, integral_add (hint_gn.const_mul _) (hbasis_sq.const_mul _),
        integral_const_mul, integral_const_mul, ← Measure.volume_eq_prod] at h2
      exact h1.trans h2
    have hgn_lt : ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
        (velRadCutoff (n + 4 : ℝ) q.2 * h₀ q.1 q.2 - h₀ q.1 q.2) ^ 2 < r * ε / 2 := by
      have hdist := hN0 n hn
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)] at hdist
      exact hdist
    have ht1 : r⁻¹ * ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
        (velRadCutoff (n + 4 : ℝ) q.2 * h₀ q.1 q.2 - h₀ q.1 q.2) ^ 2 < ε / 2 := by
      calc r⁻¹ * ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
            (velRadCutoff (n + 4 : ℝ) q.2 * h₀ q.1 q.2 - h₀ q.1 q.2) ^ 2
          < r⁻¹ * (r * ε / 2) := mul_lt_mul_of_pos_left hgn_lt (inv_pos.mpr hr_pos)
        _ = (r⁻¹ * r) * (ε / 2) := by ring
        _ = ε / 2 := by rw [inv_mul_cancel₀ hr_pos.ne', one_mul]
    have ht2 : r * ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
        (guoBasis d j q.2) ^ 2 ≤ ε / 2 := by
      have hB_le : ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
          (guoBasis d j q.2) ^ 2 ≤ B := by dsimp [B]; linarith
      calc r * ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
            (guoBasis d j q.2) ^ 2
          ≤ r * B := mul_le_mul_of_nonneg_left hB_le hr_pos.le
        _ = ε / 2 := by dsimp [r]; field_simp [hB_pos.ne']
    linarith

private lemma corrComb_phasePartialDeriv_sq_integral_le {d : ℕ}
    (p : (Fin d → ℕ) × (Fin d → ℕ)) (a0 a1 : ℝ) (bi : Fin d → ℝ) :
    (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
      (phasePartialDeriv p.1 p.2 (fun _ w ↦
        a0 * corrFun0 w + a1 * corrFunEn w + ∑ i : Fin d, bi i * corrFunCoord i w)
        q.1 q.2) ^ 2) ≤
      (3 * (d : ℝ) + 3) * (a0 ^ 2 *
        (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
          (phasePartialDeriv p.1 p.2 (fun _ v ↦ corrFun0 v) q.1 q.2) ^ 2) +
        a1 ^ 2 * (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
          (phasePartialDeriv p.1 p.2 (fun _ v ↦ corrFunEn v) q.1 q.2) ^ 2) +
        ∑ i : Fin d, (bi i) ^ 2 * (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
          (phasePartialDeriv p.1 p.2 (fun _ v ↦ corrFunCoord i v) q.1 q.2) ^ 2)) := by
  have hc0_sm : IsPhaseSmooth d ∞ (fun (_ : UnitAddTorus (Fin d)) v ↦ corrFun0 v) :=
    fun _ ↦ contDiff_corrFun0.comp contDiff_snd
  have hc1_sm : IsPhaseSmooth d ∞ (fun (_ : UnitAddTorus (Fin d)) v ↦ corrFunEn v) :=
    fun _ ↦ contDiff_corrFunEn.comp contDiff_snd
  have hci_sm : ∀ i : Fin d,
      IsPhaseSmooth d ∞ (fun (_ : UnitAddTorus (Fin d)) v ↦ corrFunCoord i v) :=
    fun i _ ↦ (contDiff_corrFunCoord i).comp contDiff_snd
  have hsm0 : IsPhaseSmooth d ∞ (fun _ v ↦ a0 * corrFun0 v) := hc0_sm.const_mul _
  have hsm1 : IsPhaseSmooth d ∞ (fun _ v ↦ a1 * corrFunEn v) := hc1_sm.const_mul _
  have hsmc : ∀ i : Fin d, IsPhaseSmooth d ∞ (fun _ v ↦ bi i * corrFunCoord i v) :=
    fun i ↦ (hci_sm i).const_mul _
  have hsplit_d : ∀ x v,
      phasePartialDeriv p.1 p.2 (fun _ w ↦
          a0 * corrFun0 w + a1 * corrFunEn w + ∑ i : Fin d, bi i * corrFunCoord i w) x v =
        a0 * phasePartialDeriv p.1 p.2 (fun _ w ↦ corrFun0 w) x v +
        a1 * phasePartialDeriv p.1 p.2 (fun _ w ↦ corrFunEn w) x v +
        ∑ i : Fin d, bi i *
          phasePartialDeriv p.1 p.2 (fun _ w ↦ corrFunCoord i w) x v := by
    intro x v
    have hfun_eq : (fun (_ : UnitAddTorus (Fin d)) w ↦
        a0 * corrFun0 w + a1 * corrFunEn w + ∑ i : Fin d, bi i * corrFunCoord i w) =
        ((fun _ w ↦ a0 * corrFun0 w) + (fun _ w ↦ a1 * corrFunEn w)) +
          fun _ w ↦ ∑ i : Fin d, bi i * corrFunCoord i w := rfl
    rw [hfun_eq, phasePartialDeriv_add p.1 p.2 (hsm0.add hsm1).of_infty
      (IsPhaseSmooth.sum Finset.univ _ fun i _ ↦ hsmc i).of_infty,
      phasePartialDeriv_add p.1 p.2 hsm0.of_infty hsm1.of_infty,
      phasePartialDeriv_sum Finset.univ p.1 p.2 _ (fun i _ ↦ (hsmc i).of_infty)]
    change phasePartialDeriv p.1 p.2 (a0 • fun _ w ↦ corrFun0 w) x v +
        phasePartialDeriv p.1 p.2 (a1 • fun _ w ↦ corrFunEn w) x v +
        ∑ i : Fin d, phasePartialDeriv p.1 p.2 (bi i • fun _ w ↦ corrFunCoord i w) x v = _
    rw [phasePartialDeriv_const_mul, phasePartialDeriv_const_mul]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [phasePartialDeriv_const_mul]; rfl
  have hsq_pt : ∀ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
      (phasePartialDeriv p.1 p.2 (fun _ w ↦
          a0 * corrFun0 w + a1 * corrFunEn w + ∑ i : Fin d, bi i * corrFunCoord i w)
          q.1 q.2) ^ 2 ≤
        (3 * (d : ℝ) + 3) * ((a0 * phasePartialDeriv p.1 p.2
            (fun _ w ↦ corrFun0 w) q.1 q.2) ^ 2 +
          (a1 * phasePartialDeriv p.1 p.2
            (fun _ w ↦ corrFunEn w) q.1 q.2) ^ 2 +
          ∑ i : Fin d, (bi i * phasePartialDeriv p.1 p.2
            (fun _ w ↦ corrFunCoord i w) q.1 q.2) ^ 2) := by
    intro q
    rw [hsplit_d q.1 q.2]
    let g0 := a0 * phasePartialDeriv p.1 p.2 (fun _ w ↦ corrFun0 w) q.1 q.2
    let g1 := a1 * phasePartialDeriv p.1 p.2 (fun _ w ↦ corrFunEn w) q.1 q.2
    let gi := fun i : Fin d ↦
      bi i * phasePartialDeriv p.1 p.2 (fun _ w ↦ corrFunCoord i w) q.1 q.2
    have hsum_cs : (∑ i : Fin d, gi i) ^ 2 ≤ (d : ℝ) * ∑ i : Fin d, (gi i) ^ 2 := by
      have hnn : 0 ≤ ∑ i : Fin d, ∑ j : Fin d, (gi i - gi j) ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have hexp : ∑ i : Fin d, ∑ j : Fin d, (gi i - gi j) ^ 2 =
          2 * (d : ℝ) * ∑ i : Fin d, (gi i) ^ 2 - 2 * (∑ i : Fin d, gi i) ^ 2 := by
        simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum,
          ← Finset.sum_mul]
        rw [← Finset.mul_sum]
        ring
      linarith
    have hcs3 : (g0 + g1 + ∑ i : Fin d, gi i) ^ 2 ≤
        3 * (g0 ^ 2 + g1 ^ 2 + (∑ i : Fin d, gi i) ^ 2) := by
      nlinarith [sq_nonneg (g0 - g1), sq_nonneg (g0 - ∑ i : Fin d, gi i),
        sq_nonneg (g1 - ∑ i : Fin d, gi i)]
    have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    have hnn1 : 0 ≤ g0 ^ 2 + g1 ^ 2 := add_nonneg (sq_nonneg _) (sq_nonneg _)
    have hnn2 : 0 ≤ ∑ i : Fin d, (gi i) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have h3' : 3 * (g0 ^ 2 + g1 ^ 2 + (∑ i : Fin d, gi i) ^ 2) ≤
        (3 * (d : ℝ) + 3) * (g0 ^ 2 + g1 ^ 2 + ∑ i : Fin d, (gi i) ^ 2) := by
      nlinarith [hsum_cs, hd0, hnn1, hnn2]
    linarith [hcs3, h3']
  have hint_c0 : Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (phasePartialDeriv p.1 p.2 (fun _ w ↦ corrFun0 w) q.1 q.2) ^ 2)
      (volume.prod volume) := by
    refine integrable_of_vanish_outside_ball (R0 := 2)
      (F := fun x v ↦ (phasePartialDeriv p.1 p.2 (fun _ w ↦ corrFun0 w) x v) ^ 2) ?_
      fun x v hv ↦ ?_
    · exact ((IsPhaseSmooth.phasePartialDeriv_smooth (k := 0) p.1 p.2
        (hc0_sm.of_infty (k := 0 + ∑ i, p.1 i + ∑ i, p.2 i))).continuous.pow 2)
    · rw [phasePartialDeriv_vanish_outside_ball (R0 := 2) p.1 p.2
        (fun _ w hw ↦ by simp only [corrFun0, velUnitBump_eq_zero hw.le]) x v hv]; ring
  have hint_c1 : Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (phasePartialDeriv p.1 p.2 (fun _ w ↦ corrFunEn w) q.1 q.2) ^ 2)
      (volume.prod volume) := by
    refine integrable_of_vanish_outside_ball (R0 := 2)
      (F := fun x v ↦ (phasePartialDeriv p.1 p.2 (fun _ w ↦ corrFunEn w) x v) ^ 2) ?_
      fun x v hv ↦ ?_
    · exact ((IsPhaseSmooth.phasePartialDeriv_smooth (k := 0) p.1 p.2
        (hc1_sm.of_infty (k := 0 + ∑ i, p.1 i + ∑ i, p.2 i))).continuous.pow 2)
    · rw [phasePartialDeriv_vanish_outside_ball (R0 := 2) p.1 p.2
        (fun _ w hw ↦ by simp only [corrFunEn, velUnitBump_eq_zero hw.le, mul_zero]) x v hv]; ring
  have hint_ci : ∀ i : Fin d,
      Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (phasePartialDeriv p.1 p.2 (fun _ w ↦ corrFunCoord i w) q.1 q.2) ^ 2)
        (volume.prod volume) := fun i ↦ by
    refine integrable_of_vanish_outside_ball (R0 := 2)
      (F := fun x v ↦ (phasePartialDeriv p.1 p.2 (fun _ w ↦ corrFunCoord i w) x v) ^ 2) ?_
      fun x v hv ↦ ?_
    · exact ((IsPhaseSmooth.phasePartialDeriv_smooth (k := 0) p.1 p.2
        ((hci_sm i).of_infty (k := 0 + ∑ i, p.1 i + ∑ i, p.2 i))).continuous.pow 2)
    · rw [phasePartialDeriv_vanish_outside_ball (R0 := 2) p.1 p.2
        (fun _ w hw ↦ by
          simp only [corrFunCoord, velUnitBump_eq_zero hw.le, mul_zero]) x v hv]; ring
  have hint_lhs : Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (phasePartialDeriv p.1 p.2 (fun _ w ↦
        a0 * corrFun0 w + a1 * corrFunEn w + ∑ i : Fin d, bi i * corrFunCoord i w)
        q.1 q.2) ^ 2)
      (volume.prod volume) := by
    refine integrable_of_vanish_outside_ball (R0 := 2)
      (F := fun x v ↦ (phasePartialDeriv p.1 p.2 (fun _ w ↦
        a0 * corrFun0 w + a1 * corrFunEn w + ∑ i : Fin d, bi i * corrFunCoord i w)
        x v) ^ 2) ?_ fun x v hv ↦ ?_
    · exact ((IsPhaseSmooth.phasePartialDeriv_smooth (k := 0) p.1 p.2
        ((((hsm0.add hsm1).add
          (IsPhaseSmooth.sum Finset.univ _ fun i _ ↦ hsmc i)).of_infty
            (k := 0 + ∑ i, p.1 i + ∑ i, p.2 i)))).continuous.pow 2)
    · rw [phasePartialDeriv_vanish_outside_ball p.1 p.2 (R0 := 2)
        (fun _ w hw ↦ by
          simp only [corrFun0, corrFunEn, corrFunCoord, velUnitBump_eq_zero hw.le,
            mul_zero, Finset.sum_const_zero, add_zero]) x v hv]; ring
  have hint_rhs : Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (3 * (d : ℝ) + 3) * ((a0 * phasePartialDeriv p.1 p.2
          (fun _ w ↦ corrFun0 w) q.1 q.2) ^ 2 +
        (a1 * phasePartialDeriv p.1 p.2
          (fun _ w ↦ corrFunEn w) q.1 q.2) ^ 2 +
        ∑ i : Fin d, (bi i * phasePartialDeriv p.1 p.2
          (fun _ w ↦ corrFunCoord i w) q.1 q.2) ^ 2)) (volume.prod volume) :=
    (((hint_c0.const_mul _).add (hint_c1.const_mul _)).add
      (integrable_finset_sum_macro Finset.univ fun i _ ↦
        (hint_ci i).const_mul _)).const_mul _ |>.congr
      (.of_forall fun q ↦ by simp only [mul_pow]; rfl)
  refine (integral_mono hint_lhs hint_rhs hsq_pt).trans_eq ?_
  have hmul_eq : (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (a0 * phasePartialDeriv p.1 p.2 (fun _ w ↦ corrFun0 w) q.1 q.2) ^ 2 +
        (a1 * phasePartialDeriv p.1 p.2 (fun _ w ↦ corrFunEn w) q.1 q.2) ^ 2 +
        ∑ i : Fin d, (bi i * phasePartialDeriv p.1 p.2
          (fun _ w ↦ corrFunCoord i w) q.1 q.2) ^ 2) =
      fun q ↦ a0 ^ 2 * (phasePartialDeriv p.1 p.2 (fun _ w ↦ corrFun0 w) q.1 q.2) ^ 2 +
        a1 ^ 2 * (phasePartialDeriv p.1 p.2 (fun _ w ↦ corrFunEn w) q.1 q.2) ^ 2 +
        ∑ i : Fin d, (bi i) ^ 2 * (phasePartialDeriv p.1 p.2
          (fun _ w ↦ corrFunCoord i w) q.1 q.2) ^ 2 := by
    ext q; simp only [mul_pow]
  have h12_i : Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      a0 ^ 2 * (phasePartialDeriv p.1 p.2 (fun _ w ↦ corrFun0 w) q.1 q.2) ^ 2 +
        a1 ^ 2 * (phasePartialDeriv p.1 p.2 (fun _ w ↦ corrFunEn w) q.1 q.2) ^ 2)
      (volume.prod volume) := (hint_c0.const_mul _).add (hint_c1.const_mul _)
  have h3_i : Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      ∑ i : Fin d, (bi i) ^ 2 *
        (phasePartialDeriv p.1 p.2 (fun _ w ↦ corrFunCoord i w) q.1 q.2) ^ 2)
      (volume.prod volume) :=
    integrable_finset_sum_macro Finset.univ fun i _ ↦ (hint_ci i).const_mul _
  rw [Measure.volume_eq_prod, integral_const_mul, hmul_eq, integral_add h12_i h3_i,
    integral_add (hint_c0.const_mul _) (hint_c1.const_mul _),
    integral_const_mul, integral_const_mul,
    integral_finset_sum' Finset.univ fun i _ ↦ (hint_ci i).const_mul _,
    ← Measure.volume_eq_prod]
  congr 2
  refine Finset.sum_congr rfl fun i _ ↦ integral_const_mul _ _

private lemma corrComb_phaseNormSq_le (d k : ℕ) (a0 a1 : ℝ) (bi : Fin d → ℝ) :
    phaseNormSq d k (fun _ v ↦
      a0 * corrFun0 v + a1 * corrFunEn v + ∑ i : Fin d, bi i * corrFunCoord i v) ≤
      (3 * (d : ℝ) + 3) * (a0 ^ 2 * phaseNormSq d k (fun _ v ↦ corrFun0 v) +
        a1 ^ 2 * phaseNormSq d k (fun _ v ↦ corrFunEn v) +
        ∑ i : Fin d, (bi i) ^ 2 * phaseNormSq d k (fun _ v ↦ corrFunCoord i v)) := by
  rw [phaseNormSq_def]
  refine (Finset.sum_le_sum fun p _ ↦
    corrComb_phasePartialDeriv_sq_integral_le p a0 a1 bi).trans_eq ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib]
  congr 1
  congr 1
  · congr 1
    · rw [← Finset.mul_sum, phaseNormSq_def]
    · rw [← Finset.mul_sum, phaseNormSq_def]
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.mul_sum, phaseNormSq_def]

private lemma tendsto_phaseNormSq_approxCorr {d : ℕ} (_hd : 2 ≤ d)
    {h₀ : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hh₀_sm : IsPhaseSmooth d ∞ h₀)
    (hh₀_fin : ∀ k : ℕ, phaseSobolevENorm k h₀ < ⊤)
    (hh₀_zero : ∀ j : Fin (d + 2),
      (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
        h₀ q.1 q.2 * guoBasis d j q.2) = 0)
    (k : ℕ) :
    Tendsto (fun n ↦ phaseNormSq d k (fun _ v ↦ approxCorr h₀ n v)) atTop (nhds 0) := by
  have hI_tendsto : ∀ j : Fin (d + 2), Tendsto (fun n : ℕ ↦
      ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
        (velRadCutoff (n + 4 : ℝ) q.2 * h₀ q.1 q.2) * guoBasis d j q.2)
      atTop (nhds 0) :=
    fun j ↦ tendsto_velRadCutoff_mul_guoBasis_integral hh₀_sm hh₀_fin hh₀_zero j
  let C0 := phaseNormSq d k (fun _ v ↦ corrFun0 v)
  let C1 := phaseNormSq d k (fun _ v ↦ corrFunEn v)
  let Ci := fun i : Fin d ↦ phaseNormSq d k (fun _ v ↦ corrFunCoord i v)
  let I : ℕ → Fin (d + 2) → ℝ := fun n j ↦
    ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
      (velRadCutoff (n + 4 : ℝ) q.2 * h₀ q.1 q.2) * guoBasis d j q.2
  let m00 := ∫ w : EuclideanSpace ℝ (Fin d), corrFun0 w * guoBasis d 0 w
  let m01 := ∫ w : EuclideanSpace ℝ (Fin d), corrFunEn w * guoBasis d 0 w
  let m10 := ∫ w : EuclideanSpace ℝ (Fin d), corrFun0 w * guoBasis d ⟨d + 1, by omega⟩ w
  let m11 := ∫ w : EuclideanSpace ℝ (Fin d), corrFunEn w * guoBasis d ⟨d + 1, by omega⟩ w
  let a0 := fun n ↦ (m11 * I n 0 - m01 * I n ⟨d + 1, by omega⟩) / corrDet d
  let a1 := fun n ↦ (m00 * I n ⟨d + 1, by omega⟩ - m10 * I n 0) / corrDet d
  let bi := fun n (i : Fin d) ↦
    I n ⟨i.1 + 1, by omega⟩ /
      ∫ w : EuclideanSpace ℝ (Fin d), corrFunCoord i w * guoBasis d ⟨i.1 + 1, by omega⟩ w
  have ha0_t : Tendsto a0 atTop (nhds 0) := by
    dsimp only [a0]
    have h := (((tendsto_const_nhds (x := m11)).mul (hI_tendsto 0)).sub
      ((tendsto_const_nhds (x := m01)).mul (hI_tendsto ⟨d + 1, by omega⟩))).div_const
      (corrDet d)
    simpa only [mul_zero, sub_self, zero_div] using h
  have ha1_t : Tendsto a1 atTop (nhds 0) := by
    dsimp only [a1]
    have h := (((tendsto_const_nhds (x := m00)).mul (hI_tendsto ⟨d + 1, by omega⟩)).sub
      ((tendsto_const_nhds (x := m10)).mul (hI_tendsto 0))).div_const (corrDet d)
    simpa only [mul_zero, sub_self, zero_div] using h
  have hbi_t : ∀ i : Fin d, Tendsto (fun n ↦ bi n i) atTop (nhds 0) := fun i ↦ by
    dsimp only [bi]
    have h := (hI_tendsto ⟨i.1 + 1, by omega⟩).div_const
      (∫ w : EuclideanSpace ℝ (Fin d), corrFunCoord i w * guoBasis d ⟨i.1 + 1, by omega⟩ w)
    simpa only [zero_div] using h
  have hsum_t : Tendsto (fun n ↦
      (3 * (d : ℝ) + 3) * ((a0 n) ^ 2 * C0 + (a1 n) ^ 2 * C1 +
        ∑ i : Fin d, (bi n i) ^ 2 * Ci i)) atTop (nhds 0) := by
    have h0 : Tendsto (fun n ↦ (a0 n) ^ 2 * C0) atTop (nhds 0) := by
      simpa using ((ha0_t.pow 2).mul_const C0)
    have h1 : Tendsto (fun n ↦ (a1 n) ^ 2 * C1) atTop (nhds 0) := by
      simpa using ((ha1_t.pow 2).mul_const C1)
    have hc : Tendsto (fun n ↦ ∑ i : Fin d, (bi n i) ^ 2 * Ci i) atTop (nhds 0) :=
      tendsto_finset_sum_zero' Finset.univ fun i _ ↦ by
        simpa using (((hbi_t i).pow 2).mul_const (Ci i))
    simpa using (tendsto_const_nhds.mul ((h0.add h1).add hc))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum_t
    (fun n ↦ phaseNormSq_nonneg d k _) (fun n ↦ ?_)
  exact corrComb_phaseNormSq_le d k (a0 n) (a1 n) (bi n)

private lemma phaseSobolevENorm_sub_lt_top {d : ℕ} (k : ℕ)
    {F G : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hF_sm : IsPhaseSmooth d ∞ F) (hF_fin : phaseSobolevENorm k F < ⊤)
    (hG_sm : IsPhaseSmooth d ∞ G) (hG_fin : phaseSobolevENorm k G < ⊤) :
    phaseSobolevENorm k (fun x v ↦ F x v - G x v) < ⊤ := by
  refine phaseSobolevENorm_lt_top_of_l2 (hF_sm.sub hG_sm).of_infty fun q hq ↦ ?_
  have hq_ord := mem_phaseMultiIndices.mp hq
  have hFp := integrable_sq_phasePartialDeriv_of_phaseSobolevENorm_lt_top
    (hF_sm.of_infty (k := k)) hF_fin hq_ord
  have hGp := integrable_sq_phasePartialDeriv_of_phaseSobolevENorm_lt_top
    (hG_sm.of_infty (k := k)) hG_fin hq_ord
  have heq : (fun r : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (phasePartialDeriv q.1 q.2 (fun x v ↦ F x v - G x v) r.1 r.2) ^ 2) =
      fun r ↦ (phasePartialDeriv q.1 q.2 F r.1 r.2 -
        phasePartialDeriv q.1 q.2 G r.1 r.2) ^ 2 := by
    ext r
    change (phasePartialDeriv q.1 q.2 (F - G) r.1 r.2) ^ 2 = _
    rw [phasePartialDeriv_sub q.1 q.2 hF_sm.of_infty hG_sm.of_infty]
    rfl
  rw [heq]
  have hcont : Continuous (fun r : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (phasePartialDeriv q.1 q.2 F r.1 r.2 -
        phasePartialDeriv q.1 q.2 G r.1 r.2) ^ 2) :=
    ((IsPhaseSmooth.phasePartialDeriv_smooth (k := 0) q.1 q.2
      (hF_sm.of_infty (k := 0 + ∑ i, q.1 i + ∑ i, q.2 i))).continuous.sub
      (IsPhaseSmooth.phasePartialDeriv_smooth (k := 0) q.1 q.2
        (hG_sm.of_infty (k := 0 + ∑ i, q.1 i + ∑ i, q.2 i))).continuous).pow 2
  refine ((hFp.const_mul 2).add (hGp.const_mul 2)).mono' hcont.aestronglyMeasurable
    (.of_forall fun r ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  dsimp only [Pi.add_apply]
  let a := phasePartialDeriv q.1 q.2 F r.1 r.2
  let b := phasePartialDeriv q.1 q.2 G r.1 r.2
  nlinarith [sq_nonneg (a + b)]

private lemma phaseNormSq_sub_le {d : ℕ} (k : ℕ)
    {F G : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hF_sm : IsPhaseSmooth d k F) (hF_fin : phaseSobolevENorm k F < ⊤)
    (hG_sm : IsPhaseSmooth d k G) (hG_fin : phaseSobolevENorm k G < ⊤) :
    phaseNormSq d k (fun x v ↦ F x v - G x v) ≤
      2 * phaseNormSq d k F + 2 * phaseNormSq d k G := by
  rw [phaseNormSq_def, phaseNormSq_def, phaseNormSq_def, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun p hp ↦ ?_
  have hp_ord := mem_phaseMultiIndices.mp hp
  have hFp := integrable_sq_phasePartialDeriv_of_phaseSobolevENorm_lt_top hF_sm hF_fin hp_ord
  have hGp := integrable_sq_phasePartialDeriv_of_phaseSobolevENorm_lt_top hG_sm hG_fin hp_ord
  have hsm_p : IsPhaseSmooth d (∑ i, p.1 i + ∑ i, p.2 i : ℕ) F :=
    hF_sm.of_le (by exact_mod_cast hp_ord)
  have hsm_g : IsPhaseSmooth d (∑ i, p.1 i + ∑ i, p.2 i : ℕ) G :=
    hG_sm.of_le (by exact_mod_cast hp_ord)
  have hsm_p0 : IsPhaseSmooth d (0 + ∑ i, p.1 i + ∑ i, p.2 i : ℕ) F :=
    hF_sm.of_le (by exact_mod_cast by omega)
  have hsm_g0 : IsPhaseSmooth d (0 + ∑ i, p.1 i + ∑ i, p.2 i : ℕ) G :=
    hG_sm.of_le (by exact_mod_cast by omega)
  have heq : (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (phasePartialDeriv p.1 p.2 (fun x v ↦ F x v - G x v) q.1 q.2) ^ 2) =
      fun q ↦ (phasePartialDeriv p.1 p.2 F q.1 q.2 -
        phasePartialDeriv p.1 p.2 G q.1 q.2) ^ 2 := by
    ext q
    change (phasePartialDeriv p.1 p.2 (F - G) q.1 q.2) ^ 2 = _
    rw [phasePartialDeriv_sub p.1 p.2 hsm_p hsm_g]
    rfl
  rw [heq]
  have hint_sub : Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (phasePartialDeriv p.1 p.2 F q.1 q.2 - phasePartialDeriv p.1 p.2 G q.1 q.2) ^ 2)
      (volume.prod volume) := by
    have hsm_sub :=
      ((IsPhaseSmooth.phasePartialDeriv_smooth (k := 0) p.1 p.2 hsm_p0).continuous.sub
        (IsPhaseSmooth.phasePartialDeriv_smooth (k := 0) p.1 p.2 hsm_g0).continuous).pow 2
    refine ((hFp.const_mul 2).add (hGp.const_mul 2)).mono' hsm_sub.aestronglyMeasurable
      (.of_forall fun q ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    dsimp only [Pi.add_apply]
    let a := phasePartialDeriv p.1 p.2 F q.1 q.2
    let b := phasePartialDeriv p.1 p.2 G q.1 q.2
    nlinarith [sq_nonneg (a + b)]
  calc ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
          (phasePartialDeriv p.1 p.2 F q.1 q.2 - phasePartialDeriv p.1 p.2 G q.1 q.2) ^ 2
      ≤ ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
          2 * (phasePartialDeriv p.1 p.2 F q.1 q.2) ^ 2 +
          2 * (phasePartialDeriv p.1 p.2 G q.1 q.2) ^ 2 := by
        rw [Measure.volume_eq_prod]
        refine integral_mono hint_sub ((hFp.const_mul 2).add (hGp.const_mul 2)) fun q ↦ ?_
        dsimp only [Pi.add_apply]
        let a := phasePartialDeriv p.1 p.2 F q.1 q.2
        let b := phasePartialDeriv p.1 p.2 G q.1 q.2
        nlinarith [sq_nonneg (a + b)]
    _ = (2 * ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
            (phasePartialDeriv p.1 p.2 F q.1 q.2) ^ 2) +
          2 * ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
            (phasePartialDeriv p.1 p.2 G q.1 q.2) ^ 2 := by
        rw [Measure.volume_eq_prod, integral_add (hFp.const_mul 2) (hGp.const_mul 2),
          integral_const_mul, integral_const_mul, ← Measure.volume_eq_prod]

private lemma phaseNormSq_phasePartialDeriv_le {d : ℕ} (α β : Fin d → ℕ) (k : ℕ)
    {F : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hF_sm : IsPhaseSmooth d (∑ i, α i + ∑ i, β i + k + 1 : ℕ) F) :
    phaseNormSq d k (phasePartialDeriv α β F) ≤
      phaseNormSq d (∑ i, α i + ∑ i, β i + k) F := by
  rw [phaseNormSq_def, phaseNormSq_def]
  let f : (Fin d → ℕ) × (Fin d → ℕ) → (Fin d → ℕ) × (Fin d → ℕ) :=
    fun q ↦ (q.1 + α, q.2 + β)
  have hfinj : Function.Injective f := by
    intro q1 q2 hq
    have h1 : q1.1 + α = q2.1 + α := congrArg Prod.fst hq
    have h2 : q1.2 + β = q2.2 + β := congrArg Prod.snd hq
    ext i
    · have := congrFun h1 i; simp only [Pi.add_apply] at this; omega
    · have := congrFun h2 i; simp only [Pi.add_apply] at this; omega
  let g : (Fin d → ℕ) × (Fin d → ℕ) → ℝ := fun q ↦
    ∫ r : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
      (phasePartialDeriv q.1 q.2 F r.1 r.2) ^ 2
  have hcongr : ∑ q ∈ phaseMultiIndices d k,
      ∫ r : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
        (phasePartialDeriv q.1 q.2 (phasePartialDeriv α β F) r.1 r.2) ^ 2 =
      ∑ q ∈ (phaseMultiIndices d k).image f, g q := by
    rw [Finset.sum_image (fun x _ y _ h ↦ hfinj h)]
    refine Finset.sum_congr rfl fun q hq ↦ ?_
    have hq_ord := mem_phaseMultiIndices.mp hq
    have hsm_q : IsPhaseSmooth d ((∑ i, q.1 i + ∑ i, q.2 i) +
        (∑ i, α i + ∑ i, β i) + 1 : ℕ) F :=
      hF_sm.of_le (by exact_mod_cast by omega)
    dsimp only [g]
    congr 1; ext r
    rw [phasePartialDeriv_comp_phasePartialDeriv q.1 q.2 α β hsm_q]
  rw [hcongr]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_
    fun _ _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  intro q hq
  obtain ⟨q', hq', rfl⟩ := Finset.mem_image.mp hq
  have hq'_ord := mem_phaseMultiIndices.mp hq'
  refine mem_phaseMultiIndices.mpr ?_
  simp only [f, Pi.add_apply, Finset.sum_add_distrib]
  omega

/-- Given an admissible initial perturbation
`hh₀ : IsVillaniGuoInitialPerturbation N δN h₀`, there exists a sequence
`h0Seq : ℕ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ`
of smooth (`H^∞`) perturbations compactly supported in velocity, with vanishing conserved moments
against `guoBasis d j`, and converging to `h₀` in every Sobolev norm $H^k$ and uniformly with all
derivatives on $\mathbb{T}^d \times \mathbb{R}^d$. -/
theorem exists_compact_smooth_approx_initial_data {d N : ℕ} (hd : 2 ≤ d)
    {δN : ℝ} {h₀ : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hh₀ : IsVillaniGuoInitialPerturbation N δN h₀) :
    ∃ h0Seq : ℕ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ,
      (∀ n, IsPhaseSmooth d ∞ (h0Seq n)) ∧
      (∀ n, ∃ R0 : ℝ, 0 < R0 ∧ ∀ x v, R0 < ‖v‖ → h0Seq n x v = 0) ∧
      (∀ n k : ℕ, phaseSobolevENorm k (h0Seq n) < ⊤) ∧
      (∀ n, ∀ j : Fin (d + 2),
        (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
          h0Seq n q.1 q.2 * guoBasis d j q.2) = 0) ∧
      (∀ k : ℕ, Tendsto (fun n ↦
        phaseNormSq d k (fun x v ↦ h0Seq n x v - h₀ x v)) atTop (nhds 0)) ∧
      (∀ k : ℕ, Tendsto (fun n ↦ phaseNormSq d k (h0Seq n)) atTop
        (nhds (phaseNormSq d k h₀))) ∧
      (∀ α β : Fin d → ℕ, ∀ ε > 0, ∃ N0 : ℕ, ∀ n ≥ N0, ∀ x v,
        |phasePartialDeriv α β (h0Seq n) x v - phasePartialDeriv α β h₀ x v| ≤ ε) := by
  have hh₀_sm : IsPhaseSmooth d ∞ h₀ := hh₀.2.1
  have hh₀_fin : ∀ k : ℕ, phaseSobolevENorm k h₀ < ⊤ := hh₀.2.2.2.2.2.2.2.2.1
  have hh₀_zero := zero_moments_of_isVillaniGuoInitialPerturbation hd hh₀
  let h0Seq : ℕ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ := fun n x v ↦
    velRadCutoff (n + 4 : ℝ) v * h₀ x v - approxCorr h₀ n v
  have hseq_sm : ∀ n, IsPhaseSmooth d ∞ (h0Seq n) := fun n ↦ by
    have h1 : IsPhaseSmooth d ∞ (fun _ v ↦ velRadCutoff (n + 4 : ℝ) v) :=
      fun _ ↦ (contDiff_velRadCutoff _).comp contDiff_snd
    have h2 : IsPhaseSmooth d ∞ (fun _ v ↦ approxCorr h₀ n v) := by
      have ha : IsPhaseSmooth d ∞ (fun _ v ↦ corrFun0 v) :=
        fun _ ↦ contDiff_corrFun0.comp contDiff_snd
      have hb : IsPhaseSmooth d ∞ (fun _ v ↦ corrFunEn v) :=
        fun _ ↦ contDiff_corrFunEn.comp contDiff_snd
      have hc : ∀ i : Fin d, IsPhaseSmooth d ∞ (fun _ v ↦ corrFunCoord i v) :=
        fun i _ ↦ (contDiff_corrFunCoord i).comp contDiff_snd
      exact ((ha.const_mul _).add (hb.const_mul _)).add
        (IsPhaseSmooth.sum Finset.univ _ fun i _ ↦ (hc i).const_mul _)
    exact (h1.mul hh₀_sm).sub h2
  have hseq_supp : ∀ n, ∃ R0 : ℝ, 0 < R0 ∧ ∀ x v, R0 < ‖v‖ → h0Seq n x v = 0 :=
    fun n ↦ by
    refine ⟨2 * (n + 4 : ℝ), by positivity, fun x v hv ↦ ?_⟩
    have hv1 : velRadCutoff (n + 4 : ℝ) v = 0 := velRadCutoff_eq_zero (by positivity) hv.le
    have hv_b : velUnitBump v = 0 := velUnitBump_eq_zero (by linarith)
    simp only [h0Seq, approxCorr, hv1, corrFun0, corrFunEn, corrFunCoord, hv_b,
      zero_mul, mul_zero, Finset.sum_const_zero, add_zero, sub_self]
  have hseq_fin : ∀ n k : ℕ, phaseSobolevENorm k (h0Seq n) < ⊤ := fun n k ↦ by
    obtain ⟨R0, _, hR0⟩ := hseq_supp n
    exact phaseSobolevENorm_lt_top_of_smooth_compact (hseq_sm n) hR0 k
  have hdiff_tendsto : ∀ k : ℕ, Tendsto (fun n ↦
      phaseNormSq d k (fun x v ↦ h0Seq n x v - h₀ x v)) atTop (nhds 0) := by
    intro k
    have h1 := tendsto_phaseNormSq_velRadCutoff_sub hh₀_sm hh₀_fin k
    have h2 := tendsto_phaseNormSq_approxCorr hd hh₀_sm hh₀_fin hh₀_zero k
    have hsum : Tendsto (fun n : ℕ ↦
        2 * phaseNormSq d k (fun x v ↦ velRadCutoff (n + 4 : ℝ) v * h₀ x v - h₀ x v) +
        2 * phaseNormSq d k (fun _ v ↦ approxCorr h₀ n v)) atTop (nhds 0) := by
      simpa using (tendsto_const_nhds.mul h1).add (tendsto_const_nhds.mul h2)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
      (fun n ↦ phaseNormSq_nonneg d k _) (fun n ↦ ?_)
    have heq_sub : (fun x v ↦ h0Seq n x v - h₀ x v) =
        fun x v ↦ (velRadCutoff (n + 4 : ℝ) v * h₀ x v - h₀ x v) - approxCorr h₀ n v := by
      ext x v; simp only [h0Seq]; ring
    rw [heq_sub]
    have hcut_sm : IsPhaseSmooth d ∞ (fun x v ↦ velRadCutoff (n + 4 : ℝ) v * h₀ x v) :=
      IsPhaseSmooth.mul (fun _ ↦ (contDiff_velRadCutoff _).comp contDiff_snd) hh₀_sm
    have hF_sm : IsPhaseSmooth d ∞
        (fun x v ↦ velRadCutoff (n + 4 : ℝ) v * h₀ x v - h₀ x v) :=
      hcut_sm.sub hh₀_sm
    have hF_fin : phaseSobolevENorm k
        (fun x v ↦ velRadCutoff (n + 4 : ℝ) v * h₀ x v - h₀ x v) < ⊤ := by
      have hcut_fin : phaseSobolevENorm k
          (fun x v ↦ velRadCutoff (n + 4 : ℝ) v * h₀ x v) < ⊤ :=
        phaseSobolevENorm_lt_top_of_smooth_compact hcut_sm
          (fun _ v hv ↦ by rw [velRadCutoff_eq_zero (by positivity) hv.le, zero_mul]) k
      exact phaseSobolevENorm_sub_lt_top k hcut_sm hcut_fin hh₀_sm (hh₀_fin k)
    have hG_sm : IsPhaseSmooth d ∞ (fun _ v ↦ approxCorr h₀ n v) := by
      have ha : IsPhaseSmooth d ∞ (fun _ v ↦ corrFun0 v) :=
        fun _ ↦ contDiff_corrFun0.comp contDiff_snd
      have hb : IsPhaseSmooth d ∞ (fun _ v ↦ corrFunEn v) :=
        fun _ ↦ contDiff_corrFunEn.comp contDiff_snd
      have hc : ∀ i : Fin d, IsPhaseSmooth d ∞ (fun _ v ↦ corrFunCoord i v) :=
        fun i _ ↦ (contDiff_corrFunCoord i).comp contDiff_snd
      exact ((ha.const_mul _).add (hb.const_mul _)).add
        (IsPhaseSmooth.sum Finset.univ _ fun i _ ↦ (hc i).const_mul _)
    have hG_fin : phaseSobolevENorm k (fun _ v ↦ approxCorr h₀ n v) < ⊤ :=
      phaseSobolevENorm_lt_top_of_smooth_compact hG_sm (R0 := 2)
        (fun _ v hv ↦ by
          simp only [approxCorr, corrFun0, corrFunEn, corrFunCoord,
            velUnitBump_eq_zero hv.le, mul_zero, Finset.sum_const_zero, add_zero]) k
    exact phaseNormSq_sub_le k hF_sm.of_infty hF_fin hG_sm.of_infty hG_fin
  refine ⟨h0Seq, hseq_sm, hseq_supp, hseq_fin, ?_, hdiff_tendsto, ?_, ?_⟩
  · intro n j
    have hint1 : Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (velRadCutoff (n + 4 : ℝ) q.2 * h₀ q.1 q.2) * guoBasis d j q.2) (volume.prod volume) :=
      integrable_phase_mul_guoBasis_cutoff hh₀_sm hh₀_fin (velRadCutoff (n + 4 : ℝ))
        (contDiff_velRadCutoff _).continuous (fun v ↦ by
          rw [abs_of_nonneg (velRadCutoff_nonneg _)]; exact velRadCutoff_le_one _) j
    have hint2 : Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        approxCorr h₀ n q.2 * guoBasis d j q.2) (volume.prod volume) := by
      have hsum_cont : Continuous (fun v : EuclideanSpace ℝ (Fin d) ↦ ∑ i : Fin d,
          ((∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
            (velRadCutoff (n + 4 : ℝ) q.2 * h₀ q.1 q.2) *
              guoBasis d ⟨i.1 + 1, by omega⟩ q.2) /
          ∫ w : EuclideanSpace ℝ (Fin d),
            corrFunCoord i w * guoBasis d ⟨i.1 + 1, by omega⟩ w) * corrFunCoord i v) := by
        induction (Finset.univ : Finset (Fin d)) using Finset.induction with
        | empty => simp [continuous_const]
        | @insert a s ha ih =>
          simp only [Finset.sum_insert ha]
          exact ((contDiff_corrFunCoord a).continuous.const_mul _).add ih
      have hc_cont : Continuous (fun v ↦ approxCorr h₀ n v) :=
        ((contDiff_corrFun0.continuous.const_mul _).add
          (contDiff_corrFunEn.continuous.const_mul _)).add hsum_cont
      have hc_supp : ∀ v, 2 < ‖v‖ → approxCorr h₀ n v = 0 := fun v hv ↦ by
        have hvb : velUnitBump v = 0 := velUnitBump_eq_zero hv.le
        simp only [approxCorr, corrFun0, corrFunEn, corrFunCoord, hvb,
          mul_zero, Finset.sum_const_zero, add_zero]
      have hint_v := integrable_compact_mul_guoBasis hc_cont hc_supp j
      have hfub : Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          (1 : ℝ) * (approxCorr h₀ n q.2 * guoBasis d j q.2))
          ((volume : Measure (UnitAddTorus (Fin d))).prod volume) :=
        Integrable.mul_prod (integrable_const (1 : ℝ)) hint_v
      simpa [Measure.volume_eq_prod] using hfub
    have hsub_eq : (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        h0Seq n q.1 q.2 * guoBasis d j q.2) =
        fun q ↦ (velRadCutoff (n + 4 : ℝ) q.2 * h₀ q.1 q.2) * guoBasis d j q.2 -
          approxCorr h₀ n q.2 * guoBasis d j q.2 := by
      ext q; simp only [h0Seq]; ring
    rw [hsub_eq, Measure.volume_eq_prod, integral_sub hint1 hint2, ← Measure.volume_eq_prod]
    have hI2 : (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
        approxCorr h₀ n q.2 * guoBasis d j q.2) =
        ∫ v : EuclideanSpace ℝ (Fin d), approxCorr h₀ n v * guoBasis d j v := by
      have hprod := integral_prod_mul (μ := (volume : Measure (UnitAddTorus (Fin d))))
        (ν := (volume : Measure (EuclideanSpace ℝ (Fin d))))
        (f := fun _ : UnitAddTorus (Fin d) ↦ (1 : ℝ))
        (g := fun v ↦ approxCorr h₀ n v * guoBasis d j v)
      have htorus_univ : (volume : Measure (UnitAddTorus (Fin d))) Set.univ = 1 := by
        rw [volume_pi, Measure.pi_univ]
        simp [AddCircle.measure_univ]
      have htorus_one : (∫ _ : UnitAddTorus (Fin d), (1 : ℝ)) = 1 := by
        simp [integral_const, measureReal_def, htorus_univ]
      rw [Measure.volume_eq_prod]
      simpa only [one_mul, htorus_one] using hprod
    rw [hI2]
    let I : Fin (d + 2) → ℝ := fun k ↦
      ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
        (velRadCutoff (n + 4 : ℝ) q.2 * h₀ q.1 q.2) * guoBasis d k q.2
    let m00 := ∫ w : EuclideanSpace ℝ (Fin d), corrFun0 w * guoBasis d 0 w
    let m01 := ∫ w : EuclideanSpace ℝ (Fin d), corrFunEn w * guoBasis d 0 w
    let m10 := ∫ w : EuclideanSpace ℝ (Fin d), corrFun0 w * guoBasis d ⟨d + 1, by omega⟩ w
    let m11 := ∫ w : EuclideanSpace ℝ (Fin d), corrFunEn w * guoBasis d ⟨d + 1, by omega⟩ w
    let a0 := (m11 * I 0 - m01 * I ⟨d + 1, by omega⟩) / corrDet d
    let a1 := (m00 * I ⟨d + 1, by omega⟩ - m10 * I 0) / corrDet d
    let bi : Fin d → ℝ := fun i ↦
      I ⟨i.1 + 1, by omega⟩ /
        ∫ w : EuclideanSpace ℝ (Fin d), corrFunCoord i w * guoBasis d ⟨i.1 + 1, by omega⟩ w
    have hi0 : Integrable (fun w ↦ a0 * (corrFun0 w * guoBasis d j w)) volume :=
      (integrable_compact_mul_guoBasis contDiff_corrFun0.continuous
        (fun w hw ↦ velUnitBump_eq_zero hw.le) j).const_mul a0
    have hi1 : Integrable (fun w ↦ a1 * (corrFunEn w * guoBasis d j w)) volume :=
      (integrable_compact_mul_guoBasis contDiff_corrFunEn.continuous
        (fun w hw ↦ by simp only [corrFunEn, velUnitBump_eq_zero hw.le, mul_zero]) j).const_mul a1
    have hic : ∀ i : Fin d, Integrable (fun w ↦ bi i * (corrFunCoord i w * guoBasis d j w))
        volume := fun i ↦
      (integrable_compact_mul_guoBasis (contDiff_corrFunCoord i).continuous
        (fun w hw ↦ by
          simp only [corrFunCoord, velUnitBump_eq_zero hw.le, mul_zero]) j).const_mul (bi i)
    have hsplit : (∫ v : EuclideanSpace ℝ (Fin d), approxCorr h₀ n v * guoBasis d j v) =
        a0 * (∫ w, corrFun0 w * guoBasis d j w) + a1 * (∫ w, corrFunEn w * guoBasis d j w) +
          ∑ i : Fin d, bi i * (∫ w, corrFunCoord i w * guoBasis d j w) := by
      have hexp : (fun v ↦ approxCorr h₀ n v * guoBasis d j v) =
          fun v ↦ a0 * (corrFun0 v * guoBasis d j v) + a1 * (corrFunEn v * guoBasis d j v) +
            ∑ i : Fin d, bi i * (corrFunCoord i v * guoBasis d j v) := by
        ext v
        dsimp only [approxCorr]
        rw [add_mul, add_mul, Finset.sum_mul]
        congr 1
        · ring
        · refine Finset.sum_congr rfl fun i _ ↦ by ring
      have h12 : Integrable (fun v ↦ a0 * (corrFun0 v * guoBasis d j v) +
          a1 * (corrFunEn v * guoBasis d j v)) volume := hi0.add hi1
      have h3 : Integrable (fun v ↦ ∑ i : Fin d, bi i * (corrFunCoord i v * guoBasis d j v))
          volume := integrable_finset_sum_macro Finset.univ fun i _ ↦ hic i
      rw [hexp, integral_add h12 h3, integral_add hi0 hi1, integral_const_mul,
        integral_const_mul, integral_finset_sum' Finset.univ fun i _ ↦ hic i]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ integral_const_mul _ _
    rw [hsplit]
    obtain ⟨hO1, hO2⟩ := corrOrthog d
    have hdet_ne : corrDet d ≠ 0 := (corrDet_pos hd).ne'
    by_cases hj0 : j.1 = 0
    · obtain rfl : j = 0 := Fin.ext hj0
      have hs0 : ∑ i : Fin d, bi i * ∫ w, corrFunCoord i w * guoBasis d 0 w = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by rw [(hO1 i).2.2.1, mul_zero]
      rw [hs0, add_zero]
      change I 0 - (a0 * m00 + a1 * m01) = 0
      dsimp only [a0, a1]
      have hdet_eq : corrDet d = m00 * m11 - m01 * m10 := rfl
      field_simp [hdet_ne]
      rw [hdet_eq]; ring
    · by_cases hjd : j.1 ≤ d
      · let i0 : Fin d := ⟨j.1 - 1, by omega⟩
        have hj_eq : j = ⟨i0.1 + 1, by omega⟩ := Fin.ext (by dsimp [i0]; omega)
        rw [hj_eq, (hO1 i0).1, (hO1 i0).2.1, mul_zero, mul_zero, zero_add, zero_add]
        have hsum_single : ∑ i : Fin d, bi i *
            (∫ w, corrFunCoord i w * guoBasis d ⟨i0.1 + 1, by omega⟩ w) =
            I ⟨i0.1 + 1, by omega⟩ := by
          rw [Finset.sum_eq_single i0]
          · dsimp only [bi]
            exact div_mul_cancel₀ _ (corrDiag_pos i0).ne'
          · intro i _ hi_ne
            rw [hO2 i i0 hi_ne, mul_zero]
          · intro hmem; exact absurd (Finset.mem_univ i0) hmem
        rw [hsum_single, sub_self]
      · have hj_last : j = ⟨d + 1, Nat.lt_succ_self (d + 1)⟩ :=
          Fin.ext (show j.1 = d + 1 by have := j.isLt; omega)
        have hs0 : ∑ i : Fin d, bi i * ∫ w, corrFunCoord i w *
            guoBasis d ⟨d + 1, Nat.lt_succ_self (d + 1)⟩ w = 0 :=
          Finset.sum_eq_zero fun i _ ↦ by rw [(hO1 i).2.2.2, mul_zero]
        rw [hj_last, hs0, add_zero]
        change I ⟨d + 1, Nat.lt_succ_self (d + 1)⟩ - (a0 * m10 + a1 * m11) = 0
        dsimp only [a0, a1]
        have hdet_eq : corrDet d = m00 * m11 - m01 * m10 := rfl
        field_simp [hdet_ne]
        rw [hdet_eq]; ring
  · intro k
    rw [Metric.tendsto_atTop]
    intro ε hε
    let r : ℝ := ε / (2 * (1 + phaseNormSq d k h₀))
    have hr_pos : 0 < r := div_pos hε (by linarith [phaseNormSq_nonneg d k h₀])
    obtain ⟨N0, hN0⟩ := (Metric.tendsto_atTop.mp (hdiff_tendsto k))
      (ε / (2 * (r⁻¹ + 1))) (div_pos hε (by positivity))
    refine ⟨N0, fun n hn ↦ ?_⟩
    rw [Real.dist_eq]
    have hdiff_nn : 0 ≤ phaseNormSq d k (fun x v ↦ h0Seq n x v - h₀ x v) :=
      phaseNormSq_nonneg d k _
    have hdiff_lt :
        phaseNormSq d k (fun x v ↦ h0Seq n x v - h₀ x v) < ε / (2 * (r⁻¹ + 1)) := by
      have hd0 := hN0 n hn
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hdiff_nn] at hd0
      exact hd0
    have hsub_fin : phaseSobolevENorm k (fun x v ↦ h0Seq n x v - h₀ x v) < ⊤ :=
      phaseSobolevENorm_sub_lt_top k (hseq_sm n) (hseq_fin n k) hh₀_sm (hh₀_fin k)
    have hpt_bd : |phaseNormSq d k (h0Seq n) - phaseNormSq d k h₀| ≤
        r * phaseNormSq d k h₀ +
          (r⁻¹ + 1) * phaseNormSq d k (fun x v ↦ h0Seq n x v - h₀ x v) := by
      rw [phaseNormSq_def, phaseNormSq_def, phaseNormSq_def, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p hp ↦ ?_)
      have hp_ord := mem_phaseMultiIndices.mp hp
      have h0p := integrable_sq_phasePartialDeriv_of_phaseSobolevENorm_lt_top
        (hh₀_sm.of_infty (k := k)) (hh₀_fin k) hp_ord
      have hnp := integrable_sq_phasePartialDeriv_of_phaseSobolevENorm_lt_top
        ((hseq_sm n).of_infty (k := k)) (hseq_fin n k) hp_ord
      have hsp := integrable_sq_phasePartialDeriv_of_phaseSobolevENorm_lt_top
        (((hseq_sm n).sub hh₀_sm).of_infty (k := k)) hsub_fin hp_ord
      rw [Measure.volume_eq_prod, ← integral_sub hnp h0p]
      refine abs_integral_le_integral_abs.trans ?_
      have heq_sub : (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          (phasePartialDeriv p.1 p.2 (h0Seq n) q.1 q.2) ^ 2 -
            (phasePartialDeriv p.1 p.2 h₀ q.1 q.2) ^ 2) =
          fun q ↦ 2 * phasePartialDeriv p.1 p.2 h₀ q.1 q.2 *
              phasePartialDeriv p.1 p.2 (fun x v ↦ h0Seq n x v - h₀ x v) q.1 q.2 +
            (phasePartialDeriv p.1 p.2 (fun x v ↦ h0Seq n x v - h₀ x v) q.1 q.2) ^ 2 := by
        ext q
        have hsum_d : phasePartialDeriv p.1 p.2 (h0Seq n) q.1 q.2 =
            phasePartialDeriv p.1 p.2 h₀ q.1 q.2 +
              phasePartialDeriv p.1 p.2 (fun x v ↦ h0Seq n x v - h₀ x v) q.1 q.2 := by
          have hfn : h0Seq n = h₀ + (h0Seq n - h₀) := by
            ext x v; dsimp only [Pi.add_apply, Pi.sub_apply]; ring
          conv_lhs => rw [hfn]
          rw [phasePartialDeriv_add p.1 p.2 (hh₀_sm.of_infty)
            (((hseq_sm n).sub hh₀_sm).of_infty)]
          rfl
        rw [hsum_d]; ring
      have heq_abs : (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          |(phasePartialDeriv p.1 p.2 (h0Seq n) q.1 q.2) ^ 2 -
            (phasePartialDeriv p.1 p.2 h₀ q.1 q.2) ^ 2|) =
          fun q ↦ |2 * phasePartialDeriv p.1 p.2 h₀ q.1 q.2 *
              phasePartialDeriv p.1 p.2 (fun x v ↦ h0Seq n x v - h₀ x v) q.1 q.2 +
            (phasePartialDeriv p.1 p.2 (fun x v ↦ h0Seq n x v - h₀ x v) q.1 q.2) ^ 2| := by
        ext q; rw [congrFun heq_sub q]
      rw [heq_abs]
      have hsp' : Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          (phasePartialDeriv p.1 p.2 (fun x v ↦ h0Seq n x v - h₀ x v) q.1 q.2) ^ 2)
          (volume.prod volume) := hsp
      have hint_L : Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          |2 * phasePartialDeriv p.1 p.2 h₀ q.1 q.2 *
              phasePartialDeriv p.1 p.2 (fun x v ↦ h0Seq n x v - h₀ x v) q.1 q.2 +
            (phasePartialDeriv p.1 p.2 (fun x v ↦ h0Seq n x v - h₀ x v) q.1 q.2) ^ 2|)
          (volume.prod volume) :=
        ((hnp.sub h0p).congr (.of_forall fun q ↦ congrFun heq_sub q)).abs
      have hint_R : Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          r * (phasePartialDeriv p.1 p.2 h₀ q.1 q.2) ^ 2 +
            (r⁻¹ + 1) * (phasePartialDeriv p.1 p.2
              (fun x v ↦ h0Seq n x v - h₀ x v) q.1 q.2) ^ 2)
          (volume.prod volume) :=
        (h0p.const_mul r).add (hsp'.const_mul (r⁻¹ + 1))
      refine (integral_mono hint_L hint_R fun q ↦ ?_).trans_eq ?_
      · let a := phasePartialDeriv p.1 p.2 h₀ q.1 q.2
        let b := phasePartialDeriv p.1 p.2 (fun x v ↦ h0Seq n x v - h₀ x v) q.1 q.2
        have hsq : 0 ≤ (Real.sqrt r * |a| - (1 / Real.sqrt r) * |b|) ^ 2 := sq_nonneg _
        have hr_ne : (Real.sqrt r) ≠ 0 := (Real.sqrt_pos.mpr hr_pos).ne'
        have hr_sq : Real.sqrt r ^ 2 = r := Real.sq_sqrt hr_pos.le
        have hid : (Real.sqrt r * |a| - (1 / Real.sqrt r) * |b|) ^ 2 =
            r * a ^ 2 + r⁻¹ * b ^ 2 - 2 * |a| * |b| := by
          calc (Real.sqrt r * |a| - (1 / Real.sqrt r) * |b|) ^ 2
              = Real.sqrt r ^ 2 * |a| ^ 2 - 2 * (Real.sqrt r * (1 / Real.sqrt r)) * |a| * |b| +
                  (1 / Real.sqrt r ^ 2) * |b| ^ 2 := by ring
            _ = r * a ^ 2 + r⁻¹ * b ^ 2 - 2 * |a| * |b| := by
                rw [hr_sq, sq_abs, sq_abs, mul_one_div_cancel hr_ne, one_div]; ring
        have h2ab : 2 * |a| * |b| ≤ r * a ^ 2 + r⁻¹ * b ^ 2 := by linarith
        calc |2 * a * b + b ^ 2| ≤ |2 * a * b| + |b ^ 2| := abs_add_le _ _
          _ = 2 * |a| * |b| + b ^ 2 := by
              rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
                abs_of_nonneg (sq_nonneg b)]
          _ ≤ r * a ^ 2 + (r⁻¹ + 1) * b ^ 2 := by linarith
      · rw [integral_add (h0p.const_mul r) (hsp'.const_mul (r⁻¹ + 1)),
          integral_const_mul, integral_const_mul, ← Measure.volume_eq_prod]
    have ht1 : r * phaseNormSq d k h₀ < ε / 2 := by
      have hpos : 0 < 1 + phaseNormSq d k h₀ := by linarith [phaseNormSq_nonneg d k h₀]
      calc r * phaseNormSq d k h₀
          = (ε / 2) * (phaseNormSq d k h₀ / (1 + phaseNormSq d k h₀)) := by
            dsimp [r]; field_simp [hpos.ne']
        _ < (ε / 2) * 1 := mul_lt_mul_of_pos_left ((div_lt_one hpos).mpr (by linarith))
            (by linarith)
        _ = ε / 2 := mul_one _
    have ht2 : (r⁻¹ + 1) * phaseNormSq d k (fun x v ↦ h0Seq n x v - h₀ x v) < ε / 2 := by
      calc (r⁻¹ + 1) * phaseNormSq d k (fun x v ↦ h0Seq n x v - h₀ x v)
          < (r⁻¹ + 1) * (ε / (2 * (r⁻¹ + 1))) :=
            mul_lt_mul_of_pos_left hdiff_lt (by positivity)
        _ = ε / 2 := by field_simp [show r⁻¹ + 1 ≠ 0 by positivity]
    linarith
  · intro α β ε hε
    let k := ∑ i, α i + ∑ i, β i + (d + 2)
    let C := phaseSobolevLinfConst d * Real.sqrt ((phaseMultiIndices d (d + 2)).card : ℝ)
    have hC_nn : 0 ≤ C := mul_nonneg (phaseSobolevLinfConst_nonneg d) (Real.sqrt_nonneg _)
    let δ : ℝ := ε ^ 2 / (C + 1) ^ 2
    have hδ_pos : 0 < δ := div_pos (sq_pos_of_pos hε) (by positivity)
    obtain ⟨N0, hN0⟩ := (Metric.tendsto_atTop.mp (hdiff_tendsto k)) δ hδ_pos
    refine ⟨N0, fun n hn x v ↦ ?_⟩
    have hsub_sm : IsPhaseSmooth d ∞ (fun y w ↦ h0Seq n y w - h₀ y w) :=
      (hseq_sm n).sub hh₀_sm
    have hsub_fin : ∀ m, phaseSobolevENorm m (fun y w ↦ h0Seq n y w - h₀ y w) < ⊤ :=
      fun m ↦ phaseSobolevENorm_sub_lt_top m (hseq_sm n) (hseq_fin n m) hh₀_sm (hh₀_fin m)
    have hD_sm : IsPhaseSmooth d (d + 2 : ℕ)
        (phasePartialDeriv α β (fun y w ↦ h0Seq n y w - h₀ y w)) :=
      IsPhaseSmooth.phasePartialDeriv_smooth α β hsub_sm.of_infty
    have hD_fin : phaseSobolevENorm (d + 2)
        (phasePartialDeriv α β (fun y w ↦ h0Seq n y w - h₀ y w)) ≠ ⊤ := by
      refine (phaseSobolevENorm_lt_top_of_l2 hD_sm fun q hq ↦ ?_).ne
      have hq_ord := mem_phaseMultiIndices.mp hq
      have heq_q : (fun r : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          (phasePartialDeriv q.1 q.2
            (phasePartialDeriv α β (fun y w ↦ h0Seq n y w - h₀ y w)) r.1 r.2) ^ 2) =
          fun r ↦ (phasePartialDeriv (q.1 + α) (q.2 + β)
            (fun y w ↦ h0Seq n y w - h₀ y w) r.1 r.2) ^ 2 := by
        ext r
        rw [phasePartialDeriv_comp_phasePartialDeriv q.1 q.2 α β hsub_sm.of_infty]
      rw [heq_q]
      refine integrable_sq_phasePartialDeriv_of_phaseSobolevENorm_lt_top
        (hsub_sm.of_infty (k := k)) (hsub_fin k) ?_
      simp only [Pi.add_apply, Finset.sum_add_distrib, k]
      omega
    have hD_l2 : ∀ q ∈ phaseMultiIndices d (d + 2),
        Integrable (fun r : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          (phasePartialDeriv q.1 q.2
            (phasePartialDeriv α β (fun y w ↦ h0Seq n y w - h₀ y w)) r.1 r.2) ^ 2)
          (volume.prod volume) :=
      fun q hq ↦ integrable_sq_phasePartialDeriv_of_phaseSobolevENorm_lt_top
        hD_sm (lt_top_iff_ne_top.mpr hD_fin) (mem_phaseMultiIndices.mp hq)
    have hlinf := abs_le_phaseSobolevNorm (d := d) (N := d + 2) le_rfl hD_sm hD_fin x v
    have hsub_eq : phasePartialDeriv α β (h0Seq n) x v - phasePartialDeriv α β h₀ x v =
        phasePartialDeriv α β (fun y w ↦ h0Seq n y w - h₀ y w) x v := by
      change _ = phasePartialDeriv α β (h0Seq n - h₀) x v
      rw [phasePartialDeriv_sub α β (hseq_sm n).of_infty hh₀_sm.of_infty]
      rfl
    rw [hsub_eq]
    have hsob_le := (phaseNormSq_le_phaseSobolevNorm_sq hD_sm hD_l2).2
    have hnorm_le := phaseNormSq_phasePartialDeriv_le α β (d + 2) hsub_sm.of_infty
    have hdiff_lt : phaseNormSq d k (fun y w ↦ h0Seq n y w - h₀ y w) < δ := by
      have hd0 := hN0 n hn
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (phaseNormSq_nonneg d k _)] at hd0
      exact hd0
    have hsq_norm : phaseNormSq d (d + 2)
        (phasePartialDeriv α β (fun y w ↦ h0Seq n y w - h₀ y w)) ≤ δ :=
      le_trans hnorm_le hdiff_lt.le
    calc |phasePartialDeriv α β (fun y w ↦ h0Seq n y w - h₀ y w) x v|
        ≤ phaseSobolevLinfConst d * phaseSobolevNorm (d + 2)
            (phasePartialDeriv α β (fun y w ↦ h0Seq n y w - h₀ y w)) := hlinf
      _ ≤ phaseSobolevLinfConst d * Real.sqrt (((phaseMultiIndices d (d + 2)).card : ℝ) *
            phaseNormSq d (d + 2) (phasePartialDeriv α β (fun y w ↦ h0Seq n y w - h₀ y w))) :=
          mul_le_mul_of_nonneg_left hsob_le (phaseSobolevLinfConst_nonneg d)
      _ ≤ phaseSobolevLinfConst d *
            Real.sqrt (((phaseMultiIndices d (d + 2)).card : ℝ) * δ) := by
          gcongr
          exact phaseSobolevLinfConst_nonneg d
      _ = C * Real.sqrt δ := by
          rw [Real.sqrt_mul (Nat.cast_nonneg _), mul_assoc]
      _ = C * (ε / (C + 1)) := by
          rw [Real.sqrt_div (sq_nonneg ε), Real.sqrt_sq hε.le,
            Real.sqrt_sq (by linarith)]
      _ ≤ ε := by
          have h1 : C / (C + 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
          calc C * (ε / (C + 1)) = (C / (C + 1)) * ε := by ring
            _ ≤ 1 * ε := mul_le_mul_of_nonneg_right h1 hε.le
            _ = ε := one_mul ε

end MomentCorrectionAndApproxSeq

end MeasureTheory
