module

public import PaperLib.Analysis.HarmonicAnalysis.CalderonZygmund

import PaperLib.Analysis.HarmonicAnalysis.CalderonZygmundCorollaries.Commutator

/-!
# Converse of Coifman–Rochberg–Weiss and BMO Characterization on `ℝ`

Under standard Lean axioms, converse of the Coifman–Rochberg–Weiss commutator theorem for the
Hilbert transform on
`ℝ` and the full characterization `[b, H]` bounded on `L^p(ℝ)` if and only if `b ∈ BMO(ℝ)`
(`1 < p < ∞`), combining the (under standard Lean axioms) converse with
`MeasureTheory.hilbertTransform_commutator_eLpNorm_le` from
`PaperLib.Analysis.HarmonicAnalysis.CalderonZygmundCorollaries.Commutator`.

## Main declarations

* `MeasureTheory.bmoSeminorm_le_of_hilbertTransform_commutator_eLpNorm_le`: proved in Lean with
  standard axioms, quantitative
  control `TauCeti.bmoSeminorm b volume ≤ ENNReal.ofReal (6 * Real.pi) * M` from an `L^p`
  commutator bound for `[b, H]`.
* `MeasureTheory.memBMO_of_hilbertTransform_commutator_Lp_bounded`: proved in Lean with standard
  axioms, implication that
  `L^p(ℝ)` boundedness of `[b, H]` (`1 < p`) implies `b ∈ BMO(ℝ)`.
* `MeasureTheory.hilbertTransform_commutator_Lp_bounded_iff_memBMO`: proved in Lean with standard
  axioms, full equivalence
  `[b, H] bounded on L^p(ℝ) ↔ b ∈ BMO(ℝ)`.
-/

@[expose] public section

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace MeasureTheory

/-! ### Converse of Coifman–Rochberg–Weiss and BMO Characterization on `ℝ` -/

section CommutatorConverse

private lemma memLp_indicator_two_of_ae_bound {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] {μ : Measure X} {s : Set X} (hs : MeasurableSet s) (hs_fin : μ s < ∞)
    {f : X → E} (hf : AEStronglyMeasurable f (μ.restrict s)) {C : ℝ}
    (hC : ∀ᵐ x ∂μ.restrict s, ‖f x‖ ≤ C) : MemLp (s.indicator f) 2 μ := by
  change eLpNorm (s.indicator f) 2 μ < ∞
  rw [eLpNorm_indicator_eq_eLpNorm_restrict hs.nullMeasurableSet]
  exact (eLpNorm_le_of_ae_bound hf hC).trans_lt <| ENNReal.mul_lt_top
    (ENNReal.rpow_lt_top_of_nonneg (by norm_num)
      (by rw [Measure.restrict_apply_univ]; exact hs_fin.ne)) ENNReal.ofReal_lt_top

private lemma hilbert_commutator_cancel_ae {c r : ℝ} (hr : 0 < r) {S : Set ℝ}
    (hSm : MeasurableSet S) (hS_sub : S ⊆ Set.Icc (c + 3 * r) (c + 5 * r))
    (hS0 : (volume : Measure ℝ) S ≠ 0) {b : ℝ → ℂ} (hb_Sint : IntegrableOn b S volume)
    {f₁ f₂ bf₁ bf₂ : Lp ℂ 2 (volume : Measure ℝ)}
    (hf1_ae : (f₁ : ℝ → ℂ) =ᵐ[volume] S.indicator fun _ ↦ (1 : ℂ))
    (hf2_ae : (f₂ : ℝ → ℂ) =ᵐ[volume] S.indicator fun y ↦ ((y - c : ℝ) : ℂ))
    (hbf1_ae : (bf₁ : ℝ → ℂ) =ᵐ[volume] S.indicator b)
    (hbf2_ae : (bf₂ : ℝ → ℂ) =ᵐ[volume] S.indicator fun y ↦ b y * ((y - c : ℝ) : ℂ)) :
    ∀ᵐ x ∂(volume.restrict (ball c r)),
      (((volume : Measure ℝ).real S : ℝ) : ℂ) * (b x - ⨍ y in S, b y ∂volume) =
        ((Real.pi : ℝ) : ℂ) *
          (((x - c : ℝ) : ℂ) * (b x * hilbertTransform f₁ x - hilbertTransform bf₁ x) -
            (b x * hilbertTransform f₂ x - hilbertTransform bf₂ x)) := by
  set B' : Set ℝ := Set.Icc (c + 3 * r) (c + 5 * r)
  have hS_fin : (volume : Measure ℝ) S ≠ ∞ :=
    ((measure_mono hS_sub).trans_lt measure_Icc_lt_top).ne
  have hvolS_pos : 0 < (volume : Measure ℝ).real S := ENNReal.toReal_pos hS0 hS_fin
  have hlin_m : AEStronglyMeasurable (fun y : ℝ ↦ ((y - c : ℝ) : ℂ)) (volume.restrict S) :=
    (Complex.continuous_ofReal.comp (continuous_id.sub continuous_const)).aestronglyMeasurable
  have hvan : ∀ {g : Lp ℂ 2 volume} {φ : ℝ → ℂ},
      (g : ℝ → ℂ) =ᵐ[volume] S.indicator φ → ∀ᵐ y, y ∉ B' → g y = 0 :=
    fun h ↦ h.mono fun y hy hn ↦ by rw [hy, indicator_of_notMem fun hs ↦ hn (hS_sub hs)]
  rw [ae_restrict_iff' measurableSet_ball]
  filter_upwards [ae_hilbertTransform_eq_integral f₁ isCompact_Icc (hvan hf1_ae),
    ae_hilbertTransform_eq_integral f₂ isCompact_Icc (hvan hf2_ae),
    ae_hilbertTransform_eq_integral bf₁ isCompact_Icc (hvan hbf1_ae),
    ae_hilbertTransform_eq_integral bf₂ isCompact_Icc (hvan hbf2_ae)] with x h1 h2 hb1 hb2 hxB
  rw [Real.ball_eq_Ioo, mem_Ioo] at hxB
  have hxB' : x ∉ B' := fun hm ↦ by linarith [hxB.2, hm.1]
  rw [h1 hxB', h2 hxB', hb1 hxB', hb2 hxB']
  have hxy_ne : ∀ y ∈ B', x - y ≠ 0 := fun y hy ↦ by linarith [hxB.2, hy.1]
  have hinv_cont : ContinuousOn (fun y : ℝ ↦ (Real.pi * (x - y))⁻¹) B' :=
    ContinuousOn.inv₀ (continuousOn_const.mul (continuousOn_const.sub continuousOn_id))
      fun y hy ↦ mul_ne_zero Real.pi_ne_zero (hxy_ne y hy)
  have hK_bd : ∀ y ∈ B', |(Real.pi * (x - y))⁻¹| ≤ (2 * Real.pi * r)⁻¹ := fun y hy ↦ by
    rw [abs_inv, abs_mul, abs_of_pos Real.pi_pos, abs_of_neg (by linarith [hxB.2, hy.1])]
    exact inv_anti₀ (by positivity) (by nlinarith [Real.pi_pos, hxB.2, hy.1])
  have hker_eq : ∀ {g : Lp ℂ 2 volume} {φ : ℝ → ℂ}, (g : ℝ → ℂ) =ᵐ[volume] S.indicator φ →
      ∫ y, ((Real.pi * (x - y))⁻¹ : ℝ) • g y =
        ∫ y in S, ((Real.pi * (x - y))⁻¹ : ℝ) • φ y := fun h ↦ by
    rw [← integral_indicator hSm]
    exact integral_congr_ae <|
      h.mono fun y hy ↦ by dsimp only; rw [hy]; by_cases h' : y ∈ S <;> simp [h']
  rw [hker_eq hf1_ae, hker_eq hf2_ae, hker_eq hbf1_ae, hker_eq hbf2_ae]
  have hint1 : IntegrableOn (fun y : ℝ ↦ ((Real.pi * (x - y))⁻¹ : ℝ) • (1 : ℂ)) S volume :=
    (hinv_cont.smul continuousOn_const).integrableOn_Icc.mono_set hS_sub
  have hint2 : IntegrableOn
      (fun y : ℝ ↦ ((Real.pi * (x - y))⁻¹ : ℝ) • ((y - c : ℝ) : ℂ)) S volume :=
    ((hinv_cont.smul (Complex.continuous_ofReal.continuousOn.comp
      (continuousOn_id.sub continuousOn_const) (mapsTo_univ _ _))).integrableOn_Icc).mono_set hS_sub
  have hintb : ∀ {ψ : ℝ → ℂ} {C : ℝ}, AEStronglyMeasurable ψ (volume.restrict S) →
      (∀ y ∈ S, ‖ψ y‖ ≤ C * ‖b y‖) →
      IntegrableOn (fun y : ℝ ↦ ((Real.pi * (x - y))⁻¹ : ℝ) • ψ y) S volume :=
    fun {ψ C} hψm hψb ↦ (hb_Sint.norm.const_mul ((2 * Real.pi * r)⁻¹ * C)).mono'
      (((hinv_cont.mono hS_sub).aestronglyMeasurable hSm).smul hψm)
      ((ae_restrict_mem hSm).mono fun y hy ↦ by
        rw [norm_smul, Real.norm_eq_abs, mul_assoc]
        exact mul_le_mul (hK_bd y (hS_sub hy)) (hψb y hy) (norm_nonneg _) (by positivity))
  have hintb1 := hintb hb_Sint.aestronglyMeasurable (C := 1) fun y _ ↦ by simp
  have hintb2 := hintb (ψ := fun y ↦ b y * ((y - c : ℝ) : ℂ)) (C := 5 * r)
    (hb_Sint.aestronglyMeasurable.mul hlin_m) fun y hy ↦ by
      have hy' := hS_sub hy
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (by linarith [hy'.1]), mul_comm]
      exact mul_le_mul_of_nonneg_right (by linarith [hy'.2]) (norm_nonneg _)
  rw [← integral_const_mul (b x), ← integral_const_mul (b x),
    ← integral_sub (hint1.const_mul (b x)) hintb1, ← integral_const_mul ((x - c : ℝ) : ℂ),
    ← integral_sub (hint2.const_mul (b x)) hintb2, ← integral_sub]
  swap; · exact ((hint1.const_mul (b x)).sub hintb1).const_mul ((x - c : ℝ) : ℂ)
  swap; · exact (hint2.const_mul (b x)).sub hintb2
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hsimp : ∀ y ∈ S, ((x - c : ℝ) : ℂ) *
        (b x * (((Real.pi * (x - y))⁻¹ : ℝ) • (1 : ℂ)) - ((Real.pi * (x - y))⁻¹ : ℝ) • b y) -
        (b x * (((Real.pi * (x - y))⁻¹ : ℝ) • ((y - c : ℝ) : ℂ)) -
          ((Real.pi * (x - y))⁻¹ : ℝ) • (b y * ((y - c : ℝ) : ℂ))) =
      ((Real.pi⁻¹ : ℝ) : ℂ) * (b x - b y) := fun y hy ↦ by
    have hxy : (x : ℂ) - (y : ℂ) ≠ 0 := by
      simpa only [Complex.ofReal_sub] using Complex.ofReal_ne_zero.mpr (hxy_ne y (hS_sub hy))
    simp only [Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_sub]
    field_simp [hxy, hpi]; ring
  rw [setIntegral_congr_fun hSm hsimp, integral_const_mul,
    integral_sub (integrableOn_const hS_fin) hb_Sint, setIntegral_const]
  have havg' : ∫ y in S, b y = (((volume : Measure ℝ).real S : ℝ) : ℂ) * ⨍ y in S, b y ∂volume := by
    simp only [setAverage_eq, Complex.real_smul, Complex.ofReal_inv]
    rw [← mul_assoc, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hvolS_pos.ne'), one_mul]
  rw [havg', Complex.real_smul, Complex.ofReal_inv]; field_simp [hpi]

private lemma hilbert_commutator_subset_osc_le {p : ℝ} (hp : 1 < p)
    {b : ℝ → ℂ} (hb_loc : LocallyIntegrable b volume) {M : ℝ≥0}
    (hcomm : ∀ (f : Lp ℂ 2 (volume : Measure ℝ)) (hbf : MemLp (fun x ↦ b x * f x) 2 volume),
      eLpNorm (fun x ↦ b x * hilbertTransform f x - hilbertTransform (hbf.toLp _) x)
          (ENNReal.ofReal p) volume ≤ M * eLpNorm f (ENNReal.ofReal p) volume)
    {c r : ℝ} (hr : 0 < r) {S : Set ℝ} (hSm : MeasurableSet S)
    (hS_sub : S ⊆ Set.Icc (c + 3 * r) (c + 5 * r)) {K : ℝ} (hK : 0 ≤ K)
    (hb_Sbd : ∀ᵐ y ∂(volume.restrict S), ‖b y‖ ≤ K) :
    (volume : Measure ℝ) S * ⨍⁻ x in ball c r, ‖b x - ⨍ y in ball c r, b y ∂volume‖ₑ ≤
      ENNReal.ofReal (6 * Real.pi) * M * ENNReal.ofReal (2 * r) := by
  by_cases hS0 : (volume : Measure ℝ) S = 0
  · simp [hS0]
  have hp_pos : 0 < p := zero_lt_one.trans hp; have h2r_pos : 0 < 2 * r := by positivity
  set B := ball c r
  have hvolB : (volume : Measure ℝ) B = ENNReal.ofReal (2 * r) := Real.volume_ball c r
  have hS_le : (volume : Measure ℝ) S ≤ ENNReal.ofReal (2 * r) :=
    (measure_mono hS_sub).trans_eq (by rw [Real.volume_Icc]; congr 1; ring)
  have hS_fin : (volume : Measure ℝ) S < ∞ := hS_le.trans_lt ENNReal.ofReal_lt_top
  have hb_Bint : IntegrableOn b B volume :=
    (hb_loc.integrableOn_isCompact (isCompact_closedBall c r)).mono_set ball_subset_closedBall
  have hb_Sint : IntegrableOn b S volume :=
    (hb_loc.integrableOn_isCompact isCompact_Icc).mono_set hS_sub
  have hf1_mem : MemLp (S.indicator fun _ : ℝ ↦ (1 : ℂ)) 2 volume :=
    memLp_indicator_const 2 hSm.nullMeasurableSet (1 : ℂ) (Or.inr hS_fin.ne)
  have hlin_m : AEStronglyMeasurable (fun y : ℝ ↦ ((y - c : ℝ) : ℂ)) (volume.restrict S) :=
    (Complex.continuous_ofReal.comp (continuous_id.sub continuous_const)).aestronglyMeasurable
  have hlin_bd : ∀ᵐ y ∂(volume.restrict S), ‖((y - c : ℝ) : ℂ)‖ ≤ 5 * r :=
    (ae_restrict_mem hSm).mono fun y hy ↦ by
      rcases hS_sub hy with ⟨hy1, hy2⟩
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]; linarith
  have hf2_mem := memLp_indicator_two_of_ae_bound hSm hS_fin hlin_m hlin_bd
  let f₁ := hf1_mem.toLp (S.indicator fun _ ↦ (1 : ℂ))
  let f₂ := hf2_mem.toLp (S.indicator fun y ↦ ((y - c : ℝ) : ℂ))
  have hbf1_ae0 : (fun y ↦ b y * f₁ y) =ᵐ[volume] S.indicator b :=
    hf1_mem.coeFn_toLp.mono fun y hy ↦ by dsimp only; rw [hy]; by_cases h : y ∈ S <;> simp [h]
  have hbf1_mem : MemLp (fun y ↦ b y * f₁ y) 2 volume :=
    (memLp_indicator_two_of_ae_bound hSm hS_fin hb_Sint.aestronglyMeasurable hb_Sbd).ae_eq
      hbf1_ae0.symm
  have hbf2_ae0 : (fun y ↦ b y * f₂ y) =ᵐ[volume] S.indicator fun y ↦ b y * ((y - c : ℝ) : ℂ) :=
    hf2_mem.coeFn_toLp.mono fun y hy ↦ by dsimp only; rw [hy]; by_cases h : y ∈ S <;> simp [h]
  have hbf2_mem : MemLp (fun y ↦ b y * f₂ y) 2 volume :=
    (memLp_indicator_two_of_ae_bound hSm hS_fin (f := fun y ↦ b y * ((y - c : ℝ) : ℂ))
      (hb_Sint.aestronglyMeasurable.mul hlin_m) (C := K * (5 * r)) <| by
        filter_upwards [hb_Sbd, hlin_bd] with y h1 h2
        rw [norm_mul]; exact mul_le_mul h1 h2 (norm_nonneg _) hK).ae_eq hbf2_ae0.symm
  let bf₁ := hbf1_mem.toLp (fun y ↦ b y * f₁ y); let bf₂ := hbf2_mem.toLp (fun y ↦ b y * f₂ y)
  set bS : ℂ := ⨍ y in S, b y ∂volume
  have hid := hilbert_commutator_cancel_ae hr hSm hS_sub hS0 hb_Sint hf1_mem.coeFn_toLp
    hf2_mem.coeFn_toLp (hbf1_mem.coeFn_toLp.trans hbf1_ae0) (hbf2_mem.coeFn_toLp.trans hbf2_ae0)
  have hcomm_L1 : ∀ {f : Lp ℂ 2 volume} (hbf : MemLp (fun x ↦ b x * f x) 2 volume)
      {φ : ℝ → ℂ} {C : ℝ}, (f : ℝ → ℂ) =ᵐ[volume] S.indicator φ →
      AEStronglyMeasurable φ (volume.restrict S) → (∀ᵐ y ∂volume.restrict S, ‖φ y‖ ≤ C) →
      ∫⁻ x in B, ‖b x * hilbertTransform f x - hilbertTransform (hbf.toLp _) x‖ₑ ≤
        M * ENNReal.ofReal C * ENNReal.ofReal (2 * r) := fun {f} hbf {φ C} hf hφ hC ↦ by
    have hmeas : AEStronglyMeasurable (fun x ↦ b x * hilbertTransform f x -
        hilbertTransform (hbf.toLp _) x) (volume.restrict B) :=
      (hb_Bint.aestronglyMeasurable.mul (Lp.aestronglyMeasurable _).restrict).sub
        (Lp.aestronglyMeasurable _).restrict
    have hfLp : eLpNorm f (ENNReal.ofReal p) volume ≤
        ENNReal.ofReal C * ENNReal.ofReal (2 * r) ^ p⁻¹ := by
      rw [eLpNorm_congr_ae hf, eLpNorm_indicator_eq_eLpNorm_restrict hSm.nullMeasurableSet]
      refine (eLpNorm_le_of_ae_bound hφ hC).trans ?_
      rw [Measure.restrict_apply_univ, ENNReal.toReal_ofReal hp_pos.le, mul_comm]
      exact mul_le_mul_right (ENNReal.rpow_le_rpow hS_le (by positivity)) _
    refine ((eLpNorm_one_eq_lintegral_eNorm hmeas).symm.trans_le <|
      eLpNorm_le_eLpNorm_mul_rpow_measure_univ
        (ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal hp.le) hmeas).trans ?_
    rw [Measure.restrict_apply_univ, hvolB, ENNReal.toReal_one, ENNReal.toReal_ofReal hp_pos.le,
      div_one, one_div]
    refine (mul_le_mul_left ((eLpNorm_restrict_le _ _ _ _).trans
      ((hcomm f hbf).trans (mul_le_mul_right hfLp _))) _).trans_eq ?_
    rw [mul_assoc (M : ℝ≥0∞), mul_assoc (ENNReal.ofReal C),
      ← ENNReal.rpow_add _ _ (ENNReal.ofReal_pos.mpr h2r_pos).ne' ENNReal.ofReal_ne_top,
      add_sub_cancel, ENNReal.rpow_one, ← mul_assoc]
  have hpt : ∀ᵐ x ∂(volume.restrict B), (volume : Measure ℝ) S * ‖b x - bS‖ₑ ≤
      ENNReal.ofReal Real.pi * (ENNReal.ofReal r * ‖b x * hilbertTransform f₁ x -
        hilbertTransform bf₁ x‖ₑ + ‖b x * hilbertTransform f₂ x - hilbertTransform bf₂ x‖ₑ) := by
    filter_upwards [hid, ae_restrict_mem measurableSet_ball] with x hx hxB
    rw [show (volume : Measure ℝ) S * ‖b x - bS‖ₑ =
          ‖(((volume : Measure ℝ).real S : ℝ) : ℂ) * (b x - bS)‖ₑ by
        rw [eNorm_mul]; congr 1
        rw [← ofReal_norm, Complex.norm_real,
          Real.norm_of_nonneg (show 0 ≤ (volume : Measure ℝ).real S from ENNReal.toReal_nonneg),
          Measure.real, ENNReal.ofReal_toReal hS_fin.ne],
      hx, eNorm_mul, ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
    refine mul_le_mul_right (eNorm_sub_le.trans (add_le_add_left (by
      rw [eNorm_mul]; refine mul_le_mul_left ?_ _
      rw [← ofReal_norm, Complex.norm_real, Real.norm_eq_abs]
      exact ENNReal.ofReal_le_ofReal (Real.dist_eq x c ▸ (mem_ball.mp hxB).le)) _)) _
  have hmeas1 : AEMeasurable (fun x ↦ ENNReal.ofReal r *
      ‖b x * hilbertTransform f₁ x - hilbertTransform bf₁ x‖ₑ) (volume.restrict B) :=
    (((hb_Bint.aestronglyMeasurable.mul (Lp.aestronglyMeasurable _).restrict).sub
      (Lp.aestronglyMeasurable _).restrict).eNorm).const_mul _
  refine (ENNReal.mul_le_mul_iff_left (ENNReal.ofReal_pos.mpr h2r_pos).ne'
    ENNReal.ofReal_ne_top).mp ?_
  calc (volume : Measure ℝ) S * (⨍⁻ x in B, ‖b x - ⨍ y in B, b y ∂volume‖ₑ) * ENNReal.ofReal (2 * r)
      ≤ 2 * (∫⁻ x in B, (volume : Measure ℝ) S * ‖b x - bS‖ₑ) := by
        refine (mul_le_mul_left (mul_le_mul_right
          (TauCeti.setLAverage_enorm_sub_setAverage_le hb_Bint bS) _) _).trans_eq ?_
        rw [show (volume : Measure ℝ) S * (2 * ⨍⁻ x in B, ‖b x - bS‖ₑ) * ENNReal.ofReal (2 * r) =
          2 * ((volume : Measure ℝ) S * ((⨍⁻ x in B, ‖b x - bS‖ₑ) * volume B)) by rw [hvolB]; ring,
          setLAverage_eq, ENNReal.div_mul_cancel
            (by rw [hvolB]; exact (ENNReal.ofReal_pos.mpr h2r_pos).ne')
            (by rw [hvolB]; exact ENNReal.ofReal_ne_top), lintegral_const_mul' _ _ hS_fin.ne]
    _ ≤ 2 * (ENNReal.ofReal Real.pi *
          (ENNReal.ofReal r *
              (∫⁻ x in B, ‖b x * hilbertTransform f₁ x - hilbertTransform bf₁ x‖ₑ) +
            ∫⁻ x in B, ‖b x * hilbertTransform f₂ x - hilbertTransform bf₂ x‖ₑ)) := by
        gcongr; exact (lintegral_mono_ae hpt).trans_eq (by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left' hmeas1,
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top])
    _ ≤ 2 * (ENNReal.ofReal Real.pi *
          (ENNReal.ofReal r * (M * ENNReal.ofReal 1 * ENNReal.ofReal (2 * r)) +
            M * ENNReal.ofReal (5 * r) * ENNReal.ofReal (2 * r))) := by
        gcongr
        · exact hcomm_L1 hbf1_mem hf1_mem.coeFn_toLp aestronglyMeasurable_const
            (.of_forall fun _ ↦ by simp)
        · exact hcomm_L1 hbf2_mem hf2_mem.coeFn_toLp hlin_m hlin_bd
    _ = ENNReal.ofReal (6 * Real.pi) * M * ENNReal.ofReal (2 * r) * ENNReal.ofReal (2 * r) := by
        set u := ENNReal.ofReal (2 * r)
        rw [ENNReal.ofReal_one, mul_one, ← ENNReal.ofReal_ofNat,
          show ENNReal.ofReal 2 * (ENNReal.ofReal Real.pi * (ENNReal.ofReal r * (M * u) +
              M * ENNReal.ofReal (5 * r) * u)) =
            M * (ENNReal.ofReal 2 * ENNReal.ofReal Real.pi *
              (ENNReal.ofReal r + ENNReal.ofReal (5 * r)) * u) by ring,
          show ENNReal.ofReal (6 * Real.pi) * M * u * u =
            M * (ENNReal.ofReal (6 * Real.pi) * u * u) by ring,
          ← ENNReal.ofReal_mul zero_le_two, ← ENNReal.ofReal_add hr.le (by positivity),
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        rw [show 2 * Real.pi * (r + 5 * r) * (2 * r) = 6 * Real.pi * (2 * r) * (2 * r) by ring,
          ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]

/-- **standard Lean axioms Converse of Coifman–Rochberg–Weiss on `ℝ`**: if `b : ℝ → ℂ` is
locally integrable
and the commutator `[b, H]` satisfies an `L^p` bound with constant `M` (`1 < p`), then
`TauCeti.bmoSeminorm b volume ≤ ENNReal.ofReal (6 * Real.pi) * M`. -/
theorem bmoSeminorm_le_of_hilbertTransform_commutator_eLpNorm_le {p : ℝ} (hp : 1 < p)
    {b : ℝ → ℂ} (hb_loc : LocallyIntegrable b volume) {M : ℝ≥0}
    (hcomm : ∀ (f : Lp ℂ 2 (volume : Measure ℝ)) (hbf : MemLp (fun x ↦ b x * f x) 2 volume),
      eLpNorm (fun x ↦ b x * hilbertTransform f x - hilbertTransform (hbf.toLp _) x)
          (ENNReal.ofReal p) volume ≤ M * eLpNorm f (ENNReal.ofReal p) volume) :
    TauCeti.bmoSeminorm b volume ≤ ENNReal.ofReal (6 * Real.pi) * M := by
  refine TauCeti.bmoSeminorm_le fun c r ↦ ?_
  rcases le_or_gt r 0 with hr | hr
  · simp [ball_eq_empty.mpr hr]
  set B' : Set ℝ := Set.Icc (c + 3 * r) (c + 5 * r)
  have hvolB' : (volume : Measure ℝ) B' = ENNReal.ofReal (2 * r) := by
    rw [Real.volume_Icc]; congr 1; ring
  have h2r_pos : 0 < 2 * r := by positivity
  let b' : ℝ → ℂ := hb_loc.aestronglyMeasurable.mk b
  have hb'_m : StronglyMeasurable b' := hb_loc.aestronglyMeasurable.stronglyMeasurable_mk
  have hb'_ae : b =ᵐ[volume] b' := hb_loc.aestronglyMeasurable.ae_eq_mk
  let S : ℕ → Set ℝ := fun k ↦ B' ∩ {y : ℝ | ‖b' y‖ ≤ (k : ℝ)}
  have hSm : ∀ k, MeasurableSet (S k) := fun k ↦
    measurableSet_Icc.inter (measurableSet_le hb'_m.norm.measurable measurable_const)
  have hS_mono : Monotone S := fun _ _ hmn _ hy ↦
    ⟨hy.1, show ‖b' _‖ ≤ _ from le_trans hy.2 (Nat.cast_le.mpr hmn)⟩
  have hS_union : ⋃ k : ℕ, S k = B' := by
    ext y; simp only [mem_iUnion, S, mem_inter_iff, mem_ofPred_eq]
    exact ⟨fun ⟨_, hy, _⟩ ↦ hy, fun hy ↦ ⟨Nat.ceil ‖b' y‖, hy, Nat.le_ceil _⟩⟩
  have hS_tend : Tendsto (fun k ↦ (volume : Measure ℝ) (S k)) atTop
      (𝓝 (ENNReal.ofReal (2 * r))) := by
    rw [← hvolB', ← hS_union]; exact tendsto_measure_iUnion_atTop hS_mono
  have hbound : ∀ k : ℕ,
      (volume : Measure ℝ) (S k) * ⨍⁻ x in ball c r, ‖b x - ⨍ y in ball c r, b y ∂volume‖ₑ ≤
        ENNReal.ofReal (6 * Real.pi) * M * ENNReal.ofReal (2 * r) := fun k ↦
    hilbert_commutator_subset_osc_le hp hb_loc hcomm hr (hSm k) inter_subset_left
      (Nat.cast_nonneg k) (by
        filter_upwards [ae_restrict_of_ae hb'_ae, ae_restrict_mem (hSm k)] with y hy1 hy2
        rw [hy1]; exact hy2.2)
  have hlim : ENNReal.ofReal (2 * r) * ⨍⁻ x in ball c r, ‖b x - ⨍ y in ball c r, b y ∂volume‖ₑ ≤
      ENNReal.ofReal (6 * Real.pi) * M * ENNReal.ofReal (2 * r) :=
    le_of_tendsto (ENNReal.Tendsto.mul_const hS_tend (Or.inl (ENNReal.ofReal_pos.mpr h2r_pos).ne'))
      (.of_forall hbound)
  exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr h2r_pos).ne'
    ENNReal.ofReal_ne_top).mp (hlim.trans_eq (mul_comm _ _))

/-- **standard Lean axioms Converse of Coifman–Rochberg–Weiss on `ℝ`**: boundedness of `[b, H]`
on `L^p(ℝ)`
(`1 < p`) for a locally integrable function `b : ℝ → ℂ` implies `b ∈ BMO(ℝ)`. -/
theorem memBMO_of_hilbertTransform_commutator_Lp_bounded {p : ℝ} (hp : 1 < p)
    {b : ℝ → ℂ} (hb_loc : LocallyIntegrable b volume)
    (hcomm : ∃ M : ℝ≥0, ∀ (f : Lp ℂ 2 (volume : Measure ℝ))
      (hbf : MemLp (fun x ↦ b x * f x) 2 volume),
      eLpNorm (fun x ↦ b x * hilbertTransform f x - hilbertTransform (hbf.toLp _) x)
          (ENNReal.ofReal p) volume ≤ M * eLpNorm f (ENNReal.ofReal p) volume) :
    TauCeti.MemBMO b volume := by
  obtain ⟨M, hM⟩ := hcomm
  exact TauCeti.memBMO_iff.mpr ⟨hb_loc,
    (bmoSeminorm_le_of_hilbertTransform_commutator_eLpNorm_le hp hb_loc hM).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.coe_lt_top)⟩

/-- **Coifman–Rochberg–Weiss BMO Characterization Theorem on `ℝ`** (under standard Lean axioms):
for `1 < p < ∞` and any locally integrable function `b : ℝ → ℂ`, the commutator `[b, H]` is bounded
on `L^p(ℝ)` if and only if `b ∈ BMO(ℝ)`. -/
theorem hilbertTransform_commutator_Lp_bounded_iff_memBMO {p : ℝ} (hp : 1 < p)
    {b : ℝ → ℂ} (hb_loc : LocallyIntegrable b volume) :
    (∃ M : ℝ≥0, ∀ (f : Lp ℂ 2 (volume : Measure ℝ))
        (hbf : MemLp (fun x ↦ b x * f x) 2 volume),
        eLpNorm (fun x ↦ b x * hilbertTransform f x - hilbertTransform (hbf.toLp _) x)
            (ENNReal.ofReal p) volume ≤ M * eLpNorm f (ENNReal.ofReal p) volume) ↔
      TauCeti.MemBMO b volume := by
  refine ⟨memBMO_of_hilbertTransform_commutator_Lp_bounded hp hb_loc, fun hb ↦ ?_⟩
  obtain ⟨C, hC⟩ := hilbertTransform_commutator_eLpNorm_le hp
  refine ⟨C * (TauCeti.bmoSeminorm b volume).toNNReal, fun f hbf ↦ ?_⟩
  rw [ENNReal.coe_mul, ENNReal.coe_toNNReal hb.bmoSeminorm_ne_top]
  exact hC hb f hbf

end CommutatorConverse

end MeasureTheory

end
