module

public import PaperLib.Analysis.HarmonicAnalysis.WeightedOscillation.StoppingTime

import TauCeti.MeasureTheory.Integral.Average
import TauCeti.MeasureTheory.Measure.Lebesgue.DyadicCube
import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# Weighted John–Nirenberg Inequality on Open Cubes

Transfers the dyadic weighted John–Nirenberg exponential-tail distribution inequality from
`StoppingTime` to arbitrary open cubes `ball c r` in `ι → ℝ` via affine rescaling and
translation (`affineCubeEquiv`), preserving the Muckenhoupt $A_1$ constant and weighted
$\mathrm{BLO}(w)$ and $\mathrm{BMO}(w)$ seminorms.

## Main declarations

* `MeasureTheory.IsMuckenhouptOne.withDensity_lt_eLowerOsc_div_le`: weighted John–Nirenberg
  exponential decay in `volume.withDensity w` for `eLowerOsc` on open cubes in `ι → ℝ`.
* `MeasureTheory.IsMuckenhouptOne.withDensity_lt_enorm_sub_setAverage_div_le`: weighted
  John–Nirenberg exponential decay in `volume.withDensity w` for `‖f x - f_Q‖ₑ` on open cubes
  in `ι → ℝ`.
-/

public section

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

namespace MeasureTheory

section AffinePullbackAndCubeJN

variable {ι : Type*} [Fintype ι]

private lemma ae_smul_measure_iff_enn {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {a : ℝ≥0∞} (ha : a ≠ 0) {p : X → Prop} : (∀ᵐ x ∂(a • μ), p x) ↔ ∀ᵐ x ∂μ, p x := by
  rw [ae_iff, ae_iff, _root_.smul_apply, smul_eq_mul, mul_eq_zero, or_iff_right ha]

private lemma dyadicCube_ae_eq_ball (k : ℤ) (m : ι → ℤ) :
    TauCeti.dyadicCube k m =ᵐ[volume]
      ball (fun i ↦ ((m i : ℝ) + 2⁻¹) * 2 ^ k) (2 ^ k / 2) := by
  let c : ι → ℝ := fun i ↦ ((m i : ℝ) + 2⁻¹) * 2 ^ k
  have hr : (0 : ℝ) < 2 ^ k / 2 := by positivity
  have hnull : (volume : Measure (ι → ℝ)) (closedBall c (2 ^ k / 2) \ ball c (2 ^ k / 2)) = 0 := by
    rw [measure_sdiff Metric.ball_subset_closedBall measurableSet_ball.nullMeasurableSet
      measure_ball_lt_top.ne, Real.volume_pi_closedBall c hr.le, Real.volume_pi_ball c hr,
      tsub_self]
  exact (TauCeti.dyadicCube_ae_eq_closedBall k m).trans (ae_eq_set.mpr ⟨hnull,
    measure_mono_null (sdiff_eq_empty.mpr Metric.ball_subset_closedBall).subset measure_empty⟩)

private lemma withDensity_dyadicCube_lt_top {w : (ι → ℝ) → ℝ≥0∞}
    (hw : IsMuckenhouptOne (volume : Measure (ι → ℝ)) w) (k : ℤ) (m : ι → ℤ) :
    (volume.withDensity w) (TauCeti.dyadicCube k m) < ∞ := by
  rw [measure_congr ((dyadicCube_ae_eq_ball k m).filter_mono
    (withDensity_absolutelyContinuous volume w).ae_le)]
  exact (hw.isMuckenhouptWeight one_lt_two).withDensity_ball_lt_top one_lt_two (by positivity)
    measure_ball_lt_top

private lemma essInf_comp_preimage_of_map_eq_smul {X Y β : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y} (e : X ≃ᵐ Y) {a : ℝ≥0∞} (ha : a ≠ 0)
    (he : μ.map e = a • ν) [CompleteLinearOrder β] [TopologicalSpace β]
    [FirstCountableTopology β] [OrderTopology β] (g : Y → β) (S : Set Y) :
    essInf (g ∘ e) (μ.restrict (e ⁻¹' S)) = essInf g (ν.restrict S) := by
  have hmap : (μ.restrict (e ⁻¹' S)).map e = a • ν.restrict S := by
    rw [← e.measurableEmbedding.restrict_map, he, Measure.restrict_smul]
  refine le_antisymm (le_essInf_of_ae_le _ ?_) (le_essInf_of_ae_le _ ?_)
  · have h1 : ∀ᵐ x ∂μ.restrict (e ⁻¹' S), essInf (g ∘ e) (μ.restrict (e ⁻¹' S)) ≤ g (e x) :=
      ae_essInf_le
    rwa [← e.measurableEmbedding.ae_map_iff (p := fun y ↦ essInf (g ∘ e) _ ≤ g y), hmap,
      ae_smul_measure_iff_enn ha] at h1
  · change ∀ᵐ x ∂μ.restrict (e ⁻¹' S), essInf g (ν.restrict S) ≤ g (e x)
    rw [← e.measurableEmbedding.ae_map_iff (p := fun y ↦ essInf g (ν.restrict S) ≤ g y), hmap,
      ae_smul_measure_iff_enn ha]
    exact ae_essInf_le

private noncomputable def affineCubeEquiv (c : ι → ℝ) {r : ℝ} (hr : 0 < r) :
    (ι → ℝ) ≃ᵐ (ι → ℝ) :=
  ((Homeomorph.smulOfNeZero (2 * r) (by positivity)).trans
    (Homeomorph.addRight (c - fun _ ↦ r))).toMeasurableEquiv

private lemma map_affineCubeEquiv (c : ι → ℝ) {r : ℝ} (hr : 0 < r) :
    (volume : Measure (ι → ℝ)).map (affineCubeEquiv c hr) =
      ENNReal.ofReal ((2 * r) ^ Fintype.card ι)⁻¹ • volume := by
  have h : ⇑(affineCubeEquiv c hr) = (· + (c - fun _ ↦ r)) ∘ ((2 * r) • ·) := rfl
  rw [h, ← Measure.map_map (measurable_add_const _) (measurable_const_smul _),
    Measure.map_addHaar_smul _ (by positivity), Measure.map_smul, map_add_right_eq_self,
    Module.finrank_fintype_fun_eq_card, abs_of_pos (by positivity)]
  exact (measurable_add_const _).aemeasurable

private lemma preimage_affineCubeEquiv_ball (c : ι → ℝ) {r : ℝ} (hr : 0 < r) (z : ι → ℝ) (ρ : ℝ) :
    affineCubeEquiv c hr ⁻¹' ball (affineCubeEquiv c hr z) (2 * r * ρ) = ball z ρ := by
  ext y
  have ha : affineCubeEquiv c hr y - affineCubeEquiv c hr z = (2 * r) • (y - z) := by
    change ((2 * r) • y + (c - fun _ ↦ r)) - ((2 * r) • z + (c - fun _ ↦ r)) = _
    rw [add_sub_add_right_eq_sub, ← smul_sub]
  simp only [mem_preimage, mem_ball, dist_eq_norm, ha, norm_smul,
    Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * r)]
  exact mul_lt_mul_iff_right₀ (by positivity)

private lemma preimage_affineCubeEquiv_ball_self_ae (c : ι → ℝ) {r : ℝ} (hr : 0 < r) :
    affineCubeEquiv c hr ⁻¹' ball c r =ᵐ[volume] TauCeti.dyadicCube 0 (0 : ι → ℤ) := by
  have hc : affineCubeEquiv c hr (fun _ ↦ (2⁻¹ : ℝ)) = c := by
    ext i; change (2 * r) • (2⁻¹ : ℝ) + (c i - r) = c i; simp only [smul_eq_mul]; ring
  have hball : affineCubeEquiv c hr ⁻¹' ball c r = ball (fun _ : ι ↦ (2⁻¹ : ℝ)) (1 / 2) := by
    simpa only [hc, show 2 * r * (1 / 2 : ℝ) = r by ring] using
      preimage_affineCubeEquiv_ball c hr (fun _ ↦ (2⁻¹ : ℝ)) (1 / 2)
  have hball_eq : ball (fun _ : ι ↦ (2⁻¹ : ℝ)) (1 / 2) =
      ball (fun i ↦ (((0 : ℤ) : ℝ) + 2⁻¹) * 2 ^ (0 : ℤ)) (2 ^ (0 : ℤ) / 2) := by
    simp [one_div]
  rw [hball, hball_eq]; exact (dyadicCube_ae_eq_ball 0 (0 : ι → ℤ)).symm

private lemma withDensity_comp_affineCubeEquiv (c : ι → ℝ) {r : ℝ} (hr : 0 < r)
    (w : (ι → ℝ) → ℝ≥0∞) (S : Set (ι → ℝ)) :
    (volume.withDensity (w ∘ affineCubeEquiv c hr)) (affineCubeEquiv c hr ⁻¹' S) =
      ENNReal.ofReal ((2 * r) ^ Fintype.card ι)⁻¹ * (volume.withDensity w) S := by
  rw [← (affineCubeEquiv c hr).map_apply,
    (affineCubeEquiv c hr).measurableEmbedding.map_withDensity_comp,
    map_affineCubeEquiv c hr, withDensity_smul_measure, _root_.smul_apply, smul_eq_mul]

private lemma isMuckenhouptOne_comp_affineCubeEquiv (c : ι → ℝ) {r : ℝ} (hr : 0 < r)
    {w : (ι → ℝ) → ℝ≥0∞} (hw : IsMuckenhouptOne (volume : Measure (ι → ℝ)) w) :
    IsMuckenhouptOne (volume : Measure (ι → ℝ)) (w ∘ affineCubeEquiv c hr) ∧
      muckenhouptOneConst (volume : Measure (ι → ℝ)) (w ∘ affineCubeEquiv c hr) ≤
        muckenhouptOneConst (volume : Measure (ι → ℝ)) w := by
  let e := affineCubeEquiv c hr; have hmap := map_affineCubeEquiv c hr
  have ha : ENNReal.ofReal ((2 * r) ^ Fintype.card ι)⁻¹ ≠ 0 :=
    (ENNReal.ofReal_pos.2 (by positivity)).ne'
  have hqmp : QuasiMeasurePreserving e volume volume :=
    ⟨e.measurable.aemeasurable, hmap ▸ Measure.smul_absolutelyContinuous⟩
  have hwp := hqmp.ae hw.2.1
  have hmax : ∀ᵐ x ∂(volume : Measure (ι → ℝ)),
      TauCeti.uncenteredMaximalFunction volume (w ∘ e) x ≤
        muckenhouptOneConst volume w * (w ∘ e) x := by
    filter_upwards [hqmp.ae
      (ae_uncenteredMaximalFunction_le_muckenhouptOneConst_mul hw.2.1)] with x hx
    refine (TauCeti.uncenteredMaximalFunction_le fun y ρ hxy ↦ ?_).trans hx
    have hpre : ball y ρ = e ⁻¹' ball (e y) (2 * r * ρ) :=
      (preimage_affineCubeEquiv_ball c hr y ρ).symm
    rw [hpre]
    simpa only [Function.comp_apply, eNorm_eq_self] using
      (TauCeti.setLAverage_comp_preimage_of_map_eq_smul hmap ha ENNReal.ofReal_ne_top w
        (ball (e y) (2 * r * ρ))).symm ▸
        TauCeti.setLAverage_le_uncenteredMaximalFunction (volume : Measure (ι → ℝ)) w
          (by rwa [← mem_preimage, ← hpre])
  have hle := (muckenhouptOneConst_le_iff hwp).2 hmax
  exact ⟨(muckenhouptOneConst_lt_top_iff (hw.1.comp_quasiMeasurePreserving hqmp) hwp).1
    (hle.trans_lt (isMuckenhouptOne_iff_muckenhouptOneConst_lt_top.mp hw).2.2), hle⟩

private lemma weightedBLOSeminorm_comp_affineCubeEquiv_le (c : ι → ℝ) {r : ℝ} (hr : 0 < r)
    (w : (ι → ℝ) → ℝ≥0∞) (f : (ι → ℝ) → ℝ) :
    weightedBLOSeminorm (w ∘ affineCubeEquiv c hr) (f ∘ affineCubeEquiv c hr) volume ≤
      weightedBLOSeminorm w f volume := by
  let e := affineCubeEquiv c hr; have hmap := map_affineCubeEquiv c hr
  have ha : ENNReal.ofReal ((2 * r) ^ Fintype.card ι)⁻¹ ≠ 0 :=
    (ENNReal.ofReal_pos.2 (by positivity)).ne'
  refine weightedBLOSeminorm_le fun z ρ ↦ ?_
  have hpre : ball z ρ = e ⁻¹' ball (e z) (2 * r * ρ) :=
    (preimage_affineCubeEquiv_ball c hr z ρ).symm
  have hosc : ∀ x, eLowerOsc (f ∘ e) (e ⁻¹' ball (e z) (2 * r * ρ)) volume x =
      eLowerOsc f (ball (e z) (2 * r * ρ)) volume (e x) := fun x ↦ by
    simp only [eLowerOsc_def]; congr 2
    exact essInf_comp_preimage_of_map_eq_smul e ha hmap (fun y ↦ (f y : EReal)) _
  have hint : ∫⁻ x in e ⁻¹' ball (e z) (2 * r * ρ),
        eLowerOsc (f ∘ e) (e ⁻¹' ball (e z) (2 * r * ρ)) volume x ∂volume =
      ∫⁻ x in e ⁻¹' ball (e z) (2 * r * ρ),
        eLowerOsc f (ball (e z) (2 * r * ρ)) volume (e x) ∂volume :=
    lintegral_congr fun x ↦ hosc x
  rw [hpre, withDensity_comp_affineCubeEquiv c hr w _, hint,
    TauCeti.setLIntegral_comp_preimage_of_map_eq_smul hmap _ _,
    ENNReal.mul_div_mul_left _ _ ha ENNReal.ofReal_ne_top]
  exact ball_le_weightedBLOSeminorm w f volume (e z) (2 * r * ρ)

private lemma weightedBMOSeminorm_comp_affineCubeEquiv_le {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (c : ι → ℝ) {r : ℝ} (hr : 0 < r) (w : (ι → ℝ) → ℝ≥0∞) (f : (ι → ℝ) → F) :
    weightedBMOSeminorm (w ∘ affineCubeEquiv c hr) (f ∘ affineCubeEquiv c hr) volume ≤
      weightedBMOSeminorm w f volume := by
  let e := affineCubeEquiv c hr; have hmap := map_affineCubeEquiv c hr
  have ha : ENNReal.ofReal ((2 * r) ^ Fintype.card ι)⁻¹ ≠ 0 :=
    (ENNReal.ofReal_pos.2 (by positivity)).ne'
  refine weightedBMOSeminorm_le fun z ρ ↦ ?_
  rw [(preimage_affineCubeEquiv_ball c hr z ρ).symm, withDensity_comp_affineCubeEquiv c hr w _]
  dsimp only [Function.comp_def]
  rw [TauCeti.setAverage_comp_preimage_of_map_eq_smul hmap ha ENNReal.ofReal_ne_top f _,
    TauCeti.setLIntegral_comp_preimage_of_map_eq_smul hmap
      (fun y ↦ ‖f y - ⨍ u in ball (e z) (2 * r * ρ), f u ∂volume‖ₑ) _,
    ENNReal.mul_div_mul_left _ _ ha ENNReal.ofReal_ne_top]
  exact ball_le_weightedBMOSeminorm w f volume (e z) (2 * r * ρ)

private lemma exp_tail_rhs_ge_one {lam : ℝ} (c : ℝ) (hc : 0 ≤ c) (h : lam ≤ 0 ∨ c = 0) :
    (1 : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp 1) * ENNReal.ofReal (Real.exp (-(lam / c))) := by
  rw [← ENNReal.ofReal_mul (Real.exp_pos 1).le, ENNReal.one_le_ofReal]
  refine one_le_mul_of_one_le_of_one_le (Real.one_le_exp zero_le_one) (Real.one_le_exp ?_)
  rcases h with hlam | rfl
  · exact neg_nonneg.mpr (div_nonpos_of_nonpos_of_nonneg hlam hc)
  · simp

private lemma withDensity_eq_zero_of_setLIntegral_div_eq_zero {Q : Set (ι → ℝ)}
    (hQ : MeasurableSet Q) {w u : (ι → ℝ) → ℝ≥0∞} (hu : AEMeasurable u (volume.restrict Q))
    (hν_top : (volume.withDensity w) Q ≠ ∞)
    (hosc : (∫⁻ x in Q, u x ∂volume) / (volume.withDensity w) Q ≤ 0) {lam : ℝ} (hlam : 0 < lam) :
    (volume.withDensity w) {x ∈ Q | ENNReal.ofReal lam < u x / w x} = 0 := by
  rw [nonpos_iff_eq_zero, ENNReal.div_eq_zero_iff] at hosc
  have hae0 : ∀ᵐ x ∂volume.restrict Q, u x = 0 :=
    (lintegral_eq_zero_iff' hu).1 (hosc.resolve_right hν_top)
  refine withDensity_absolutelyContinuous volume w (measure_mono_null (fun x ⟨hxQ, hgt⟩ ↦ ?_)
    (ae_iff.mp ((ae_restrict_iff' hQ).mp hae0)))
  exact not_imp.2 ⟨hxQ, fun h0 ↦ by
    rw [h0, ENNReal.zero_div] at hgt
    exact not_lt_zero ((ENNReal.ofReal_pos.2 hlam).trans hgt)⟩

private lemma withDensity_ball_div_gt_le_exp_of_dyadicCube {w : (ι → ℝ) → ℝ≥0∞}
    (hw : IsMuckenhouptOne (volume : Measure (ι → ℝ)) w) (c : ι → ℝ) {r : ℝ} (hr : 0 < r)
    (S_ball S_dyad : (ι → ℝ) → ℝ≥0∞) {M M' : ℝ≥0∞} (hM' : M' ≤ M)
    (hS_eq : ∀ y, S_dyad y = S_ball (affineCubeEquiv c hr y))
    (hmeas_ball : AEMeasurable S_ball (volume.restrict (ball c r)))
    (hmeas_dyad : AEMeasurable S_dyad (volume.restrict (TauCeti.dyadicCube 0 (0 : ι → ℤ))))
    (hosc_ball : (∫⁻ x in ball c r, S_ball x ∂volume) / (volume.withDensity w) (ball c r) ≤ M)
    (hosc_dyad : (∫⁻ y in TauCeti.dyadicCube 0 (0 : ι → ℤ), S_dyad y ∂volume) /
      (volume.withDensity (w ∘ affineCubeEquiv c hr)) (TauCeti.dyadicCube 0 0) ≤ M')
    (hdyad : ∀ lam : ℝ, (volume.withDensity (w ∘ affineCubeEquiv c hr))
        {y ∈ TauCeti.dyadicCube 0 (0 : ι → ℤ) |
          ENNReal.ofReal lam < S_dyad y / (w ∘ affineCubeEquiv c hr) y} ≤
      ENNReal.ofReal (Real.exp 1) *
        (volume.withDensity (w ∘ affineCubeEquiv c hr)) (TauCeti.dyadicCube 0 0) *
        ENNReal.ofReal (Real.exp (-(lam / (2 ^ Fintype.card ι * Real.exp 1 *
          (muckenhouptOneConst volume (w ∘ affineCubeEquiv c hr)).toReal * M'.toReal)))))
    (lam : ℝ) :
    (volume.withDensity w) {x ∈ ball c r | ENNReal.ofReal lam < S_ball x / w x} ≤
      ENNReal.ofReal (Real.exp 1) * (volume.withDensity w) (ball c r) *
        ENNReal.ofReal (Real.exp (-(lam / (2 ^ Fintype.card ι * Real.exp 1 *
          (muckenhouptOneConst (volume : Measure (ι → ℝ)) w).toReal * M.toReal)))) := by
  let e := affineCubeEquiv c hr; let w' := w ∘ e
  let a : ℝ≥0∞ := ENNReal.ofReal ((2 * r) ^ Fintype.card ι)⁻¹
  let d : ℝ := 2 ^ Fintype.card ι * Real.exp 1 *
    (muckenhouptOneConst (volume : Measure (ι → ℝ)) w).toReal * M.toReal
  have ha0 : a ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
  have hwB_top : (volume.withDensity w) (ball c r) < ∞ :=
    (hw.isMuckenhouptWeight one_lt_two).withDensity_ball_lt_top one_lt_two hr measure_ball_lt_top
  have hAt : muckenhouptOneConst (volume : Measure (ι → ℝ)) w ≠ ∞ :=
    (isMuckenhouptOne_iff_muckenhouptOneConst_lt_top.mp hw).2.2.ne
  rcases le_or_gt lam 0 with hlam | hlam
  · exact (measure_mono (sep_subset _ _)).trans
      ((le_mul_of_one_le_left' (exp_tail_rhs_ge_one d (by positivity) (.inl hlam))).trans_eq
        (by ring))
  rcases eq_or_ne M 0 with rfl | hM0
  · rw [withDensity_eq_zero_of_setLIntegral_div_eq_zero measurableSet_ball hmeas_ball hwB_top.ne
      hosc_ball hlam]
    exact zero_le
  rcases eq_or_ne M ∞ with rfl | hMt
  · exact (measure_mono (sep_subset _ _)).trans
      ((le_mul_of_one_le_left' (exp_tail_rhs_ge_one d (by positivity)
        (.inr (by simp [d])))).trans_eq (by ring))
  obtain ⟨hw', hAw'⟩ := isMuckenhouptOne_comp_affineCubeEquiv c hr hw
  have hpre_ae := preimage_affineCubeEquiv_ball_self_ae c hr
  have hac := withDensity_absolutelyContinuous (volume : Measure (ι → ℝ)) w'
  have hmeas_lhs : (volume.withDensity w) {x ∈ ball c r | ENNReal.ofReal lam < S_ball x / w x} =
      a⁻¹ * (volume.withDensity w')
        {y ∈ TauCeti.dyadicCube 0 (0 : ι → ℤ) | ENNReal.ofReal lam < S_dyad y / w' y} := by
    have hpre_set : e ⁻¹' {x ∈ ball c r | ENNReal.ofReal lam < S_ball x / w x} =ᵐ[
        volume.withDensity w']
        {y ∈ TauCeti.dyadicCube 0 (0 : ι → ℤ) | ENNReal.ofReal lam < S_dyad y / w' y} :=
      (hpre_ae.filter_mono hac.ae_le).mono fun y hy ↦ by
        simp only [mem_preimage, mem_ofPred_eq, hS_eq y, w', Function.comp_apply]
        exact and_congr_left fun _ ↦ hy
    rw [← measure_congr hpre_set, withDensity_comp_affineCubeEquiv c hr w _, ← mul_assoc,
      ENNReal.inv_mul_cancel ha0 ENNReal.ofReal_ne_top, one_mul]
  have hnu_ball : (volume.withDensity w) (ball c r) =
      a⁻¹ * (volume.withDensity w') (TauCeti.dyadicCube 0 (0 : ι → ℤ)) := by
    rw [← measure_congr (hpre_ae.filter_mono hac.ae_le), withDensity_comp_affineCubeEquiv c hr w _,
      ← mul_assoc, ENNReal.inv_mul_cancel ha0 ENNReal.ofReal_ne_top, one_mul]
  rcases eq_or_ne M' 0 with rfl | hM'0
  · rw [hmeas_lhs, withDensity_eq_zero_of_setLIntegral_div_eq_zero
      (TauCeti.measurableSet_dyadicCube _ _) hmeas_dyad (withDensity_dyadicCube_lt_top hw' _ _).ne
      hosc_dyad hlam, mul_zero]
    exact zero_le
  · have hA'_pos : 0 < (muckenhouptOneConst (volume : Measure (ι → ℝ)) w').toReal :=
      ENNReal.toReal_pos (zero_lt_one.trans_le hw'.one_le_muckenhouptOneConst_volume).ne'
        (isMuckenhouptOne_iff_muckenhouptOneConst_lt_top.mp hw').2.2.ne
    have hM'_pos : 0 < M'.toReal :=
      ENNReal.toReal_pos hM'0 (lt_of_le_of_lt hM' (lt_top_iff_ne_top.mpr hMt)).ne
    have hle_exp : ENNReal.ofReal (Real.exp (-(lam / (2 ^ Fintype.card ι * Real.exp 1 *
          (muckenhouptOneConst (volume : Measure (ι → ℝ)) w').toReal * M'.toReal)))) ≤
        ENNReal.ofReal (Real.exp (-(lam / (2 ^ Fintype.card ι * Real.exp 1 *
          (muckenhouptOneConst (volume : Measure (ι → ℝ)) w).toReal * M.toReal)))) := by
      refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (neg_le_neg (div_le_div_of_nonneg_left
        hlam.le (by positivity) ?_)))
      exact mul_le_mul (mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hAt hAw') (by positivity))
        (ENNReal.toReal_mono hMt hM') ENNReal.toReal_nonneg (by positivity)
    calc (volume.withDensity w) {x ∈ ball c r | ENNReal.ofReal lam < S_ball x / w x}
      _ = a⁻¹ * (volume.withDensity w')
            {y ∈ TauCeti.dyadicCube 0 (0 : ι → ℤ) | ENNReal.ofReal lam < S_dyad y / w' y} :=
          hmeas_lhs
      _ ≤ a⁻¹ * (ENNReal.ofReal (Real.exp 1) * (volume.withDensity w') (TauCeti.dyadicCube 0 0) *
            ENNReal.ofReal (Real.exp (-(lam / (2 ^ Fintype.card ι * Real.exp 1 *
              (muckenhouptOneConst (volume : Measure (ι → ℝ)) w').toReal * M'.toReal))))) := by
          gcongr; exact hdyad lam
      _ ≤ ENNReal.ofReal (Real.exp 1) * (a⁻¹ * (volume.withDensity w') (TauCeti.dyadicCube 0 0)) *
            ENNReal.ofReal (Real.exp (-(lam / (2 ^ Fintype.card ι * Real.exp 1 *
              (muckenhouptOneConst (volume : Measure (ι → ℝ)) w).toReal * M.toReal)))) := by
          rw [← mul_assoc a⁻¹, mul_left_comm a⁻¹]; gcongr
      _ = _ := by rw [← hnu_ball]

/-- **Weighted John–Nirenberg inequality for `BLO(w)` on open cubes (`ι → ℝ`)**: for any
$A_1$ weight `w` on `ι → ℝ`, measurable `f : (ι → ℝ) → ℝ`, open cube `ball c r`, and threshold
`lam : ℝ`, the `w dx`-measure of
`{x ∈ ball c r | ENNReal.ofReal lam < eLowerOsc f (ball c r) volume x / w x}` decays
exponentially at rate `(2^n * e * [w]_{A_1} * ‖f‖_{BLO(w)})⁻¹`. -/
theorem IsMuckenhouptOne.withDensity_lt_eLowerOsc_div_le {w : (ι → ℝ) → ℝ≥0∞}
    (hw : IsMuckenhouptOne (volume : Measure (ι → ℝ)) w) {f : (ι → ℝ) → ℝ}
    (hf : AEMeasurable f volume) (c : ι → ℝ) (r lam : ℝ) :
    (volume.withDensity w)
        {x ∈ ball c r | ENNReal.ofReal lam < eLowerOsc f (ball c r) volume x / w x} ≤
      ENNReal.ofReal (Real.exp 1) * (volume.withDensity w) (ball c r) *
        ENNReal.ofReal (Real.exp (-(lam / (2 ^ Fintype.card ι * Real.exp 1 *
          (muckenhouptOneConst (volume : Measure (ι → ℝ)) w).toReal *
          (weightedBLOSeminorm w f volume).toReal)))) := by
  rcases isEmpty_or_nonempty ι with hE | hNE
  · have hf_const : f = fun _ ↦ f 0 := funext fun x ↦ congrArg f (Subsingleton.elim x 0)
    have hempty : {x ∈ ball c r |
        ENNReal.ofReal lam < eLowerOsc f (ball c r) volume x / w x} = ∅ :=
      Set.eq_empty_of_forall_notMem fun x hx ↦ hx.2.not_ge (by
        rw [hf_const, eLowerOsc_const, ENNReal.zero_div]; exact zero_le)
    rw [hempty, measure_empty]; exact zero_le
  rcases le_or_gt r 0 with hr | hr; · simp [ball_eq_empty.2 hr]
  let e := affineCubeEquiv c hr; have hmap := map_affineCubeEquiv c hr
  have ha0 : ENNReal.ofReal ((2 * r) ^ Fintype.card ι)⁻¹ ≠ 0 :=
    (ENNReal.ofReal_pos.2 (by positivity)).ne'
  have hf' : AEMeasurable (f ∘ e) volume :=
    hf.comp_quasiMeasurePreserving
      ⟨e.measurable.aemeasurable, hmap ▸ Measure.smul_absolutelyContinuous⟩
  obtain ⟨hw', _⟩ := isMuckenhouptOne_comp_affineCubeEquiv c hr hw
  have hpre_ae := preimage_affineCubeEquiv_ball_self_ae c hr
  have hosc_eq : ∀ y, eLowerOsc (f ∘ e) (TauCeti.dyadicCube 0 (0 : ι → ℤ)) volume y =
      eLowerOsc f (ball c r) volume (e y) := fun y ↦ by
    simp only [eLowerOsc_def]; rw [← Measure.restrict_congr_set hpre_ae]; congr 2
    exact essInf_comp_preimage_of_map_eq_smul e ha0 hmap (fun z ↦ (f z : EReal)) (ball c r)
  let c₀ : ι → ℝ := fun _ ↦ 2⁻¹; let r₀ : ℝ := 2⁻¹
  have hae : TauCeti.dyadicCube 0 (0 : ι → ℤ) =ᵐ[volume] ball c₀ r₀ := by
    convert dyadicCube_ae_eq_ball (0 : ℤ) (0 : ι → ℤ) using 2 <;> simp [c₀, r₀, one_div]
  have hosc_dyad : (∫⁻ y in TauCeti.dyadicCube 0 (0 : ι → ℤ),
        eLowerOsc (f ∘ e) (TauCeti.dyadicCube 0 0) volume y ∂volume) /
      (volume.withDensity (w ∘ e)) (TauCeti.dyadicCube 0 0) ≤
        weightedBLOSeminorm (w ∘ e) (f ∘ e) volume := by
    have hosc_b : eLowerOsc (f ∘ e) (TauCeti.dyadicCube 0 (0 : ι → ℤ)) volume =
        eLowerOsc (f ∘ e) (ball c₀ r₀) volume := by
      ext x; simp only [eLowerOsc_def, Measure.restrict_congr_set hae]
    rw [hosc_b, setLIntegral_congr hae,
      measure_congr (hae.filter_mono (withDensity_absolutelyContinuous volume (w ∘ e)).ae_le)]
    exact ball_le_weightedBLOSeminorm (w ∘ e) (f ∘ e) volume c₀ r₀
  exact withDensity_ball_div_gt_le_exp_of_dyadicCube hw c hr
    (eLowerOsc f (ball c r) volume) (eLowerOsc (f ∘ e) (TauCeti.dyadicCube 0 0) volume)
    (weightedBLOSeminorm_comp_affineCubeEquiv_le c hr w f) hosc_eq
    (aemeasurable_eLowerOsc hf.restrict) (aemeasurable_eLowerOsc hf'.restrict)
    (ball_le_weightedBLOSeminorm w f volume c r) hosc_dyad
    (hw'.withDensity_dyadicCube_lt_eLowerOsc_div_le hf' (0, 0)) lam

/-- **Weighted John–Nirenberg inequality for `BMO(w)` on open cubes (`ι → ℝ`)**: for any
$A_1$ weight `w` on `ι → ℝ`, strongly measurable `f : (ι → ℝ) → F`, open cube `ball c r`, and
threshold `lam : ℝ`, the `w dx`-measure of
`{x ∈ ball c r | ENNReal.ofReal lam < ‖f x - ⨍ z in ball c r, f z ∂volume‖ₑ / w x}` decays
exponentially at rate `(2^n * e * [w]_{A_1} * ‖f‖_{BMO(w)})⁻¹`. -/
theorem IsMuckenhouptOne.withDensity_lt_enorm_sub_setAverage_div_le {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {w : (ι → ℝ) → ℝ≥0∞}
    (hw : IsMuckenhouptOne (volume : Measure (ι → ℝ)) w) {f : (ι → ℝ) → F}
    (hf : AEStronglyMeasurable f volume) (c : ι → ℝ) (r lam : ℝ) :
    (volume.withDensity w)
        {x ∈ ball c r | ENNReal.ofReal lam < ‖f x - ⨍ z in ball c r, f z ∂volume‖ₑ / w x} ≤
      ENNReal.ofReal (Real.exp 1) * (volume.withDensity w) (ball c r) *
        ENNReal.ofReal (Real.exp (-(lam / (2 ^ Fintype.card ι * Real.exp 1 *
          (muckenhouptOneConst (volume : Measure (ι → ℝ)) w).toReal *
          (weightedBMOSeminorm w f volume).toReal)))) := by
  rcases isEmpty_or_nonempty ι with hE | hNE
  · rcases le_or_gt r 0 with hr | hr; · simp [ball_eq_empty.2 hr]
    · have hf_const : f = fun _ ↦ f 0 := funext fun x ↦ congrArg f (Subsingleton.elim x 0)
      have havg : ⨍ z in ball c r, f z ∂volume = f 0 := by
        rw [hf_const, setAverage_const (Metric.measure_ball_pos volume c hr).ne'
          measure_ball_lt_top.ne]
      have hempty : {x ∈ ball c r |
          ENNReal.ofReal lam < ‖f x - ⨍ z in ball c r, f z ∂volume‖ₑ / w x} = ∅ :=
        Set.eq_empty_of_forall_notMem fun x hx ↦ hx.2.not_ge (by
          rw [havg, hf_const]; simp only [sub_self, eNorm_zero, ENNReal.zero_div, zero_le])
      rw [hempty, measure_empty]; exact zero_le
  rcases le_or_gt r 0 with hr | hr; · simp [ball_eq_empty.2 hr]
  let e := affineCubeEquiv c hr; have hmap := map_affineCubeEquiv c hr
  have ha0 : ENNReal.ofReal ((2 * r) ^ Fintype.card ι)⁻¹ ≠ 0 :=
    (ENNReal.ofReal_pos.2 (by positivity)).ne'
  have hf' : AEStronglyMeasurable (f ∘ e) volume :=
    hf.comp_quasiMeasurePreserving
      ⟨e.measurable.aemeasurable, hmap ▸ Measure.smul_absolutelyContinuous⟩
  obtain ⟨hw', _⟩ := isMuckenhouptOne_comp_affineCubeEquiv c hr hw
  have hpre_ae := preimage_affineCubeEquiv_ball_self_ae c hr
  have havg_eq : ⨍ z in TauCeti.dyadicCube 0 (0 : ι → ℤ), (f ∘ e) z ∂volume =
      ⨍ z in ball c r, f z ∂volume := by
    rw [← setAverage_congr hpre_ae]
    exact TauCeti.setAverage_comp_preimage_of_map_eq_smul hmap ha0 ENNReal.ofReal_ne_top f _
  have hosc_eq : ∀ y, ‖(f ∘ e) y - ⨍ z in TauCeti.dyadicCube 0 (0 : ι → ℤ), (f ∘ e) z ∂volume‖ₑ =
      ‖f (e y) - ⨍ z in ball c r, f z ∂volume‖ₑ := fun y ↦ by
    dsimp only [Function.comp_apply]; exact congrArg (‖f (e y) - ·‖ₑ) havg_eq
  have hae := dyadicCube_ae_eq_ball (0 : ℤ) (0 : ι → ℤ)
  have hosc_dyad : (∫⁻ y in TauCeti.dyadicCube 0 (0 : ι → ℤ),
        ‖(f ∘ e) y - ⨍ z in TauCeti.dyadicCube 0 (0 : ι → ℤ), (f ∘ e) z ∂volume‖ₑ ∂volume) /
      (volume.withDensity (w ∘ e)) (TauCeti.dyadicCube 0 0) ≤
        weightedBMOSeminorm (w ∘ e) (f ∘ e) volume := by
    rw [setAverage_congr hae, setLIntegral_congr hae,
      measure_congr (hae.filter_mono (withDensity_absolutelyContinuous volume (w ∘ e)).ae_le)]
    exact ball_le_weightedBMOSeminorm (w ∘ e) (f ∘ e) volume _ _
  exact withDensity_ball_div_gt_le_exp_of_dyadicCube hw c hr
    (fun x ↦ ‖f x - ⨍ z in ball c r, f z ∂volume‖ₑ)
    (fun y ↦ ‖(f ∘ e) y - ⨍ z in TauCeti.dyadicCube 0 (0 : ι → ℤ), (f ∘ e) z ∂volume‖ₑ)
    (weightedBMOSeminorm_comp_affineCubeEquiv_le c hr w f) hosc_eq
    (hf.restrict.sub aestronglyMeasurable_const).eNorm
    (hf'.restrict.sub aestronglyMeasurable_const).eNorm
    (ball_le_weightedBMOSeminorm w f volume c r) hosc_dyad
    (hw'.withDensity_dyadicCube_lt_enorm_sub_setAverage_div_le hf' (0, 0)) lam

end AffinePullbackAndCubeJN

end MeasureTheory

end
