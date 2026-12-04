module

public import PaperLib.Analysis.HarmonicAnalysis.WeightedOscillation.BallScaling
public import PaperLib.Analysis.HarmonicAnalysis.WeightedOscillation.SubsetComparison
public import TauCeti.MeasureTheory.Measure.Haar.EuclideanSpace

import Mathlib.MeasureTheory.Integral.MeanInequalities
import TauCeti.Data.EReal.Operations
import TauCeti.MeasureTheory.Integral.Average

/-!
# Ball-versus-Cube Equivalence for Weighted $\mathrm{BMO}_p(w)$ and $\mathrm{BLO}_p(w)$

Transfers weighted $\mathrm{BMO}_p(w)$, weighted $\mathrm{BLO}_p(w)$, unweighted $\mathrm{BMO}$,
unweighted metric $\mathrm{BLO}$, and $A_1$ weights between Euclidean `EuclideanSpace ℝ ι` (balls)
and sup-norm `ι → ℝ` (cubes) via `WithLp.ofLp` and `WithLp.toLp 2`, establishing mutual norm
comparability with explicit dimension constants `√nⁿ`.
-/

public section

open Filter MeasureTheory Metric Module Set
open scoped ENNReal NNReal Topology

namespace MeasureTheory

section BallVsCube

variable {ι F : Type*} [Fintype ι]

private lemma div_eq_div_mul_div_enn {a b c : ℝ≥0∞} (hb0 : b ≠ 0) (hbtop : b ≠ ∞) :
    a / c = (b / c) * (a / b) := by
  rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul,
    mul_assoc _ b, ← mul_assoc b, ENNReal.mul_inv_cancel hb0 hbtop, one_mul]

private lemma map_symm_toLp_volume :
    (volume : Measure (EuclideanSpace ℝ ι)).map (MeasurableEquiv.toLp 2 (ι → ℝ)).symm = volume :=
  (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp ι).map_eq

private lemma essInf_comp_preimage_of_map {X Y β : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} (e : X ≃ᵐ Y) (he : μ.map e = ν)
    [CompleteLinearOrder β] [TopologicalSpace β] [FirstCountableTopology β] [OrderTopology β]
    (g : Y → β) (S : Set Y) :
    essInf (g ∘ e) (μ.restrict (e ⁻¹' S)) = essInf g (ν.restrict S) := by
  have hmap : (μ.restrict (e ⁻¹' S)).map e = ν.restrict S := by
    rw [← e.measurableEmbedding.restrict_map, he]
  refine le_antisymm (le_essInf_of_ae_le _ ?_) (le_essInf_of_ae_le _ ?_)
  · have h1 : ∀ᵐ x ∂μ.restrict (e ⁻¹' S), essInf (g ∘ e) (μ.restrict (e ⁻¹' S)) ≤ g (e x) :=
      ae_essInf_le
    rwa [← e.measurableEmbedding.ae_map_iff (p := fun y ↦ essInf (g ∘ e) _ ≤ g y), hmap] at h1
  · change ∀ᵐ x ∂μ.restrict (e ⁻¹' S), essInf g (ν.restrict S) ≤ g (e x)
    rw [← e.measurableEmbedding.ae_map_iff (p := fun y ↦ essInf g (ν.restrict S) ≤ g y), hmap]
    exact ae_essInf_le

private lemma setLIntegral_comp_ofLp_eq (g : (ι → ℝ) → ℝ≥0∞) (S : Set (ι → ℝ)) :
    ∫⁻ x in (WithLp.ofLp : EuclideanSpace ℝ ι → _) ⁻¹' S, g (WithLp.ofLp x) ∂volume =
      ∫⁻ y in S, g y ∂volume := by
  have h := TauCeti.setLIntegral_comp_preimage_of_map_eq_smul
    (e := (MeasurableEquiv.toLp 2 (ι → ℝ)).symm) (a := 1)
    (by simpa using (map_symm_toLp_volume (ι := ι))) g S
  simpa only [MeasurableEquiv.coe_toLp_symm, one_mul] using h

private lemma withDensity_comp_ofLp_eq (w : (ι → ℝ) → ℝ≥0∞) {S : Set (ι → ℝ)}
    (hS : MeasurableSet S) :
    ((volume : Measure (EuclideanSpace ℝ ι)).withDensity (w ∘ WithLp.ofLp))
        (WithLp.ofLp ⁻¹' S) = (volume.withDensity w) S := by
  rw [withDensity_apply _ (hS.preimage (PiLp.continuous_ofLp 2 _).measurable),
    withDensity_apply _ hS]
  exact setLIntegral_comp_ofLp_eq w S

private lemma essInf_comp_ofLp_eq {β : Type*} [CompleteLinearOrder β] [TopologicalSpace β]
    [FirstCountableTopology β] [OrderTopology β] (g : (ι → ℝ) → β) (S : Set (ι → ℝ)) :
    essInf (g ∘ WithLp.ofLp)
        ((volume : Measure (EuclideanSpace ℝ ι)).restrict (WithLp.ofLp ⁻¹' S)) =
      essInf g (volume.restrict S) := by
  simpa only [MeasurableEquiv.coe_toLp_symm] using
    essInf_comp_preimage_of_map (MeasurableEquiv.toLp 2 (ι → ℝ)).symm map_symm_toLp_volume g S

private lemma setAverage_comp_ofLp_eq [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : (ι → ℝ) → F) (S : Set (ι → ℝ)) :
    ⨍ x in (WithLp.ofLp : EuclideanSpace ℝ ι → _) ⁻¹' S, f (WithLp.ofLp x) ∂volume =
      ⨍ y in S, f y ∂volume := by
  have h := TauCeti.setAverage_comp_preimage_of_map_eq_smul
    (e := (MeasurableEquiv.toLp 2 (ι → ℝ)).symm) (a := 1)
    (by simpa using (map_symm_toLp_volume (ι := ι))) one_ne_zero ENNReal.one_ne_top f S
  simpa only [MeasurableEquiv.coe_toLp_symm] using h

private lemma setLAverage_comp_ofLp_eq (w : (ι → ℝ) → ℝ≥0∞) (S : Set (ι → ℝ)) :
    ⨍⁻ x in (WithLp.ofLp : EuclideanSpace ℝ ι → _) ⁻¹' S, (w ∘ WithLp.ofLp) x ∂volume =
      ⨍⁻ y in S, w y ∂volume := by
  have h := TauCeti.setLAverage_comp_preimage_of_map_eq_smul
    (e := (MeasurableEquiv.toLp 2 (ι → ℝ)).symm) (a := 1)
    (by simpa using (map_symm_toLp_volume (ι := ι))) one_ne_zero ENNReal.one_ne_top w S
  simpa only [Function.comp_def, MeasurableEquiv.coe_toLp_symm] using h

private lemma locallyIntegrable_comp_ofLp_iff [NormedAddCommGroup F]
    {f : (ι → ℝ) → F} :
    LocallyIntegrable (f ∘ WithLp.ofLp) (volume : Measure (EuclideanSpace ℝ ι)) ↔
      LocallyIntegrable f volume := by
  have hcoe : (⇑(PiLp.homeomorph 2 (fun _ : ι ↦ ℝ)) : EuclideanSpace ℝ ι → ι → ℝ) =
      WithLp.ofLp := rfl
  simpa only [hcoe, (PiLp.volume_preserving_ofLp ι).map_eq] using
    (locallyIntegrable_map_homeomorph (PiLp.homeomorph 2 (fun _ : ι ↦ ℝ))
      (f := f) (μ := (volume : Measure (EuclideanSpace ℝ ι)))).symm

private lemma setLIntegral_sub_setAverage_comp_ofLp_div_eq [NormedAddCommGroup F] [NormedSpace ℝ F]
    (w : (ι → ℝ) → ℝ≥0∞) (f : (ι → ℝ) → F) (p : ℝ) (b : ι → ℝ) (r : ℝ) :
    ((∫⁻ x in (WithLp.ofLp : EuclideanSpace ℝ ι → _) ⁻¹' ball b r,
          ‖(f ∘ WithLp.ofLp) x - ⨍ z in (WithLp.ofLp : EuclideanSpace ℝ ι → _) ⁻¹' ball b r,
              (f ∘ WithLp.ofLp) z ∂volume‖ₑ ^ p * (w ∘ WithLp.ofLp) x ^ (1 - p) ∂volume) /
        ((volume : Measure (EuclideanSpace ℝ ι)).withDensity (w ∘ WithLp.ofLp))
          (WithLp.ofLp ⁻¹' ball b r)) ^ (1 / p) =
      ((∫⁻ y in ball b r, ‖f y - ⨍ z in ball b r, f z ∂volume‖ₑ ^ p * w y ^ (1 - p) ∂volume) /
        (volume.withDensity w) (ball b r)) ^ (1 / p) := by
  rw [withDensity_comp_ofLp_eq w measurableSet_ball]; dsimp only [Function.comp_def]
  rw [setAverage_comp_ofLp_eq f (ball b r)]; congr 2
  exact setLIntegral_comp_ofLp_eq
    (fun y ↦ ‖f y - ⨍ z in ball b r, f z ∂volume‖ₑ ^ p * w y ^ (1 - p)) (ball b r)

private lemma setLIntegral_eLowerOsc_comp_ofLp_div_eq (w : (ι → ℝ) → ℝ≥0∞) (f : (ι → ℝ) → ℝ)
    (p : ℝ) (b : ι → ℝ) (r : ℝ) :
    ((∫⁻ x in (WithLp.ofLp : EuclideanSpace ℝ ι → _) ⁻¹' ball b r,
          eLowerOsc (f ∘ WithLp.ofLp) ((WithLp.ofLp : EuclideanSpace ℝ ι → _) ⁻¹' ball b r)
              volume x ^ p * (w ∘ WithLp.ofLp) x ^ (1 - p) ∂volume) /
        ((volume : Measure (EuclideanSpace ℝ ι)).withDensity (w ∘ WithLp.ofLp))
          (WithLp.ofLp ⁻¹' ball b r)) ^ (1 / p) =
      ((∫⁻ y in ball b r, eLowerOsc f (ball b r) volume y ^ p * w y ^ (1 - p) ∂volume) /
        (volume.withDensity w) (ball b r)) ^ (1 / p) := by
  rw [withDensity_comp_ofLp_eq w measurableSet_ball]; dsimp only [Function.comp_def]; congr 2
  have hosc : ∀ x, eLowerOsc (fun z ↦ f (WithLp.ofLp z))
        ((WithLp.ofLp : EuclideanSpace ℝ ι → _) ⁻¹' ball b r) volume x =
      eLowerOsc f (ball b r) volume (WithLp.ofLp x) := fun x ↦ by
    simp only [eLowerOsc_def]; congr 2; exact essInf_comp_ofLp_eq (fun y ↦ (f y : EReal)) _
  simp_rw [hosc]
  exact setLIntegral_comp_ofLp_eq
    (fun y ↦ eLowerOsc f (ball b r) volume y ^ p * w y ^ (1 - p)) (ball b r)

private lemma muckenhouptOneConst_const_one_le :
    muckenhouptOneConst (volume : Measure (ι → ℝ)) (fun _ ↦ 1) ≤ 1 :=
  (muckenhouptOneConst_le_iff (.of_forall fun _ ↦ ⟨one_pos, ENNReal.one_lt_top⟩)).2
    (by simpa [ENNReal.coe_one] using isMuckenhouptOneWith_one_const (volume : Measure (ι → ℝ)) 1)

private lemma one_le_sqrt_card_pow :
    (1 : ℝ) ≤ √(Fintype.card ι) ^ Fintype.card ι := by
  rcases Nat.eq_zero_or_pos (Fintype.card ι) with h0 | hpos
  · simp [h0]
  · exact one_le_pow₀ (Real.one_le_sqrt.mpr (by exact_mod_cast hpos))

variable [Nonempty ι]

private lemma volume_preimage_ofLp_ball_le (c : EuclideanSpace ℝ ι) (r : ℝ) :
    (volume : Measure (EuclideanSpace ℝ ι)) (WithLp.ofLp ⁻¹' ball (WithLp.ofLp c) r) ≤
      ENNReal.ofReal (√(Fintype.card ι) ^ Fintype.card ι) *
        (volume : Measure (EuclideanSpace ℝ ι)) (ball c r) :=
  (measure_mono (Set.preimage_mono ball_subset_closedBall)).trans
    (EuclideanSpace.measure_preimage_ofLp_closedBall_le (volume : Measure _) c r)

private lemma volume_ball_sqrt_mul_le_preimage (c : ι → ℝ) {r : ℝ} :
    (volume : Measure (EuclideanSpace ℝ ι)) (ball (WithLp.toLp 2 c) (√(Fintype.card ι) * r)) ≤
      ENNReal.ofReal (√(Fintype.card ι) ^ Fintype.card ι) *
        (volume : Measure (EuclideanSpace ℝ ι)) (WithLp.ofLp ⁻¹' ball c r) := by
  have hs0 : 0 < √(Fintype.card ι : ℝ) := Real.sqrt_pos.2 (Nat.cast_pos.2 Fintype.card_pos)
  rw [Measure.addHaar_ball_mul_of_pos volume (WithLp.toLp 2 c) hs0 r,
    ← Measure.addHaar_ball_center volume (WithLp.toLp 2 c), finrank_euclideanSpace]
  gcongr; exact PiLp.ball_subset_preimage_ofLp_ball (WithLp.toLp 2 c) r

private lemma isMuckenhouptOne_comp_of_ball_bound {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} (e : X ≃ᵐ Y)
    (he : MeasurePreserving e μ ν) {w : Y → ℝ≥0∞} (hw : IsMuckenhouptOne ν w)
    {K : ℝ≥0∞} (hK : K < ∞)
    (hball : ∀ c : X, ∀ {r : ℝ}, 0 < r → ∃ (c' : Y) (r' : ℝ),
      ν (ball c' r') ≠ 0 ∧ ν (ball c' r') ≠ ∞ ∧
        ball c r ⊆ e ⁻¹' ball c' r' ∧ ν (ball c' r') ≤ K * μ (ball c r)) :
    IsMuckenhouptOne μ (w ∘ e) ∧ muckenhouptOneConst μ (w ∘ e) ≤ K * muckenhouptOneConst ν w := by
  have hwm := hw.1.comp_quasiMeasurePreserving he.quasiMeasurePreserving
  have hwp := he.quasiMeasurePreserving.ae hw.2.1
  have hmax : ∀ᵐ x ∂μ,
      TauCeti.uncenteredMaximalFunction μ (w ∘ e) x ≤ (K * muckenhouptOneConst ν w) * w (e x) := by
    filter_upwards [he.quasiMeasurePreserving.ae
      (ae_uncenteredMaximalFunction_le_muckenhouptOneConst_mul hw.2.1)] with x hx
    refine TauCeti.uncenteredMaximalFunction_le fun c r hxc ↦ ?_
    obtain ⟨c', r', hν0, hνt, hsub, hvol⟩ := hball c (pos_of_mem_ball hxc)
    have hlint : ∫⁻ y in e ⁻¹' ball c' r', w (e y) ∂μ = ∫⁻ u in ball c' r', w u ∂ν := by
      simpa only [one_mul] using TauCeti.setLIntegral_comp_preimage_of_map_eq_smul
        (e := e) (a := 1) (by simpa using he.map_eq) w (ball c' r')
    calc ⨍⁻ y in ball c r, ‖(w ∘ e) y‖ₑ ∂μ
      _ = (∫⁻ y in ball c r, w (e y) ∂μ) / μ (ball c r) := by simp [setLAverage_eq]
      _ ≤ (∫⁻ y in e ⁻¹' ball c' r', w (e y) ∂μ) / μ (ball c r) :=
          ENNReal.div_le_div_right (lintegral_mono_set hsub) _
      _ = (ν (ball c' r') / μ (ball c r)) * ⨍⁻ u in ball c' r', w u ∂ν := by
          rw [hlint, setLAverage_eq]; exact div_eq_div_mul_div_enn hν0 hνt
      _ ≤ K * TauCeti.uncenteredMaximalFunction ν w (e x) := by
          refine mul_le_mul (ENNReal.div_le_of_le_mul hvol) ?_ zero_le zero_le
          simpa only [eNorm_eq_self] using
            TauCeti.setLAverage_le_uncenteredMaximalFunction ν w (hsub hxc)
      _ ≤ (K * muckenhouptOneConst ν w) * w (e x) := by rw [mul_assoc]; exact mul_le_mul_right hx _
  have hle := (muckenhouptOneConst_le_iff hwp).2 hmax
  exact ⟨(muckenhouptOneConst_lt_top_iff hwm hwp).1 (hle.trans_lt
    (ENNReal.mul_lt_top hK (isMuckenhouptOne_iff_muckenhouptOneConst_lt_top.mp hw).2.2)), hle⟩

/-- Pulling an $A_1$ weight back along `WithLp.ofLp : EuclideanSpace ℝ ι → (ι → ℝ)` preserves
$A_1$ with `[w ∘ WithLp.ofLp]_{A_1} ≤ √nⁿ * [w]_{A_1}`. -/
theorem IsMuckenhouptOne.comp_ofLp {w : (ι → ℝ) → ℝ≥0∞}
    (hw : IsMuckenhouptOne (volume : Measure (ι → ℝ)) w) :
    IsMuckenhouptOne (volume : Measure (EuclideanSpace ℝ ι)) (w ∘ WithLp.ofLp) ∧
      muckenhouptOneConst (volume : Measure (EuclideanSpace ℝ ι)) (w ∘ WithLp.ofLp) ≤
        ENNReal.ofReal (√(Fintype.card ι) ^ Fintype.card ι) *
          muckenhouptOneConst (volume : Measure (ι → ℝ)) w :=
  isMuckenhouptOne_comp_of_ball_bound (MeasurableEquiv.toLp 2 (ι → ℝ)).symm
    (PiLp.volume_preserving_ofLp ι) hw ENNReal.ofReal_lt_top fun c {r} hr ↦
      ⟨WithLp.ofLp c, r, (measure_ball_pos _ (WithLp.ofLp c) hr).ne', measure_ball_lt_top.ne,
        PiLp.ball_subset_preimage_ofLp_ball c r, by
          have h1 := ((PiLp.volume_preserving_ofLp ι).measure_preimage
            (measurableSet_ball (x := WithLp.ofLp c) (ε := r)).nullMeasurableSet).symm
          exact h1 ▸ volume_preimage_ofLp_ball_le c r⟩

/-- Pushing an $A_1$ weight forward along `WithLp.toLp 2 : (ι → ℝ) → EuclideanSpace ℝ ι` preserves
$A_1$ with `[w ∘ WithLp.toLp 2]_{A_1} ≤ √nⁿ * [w]_{A_1}`. -/
theorem IsMuckenhouptOne.comp_toLp {w : EuclideanSpace ℝ ι → ℝ≥0∞}
    (hw : IsMuckenhouptOne (volume : Measure (EuclideanSpace ℝ ι)) w) :
    IsMuckenhouptOne (volume : Measure (ι → ℝ)) (w ∘ WithLp.toLp 2) ∧
      muckenhouptOneConst (volume : Measure (ι → ℝ)) (w ∘ WithLp.toLp 2) ≤
        ENNReal.ofReal (√(Fintype.card ι) ^ Fintype.card ι) *
          muckenhouptOneConst (volume : Measure (EuclideanSpace ℝ ι)) w :=
  have hs0 : 0 < √(Fintype.card ι : ℝ) := Real.sqrt_pos.2 (Nat.cast_pos.2 Fintype.card_pos)
  isMuckenhouptOne_comp_of_ball_bound (MeasurableEquiv.toLp 2 (ι → ℝ))
    (PiLp.volume_preserving_toLp ι) hw ENNReal.ofReal_lt_top fun c {r} hr ↦
      ⟨WithLp.toLp 2 c, √(Fintype.card ι) * r,
        (measure_ball_pos _ (WithLp.toLp 2 c) (mul_pos hs0 hr)).ne', measure_ball_lt_top.ne,
        fun _ hu ↦ PiLp.preimage_ofLp_ball_subset_ball (WithLp.toLp 2 c) r (by simpa using hu),
        by have h1 := volume_ball_sqrt_mul_le_preimage c (r := r)
           rwa [(PiLp.volume_preserving_ofLp ι).measure_preimage
             (measurableSet_ball (x := c) (ε := r)).nullMeasurableSet] at h1⟩

private lemma rpow_setLIntegral_sub_setAverage_div_le_of_subset
    {X F : Type*} [MeasurableSpace X] {μ : Measure X} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {w : X → ℝ≥0∞} (hw : AEMeasurable w μ)
    (hw_pos : ∀ᵐ x ∂μ, 0 < w x ∧ w x < ∞) {f : X → F} (hf : AEStronglyMeasurable f μ)
    {p : ℝ} (hp : 1 ≤ p) {S T : Set X} (hST : S ⊆ T) (hS : MeasurableSet S)
    (hT : MeasurableSet T) (hμS : 0 < μ S) (hμT : μ T < ∞)
    (hνS : 0 < (μ.withDensity w) S) (hνT : (μ.withDensity w) T < ∞)
    {C_w C_vol A : ℝ≥0∞} (hCw : (μ.withDensity w) T ≤ C_w * (μ.withDensity w) S)
    (hCvol : μ T / μ S ≤ C_vol) (hAw : ⨍⁻ y in T, w y ∂μ ≤ A * essInf w (μ.restrict T)) :
    ((∫⁻ x in S, ‖f x - ⨍ z in S, f z ∂μ‖ₑ ^ p * w x ^ (1 - p) ∂μ) /
        (μ.withDensity w) S) ^ (1 / p) ≤
      (C_w ^ (1 / p) + C_vol * A) *
        ((∫⁻ x in T, ‖f x - ⨍ z in T, f z ∂μ‖ₑ ^ p * w x ^ (1 - p) ∂μ) /
          (μ.withDensity w) T) ^ (1 / p) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  let σ : X → ℝ≥0∞ := fun x ↦ w x ^ (1 - p); let ν := μ.withDensity w
  let ρ := (μ.restrict S).withDensity σ; have hνm : ν S ≤ ν T := measure_mono hST
  have hmTp : 0 < essInf w (μ.restrict T) := by
    have h0 : 0 < ⨍⁻ y in T, w y ∂μ := by
      rw [setLAverage_eq, ← withDensity_apply _ hT]
      exact ENNReal.div_pos (hνS.trans_le hνm).ne' hμT.ne
    by_contra hc; rw [not_lt, nonpos_iff_eq_zero] at hc; rw [hc, mul_zero] at hAw
    exact h0.not_ge hAw
  have hmSp : 0 < essInf w (μ.restrict S) := hmTp.trans_le (essInf_antitone_measure
    (Measure.absolutelyContinuous_of_le (Measure.restrict_mono hST le_rfl)))
  have hmSt : essInf w (μ.restrict S) < ∞ := by
    have hm : essInf w (μ.restrict S) * μ S ≤ ν S := by
      rw [withDensity_apply _ hS, ← setLIntegral_const]; exact lintegral_mono_ae ae_essInf_le
    exact ((ENNReal.le_div_iff_mul_le (.inl hμS.ne')
      (.inl (lt_of_le_of_lt (measure_mono hST) hμT).ne)).mpr hm).trans_lt
      (ENNReal.div_lt_top (hνm.trans_lt hνT).ne hμS.ne')
  let fS := ⨍ z in S, f z ∂μ; let fT := ⨍ z in T, f z ∂μ
  let Δ := ‖fS - fT‖ₑ; let MT := ((∫⁻ x in T, ‖f x - fT‖ₑ ^ p * σ x ∂μ) / ν T) ^ (1 / p)
  have hΔ : Δ ≤ C_vol * A * essInf w (μ.restrict T) * MT := by
    have h2 : ⨍⁻ x in T, ‖f x - fT‖ₑ ∂μ ≤ A * essInf w (μ.restrict T) * MT := by
      rw [setLAverage_eq, div_eq_div_mul_div_enn (hνS.trans_le hνm).ne' hνT.ne]
      rw [setLAverage_eq, ← withDensity_apply _ hT] at hAw
      exact mul_le_mul hAw (setLIntegral_div_le_rpow_setLIntegral_rpow_mul_weight_div hw hT
        (hνS.trans_le hνm) hνT (hf.sub aestronglyMeasurable_const).eNorm.restrict hp)
        zero_le zero_le
    exact ((TauCeti.enorm_setAverage_sub_le_of_subset hST hμS.ne' hμT.ne hf.restrict fT).trans
      (mul_le_mul hCvol h2 zero_le zero_le)).trans_eq (by ring)
  have hdual : ∀ {g : X → ℝ≥0∞}, AEMeasurable g (μ.restrict S) →
      ∫⁻ x in S, g x ^ p * σ x ∂μ = ∫⁻ x, g x ^ p ∂ρ := fun {g} hg ↦ by
    rw [lintegral_withDensity_eq_lintegral_mul₀ (hw.restrict.pow_const _) (hg.pow_const p)]
    exact lintegral_congr fun _ ↦ mul_comm _ _
  let g₁ : X → ℝ≥0∞ := fun x ↦ ‖f x - fT‖ₑ; let g₂ : X → ℝ≥0∞ := fun _ ↦ Δ
  have hg₁ : AEMeasurable g₁ (μ.restrict S) := (hf.sub aestronglyMeasurable_const).eNorm.restrict
  have hmink : (∫⁻ x in S, ‖f x - fS‖ₑ ^ p * σ x ∂μ) ^ (1 / p) ≤
      (∫⁻ x in S, g₁ x ^ p * σ x ∂μ) ^ (1 / p) + Δ * (μ.withDensity σ S) ^ (1 / p) := by
    have hpt : ∀ x, ‖f x - fS‖ₑ ^ p * σ x ≤ (g₁ + g₂) x ^ p * σ x := fun x ↦ by
      gcongr; dsimp [g₁, g₂, Δ]
      exact ((eNorm_add_le (f x - fT) (fT - fS)).trans_eq' (by rw [sub_add_sub_cancel])).trans_eq
        (by rw [eNorm_sub_rev fT fS])
    calc (∫⁻ x in S, ‖f x - fS‖ₑ ^ p * σ x ∂μ) ^ (1 / p)
      _ ≤ (∫⁻ x, (g₁ + g₂) x ^ p ∂ρ) ^ (1 / p) := by
          rw [← hdual (hg₁.add aemeasurable_const)]
          exact ENNReal.rpow_le_rpow (lintegral_mono hpt) (by positivity)
      _ ≤ (∫⁻ x, g₁ x ^ p ∂ρ) ^ (1 / p) + (∫⁻ x, g₂ x ^ p ∂ρ) ^ (1 / p) :=
          ENNReal.lintegral_Lp_add_le
            (hg₁.mono_ac (withDensity_absolutelyContinuous _ _)) aemeasurable_const hp
      _ = (∫⁻ x in S, g₁ x ^ p * σ x ∂μ) ^ (1 / p) + Δ * (μ.withDensity σ S) ^ (1 / p) := by
          rw [← hdual hg₁]; congr 1; dsimp only [g₂]
          rw [lintegral_const, ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
            mul_one_div_cancel hp0.ne', ENNReal.rpow_one, withDensity_apply _ hS,
            withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have ht1 : (∫⁻ x in S, g₁ x ^ p * σ x ∂μ) ^ (1 / p) / ν S ^ (1 / p) ≤ C_w ^ (1 / p) * MT := by
    have hST1 : (∫⁻ x in S, g₁ x ^ p * σ x ∂μ) ^ (1 / p) / ν S ^ (1 / p) ≤
        ((∫⁻ x in T, g₁ x ^ p * σ x ∂μ) / ν S) ^ (1 / p) := by
      rw [← ENNReal.div_rpow_of_nonneg _ _ (by positivity)]
      exact ENNReal.rpow_le_rpow (ENNReal.div_le_div_right (lintegral_mono_set hST) _)
        (by positivity)
    refine hST1.trans ?_
    rw [div_eq_div_mul_div_enn (hνS.trans_le hνm).ne' hνT.ne (a := ∫⁻ x in T, g₁ x ^ p * σ x ∂μ)
      (b := ν T), ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
    exact mul_le_mul_left (ENNReal.rpow_le_rpow (ENNReal.div_le_of_le_mul hCw) (by positivity)) MT
  have ht2 : (Δ * (μ.withDensity σ S) ^ (1 / p)) / ν S ^ (1 / p) ≤ C_vol * A * MT := by
    have hmST : essInf w (μ.restrict T) ≤ essInf w (μ.restrict S) := essInf_antitone_measure
      (Measure.absolutelyContinuous_of_le (Measure.restrict_mono hST le_rfl))
    rw [mul_div_assoc, ← ENNReal.div_rpow_of_nonneg _ _ (by positivity)]
    calc Δ * ((μ.withDensity σ S) / ν S) ^ (1 / p)
      _ ≤ (C_vol * A * essInf w (μ.restrict T) * MT) * (essInf w (μ.restrict S))⁻¹ :=
          mul_le_mul hΔ (rpow_withDensity_rpow_one_sub_div_le_inv_essInf_of_set hw hw_pos hp hS
            hνS (hνm.trans_lt hνT)) zero_le zero_le
      _ ≤ (C_vol * A * essInf w (μ.restrict S) * MT) * (essInf w (μ.restrict S))⁻¹ := by gcongr
      _ = C_vol * A * MT * (essInf w (μ.restrict S) * (essInf w (μ.restrict S))⁻¹) := by ring
      _ = C_vol * A * MT := by rw [ENNReal.mul_inv_cancel hmSp.ne' hmSt.ne, mul_one]
  calc ((∫⁻ x in S, ‖f x - fS‖ₑ ^ p * σ x ∂μ) / ν S) ^ (1 / p)
    _ = ((∫⁻ x in S, ‖f x - fS‖ₑ ^ p * σ x ∂μ) ^ (1 / p)) / ν S ^ (1 / p) :=
        ENNReal.div_rpow_of_nonneg _ _ (by positivity)
    _ ≤ ((∫⁻ x in S, g₁ x ^ p * σ x ∂μ) ^ (1 / p) + Δ * (μ.withDensity σ S) ^ (1 / p)) /
          ν S ^ (1 / p) := ENNReal.div_le_div_right hmink _
    _ ≤ (C_w ^ (1 / p) + C_vol * A) * MT := by
        rw [ENNReal.add_div]; exact (add_le_add ht1 ht2).trans_eq (by ring)

private lemma rpow_setLIntegral_eLowerOsc_div_le_of_subset
    {X : Type*} [MeasurableSpace X] {μ : Measure X} {w : X → ℝ≥0∞} {f : X → ℝ}
    {p : ℝ} (hp : 0 < p) {S T : Set X} (hST : S ⊆ T) (hνS : 0 < (μ.withDensity w) S)
    (hνT : (μ.withDensity w) T < ∞) {C_w : ℝ≥0∞}
    (hCw : (μ.withDensity w) T ≤ C_w * (μ.withDensity w) S) :
    ((∫⁻ x in S, eLowerOsc f S μ x ^ p * w x ^ (1 - p) ∂μ) / (μ.withDensity w) S) ^ (1 / p) ≤
      C_w ^ (1 / p) *
        ((∫⁻ x in T, eLowerOsc f T μ x ^ p * w x ^ (1 - p) ∂μ) /
          (μ.withDensity w) T) ^ (1 / p) := by
  have hint_le : ∫⁻ x in S, eLowerOsc f S μ x ^ p * w x ^ (1 - p) ∂μ ≤
      ∫⁻ x in T, eLowerOsc f T μ x ^ p * w x ^ (1 - p) ∂μ :=
    (lintegral_mono fun x ↦ mul_le_mul_left
      (ENNReal.rpow_le_rpow (eLowerOsc_mono_set f hST μ x) hp.le) _).trans (lintegral_mono_set hST)
  have hdiv : (∫⁻ x in S, eLowerOsc f S μ x ^ p * w x ^ (1 - p) ∂μ) / (μ.withDensity w) S ≤
      C_w * ((∫⁻ x in T, eLowerOsc f T μ x ^ p * w x ^ (1 - p) ∂μ) / (μ.withDensity w) T) :=
    ((ENNReal.div_le_div_right hint_le _).trans_eq (div_eq_div_mul_div_enn
      (hνS.trans_le (measure_mono hST)).ne' hνT.ne)).trans
      (mul_le_mul_left (ENNReal.div_le_of_le_mul hCw) _)
  exact (ENNReal.rpow_le_rpow hdiv (by positivity)).trans_eq
    (ENNReal.mul_rpow_of_nonneg _ _ (by positivity))

private lemma withDensity_le_of_volume_le_of_a1 {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {w : X → ℝ≥0∞} {S T : Set X} (hST : S ⊆ T) (hS : MeasurableSet S) (hT : MeasurableSet T)
    (hμT : μ T ≠ ∞) {K A : ℝ≥0∞} (hvol : μ T ≤ K * μ S)
    (hAw : ⨍⁻ y in T, w y ∂μ ≤ A * essInf w (μ.restrict T)) :
    (μ.withDensity w) T ≤ (K * A) * (μ.withDensity w) S := by
  have hm : essInf w (μ.restrict T) ≤ essInf w (μ.restrict S) := essInf_antitone_measure
    (Measure.absolutelyContinuous_of_le (Measure.restrict_mono hST le_rfl))
  have hmul : essInf w (μ.restrict S) * μ S ≤ (μ.withDensity w) S := by
    rw [withDensity_apply _ hS, ← setLIntegral_const]; exact lintegral_mono_ae ae_essInf_le
  calc (μ.withDensity w) T = μ T * ⨍⁻ y in T, w y ∂μ := by
        rw [withDensity_apply _ hT, measure_mul_setLAverage _ hμT]
    _ ≤ (K * μ S) * (A * essInf w (μ.restrict T)) := mul_le_mul hvol hAw zero_le zero_le
    _ = (K * A) * (essInf w (μ.restrict T) * μ S) := by ring
    _ ≤ (K * A) * (μ.withDensity w) S := by gcongr; exact (mul_le_mul_left hm _).trans hmul

private lemma rpow_add_le_two_mul_of_one_le {X : ℝ≥0∞} (hX : 1 ≤ X) {p : ℝ} (hp : 1 ≤ p) :
    X ^ (1 / p) + X ≤ 2 * X :=
  (add_le_add (by simpa only [ENNReal.rpow_one] using
    ENNReal.rpow_le_rpow_of_exponent_le hX (div_le_self zero_le_one hp)) le_rfl).trans_eq
    (two_mul X).symm

private lemma comp_ofLp_ball_bounds {w : (ι → ℝ) → ℝ≥0∞}
    (hw : IsMuckenhouptOne (volume : Measure (ι → ℝ)) w) (c : EuclideanSpace ℝ ι)
    {r : ℝ} (hr : 0 < r) :
    (volume : Measure (EuclideanSpace ℝ ι)) (WithLp.ofLp ⁻¹' ball (WithLp.ofLp c) r) ≤
        ENNReal.ofReal (√(Fintype.card ι) ^ Fintype.card ι) * volume (ball c r) ∧
      (volume : Measure (EuclideanSpace ℝ ι)) (WithLp.ofLp ⁻¹' ball (WithLp.ofLp c) r) < ∞ ∧
      0 < (volume.withDensity (w ∘ (WithLp.ofLp : EuclideanSpace ℝ ι → _))) (ball c r) ∧
      (volume.withDensity (w ∘ (WithLp.ofLp : EuclideanSpace ℝ ι → _)))
          (WithLp.ofLp ⁻¹' ball (WithLp.ofLp c) r) < ∞ ∧
      ⨍⁻ y in (WithLp.ofLp : EuclideanSpace ℝ ι → _) ⁻¹' ball (WithLp.ofLp c) r,
          (w ∘ (WithLp.ofLp : EuclideanSpace ℝ ι → _)) y ∂(volume : Measure (EuclideanSpace ℝ ι)) ≤
        muckenhouptOneConst volume w *
          essInf (w ∘ (WithLp.ofLp : EuclideanSpace ℝ ι → _))
            ((volume : Measure (EuclideanSpace ℝ ι)).restrict
              (WithLp.ofLp ⁻¹' ball (WithLp.ofLp c) r)) ∧
      (volume.withDensity (w ∘ (WithLp.ofLp : EuclideanSpace ℝ ι → _)))
          (WithLp.ofLp ⁻¹' ball (WithLp.ofLp c) r) ≤
        (ENNReal.ofReal (√(Fintype.card ι) ^ Fintype.card ι) * muckenhouptOneConst volume w) *
          (volume.withDensity (w ∘ (WithLp.ofLp : EuclideanSpace ℝ ι → _))) (ball c r) := by
  have hTm : MeasurableSet
      (WithLp.ofLp ⁻¹' ball (WithLp.ofLp c) r : Set (EuclideanSpace ℝ ι)) :=
    measurableSet_ball.preimage (PiLp.continuous_ofLp 2 _).measurable
  have hvol := volume_preimage_ofLp_ball_le c r
  have hμTt : (volume : Measure (EuclideanSpace ℝ ι))
      (WithLp.ofLp ⁻¹' ball (WithLp.ofLp c) r) < ∞ := by
    rw [(PiLp.volume_preserving_ofLp ι).measure_preimage
      (measurableSet_ball (x := WithLp.ofLp c) (ε := r)).nullMeasurableSet]
    exact measure_ball_lt_top
  have hAw : ⨍⁻ y in (WithLp.ofLp : EuclideanSpace ℝ ι → _) ⁻¹' ball (WithLp.ofLp c) r,
        (w ∘ WithLp.ofLp) y ∂(volume : Measure (EuclideanSpace ℝ ι)) ≤
      muckenhouptOneConst volume w *
        essInf (w ∘ WithLp.ofLp) ((volume : Measure (EuclideanSpace ℝ ι)).restrict
          (WithLp.ofLp ⁻¹' ball (WithLp.ofLp c) r)) := by
    rw [setLAverage_comp_ofLp_eq, essInf_comp_ofLp_eq]
    exact hw.setLAverage_le_muckenhouptOneConst_mul_essInf (WithLp.ofLp c) r
  exact ⟨hvol, hμTt, (hw.comp_ofLp.1.isMuckenhouptWeight one_lt_two).withDensity_ball_pos
      (measure_ball_pos _ c hr),
    by rw [withDensity_comp_ofLp_eq w measurableSet_ball]
       exact (hw.isMuckenhouptWeight one_lt_two).withDensity_ball_lt_top one_lt_two hr
         (measure_ball_lt_top (x := WithLp.ofLp c)),
    hAw, withDensity_le_of_volume_le_of_a1 (PiLp.ball_subset_preimage_ofLp_ball c r)
      measurableSet_ball hTm hμTt.ne hvol hAw⟩

private lemma le_comp_ofLp_ball_bounds {w : (ι → ℝ) → ℝ≥0∞}
    (hν : ∀ (c : ι → ℝ) {r : ℝ}, 0 < r → 0 < (volume.withDensity w) (ball c r))
    (hνE : ∀ (c' : EuclideanSpace ℝ ι) {r : ℝ}, 0 < r →
      (volume.withDensity (w ∘ WithLp.ofLp)) (ball c' r) < ∞)
    {A_E : ℝ≥0∞} (hAw : ∀ (c' : EuclideanSpace ℝ ι) {r : ℝ}, 0 < r →
      ⨍⁻ y in ball c' r, (w ∘ WithLp.ofLp) y ∂volume ≤
        A_E * essInf (w ∘ WithLp.ofLp) (volume.restrict (ball c' r)))
    (c : ι → ℝ) {r : ℝ} (hr : 0 < r) :
    let c' : EuclideanSpace ℝ ι := WithLp.toLp 2 c
    let S : Set (EuclideanSpace ℝ ι) := WithLp.ofLp ⁻¹' ball c r
    let T : Set (EuclideanSpace ℝ ι) := ball c' (√(Fintype.card ι) * r)
    (volume : Measure (EuclideanSpace ℝ ι)) T ≤
        ENNReal.ofReal (√(Fintype.card ι) ^ Fintype.card ι) * volume S ∧
      0 < (volume : Measure (EuclideanSpace ℝ ι)) S ∧
      0 < (volume.withDensity (w ∘ WithLp.ofLp)) S ∧
      (volume.withDensity (w ∘ WithLp.ofLp)) T < ∞ ∧
      ⨍⁻ y in T, (w ∘ WithLp.ofLp) y ∂volume ≤
        A_E * essInf (w ∘ WithLp.ofLp) (volume.restrict T) ∧
      (volume.withDensity (w ∘ WithLp.ofLp)) T ≤
        (ENNReal.ofReal (√(Fintype.card ι) ^ Fintype.card ι) * A_E) *
          (volume.withDensity (w ∘ WithLp.ofLp)) S := by
  have hs_pos : 0 < √(Fintype.card ι : ℝ) := Real.sqrt_pos.2 (Nat.cast_pos.2 Fintype.card_pos)
  have hS_meas : MeasurableSet (WithLp.ofLp ⁻¹' ball c r : Set (EuclideanSpace ℝ ι)) :=
    measurableSet_ball.preimage (PiLp.continuous_ofLp 2 _).measurable
  have hvol := volume_ball_sqrt_mul_le_preimage c (r := r)
  have hAwT := hAw (WithLp.toLp 2 c) (mul_pos hs_pos hr)
  exact ⟨hvol,
    by rw [(PiLp.volume_preserving_ofLp ι).measure_preimage measurableSet_ball.nullMeasurableSet]
       exact measure_ball_pos _ c hr,
    by rw [withDensity_comp_ofLp_eq w measurableSet_ball]; exact hν c hr,
    hνE (WithLp.toLp 2 c) (mul_pos hs_pos hr), hAwT,
    withDensity_le_of_volume_le_of_a1 (PiLp.preimage_ofLp_ball_subset_ball (WithLp.toLp 2 c) r)
      hS_meas measurableSet_ball measure_ball_lt_top.ne hvol hAwT⟩

/-- **Ball-to-cube weighted $\mathrm{BMO}_p$ comparison** (`1 ≤ p`, `w ∈ A_1`). -/
theorem IsMuckenhouptOne.weightedBMOpSeminorm_comp_ofLp_le [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] {w : (ι → ℝ) → ℝ≥0∞}
    (hw : IsMuckenhouptOne (volume : Measure (ι → ℝ)) w) {f : (ι → ℝ) → F}
    (hf : AEStronglyMeasurable f volume) {p : ℝ} (hp : 1 ≤ p) :
    weightedBMOpSeminorm p (w ∘ WithLp.ofLp) (f ∘ WithLp.ofLp)
        (volume : Measure (EuclideanSpace ℝ ι)) ≤
      2 * ENNReal.ofReal (√(Fintype.card ι) ^ Fintype.card ι) * muckenhouptOneConst volume w *
        weightedBMOpSeminorm p w f volume := by
  let K := ENNReal.ofReal (√(Fintype.card ι) ^ Fintype.card ι)
  let A := muckenhouptOneConst (volume : Measure (ι → ℝ)) w
  have hwE := hw.comp_ofLp.1
  have hfE := hf.comp_quasiMeasurePreserving (PiLp.volume_preserving_ofLp ι).quasiMeasurePreserving
  refine weightedBMOpSeminorm_le fun c r ↦ ?_
  rcases le_or_gt r 0 with hr | hr; · simp [ball_eq_empty.2 hr, zero_lt_one.trans_le hp]
  obtain ⟨hvol, hμT_top, hνS, hνT, hAw, hCw⟩ := comp_ofLp_ball_bounds hw c hr
  have hsub := rpow_setLIntegral_sub_setAverage_div_le_of_subset hwE.1 hwE.2.1 hfE hp
    (PiLp.ball_subset_preimage_ofLp_ball c r) measurableSet_ball
    (measurableSet_ball.preimage (PiLp.continuous_ofLp 2 _).measurable)
    (measure_ball_pos _ c hr) hμT_top hνS hνT hCw (ENNReal.div_le_of_le_mul hvol) hAw
  rw [setLIntegral_sub_setAverage_comp_ofLp_div_eq w f p (WithLp.ofLp c) r] at hsub
  have hKA1 := one_le_mul_of_one_le_of_one_le
    (ENNReal.one_le_ofReal.mpr (one_le_sqrt_card_pow (ι := ι)))
    hw.one_le_muckenhouptOneConst_volume
  calc _ ≤ ((K * A) ^ (1 / p) + K * A) * _ := hsub
    _ ≤ (2 * (K * A)) * weightedBMOpSeminorm p w f volume :=
        mul_le_mul (rpow_add_le_two_mul_of_one_le hKA1 hp)
          (ball_le_weightedBMOpSeminorm p w f volume (WithLp.ofLp c) r) zero_le zero_le
    _ = 2 * K * A * weightedBMOpSeminorm p w f volume := by ring

private lemma weightedBMOpSeminorm_le_comp_ofLp_of_bound [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] {w : (ι → ℝ) → ℝ≥0∞} (hw : AEMeasurable w volume)
    (hw_pos : ∀ᵐ x ∂(volume : Measure (ι → ℝ)), 0 < w x ∧ w x < ∞)
    (hν : ∀ (c : ι → ℝ) {r : ℝ}, 0 < r → 0 < (volume.withDensity w) (ball c r))
    (hνE : ∀ (c' : EuclideanSpace ℝ ι) {r : ℝ}, 0 < r →
      (volume.withDensity (w ∘ WithLp.ofLp)) (ball c' r) < ∞)
    {A_E : ℝ≥0∞} (hAw : ∀ (c' : EuclideanSpace ℝ ι) {r : ℝ}, 0 < r →
      ⨍⁻ y in ball c' r, (w ∘ WithLp.ofLp) y ∂volume ≤
        A_E * essInf (w ∘ WithLp.ofLp) (volume.restrict (ball c' r)))
    {f : (ι → ℝ) → F} (hf : AEStronglyMeasurable f volume) {p : ℝ} (hp : 1 ≤ p) :
    weightedBMOpSeminorm p w f volume ≤
      ((ENNReal.ofReal (√(Fintype.card ι) ^ Fintype.card ι) * A_E) ^ (1 / p) +
        ENNReal.ofReal (√(Fintype.card ι) ^ Fintype.card ι) * A_E) *
        weightedBMOpSeminorm p (w ∘ WithLp.ofLp) (f ∘ WithLp.ofLp)
          (volume : Measure (EuclideanSpace ℝ ι)) := by
  have hmp := PiLp.volume_preserving_ofLp ι
  refine weightedBMOpSeminorm_le fun c r ↦ ?_
  rcases le_or_gt r 0 with hr | hr; · simp [ball_eq_empty.2 hr, zero_lt_one.trans_le hp]
  obtain ⟨hvol, hμS_pos, hνS, hνT, hAwT, hCw⟩ := le_comp_ofLp_ball_bounds hν hνE hAw c hr
  have hsub := rpow_setLIntegral_sub_setAverage_div_le_of_subset
    (hw.comp_quasiMeasurePreserving hmp.quasiMeasurePreserving)
    (hmp.quasiMeasurePreserving.ae hw_pos)
    (hf.comp_quasiMeasurePreserving hmp.quasiMeasurePreserving) hp
    (PiLp.preimage_ofLp_ball_subset_ball (WithLp.toLp 2 c) r)
    (measurableSet_ball.preimage (PiLp.continuous_ofLp 2 _).measurable) measurableSet_ball
    hμS_pos measure_ball_lt_top hνS hνT hCw (ENNReal.div_le_of_le_mul hvol) hAwT
  rw [setLIntegral_sub_setAverage_comp_ofLp_div_eq w f p c r] at hsub
  have hball := ball_le_weightedBMOpSeminorm p (w ∘ WithLp.ofLp) (f ∘ WithLp.ofLp)
    (volume : Measure (EuclideanSpace ℝ ι)) (WithLp.toLp 2 c) (√(Fintype.card ι) * r)
  exact hsub.trans (by gcongr)

/-- **Cube-to-ball weighted $\mathrm{BMO}_p$ comparison** (`1 ≤ p`, `w ∈ A_1`). -/
theorem IsMuckenhouptOne.weightedBMOpSeminorm_le_comp_ofLp [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] {w : (ι → ℝ) → ℝ≥0∞}
    (hw : IsMuckenhouptOne (volume : Measure (ι → ℝ)) w) {f : (ι → ℝ) → F}
    (hf : AEStronglyMeasurable f volume) {p : ℝ} (hp : 1 ≤ p) :
    weightedBMOpSeminorm p w f volume ≤
      2 * ENNReal.ofReal (√(Fintype.card ι) ^ Fintype.card ι) ^ 2 *
        muckenhouptOneConst volume w *
        weightedBMOpSeminorm p (w ∘ WithLp.ofLp) (f ∘ WithLp.ofLp)
          (volume : Measure (EuclideanSpace ℝ ι)) := by
  let K := ENNReal.ofReal (√(Fintype.card ι) ^ Fintype.card ι)
  let A := muckenhouptOneConst (volume : Measure (ι → ℝ)) w
  obtain ⟨hwE, hwE_const⟩ := hw.comp_ofLp
  have hmain := weightedBMOpSeminorm_le_comp_ofLp_of_bound hw.1 hw.2.1
    (fun c {r} hr ↦ (hw.isMuckenhouptWeight one_lt_two).withDensity_ball_pos
      (measure_ball_pos _ c hr))
    (fun c' {r} hr ↦ (hwE.isMuckenhouptWeight one_lt_two).withDensity_ball_lt_top one_lt_two hr
      measure_ball_lt_top)
    (fun c' {r} _ ↦ (hwE.setLAverage_le_muckenhouptOneConst_mul_essInf_addHaar c' r).trans
      (mul_le_mul_left hwE_const _)) hf hp
  have hK1 : 1 ≤ K := ENNReal.one_le_ofReal.mpr (one_le_sqrt_card_pow (ι := ι))
  have h2 := rpow_add_le_two_mul_of_one_le (one_le_mul_of_one_le_of_one_le hK1
    (one_le_mul_of_one_le_of_one_le hK1 hw.one_le_muckenhouptOneConst_volume)) hp
  refine hmain.trans ((mul_le_mul_left h2 _).trans_eq (by dsimp [K]; ring))

theorem IsMuckenhouptOne.weightedBMOSeminorm_comp_ofLp_le [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {w : (ι → ℝ) → ℝ≥0∞} (hw : IsMuckenhouptOne (volume : Measure (ι → ℝ)) w)
    {f : (ι → ℝ) → F} (hf : AEStronglyMeasurable f volume) :
    weightedBMOSeminorm (w ∘ WithLp.ofLp) (f ∘ WithLp.ofLp)
        (volume : Measure (EuclideanSpace ℝ ι)) ≤
      2 * ENNReal.ofReal (√(Fintype.card ι) ^ Fintype.card ι) * muckenhouptOneConst volume w *
        weightedBMOSeminorm w f volume := by
  simpa only [weightedBMOSeminorm_def] using hw.weightedBMOpSeminorm_comp_ofLp_le hf le_rfl

theorem IsMuckenhouptOne.weightedBMOSeminorm_le_comp_ofLp [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {w : (ι → ℝ) → ℝ≥0∞} (hw : IsMuckenhouptOne (volume : Measure (ι → ℝ)) w)
    {f : (ι → ℝ) → F} (hf : AEStronglyMeasurable f volume) :
    weightedBMOSeminorm w f volume ≤
      2 * ENNReal.ofReal (√(Fintype.card ι) ^ Fintype.card ι) ^ 2 *
        muckenhouptOneConst volume w *
        weightedBMOSeminorm (w ∘ WithLp.ofLp) (f ∘ WithLp.ofLp)
          (volume : Measure (EuclideanSpace ℝ ι)) := by
  simpa only [weightedBMOSeminorm_def] using hw.weightedBMOpSeminorm_le_comp_ofLp hf le_rfl

theorem IsMuckenhouptOne.memWeightedBMOp_comp_ofLp_iff [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {w : (ι → ℝ) → ℝ≥0∞} (hw : IsMuckenhouptOne (volume : Measure (ι → ℝ)) w)
    {f : (ι → ℝ) → F} {p : ℝ} (hp : 1 ≤ p) :
    MemWeightedBMOp p (w ∘ WithLp.ofLp) (f ∘ WithLp.ofLp)
        (volume : Measure (EuclideanSpace ℝ ι)) ↔ MemWeightedBMOp p w f volume := by
  have hA_top := (isMuckenhouptOne_iff_muckenhouptOneConst_lt_top.mp hw).2.2
  simp only [memWeightedBMOp_iff]
  refine ⟨fun ⟨hloc, hsem⟩ ↦ ?_, fun ⟨hloc, hsem⟩ ↦ ?_⟩
  · have hloc' := locallyIntegrable_comp_ofLp_iff.mp hloc
    exact ⟨hloc', (hw.weightedBMOpSeminorm_le_comp_ofLp hloc'.aestronglyMeasurable hp).trans_lt
      (ENNReal.mul_lt_top (ENNReal.mul_lt_top (ENNReal.mul_lt_top (by simp)
        (ENNReal.pow_lt_top ENNReal.ofReal_lt_top)) hA_top) hsem)⟩
  · exact ⟨locallyIntegrable_comp_ofLp_iff.mpr hloc,
      (hw.weightedBMOpSeminorm_comp_ofLp_le hloc.aestronglyMeasurable hp).trans_lt
        (ENNReal.mul_lt_top (ENNReal.mul_lt_top (ENNReal.mul_lt_top (by simp)
          ENNReal.ofReal_lt_top) hA_top) hsem)⟩

theorem IsMuckenhouptOne.memWeightedBMO_comp_ofLp_iff [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {w : (ι → ℝ) → ℝ≥0∞} (hw : IsMuckenhouptOne (volume : Measure (ι → ℝ)) w)
    {f : (ι → ℝ) → F} :
    MemWeightedBMO (w ∘ WithLp.ofLp) (f ∘ WithLp.ofLp) (volume : Measure (EuclideanSpace ℝ ι)) ↔
      MemWeightedBMO w f volume := by
  simpa only [memWeightedBMO_def] using hw.memWeightedBMOp_comp_ofLp_iff le_rfl

/-- **Ball-to-cube weighted $\mathrm{BLO}_p$ comparison** (`1 ≤ p`, `w ∈ A_1`). -/
theorem IsMuckenhouptOne.weightedBLOpSeminorm_comp_ofLp_le {w : (ι → ℝ) → ℝ≥0∞}
    (hw : IsMuckenhouptOne (volume : Measure (ι → ℝ)) w) (f : (ι → ℝ) → ℝ) {p : ℝ}
    (hp : 1 ≤ p) :
    weightedBLOpSeminorm p (w ∘ WithLp.ofLp) (f ∘ WithLp.ofLp)
        (volume : Measure (EuclideanSpace ℝ ι)) ≤
      (ENNReal.ofReal (√(Fintype.card ι) ^ Fintype.card ι) * muckenhouptOneConst volume w) ^
          (1 / p) *
        weightedBLOpSeminorm p w f volume := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  refine weightedBLOpSeminorm_le fun c r ↦ ?_
  rcases le_or_gt r 0 with hr | hr; · simp [ball_eq_empty.2 hr, hp_pos]
  obtain ⟨_, _, hνS, hνT, _, hCw⟩ := comp_ofLp_ball_bounds hw c hr
  have hsub := rpow_setLIntegral_eLowerOsc_div_le_of_subset (f := f ∘ WithLp.ofLp)
    hp_pos (PiLp.ball_subset_preimage_ofLp_ball c r) hνS hνT hCw
  rw [setLIntegral_eLowerOsc_comp_ofLp_div_eq w f p (WithLp.ofLp c) r] at hsub
  have hball := ball_le_weightedBLOpSeminorm p w f volume (WithLp.ofLp c) r
  exact hsub.trans (by gcongr)

private lemma weightedBLOpSeminorm_le_comp_ofLp_of_bound {w : (ι → ℝ) → ℝ≥0∞}
    (hν : ∀ (c : ι → ℝ) {r : ℝ}, 0 < r → 0 < (volume.withDensity w) (ball c r))
    (hνE : ∀ (c' : EuclideanSpace ℝ ι) {r : ℝ}, 0 < r →
      (volume.withDensity (w ∘ WithLp.ofLp)) (ball c' r) < ∞)
    {A_E : ℝ≥0∞} (hAw : ∀ (c' : EuclideanSpace ℝ ι) {r : ℝ}, 0 < r →
      ⨍⁻ y in ball c' r, (w ∘ WithLp.ofLp) y ∂volume ≤
        A_E * essInf (w ∘ WithLp.ofLp) (volume.restrict (ball c' r)))
    (f : (ι → ℝ) → ℝ) {p : ℝ} (hp : 1 ≤ p) :
    weightedBLOpSeminorm p w f volume ≤
      (ENNReal.ofReal (√(Fintype.card ι) ^ Fintype.card ι) * A_E) ^ (1 / p) *
        weightedBLOpSeminorm p (w ∘ WithLp.ofLp) (f ∘ WithLp.ofLp)
          (volume : Measure (EuclideanSpace ℝ ι)) := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  refine weightedBLOpSeminorm_le fun c r ↦ ?_
  rcases le_or_gt r 0 with hr | hr; · simp [ball_eq_empty.2 hr, hp_pos]
  obtain ⟨_, _, hνS, hνT, _, hCw⟩ := le_comp_ofLp_ball_bounds hν hνE hAw c hr
  have hsub := rpow_setLIntegral_eLowerOsc_div_le_of_subset (f := f ∘ WithLp.ofLp)
    hp_pos (PiLp.preimage_ofLp_ball_subset_ball (WithLp.toLp 2 c) r) hνS hνT hCw
  rw [setLIntegral_eLowerOsc_comp_ofLp_div_eq w f p c r] at hsub
  have hball := ball_le_weightedBLOpSeminorm p (w ∘ WithLp.ofLp) (f ∘ WithLp.ofLp)
    (volume : Measure (EuclideanSpace ℝ ι)) (WithLp.toLp 2 c) (√(Fintype.card ι) * r)
  exact hsub.trans (by gcongr)

/-- **Cube-to-ball weighted $\mathrm{BLO}_p$ comparison** (`1 ≤ p`, `w ∈ A_1`). -/
theorem IsMuckenhouptOne.weightedBLOpSeminorm_le_comp_ofLp {w : (ι → ℝ) → ℝ≥0∞}
    (hw : IsMuckenhouptOne (volume : Measure (ι → ℝ)) w) (f : (ι → ℝ) → ℝ) {p : ℝ}
    (hp : 1 ≤ p) :
    weightedBLOpSeminorm p w f volume ≤
      (ENNReal.ofReal (√(Fintype.card ι) ^ Fintype.card ι) ^ 2 * muckenhouptOneConst volume w) ^
          (1 / p) *
        weightedBLOpSeminorm p (w ∘ WithLp.ofLp) (f ∘ WithLp.ofLp)
          (volume : Measure (EuclideanSpace ℝ ι)) := by
  obtain ⟨hwE, hwE_const⟩ := hw.comp_ofLp
  have hmain := weightedBLOpSeminorm_le_comp_ofLp_of_bound
    (fun c {r} hr ↦ (hw.isMuckenhouptWeight one_lt_two).withDensity_ball_pos
      (measure_ball_pos _ c hr))
    (fun c' {r} hr ↦ (hwE.isMuckenhouptWeight one_lt_two).withDensity_ball_lt_top one_lt_two hr
      measure_ball_lt_top)
    (fun c' {r} _ ↦ (hwE.setLAverage_le_muckenhouptOneConst_mul_essInf_addHaar c' r).trans
      (mul_le_mul_left hwE_const _)) f hp
  rwa [← mul_assoc, ← sq] at hmain

theorem IsMuckenhouptOne.weightedBLOSeminorm_comp_ofLp_le {w : (ι → ℝ) → ℝ≥0∞}
    (hw : IsMuckenhouptOne (volume : Measure (ι → ℝ)) w) (f : (ι → ℝ) → ℝ) :
    weightedBLOSeminorm (w ∘ WithLp.ofLp) (f ∘ WithLp.ofLp)
        (volume : Measure (EuclideanSpace ℝ ι)) ≤
      ENNReal.ofReal (√(Fintype.card ι) ^ Fintype.card ι) * muckenhouptOneConst volume w *
        weightedBLOSeminorm w f volume := by
  simpa using hw.weightedBLOpSeminorm_comp_ofLp_le f le_rfl

theorem IsMuckenhouptOne.weightedBLOSeminorm_le_comp_ofLp {w : (ι → ℝ) → ℝ≥0∞}
    (hw : IsMuckenhouptOne (volume : Measure (ι → ℝ)) w) (f : (ι → ℝ) → ℝ) :
    weightedBLOSeminorm w f volume ≤
      ENNReal.ofReal (√(Fintype.card ι) ^ Fintype.card ι) ^ 2 * muckenhouptOneConst volume w *
        weightedBLOSeminorm (w ∘ WithLp.ofLp) (f ∘ WithLp.ofLp)
          (volume : Measure (EuclideanSpace ℝ ι)) := by
  simpa using hw.weightedBLOpSeminorm_le_comp_ofLp f le_rfl

theorem IsMuckenhouptOne.memWeightedBLOp_comp_ofLp_iff {w : (ι → ℝ) → ℝ≥0∞}
    (hw : IsMuckenhouptOne (volume : Measure (ι → ℝ)) w) {f : (ι → ℝ) → ℝ} {p : ℝ}
    (hp : 1 ≤ p) :
    MemWeightedBLOp p (w ∘ WithLp.ofLp) (f ∘ WithLp.ofLp)
        (volume : Measure (EuclideanSpace ℝ ι)) ↔ MemWeightedBLOp p w f volume := by
  have hA_top := (isMuckenhouptOne_iff_muckenhouptOneConst_lt_top.mp hw).2.2
  have hKA_top : (ENNReal.ofReal (√(Fintype.card ι) ^ Fintype.card ι) *
      muckenhouptOneConst (volume : Measure (ι → ℝ)) w) ^ (1 / p) < ∞ :=
    ENNReal.rpow_lt_top_of_nonneg (by positivity)
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hA_top).ne
  have hK2A_top : (ENNReal.ofReal (√(Fintype.card ι) ^ Fintype.card ι) ^ 2 *
      muckenhouptOneConst (volume : Measure (ι → ℝ)) w) ^ (1 / p) < ∞ :=
    ENNReal.rpow_lt_top_of_nonneg (by positivity)
      (ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top) hA_top).ne
  simp only [memWeightedBLOp_iff]
  refine ⟨fun ⟨hloc, hsem⟩ ↦ ⟨locallyIntegrable_comp_ofLp_iff.mp hloc,
      (hw.weightedBLOpSeminorm_le_comp_ofLp f hp).trans_lt (ENNReal.mul_lt_top hK2A_top hsem)⟩,
    fun ⟨hloc, hsem⟩ ↦ ⟨locallyIntegrable_comp_ofLp_iff.mpr hloc,
      (hw.weightedBLOpSeminorm_comp_ofLp_le f hp).trans_lt (ENNReal.mul_lt_top hKA_top hsem)⟩⟩

theorem IsMuckenhouptOne.memWeightedBLO_comp_ofLp_iff {w : (ι → ℝ) → ℝ≥0∞}
    (hw : IsMuckenhouptOne (volume : Measure (ι → ℝ)) w) {f : (ι → ℝ) → ℝ} :
    MemWeightedBLO (w ∘ WithLp.ofLp) (f ∘ WithLp.ofLp) (volume : Measure (EuclideanSpace ℝ ι)) ↔
      MemWeightedBLO w f volume := by
  simpa only [memWeightedBLO_def] using hw.memWeightedBLOp_comp_ofLp_iff le_rfl

private lemma setLAverage_one_le_essInf_one {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    {μ : Measure X} {c : X} {r : ℝ} (hB0 : 0 < μ (ball c r)) (hBtop : μ (ball c r) < ∞) :
    ⨍⁻ _ in ball c r, (1 : ℝ≥0∞) ∂μ ≤ 1 * essInf (fun _ ↦ 1) (μ.restrict (ball c r)) := by
  have h0 : μ.restrict (ball c r) ≠ 0 := by simpa [Measure.restrict_eq_zero] using hB0.ne'
  rw [essInf_const _ h0, one_mul, setLAverage_eq, setLIntegral_one,
    ENNReal.div_self hB0.ne' hBtop.ne]

/-- Unweighted ball-to-cube `BLO` comparison (`metricBLOSeminorm`). -/
theorem metricBLOSeminorm_comp_ofLp_le (f : (ι → ℝ) → ℝ) :
    metricBLOSeminorm (f ∘ WithLp.ofLp) (volume : Measure (EuclideanSpace ℝ ι)) ≤
      ENNReal.ofReal (√(Fintype.card ι) ^ Fintype.card ι) * metricBLOSeminorm f volume := by
  have h := (isMuckenhouptOne_const (volume : Measure (ι → ℝ)) one_pos
    ENNReal.one_lt_top).weightedBLOSeminorm_comp_ofLp_le f
  have h1 : (fun _ : ι → ℝ ↦ (1 : ℝ≥0∞)) ∘ (WithLp.ofLp : EuclideanSpace ℝ ι → _) = fun _ ↦ 1 := rfl
  rw [h1, weightedBLOSeminorm_const_one, weightedBLOSeminorm_const_one] at h
  exact h.trans (by
    calc ENNReal.ofReal (√(Fintype.card ι) ^ Fintype.card ι) *
          muckenhouptOneConst volume (fun _ ↦ 1) * metricBLOSeminorm f volume
      _ ≤ ENNReal.ofReal (√(Fintype.card ι) ^ Fintype.card ι) * 1 *
            metricBLOSeminorm f volume := by
          have := muckenhouptOneConst_const_one_le (ι := ι); gcongr
      _ = _ := by rw [mul_one])

/-- Unweighted cube-to-ball `BLO` comparison (`metricBLOSeminorm`). -/
theorem metricBLOSeminorm_le_comp_ofLp (f : (ι → ℝ) → ℝ) :
    metricBLOSeminorm f volume ≤ ENNReal.ofReal (√(Fintype.card ι) ^ Fintype.card ι) *
      metricBLOSeminorm (f ∘ WithLp.ofLp) (volume : Measure (EuclideanSpace ℝ ι)) := by
  have hw1 : (volume : Measure (ι → ℝ)).withDensity (fun _ ↦ 1) = volume := by
    rw [show (fun _ : ι → ℝ ↦ (1 : ℝ≥0∞)) = 1 from rfl, withDensity_one]
  have hw1E : (volume : Measure (EuclideanSpace ℝ ι)).withDensity (fun _ ↦ 1) = volume := by
    rw [show (fun _ : EuclideanSpace ℝ ι ↦ (1 : ℝ≥0∞)) = 1 from rfl, withDensity_one]
  have h1 : (fun _ : ι → ℝ ↦ (1 : ℝ≥0∞)) ∘ (WithLp.ofLp : EuclideanSpace ℝ ι → _) = fun _ ↦ 1 := rfl
  have h := weightedBLOpSeminorm_le_comp_ofLp_of_bound (w := fun _ : ι → ℝ ↦ 1)
    (fun c {r} hr ↦ by rw [hw1]; exact measure_ball_pos _ c hr)
    (fun c' {r} _ ↦ by rw [h1, hw1E]; exact measure_ball_lt_top)
    (fun c' {r} hr ↦ by
      rw [h1]; exact setLAverage_one_le_essInf_one (measure_ball_pos _ c' hr) measure_ball_lt_top)
    f le_rfl
  rw [h1] at h
  simpa only [div_one, ENNReal.rpow_one, mul_one, ← weightedBLOSeminorm_def,
    weightedBLOSeminorm_const_one] using h

theorem memMetricBLO_comp_ofLp_iff (f : (ι → ℝ) → ℝ) :
    MemMetricBLO (f ∘ WithLp.ofLp) (volume : Measure (EuclideanSpace ℝ ι)) ↔
      MemMetricBLO f volume := by
  simp only [memMetricBLO_iff]
  exact ⟨fun ⟨hloc, hsem⟩ ↦ ⟨locallyIntegrable_comp_ofLp_iff.mp hloc,
      (metricBLOSeminorm_le_comp_ofLp f).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hsem)⟩,
    fun ⟨hloc, hsem⟩ ↦ ⟨locallyIntegrable_comp_ofLp_iff.mpr hloc,
      (metricBLOSeminorm_comp_ofLp_le f).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hsem)⟩⟩

/-- Unweighted ball-to-cube `BMO` comparison (`TauCeti.bmoSeminorm`). -/
theorem bmoSeminorm_comp_ofLp_le [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {f : (ι → ℝ) → F} (hf : AEStronglyMeasurable f volume) :
    TauCeti.bmoSeminorm (f ∘ WithLp.ofLp) (volume : Measure (EuclideanSpace ℝ ι)) ≤
      2 * ENNReal.ofReal (√(Fintype.card ι) ^ Fintype.card ι) * TauCeti.bmoSeminorm f volume := by
  have h := (isMuckenhouptOne_const (volume : Measure (ι → ℝ)) one_pos
    ENNReal.one_lt_top).weightedBMOSeminorm_comp_ofLp_le hf
  have h1 : (fun _ : ι → ℝ ↦ (1 : ℝ≥0∞)) ∘ (WithLp.ofLp : EuclideanSpace ℝ ι → _) = fun _ ↦ 1 := rfl
  rw [h1, weightedBMOSeminorm_const_one, weightedBMOSeminorm_const_one] at h
  exact h.trans (by
    calc 2 * ENNReal.ofReal (√(Fintype.card ι) ^ Fintype.card ι) *
          muckenhouptOneConst volume (fun _ ↦ 1) * TauCeti.bmoSeminorm f volume
      _ ≤ 2 * ENNReal.ofReal (√(Fintype.card ι) ^ Fintype.card ι) * 1 *
          TauCeti.bmoSeminorm f volume := by
          have := muckenhouptOneConst_const_one_le (ι := ι); gcongr
      _ = _ := by rw [mul_one])

/-- Unweighted cube-to-ball `BMO` comparison (`TauCeti.bmoSeminorm`). -/
theorem bmoSeminorm_le_comp_ofLp [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {f : (ι → ℝ) → F} (hf : AEStronglyMeasurable f volume) :
    TauCeti.bmoSeminorm f volume ≤ 2 * ENNReal.ofReal (√(Fintype.card ι) ^ Fintype.card ι) *
      TauCeti.bmoSeminorm (f ∘ WithLp.ofLp) (volume : Measure (EuclideanSpace ℝ ι)) := by
  have hw1 : (volume : Measure (ι → ℝ)).withDensity (fun _ ↦ 1) = volume := by
    rw [show (fun _ : ι → ℝ ↦ (1 : ℝ≥0∞)) = 1 from rfl, withDensity_one]
  have hw1E : (volume : Measure (EuclideanSpace ℝ ι)).withDensity (fun _ ↦ 1) = volume := by
    rw [show (fun _ : EuclideanSpace ℝ ι ↦ (1 : ℝ≥0∞)) = 1 from rfl, withDensity_one]
  have h1 : (fun _ : ι → ℝ ↦ (1 : ℝ≥0∞)) ∘ (WithLp.ofLp : EuclideanSpace ℝ ι → _) = fun _ ↦ 1 := rfl
  have h := weightedBMOpSeminorm_le_comp_ofLp_of_bound (w := fun _ : ι → ℝ ↦ 1)
    aemeasurable_const (.of_forall fun _ ↦ ⟨one_pos, ENNReal.one_lt_top⟩)
    (fun c {r} hr ↦ by rw [hw1]; exact measure_ball_pos _ c hr)
    (fun c' {r} _ ↦ by rw [h1, hw1E]; exact measure_ball_lt_top)
    (fun c' {r} hr ↦ by
      rw [h1]; exact setLAverage_one_le_essInf_one (measure_ball_pos _ c' hr) measure_ball_lt_top)
    hf le_rfl
  rw [h1] at h
  simpa only [div_one, ENNReal.rpow_one, mul_one, ← two_mul, ← weightedBMOSeminorm_def,
    weightedBMOSeminorm_const_one] using h

theorem memBMO_comp_ofLp_iff [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (f : (ι → ℝ) → F) :
    TauCeti.MemBMO (f ∘ WithLp.ofLp) (volume : Measure (EuclideanSpace ℝ ι)) ↔
      TauCeti.MemBMO f volume := by
  simp only [TauCeti.memBMO_iff]; refine ⟨fun ⟨hloc, hsem⟩ ↦ ?_, fun ⟨hloc, hsem⟩ ↦ ?_⟩
  · have hloc' := locallyIntegrable_comp_ofLp_iff.mp hloc
    exact ⟨hloc', (bmoSeminorm_le_comp_ofLp hloc'.aestronglyMeasurable).trans_lt
      (ENNReal.mul_lt_top (ENNReal.mul_lt_top (by simp) ENNReal.ofReal_lt_top) hsem)⟩
  · exact ⟨locallyIntegrable_comp_ofLp_iff.mpr hloc,
      (bmoSeminorm_comp_ofLp_le hloc.aestronglyMeasurable).trans_lt
        (ENNReal.mul_lt_top (ENNReal.mul_lt_top (by simp) ENNReal.ofReal_lt_top) hsem)⟩

theorem IsMuckenhouptOne.memWeightedBMOp_comp_toLp_iff [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {w : EuclideanSpace ℝ ι → ℝ≥0∞}
    (hw : IsMuckenhouptOne (volume : Measure (EuclideanSpace ℝ ι)) w)
    (f : EuclideanSpace ℝ ι → F) {p : ℝ} (hp : 1 ≤ p) :
    MemWeightedBMOp p (w ∘ WithLp.toLp 2) (f ∘ WithLp.toLp 2) (volume : Measure (ι → ℝ)) ↔
      MemWeightedBMOp p w f volume := (hw.comp_toLp.1.memWeightedBMOp_comp_ofLp_iff hp).symm

theorem IsMuckenhouptOne.memWeightedBMO_comp_toLp_iff [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {w : EuclideanSpace ℝ ι → ℝ≥0∞}
    (hw : IsMuckenhouptOne (volume : Measure (EuclideanSpace ℝ ι)) w)
    (f : EuclideanSpace ℝ ι → F) :
    MemWeightedBMO (w ∘ WithLp.toLp 2) (f ∘ WithLp.toLp 2) (volume : Measure (ι → ℝ)) ↔
      MemWeightedBMO w f volume := by
  simpa only [memWeightedBMO_def] using hw.memWeightedBMOp_comp_toLp_iff f le_rfl

theorem IsMuckenhouptOne.memWeightedBLOp_comp_toLp_iff {w : EuclideanSpace ℝ ι → ℝ≥0∞}
    (hw : IsMuckenhouptOne (volume : Measure (EuclideanSpace ℝ ι)) w)
    (f : EuclideanSpace ℝ ι → ℝ) {p : ℝ} (hp : 1 ≤ p) :
    MemWeightedBLOp p (w ∘ WithLp.toLp 2) (f ∘ WithLp.toLp 2) (volume : Measure (ι → ℝ)) ↔
      MemWeightedBLOp p w f volume := (hw.comp_toLp.1.memWeightedBLOp_comp_ofLp_iff hp).symm

theorem IsMuckenhouptOne.memWeightedBLO_comp_toLp_iff {w : EuclideanSpace ℝ ι → ℝ≥0∞}
    (hw : IsMuckenhouptOne (volume : Measure (EuclideanSpace ℝ ι)) w)
    (f : EuclideanSpace ℝ ι → ℝ) :
    MemWeightedBLO (w ∘ WithLp.toLp 2) (f ∘ WithLp.toLp 2) (volume : Measure (ι → ℝ)) ↔
      MemWeightedBLO w f volume := by
  simpa only [memWeightedBLO_def] using hw.memWeightedBLOp_comp_toLp_iff f le_rfl

theorem memMetricBLO_comp_toLp_iff (f : EuclideanSpace ℝ ι → ℝ) :
    MemMetricBLO (f ∘ WithLp.toLp 2) (volume : Measure (ι → ℝ)) ↔ MemMetricBLO f volume :=
  (memMetricBLO_comp_ofLp_iff (f ∘ WithLp.toLp 2)).symm

theorem memBMO_comp_toLp_iff [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (f : EuclideanSpace ℝ ι → F) :
    TauCeti.MemBMO (f ∘ WithLp.toLp 2) (volume : Measure (ι → ℝ)) ↔ TauCeti.MemBMO f volume :=
  (memBMO_comp_ofLp_iff (f ∘ WithLp.toLp 2)).symm

end BallVsCube

end MeasureTheory

end
