module

public import PaperLib.Analysis.HarmonicAnalysis.WeightedOscillation.CubeEquivalence

import TauCeti.MeasureTheory.Integral.JohnNirenberg
import TauCeti.MeasureTheory.Measure.Lebesgue.DyadicCube

/-!
# Weighted Calderón–Zygmund Stopping-Time Decomposition on Dyadic Cubes

Establishes the weighted Calderón–Zygmund stopping-time decomposition (`cz_stopping_step`) on
dyadic cubes in `ι → ℝ` for any Muckenhoupt $A_1$ weight `w`, and derives the weighted
John–Nirenberg exponential-tail inequality in `volume.withDensity w` on dyadic cubes for both
lower oscillation `BLO(w)` and mean oscillation `BMO(w)`.

## Main declarations

* `MeasureTheory.IsMuckenhouptOne.withDensity_dyadicCube_lt_eLowerOsc_div_le`: weighted
  John–Nirenberg exponential decay for `eLowerOsc` on dyadic cubes.
* `MeasureTheory.IsMuckenhouptOne.withDensity_dyadicCube_lt_enorm_sub_setAverage_div_le`: weighted
  John–Nirenberg exponential decay for `‖f x - f_Q‖ₑ` on dyadic cubes.
-/

public section

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

namespace MeasureTheory

section DyadicCubeHelpers

variable {ι : Type*} [Fintype ι]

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

private lemma withDensity_dyadicCube_pos {w : (ι → ℝ) → ℝ≥0∞}
    (hw : IsMuckenhouptOne (volume : Measure (ι → ℝ)) w) (k : ℤ) (m : ι → ℤ) :
    0 < (volume.withDensity w) (TauCeti.dyadicCube k m) := by
  have hac : volume.withDensity w ≪ volume := withDensity_absolutelyContinuous volume w
  rw [measure_congr ((dyadicCube_ae_eq_ball k m).filter_mono hac.ae_le)]
  exact (hw.isMuckenhouptWeight one_lt_two).withDensity_ball_pos
    (Metric.measure_ball_pos volume _ (by positivity))

private lemma withDensity_dyadicCube_lt_top {w : (ι → ℝ) → ℝ≥0∞}
    (hw : IsMuckenhouptOne (volume : Measure (ι → ℝ)) w) (k : ℤ) (m : ι → ℤ) :
    (volume.withDensity w) (TauCeti.dyadicCube k m) < ∞ := by
  have hac : volume.withDensity w ≪ volume := withDensity_absolutelyContinuous volume w
  rw [measure_congr ((dyadicCube_ae_eq_ball k m).filter_mono hac.ae_le)]
  exact (hw.isMuckenhouptWeight one_lt_two).withDensity_ball_lt_top one_lt_two (by positivity)
    measure_ball_lt_top

private lemma setLAverage_dyadicCube_le_muckenhouptOneConst_mul_essInf {w : (ι → ℝ) → ℝ≥0∞}
    (hw : IsMuckenhouptOne (volume : Measure (ι → ℝ)) w) (k : ℤ) (m : ι → ℤ) :
    ⨍⁻ y in TauCeti.dyadicCube k m, w y ∂volume ≤
      muckenhouptOneConst (volume : Measure (ι → ℝ)) w *
        essInf w (volume.restrict (TauCeti.dyadicCube k m)) := by
  have hae := dyadicCube_ae_eq_ball k m
  rw [setLAverage_congr hae, Measure.restrict_congr_set hae]
  exact hw.setLAverage_le_muckenhouptOneConst_mul_essInf _ _

end DyadicCubeHelpers

section StoppingTime

variable {ι : Type*} [Fintype ι]

private lemma cz_stopping_step [Nonempty ι] {w : (ι → ℝ) → ℝ≥0∞}
    (hw : IsMuckenhouptOne (volume : Measure (ι → ℝ)) w) {M : ℝ≥0∞} (hM0 : 0 < M) (hMt : M < ∞)
    {S : ℤ × (ι → ℤ) → (ι → ℝ) → ℝ≥0∞} {q₀ : ℤ × (ι → ℤ)}
    (hmeas : AEMeasurable (S q₀) (volume.restrict (TauCeti.dyadicCube q₀.1 q₀.2)))
    (hosc : (∫⁻ x in TauCeti.dyadicCube q₀.1 q₀.2, S q₀ x ∂volume) /
        (volume.withDensity w) (TauCeti.dyadicCube q₀.1 q₀.2) ≤ M) :
    ∃ F' : Set (ℤ × (ι → ℤ)), F'.PairwiseDisjoint (fun p ↦ TauCeti.dyadicCube p.1 p.2) ∧
      (∀ p ∈ F', TauCeti.dyadicCube p.1 p.2 ⊆ TauCeti.dyadicCube q₀.1 q₀.2) ∧
      (∑' p : F', (volume.withDensity w) (TauCeti.dyadicCube p.1.1 p.1.2) ≤
        ENNReal.ofReal (Real.exp (-1)) * (volume.withDensity w) (TauCeti.dyadicCube q₀.1 q₀.2)) ∧
      (∀ p ∈ F', ⨍⁻ y in TauCeti.dyadicCube p.1 p.2, S q₀ y ∂volume ≤
        2 ^ Fintype.card ι * ENNReal.ofReal (Real.exp 1) * M *
          muckenhouptOneConst (volume : Measure (ι → ℝ)) w *
          essInf w (volume.restrict (TauCeti.dyadicCube p.1 p.2))) ∧
      (∀ᵐ x ∂volume.restrict (TauCeti.dyadicCube q₀.1 q₀.2 \
          ⋃ p ∈ F', TauCeti.dyadicCube p.1 p.2),
        S q₀ x ≤ ENNReal.ofReal (Real.exp 1) * M * w x) := by
  let Q₀ := TauCeti.dyadicCube q₀.1 q₀.2; let ν := (volume : Measure (ι → ℝ)).withDensity w
  let σ : ℝ≥0∞ := ENNReal.ofReal (Real.exp 1); let t : ℝ≥0∞ := σ * M
  have hσ1 : 1 ≤ σ := ENNReal.one_le_ofReal.mpr (Real.one_le_exp zero_le_one)
  have ht_pos : 0 < t := ENNReal.mul_pos (ENNReal.ofReal_pos.2 (Real.exp_pos 1)).ne' hM0.ne'
  have ht_top : t < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hMt
  let F : Set (ℤ × (ι → ℤ)) := {p | p.1 < q₀.1 ∧ TauCeti.dyadicCube p.1 p.2 ⊆ Q₀ ∧
    t < (∫⁻ x in TauCeti.dyadicCube p.1 p.2, S q₀ x ∂volume) / ν (TauCeti.dyadicCube p.1 p.2)}
  obtain ⟨F', hF'sub, hF'disj, hF'cov⟩ :=
    TauCeti.exists_subset_pairwiseDisjoint_forall_dyadicCube_subset
      (T := F) (N := q₀.1 - 1) fun p hp ↦ Int.le_sub_one_of_lt hp.1
  have hsub : ∀ p ∈ F', TauCeti.dyadicCube p.1 p.2 ⊆ Q₀ := fun p hp ↦ (hF'sub hp).2.1
  refine ⟨F', hF'disj, hsub, ?_, ?_, ?_⟩
  · have hsum_lt : t * ∑' p : F', ν (TauCeti.dyadicCube p.1.1 p.1.2) ≤
        ∫⁻ x in Q₀, S q₀ x ∂volume := by
      have hterm : ∀ p : F', t * ν (TauCeti.dyadicCube p.1.1 p.1.2) ≤
            ∫⁻ x in TauCeti.dyadicCube p.1.1 p.1.2, S q₀ x ∂volume := fun p ↦
        ((ENNReal.lt_div_iff_mul_lt (.inl (withDensity_dyadicCube_pos hw _ _).ne')
          (.inl (withDensity_dyadicCube_lt_top hw _ _).ne)).mp (hF'sub p.2).2.2).le
      rw [← ENNReal.tsum_mul_left]
      refine (tsum_le_tsum hterm).trans ?_
      rw [← lintegral_biUnion F'.to_countable (fun _ _ ↦ TauCeti.measurableSet_dyadicCube _ _)
        hF'disj]
      exact lintegral_mono_set (iUnion₂_subset hsub)
    have hQ_le : ∫⁻ x in Q₀, S q₀ x ∂volume ≤ M * ν Q₀ :=
      (ENNReal.div_le_iff (withDensity_dyadicCube_pos hw _ _).ne'
        (withDensity_dyadicCube_lt_top hw _ _).ne).mp hosc
    calc ∑' p : F', ν (TauCeti.dyadicCube p.1.1 p.1.2)
      _ ≤ (M * ν Q₀) / t := (ENNReal.le_div_iff_mul_le (.inl ht_pos.ne') (.inl ht_top.ne)).mpr
            (by rw [mul_comm]; exact hsum_lt.trans hQ_le)
      _ = (M / t) * ν Q₀ := by rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul]; ring
      _ = ENNReal.ofReal (Real.exp (-1)) * ν Q₀ := by
          congr 1; dsimp only [t, σ]
          rw [ENNReal.div_eq_inv_mul, ENNReal.mul_inv (.inl (ENNReal.ofReal_pos.2
              (Real.exp_pos 1)).ne') (.inl ENNReal.ofReal_ne_top),
            mul_assoc, ENNReal.inv_mul_cancel hM0.ne' hMt.ne, mul_one, Real.exp_neg,
            ENNReal.ofReal_inv_of_pos (Real.exp_pos 1)]
  · intro p hp
    obtain ⟨x, hx⟩ := TauCeti.dyadicCube_nonempty p.1 p.2
    let p_hat : ℤ × (ι → ℤ) := (p.1 + 1, TauCeti.dyadicIndex (p.1 + 1) x)
    have hp_hat : TauCeti.dyadicCube p.1 p.2 ⊆ TauCeti.dyadicCube p_hat.1 p_hat.2 :=
      TauCeti.dyadicCube_subset_dyadicCube (lt_add_one p.1).le hx
    have hhat_sub : TauCeti.dyadicCube p_hat.1 p_hat.2 ⊆ Q₀ :=
      (TauCeti.dyadicCube_subset_or_disjoint (Int.add_one_le_iff.mpr (hF'sub hp).1)
        p_hat.2 q₀.2).resolve_right (Set.not_disjoint_iff.2 ⟨x, hp_hat hx, hsub p hp hx⟩)
    have hhat_le : ∫⁻ y in TauCeti.dyadicCube p_hat.1 p_hat.2, S q₀ y ∂volume ≤
        t * ν (TauCeti.dyadicCube p_hat.1 p_hat.2) := by
      refine (ENNReal.div_le_iff (withDensity_dyadicCube_pos hw _ _).ne'
        (withDensity_dyadicCube_lt_top hw _ _).ne).mp ?_
      rcases lt_or_eq_of_le (Int.add_one_le_iff.mpr (hF'sub hp).1) with hlt | heq
      · refine not_lt.mp fun hgt ↦ ?_
        obtain ⟨p', hp', hpp'⟩ := hF'cov p_hat ⟨hlt, hhat_sub, hgt⟩
        have hpeq : p = p' := by_contra fun hne ↦ (TauCeti.dyadicCube_nonempty p.1 p.2).ne_empty
          ((hF'disj hp hp' hne).eq_bot_of_le (hp_hat.trans hpp'))
        subst hpeq
        have hvol_le : 2 * volume (TauCeti.dyadicCube p.1 p.2) ≤
            volume (TauCeti.dyadicCube p.1 p.2) := by
          have h2 : (2 : ℝ≥0∞) ≤ 2 ^ Fintype.card ι := by
            simpa only [pow_one] using pow_le_pow_right₀ (one_le_two : (1 : ℝ≥0∞) ≤ 2)
              (Nat.succ_le_of_lt (Fintype.card_pos (α := ι)))
          calc 2 * volume (TauCeti.dyadicCube p.1 p.2)
            _ ≤ 2 ^ Fintype.card ι * volume (TauCeti.dyadicCube p.1 p.2) := by gcongr
            _ = volume (TauCeti.dyadicCube p_hat.1 p_hat.2) :=
                (TauCeti.volume_dyadicCube_add_one p.1 p.2 p_hat.2).symm
            _ ≤ volume (TauCeti.dyadicCube p.1 p.2) := measure_mono hpp'
        have h1 : (2 : ℝ≥0∞) ≤ 1 :=
          (ENNReal.mul_le_mul_iff_right (TauCeti.volume_dyadicCube_pos p.1 p.2).ne'
            (TauCeti.volume_dyadicCube_ne_top p.1 p.2)).mp
            (by rw [mul_comm _ 2, mul_comm _ 1, one_mul]; exact hvol_le)
        norm_num at h1
      · have hpeq : p_hat = q₀ := Prod.ext heq (by
          have hx0 := hsub p hp hx; have hx1 := hp_hat hx
          rw [TauCeti.mem_dyadicCube] at hx0 hx1
          dsimp only [p_hat] at hx1 ⊢; rw [← heq] at hx0; exact hx1.symm.trans hx0)
        rw [hpeq]; exact hosc.trans (le_mul_of_one_le_left' hσ1)
    have hinv : (2 ^ Fintype.card ι : ℝ≥0∞) * (2 ^ Fintype.card ι : ℝ≥0∞)⁻¹ = 1 :=
      ENNReal.mul_inv_cancel (pow_ne_zero _ two_ne_zero)
        (ENNReal.pow_ne_top (by simp : (2 : ℝ≥0∞) ≠ ∞))
    calc ⨍⁻ y in TauCeti.dyadicCube p.1 p.2, S q₀ y ∂volume
      _ ≤ (∫⁻ y in TauCeti.dyadicCube p_hat.1 p_hat.2, S q₀ y ∂volume) /
            volume (TauCeti.dyadicCube p.1 p.2) := by
          rw [setLAverage_eq]; exact ENNReal.div_le_div_right (lintegral_mono_set hp_hat) _
      _ ≤ (t * ν (TauCeti.dyadicCube p_hat.1 p_hat.2)) / volume (TauCeti.dyadicCube p.1 p.2) :=
          ENNReal.div_le_div_right hhat_le _
      _ = 2 ^ Fintype.card ι * t * ⨍⁻ y in TauCeti.dyadicCube p_hat.1 p_hat.2, w y ∂volume := by
          rw [setLAverage_eq, withDensity_apply _ (TauCeti.measurableSet_dyadicCube _ _),
            TauCeti.volume_dyadicCube_add_one p.1 p.2 p_hat.2]
          simp only [ENNReal.div_eq_inv_mul]
          rw [ENNReal.mul_inv (.inl (pow_ne_zero _ two_ne_zero))
            (.inl (ENNReal.pow_ne_top (by simp : (2 : ℝ≥0∞) ≠ ∞)))]
          calc (volume (TauCeti.dyadicCube p.1 p.2))⁻¹ *
                (t * ∫⁻ y in TauCeti.dyadicCube p_hat.1 p_hat.2, w y ∂volume)
            _ = (2 ^ Fintype.card ι * (2 ^ Fintype.card ι)⁻¹) * t *
                  ((volume (TauCeti.dyadicCube p.1 p.2))⁻¹ *
                    ∫⁻ y in TauCeti.dyadicCube p_hat.1 p_hat.2, w y ∂volume) := by
                rw [hinv, one_mul]; ring
            _ = _ := by ring
      _ ≤ 2 ^ Fintype.card ι * t * (muckenhouptOneConst volume w *
            essInf w (volume.restrict (TauCeti.dyadicCube p_hat.1 p_hat.2))) :=
          mul_le_mul_right (setLAverage_dyadicCube_le_muckenhouptOneConst_mul_essInf hw _ _) _
      _ ≤ 2 ^ Fintype.card ι * ENNReal.ofReal (Real.exp 1) * M * muckenhouptOneConst volume w *
            essInf w (volume.restrict (TauCeti.dyadicCube p.1 p.2)) := by
          have hess : essInf w (volume.restrict (TauCeti.dyadicCube p_hat.1 p_hat.2)) ≤
              essInf w (volume.restrict (TauCeti.dyadicCube p.1 p.2)) :=
            essInf_antitone_measure (Measure.absolutelyContinuous_of_le
              (Measure.restrict_mono hp_hat le_rfl))
          exact (mul_le_mul_right (mul_le_mul_right hess _) _).trans_eq (by dsimp [t, σ]; ring)
  · let u := hmeas.mk (S q₀); let w' := (isMuckenhouptOne_iff.mp hw).1.mk w
    let g₁ := Q₀.indicator u; let g₂ := Q₀.indicator w'
    have hg₁_int : ∫⁻ x, g₁ x ∂volume ≠ ∞ := by
      rw [lintegral_indicator (TauCeti.measurableSet_dyadicCube _ _),
        ← lintegral_congr_ae hmeas.ae_eq_mk]
      exact (((ENNReal.div_le_iff (withDensity_dyadicCube_pos hw _ _).ne'
        (withDensity_dyadicCube_lt_top hw _ _).ne).mp hosc).trans_lt
        (ENNReal.mul_lt_top hMt (withDensity_dyadicCube_lt_top hw _ _))).ne
    have hg₂_int : ∫⁻ x, g₂ x ∂volume ≠ ∞ := by
      rw [lintegral_indicator (TauCeti.measurableSet_dyadicCube _ _),
        ← lintegral_congr_ae (ae_restrict_of_ae (isMuckenhouptOne_iff.mp hw).1.ae_eq_mk),
        ← withDensity_apply _ (TauCeti.measurableSet_dyadicCube _ _)]
      exact (withDensity_dyadicCube_lt_top hw _ _).ne
    have hg₁_loc : LocallyIntegrable g₁ volume :=
      Integrable.locallyIntegrable
        ⟨(hmeas.measurable_mk.indicator
            (TauCeti.measurableSet_dyadicCube _ _)).aestronglyMeasurable,
          by simpa only [HasFiniteIntegral, eNorm_eq_self, lt_top_iff_ne_top] using hg₁_int⟩
    have hg₂_loc : LocallyIntegrable g₂ volume :=
      Integrable.locallyIntegrable
        ⟨((isMuckenhouptOne_iff.mp hw).1.measurable_mk.indicator
            (TauCeti.measurableSet_dyadicCube _ _)).aestronglyMeasurable,
          by simpa only [HasFiniteIntegral, eNorm_eq_self, lt_top_iff_ne_top] using hg₂_int⟩
    have hd₁ := TauCeti.ae_tendsto_setLAverage_dyadicCube hg₁_loc
    have hd₂ := TauCeti.ae_tendsto_setLAverage_dyadicCube hg₂_loc
    have hu_ae : ∀ᵐ x ∂volume.restrict Q₀, S q₀ x = u x := hmeas.ae_eq_mk
    have hw_ae : ∀ᵐ x ∂volume.restrict Q₀, w x = w' x :=
      ae_restrict_of_ae (isMuckenhouptOne_iff.mp hw).1.ae_eq_mk
    filter_upwards [ae_restrict_mem ((TauCeti.measurableSet_dyadicCube _ _).diff
      (MeasurableSet.biUnion F'.to_countable fun _ _ ↦ TauCeti.measurableSet_dyadicCube _ _)),
      ae_restrict_of_ae_restrict_of_subset sdiff_subset hu_ae,
      ae_restrict_of_ae_restrict_of_subset sdiff_subset hw_ae,
      ae_restrict_of_ae hd₁, ae_restrict_of_ae hd₂] with x ⟨hxQ, hxΩ⟩ hux hwx hd1 hd2
    have hind1 : g₁ x = S q₀ x := by dsimp [g₁]; rw [Set.indicator_of_mem hxQ, hux]
    have hind2 : g₂ x = w x := by dsimp [g₂]; rw [Set.indicator_of_mem hxQ, hwx]
    rw [← hind1, ← hind2]
    refine le_of_tendsto_of_tendsto hd1 (ENNReal.Tendsto.const_mul hd2 (.inr ht_top.ne))
      ((eventually_lt_atBot q₀.1).mono fun j hj ↦ ?_)
    dsimp only
    let Qj := TauCeti.dyadicCube j (TauCeti.dyadicIndex j x)
    have hQj_sub : Qj ⊆ Q₀ := by
      simpa only [Qj, TauCeti.mem_dyadicCube.1 hxQ] using
        TauCeti.dyadicCube_subset_dyadicCube hj.le (TauCeti.mem_dyadicCube_dyadicIndex j x)
    have hQj_le : ∫⁻ y in Qj, S q₀ y ∂volume ≤ t * ν Qj :=
      (ENNReal.div_le_iff (withDensity_dyadicCube_pos hw _ _).ne'
        (withDensity_dyadicCube_lt_top hw _ _).ne).mp (not_lt.mp fun hgt ↦ by
        obtain ⟨p', hp', hpp'⟩ := hF'cov (j, TauCeti.dyadicIndex j x) ⟨hj, hQj_sub, hgt⟩
        exact hxΩ (mem_biUnion hp' (hpp' (TauCeti.mem_dyadicCube_dyadicIndex j x))))
    have hu_j : (fun y ↦ g₁ y) =ᵐ[volume.restrict Qj] S q₀ := by
      filter_upwards [ae_restrict_mem (TauCeti.measurableSet_dyadicCube _ _),
        ae_restrict_of_ae_restrict_of_subset hQj_sub hu_ae] with y hyQ huy
      dsimp [g₁]; rw [Set.indicator_of_mem (hQj_sub hyQ), huy]
    have hw_j : (fun y ↦ g₂ y) =ᵐ[volume.restrict Qj] w := by
      filter_upwards [ae_restrict_mem (TauCeti.measurableSet_dyadicCube _ _),
        ae_restrict_of_ae_restrict_of_subset hQj_sub hw_ae] with y hyQ hwy
      dsimp [g₂]; rw [Set.indicator_of_mem (hQj_sub hyQ), hwy]
    rw [setLAverage_eq, setLAverage_eq, lintegral_congr_ae hu_j, lintegral_congr_ae hw_j,
      ← withDensity_apply w (TauCeti.measurableSet_dyadicCube _ _), ← mul_div_assoc]
    exact ENNReal.div_le_div_right hQj_le _

private lemma withDensity_dyadicCube_div_gt_mul_le_inv_exp_pow [Nonempty ι]
    {w : (ι → ℝ) → ℝ≥0∞} (hw : IsMuckenhouptOne (volume : Measure (ι → ℝ)) w)
    {M : ℝ≥0∞} (hM0 : 0 < M) (hMt : M < ∞) {S : ℤ × (ι → ℤ) → (ι → ℝ) → ℝ≥0∞}
    {q₀ : ℤ × (ι → ℤ)}
    (hmeas : ∀ q, TauCeti.dyadicCube q.1 q.2 ⊆ TauCeti.dyadicCube q₀.1 q₀.2 →
      AEMeasurable (S q) (volume.restrict (TauCeti.dyadicCube q.1 q.2)))
    (hosc : ∀ q, TauCeti.dyadicCube q.1 q.2 ⊆ TauCeti.dyadicCube q₀.1 q₀.2 →
      (∫⁻ x in TauCeti.dyadicCube q.1 q.2, S q x ∂volume) /
        (volume.withDensity w) (TauCeti.dyadicCube q.1 q.2) ≤ M)
    (hnest : ∀ p q, TauCeti.dyadicCube p.1 p.2 ⊆ TauCeti.dyadicCube q.1 q.2 →
      TauCeti.dyadicCube q.1 q.2 ⊆ TauCeti.dyadicCube q₀.1 q₀.2 →
        ∀ᵐ x ∂volume.restrict (TauCeti.dyadicCube p.1 p.2),
          S q x ≤ S p x + ⨍⁻ y in TauCeti.dyadicCube p.1 p.2, S q y ∂volume)
    (k : ℕ) :
    (volume.withDensity w) {x ∈ TauCeti.dyadicCube q₀.1 q₀.2 |
        (k : ℝ≥0∞) * (2 ^ Fintype.card ι * ENNReal.ofReal (Real.exp 1) *
          muckenhouptOneConst volume w * M) < S q₀ x / w x} ≤
      ENNReal.ofReal (Real.exp (-1)) ^ k *
        (volume.withDensity w) (TauCeti.dyadicCube q₀.1 q₀.2) := by
  let C : ℝ≥0∞ := 2 ^ Fintype.card ι * ENNReal.ofReal (Real.exp 1) *
    muckenhouptOneConst volume w * M
  have hAt : muckenhouptOneConst (volume : Measure (ι → ℝ)) w < ∞ :=
    (isMuckenhouptOne_iff_muckenhouptOneConst_lt_top.mp hw).2.2
  have hCt : C ≠ ∞ := (ENNReal.mul_lt_top (ENNReal.mul_lt_top (ENNReal.mul_lt_top
    (ENNReal.pow_lt_top (by simp : (2 : ℝ≥0∞) < ∞)) ENNReal.ofReal_lt_top) hAt) hMt).ne
  have hac : (volume : Measure (ι → ℝ)).withDensity w ≪ volume :=
    withDensity_absolutelyContinuous volume w
  induction k generalizing q₀ with
  | zero => rw [pow_zero, one_mul]; exact measure_mono (sep_subset _ _)
  | succ k ih =>
    obtain ⟨F', _, hF'sub, hF'sum, hF'avg, hF'good⟩ :=
      cz_stopping_step hw hM0 hMt (hmeas q₀ subset_rfl) (hosc q₀ subset_rfl)
    let Q₀ := TauCeti.dyadicCube q₀.1 q₀.2; let Ω := ⋃ p ∈ F', TauCeti.dyadicCube p.1 p.2
    have hgood_ae : ∀ᵐ x ∂volume, x ∈ Q₀ \ Ω → S q₀ x ≤ ENNReal.ofReal (Real.exp 1) * M * w x :=
      (ae_restrict_iff' ((TauCeti.measurableSet_dyadicCube _ _).diff
        (MeasurableSet.biUnion F'.to_countable fun _ _ ↦
          TauCeti.measurableSet_dyadicCube _ _))).mp hF'good
    have hgood_null : (volume.withDensity w)
        {x ∈ Q₀ \ Ω | ((k + 1 : ℕ) : ℝ≥0∞) * C < S q₀ x / w x} = 0 := by
      have hsub_ae : ∀ᵐ x ∂(volume : Measure (ι → ℝ)),
          ¬ (x ∈ Q₀ \ Ω ∧ ((k + 1 : ℕ) : ℝ≥0∞) * C < S q₀ x / w x) := by
        filter_upwards [hgood_ae, (isMuckenhouptOne_iff.mp hw).2.1] with
          x hxg ⟨hx0, hxt⟩ ⟨hxQ, hgt⟩
        have h1 : (1 : ℝ≥0∞) ≤ 2 ^ Fintype.card ι := one_le_pow₀ one_le_two
        have hA1 := hw.one_le_muckenhouptOneConst_volume
        have hle_C : ENNReal.ofReal (Real.exp 1) * M ≤ C := by
          calc ENNReal.ofReal (Real.exp 1) * M
            _ = 1 * ENNReal.ofReal (Real.exp 1) * 1 * M := by ring
            _ ≤ 2 ^ Fintype.card ι * ENNReal.ofReal (Real.exp 1) *
                  muckenhouptOneConst volume w * M := by gcongr
        have hk1 : C ≤ ((k + 1 : ℕ) : ℝ≥0∞) * C :=
          le_mul_of_one_le_left' (by exact_mod_cast Nat.succ_pos k)
        exact hgt.not_ge (((ENNReal.div_le_iff hx0.ne' hxt.ne).mpr (hxg hxQ)).trans
          (hle_C.trans hk1))
      have hnull : (volume : Measure (ι → ℝ))
          {x ∈ Q₀ \ Ω | ((k + 1 : ℕ) : ℝ≥0∞) * C < S q₀ x / w x} = 0 := by
        simpa only [not_not] using ae_iff.mp hsub_ae
      exact hac hnull
    have hp_step : ∀ p : F',
        (volume.withDensity w) {x ∈ TauCeti.dyadicCube p.1.1 p.1.2 |
            ((k + 1 : ℕ) : ℝ≥0∞) * C < S q₀ x / w x} ≤
          (volume.withDensity w) {x ∈ TauCeti.dyadicCube p.1.1 p.1.2 |
            (k : ℝ≥0∞) * C < S p.1 x / w x} := fun p ↦ by
      have hae_p : ∀ᵐ x ∂volume.restrict (TauCeti.dyadicCube p.1.1 p.1.2),
          S q₀ x / w x ≤ S p.1 x / w x + C := by
        filter_upwards [hnest p.1 q₀ (hF'sub p.1 p.2) subset_rfl,
          ae_restrict_of_ae (isMuckenhouptOne_iff.mp hw).2.1,
          ae_essInf_le (f := w) (μ := volume.restrict (TauCeti.dyadicCube p.1.1 p.1.2))] with
          x hxnest ⟨hx0, hxt⟩ hxinf
        have havg_x : ⨍⁻ y in TauCeti.dyadicCube p.1.1 p.1.2, S q₀ y ∂volume ≤ C * w x :=
          (hF'avg p.1 p.2).trans ((mul_le_mul_right hxinf C).trans_eq' (by dsimp [C]; ring))
        calc S q₀ x / w x
          _ ≤ (S p.1 x + C * w x) / w x := ENNReal.div_le_div_right (hxnest.trans (add_le_add
              le_rfl havg_x)) _
          _ = S p.1 x / w x + C := by
              rw [ENNReal.add_div, ENNReal.mul_div_cancel_right hx0.ne' hxt.ne]
      have hae_ν : ∀ᵐ x ∂volume.withDensity w, x ∈ TauCeti.dyadicCube p.1.1 p.1.2 →
          S q₀ x / w x ≤ S p.1 x / w x + C :=
        ((ae_restrict_iff' (TauCeti.measurableSet_dyadicCube _ _)).mp hae_p).filter_mono hac.ae_le
      refine measure_mono_ae (hae_ν.mono fun x hx ⟨hxP, hgt⟩ ↦ ⟨hxP, ?_⟩)
      exact (ENNReal.add_lt_add_iff_right hCt).mp (by
        push_cast at hgt
        calc (k : ℝ≥0∞) * C + C = ((k : ℝ≥0∞) + 1) * C := by ring
          _ < S q₀ x / w x := hgt
          _ ≤ S p.1 x / w x + C := hx hxP)
    calc (volume.withDensity w) {x ∈ Q₀ | ((k + 1 : ℕ) : ℝ≥0∞) * C < S q₀ x / w x}
      _ ≤ (volume.withDensity w) ({x ∈ Q₀ \ Ω | ((k + 1 : ℕ) : ℝ≥0∞) * C < S q₀ x / w x} ∪
            ⋃ p ∈ F', {x ∈ TauCeti.dyadicCube p.1 p.2 |
              ((k + 1 : ℕ) : ℝ≥0∞) * C < S q₀ x / w x}) := measure_mono (fun x ⟨hxQ, hxgt⟩ ↦ by
          by_cases hxΩ : x ∈ Ω
          · obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.mp hxΩ; exact Or.inr (mem_biUnion hp ⟨hxp, hxgt⟩)
          · exact Or.inl ⟨⟨hxQ, hxΩ⟩, hxgt⟩)
      _ ≤ (volume.withDensity w) {x ∈ Q₀ \ Ω | ((k + 1 : ℕ) : ℝ≥0∞) * C < S q₀ x / w x} +
            ∑' p : F', (volume.withDensity w) {x ∈ TauCeti.dyadicCube p.1.1 p.1.2 |
              ((k + 1 : ℕ) : ℝ≥0∞) * C < S q₀ x / w x} :=
          (measure_union_le _ _).trans (add_le_add le_rfl
            (measure_biUnion_le _ F'.to_countable _))
      _ ≤ ∑' p : F', (ENNReal.ofReal (Real.exp (-1)) ^ k *
            (volume.withDensity w) (TauCeti.dyadicCube p.1.1 p.1.2)) := by
          rw [hgood_null, zero_add]
          exact tsum_le_tsum fun p ↦ (hp_step p).trans (ih
            (fun q hq ↦ hmeas q (hq.trans (hF'sub p.1 p.2)))
            (fun q hq ↦ hosc q (hq.trans (hF'sub p.1 p.2)))
            (fun r q hr hq ↦ hnest r q hr (hq.trans (hF'sub p.1 p.2))))
      _ = ENNReal.ofReal (Real.exp (-1)) ^ k *
            ∑' p : F', (volume.withDensity w) (TauCeti.dyadicCube p.1.1 p.1.2) :=
          ENNReal.tsum_mul_left
      _ ≤ ENNReal.ofReal (Real.exp (-1)) ^ k *
            (ENNReal.ofReal (Real.exp (-1)) * (volume.withDensity w) Q₀) := by gcongr
      _ = ENNReal.ofReal (Real.exp (-1)) ^ (k + 1) * (volume.withDensity w) Q₀ := by
          rw [pow_succ]; ring

private lemma exp_tail_rhs_ge_one {lam c : ℝ} (hc : 0 ≤ c) (h : lam ≤ 0 ∨ c = 0) :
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

private lemma withDensity_dyadicCube_div_gt_le_exp [Nonempty ι]
    {w : (ι → ℝ) → ℝ≥0∞} (hw : IsMuckenhouptOne (volume : Measure (ι → ℝ)) w) {M : ℝ≥0∞}
    (S : ℤ × (ι → ℤ) → (ι → ℝ) → ℝ≥0∞) {q₀ : ℤ × (ι → ℤ)}
    (hmeas : ∀ q, TauCeti.dyadicCube q.1 q.2 ⊆ TauCeti.dyadicCube q₀.1 q₀.2 →
      AEMeasurable (S q) (volume.restrict (TauCeti.dyadicCube q.1 q.2)))
    (hosc : ∀ q, TauCeti.dyadicCube q.1 q.2 ⊆ TauCeti.dyadicCube q₀.1 q₀.2 →
      (∫⁻ x in TauCeti.dyadicCube q.1 q.2, S q x ∂volume) /
        (volume.withDensity w) (TauCeti.dyadicCube q.1 q.2) ≤ M)
    (hnest : 0 < M → M < ∞ →
      ∀ p q, TauCeti.dyadicCube p.1 p.2 ⊆ TauCeti.dyadicCube q.1 q.2 →
        TauCeti.dyadicCube q.1 q.2 ⊆ TauCeti.dyadicCube q₀.1 q₀.2 →
          ∀ᵐ x ∂volume.restrict (TauCeti.dyadicCube p.1 p.2),
            S q x ≤ S p x + ⨍⁻ y in TauCeti.dyadicCube p.1 p.2, S q y ∂volume)
    (lam : ℝ) :
    (volume.withDensity w)
        {x ∈ TauCeti.dyadicCube q₀.1 q₀.2 | ENNReal.ofReal lam < S q₀ x / w x} ≤
      ENNReal.ofReal (Real.exp 1) * (volume.withDensity w) (TauCeti.dyadicCube q₀.1 q₀.2) *
        ENNReal.ofReal (Real.exp (-(lam / (2 ^ Fintype.card ι * Real.exp 1 *
          (muckenhouptOneConst (volume : Measure (ι → ℝ)) w).toReal * M.toReal)))) := by
  let a : ℝ := 2 ^ Fintype.card ι * Real.exp 1 *
    (muckenhouptOneConst (volume : Measure (ι → ℝ)) w).toReal * M.toReal
  have hAt : muckenhouptOneConst (volume : Measure (ι → ℝ)) w ≠ ∞ :=
    (isMuckenhouptOne_iff_muckenhouptOneConst_lt_top.mp hw).2.2.ne
  rcases le_or_gt lam 0 with hlam | hlam
  · exact (measure_mono (sep_subset _ _)).trans
      ((le_mul_of_one_le_left' (exp_tail_rhs_ge_one (c := a) (by positivity) (.inl hlam))).trans_eq
        (by ring))
  rcases eq_or_ne M 0 with rfl | hM0
  · rw [withDensity_eq_zero_of_setLIntegral_div_eq_zero (TauCeti.measurableSet_dyadicCube _ _)
      (hmeas q₀ subset_rfl) (withDensity_dyadicCube_lt_top hw _ _).ne (hosc q₀ subset_rfl) hlam]
    exact zero_le
  rcases eq_or_ne M ∞ with rfl | hMt
  · exact (measure_mono (sep_subset _ _)).trans
      ((le_mul_of_one_le_left' (exp_tail_rhs_ge_one (c := a) (by positivity)
        (.inr (by simp [a])))).trans_eq (by ring))
  have hA_pos : 0 < (muckenhouptOneConst (volume : Measure (ι → ℝ)) w).toReal :=
    ENNReal.toReal_pos (zero_lt_one.trans_le hw.one_le_muckenhouptOneConst_volume).ne' hAt
  have hM_pos : 0 < M.toReal := ENNReal.toReal_pos hM0 hMt
  have ha_pos : 0 < a := by positivity
  let N : ℕ := ⌊lam / a⌋₊
  have ha_eq : ENNReal.ofReal a = 2 ^ Fintype.card ι * ENNReal.ofReal (Real.exp 1) *
      muckenhouptOneConst volume w * M := by
    dsimp [a]
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat,
      ENNReal.ofReal_toReal hAt, ENNReal.ofReal_toReal hMt]
  have hNa : (N : ℝ≥0∞) * ENNReal.ofReal a ≤ ENNReal.ofReal lam := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg N)]
    exact ENNReal.ofReal_le_ofReal ((le_div_iff₀ ha_pos).1 (Nat.floor_le (div_pos hlam ha_pos).le))
  have hsub : {x ∈ TauCeti.dyadicCube q₀.1 q₀.2 | ENNReal.ofReal lam < S q₀ x / w x} ⊆
      {x ∈ TauCeti.dyadicCube q₀.1 q₀.2 | (N : ℝ≥0∞) * (2 ^ Fintype.card ι *
        ENNReal.ofReal (Real.exp 1) * muckenhouptOneConst volume w * M) < S q₀ x / w x} :=
    fun _ hx ↦ ⟨hx.1, (ha_eq ▸ hNa).trans_lt hx.2⟩
  have hJN := (measure_mono hsub).trans
    (withDensity_dyadicCube_div_gt_mul_le_inv_exp_pow hw (pos_iff_ne_zero.mpr hM0)
      (lt_top_iff_ne_top.mpr hMt) hmeas hosc (hnest (pos_iff_ne_zero.mpr hM0)
      (lt_top_iff_ne_top.mpr hMt)) N)
  have hpow : ENNReal.ofReal (Real.exp (-1)) ^ N ≤
      ENNReal.ofReal (Real.exp 1) * ENNReal.ofReal (Real.exp (-(lam / a))) := by
    rw [← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul,
      ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
    linarith [Nat.lt_floor_add_one (lam / a)]
  calc (volume.withDensity w)
        {x ∈ TauCeti.dyadicCube q₀.1 q₀.2 | ENNReal.ofReal lam < S q₀ x / w x}
    _ ≤ ENNReal.ofReal (Real.exp (-1)) ^ N *
          (volume.withDensity w) (TauCeti.dyadicCube q₀.1 q₀.2) := hJN
    _ ≤ (ENNReal.ofReal (Real.exp 1) * ENNReal.ofReal (Real.exp (-(lam / a)))) *
          (volume.withDensity w) (TauCeti.dyadicCube q₀.1 q₀.2) := by gcongr
    _ = ENNReal.ofReal (Real.exp 1) * (volume.withDensity w) (TauCeti.dyadicCube q₀.1 q₀.2) *
          ENNReal.ofReal (Real.exp (-(lam / a))) := by ring

private lemma ereal_essInf_eq_coe_of_setLIntegral_eLowerOsc_lt_top {f : (ι → ℝ) → ℝ}
    {S : Set (ι → ℝ)} (hS₀ : volume S ≠ 0)
    (hint : ∫⁻ y in S, eLowerOsc f S volume y ∂volume < ∞) :
    let m := (essInf (fun y ↦ (f y : EReal)) (volume.restrict S)).toReal
    essInf (fun y ↦ (f y : EReal)) (volume.restrict S) = (m : EReal) ∧
      ∀ᵐ y ∂volume.restrict S, m ≤ f y ∧ eLowerOsc f S volume y = ENNReal.ofReal (f y - m) := by
  have hm_top : essInf (fun y ↦ (f y : EReal)) (volume.restrict S) ≠ ⊤ := fun htop ↦
    let _ : NeBot (ae (volume.restrict S)) := ae_neBot.2 (by simpa [Measure.restrict_eq_zero])
    let ⟨y, hy⟩ := (htop ▸ ae_essInf_le :
      ∀ᵐ y ∂volume.restrict S, (⊤ : EReal) ≤ (f y : EReal)).exists
    (EReal.coe_lt_top (f y)).not_ge hy
  have hm_bot : essInf (fun y ↦ (f y : EReal)) (volume.restrict S) ≠ ⊥ := fun hbot ↦ hint.ne <| by
    have hall : ∀ y, eLowerOsc f S volume y = ⊤ := fun y ↦ by
      simp [eLowerOsc_def, hbot, sub_eq_add_neg]
    simp [hall, hS₀]
  have hm_eq : essInf (fun y ↦ (f y : EReal)) (volume.restrict S) =
      (((essInf (fun y ↦ (f y : EReal)) (volume.restrict S)).toReal : ℝ) : EReal) :=
    (EReal.coe_toReal hm_top hm_bot).symm
  refine ⟨hm_eq, Eventually.mono (ae_essInf_le (f := fun y ↦ (f y : EReal))) fun y hy ↦ ?_⟩
  have hmf : (essInf (fun y ↦ (f y : EReal)) (volume.restrict S)).toReal ≤ f y :=
    EReal.coe_le_coe_iff.mp (hm_eq ▸ hy)
  refine ⟨hmf, ?_⟩
  conv_lhs => rw [eLowerOsc_def, hm_eq, ← EReal.coe_sub, EReal.real_coe_toENNReal]

/-- **Weighted John–Nirenberg inequality for `BLO(w)` on dyadic cubes (`ι → ℝ`)**. -/
theorem IsMuckenhouptOne.withDensity_dyadicCube_lt_eLowerOsc_div_le [Nonempty ι]
    {w : (ι → ℝ) → ℝ≥0∞} (hw : IsMuckenhouptOne (volume : Measure (ι → ℝ)) w) {f : (ι → ℝ) → ℝ}
    (hf : AEMeasurable f volume) (q₀ : ℤ × (ι → ℤ)) (lam : ℝ) :
    (volume.withDensity w)
        {x ∈ TauCeti.dyadicCube q₀.1 q₀.2 |
          ENNReal.ofReal lam < eLowerOsc f (TauCeti.dyadicCube q₀.1 q₀.2) volume x / w x} ≤
      ENNReal.ofReal (Real.exp 1) * (volume.withDensity w) (TauCeti.dyadicCube q₀.1 q₀.2) *
        ENNReal.ofReal (Real.exp (-(lam / (2 ^ Fintype.card ι * Real.exp 1 *
          (muckenhouptOneConst (volume : Measure (ι → ℝ)) w).toReal *
          (weightedBLOSeminorm w f volume).toReal)))) := by
  have hosc : ∀ q : ℤ × (ι → ℤ),
      (∫⁻ x in TauCeti.dyadicCube q.1 q.2,
          eLowerOsc f (TauCeti.dyadicCube q.1 q.2) volume x ∂volume) /
        (volume.withDensity w) (TauCeti.dyadicCube q.1 q.2) ≤ weightedBLOSeminorm w f volume := by
    intro q; have hae := dyadicCube_ae_eq_ball q.1 q.2
    have hosc_eq : eLowerOsc f (TauCeti.dyadicCube q.1 q.2) volume =
        eLowerOsc f (ball (fun i ↦ ((q.2 i : ℝ) + 2⁻¹) * 2 ^ q.1) (2 ^ q.1 / 2)) volume := by
      ext x; simp only [eLowerOsc_def, Measure.restrict_congr_set hae]
    rw [hosc_eq, setLIntegral_congr hae,
      measure_congr (hae.filter_mono (withDensity_absolutelyContinuous volume w).ae_le)]
    exact ball_le_weightedBLOSeminorm w f volume _ _
  refine withDensity_dyadicCube_div_gt_le_exp hw
    (fun q x ↦ eLowerOsc f (TauCeti.dyadicCube q.1 q.2) volume x)
    (fun _ _ ↦ aemeasurable_eLowerOsc hf.restrict) (fun q _ ↦ hosc q) (fun _ hMt p q hpq _ ↦ ?_)
    lam
  have hint_lt : ∀ r : ℤ × (ι → ℤ),
      ∫⁻ y in TauCeti.dyadicCube r.1 r.2,
        eLowerOsc f (TauCeti.dyadicCube r.1 r.2) volume y ∂volume < ∞ := fun r ↦
    ((ENNReal.div_le_iff (withDensity_dyadicCube_pos hw r.1 r.2).ne'
      (withDensity_dyadicCube_lt_top hw r.1 r.2).ne).mp (hosc r)).trans_lt
      (ENNReal.mul_lt_top hMt (withDensity_dyadicCube_lt_top hw r.1 r.2))
  obtain ⟨hmP_eq, hP_ae⟩ := ereal_essInf_eq_coe_of_setLIntegral_eLowerOsc_lt_top
    (TauCeti.volume_dyadicCube_pos p.1 p.2).ne' (hint_lt p)
  obtain ⟨hmQ_eq, hQ_ae⟩ := ereal_essInf_eq_coe_of_setLIntegral_eLowerOsc_lt_top
    (TauCeti.volume_dyadicCube_pos q.1 q.2).ne' (hint_lt q)
  let mP := (essInf (fun y ↦ (f y : EReal)) (volume.restrict (TauCeti.dyadicCube p.1 p.2))).toReal
  let mQ := (essInf (fun y ↦ (f y : EReal)) (volume.restrict (TauCeti.dyadicCube q.1 q.2))).toReal
  have hmQP : mQ ≤ mP := by
    have hess : essInf (fun y ↦ (f y : EReal)) (volume.restrict (TauCeti.dyadicCube q.1 q.2)) ≤
        essInf (fun y ↦ (f y : EReal)) (volume.restrict (TauCeti.dyadicCube p.1 p.2)) :=
      essInf_antitone_measure (Measure.absolutelyContinuous_of_le
        (Measure.restrict_mono hpq le_rfl))
    rwa [hmQ_eq, hmP_eq, EReal.coe_le_coe_iff] at hess
  have hPQ_ae := ae_restrict_of_ae_restrict_of_subset hpq hQ_ae
  have hdelta : ENNReal.ofReal (mP - mQ) ≤
      ⨍⁻ y in TauCeti.dyadicCube p.1 p.2, eLowerOsc f (TauCeti.dyadicCube q.1 q.2) volume y
        ∂volume := by
    have hconst : ENNReal.ofReal (mP - mQ) = ⨍⁻ _ in TauCeti.dyadicCube p.1 p.2,
        ENNReal.ofReal (mP - mQ) ∂volume := by
      rw [setLAverage_eq, setLIntegral_const, ENNReal.mul_div_cancel_right
        (TauCeti.volume_dyadicCube_pos p.1 p.2).ne' (TauCeti.volume_dyadicCube_ne_top p.1 p.2)]
    rw [hconst]
    refine laverage_mono_ae ?_
    filter_upwards [hP_ae, hPQ_ae] with y ⟨hyP, _⟩ ⟨_, hyQeq⟩
    rw [hyQeq]; exact ENNReal.ofReal_le_ofReal (by linarith)
  filter_upwards [hP_ae, hPQ_ae] with x ⟨hxP, hxPeq⟩ ⟨_, hxQeq⟩
  rw [hxQeq, hxPeq, show f x - mQ = (f x - mP) + (mP - mQ) by ring,
    ENNReal.ofReal_add (sub_nonneg.mpr hxP) (sub_nonneg.mpr hmQP)]
  exact add_le_add le_rfl hdelta

/-- **Weighted John–Nirenberg inequality for `BMO(w)` on dyadic cubes (`ι → ℝ`)**. -/
theorem IsMuckenhouptOne.withDensity_dyadicCube_lt_enorm_sub_setAverage_div_le [Nonempty ι]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {w : (ι → ℝ) → ℝ≥0∞}
    (hw : IsMuckenhouptOne (volume : Measure (ι → ℝ)) w) {f : (ι → ℝ) → F}
    (hf : AEStronglyMeasurable f volume) (q₀ : ℤ × (ι → ℤ)) (lam : ℝ) :
    (volume.withDensity w)
        {x ∈ TauCeti.dyadicCube q₀.1 q₀.2 |
          ENNReal.ofReal lam <
            ‖f x - ⨍ z in TauCeti.dyadicCube q₀.1 q₀.2, f z ∂volume‖ₑ / w x} ≤
      ENNReal.ofReal (Real.exp 1) * (volume.withDensity w) (TauCeti.dyadicCube q₀.1 q₀.2) *
        ENNReal.ofReal (Real.exp (-(lam / (2 ^ Fintype.card ι * Real.exp 1 *
          (muckenhouptOneConst (volume : Measure (ι → ℝ)) w).toReal *
          (weightedBMOSeminorm w f volume).toReal)))) := by
  refine withDensity_dyadicCube_div_gt_le_exp hw
    (fun q x ↦ ‖f x - ⨍ z in TauCeti.dyadicCube q.1 q.2, f z ∂volume‖ₑ)
    (fun _ _ ↦ (hf.restrict.sub aestronglyMeasurable_const).eNorm) (fun q _ ↦ ?_)
    (fun _ _ p q _ _ ↦ .of_forall fun x ↦ ?_) lam
  · have hae := dyadicCube_ae_eq_ball q.1 q.2
    rw [setAverage_congr hae, setLIntegral_congr hae,
      measure_congr (hae.filter_mono (withDensity_absolutelyContinuous volume w).ae_le)]
    exact ball_le_weightedBMOSeminorm w f volume _ _
  · have htri : ‖f x - ⨍ z in TauCeti.dyadicCube q.1 q.2, f z ∂volume‖ₑ ≤
        ‖f x - ⨍ z in TauCeti.dyadicCube p.1 p.2, f z ∂volume‖ₑ +
          ‖(⨍ z in TauCeti.dyadicCube p.1 p.2, f z ∂volume) -
            ⨍ z in TauCeti.dyadicCube q.1 q.2, f z ∂volume‖ₑ := by
      simpa only [eDist_eq_eNorm_sub] using edist_triangle (f x) _ _
    exact htri.trans (add_le_add le_rfl (TauCeti.enorm_setAverage_sub_le_setLAverage hf.restrict
      (TauCeti.volume_dyadicCube_pos p.1 p.2).ne' (TauCeti.volume_dyadicCube_ne_top p.1 p.2) _))

end StoppingTime

end MeasureTheory

end
