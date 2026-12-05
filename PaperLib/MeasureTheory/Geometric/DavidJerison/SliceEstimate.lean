/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.MeasureTheory.Geometric.DavidJerison.Cylinder
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Horizontal Slice Transition Bound and $L^1$-Lipschitz Vertical Profiles

This module establishes the horizontal slice transition bound and $L^1$-Lipschitz vertical profile
estimates for the David--Jerison theorem (1990) under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. Horizontal volume fraction `PaperLib.MeasureTheory.horizVolFrac`, transition threshold
   `PaperLib.MeasureTheory.sliceDelta`, transition height set
   `PaperLib.MeasureTheory.transHeights`, and slice Lipschitz constant
   `PaperLib.MeasureTheory.sliceLipConst`.
2. Borel measurability and linear measure bound for the transition height set
   (`PaperLib.MeasureTheory.measurableSet_transHeights`,
   `PaperLib.MeasureTheory.volume_transHeights_le`).
3. Vertical profile `PaperLib.MeasureTheory.verticalProfile`, dyadic scale persistence
   (`PaperLib.MeasureTheory.verticalProfile_eq_one_of_gt`,
   `PaperLib.MeasureTheory.verticalProfile_eq_zero_of_lt`), and the $L^1$-Lipschitz estimate
   between vertical profiles over `goodBaseSet`
   (`PaperLib.MeasureTheory.integral_abs_verticalProfile_sub_le`).

## Main definitions

- `PaperLib.MeasureTheory.horizVolFrac`, `PaperLib.MeasureTheory.sliceDelta`,
  `PaperLib.MeasureTheory.transHeights`, `PaperLib.MeasureTheory.sliceLipConst`
- `PaperLib.MeasureTheory.verticalProfile`

## Main results

- `PaperLib.MeasureTheory.measurableSet_transHeights`,
  `PaperLib.MeasureTheory.volume_transHeights_le`
- `PaperLib.MeasureTheory.verticalProfile_eq_one_of_gt`,
  `PaperLib.MeasureTheory.verticalProfile_eq_zero_of_lt`
- `PaperLib.MeasureTheory.integral_abs_verticalProfile_sub_le`

## References

- G. David and D. Jerison, "Lipschitz approximation to hypersurfaces, harmonic measure, and
  singular integrals", *Indiana Univ. Math. J.* **39** (1990), no. 3, 831–845.
- G. David and S. Semmes, *Analysis of and on Uniformly Rectifiable Sets*, Mathematical Surveys
  and Monographs **38**, American Mathematical Society (1993), `doi:10.1090/surv/038`.
-/

public section

open Filter MeasureTheory Module Metric Set
open scoped ENNReal NNReal

namespace PaperLib.MeasureTheory

/-! ### Horizontal Volume Fractions and Transition Height Sets -/

section SliceDefs

/-- Horizontal volume fraction `θ_{u, r}(t) = volume.real (Ω'_t ∩ ball u r) / (ωₙ rⁿ)`. -/
noncomputable def horizVolFrac (n : ℕ) (Ω' : Set (EuclideanSpace ℝ (Fin (n + 1))))
    (u : EuclideanSpace ℝ (Fin n)) (r t : ℝ) : ℝ :=
  volume.real ({w : EuclideanSpace ℝ (Fin n) | euclidPair n w t ∈ Ω'} ∩ Metric.ball u r) /
    (euclidUnitBallVol n * r ^ n)

/-- Transition threshold `δ = 2 ^ (- (n : ℝ) - 2) = (1 / 2) ^ (n + 2)`. -/
noncomputable def sliceDelta (n : ℕ) : ℝ :=
  (1 / 2 : ℝ) ^ (n + 2)

/-- Positivity of `sliceDelta n`. -/
theorem sliceDelta_pos (n : ℕ) : 0 < sliceDelta n := by
  dsimp [sliceDelta]; positivity

/-- Exact scaling `2 ^ n * sliceDelta n = 1 / 4`. -/
theorem two_pow_mul_sliceDelta (n : ℕ) : (2 : ℝ) ^ n * sliceDelta n = 1 / 4 := by
  dsimp [sliceDelta]
  rw [pow_add, one_div, inv_pow, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
  norm_num

/-- For `1 ≤ n`, `sliceDelta n ≤ 1 / 8`. -/
theorem sliceDelta_le_eighth {n : ℕ} (hn : 1 ≤ n) : sliceDelta n ≤ 1 / 8 := by
  dsimp [sliceDelta]
  have hpow : (1 / 2 : ℝ) ^ (n + 2) ≤ (1 / 2 : ℝ) ^ 3 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  linarith

/-- Transition height set `T_δ(u, r) = {t ∈ I₀ | δ ≤ θ_{u,r}(t) ≤ 1 - δ}`. -/
def transHeights (n : ℕ) (Ω' : Set (EuclideanSpace ℝ (Fin (n + 1)))) (I₀ : Set ℝ)
    (u : EuclideanSpace ℝ (Fin n)) (r : ℝ) : Set ℝ :=
  {t ∈ I₀ | sliceDelta n ≤ horizVolFrac n Ω' u r t ∧ horizVolFrac n Ω' u r t ≤ 1 - sliceDelta n}

/-- Slice Lipschitz constant `M₀ = 2 ^ (n + 1) * αₙ * K / (δ² * ωₙ)`. -/
noncomputable def sliceLipConst (n : ℕ) (K : ℝ) : ℝ :=
  2 ^ (n + 1) * euclidHaarRatio n * K / ((sliceDelta n) ^ 2 * euclidUnitBallVol n)

/-- Positivity of `sliceLipConst n K` when `0 < K`. -/
theorem sliceLipConst_pos (n : ℕ) {K : ℝ} (hK : 0 < K) : 0 < sliceLipConst n K := by
  have h1 := euclidHaarRatio_pos n
  have h2 := sliceDelta_pos n
  have h3 := euclidUnitBallVol_pos n
  dsimp [sliceLipConst]
  positivity

/-- Measurability of `t ↦ horizVolFrac n Ω' u r t` when `Ω'` is open. -/
@[fun_prop]
theorem measurable_horizVolFrac {n : ℕ} {Ω' : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hΩ' : IsOpen Ω') (u : EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    Measurable (horizVolFrac n Ω' u r) := by
  let S : Set (ℝ × EuclideanSpace ℝ (Fin n)) :=
    {p | euclidPair n p.2 p.1 ∈ Ω' ∧ p.2 ∈ Metric.ball u r}
  have hS_open : IsOpen S :=
    IsOpen.and
      (hΩ'.preimage ((continuous_euclidPair n).comp (continuous_snd.prodMk continuous_fst)))
      (Metric.isOpen_ball.preimage continuous_snd)
  have hmeas_vol : Measurable fun t : ℝ ↦
      (volume : Measure (EuclideanSpace ℝ (Fin n))).real (Prod.mk t ⁻¹' S) :=
    (measurable_measure_prodMk_left hS_open.measurableSet).ennreal_toReal
  have heq : horizVolFrac n Ω' u r = fun t ↦
      (volume : Measure (EuclideanSpace ℝ (Fin n))).real (Prod.mk t ⁻¹' S) /
        (euclidUnitBallVol n * r ^ n) :=
    funext fun _ ↦ rfl
  rw [heq]
  exact hmeas_vol.div_const _

/-- Borel measurability of `transHeights n Ω' I₀ u r` when `I₀` is measurable and `Ω'` is open. -/
@[measurability]
theorem measurableSet_transHeights {n : ℕ} {Ω' : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hΩ' : IsOpen Ω') {I₀ : Set ℝ} (hI₀ : MeasurableSet I₀)
    (u : EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    MeasurableSet (transHeights n Ω' I₀ u r) := by
  have hm := measurable_horizVolFrac hΩ' u r
  exact hI₀.inter (hm measurableSet_Ici |>.inter (hm measurableSet_Iic))

end SliceDefs

/-! ### Horizontal Slice Transition Bound -/

section SliceBound

private theorem volume_inter_ball_le {n : ℕ} {Ω' : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (u : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 < r) (t : ℝ) :
    volume.real ({w : EuclideanSpace ℝ (Fin n) | euclidPair n w t ∈ Ω'} ∩ Metric.ball u r) ≤
      euclidUnitBallVol n * r ^ n := by
  have hlt_top : volume (Metric.ball u r) ≠ ⊤ := measure_ball_lt_top.ne
  have hsub := measureReal_mono (Set.inter_subset_right :
    {w : EuclideanSpace ℝ (Fin n) | euclidPair n w t ∈ Ω'} ∩ Metric.ball u r ⊆ Metric.ball u r)
    hlt_top
  have hω := euclidUnitBallVol_pos n
  have hvol : volume.real (Metric.ball u r) = euclidUnitBallVol n * r ^ n := by
    rw [measureReal_def, euclideanSpace_volume_ball n u hr, ENNReal.toReal_ofReal (by positivity)]
  exact hsub.trans_eq hvol

/-- For any `t`, `0 ≤ horizVolFrac n Ω' u r t ≤ 1` when `0 < r`. -/
theorem horizVolFrac_mem_Icc {n : ℕ} {Ω' : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (u : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 < r) (t : ℝ) :
    horizVolFrac n Ω' u r t ∈ Set.Icc 0 1 := by
  have hden : 0 < euclidUnitBallVol n * r ^ n := by
    have := euclidUnitBallVol_pos n
    positivity
  refine ⟨div_nonneg ENNReal.toReal_nonneg hden.le, ?_⟩
  rw [horizVolFrac, div_le_one hden]
  exact volume_inter_ball_le u hr t

private theorem exists_linearIsometryEquiv_eLast_eq {m : ℕ}
    (v : EuclideanSpace ℝ (Fin (m + 1))) (hv : ‖v‖ = 1) :
    ∃ T : EuclideanSpace ℝ (Fin (m + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (m + 1)),
      T (eLast m) = v := by
  let s : Set (Fin (m + 1)) := {Fin.last m}
  let vFull : Fin (m + 1) → EuclideanSpace ℝ (Fin (m + 1)) := fun _ ↦ v
  have hv_ortho : Orthonormal ℝ (s.domRestrict vFull) := by
    rw [orthonormal_iff_ite]
    have hs_eq : ∀ a b : s, a = b := fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ by
      simp only [s, Set.mem_singleton_iff] at ha hb
      exact Subtype.ext (ha.trans hb.symm)
    intro a b
    simp only [hs_eq a b, ↓reduceIte, Set.domRestrict_apply, vFull]
    rw [real_inner_self_eq_norm_sq, hv, one_pow]
  have hfinrank : Module.finrank ℝ (EuclideanSpace ℝ (Fin (m + 1))) =
      Fintype.card (Fin (m + 1)) := by simp
  obtain ⟨bh, hbh⟩ := hv_ortho.exists_orthonormalBasis_extension_of_card_eq hfinrank
  have hbh_last : bh (Fin.last m) = v := hbh (Fin.last m) (Set.mem_singleton _)
  refine ⟨bh.repr.symm, ?_⟩
  change bh.repr.symm (EuclideanSpace.single (Fin.last m) 1) = v
  rw [← hbh_last]
  exact bh.repr_symm_single (Fin.last m)

private def sliceTripleSet (m : ℕ) (Ω' : Set (EuclideanSpace ℝ (Fin (m + 2))))
    (Tset : Set ℝ) (u : EuclideanSpace ℝ (Fin (m + 1))) (r : ℝ) :
    Set (ℝ × EuclideanSpace ℝ (Fin (m + 1)) × EuclideanSpace ℝ (Fin (m + 1))) :=
  {q | q.1 ∈ Tset} ∩
    ({q | euclidPair (m + 1) q.2.1 q.1 ∈ Ω'} ∩ {q | q.2.1 ∈ Metric.ball u r}) ∩
    ({q | q.2.2 ∈ Metric.ball 0 (2 * r)} ∩
      ({q | q.2.1 + q.2.2 ∈ Metric.ball u r} \
        {q | euclidPair (m + 1) (q.2.1 + q.2.2) q.1 ∈ Ω'}))

private theorem measurableSet_sliceTripleSet (m : ℕ)
    {Ω' : Set (EuclideanSpace ℝ (Fin (m + 2)))} (hΩ' : IsOpen Ω')
    {Tset : Set ℝ} (hT : MeasurableSet Tset) (u : EuclideanSpace ℝ (Fin (m + 1))) (r : ℝ) :
    MeasurableSet (sliceTripleSet m Ω' Tset u r) := by
  have h1 : MeasurableSet {q : ℝ × EuclideanSpace ℝ (Fin (m + 1)) ×
      EuclideanSpace ℝ (Fin (m + 1)) | q.1 ∈ Tset} := hT.preimage measurable_fst
  have h2 : MeasurableSet {q : ℝ × EuclideanSpace ℝ (Fin (m + 1)) ×
      EuclideanSpace ℝ (Fin (m + 1)) | euclidPair (m + 1) q.2.1 q.1 ∈ Ω'} :=
    hΩ'.measurableSet.preimage
      (((continuous_euclidPair (m + 1)).comp
        (continuous_snd.fst.prodMk continuous_fst)).measurable)
  have h3 : MeasurableSet {q : ℝ × EuclideanSpace ℝ (Fin (m + 1)) ×
      EuclideanSpace ℝ (Fin (m + 1)) | q.2.1 ∈ Metric.ball u r} :=
    Metric.isOpen_ball.measurableSet.preimage continuous_snd.fst.measurable
  have h4 : MeasurableSet {q : ℝ × EuclideanSpace ℝ (Fin (m + 1)) ×
      EuclideanSpace ℝ (Fin (m + 1)) |
      q.2.2 ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (2 * r)} :=
    Metric.isOpen_ball.measurableSet.preimage continuous_snd.snd.measurable
  have h5 : MeasurableSet {q : ℝ × EuclideanSpace ℝ (Fin (m + 1)) ×
      EuclideanSpace ℝ (Fin (m + 1)) | q.2.1 + q.2.2 ∈ Metric.ball u r} :=
    Metric.isOpen_ball.measurableSet.preimage
      ((continuous_snd.fst.add continuous_snd.snd).measurable)
  have h6 : MeasurableSet {q : ℝ × EuclideanSpace ℝ (Fin (m + 1)) ×
      EuclideanSpace ℝ (Fin (m + 1)) | euclidPair (m + 1) (q.2.1 + q.2.2) q.1 ∈ Ω'} :=
    hΩ'.measurableSet.preimage
      (((continuous_euclidPair (m + 1)).comp
        ((continuous_snd.fst.add continuous_snd.snd).prodMk continuous_fst)).measurable)
  exact (h1.inter (h2.inter h3)).inter (h4.inter (h5.diff h6))

private noncomputable def sliceTripleFun (m : ℕ) (Ω' : Set (EuclideanSpace ℝ (Fin (m + 2))))
    (Tset : Set ℝ) (u : EuclideanSpace ℝ (Fin (m + 1))) (r : ℝ) :
    ℝ × EuclideanSpace ℝ (Fin (m + 1)) × EuclideanSpace ℝ (Fin (m + 1)) → ℝ≥0∞ :=
  (sliceTripleSet m Ω' Tset u r).indicator (fun _ ↦ 1)

private theorem sliceTripleFun_eq_one_of_mem {m : ℕ}
    {Ω' : Set (EuclideanSpace ℝ (Fin (m + 2)))} {Tset : Set ℝ}
    {u : EuclideanSpace ℝ (Fin (m + 1))} {r : ℝ} {t : ℝ}
    {x h : EuclideanSpace ℝ (Fin (m + 1))}
    (ht : t ∈ Tset) (hx : euclidPair (m + 1) x t ∈ Ω' ∧ x ∈ Metric.ball u r)
    (hh : h ∈ Metric.ball 0 (2 * r))
    (hy : x + h ∈ Metric.ball u r ∧ euclidPair (m + 1) (x + h) t ∉ Ω') :
    sliceTripleFun m Ω' Tset u r (t, x, h) = 1 :=
  Set.indicator_of_mem
    (show (t, x, h) ∈ sliceTripleSet m Ω' Tset u r from ⟨⟨ht, hx⟩, hh, hy⟩) _

private theorem sliceTripleFun_eq_zero_of_notMem {m : ℕ}
    {Ω' : Set (EuclideanSpace ℝ (Fin (m + 2)))} {Tset : Set ℝ}
    {u : EuclideanSpace ℝ (Fin (m + 1))} {r : ℝ} {t : ℝ}
    {x h : EuclideanSpace ℝ (Fin (m + 1))}
    (hnot : ¬(t ∈ Tset ∧ (euclidPair (m + 1) x t ∈ Ω' ∧ x ∈ Metric.ball u r) ∧
      h ∈ Metric.ball 0 (2 * r) ∧
      (x + h ∈ Metric.ball u r ∧ euclidPair (m + 1) (x + h) t ∉ Ω'))) :
    sliceTripleFun m Ω' Tset u r (t, x, h) = 0 :=
  Set.indicator_of_notMem
    (show (t, x, h) ∉ sliceTripleSet m Ω' Tset u r from
      fun hm ↦ hnot ⟨hm.1.1, hm.1.2, hm.2.1, hm.2.2⟩) _

private theorem slice_lintegral_lower (m : ℕ)
    {Ω' : Set (EuclideanSpace ℝ (Fin (m + 2)))} (hΩ' : IsOpen Ω')
    (I₀ : Set ℝ) (hI₀ : MeasurableSet I₀) (u : EuclideanSpace ℝ (Fin (m + 1)))
    {r : ℝ} (hr : 0 < r) :
    let Tset := transHeights (m + 1) Ω' I₀ u r
    let F := sliceTripleFun m Ω' Tset u r
    volume Tset * ENNReal.ofReal ((sliceDelta (m + 1)) ^ 2 *
        (euclidUnitBallVol (m + 1) * r ^ (m + 1)) ^ 2) ≤
      ∫⁻ t, ∫⁻ x, ∫⁻ h, F (t, x, h) ∂volume ∂volume ∂volume := by
  classical
  intro Tset F
  have hT_meas : MeasurableSet Tset := measurableSet_transHeights hΩ' hI₀ u r
  have hω_pos : 0 < euclidUnitBallVol (m + 1) := euclidUnitBallVol_pos (m + 1)
  have hδ_pos : 0 < sliceDelta (m + 1) := sliceDelta_pos (m + 1)
  have hden_pos : 0 < euclidUnitBallVol (m + 1) * r ^ (m + 1) := by positivity
  let Aset : ℝ → Set (EuclideanSpace ℝ (Fin (m + 1))) := fun t ↦
    {w | euclidPair (m + 1) w t ∈ Ω'} ∩ Metric.ball u r
  let Cset : ℝ → Set (EuclideanSpace ℝ (Fin (m + 1))) := fun t ↦
    Metric.ball u r \ {w | euclidPair (m + 1) w t ∈ Ω'}
  have hA_open : ∀ t, IsOpen (Aset t) := fun t ↦
    (hΩ'.preimage ((continuous_euclidPair (m + 1)).comp
      (continuous_id.prodMk continuous_const))).inter Metric.isOpen_ball
  have hC_meas : ∀ t, MeasurableSet (Cset t) := fun t ↦
    Metric.isOpen_ball.measurableSet.diff
      (hΩ'.preimage ((continuous_euclidPair (m + 1)).comp
        (continuous_id.prodMk continuous_const))).measurableSet
  have hinner_val : ∀ (t : ℝ) (_ : t ∈ Tset) (x : EuclideanSpace ℝ (Fin (m + 1))),
      ∫⁻ h, F (t, x, h) = if x ∈ Aset t then volume (Cset t) else 0 := by
    intro t ht x
    by_cases hx : x ∈ Aset t
    · simp only [hx, ↓reduceIte]
      have hset : ∀ h, F (t, x, h) = (Cset t).indicator (fun _ ↦ (1 : ℝ≥0∞)) (x + h) := by
        intro h
        by_cases hC : x + h ∈ Cset t
        · have hdist : h ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (2 * r) := by
            have hx_ball : x ∈ Metric.ball u r := hx.2
            have hy_ball : x + h ∈ Metric.ball u r := hC.1
            rw [Metric.mem_ball, dist_eq_norm] at hx_ball hy_ball ⊢
            rw [sub_zero]
            calc ‖h‖ = ‖(x + h - u) - (x - u)‖ := by
                  rw [sub_sub_sub_cancel_right, add_sub_cancel_left]
              _ ≤ ‖x + h - u‖ + ‖x - u‖ := norm_sub_le _ _
              _ < r + r := add_lt_add hy_ball hx_ball
              _ = 2 * r := by ring
          rw [Set.indicator_of_mem hC]
          exact sliceTripleFun_eq_one_of_mem ht hx hdist hC
        · rw [Set.indicator_of_notMem hC]
          exact sliceTripleFun_eq_zero_of_notMem fun hm ↦ hC hm.2.2.2
      simp_rw [hset]
      rw [lintegral_add_left_eq_self ((Cset t).indicator fun _ ↦ (1 : ℝ≥0∞)) x,
        lintegral_indicator_const (hC_meas t), one_mul]
    · simp only [hx, ↓reduceIte]
      have hzero : ∀ h, F (t, x, h) = 0 := fun h ↦
        sliceTripleFun_eq_zero_of_notMem fun hm ↦ hx hm.2.1
      simp [hzero]
  have ht_term : ∀ t : ℝ,
      (∫⁻ x, ∫⁻ h, F (t, x, h)) =
        if t ∈ Tset then volume (Aset t) * volume (Cset t) else 0 := by
    intro t
    by_cases ht : t ∈ Tset
    · simp only [ht, ↓reduceIte]
      simp_rw [hinner_val t ht]
      have hA_ind : (fun x ↦ if x ∈ Aset t then volume (Cset t) else 0) =
          (Aset t).indicator (fun _ ↦ volume (Cset t)) := by
        ext x; simp [Set.indicator_apply]
      rw [hA_ind, lintegral_indicator_const (hA_open t).measurableSet]
      ring
    · simp only [ht, ↓reduceIte]
      have hzero : ∀ x h, F (t, x, h) = 0 := fun x h ↦
        sliceTripleFun_eq_zero_of_notMem fun hm ↦ ht hm.1
      simp [hzero]
  have hIcal_eq : (∫⁻ t, ∫⁻ x, ∫⁻ h, F (t, x, h)) =
      ∫⁻ t in Tset, volume (Aset t) * volume (Cset t) := by
    simp_rw [ht_term]
    have hT_ind : (fun t ↦ if t ∈ Tset then volume (Aset t) * volume (Cset t) else 0) =
        Tset.indicator (fun t ↦ volume (Aset t) * volume (Cset t)) := by
      ext t; simp [Set.indicator_apply]
    rw [hT_ind, ← lintegral_indicator hT_meas]
  rw [hIcal_eq]
  have hpt_ge : ∀ t ∈ Tset,
      ENNReal.ofReal ((sliceDelta (m + 1)) ^ 2 *
        (euclidUnitBallVol (m + 1) * r ^ (m + 1)) ^ 2) ≤
        volume (Aset t) * volume (Cset t) := by
    intro t ht
    have hA_fin : volume (Aset t) ≠ ⊤ :=
      ((measure_mono Set.inter_subset_right).trans_lt measure_ball_lt_top).ne
    have hC_fin : volume (Cset t) ≠ ⊤ :=
      ((measure_mono Set.sdiff_subset).trans_lt measure_ball_lt_top).ne
    have hS_meas :
        MeasurableSet {w : EuclideanSpace ℝ (Fin (m + 1)) | euclidPair (m + 1) w t ∈ Ω'} :=
      (hΩ'.preimage ((continuous_euclidPair (m + 1)).comp
        (continuous_id.prodMk continuous_const))).measurableSet
    have hball_eq : volume (Aset t) + volume (Cset t) =
        ENNReal.ofReal (euclidUnitBallVol (m + 1) * r ^ (m + 1)) := by
      rw [← euclideanSpace_volume_ball (m + 1) u hr]
      have hinter_eq : Aset t = Metric.ball u r ∩ {w | euclidPair (m + 1) w t ∈ Ω'} :=
        Set.inter_comm _ _
      have hdiff_eq : Cset t = Metric.ball u r \ {w | euclidPair (m + 1) w t ∈ Ω'} := rfl
      rw [hinter_eq, hdiff_eq]
      exact measure_inter_add_sdiff (Metric.ball u r) hS_meas
    have hA_lo : sliceDelta (m + 1) * (euclidUnitBallVol (m + 1) * r ^ (m + 1)) ≤
        volume.real (Aset t) := by
      have ht1 := ht.2.1
      rw [horizVolFrac, le_div_iff₀ hden_pos] at ht1
      exact ht1
    have hA_hi : volume.real (Aset t) ≤
        (1 - sliceDelta (m + 1)) * (euclidUnitBallVol (m + 1) * r ^ (m + 1)) := by
      have ht2 := ht.2.2
      rw [horizVolFrac, div_le_iff₀ hden_pos] at ht2
      exact ht2
    have hC_lo : sliceDelta (m + 1) * (euclidUnitBallVol (m + 1) * r ^ (m + 1)) ≤
        volume.real (Cset t) := by
      have hsum_real : volume.real (Aset t) + volume.real (Cset t) =
          euclidUnitBallVol (m + 1) * r ^ (m + 1) := by
        have := congrArg ENNReal.toReal hball_eq
        rw [ENNReal.toReal_add hA_fin hC_fin, ENNReal.toReal_ofReal hden_pos.le] at this
        exact this
      linarith
    have hA_enn : ENNReal.ofReal (sliceDelta (m + 1) *
          (euclidUnitBallVol (m + 1) * r ^ (m + 1))) ≤ volume (Aset t) := by
      rw [← ENNReal.ofReal_toReal hA_fin]
      exact ENNReal.ofReal_le_ofReal hA_lo
    have hC_enn : ENNReal.ofReal (sliceDelta (m + 1) *
          (euclidUnitBallVol (m + 1) * r ^ (m + 1))) ≤ volume (Cset t) := by
      rw [← ENNReal.ofReal_toReal hC_fin]
      exact ENNReal.ofReal_le_ofReal hC_lo
    calc
      ENNReal.ofReal ((sliceDelta (m + 1)) ^ 2 *
          (euclidUnitBallVol (m + 1) * r ^ (m + 1)) ^ 2)
          = ENNReal.ofReal (sliceDelta (m + 1) * (euclidUnitBallVol (m + 1) * r ^ (m + 1))) *
              ENNReal.ofReal (sliceDelta (m + 1) * (euclidUnitBallVol (m + 1) * r ^ (m + 1))) := by
            rw [← ENNReal.ofReal_mul (by positivity)]
            congr 1; ring
      _ ≤ volume (Aset t) * volume (Cset t) := mul_le_mul' hA_enn hC_enn
  calc
    volume Tset * ENNReal.ofReal ((sliceDelta (m + 1)) ^ 2 *
        (euclidUnitBallVol (m + 1) * r ^ (m + 1)) ^ 2)
        = ∫⁻ _ in Tset, ENNReal.ofReal ((sliceDelta (m + 1)) ^ 2 *
            (euclidUnitBallVol (m + 1) * r ^ (m + 1)) ^ 2) := by
          rw [setLIntegral_const]; ring
    _ ≤ ∫⁻ t in Tset, volume (Aset t) * volume (Cset t) :=
          setLIntegral_mono_ae' hT_meas (ae_of_all _ fun t ht ↦ hpt_ge t ht)

private theorem slice_lintegral_upper_dir (m : ℕ) {K : ℝ}
    {Ω' : Set (EuclideanSpace ℝ (Fin (m + 2)))} (hΩ' : IsOpen Ω')
    (I₀ : Set ℝ) {u : EuclideanSpace ℝ (Fin (m + 1))} {r : ℝ} (hr : 0 < r)
    (hT_sub : transHeights (m + 1) Ω' I₀ u r ⊆ I₀)
    (hT_meas : MeasurableSet (transHeights (m + 1) Ω' I₀ u r))
    {Kcomp : Set (EuclideanSpace ℝ (Fin (m + 2)))} (hKcomp_compact : IsCompact Kcomp)
    (hKcomp_haus : μH[((m + 1 : ℕ) : ℝ)] Kcomp ≤ ENNReal.ofReal (K * r ^ (m + 1)))
    (hKcomp_mem : ∀ p ∈ frontier Ω',
      euclidProj (m + 1) p ∈ Metric.closedBall u r → p (Fin.last (m + 1)) ∈ I₀ → p ∈ Kcomp)
    {h : EuclideanSpace ℝ (Fin (m + 1))} (hh_ne : h ≠ 0) :
    let Tset := transHeights (m + 1) Ω' I₀ u r
    let F := sliceTripleFun m Ω' Tset u r
    ∫⁻ t, ∫⁻ x, F (t, x, h) ≤
      ENNReal.ofReal (2 * r * (euclidHaarRatio (m + 1) * K * r ^ (m + 1))) := by
  classical
  intro Tset F
  have hF_meas : Measurable F :=
    measurable_const.indicator (measurableSet_sliceTripleSet m hΩ' hT_meas u r)
  have hnorm_pos : 0 < ‖h‖ := norm_pos_iff.mpr hh_ne
  let θh : EuclideanSpace ℝ (Fin (m + 1)) := (‖h‖⁻¹) • h
  have hθ_norm : ‖θh‖ = 1 := by simp [θh, norm_smul, inv_mul_cancel₀ hnorm_pos.ne']
  obtain ⟨Th, hTh_eLast⟩ := exists_linearIsometryEquiv_eLast_eq θh hθ_norm
  have hTh_pres : MeasurePreserving Th volume volume := Th.measurePreserving
  let Φh : EuclideanSpace ℝ (Fin m) × ℝ → EuclideanSpace ℝ (Fin (m + 1)) :=
    fun p ↦ Th (euclidPair m p.1 p.2)
  have hΦh_pres : MeasurePreserving Φh (volume.prod volume) volume :=
    hTh_pres.comp (measurePreserving_euclidPair m)
  let Ph : EuclideanSpace ℝ (Fin (m + 2)) → EuclideanSpace ℝ (Fin (m + 1)) :=
    fun x ↦ euclidPair m (euclidProj m (Th.symm (euclidProj (m + 1) x))) (x (Fin.last (m + 1)))
  have hPh_lip : LipschitzWith 1 Ph := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
    have hsq : ‖Ph x - Ph y‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
      have hsub_eq : Ph x - Ph y =
          euclidPair m (euclidProj m (Th.symm (euclidProj (m + 1) (x - y))))
            ((x - y) (Fin.last (m + 1))) := by
        dsimp [Ph]
        rw [← euclidPair_sub, ← map_sub, ← map_sub, ← map_sub]
      rw [hsub_eq, norm_sq_euclidPair]
      have h1 : ‖euclidProj m (Th.symm (euclidProj (m + 1) (x - y)))‖ ^ 2 ≤
          ‖euclidProj (m + 1) (x - y)‖ ^ 2 := by
        calc ‖euclidProj m (Th.symm (euclidProj (m + 1) (x - y)))‖ ^ 2
            ≤ ‖Th.symm (euclidProj (m + 1) (x - y))‖ ^ 2 := by
              gcongr; exact norm_euclidProj_le m _
          _ = ‖euclidProj (m + 1) (x - y)‖ ^ 2 := by rw [Th.symm.norm_map]
      have h2 : ‖x - y‖ ^ 2 =
          ‖euclidProj (m + 1) (x - y)‖ ^ 2 + ((x - y) (Fin.last (m + 1))) ^ 2 := by
        conv_lhs => rw [← euclidPair_eta (m + 1) (x - y), norm_sq_euclidPair]
      linarith only [h1, h2]
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  let PK : Set (EuclideanSpace ℝ (Fin (m + 1))) := Ph '' Kcomp
  have hPK_compact : IsCompact PK := hKcomp_compact.image hPh_lip.continuous
  have hPK_meas : MeasurableSet PK := hPK_compact.isClosed.measurableSet
  have hPK_vol : volume PK ≤ ENNReal.ofReal (euclidHaarRatio (m + 1) * K * r ^ (m + 1)) := by
    rw [euclideanSpace_volume_apply (m + 1) PK]
    have hhaus :=
      hPh_lip.hausdorffMeasure_image_le (by positivity : (0 : ℝ) ≤ (m + 1 : ℕ)) Kcomp
    simp only [ENNReal.coe_one, ENNReal.one_rpow, one_mul] at hhaus
    calc
      ENNReal.ofReal (euclidHaarRatio (m + 1)) * μH[((m + 1 : ℕ) : ℝ)] PK
          ≤ ENNReal.ofReal (euclidHaarRatio (m + 1)) * μH[((m + 1 : ℕ) : ℝ)] Kcomp :=
            mul_le_mul_of_nonneg_left hhaus zero_le
      _ ≤ ENNReal.ofReal (euclidHaarRatio (m + 1)) * ENNReal.ofReal (K * r ^ (m + 1)) :=
            mul_le_mul_of_nonneg_left hKcomp_haus zero_le
      _ = ENNReal.ofReal (euclidHaarRatio (m + 1) * K * r ^ (m + 1)) := by
            rw [← ENNReal.ofReal_mul (euclidHaarRatio_pos (m + 1)).le, mul_assoc]
  let zu := euclidProj m (Th.symm u)
  let su : ℝ := (Th.symm u) (Fin.last m)
  have hu_eq : u = Th (euclidPair m zu su) := by
    have h1 : Th.symm u = euclidPair m zu su := (euclidPair_eta m (Th.symm u)).symm
    calc u = Th (Th.symm u) := (Th.apply_symm_apply u).symm
      _ = Th (euclidPair m zu su) := by rw [h1]
  have hpt_ind : ∀ (t : ℝ) (z : EuclideanSpace ℝ (Fin m)) (s : ℝ),
      F (t, Φh (z, s), h) ≤
        (if s ∈ Set.Ioo (su - r) (su + r) ∧ euclidPair m z t ∈ PK then (1 : ℝ≥0∞) else 0) := by
    intro t z s
    dsimp only [F]
    by_cases hcond : t ∈ Tset ∧ (euclidPair (m + 1) (Φh (z, s)) t ∈ Ω' ∧
        Φh (z, s) ∈ Metric.ball u r) ∧
        h ∈ Metric.ball 0 (2 * r) ∧
        (Φh (z, s) + h ∈ Metric.ball u r ∧ euclidPair (m + 1) (Φh (z, s) + h) t ∉ Ω')
    · rw [sliceTripleFun_eq_one_of_mem hcond.1 hcond.2.1 hcond.2.2.1 hcond.2.2.2]
      have hs_mem : s ∈ Set.Ioo (su - r) (su + r) := by
        have hx_ball := hcond.2.1.2
        rw [Metric.mem_ball, dist_eq_norm, hu_eq] at hx_ball
        have hdiff : Φh (z, s) - Th (euclidPair m zu su) =
            Th (euclidPair m (z - zu) (s - su)) := by
          dsimp [Φh]
          rw [← map_sub, ← euclidPair_sub]
        rw [hdiff, Th.norm_map] at hx_ball
        have hsq : |s - su| ^ 2 < r ^ 2 := by
          have h1 : (s - su) ^ 2 ≤ ‖euclidPair m (z - zu) (s - su)‖ ^ 2 := by
            rw [norm_sq_euclidPair]
            exact le_add_of_nonneg_left (sq_nonneg _)
          have h2 : ‖euclidPair m (z - zu) (s - su)‖ ^ 2 < r ^ 2 :=
            sq_lt_sq' (by linarith [norm_nonneg (euclidPair m (z - zu) (s - su))]) hx_ball
          rw [sq_abs]
          exact h1.trans_lt h2
        have habs : |s - su| < r := (sq_lt_sq₀ (abs_nonneg _) hr.le).mp hsq
        rw [abs_lt] at habs
        exact ⟨by linarith, by linarith⟩
      have hz_mem : euclidPair m z t ∈ PK := by
        let γ : ℝ → EuclideanSpace ℝ (Fin (m + 2)) :=
          fun lam ↦ euclidPair (m + 1) (Φh (z, s) + lam • h) t
        have hγ_cont : Continuous γ :=
          (continuous_euclidPair (m + 1)).comp
            ((continuous_const.add (continuous_id.smul continuous_const)).prodMk continuous_const)
        let Lset : Set ℝ := {lam ∈ Set.Icc (0 : ℝ) 1 | γ lam ∈ Ω'}
        have h0_mem : (0 : ℝ) ∈ Lset := ⟨⟨le_rfl, zero_le_one⟩, by
          simpa [γ] using hcond.2.1.1⟩
        have hL_bdd : BddAbove Lset := ⟨1, fun _ hl ↦ hl.1.2⟩
        let lamStar : ℝ := sSup Lset
        have hlam_Icc : lamStar ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨le_csSup hL_bdd h0_mem, csSup_le ⟨0, h0_mem⟩ fun _ hl ↦ hl.1.2⟩
        have hγ_fr : γ lamStar ∈ frontier Ω' := by
          rw [hΩ'.frontier_eq]
          refine ⟨?_, ?_⟩
          · rw [mem_closure_iff_nhds]
            intro U hU
            obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.mem_nhds_iff.mp (hγ_cont.continuousAt hU)
            obtain ⟨lam, hlam_mem, hlam_lt⟩ :=
              exists_lt_of_lt_csSup ⟨0, h0_mem⟩ (by linarith : lamStar - δ < lamStar)
            have hlam_le : lam ≤ lamStar := le_csSup hL_bdd hlam_mem
            have hdist : dist lam lamStar < δ := by
              rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hlam_le), neg_sub]
              linarith
            exact ⟨γ lam, hδ_ball hdist, hlam_mem.2⟩
          · intro h_in_open
            have h1_not : γ 1 ∉ Ω' := by simpa [γ] using hcond.2.2.2.2
            have hlam_lt1 : lamStar < 1 := lt_of_le_of_ne hlam_Icc.2 fun heq ↦ by
              rw [heq] at h_in_open
              exact h1_not h_in_open
            obtain ⟨δ, hδ_pos, hδ_ball⟩ :=
              Metric.mem_nhds_iff.mp (hγ_cont.continuousAt (hΩ'.mem_nhds h_in_open))
            let lam' := min 1 (lamStar + δ / 2)
            have hlam'_le : lamStar ≤ lam' := le_min hlam_lt1.le (by linarith)
            have hlam'_mem : lam' ∈ Lset := by
              refine ⟨⟨hlam_Icc.1.trans hlam'_le, min_le_left _ _⟩, hδ_ball ?_⟩
              rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hlam'_le)]
              have : lam' ≤ lamStar + δ / 2 := min_le_right _ _
              linarith
            have hle_sup := le_csSup hL_bdd hlam'_mem
            have hlt_lam' : lamStar < lam' := lt_min hlam_lt1 (by linarith)
            linarith only [hle_sup, hlt_lam']
        have hconv_ball : Φh (z, s) + lamStar • h ∈ Metric.closedBall u r := by
          have h1 : Φh (z, s) ∈ Metric.ball u r := hcond.2.1.2
          have h2 : Φh (z, s) + h ∈ Metric.ball u r := hcond.2.2.2.1
          have hsplit : Φh (z, s) + lamStar • h - u =
              (1 - lamStar) • (Φh (z, s) - u) + lamStar • (Φh (z, s) + h - u) := by
            ext i; simp; ring
          rw [Metric.mem_closedBall, dist_eq_norm, hsplit]
          rw [Metric.mem_ball, dist_eq_norm] at h1 h2
          calc
            ‖(1 - lamStar) • (Φh (z, s) - u) + lamStar • (Φh (z, s) + h - u)‖
                ≤ ‖(1 - lamStar) • (Φh (z, s) - u)‖ + ‖lamStar • (Φh (z, s) + h - u)‖ :=
                  norm_add_le _ _
            _ = (1 - lamStar) * ‖Φh (z, s) - u‖ + lamStar * ‖Φh (z, s) + h - u‖ := by
                  rw [norm_smul, norm_smul,
                    Real.norm_of_nonneg (sub_nonneg.mpr hlam_Icc.2),
                    Real.norm_of_nonneg hlam_Icc.1]
            _ ≤ (1 - lamStar) * r + lamStar * r := by
                  exact add_le_add
                    (mul_le_mul_of_nonneg_left h1.le (sub_nonneg.mpr hlam_Icc.2))
                    (mul_le_mul_of_nonneg_left h2.le hlam_Icc.1)
            _ = r := by ring
        have hγ_Kcomp : γ lamStar ∈ Kcomp := by
          refine hKcomp_mem (γ lamStar) hγ_fr ?_ ?_
          · dsimp [γ]; rwa [euclidProj_euclidPair]
          · dsimp [γ]; rw [euclidPair_last]; exact hT_sub hcond.1
        have hPh_eq : Ph (γ lamStar) = euclidPair m z t := by
          have hTh_vec : Th.symm (Φh (z, s) + lamStar • h) =
              euclidPair m z (s + lamStar * ‖h‖) := by
            have hh_eq : h = ‖h‖ • θh := by
              dsimp [θh]
              rw [smul_smul, mul_inv_cancel₀ hnorm_pos.ne', one_smul]
            calc Th.symm (Φh (z, s) + lamStar • h)
                = Th.symm (Th (euclidPair m z s)) +
                    lamStar • Th.symm (‖h‖ • θh) := by
                  dsimp [Φh]
                  rw [map_add, map_smul]
                  conv_lhs => rhs; rhs; rw [hh_eq]
              _ = euclidPair m z s + (lamStar * ‖h‖) • euclidPair m 0 1 := by
                  rw [← hTh_eLast, Th.symm_apply_apply, map_smul, Th.symm_apply_apply, smul_smul,
                    euclidPair_zero_one]
              _ = euclidPair m z (s + lamStar * ‖h‖) := by
                  rw [← euclidPair_smul, ← euclidPair_add, smul_zero, add_zero, mul_one]
          dsimp [Ph, γ]
          rw [euclidProj_euclidPair, euclidPair_last, hTh_vec, euclidProj_euclidPair]
        exact hPh_eq ▸ ⟨γ lamStar, hγ_Kcomp, rfl⟩
      simp only [hs_mem, hz_mem, and_self, ↓reduceIte, le_rfl]
    · rw [sliceTripleFun_eq_zero_of_notMem hcond]
      exact zero_le
  have hmeas_t : Measurable fun p : ℝ × EuclideanSpace ℝ (Fin m) ↦
      if euclidPair m p.2 p.1 ∈ PK then (1 : ℝ≥0∞) else 0 := by
    have heq : (fun p : ℝ × EuclideanSpace ℝ (Fin m) ↦
          if euclidPair m p.2 p.1 ∈ PK then (1 : ℝ≥0∞) else 0) =
        ({p : ℝ × EuclideanSpace ℝ (Fin m) | euclidPair m p.2 p.1 ∈ PK}).indicator (fun _ ↦ 1) := by
      ext p; simp [Set.indicator_apply]
    rw [heq]
    exact measurable_const.indicator (hPK_meas.preimage
      ((continuous_euclidPair m).comp (continuous_snd.prodMk continuous_fst)).measurable)
  have hmeas_s : Measurable fun s : ℝ ↦
      if s ∈ Set.Ioo (su - r) (su + r) then (1 : ℝ≥0∞) else 0 := by
    have heq : (fun s : ℝ ↦ if s ∈ Set.Ioo (su - r) (su + r) then (1 : ℝ≥0∞) else 0) =
        (Set.Ioo (su - r) (su + r)).indicator (fun _ ↦ 1) := by
      ext s; simp [Set.indicator_apply]
    rw [heq]
    exact measurable_const.indicator measurableSet_Ioo
  calc
    ∫⁻ t, ∫⁻ x, F (t, x, h)
        = ∫⁻ t, ∫⁻ p : EuclideanSpace ℝ (Fin m) × ℝ, F (t, Φh p, h) := by
          refine lintegral_congr fun t ↦ ?_
          symm
          exact hΦh_pres.lintegral_comp
            (hF_meas.comp (measurable_const.prodMk
              (measurable_id.prodMk measurable_const)))
    _ ≤ ∫⁻ t, ∫⁻ p : EuclideanSpace ℝ (Fin m) × ℝ,
          if p.2 ∈ Set.Ioo (su - r) (su + r) ∧ euclidPair m p.1 t ∈ PK then
            (1 : ℝ≥0∞) else 0 := by
          refine lintegral_mono fun t ↦ lintegral_mono fun p ↦ hpt_ind t p.1 p.2
    _ = (∫⁻ s, if s ∈ Set.Ioo (su - r) (su + r) then (1 : ℝ≥0∞) else 0) *
          (∫⁻ t, ∫⁻ z, if euclidPair m z t ∈ PK then (1 : ℝ≥0∞) else 0) := by
          have hsplit_fn : ∀ (t : ℝ) (z : EuclideanSpace ℝ (Fin m)) (s : ℝ),
              (if s ∈ Set.Ioo (su - r) (su + r) ∧ euclidPair m z t ∈ PK then
                (1 : ℝ≥0∞) else 0) =
              (if s ∈ Set.Ioo (su - r) (su + r) then (1 : ℝ≥0∞) else 0) *
                (if euclidPair m z t ∈ PK then (1 : ℝ≥0∞) else 0) := by
            intro t z s
            split_ifs <;> simp_all
          calc
            ∫⁻ t, ∫⁻ p : EuclideanSpace ℝ (Fin m) × ℝ,
                (if p.2 ∈ Set.Ioo (su - r) (su + r) ∧ euclidPair m p.1 t ∈ PK then
                  (1 : ℝ≥0∞) else 0)
                = ∫⁻ t, ∫⁻ z, ∫⁻ s,
                    (if s ∈ Set.Ioo (su - r) (su + r) then (1 : ℝ≥0∞) else 0) *
                      (if euclidPair m z t ∈ PK then (1 : ℝ≥0∞) else 0) := by
                    refine lintegral_congr fun t ↦ ?_
                    rw [Measure.volume_eq_prod, lintegral_prod]
                    · refine lintegral_congr fun z ↦ lintegral_congr fun s ↦ hsplit_fn t z s
                    · have hmeas_p : Measurable (fun p : EuclideanSpace ℝ (Fin m) × ℝ ↦
                          if p.2 ∈ Set.Ioo (su - r) (su + r) ∧ euclidPair m p.1 t ∈ PK then
                            (1 : ℝ≥0∞) else 0) := by
                        have heq : (fun p : EuclideanSpace ℝ (Fin m) × ℝ ↦
                              if p.2 ∈ Set.Ioo (su - r) (su + r) ∧ euclidPair m p.1 t ∈ PK then
                                (1 : ℝ≥0∞) else 0) =
                            (fun p ↦ (if p.2 ∈ Set.Ioo (su - r) (su + r) then (1 : ℝ≥0∞) else 0) *
                              (if euclidPair m p.1 t ∈ PK then (1 : ℝ≥0∞) else 0)) := by
                          ext p; exact hsplit_fn t p.1 p.2
                        rw [heq]
                        exact (hmeas_s.comp measurable_snd).mul
                          (hmeas_t.comp ((measurable_const (a := t)).prodMk measurable_fst))
                      exact hmeas_p.aemeasurable
            _ = ∫⁻ t, ∫⁻ z,
                    (∫⁻ s, if s ∈ Set.Ioo (su - r) (su + r) then (1 : ℝ≥0∞) else 0) *
                      (if euclidPair m z t ∈ PK then (1 : ℝ≥0∞) else 0) := by
                    refine lintegral_congr fun t ↦ lintegral_congr fun z ↦ ?_
                    exact lintegral_mul_const _ hmeas_s
            _ = (∫⁻ s, if s ∈ Set.Ioo (su - r) (su + r) then (1 : ℝ≥0∞) else 0) *
                    (∫⁻ t, ∫⁻ z, if euclidPair m z t ∈ PK then (1 : ℝ≥0∞) else 0) := by
                    have hmul1 : ∀ t, (∫⁻ z, (∫⁻ s, if s ∈ Set.Ioo (su - r) (su + r) then
                          (1 : ℝ≥0∞) else 0) *
                          (if euclidPair m z t ∈ PK then (1 : ℝ≥0∞) else 0)) =
                        (∫⁻ s, if s ∈ Set.Ioo (su - r) (su + r) then (1 : ℝ≥0∞) else 0) *
                          ∫⁻ z, if euclidPair m z t ∈ PK then (1 : ℝ≥0∞) else 0 := fun t ↦
                      lintegral_const_mul _ (hmeas_t.comp measurable_prodMk_left)
                    simp_rw [hmul1]
                    exact lintegral_const_mul _ hmeas_t.lintegral_prod_right'
    _ = volume (Set.Ioo (su - r) (su + r)) *
          ∫⁻ t, ∫⁻ z, if euclidPair m z t ∈ PK then (1 : ℝ≥0∞) else 0 := by
          congr 1
          have hs_ind : (fun s ↦ if s ∈ Set.Ioo (su - r) (su + r) then (1 : ℝ≥0∞) else 0) =
              (Set.Ioo (su - r) (su + r)).indicator (fun _ ↦ 1) := by
            ext s; simp [Set.indicator_apply]
          rw [hs_ind, lintegral_indicator_const measurableSet_Ioo, one_mul]
    _ = ENNReal.ofReal (2 * r) * volume PK := by
          congr 1
          · rw [Real.volume_Ioo]
            congr 1; ring
          · calc
              ∫⁻ t, ∫⁻ z, (if euclidPair m z t ∈ PK then (1 : ℝ≥0∞) else 0)
                  = ∫⁻ p : EuclideanSpace ℝ (Fin m) × ℝ,
                      if euclidPair m p.1 p.2 ∈ PK then (1 : ℝ≥0∞) else 0 := by
                    rw [Measure.volume_eq_prod]
                    exact (lintegral_prod_symm
                      (fun p : EuclideanSpace ℝ (Fin m) × ℝ ↦
                        if euclidPair m p.1 p.2 ∈ PK then (1 : ℝ≥0∞) else 0)
                      (measurable_const.indicator
                        (hPK_meas.preimage (continuous_euclidPair m).measurable)).aemeasurable
                      ).symm
              _ = ∫⁻ x : EuclideanSpace ℝ (Fin (m + 1)), if x ∈ PK then (1 : ℝ≥0∞) else 0 := by
                    exact (measurePreserving_euclidPair m).lintegral_comp
                      (measurable_const.indicator hPK_meas)
              _ = volume PK := by
                    have hPK_ind : (fun x ↦ if x ∈ PK then (1 : ℝ≥0∞) else 0) =
                        PK.indicator (fun _ ↦ 1) := by
                      ext x; simp [Set.indicator_apply]
                    rw [hPK_ind, lintegral_indicator_const hPK_meas, one_mul]
    _ ≤ ENNReal.ofReal (2 * r) * ENNReal.ofReal (euclidHaarRatio (m + 1) * K * r ^ (m + 1)) :=
          mul_le_mul_of_nonneg_left hPK_vol zero_le
    _ = ENNReal.ofReal (2 * r * (euclidHaarRatio (m + 1) * K * r ^ (m + 1))) := by
          rw [← ENNReal.ofReal_mul (by positivity)]

private theorem slice_lintegral_upper (m : ℕ) {K : ℝ}
    {Ω' : Set (EuclideanSpace ℝ (Fin (m + 2)))} (hΩ' : IsOpen Ω')
    (I₀ : Set ℝ) (hI₀ : MeasurableSet I₀) (u : EuclideanSpace ℝ (Fin (m + 1)))
    {r : ℝ} (hr : 0 < r)
    {Kcomp : Set (EuclideanSpace ℝ (Fin (m + 2)))} (hKcomp_compact : IsCompact Kcomp)
    (hKcomp_haus : μH[((m + 1 : ℕ) : ℝ)] Kcomp ≤ ENNReal.ofReal (K * r ^ (m + 1)))
    (hKcomp_mem : ∀ p ∈ frontier Ω',
      euclidProj (m + 1) p ∈ Metric.closedBall u r → p (Fin.last (m + 1)) ∈ I₀ → p ∈ Kcomp) :
    let Tset := transHeights (m + 1) Ω' I₀ u r
    let F := sliceTripleFun m Ω' Tset u r
    (∫⁻ t, ∫⁻ x, ∫⁻ h, F (t, x, h)) ≤
      ENNReal.ofReal (euclidUnitBallVol (m + 1) * (2 * r) ^ (m + 1) *
        (2 * r * (euclidHaarRatio (m + 1) * K * r ^ (m + 1)))) := by
  intro Tset F
  have hT_meas : MeasurableSet Tset := measurableSet_transHeights hΩ' hI₀ u r
  have hT_sub : Tset ⊆ I₀ := fun _ ht ↦ ht.1
  have hF_meas : Measurable F :=
    measurable_const.indicator (measurableSet_sliceTripleSet m hΩ' hT_meas u r)
  have hswap : (∫⁻ t, ∫⁻ x, ∫⁻ h, F (t, x, h)) = ∫⁻ h, ∫⁻ t, ∫⁻ x, F (t, x, h) := by
    have h1 : ∀ t : ℝ, (∫⁻ x, ∫⁻ h, F (t, x, h)) = ∫⁻ h, ∫⁻ x, F (t, x, h) := fun t ↦
      lintegral_lintegral_swap (hF_meas.comp measurable_prodMk_left).aemeasurable
    simp_rw [h1]
    exact lintegral_lintegral_swap
      (hF_meas.comp (measurable_fst.fst.prodMk
        (measurable_snd.prodMk measurable_fst.snd))).lintegral_prod_right'.aemeasurable
  have hzero_null :
      (volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))) {(0 : EuclideanSpace ℝ (Fin (m + 1)))} =
        0 :=
    measure_singleton 0
  have hball_ae :
      ∀ᵐ h ∂volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (2 * r)),
        h ≠ 0 := by
    rw [ae_iff]
    have hsub : {h : EuclideanSpace ℝ (Fin (m + 1)) | ¬ h ≠ 0} ⊆ {0} := fun h hh ↦ by
      simpa using hh
    exact measure_mono_null hsub
      (le_antisymm ((Measure.restrict_apply_le _ _).trans_eq hzero_null) zero_le)
  have hout_ball : ∀ h ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (2 * r),
      ∫⁻ t, ∫⁻ x, F (t, x, h) = 0 := by
    intro h hh
    have hzero : ∀ t x, F (t, x, h) = 0 := fun t x ↦
      sliceTripleFun_eq_zero_of_notMem fun hm ↦ hh hm.2.2.1
    simp [hzero]
  have hω_pos : 0 < euclidUnitBallVol (m + 1) := euclidUnitBallVol_pos (m + 1)
  have hhr_pos : 0 < euclidHaarRatio (m + 1) := euclidHaarRatio_pos (m + 1)
  rw [hswap]
  calc
    ∫⁻ h, ∫⁻ t, ∫⁻ x, F (t, x, h)
        = ∫⁻ h in Metric.ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (2 * r),
            ∫⁻ t, ∫⁻ x, F (t, x, h) := by
          rw [← lintegral_indicator Metric.isOpen_ball.measurableSet]
          refine lintegral_congr fun h ↦ ?_
          by_cases hh : h ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (2 * r)
          · simp [hh]
          · simp [hh, hout_ball h hh]
    _ ≤ ∫⁻ _ in Metric.ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (2 * r),
          ENNReal.ofReal (2 * r * (euclidHaarRatio (m + 1) * K * r ^ (m + 1))) := by
        refine setLIntegral_mono_ae' Metric.isOpen_ball.measurableSet ?_
        rw [ae_restrict_iff' Metric.isOpen_ball.measurableSet] at hball_ae
        filter_upwards [hball_ae] with h hh_mem hh_in
        exact slice_lintegral_upper_dir m hΩ' I₀ hr hT_sub hT_meas hKcomp_compact
          hKcomp_haus hKcomp_mem (hh_mem hh_in)
    _ = volume (Metric.ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (2 * r)) *
          ENNReal.ofReal (2 * r * (euclidHaarRatio (m + 1) * K * r ^ (m + 1))) := by
        rw [setLIntegral_const]; ring
    _ = ENNReal.ofReal (euclidUnitBallVol (m + 1) * (2 * r) ^ (m + 1) *
          (2 * r * (euclidHaarRatio (m + 1) * K * r ^ (m + 1)))) := by
        rw [euclideanSpace_volume_ball (m + 1) 0 (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]

/-- Horizontal slice transition bound: for `u ∈ goodBaseSet` and `0 < r ≤ 2 * ρ / 5`,
`volume.real (transHeights n Ω' I₀ u r) ≤ sliceLipConst n K * r`. -/
theorem volume_transHeights_le {n : ℕ} (hn : 1 ≤ n) {C R ρ K tMinus tPlus : ℝ}
    (hK : 0 < K) (hR : 0 < R)
    {Ω' : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hΩ' : IsOpen Ω')
    {x₀' : EuclideanSpace ℝ (Fin (n + 1))} {u₀ : EuclideanSpace ℝ (Fin n)}
    (hE' : IsGlobalAhlforsRegularWith n C (frontier Ω'))
    (hcyl : ∀ (w : EuclideanSpace ℝ (Fin n)) (t : ℝ),
      w ∈ Metric.closedBall u₀ (ρ / 2) → t ∈ Set.Icc (tMinus - ρ / 2) (tPlus + ρ / 2) →
        euclidPair n w t ∈ Metric.ball x₀' (R / 2))
    {u : EuclideanSpace ℝ (Fin n)}
    (hu : u ∈ goodBaseSet n (projADRMeasure n (frontier Ω') x₀' R) u₀ ρ K)
    {r : ℝ} (hr : 0 < r) (hr_le : r ≤ 2 * ρ / 5) :
    let I₀ := Set.Icc (tMinus - ρ / 2) (tPlus + ρ / 2)
    volume.real (transHeights n Ω' I₀ u r) ≤ sliceLipConst n K * r := by
  intro I₀
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [mem_goodBaseSet_iff] at hu
  obtain ⟨hu_core, hu_not_bad⟩ := hu
  have hnu_le : projADRMeasure (m + 1) (frontier Ω') x₀' R (Metric.closedBall u r) ≤
      ENNReal.ofReal (K * r ^ (m + 1)) := by
    by_contra hgt
    rw [not_le] at hgt
    exact hu_not_bad ⟨r, hr, hgt⟩
  have hball_sub_core : Metric.closedBall u r ⊆ Metric.closedBall u₀ (ρ / 2) := by
    intro w hw
    rw [Metric.mem_closedBall] at hw ⊢
    rw [Metric.mem_ball] at hu_core
    linarith only [dist_triangle w u u₀, hw, hu_core, hr_le]
  let Kcomp : Set (EuclideanSpace ℝ (Fin (m + 2))) :=
    frontier Ω' ∩ ((fun p : EuclideanSpace ℝ (Fin (m + 1)) × ℝ ↦
      euclidPair (m + 1) p.1 p.2) '' (Metric.closedBall u r ×ˢ I₀))
  have hKcomp_compact : IsCompact Kcomp :=
    ((isCompact_closedBall u r).prod isCompact_Icc).image (continuous_euclidPair (m + 1))
      |>.inter_left hE'.isClosed
  have hKcomp_sub : Kcomp ⊆ frontier Ω' ∩ Metric.ball x₀' R ∩
      (euclidProj (m + 1)) ⁻¹' Metric.closedBall u r := by
    rintro p ⟨hp_fr, ⟨w, t⟩, ⟨hw, ht⟩, rfl⟩
    refine ⟨⟨hp_fr, ?_⟩, ?_⟩
    · have hball := hcyl w t (hball_sub_core hw) ht
      rw [Metric.mem_ball] at hball ⊢
      linarith only [hball, hR]
    · simpa [Set.mem_preimage] using hw
  have hKcomp_haus : μH[((m + 1 : ℕ) : ℝ)] Kcomp ≤ ENNReal.ofReal (K * r ^ (m + 1)) := by
    calc
      μH[((m + 1 : ℕ) : ℝ)] Kcomp
          ≤ μH[((m + 1 : ℕ) : ℝ)] (frontier Ω' ∩ Metric.ball x₀' R ∩
              (euclidProj (m + 1)) ⁻¹' Metric.closedBall u r) := measure_mono hKcomp_sub
      _ = projADRMeasure (m + 1) (frontier Ω') x₀' R (Metric.closedBall u r) :=
          (projADRMeasure_apply (frontier Ω') x₀' R measurableSet_closedBall).symm
      _ ≤ ENNReal.ofReal (K * r ^ (m + 1)) := hnu_le
  have hKcomp_mem : ∀ p ∈ frontier Ω',
      euclidProj (m + 1) p ∈ Metric.closedBall u r → p (Fin.last (m + 1)) ∈ I₀ → p ∈ Kcomp := by
    intro p hp_fr hp_u hp_t
    refine ⟨hp_fr, ⟨euclidProj (m + 1) p, p (Fin.last (m + 1))⟩, ⟨hp_u, hp_t⟩, ?_⟩
    exact euclidPair_eta (m + 1) p
  have hlower := slice_lintegral_lower m hΩ' I₀ measurableSet_Icc u hr
  have hupper := slice_lintegral_upper m hΩ' I₀ measurableSet_Icc u hr hKcomp_compact
    hKcomp_haus hKcomp_mem
  have hcombined := hlower.trans hupper
  have hω_pos : 0 < euclidUnitBallVol (m + 1) := euclidUnitBallVol_pos (m + 1)
  have hδ_pos : 0 < sliceDelta (m + 1) := sliceDelta_pos (m + 1)
  have hhr_pos : 0 < euclidHaarRatio (m + 1) := euclidHaarRatio_pos (m + 1)
  have hreal_ineq :
      volume.real (transHeights (m + 1) Ω' I₀ u r) * ((sliceDelta (m + 1)) ^ 2 *
          (euclidUnitBallVol (m + 1) * r ^ (m + 1)) ^ 2) ≤
        euclidUnitBallVol (m + 1) * (2 * r) ^ (m + 1) *
          (2 * r * (euclidHaarRatio (m + 1) * K * r ^ (m + 1))) := by
    have hl := ENNReal.toReal_mono ENNReal.ofReal_lt_top.ne hcombined
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
      ENNReal.toReal_ofReal (by positivity)] at hl
    exact hl
  have hcoef_pos : 0 < (sliceDelta (m + 1)) ^ 2 *
      (euclidUnitBallVol (m + 1) * r ^ (m + 1)) ^ 2 := by positivity
  rw [← le_div_iff₀ hcoef_pos] at hreal_ineq
  refine hreal_ineq.trans_eq ?_
  dsimp [sliceLipConst]
  rw [mul_pow]
  field_simp [hω_pos.ne', hδ_pos.ne', hr.ne']
  ring

end SliceBound

/-! ### Dyadic Scale Persistence and $L^1$-Lipschitz Vertical Profiles -/

section L1Lipschitz

/-- Vertical profile `g_u(t) = 1_{Ω'}(u, t) ∈ {0, 1}`. -/
noncomputable def verticalProfile (n : ℕ) (Ω' : Set (EuclideanSpace ℝ (Fin (n + 1))))
    (u : EuclideanSpace ℝ (Fin n)) (t : ℝ) : ℝ := by
  classical
  exact if euclidPair n u t ∈ Ω' then 1 else 0

/-- Definitional unfolding of `verticalProfile`. -/
theorem verticalProfile_def (n : ℕ) (Ω' : Set (EuclideanSpace ℝ (Fin (n + 1))))
    (u : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    verticalProfile n Ω' u t = by
      classical
      exact if euclidPair n u t ∈ Ω' then 1 else 0 := by
  classical
  rfl

/-- `verticalProfile n Ω' u t = 1` when `euclidPair n u t ∈ Ω'`. -/
theorem verticalProfile_of_mem {n : ℕ} {Ω' : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    {u : EuclideanSpace ℝ (Fin n)} {t : ℝ} (h : euclidPair n u t ∈ Ω') :
    verticalProfile n Ω' u t = 1 := by
  classical
  rw [verticalProfile_def]
  simp only [h, ↓reduceIte]

/-- `verticalProfile n Ω' u t = 0` when `euclidPair n u t ∉ Ω'`. -/
theorem verticalProfile_of_notMem {n : ℕ} {Ω' : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    {u : EuclideanSpace ℝ (Fin n)} {t : ℝ} (h : euclidPair n u t ∉ Ω') :
    verticalProfile n Ω' u t = 0 := by
  classical
  rw [verticalProfile_def]
  simp only [h, ↓reduceIte]

/-- Borel measurability of `verticalProfile n Ω' u` when `Ω'` is open. -/
@[fun_prop]
theorem measurable_verticalProfile {n : ℕ} {Ω' : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hΩ' : IsOpen Ω') (u : EuclideanSpace ℝ (Fin n)) :
    Measurable (verticalProfile n Ω' u) := by
  classical
  have hcont : Continuous fun t : ℝ ↦ euclidPair n u t :=
    (continuous_euclidPair n).comp (continuous_const.prodMk continuous_id)
  have hopen : IsOpen {t : ℝ | euclidPair n u t ∈ Ω'} := hΩ'.preimage hcont
  have heq : verticalProfile n Ω' u = Set.indicator {t | euclidPair n u t ∈ Ω'} (fun _ ↦ 1) := by
    ext t
    rw [Set.indicator_apply]
    by_cases h : euclidPair n u t ∈ Ω'
    · simp [Set.mem_ofPred_eq, h, verticalProfile_of_mem h]
    · simp [Set.mem_ofPred_eq, h, verticalProfile_of_notMem h]
  rw [heq]
  exact measurable_const.indicator hopen.measurableSet

/-- `verticalProfile` takes values `0` or `1`. -/
theorem verticalProfile_eq_zero_or_one (n : ℕ) (Ω' : Set (EuclideanSpace ℝ (Fin (n + 1))))
    (u : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    verticalProfile n Ω' u t = 0 ∨ verticalProfile n Ω' u t = 1 := by
  classical
  by_cases h : euclidPair n u t ∈ Ω'
  · exact Or.inr (verticalProfile_of_mem h)
  · exact Or.inl (verticalProfile_of_notMem h)

private theorem horizVolFrac_sub_one_mul_le {n : ℕ} {Ω' : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hΩ' : IsOpen Ω') (u : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 < r) (t : ℝ) :
    1 - horizVolFrac n Ω' u (r / 2) t ≤ 2 ^ n * (1 - horizVolFrac n Ω' u r t) := by
  have hω_pos : 0 < euclidUnitBallVol n := euclidUnitBallVol_pos n
  have hden_r : 0 < euclidUnitBallVol n * r ^ n := by positivity
  have hden_half : 0 < euclidUnitBallVol n * (r / 2) ^ n := by positivity
  let S_t : Set (EuclideanSpace ℝ (Fin n)) := {w | euclidPair n w t ∈ Ω'}
  have hS_meas : MeasurableSet S_t :=
    (hΩ'.preimage ((continuous_euclidPair n).comp
      (continuous_id.prodMk continuous_const))).measurableSet
  have hcompl_half : volume.real (Metric.ball u (r / 2) \ S_t) =
      (1 - horizVolFrac n Ω' u (r / 2) t) * (euclidUnitBallVol n * (r / 2) ^ n) := by
    have hadd := measureReal_inter_add_sdiff (μ := volume) (s := Metric.ball u (r / 2)) hS_meas
      (measure_ball_lt_top.ne)
    rw [Set.inter_comm (Metric.ball u (r / 2)) S_t] at hadd
    have hvol_half : volume.real (Metric.ball u (r / 2)) =
        euclidUnitBallVol n * (r / 2) ^ n := by
      rw [measureReal_def, euclideanSpace_volume_ball n u (by positivity),
        ENNReal.toReal_ofReal hden_half.le]
    rw [hvol_half] at hadd
    rw [horizVolFrac, one_sub_div hden_half.ne']
    have hnum : volume.real (Metric.ball u (r / 2) \ S_t) =
        euclidUnitBallVol n * (r / 2) ^ n - volume.real (S_t ∩ Metric.ball u (r / 2)) := by
      linarith
    rw [hnum, div_mul_cancel₀ _ hden_half.ne']
  have hcompl_r : volume.real (Metric.ball u r \ S_t) =
      (1 - horizVolFrac n Ω' u r t) * (euclidUnitBallVol n * r ^ n) := by
    have hadd := measureReal_inter_add_sdiff (μ := volume) (s := Metric.ball u r) hS_meas
      (measure_ball_lt_top.ne)
    rw [Set.inter_comm (Metric.ball u r) S_t] at hadd
    have hvol_r : volume.real (Metric.ball u r) = euclidUnitBallVol n * r ^ n := by
      rw [measureReal_def, euclideanSpace_volume_ball n u hr, ENNReal.toReal_ofReal hden_r.le]
    rw [hvol_r] at hadd
    rw [horizVolFrac, one_sub_div hden_r.ne']
    have hnum : volume.real (Metric.ball u r \ S_t) =
        euclidUnitBallVol n * r ^ n - volume.real (S_t ∩ Metric.ball u r) := by
      linarith
    rw [hnum, div_mul_cancel₀ _ hden_r.ne']
  have hmono : volume.real (Metric.ball u (r / 2) \ S_t) ≤
      volume.real (Metric.ball u r \ S_t) := by
    refine measureReal_mono (Set.sdiff_subset_sdiff_left (Metric.ball_subset_ball (by linarith))) ?_
    exact ((measure_mono Set.sdiff_subset).trans_lt measure_ball_lt_top).ne
  rw [hcompl_half, hcompl_r] at hmono
  have hr2 : euclidUnitBallVol n * r ^ n = 2 ^ n * (euclidUnitBallVol n * (r / 2) ^ n) := by
    have h2 : (2 : ℝ) ^ n * (r / 2) ^ n = r ^ n := by rw [← mul_pow]; ring_nf
    calc euclidUnitBallVol n * r ^ n = euclidUnitBallVol n * ((2 : ℝ) ^ n * (r / 2) ^ n) := by
          rw [h2]
      _ = 2 ^ n * (euclidUnitBallVol n * (r / 2) ^ n) := by ring
  rw [hr2] at hmono
  have h1 : (1 - horizVolFrac n Ω' u (r / 2) t) * (euclidUnitBallVol n * (r / 2) ^ n) ≤
      (2 ^ n * (1 - horizVolFrac n Ω' u r t)) * (euclidUnitBallVol n * (r / 2) ^ n) := by
    linarith
  exact le_of_mul_le_mul_right h1 hden_half

private theorem horizVolFrac_half_le_mul {n : ℕ} {Ω' : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (u : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 < r) (t : ℝ) :
    horizVolFrac n Ω' u (r / 2) t ≤ 2 ^ n * horizVolFrac n Ω' u r t := by
  have hω_pos : 0 < euclidUnitBallVol n := euclidUnitBallVol_pos n
  have hden_r : 0 < euclidUnitBallVol n * r ^ n := by positivity
  have hden_half : 0 < euclidUnitBallVol n * (r / 2) ^ n := by positivity
  let S_t : Set (EuclideanSpace ℝ (Fin n)) := {w | euclidPair n w t ∈ Ω'}
  have hmono : volume.real (S_t ∩ Metric.ball u (r / 2)) ≤
      volume.real (S_t ∩ Metric.ball u r) := by
    refine measureReal_mono
      (Set.inter_subset_inter_right _ (Metric.ball_subset_ball (by linarith))) ?_
    exact ((measure_mono Set.inter_subset_right).trans_lt measure_ball_lt_top).ne
  have h2 : (2 : ℝ) ^ n * (r / 2) ^ n = r ^ n := by rw [← mul_pow]; ring_nf
  dsimp [horizVolFrac]
  rw [div_le_iff₀ hden_half]
  calc
    volume.real (S_t ∩ Metric.ball u (r / 2))
        ≤ volume.real (S_t ∩ Metric.ball u r) := hmono
    _ = (volume.real (S_t ∩ Metric.ball u r) / (euclidUnitBallVol n * r ^ n)) *
          (euclidUnitBallVol n * r ^ n) := (div_mul_cancel₀ _ hden_r.ne').symm
    _ = 2 ^ n * (volume.real (S_t ∩ Metric.ball u r) / (euclidUnitBallVol n * r ^ n)) *
          (euclidUnitBallVol n * (r / 2) ^ n) := by
          calc (volume.real (S_t ∩ Metric.ball u r) / (euclidUnitBallVol n * r ^ n)) *
                  (euclidUnitBallVol n * r ^ n)
              = (volume.real (S_t ∩ Metric.ball u r) / (euclidUnitBallVol n * r ^ n)) *
                  (euclidUnitBallVol n * ((2 : ℝ) ^ n * (r / 2) ^ n)) := by rw [h2]
            _ = 2 ^ n * (volume.real (S_t ∩ Metric.ball u r) / (euclidUnitBallVol n * r ^ n)) *
                  (euclidUnitBallVol n * (r / 2) ^ n) := by ring

/-- Dyadic scale persistence (upper threshold): if `t ∈ I₀ \ (S(u) ∪ ⋃ j, T_δ(u, r₀ / 2^j))` and
`θ_{u, r₀}(t) > 1 - δ`, then `g_u(t) = 1`. -/
theorem verticalProfile_eq_one_of_gt {n : ℕ} (hn : 1 ≤ n)
    {Ω' : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hΩ' : IsOpen Ω') (I₀ : Set ℝ)
    {u : EuclideanSpace ℝ (Fin n)} {r₀ t : ℝ} (hr₀ : 0 < r₀) (htI : t ∈ I₀)
    (htS : t ∉ fiberSlice n (frontier Ω') I₀ u)
    (htT : ∀ j : ℕ, t ∉ transHeights n Ω' I₀ u (r₀ / 2 ^ j))
    (hgt : 1 - sliceDelta n < horizVolFrac n Ω' u r₀ t) :
    verticalProfile n Ω' u t = 1 := by
  have hind : ∀ j : ℕ, 1 - sliceDelta n < horizVolFrac n Ω' u (r₀ / 2 ^ j) t := by
    intro j
    induction j with
    | zero => simpa using hgt
    | succ j ih =>
      have hrj : 0 < r₀ / 2 ^ j := by positivity
      have hdiv : r₀ / 2 ^ (j + 1) = (r₀ / 2 ^ j) / 2 := by rw [pow_succ]; ring
      rw [hdiv]
      have h1 := horizVolFrac_sub_one_mul_le hΩ' u hrj t
      have h2 : 2 ^ n * (1 - horizVolFrac n Ω' u (r₀ / 2 ^ j) t) < 1 / 4 := by
        calc 2 ^ n * (1 - horizVolFrac n Ω' u (r₀ / 2 ^ j) t)
            < 2 ^ n * sliceDelta n := by gcongr; linarith
          _ = 1 / 4 := two_pow_mul_sliceDelta n
      have hlo : sliceDelta n ≤ horizVolFrac n Ω' u (r₀ / 2 ^ (j + 1)) t := by
        have hδ := sliceDelta_le_eighth hn
        rw [hdiv]
        linarith
      by_contra hnot
      rw [not_lt] at hnot
      exact htT (j + 1) ⟨htI, hlo, by rw [hdiv]; exact hnot⟩
  have hnot_fr : euclidPair n u t ∉ frontier Ω' := fun h ↦ htS (mem_fiberSlice_iff.mpr ⟨htI, h⟩)
  rw [hΩ'.frontier_eq, Set.mem_sdiff, not_and_or, not_not] at hnot_fr
  rcases hnot_fr with hnot_cl | hin
  · have hopen_compl : IsOpen (closure Ω')ᶜ := isClosed_closure.isOpen_compl
    obtain ⟨η, hη_pos, hη_ball⟩ := Metric.isOpen_iff.mp hopen_compl (euclidPair n u t) hnot_cl
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (div_pos hη_pos hr₀) (by norm_num : (1 / 2 : ℝ) < 1)
    have hk' : r₀ / 2 ^ k < η := by
      rw [one_div, inv_pow] at hk
      calc r₀ / 2 ^ k = r₀ * (2 ^ k)⁻¹ := div_eq_mul_inv _ _
        _ < r₀ * (η / r₀) := mul_lt_mul_of_pos_left hk hr₀
        _ = η := mul_div_cancel₀ _ hr₀.ne'
    have hdisj : {w : EuclideanSpace ℝ (Fin n) | euclidPair n w t ∈ Ω'} ∩
        Metric.ball u (r₀ / 2 ^ k) = ∅ := by
      ext w
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Metric.mem_ball, Set.mem_empty_iff_false,
        iff_false, not_and]
      intro hw_Ω hw_ball
      have hdist : dist (euclidPair n w t) (euclidPair n u t) < η := by
        rw [dist_eq_norm, ← euclidPair_sub, sub_self]
        have hnorm_eq : ‖euclidPair n (w - u) 0‖ = ‖w - u‖ := by
          have hsq : ‖euclidPair n (w - u) 0‖ ^ 2 = ‖w - u‖ ^ 2 := by
            rw [norm_sq_euclidPair]; ring
          exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
        rw [hnorm_eq, ← dist_eq_norm]
        exact hw_ball.trans hk'
      exact hη_ball hdist (subset_closure hw_Ω)
    have hzero : horizVolFrac n Ω' u (r₀ / 2 ^ k) t = 0 := by
      simp [horizVolFrac, hdisj]
    have hgt_k := hind k
    have hδ := sliceDelta_le_eighth hn
    linarith
  · exact verticalProfile_of_mem hin

/-- Dyadic scale persistence (lower threshold): if `t ∈ I₀ \ ⋃ j, T_δ(u, r₀ / 2^j)` and
`θ_{u, r₀}(t) < δ`, then `g_u(t) = 0`. -/
theorem verticalProfile_eq_zero_of_lt {n : ℕ} (hn : 1 ≤ n)
    {Ω' : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hΩ' : IsOpen Ω') (I₀ : Set ℝ)
    {u : EuclideanSpace ℝ (Fin n)} {r₀ t : ℝ} (hr₀ : 0 < r₀) (htI : t ∈ I₀)
    (htT : ∀ j : ℕ, t ∉ transHeights n Ω' I₀ u (r₀ / 2 ^ j))
    (hlt : horizVolFrac n Ω' u r₀ t < sliceDelta n) :
    verticalProfile n Ω' u t = 0 := by
  have hind : ∀ j : ℕ, horizVolFrac n Ω' u (r₀ / 2 ^ j) t < sliceDelta n := by
    intro j
    induction j with
    | zero => simpa using hlt
    | succ j ih =>
      have hrj : 0 < r₀ / 2 ^ j := by positivity
      have hdiv : r₀ / 2 ^ (j + 1) = (r₀ / 2 ^ j) / 2 := by rw [pow_succ]; ring
      rw [hdiv]
      have h1 := horizVolFrac_half_le_mul (Ω' := Ω') u hrj t
      have h2 : 2 ^ n * horizVolFrac n Ω' u (r₀ / 2 ^ j) t < 1 / 4 := by
        calc 2 ^ n * horizVolFrac n Ω' u (r₀ / 2 ^ j) t
            < 2 ^ n * sliceDelta n := by gcongr
          _ = 1 / 4 := two_pow_mul_sliceDelta n
      have hhi : horizVolFrac n Ω' u (r₀ / 2 ^ (j + 1)) t ≤ 1 - sliceDelta n := by
        have hδ := sliceDelta_le_eighth hn
        rw [hdiv]
        linarith
      by_contra hnot
      rw [not_lt] at hnot
      exact htT (j + 1) ⟨htI, by rw [hdiv]; exact hnot, hhi⟩
  by_cases hin : euclidPair n u t ∈ Ω'
  · obtain ⟨η, hη_pos, hη_ball⟩ := Metric.isOpen_iff.mp hΩ' (euclidPair n u t) hin
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (div_pos hη_pos hr₀) (by norm_num : (1 / 2 : ℝ) < 1)
    have hk' : r₀ / 2 ^ k < η := by
      rw [one_div, inv_pow] at hk
      calc r₀ / 2 ^ k = r₀ * (2 ^ k)⁻¹ := div_eq_mul_inv _ _
        _ < r₀ * (η / r₀) := mul_lt_mul_of_pos_left hk hr₀
        _ = η := mul_div_cancel₀ _ hr₀.ne'
    have hsub : Metric.ball u (r₀ / 2 ^ k) ⊆ {w | euclidPair n w t ∈ Ω'} := by
      intro w hw_ball
      have hdist : dist (euclidPair n w t) (euclidPair n u t) < η := by
        rw [dist_eq_norm, ← euclidPair_sub, sub_self]
        have hnorm_eq : ‖euclidPair n (w - u) 0‖ = ‖w - u‖ := by
          have hsq : ‖euclidPair n (w - u) 0‖ ^ 2 = ‖w - u‖ ^ 2 := by
            rw [norm_sq_euclidPair]; ring
          exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
        rw [hnorm_eq, ← dist_eq_norm]
        exact hw_ball.trans hk'
      exact hη_ball hdist
    have hinter_eq : {w : EuclideanSpace ℝ (Fin n) | euclidPair n w t ∈ Ω'} ∩
        Metric.ball u (r₀ / 2 ^ k) = Metric.ball u (r₀ / 2 ^ k) :=
      Set.inter_eq_right.mpr hsub
    have hω_pos : 0 < euclidUnitBallVol n := euclidUnitBallVol_pos n
    have hrk_pos : 0 < r₀ / 2 ^ k := by positivity
    have hden_pos : 0 < euclidUnitBallVol n * (r₀ / 2 ^ k) ^ n := by positivity
    have hone : horizVolFrac n Ω' u (r₀ / 2 ^ k) t = 1 := by
      rw [horizVolFrac, hinter_eq, measureReal_def,
        euclideanSpace_volume_ball n u hrk_pos, ENNReal.toReal_ofReal hden_pos.le,
        div_self hden_pos.ne']
    have hlt_k := hind k
    have hδ := sliceDelta_le_eighth hn
    linarith
  · exact verticalProfile_of_notMem hin

/-- $L^1$-Lipschitz vertical profile estimate: for all `u, v ∈ goodBaseSet`,
`∫ t in I₀, |verticalProfile n Ω' u t - verticalProfile n Ω' v t|` is bounded by
`6 * sliceLipConst n K * ‖u - v‖`. -/
theorem integral_abs_verticalProfile_sub_le {n : ℕ} (hn : 1 ≤ n) {C R ρ K tMinus tPlus : ℝ}
    (hC : 0 < C) (hK : 0 < K) (hR : 0 < R) (hρ : 0 < ρ)
    (ht_lt : tPlus - tMinus < R)
    {Ω' : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hΩ' : IsOpen Ω')
    {x₀' : EuclideanSpace ℝ (Fin (n + 1))} {u₀ : EuclideanSpace ℝ (Fin n)}
    (hE' : IsGlobalAhlforsRegularWith n C (frontier Ω'))
    (hRd : ENNReal.ofReal R ≤ Metric.ediam (frontier Ω'))
    (hbot : ∀ (w : EuclideanSpace ℝ (Fin n)) (t : ℝ),
      w ∈ Metric.closedBall u₀ (ρ / 2) → t ∈ Set.Icc (tMinus - ρ / 2) tMinus →
        euclidPair n w t ∈ (closure Ω')ᶜ)
    (htop : ∀ (w : EuclideanSpace ℝ (Fin n)) (t : ℝ),
      w ∈ Metric.closedBall u₀ (ρ / 2) → t ∈ Set.Icc tPlus (tPlus + ρ / 2) →
        euclidPair n w t ∈ Ω')
    (hcyl : ∀ (w : EuclideanSpace ℝ (Fin n)) (t : ℝ),
      w ∈ Metric.closedBall u₀ (ρ / 2) → t ∈ Set.Icc (tMinus - ρ / 2) (tPlus + ρ / 2) →
        euclidPair n w t ∈ Metric.ball x₀' (R / 2))
    {u v : EuclideanSpace ℝ (Fin n)}
    (hu : u ∈ goodBaseSet n (projADRMeasure n (frontier Ω') x₀' R) u₀ ρ K)
    (hv : v ∈ goodBaseSet n (projADRMeasure n (frontier Ω') x₀' R) u₀ ρ K) :
    let I₀ := Set.Icc (tMinus - ρ / 2) (tPlus + ρ / 2)
    ∫ t in I₀, |verticalProfile n Ω' u t - verticalProfile n Ω' v t| ≤
      6 * sliceLipConst n K * ‖u - v‖ := by
  intro I₀
  by_cases huv : u = v
  · subst huv
    simp
  have hd_pos : 0 < ‖u - v‖ := norm_pos_iff.mpr (sub_ne_zero.mpr huv)
  set d := ‖u - v‖
  have hu_core : u ∈ Metric.ball u₀ (ρ / 10) := (mem_goodBaseSet_iff.mp hu).1
  have hv_core : v ∈ Metric.ball u₀ (ρ / 10) := (mem_goodBaseSet_iff.mp hv).1
  have hd_lt : d < ρ / 5 := by
    rw [Metric.mem_ball, dist_eq_norm] at hu_core hv_core
    calc d = ‖(u - u₀) - (v - u₀)‖ := by rw [sub_sub_sub_cancel_right]
      _ ≤ ‖u - u₀‖ + ‖v - u₀‖ := norm_sub_le _ _
      _ < ρ / 10 + ρ / 10 := add_lt_add hu_core hv_core
      _ = ρ / 5 := by ring
  have h2d_lt : 2 * d ≤ 2 * ρ / 5 := by linarith
  let Su := fiberSlice n (frontier Ω') I₀ u
  let Sv := fiberSlice n (frontier Ω') I₀ v
  have hSu_fin : Su.Finite := (fiberSlice_finite_and_ncard_le hC hR hρ ht_lt hΩ' hE'
    hRd hbot htop hcyl hu).1
  have hSv_fin : Sv.Finite := (fiberSlice_finite_and_ncard_le hC hR hρ ht_lt hΩ' hE'
    hRd hbot htop hcyl hv).1
  let Bbad : Set ℝ :=
    Su ∪ Sv ∪ (⋃ j : ℕ, transHeights n Ω' I₀ u (d / 2 ^ j)) ∪
      (⋃ j : ℕ, transHeights n Ω' I₀ v ((2 * d) / 2 ^ j))
  let diffSet : Set ℝ := {t ∈ I₀ | verticalProfile n Ω' u t ≠ verticalProfile n Ω' v t}
  have hdiff_sub : diffSet ⊆ Bbad := by
    rintro t ⟨htI, hne⟩
    by_contra hnot
    simp only [Bbad, Set.mem_union, Set.mem_iUnion, not_or, not_exists] at hnot
    rcases hnot with ⟨⟨⟨htSu, htSv⟩, htTu⟩, htTv⟩
    have hu_out : horizVolFrac n Ω' u d t < sliceDelta n ∨
        1 - sliceDelta n < horizVolFrac n Ω' u d t := by
      have h0 := htTu 0
      simp only [pow_zero, div_one] at h0
      by_contra hmid
      rw [not_or, not_lt, not_lt] at hmid
      exact h0 ⟨htI, hmid.1, hmid.2⟩
    have hv_out : horizVolFrac n Ω' v (2 * d) t < sliceDelta n ∨
        1 - sliceDelta n < horizVolFrac n Ω' v (2 * d) t := by
      have h0 := htTv 0
      simp only [pow_zero, div_one] at h0
      by_contra hmid
      rw [not_or, not_lt, not_lt] at hmid
      exact h0 ⟨htI, hmid.1, hmid.2⟩
    have hball_sub : Metric.ball u d ⊆ Metric.ball v (2 * d) := by
      intro w hw
      rw [Metric.mem_ball, dist_eq_norm] at hw ⊢
      calc ‖w - v‖ = ‖(w - u) + (u - v)‖ := by rw [sub_add_sub_cancel]
        _ ≤ ‖w - u‖ + ‖u - v‖ := norm_add_le _ _
        _ < d + d := add_lt_add_of_lt_of_le hw le_rfl
        _ = 2 * d := by ring
    have hω_pos : 0 < euclidUnitBallVol n := euclidUnitBallVol_pos n
    have hδ_le : sliceDelta n ≤ 1 / 8 := sliceDelta_le_eighth hn
    have h2δ : 2 ^ n * sliceDelta n = 1 / 4 := two_pow_mul_sliceDelta n
    rcases hu_out with hu_lt | hu_gt <;> rcases hv_out with hv_lt | hv_gt
    · have hgu := verticalProfile_eq_zero_of_lt hn hΩ' I₀ hd_pos htI htTu hu_lt
      have hgv := verticalProfile_eq_zero_of_lt hn hΩ' I₀ (by positivity) htI htTv hv_lt
      exact hne (hgu.trans hgv.symm)
    · let S_t : Set (EuclideanSpace ℝ (Fin n)) := {w | euclidPair n w t ∈ Ω'}
      have hS_meas : MeasurableSet S_t :=
        (hΩ'.preimage ((continuous_euclidPair n).comp
          (continuous_id.prodMk continuous_const))).measurableSet
      have hden_d : 0 < euclidUnitBallVol n * d ^ n := by positivity
      have hden_2d : 0 < euclidUnitBallVol n * (2 * d) ^ n := by positivity
      have hcompl_d : volume.real (Metric.ball u d \ S_t) =
          (1 - horizVolFrac n Ω' u d t) * (euclidUnitBallVol n * d ^ n) := by
        have hadd := measureReal_inter_add_sdiff (μ := volume) (s := Metric.ball u d) hS_meas
          (measure_ball_lt_top.ne)
        rw [Set.inter_comm (Metric.ball u d) S_t] at hadd
        have hvol_d : volume.real (Metric.ball u d) = euclidUnitBallVol n * d ^ n := by
          rw [measureReal_def, euclideanSpace_volume_ball n u hd_pos,
            ENNReal.toReal_ofReal hden_d.le]
        rw [hvol_d] at hadd
        rw [horizVolFrac, one_sub_div hden_d.ne']
        have hnum : volume.real (Metric.ball u d \ S_t) =
            euclidUnitBallVol n * d ^ n - volume.real (S_t ∩ Metric.ball u d) := by linarith
        rw [hnum, div_mul_cancel₀ _ hden_d.ne']
      have hcompl_2d : volume.real (Metric.ball v (2 * d) \ S_t) =
          (1 - horizVolFrac n Ω' v (2 * d) t) * (euclidUnitBallVol n * (2 * d) ^ n) := by
        have hadd := measureReal_inter_add_sdiff (μ := volume) (s := Metric.ball v (2 * d)) hS_meas
          (measure_ball_lt_top.ne)
        rw [Set.inter_comm (Metric.ball v (2 * d)) S_t] at hadd
        have hvol_2d : volume.real (Metric.ball v (2 * d)) =
            euclidUnitBallVol n * (2 * d) ^ n := by
          rw [measureReal_def, euclideanSpace_volume_ball n v (by positivity),
            ENNReal.toReal_ofReal hden_2d.le]
        rw [hvol_2d] at hadd
        rw [horizVolFrac, one_sub_div hden_2d.ne']
        have hnum : volume.real (Metric.ball v (2 * d) \ S_t) =
            euclidUnitBallVol n * (2 * d) ^ n -
              volume.real (S_t ∩ Metric.ball v (2 * d)) := by linarith
        rw [hnum, div_mul_cancel₀ _ hden_2d.ne']
      have hmono : volume.real (Metric.ball u d \ S_t) ≤
          volume.real (Metric.ball v (2 * d) \ S_t) := by
        refine measureReal_mono (Set.sdiff_subset_sdiff_left hball_sub) ?_
        exact ((measure_mono Set.sdiff_subset).trans_lt measure_ball_lt_top).ne
      have h1 : (3 / 4 : ℝ) * (euclidUnitBallVol n * d ^ n) <
          volume.real (Metric.ball u d \ S_t) := by
        have hge : (3 / 4 : ℝ) * (euclidUnitBallVol n * d ^ n) ≤
            (1 - sliceDelta n) * (euclidUnitBallVol n * d ^ n) :=
          mul_le_mul_of_nonneg_right (by linarith) hden_d.le
        have hlt1 : (1 - sliceDelta n) * (euclidUnitBallVol n * d ^ n) <
            volume.real (Metric.ball u d \ S_t) := by
          rw [hcompl_d]
          exact mul_lt_mul_of_pos_right (by linarith) hden_d
        exact hge.trans_lt hlt1
      have h2 : volume.real (Metric.ball v (2 * d) \ S_t) <
          (1 / 4 : ℝ) * (euclidUnitBallVol n * d ^ n) := by
        have hlt2 : volume.real (Metric.ball v (2 * d) \ S_t) <
            sliceDelta n * (euclidUnitBallVol n * (2 * d) ^ n) := by
          rw [hcompl_2d]
          exact mul_lt_mul_of_pos_right (by linarith) hden_2d
        have heq2 : sliceDelta n * (euclidUnitBallVol n * (2 * d) ^ n) =
            (1 / 4 : ℝ) * (euclidUnitBallVol n * d ^ n) := by
          rw [mul_pow]
          calc sliceDelta n * (euclidUnitBallVol n * (2 ^ n * d ^ n))
              = (2 ^ n * sliceDelta n) * (euclidUnitBallVol n * d ^ n) := by ring
            _ = (1 / 4 : ℝ) * (euclidUnitBallVol n * d ^ n) := by rw [h2δ]
        linarith
      linarith
    · have hmono : volume.real ({w | euclidPair n w t ∈ Ω'} ∩ Metric.ball u d) ≤
          volume.real ({w | euclidPair n w t ∈ Ω'} ∩ Metric.ball v (2 * d)) := by
        refine measureReal_mono (Set.inter_subset_inter_right _ hball_sub) ?_
        exact ((measure_mono Set.inter_subset_right).trans_lt measure_ball_lt_top).ne
      have hden_d : 0 < euclidUnitBallVol n * d ^ n := by positivity
      have hden_2d : 0 < euclidUnitBallVol n * (2 * d) ^ n := by positivity
      have h1 : (3 / 4 : ℝ) * (euclidUnitBallVol n * d ^ n) <
          volume.real ({w | euclidPair n w t ∈ Ω'} ∩ Metric.ball u d) := by
        have hlt1 : (1 - sliceDelta n) * (euclidUnitBallVol n * d ^ n) <
            volume.real ({w | euclidPair n w t ∈ Ω'} ∩ Metric.ball u d) := by
          rw [horizVolFrac, lt_div_iff₀ hden_d] at hu_gt
          exact hu_gt
        have hge : (3 / 4 : ℝ) * (euclidUnitBallVol n * d ^ n) ≤
            (1 - sliceDelta n) * (euclidUnitBallVol n * d ^ n) :=
          mul_le_mul_of_nonneg_right (by linarith) hden_d.le
        exact hge.trans_lt hlt1
      have h2 : volume.real ({w | euclidPair n w t ∈ Ω'} ∩ Metric.ball v (2 * d)) <
          (1 / 4 : ℝ) * (euclidUnitBallVol n * d ^ n) := by
        have hlt2 : volume.real ({w | euclidPair n w t ∈ Ω'} ∩ Metric.ball v (2 * d)) <
            sliceDelta n * (euclidUnitBallVol n * (2 * d) ^ n) := by
          rw [horizVolFrac, div_lt_iff₀ hden_2d] at hv_lt
          exact hv_lt
        have heq2 : sliceDelta n * (euclidUnitBallVol n * (2 * d) ^ n) =
            (1 / 4 : ℝ) * (euclidUnitBallVol n * d ^ n) := by
          rw [mul_pow]
          calc sliceDelta n * (euclidUnitBallVol n * (2 ^ n * d ^ n))
              = (2 ^ n * sliceDelta n) * (euclidUnitBallVol n * d ^ n) := by ring
            _ = (1 / 4 : ℝ) * (euclidUnitBallVol n * d ^ n) := by rw [h2δ]
        linarith
      linarith
    · have hgu := verticalProfile_eq_one_of_gt hn hΩ' I₀ hd_pos htI htSu htTu hu_gt
      have hgv := verticalProfile_eq_one_of_gt hn hΩ' I₀ (by positivity) htI htSv htTv hv_gt
      exact hne (hgu.trans hgv.symm)
  have hM₀_pos : 0 < sliceLipConst n K := sliceLipConst_pos n hK
  have hBbad_vol : volume Bbad ≤ ENNReal.ofReal (6 * sliceLipConst n K * d) := by
    have hSu_null : volume Su = 0 := hSu_fin.measure_zero volume
    have hSv_null : volume Sv = 0 := hSv_fin.measure_zero volume
    have htwo : (1 - (1 / 2 : ℝ≥0∞))⁻¹ = 2 := by
      have h12 : (1 : ℝ≥0∞) - 1 / 2 = 1 / 2 :=
        ENNReal.sub_eq_of_eq_add (by norm_num) (ENNReal.add_halves 1).symm
      rw [h12, one_div, inv_inv]
    have hTu_sum : volume (⋃ j : ℕ, transHeights n Ω' I₀ u (d / 2 ^ j)) ≤
        ENNReal.ofReal (2 * sliceLipConst n K * d) := by
      have hterm : ∀ j : ℕ, volume (transHeights n Ω' I₀ u (d / 2 ^ j)) ≤
          ENNReal.ofReal (sliceLipConst n K * d) * (1 / 2 : ℝ≥0∞) ^ j := by
        intro j
        have hrj : 0 < d / 2 ^ j := by positivity
        have hrj_le : d / 2 ^ j ≤ 2 * ρ / 5 := by
          have : d / 2 ^ j ≤ d := div_le_self hd_pos.le (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
          linarith
        have hvb := volume_transHeights_le hn hK hR hΩ' hE' hcyl hu hrj hrj_le
        have hfin : volume (transHeights n Ω' I₀ u (d / 2 ^ j)) ≠ ⊤ := by
          have hsub : transHeights n Ω' I₀ u (d / 2 ^ j) ⊆ I₀ := by
            intro _ ht; exact ht.1
          exact ((measure_mono hsub).trans_lt measure_Icc_lt_top).ne
        rw [← ENNReal.ofReal_toReal hfin]
        calc
          ENNReal.ofReal (volume.real (transHeights n Ω' I₀ u (d / 2 ^ j)))
              ≤ ENNReal.ofReal (sliceLipConst n K * (d / 2 ^ j)) := ENNReal.ofReal_le_ofReal hvb
          _ = ENNReal.ofReal (sliceLipConst n K * d) * ENNReal.ofReal ((1 / 2 : ℝ) ^ j) := by
              rw [← ENNReal.ofReal_mul (by positivity)]
              congr 1; rw [one_div, inv_pow]; ring
          _ = ENNReal.ofReal (sliceLipConst n K * d) * (1 / 2 : ℝ≥0∞) ^ j := by
              rw [ENNReal.ofReal_pow (by positivity),
                ENNReal.ofReal_div_of_pos (by positivity : (0 : ℝ) < 2),
                ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
      have htsum : ∑' j : ℕ, ENNReal.ofReal (sliceLipConst n K * d) * (1 / 2 : ℝ≥0∞) ^ j =
          ENNReal.ofReal (2 * sliceLipConst n K * d) := by
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric, htwo,
          show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring
      exact (measure_iUnion_le _).trans ((tsum_le_tsum hterm).trans_eq htsum)
    have hTv_sum : volume (⋃ j : ℕ, transHeights n Ω' I₀ v ((2 * d) / 2 ^ j)) ≤
        ENNReal.ofReal (4 * sliceLipConst n K * d) := by
      have hterm : ∀ j : ℕ, volume (transHeights n Ω' I₀ v ((2 * d) / 2 ^ j)) ≤
          ENNReal.ofReal (sliceLipConst n K * (2 * d)) * (1 / 2 : ℝ≥0∞) ^ j := by
        intro j
        have hrj : 0 < (2 * d) / 2 ^ j := by positivity
        have hrj_le : (2 * d) / 2 ^ j ≤ 2 * ρ / 5 := by
          have : (2 * d) / 2 ^ j ≤ 2 * d :=
            div_le_self (by positivity) (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
          linarith
        have hvb := volume_transHeights_le hn hK hR hΩ' hE' hcyl hv hrj hrj_le
        have hfin : volume (transHeights n Ω' I₀ v ((2 * d) / 2 ^ j)) ≠ ⊤ := by
          have hsub : transHeights n Ω' I₀ v ((2 * d) / 2 ^ j) ⊆ I₀ := by
            intro _ ht; exact ht.1
          exact ((measure_mono hsub).trans_lt measure_Icc_lt_top).ne
        rw [← ENNReal.ofReal_toReal hfin]
        calc
          ENNReal.ofReal (volume.real (transHeights n Ω' I₀ v ((2 * d) / 2 ^ j)))
              ≤ ENNReal.ofReal (sliceLipConst n K * ((2 * d) / 2 ^ j)) :=
                ENNReal.ofReal_le_ofReal hvb
          _ = ENNReal.ofReal (sliceLipConst n K * (2 * d)) * ENNReal.ofReal ((1 / 2 : ℝ) ^ j) := by
              rw [← ENNReal.ofReal_mul (by positivity)]
              congr 1; rw [one_div, inv_pow]; ring
          _ = ENNReal.ofReal (sliceLipConst n K * (2 * d)) * (1 / 2 : ℝ≥0∞) ^ j := by
              rw [ENNReal.ofReal_pow (by positivity),
                ENNReal.ofReal_div_of_pos (by positivity : (0 : ℝ) < 2),
                ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
      have htsum : ∑' j : ℕ, ENNReal.ofReal (sliceLipConst n K * (2 * d)) * (1 / 2 : ℝ≥0∞) ^ j =
          ENNReal.ofReal (4 * sliceLipConst n K * d) := by
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric, htwo,
          show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring
      exact (measure_iUnion_le _).trans ((tsum_le_tsum hterm).trans_eq htsum)
    calc
      volume Bbad ≤ volume (Su ∪ Sv ∪ ⋃ j : ℕ, transHeights n Ω' I₀ u (d / 2 ^ j)) +
            volume (⋃ j : ℕ, transHeights n Ω' I₀ v ((2 * d) / 2 ^ j)) := measure_union_le _ _
      _ ≤ (volume (Su ∪ Sv) + volume (⋃ j : ℕ, transHeights n Ω' I₀ u (d / 2 ^ j))) +
            volume (⋃ j : ℕ, transHeights n Ω' I₀ v ((2 * d) / 2 ^ j)) := by
          gcongr; exact measure_union_le _ _
      _ ≤ ((volume Su + volume Sv) + volume (⋃ j : ℕ, transHeights n Ω' I₀ u (d / 2 ^ j))) +
            volume (⋃ j : ℕ, transHeights n Ω' I₀ v ((2 * d) / 2 ^ j)) := by
          gcongr; exact measure_union_le _ _
      _ ≤ ((0 + 0) + ENNReal.ofReal (2 * sliceLipConst n K * d)) +
            ENNReal.ofReal (4 * sliceLipConst n K * d) := by
          rw [hSu_null, hSv_null]
          exact add_le_add (add_le_add le_rfl hTu_sum) hTv_sum
      _ = ENNReal.ofReal (6 * sliceLipConst n K * d) := by
          rw [zero_add, zero_add, ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; ring
  have hdiff_meas : MeasurableSet diffSet := by
    have hm1 := (measurable_verticalProfile hΩ' u).sub (measurable_verticalProfile hΩ' v)
    have hpre : {t : ℝ | verticalProfile n Ω' u t ≠ verticalProfile n Ω' v t} =
        (fun t ↦ verticalProfile n Ω' u t - verticalProfile n Ω' v t) ⁻¹' {0}ᶜ := by
      ext t; simp [sub_ne_zero]
    rw [show diffSet = I₀ ∩ {t | verticalProfile n Ω' u t ≠ verticalProfile n Ω' v t} from rfl,
      hpre]
    exact measurableSet_Icc.inter (hm1 (measurableSet_singleton 0).compl)
  have hpt : ∀ t ∈ I₀, |verticalProfile n Ω' u t - verticalProfile n Ω' v t| =
      Set.indicator diffSet (fun _ ↦ (1 : ℝ)) t := by
    intro t htI
    rw [Set.indicator_apply]
    by_cases hne : verticalProfile n Ω' u t = verticalProfile n Ω' v t
    · have hnot : t ∉ diffSet := fun h ↦ h.2 hne
      simp [hne, hnot]
    · have hmem : t ∈ diffSet := by exact ⟨htI, hne⟩
      simp only [hmem, ↓reduceIte]
      rcases verticalProfile_eq_zero_or_one n Ω' u t with hu0 | hu1 <;>
        rcases verticalProfile_eq_zero_or_one n Ω' v t with hv0 | hv1
      · simp [hu0, hv0] at hne
      · simp [hu0, hv1]
      · simp [hu1, hv0]
      · simp [hu1, hv1] at hne
  have hinter_eq : I₀ ∩ diffSet = diffSet := Set.inter_eq_right.mpr fun _ ht ↦ ht.1
  calc
    ∫ t in I₀, |verticalProfile n Ω' u t - verticalProfile n Ω' v t|
        = ∫ t in I₀, Set.indicator diffSet (fun _ ↦ (1 : ℝ)) t :=
          MeasureTheory.setIntegral_congr_fun measurableSet_Icc hpt
    _ = volume.real (I₀ ∩ diffSet) := by
        rw [MeasureTheory.setIntegral_indicator hdiff_meas,
          MeasureTheory.setIntegral_const, smul_eq_mul, mul_one]
    _ = volume.real diffSet := by rw [hinter_eq]
    _ ≤ 6 * sliceLipConst n K * d := by
        have h1 : volume diffSet ≤ ENNReal.ofReal (6 * sliceLipConst n K * d) :=
          (measure_mono hdiff_sub).trans hBbad_vol
        have h2 := ENNReal.toReal_mono ENNReal.ofReal_lt_top.ne h1
        rw [ENNReal.toReal_ofReal (by positivity)] at h2
        exact h2

end L1Lipschitz

end PaperLib.MeasureTheory
