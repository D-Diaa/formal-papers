/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.HarmonicAnalysis.WeightedOscillation.CubeJohnNirenberg

import TauCeti.MeasureTheory.Function.BoundedMeanOscillation.Log

/-!
# Weighted John–Nirenberg $L^p(w^{1-p})$ Moment Bound and Norm Equivalences

Proves the general $L^p(w^{1-p})$ moment bound from `μ.withDensity w`-exponential tail decay,
combines it with the weighted John–Nirenberg inequality (`CubeJohnNirenberg`) to deduce the
norm equivalences $\mathrm{BLO}_p(w) = \mathrm{BLO}(w)$ and $\mathrm{BMO}_p(w) = \mathrm{BMO}(w)$
(`1 ≤ p < ∞`) on both cubes (`ι → ℝ`) and Euclidean balls (`EuclideanSpace ℝ ι`), and records
non-degenerate logarithmic witnesses, all proved under standard Lean axioms.

## Main declarations

* `PaperLib.MeasureTheory.rpow_setLIntegral_rpow_mul_weight_div_le_of_withDensity_exp_decay`:
  `L^p(w^{1-p})` moment bound from `μ.withDensity w` exponential tail decay.
* `PaperLib.MeasureTheory.IsMuckenhouptOne.weightedBLOpSeminorm_le`,
  `PaperLib.MeasureTheory.IsMuckenhouptOne.weightedBLOpSeminorm_le_of_memWeightedBLO`,
  `PaperLib.MeasureTheory.IsMuckenhouptOne.memWeightedBLOp_iff_memWeightedBLO`: weighted
  $\mathrm{BLO}_p(w) = \mathrm{BLO}(w)$ equivalence on cubes (`ι → ℝ`).
* `PaperLib.MeasureTheory.IsMuckenhouptOne.weightedBMOpSeminorm_le`,
  `PaperLib.MeasureTheory.IsMuckenhouptOne.weightedBMOpSeminorm_le_of_memWeightedBMO`,
  `PaperLib.MeasureTheory.IsMuckenhouptOne.memWeightedBMOp_iff_memWeightedBMO`: weighted
  $\mathrm{BMO}_p(w) = \mathrm{BMO}(w)$ equivalence on cubes (`ι → ℝ`).
* `PaperLib.MeasureTheory.IsMuckenhouptOne.weightedBLOpSeminorm_le_euclidean`,
  `PaperLib.MeasureTheory.IsMuckenhouptOne.memWeightedBLOp_iff_memWeightedBLO_euclidean`,
  `PaperLib.MeasureTheory.IsMuckenhouptOne.weightedBMOpSeminorm_le_euclidean`,
  `PaperLib.MeasureTheory.IsMuckenhouptOne.memWeightedBMOp_iff_memWeightedBMO_euclidean`:
  Euclidean-ball equivalences on `EuclideanSpace ℝ ι`.
* `PaperLib.MeasureTheory.memWeightedBLOp_neg_log_norm_const_one`,
  `PaperLib.MeasureTheory.memWeightedBMOp_log_norm_const_one`: non-degenerate logarithmic witnesses.

## References

* R. R. Coifman and C. Fefferman, *Weighted norm inequalities for maximal functions and singular
  integrals*, Studia Math. 51 (1974), 241–250, doi:10.4064/sm-51-3-241-250.
* D. V. Cruz-Uribe, J. M. Martell, and C. Pérez, *Weights, Extrapolation and the Theory of
  Rubio de Francia*, Oper. Theory Adv. Appl. 215, Birkhäuser/Springer, Basel, 2011,
  doi:10.1007/978-3-0348-0072-3.
* J. García-Cuerva and J. L. Rubio de Francia, *Weighted Norm Inequalities and Related Topics*,
  North-Holland Math. Stud. 116, Elsevier, Amsterdam, 1985, doi:10.1016/s0304-0208(08)x7154-3.
* F. John and L. Nirenberg, *On functions of bounded mean oscillation*, Comm. Pure Appl. Math. 14
  (1961), 415–426, doi:10.1002/cpa.3160140317.
* B. Muckenhoupt, *Weighted Norm Inequalities for the Hardy Maximal Function*, Trans. Amer. Math.
  Soc. 165 (1972), 207–226, doi:10.1090/s0002-9947-1972-0293384-6.
-/

public section

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

namespace PaperLib.MeasureTheory

/-! ### 1. Weighted $L^p(w^{1-p})$ Moment Bound and Cube Norm Equivalences -/

section MomentAndCubeEquivalence

/-- **General $L^p(w^{1-p})$ moment bound from `withDensity` exponential tail decay**: on any
measure space `(α, μ)`, if `w` is a.e. positive finite and `μ.withDensity w`-exponential tail decay
holds for `g / w` on `E` with `0 < (μ.withDensity w) E < ∞`, then for `p > 0`,
`((∫⁻ x in E, g x ^ p * w x ^ (1 - p) ∂μ) / (μ.withDensity w) E) ^ (1 / p) ≤
  ENNReal.ofReal ((C₁ * p * Real.Gamma p) ^ (1 / p) / a)`. -/
theorem rpow_setLIntegral_rpow_mul_weight_div_le_of_withDensity_exp_decay {α : Type*}
    [MeasurableSpace α] (μ : Measure α) {w g : α → ℝ≥0∞} (hw : AEMeasurable w μ)
    (hw_pos : ∀ᵐ x ∂μ, 0 < w x ∧ w x < ∞) {E : Set α} (hE : MeasurableSet E)
    (hν_pos : 0 < (μ.withDensity w) E) (hν_top : (μ.withDensity w) E < ∞)
    (hg : AEMeasurable g (μ.restrict E)) {p C₁ a : ℝ} (hp : 0 < p) (hC₁ : 0 < C₁) (ha : 0 < a)
    (hdecay : ∀ lam : ℝ, 0 < lam →
      (μ.withDensity w) {x ∈ E | ENNReal.ofReal lam < g x / w x} ≤
        ENNReal.ofReal C₁ * (μ.withDensity w) E * ENNReal.ofReal (Real.exp (-(a * lam)))) :
    ((∫⁻ x in E, g x ^ p * w x ^ (1 - p) ∂μ) / (μ.withDensity w) E) ^ (1 / p) ≤
      ENNReal.ofReal ((C₁ * p * Real.Gamma p) ^ (1 / p) / a) := by
  have hint_eq : ∫⁻ x in E, g x ^ p * w x ^ (1 - p) ∂μ =
      ∫⁻ x in E, (g x / w x) ^ p * w x ∂μ := by
    refine lintegral_congr_ae ((ae_restrict_of_ae hw_pos).mono fun x ⟨hx0, hxtop⟩ ↦ ?_)
    dsimp only
    have hw1 : w x ^ (-p) * w x = w x ^ (1 - p) :=
      calc w x ^ (-p) * w x = w x ^ (-p) * w x ^ (1 : ℝ) := by rw [ENNReal.rpow_one]
        _ = w x ^ (-p + 1) := (ENNReal.rpow_add _ _ hx0.ne' hxtop.ne).symm
        _ = w x ^ (1 - p) := by rw [add_comm, sub_eq_add_neg]
    rw [← hw1, ENNReal.div_rpow_of_nonneg _ _ hp.le, ENNReal.div_eq_inv_mul, ← ENNReal.rpow_neg]
    ring
  have hdiv_meas : AEMeasurable (fun x ↦ g x / w x) (μ.restrict E) := hg.div hw.restrict
  have hlint_le : ∫⁻ x in E, g x ^ p * w x ^ (1 - p) ∂μ ≤
      (μ.withDensity w) E * ENNReal.ofReal (C₁ * (p * Real.Gamma p / a ^ p)) := by
    rw [hint_eq, setLIntegral_rpow_mul_weight_eq_lintegral_distribution μ hw hE hdiv_meas hp]
    calc ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (p * t ^ (p - 1)) *
          (μ.withDensity w) {x ∈ E | ENNReal.ofReal t < g x / w x}
      _ ≤ ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (p * t ^ (p - 1)) *
            (ENNReal.ofReal C₁ * (μ.withDensity w) E * ENNReal.ofReal (Real.exp (-(a * t)))) :=
          setLIntegral_mono' measurableSet_Ioi fun t (ht : 0 < t) ↦
            mul_le_mul_right (hdecay t ht) _
      _ = ((μ.withDensity w) E * ENNReal.ofReal C₁) *
            ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (p * t ^ (p - 1) * Real.exp (-(a * t))) := by
          rw [← lintegral_const_mul' _ _ (ENNReal.mul_ne_top hν_top.ne ENNReal.ofReal_ne_top)]
          refine setLIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
          rw [ENNReal.ofReal_mul (mul_nonneg hp.le (Real.rpow_nonneg ht.le _)),
            ENNReal.ofReal_mul hp.le]; ring
      _ = (μ.withDensity w) E * ENNReal.ofReal (C₁ * (p * Real.Gamma p / a ^ p)) := by
          rw [lintegral_Ioi_rpow_mul_exp_neg_mul hp ha, mul_assoc, ← ENNReal.ofReal_mul hC₁.le]
  have hdiv := (ENNReal.div_le_iff hν_pos.ne' hν_top.ne).mpr (hlint_le.trans_eq (mul_comm _ _))
  have hG : 0 < Real.Gamma p := Real.Gamma_pos_of_pos hp
  calc ((∫⁻ x in E, g x ^ p * w x ^ (1 - p) ∂μ) / (μ.withDensity w) E) ^ (1 / p)
    _ ≤ ENNReal.ofReal (C₁ * (p * Real.Gamma p / a ^ p)) ^ (1 / p) :=
        ENNReal.rpow_le_rpow hdiv (by positivity)
    _ = ENNReal.ofReal ((C₁ * p * Real.Gamma p) ^ (1 / p) / a) := by
        rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)]
        congr 1; rw [show C₁ * (p * Real.Gamma p / a ^ p) = (C₁ * p * Real.Gamma p) / a ^ p by ring,
          Real.div_rpow (by positivity) (by positivity), ← Real.rpow_mul ha.le,
          mul_one_div_cancel hp.ne', Real.rpow_one]

variable {ι : Type*} [Fintype ι]

private lemma rpow_ball_div_le_of_withDensity_exp_decay {w g : (ι → ℝ) → ℝ≥0∞}
    (hw : IsMuckenhouptOne (volume : Measure (ι → ℝ)) w) {c : ι → ℝ} {r : ℝ} (hr : 0 < r)
    (hg : AEMeasurable g (volume.restrict (ball c r))) {M : ℝ≥0∞} {p : ℝ} (hp : 0 < p)
    (hosc : (∫⁻ x in ball c r, g x ∂volume) / (volume.withDensity w) (ball c r) ≤ M)
    (hdecay : 0 < M → M < ∞ → ∀ lam : ℝ, 0 < lam →
      (volume.withDensity w) {x ∈ ball c r | ENNReal.ofReal lam < g x / w x} ≤
        ENNReal.ofReal (Real.exp 1) * (volume.withDensity w) (ball c r) *
          ENNReal.ofReal (Real.exp (-(lam / (2 ^ Fintype.card ι * Real.exp 1 *
            (muckenhouptOneConst (volume : Measure (ι → ℝ)) w).toReal * M.toReal))))) :
    ((∫⁻ x in ball c r, g x ^ p * w x ^ (1 - p) ∂volume) /
        (volume.withDensity w) (ball c r)) ^ (1 / p) ≤
      ENNReal.ofReal ((muckenhouptOneConst (volume : Measure (ι → ℝ)) w).toReal *
        (Real.exp 1 * p * Real.Gamma p) ^ (1 / p) * (2 ^ Fintype.card ι * Real.exp 1)) * M := by
  have hAt := (isMuckenhouptOne_iff_muckenhouptOneConst_lt_top.mp hw).2.2.ne
  have hA_pos :=
    ENNReal.toReal_pos (zero_lt_one.trans_le hw.one_le_muckenhouptOneConst_volume).ne' hAt
  have hG_pos := Real.Gamma_pos_of_pos hp
  rcases eq_or_ne M ∞ with rfl | hMt
  · rw [ENNReal.mul_top (ENNReal.ofReal_pos.2 (by positivity)).ne']; exact le_top
  have hν_pos : 0 < (volume.withDensity w) (ball c r) :=
    (hw.isMuckenhouptWeight one_lt_two).withDensity_ball_pos (Metric.measure_ball_pos volume c hr)
  have hν_top : (volume.withDensity w) (ball c r) < ∞ :=
    (hw.isMuckenhouptWeight one_lt_two).withDensity_ball_lt_top one_lt_two hr measure_ball_lt_top
  rcases eq_or_ne M 0 with rfl | hM0
  · rw [nonpos_iff_eq_zero, ENNReal.div_eq_zero_iff] at hosc
    have hae0 := (lintegral_eq_zero_iff' hg).1 (hosc.resolve_right hν_top.ne)
    have hmp : AEMeasurable (fun x ↦ g x ^ p * w x ^ (1 - p)) (volume.restrict (ball c r)) :=
      (hg.pow_const p).mul (hw.1.restrict.pow_const (1 - p))
    have hint0 : ∫⁻ x in ball c r, g x ^ p * w x ^ (1 - p) ∂volume = 0 := by
      rw [lintegral_eq_zero_iff' hmp]; exact hae0.mono fun x hx ↦ by simp [hx, hp]
    simp [hint0, hp]
  have hM_pos := ENNReal.toReal_pos hM0 hMt
  let a : ℝ := (2 ^ Fintype.card ι * Real.exp 1 *
    (muckenhouptOneConst (volume : Measure (ι → ℝ)) w).toReal * M.toReal)⁻¹
  have ha : 0 < a := by positivity
  have hmom := rpow_setLIntegral_rpow_mul_weight_div_le_of_withDensity_exp_decay volume hw.1 hw.2.1
    measurableSet_ball hν_pos hν_top hg hp (Real.exp_pos 1) ha fun lam hlam ↦ by
      simpa only [a, inv_mul_eq_div] using hdecay (pos_iff_ne_zero.mpr hM0)
        (lt_top_iff_ne_top.mpr hMt) lam hlam
  refine hmom.trans_eq ?_
  rw [← ENNReal.ofReal_toReal hMt, ← ENNReal.ofReal_mul (by positivity)]
  congr 1; dsimp [a]; rw [div_inv_eq_mul]; ring

/-- **Weighted $\mathrm{BLO}_p(w) \le C \mathrm{BLO}(w)$ on cubes (`ι → ℝ`)** (`0 < p`). -/
theorem IsMuckenhouptOne.weightedBLOpSeminorm_le {w : (ι → ℝ) → ℝ≥0∞}
    (hw : IsMuckenhouptOne (volume : Measure (ι → ℝ)) w) {f : (ι → ℝ) → ℝ}
    (hf : AEMeasurable f volume) {p : ℝ} (hp : 0 < p) :
    weightedBLOpSeminorm p w f volume ≤
      ENNReal.ofReal ((muckenhouptOneConst (volume : Measure (ι → ℝ)) w).toReal *
        (Real.exp 1 * p * Real.Gamma p) ^ (1 / p) * (2 ^ Fintype.card ι * Real.exp 1)) *
        weightedBLOSeminorm w f volume := by
  rcases isEmpty_or_nonempty ι with hE | hNE
  · have hf_const : f = fun _ ↦ f 0 := funext fun x ↦ congrArg f (Subsingleton.elim x 0)
    rw [hf_const, weightedBLOpSeminorm_const hp]; exact zero_le
  refine MeasureTheory.weightedBLOpSeminorm_le fun c r ↦ ?_
  rcases le_or_gt r 0 with hr | hr; · simp [ball_eq_empty.2 hr, hp]
  exact rpow_ball_div_le_of_withDensity_exp_decay hw hr (aemeasurable_eLowerOsc hf.restrict) hp
    (ball_le_weightedBLOSeminorm w f volume c r) fun _ _ lam _ ↦
      hw.withDensity_lt_eLowerOsc_div_le hf c r lam

/-- **Weighted $\mathrm{BLO}_p(w) \le C \mathrm{BLO}(w)$** for `MemWeightedBLO` and `0 < p`. -/
theorem IsMuckenhouptOne.weightedBLOpSeminorm_le_of_memWeightedBLO {w : (ι → ℝ) → ℝ≥0∞}
    (hw : IsMuckenhouptOne (volume : Measure (ι → ℝ)) w) {f : (ι → ℝ) → ℝ}
    (hf : MemWeightedBLO w f volume) {p : ℝ} (hp : 0 < p) :
    weightedBLOpSeminorm p w f volume ≤
      ENNReal.ofReal ((muckenhouptOneConst (volume : Measure (ι → ℝ)) w).toReal *
        (Real.exp 1 * p * Real.Gamma p) ^ (1 / p) * (2 ^ Fintype.card ι * Real.exp 1)) *
        weightedBLOSeminorm w f volume :=
  IsMuckenhouptOne.weightedBLOpSeminorm_le hw
    hf.locallyIntegrable.aestronglyMeasurable.aemeasurable hp

/-- **Two-sided equivalence $\mathrm{BLO}_p(w) = \mathrm{BLO}(w)$ on cubes (`ι → ℝ`)** (`1 ≤ p`). -/
theorem IsMuckenhouptOne.memWeightedBLOp_iff_memWeightedBLO {w : (ι → ℝ) → ℝ≥0∞}
    (hw : IsMuckenhouptOne (volume : Measure (ι → ℝ)) w) {f : (ι → ℝ) → ℝ} {p : ℝ} (hp : 1 ≤ p) :
    MemWeightedBLOp p w f volume ↔ MemWeightedBLO w f volume :=
  ⟨hw.memWeightedBLO_of_memWeightedBLOp hp, fun hf ↦ memWeightedBLOp_iff.2 ⟨hf.locallyIntegrable,
    (IsMuckenhouptOne.weightedBLOpSeminorm_le_of_memWeightedBLO hw hf
      (zero_lt_one.trans_le hp)).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.seminorm_lt_top)⟩⟩

/-- **Weighted $\mathrm{BMO}_p(w) \le C \mathrm{BMO}(w)$ on cubes (`ι → ℝ`)** (`0 < p`). -/
theorem IsMuckenhouptOne.weightedBMOpSeminorm_le {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] {w : (ι → ℝ) → ℝ≥0∞}
    (hw : IsMuckenhouptOne (volume : Measure (ι → ℝ)) w) {f : (ι → ℝ) → F}
    (hf : AEStronglyMeasurable f volume) {p : ℝ} (hp : 0 < p) :
    weightedBMOpSeminorm p w f volume ≤
      ENNReal.ofReal ((muckenhouptOneConst (volume : Measure (ι → ℝ)) w).toReal *
        (Real.exp 1 * p * Real.Gamma p) ^ (1 / p) * (2 ^ Fintype.card ι * Real.exp 1)) *
        weightedBMOSeminorm w f volume := by
  rcases isEmpty_or_nonempty ι with hE | hNE
  · have hf_const : f = fun _ ↦ f 0 := funext fun x ↦ congrArg f (Subsingleton.elim x 0)
    rw [hf_const, weightedBMOpSeminorm_const hp]; exact zero_le
  refine MeasureTheory.weightedBMOpSeminorm_le fun c r ↦ ?_
  rcases le_or_gt r 0 with hr | hr; · simp [ball_eq_empty.2 hr, hp]
  exact rpow_ball_div_le_of_withDensity_exp_decay hw hr
    (hf.restrict.sub aestronglyMeasurable_const).eNorm hp
    (ball_le_weightedBMOSeminorm w f volume c r) fun _ _ lam _ ↦
      hw.withDensity_lt_enorm_sub_setAverage_div_le hf c r lam

/-- **Weighted $\mathrm{BMO}_p(w) \le C \mathrm{BMO}(w)$** for `MemWeightedBMO` and `0 < p`. -/
theorem IsMuckenhouptOne.weightedBMOpSeminorm_le_of_memWeightedBMO {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {w : (ι → ℝ) → ℝ≥0∞}
    (hw : IsMuckenhouptOne (volume : Measure (ι → ℝ)) w) {f : (ι → ℝ) → F}
    (hf : MemWeightedBMO w f volume) {p : ℝ} (hp : 0 < p) :
    weightedBMOpSeminorm p w f volume ≤
      ENNReal.ofReal ((muckenhouptOneConst (volume : Measure (ι → ℝ)) w).toReal *
        (Real.exp 1 * p * Real.Gamma p) ^ (1 / p) * (2 ^ Fintype.card ι * Real.exp 1)) *
        weightedBMOSeminorm w f volume :=
  IsMuckenhouptOne.weightedBMOpSeminorm_le hw hf.locallyIntegrable.aestronglyMeasurable hp

/-- **Two-sided equivalence $\mathrm{BMO}_p(w) = \mathrm{BMO}(w)$ on cubes (`ι → ℝ`)** (`1 ≤ p`). -/
theorem IsMuckenhouptOne.memWeightedBMOp_iff_memWeightedBMO {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {w : (ι → ℝ) → ℝ≥0∞}
    (hw : IsMuckenhouptOne (volume : Measure (ι → ℝ)) w) {f : (ι → ℝ) → F} {p : ℝ} (hp : 1 ≤ p) :
    MemWeightedBMOp p w f volume ↔ MemWeightedBMO w f volume :=
  ⟨hw.memWeightedBMO_of_memWeightedBMOp hp, fun hf ↦ memWeightedBMOp_iff.2 ⟨hf.locallyIntegrable,
    (IsMuckenhouptOne.weightedBMOpSeminorm_le_of_memWeightedBMO hw hf
      (zero_lt_one.trans_le hp)).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.seminorm_lt_top)⟩⟩

end MomentAndCubeEquivalence

/-! ### 2. Euclidean Ball Equivalences and Non-Degenerate Witnesses -/

section EuclideanAndWitnesses

variable {ι : Type*} [Fintype ι]

private lemma euclidean_cube_const_le {w : EuclideanSpace ℝ ι → ℝ≥0∞}
    (hw' : IsMuckenhouptOne (volume : Measure (ι → ℝ)) (w ∘ WithLp.toLp 2))
    (hconst : muckenhouptOneConst (volume : Measure (ι → ℝ)) (w ∘ WithLp.toLp 2) ≤
      ENNReal.ofReal (√(Fintype.card ι) ^ Fintype.card ι) *
        muckenhouptOneConst (volume : Measure (EuclideanSpace ℝ ι)) w)
    (p : ℝ) :
    ENNReal.ofReal ((muckenhouptOneConst (volume : Measure (ι → ℝ))
        (w ∘ WithLp.toLp 2)).toReal *
      (Real.exp 1 * p * Real.Gamma p) ^ (1 / p) * (2 ^ Fintype.card ι * Real.exp 1)) ≤
    ENNReal.ofReal (√(Fintype.card ι) ^ Fintype.card ι) *
      muckenhouptOneConst (volume : Measure (EuclideanSpace ℝ ι)) w *
      ENNReal.ofReal ((Real.exp 1 * p * Real.Gamma p) ^ (1 / p) *
        (2 ^ Fintype.card ι * Real.exp 1)) := by
  rw [mul_assoc (muckenhouptOneConst volume (w ∘ WithLp.toLp 2)).toReal,
    ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal (isMuckenhouptOne_iff_muckenhouptOneConst_lt_top.mp hw').2.2.ne]
  exact mul_le_mul_left hconst _

/-- **Weighted $\mathrm{BLO}_p(w) \le C \mathrm{BLO}(w)$ on Euclidean balls (`EuclideanSpace ℝ ι`)**
(`1 ≤ p`). -/
theorem IsMuckenhouptOne.weightedBLOpSeminorm_le_euclidean {w : EuclideanSpace ℝ ι → ℝ≥0∞}
    (hw : IsMuckenhouptOne (volume : Measure (EuclideanSpace ℝ ι)) w)
    {f : EuclideanSpace ℝ ι → ℝ} (hf : AEMeasurable f volume) {p : ℝ} (hp : 1 ≤ p) :
    weightedBLOpSeminorm p w f volume ≤
      ENNReal.ofReal (√(Fintype.card ι) ^ Fintype.card ι) ^ 6 *
        muckenhouptOneConst (volume : Measure (EuclideanSpace ℝ ι)) w ^ 3 *
        ENNReal.ofReal ((Real.exp 1 * p * Real.Gamma p) ^ (1 / p) *
          (2 ^ Fintype.card ι * Real.exp 1)) *
        weightedBLOSeminorm w f volume := by
  rcases isEmpty_or_nonempty ι with hE | hNE
  · have hf_const : f = fun _ ↦ f 0 := funext fun x ↦ congrArg f (Subsingleton.elim x 0)
    rw [hf_const, weightedBLOpSeminorm_const (zero_lt_one.trans_le hp)]; exact zero_le
  let K := ENNReal.ofReal (√(Fintype.card ι) ^ Fintype.card ι)
  let A := muckenhouptOneConst (volume : Measure (EuclideanSpace ℝ ι)) w
  let w' := w ∘ WithLp.toLp 2; let f' := f ∘ WithLp.toLp 2
  obtain ⟨hw', hw'_const⟩ := hw.comp_toLp
  have hf' := hf.comp_quasiMeasurePreserving (PiLp.volume_preserving_toLp ι).quasiMeasurePreserving
  have h1 : (1 : ℝ≥0∞) ≤ K := ENNReal.one_le_ofReal.mpr
    (one_le_pow₀ (Real.one_le_sqrt.mpr (by exact_mod_cast Fintype.card_pos)))
  have hKA1 : 1 ≤ K * (K * A) :=
    one_le_mul_of_one_le_of_one_le h1 (one_le_mul_of_one_le_of_one_le h1
      hw.one_le_muckenhouptOneConst_addHaar)
  have hK2A : (K * muckenhouptOneConst (volume : Measure (ι → ℝ)) w') ^ (1 / p) ≤ K ^ 2 * A :=
    calc (K * muckenhouptOneConst (volume : Measure (ι → ℝ)) w') ^ (1 / p)
      _ ≤ (K * (K * A)) ^ (1 / p) :=
          ENNReal.rpow_le_rpow (mul_le_mul_right hw'_const K) (by positivity)
      _ ≤ (K * (K * A)) ^ (1 : ℝ) :=
          ENNReal.rpow_le_rpow_of_exponent_le hKA1 (div_le_self zero_le_one hp)
      _ = K ^ 2 * A := by rw [ENNReal.rpow_one]; ring
  let C₀ := ENNReal.ofReal ((Real.exp 1 * p * Real.Gamma p) ^ (1 / p) *
    (2 ^ Fintype.card ι * Real.exp 1))
  calc weightedBLOpSeminorm p w f volume
    _ ≤ (K * muckenhouptOneConst (volume : Measure (ι → ℝ)) w') ^ (1 / p) *
          weightedBLOpSeminorm p w' f' volume := hw'.weightedBLOpSeminorm_comp_ofLp_le f' hp
    _ ≤ (K ^ 2 * A) * (K * A * C₀ * weightedBLOSeminorm w' f' volume) :=
        mul_le_mul hK2A ((IsMuckenhouptOne.weightedBLOpSeminorm_le hw' hf'
          (zero_lt_one.trans_le hp)).trans
          (mul_le_mul_left (euclidean_cube_const_le hw' hw'_const p) _)) zero_le zero_le
    _ ≤ (K ^ 2 * A) * (K * A * C₀ * (K ^ 2 * (K * A) * weightedBLOSeminorm w f volume)) := by
        gcongr
        exact (hw'.weightedBLOSeminorm_le_comp_ofLp f').trans
          (mul_le_mul_left (mul_le_mul_right hw'_const _) _)
    _ = K ^ 6 * A ^ 3 * C₀ * weightedBLOSeminorm w f volume := by ring

/-- **Two-sided equivalence $\mathrm{BLO}_p(w) = \mathrm{BLO}(w)$ on Euclidean balls** (`1 ≤ p`). -/
theorem IsMuckenhouptOne.memWeightedBLOp_iff_memWeightedBLO_euclidean
    {w : EuclideanSpace ℝ ι → ℝ≥0∞}
    (hw : IsMuckenhouptOne (volume : Measure (EuclideanSpace ℝ ι)) w)
    {f : EuclideanSpace ℝ ι → ℝ} {p : ℝ} (hp : 1 ≤ p) :
    MemWeightedBLOp p w f volume ↔ MemWeightedBLO w f volume := by
  rcases isEmpty_or_nonempty ι with hE | hNE
  · have hf_const : f = fun _ ↦ f 0 := funext fun x ↦ congrArg f (Subsingleton.elim x 0)
    rw [hf_const]; exact ⟨fun _ ↦ memWeightedBLO_const w (f 0),
      fun _ ↦ memWeightedBLOp_const (zero_lt_one.trans_le hp) w (f 0)⟩
  rw [← hw.memWeightedBLOp_comp_toLp_iff f hp, ← hw.memWeightedBLO_comp_toLp_iff f]
  exact IsMuckenhouptOne.memWeightedBLOp_iff_memWeightedBLO hw.comp_toLp.1 hp

/-- **Weighted $\mathrm{BMO}_p(w) \le C \mathrm{BMO}(w)$ on Euclidean balls (`EuclideanSpace ℝ ι`)**
(`1 ≤ p`). -/
theorem IsMuckenhouptOne.weightedBMOpSeminorm_le_euclidean {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] {w : EuclideanSpace ℝ ι → ℝ≥0∞}
    (hw : IsMuckenhouptOne (volume : Measure (EuclideanSpace ℝ ι)) w)
    {f : EuclideanSpace ℝ ι → F} (hf : AEStronglyMeasurable f volume) {p : ℝ} (hp : 1 ≤ p) :
    weightedBMOpSeminorm p w f volume ≤
      4 * ENNReal.ofReal (√(Fintype.card ι) ^ Fintype.card ι) ^ 6 *
        muckenhouptOneConst (volume : Measure (EuclideanSpace ℝ ι)) w ^ 3 *
        ENNReal.ofReal ((Real.exp 1 * p * Real.Gamma p) ^ (1 / p) *
          (2 ^ Fintype.card ι * Real.exp 1)) *
        weightedBMOSeminorm w f volume := by
  rcases isEmpty_or_nonempty ι with hE | hNE
  · have hf_const : f = fun _ ↦ f 0 := funext fun x ↦ congrArg f (Subsingleton.elim x 0)
    rw [hf_const, weightedBMOpSeminorm_const (zero_lt_one.trans_le hp)]; exact zero_le
  let K := ENNReal.ofReal (√(Fintype.card ι) ^ Fintype.card ι)
  let A := muckenhouptOneConst (volume : Measure (EuclideanSpace ℝ ι)) w
  let w' := w ∘ WithLp.toLp 2; let f' := f ∘ WithLp.toLp 2
  obtain ⟨hw', hw'_const⟩ := hw.comp_toLp
  have hf' := hf.comp_quasiMeasurePreserving (PiLp.volume_preserving_toLp ι).quasiMeasurePreserving
  let C₀ := ENNReal.ofReal ((Real.exp 1 * p * Real.Gamma p) ^ (1 / p) *
    (2 ^ Fintype.card ι * Real.exp 1))
  calc weightedBMOpSeminorm p w f volume
    _ ≤ 2 * K * muckenhouptOneConst (volume : Measure (ι → ℝ)) w' *
          weightedBMOpSeminorm p w' f' volume := hw'.weightedBMOpSeminorm_comp_ofLp_le hf' hp
    _ ≤ (2 * K * (K * A)) * (K * A * C₀ * weightedBMOSeminorm w' f' volume) :=
        mul_le_mul (mul_le_mul_right hw'_const _)
          ((IsMuckenhouptOne.weightedBMOpSeminorm_le hw' hf' (zero_lt_one.trans_le hp)).trans
            (mul_le_mul_left (euclidean_cube_const_le hw' hw'_const p) _)) zero_le zero_le
    _ ≤ (2 * K * (K * A)) * (K * A * C₀ *
          (2 * K ^ 2 * (K * A) * weightedBMOSeminorm w f volume)) := by
        gcongr
        exact (hw'.weightedBMOSeminorm_le_comp_ofLp hf').trans
          (mul_le_mul_left (mul_le_mul_right hw'_const _) _)
    _ = 4 * K ^ 6 * A ^ 3 * C₀ * weightedBMOSeminorm w f volume := by ring

/-- **Two-sided equivalence $\mathrm{BMO}_p(w) = \mathrm{BMO}(w)$ on Euclidean balls** (`1 ≤ p`). -/
theorem IsMuckenhouptOne.memWeightedBMOp_iff_memWeightedBMO_euclidean {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {w : EuclideanSpace ℝ ι → ℝ≥0∞}
    (hw : IsMuckenhouptOne (volume : Measure (EuclideanSpace ℝ ι)) w)
    {f : EuclideanSpace ℝ ι → F} {p : ℝ} (hp : 1 ≤ p) :
    MemWeightedBMOp p w f volume ↔ MemWeightedBMO w f volume := by
  rcases isEmpty_or_nonempty ι with hE | hNE
  · have hf_const : f = fun _ ↦ f 0 := funext fun x ↦ congrArg f (Subsingleton.elim x 0)
    rw [hf_const]; exact ⟨fun _ ↦ memWeightedBMO_const w (f 0),
      fun _ ↦ memWeightedBMOp_const (zero_lt_one.trans_le hp) w (f 0)⟩
  rw [← hw.memWeightedBMOp_comp_toLp_iff f hp, ← hw.memWeightedBMO_comp_toLp_iff f]
  exact IsMuckenhouptOne.memWeightedBMOp_iff_memWeightedBMO hw.comp_toLp.1 hp

/-- **Non-degenerate $\mathrm{BLO}_p(1)$ witness**: `-log ‖x‖` belongs to
`MemWeightedBLOp p (fun _ ↦ 1)` on `EuclideanSpace ℝ ι` for every `1 ≤ p`. -/
theorem memWeightedBLOp_neg_log_norm_const_one {p : ℝ} (hp : 1 ≤ p) :
    MemWeightedBLOp p (fun _ : EuclideanSpace ℝ ι ↦ (1 : ℝ≥0∞))
      (fun x ↦ -Real.log ‖x‖) volume :=
  (IsMuckenhouptOne.memWeightedBLOp_iff_memWeightedBLO_euclidean
    (isMuckenhouptOne_const (volume : Measure (EuclideanSpace ℝ ι)) one_pos
      ENNReal.one_lt_top) hp).2
    (memWeightedBLO_const_one_iff.2 memMetricBLO_neg_log_norm)

/-- **Non-degenerate $\mathrm{BMO}_p(1)$ witness**: `log ‖x‖` belongs to
`MemWeightedBMOp p (fun _ ↦ 1)` on `EuclideanSpace ℝ ι` for every `1 ≤ p`. -/
theorem memWeightedBMOp_log_norm_const_one {p : ℝ} (hp : 1 ≤ p) :
    MemWeightedBMOp p (fun _ : EuclideanSpace ℝ ι ↦ (1 : ℝ≥0∞))
      (fun x ↦ Real.log ‖x‖) volume :=
  (IsMuckenhouptOne.memWeightedBMOp_iff_memWeightedBMO_euclidean
    (isMuckenhouptOne_const (volume : Measure (EuclideanSpace ℝ ι)) one_pos
      ENNReal.one_lt_top) hp).2
    (memWeightedBMO_const_one_iff.2 TauCeti.memBMO_log_norm)

end EuclideanAndWitnesses

end PaperLib.MeasureTheory

end
