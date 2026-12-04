module

public import PaperLib.MeasureTheory.Function.OrliczWeight

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Canonical Examples and Sharpness Witnesses for Kołodziej Weights and Condition `(I)`

Complementing `PaperLib.MeasureTheory.Function.OrliczWeight`, this module proves that the
standard power weights `t ↦ t ^ p` (`p > 1`) and logarithmic weights `t ↦ t * (log (e + t)) ^ p`
satisfy Kołodziej's Condition `(K)` and Condition `(I)` in their sharp parameter ranges, together
with positive non-vacuity and negative non-tautology witnesses (`expYoung` and `t ↦ t`).

## Main declarations

* `MeasureTheory.isKolodziejWeight_rpow`, `MeasureTheory.satisfiesConditionI_rpow`.
* `MeasureTheory.isKolodziejWeight_logPow`, `MeasureTheory.satisfiesConditionI_logPow`.
* `MeasureTheory.not_satisfiesAsympDelta2_expYoung`, `MeasureTheory.exists_satisfiesAsympDelta2`,
  `MeasureTheory.exists_not_satisfiesAsympDelta2`.
* `MeasureTheory.not_isKolodziejWeight_id`, `MeasureTheory.exists_isKolodziejWeight`,
  `MeasureTheory.exists_not_isKolodziejWeight`.
* `MeasureTheory.not_satisfiesConditionI_id`, `MeasureTheory.exists_satisfiesConditionI`,
  `MeasureTheory.exists_not_satisfiesConditionI`.
-/

public noncomputable section

open Filter Set Topology
open scoped ENNReal NNReal

namespace MeasureTheory

section CanonicalExamplesAndWitnesses

private lemma log_exp_one_add_ge_one {t : ℝ} (ht : 0 ≤ t) : 1 ≤ Real.log (Real.exp 1 + t) :=
  (Real.log_exp 1).symm.trans_le (Real.log_le_log (Real.exp_pos 1) (le_add_of_nonneg_right ht))

private lemma log_exp_one_add_ge_of_exp_le {u t : ℝ} (hut : Real.exp u ≤ t) :
    u ≤ Real.log (Real.exp 1 + t) :=
  (Real.log_exp u).symm.trans_le
    (Real.log_le_log (Real.exp_pos u) (by linarith [Real.exp_pos (1 : ℝ)]))

private lemma ofRealYoung_le_mul_of_real {w : ℝ → ℝ} {K : ℝ} (hK : 0 ≤ K) {t : ℝ≥0}
    (h : w (2 * (t : ℝ)) ≤ K * w (t : ℝ)) :
    ofRealYoung w (2 * t) ≤ (Real.toNNReal K : ℝ≥0∞) * ofRealYoung w t := by
  rw [ofRealYoung_apply, ofRealYoung_apply, NNReal.coe_mul, NNReal.coe_ofNat,
    ← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal K hK, ← ENNReal.ofReal_mul hK]
  exact ENNReal.ofReal_le_ofReal h

/-- **Power weights `t ↦ t ^ p` (`p > 1`, `n ≥ 1`) satisfy Condition `(K)`**. -/
theorem isKolodziejWeight_rpow {n : ℕ} (hn : 1 ≤ n) {p : ℝ} (hp : 1 < p) :
    IsKolodziejWeight n (fun t : ℝ ↦ t ^ p) := by
  have hp0 : 0 < p := zero_lt_one.trans hp; have hp_sub : 0 < p - 1 := sub_pos.2 hp
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have h_eq_pow : ofRealYoung (fun t : ℝ ↦ t ^ p) = powerYoung p := by
    ext t; rw [ofRealYoung_apply, powerYoung_apply, ← ENNReal.ofReal_coe_nnreal,
      ENNReal.ofReal_rpow_of_nonneg t.coe_nonneg hp0.le]
  have hsup : Tendsto (fun t : ℝ ↦ t ^ p / t) atTop atTop :=
    (tendsto_rpow_atTop hp_sub).congr'
      ((eventually_gt_atTop (0 : ℝ)).mono fun _ ht ↦ by rw [Real.rpow_sub ht, Real.rpow_one])
  let h : ℝ → ℝ := fun u ↦ max 2 (Real.exp ((p - 1) * u))
  have hh_int : IntegrableOn (fun u ↦ (h u) ^ (-(1 : ℝ) / (n : ℝ))) (Ioi 1) := by
    refine (integrableOn_exp_mul_Ioi (div_neg_of_neg_of_pos (neg_neg_of_pos hp_sub) hn0) 1).mono'
      ((measurable_const.max
        (Real.measurable_exp.comp (measurable_const.mul measurable_id))).pow_const
          _).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u _
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]
    exact (Real.rpow_le_rpow_of_nonpos (Real.exp_pos _) (le_max_right 2 _)
      (div_nonpos_of_nonpos_of_nonneg (by norm_num) hn0.le)).trans_eq
      (by rw [← Real.exp_mul]; congr 1; ring)
  have hasymp : AsympEquivPos (fun t : ℝ ↦ t ^ p) (orliczProfile h) := by
    rw [asympEquivPos_iff]
    refine ⟨(2 ^ (p - 1))⁻¹, 1, max (Real.exp 1) (Real.exp (Real.log 2 / (p - 1))),
      by positivity, zero_lt_one, fun t ht ↦ ?_⟩
    have ht_e : Real.exp 1 ≤ t := (le_max_left _ _).trans ht
    have ht0 : 0 < t := (Real.exp_pos 1).trans_le ht_e
    have hlog_ge : Real.log 2 ≤ (p - 1) * Real.log (Real.exp 1 + t) := by
      linarith [(div_le_iff₀ hp_sub).1 (log_exp_one_add_ge_of_exp_le ((le_max_right _ _).trans ht))]
    rw [orliczProfile_apply, show h (Real.log (Real.exp 1 + t)) = (Real.exp 1 + t) ^ (p - 1) by
      dsimp [h]
      rw [max_eq_right ((Real.exp_log two_pos).symm.trans_le (Real.exp_le_exp.2 hlog_ge)),
        mul_comm, ← Real.rpow_def_of_pos (by positivity)]]
    have hhigh : (Real.exp 1 + t) ^ (p - 1) ≤ 2 ^ (p - 1) * t ^ (p - 1) :=
      Real.mul_rpow two_pos.le ht0.le ▸ Real.rpow_le_rpow (by positivity) (by linarith) hp_sub.le
    have htp : t * t ^ (p - 1) = t ^ p := by
      rw [← Real.rpow_one_add' ht0.le (by linarith)]; congr 1; ring
    refine ⟨(inv_mul_le_iff₀ (by positivity)).2 ((mul_le_mul_of_nonneg_left hhigh ht0.le).trans_eq
      (by rw [← mul_assoc, mul_comm t, mul_assoc, htp])), ?_⟩
    rw [one_mul, ← htp]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow ht0.le (by linarith [Real.exp_pos (1 : ℝ)]) hp_sub.le) ht0.le
  exact isKolodziejWeight_iff.2 ⟨h_eq_pow ▸ isYoungFunction_powerYoung hp.le,
    h_eq_pow ▸ (satisfiesDelta2_powerYoung hp0.le).satisfiesAsympDelta2,
    fun _ ht ↦ Real.rpow_nonneg ht p, hsup,
    ⟨h, fun _ _ _ _ hab ↦ max_le_max_left 2
      (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hab hp_sub.le)),
      fun _ _ ↦ one_lt_two.trans_le (le_max_left 2 _), hh_int, hasymp⟩⟩

/-- **Power weights `t ↦ t ^ p` (`p > 1`, `n ≥ 1`) satisfy Condition `(I)`**. -/
theorem satisfiesConditionI_rpow {n : ℕ} (hn : 1 ≤ n) {p : ℝ} (hp : 1 < p) :
    SatisfiesConditionI n (fun t : ℝ ↦ t ^ p) := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn; set q : ℝ := (1 + p) / 2
  have hq1 : 1 < q := by dsimp [q]; linarith
  have hqp : q < p := by dsimp [q]; linarith
  have hq0 : 0 < q := zero_lt_one.trans hq1; have hp0 : 0 < p := zero_lt_one.trans hp
  rw [satisfiesConditionI_iff]
  refine ⟨isKolodziejWeight_rpow hn hp, fun t : ℝ ↦ t ^ q, isKolodziejWeight_rpow hn hq1,
    fun a ha ↦ ?_⟩
  set b : ℝ := a * (p - q) / (p * q)
  have hb : 0 < b := div_pos (mul_pos ha (sub_pos.2 hqp)) (mul_pos hp0 hq0)
  let k : ℝ → ℝ := fun s ↦ Real.exp (b * s)
  have hk_int : IntegrableOn (fun s ↦ (k s) ^ (-(1 : ℝ) / (n : ℝ))) (Ioi 1) :=
    (show (fun s : ℝ ↦ (k s) ^ (-(1 : ℝ) / (n : ℝ))) =
        fun s : ℝ ↦ Real.exp ((-b / (n : ℝ)) * s) by
      ext s; dsimp [k]; rw [← Real.exp_mul]; congr 1; ring) ▸
      integrableOn_exp_mul_Ioi (div_neg_of_neg_of_pos (neg_neg_of_pos hb) hn0) 1
  refine ⟨k, 1, fun _ _ _ _ hxy ↦ Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hxy hb.le),
    fun _ _ ↦ Real.exp_pos _, hk_int, zero_lt_one, fun t ht s _ ↦ ?_⟩
  set r₁ : ℝ := p / q; set r₂ : ℝ := p / (p - q)
  have hr_conj : r₁.HolderConjugate r₂ := by
    rw [Real.holderConjugate_iff]; refine ⟨(one_lt_div hq0).2 hqp, ?_⟩
    dsimp [r₁, r₂]; field_simp [hp0.ne', (sub_pos.2 hqp).ne']; ring
  have hyoung := Real.young_inequality_of_nonneg (Real.rpow_nonneg ht q)
    (Real.rpow_nonneg (Real.exp_pos (b * s)).le q) hr_conj
  have htq : (t ^ q) ^ r₁ = t ^ p := by
    rw [← Real.rpow_mul ht]; dsimp [r₁]; rw [mul_div_cancel₀ _ hq0.ne']
  have hexpq : ((Real.exp (b * s)) ^ q) ^ r₂ = Real.exp (a * s) := by
    rw [← Real.exp_mul, ← Real.exp_mul]; congr 1; dsimp [b, r₂]
    field_simp [hp0.ne', hq0.ne', (sub_pos.2 hqp).ne']
  rw [htq, hexpq] at hyoung
  change (t * Real.exp (b * s)) ^ q ≤ 1 * (1 + t ^ p + Real.exp (a * s))
  rw [Real.mul_rpow ht (Real.exp_pos _).le, one_mul]
  linarith [div_le_self (Real.rpow_nonneg ht p) hr_conj.lt.le,
    div_le_self (Real.exp_pos (a * s)).le hr_conj.symm.lt.le]

/-- **Logarithmic weights `t ↦ t * (log (e + t)) ^ p` (`p > n ≥ 1`) satisfy Condition `(K)`**. -/
theorem isKolodziejWeight_logPow {n : ℕ} (hn : 1 ≤ n) {p : ℝ} (hp : (n : ℝ) < p) :
    IsKolodziejWeight n (fun t : ℝ ↦ t * (Real.log (Real.exp 1 + t)) ^ p) := by
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.2 hn; have hn0 : (0 : ℝ) < n := zero_lt_one.trans_le hn1
  have hp1 : 1 < p := hn1.trans_lt hp; have hp0 : 0 < p := zero_lt_one.trans hp1
  let w : ℝ → ℝ := fun t ↦ t * (Real.log (Real.exp 1 + t)) ^ p
  let w' : ℝ → ℝ := fun t ↦ (Real.log (Real.exp 1 + t)) ^ p +
    p * (t / (Real.exp 1 + t)) * (Real.log (Real.exp 1 + t)) ^ (p - 1)
  have hnn : ∀ t : ℝ, 0 ≤ t → 0 ≤ w t := fun t ht ↦
    mul_nonneg ht (Real.rpow_nonneg (zero_le_one.trans (log_exp_one_add_ge_one ht)) p)
  have hcont : ContinuousOn w (Ici 0) :=
    continuousOn_id.mul (ContinuousOn.rpow_const
      (Real.continuousOn_log.comp (continuousOn_const.add continuousOn_id)
        fun _ (ht : 0 ≤ _) ↦ (add_pos_of_pos_of_nonneg (Real.exp_pos 1) ht).ne')
      fun _ _ ↦ Or.inr hp0.le)
  have hderiv : ∀ t > 0, HasDerivAt w (w' t) t := fun t ht ↦ by
    have hd_log : HasDerivAt (fun s ↦ Real.log (Real.exp 1 + s)) (1 / (Real.exp 1 + t)) t := by
      simpa using ((hasDerivAt_id t).const_add (Real.exp 1)).log (add_pos (Real.exp_pos 1) ht).ne'
    exact ((hasDerivAt_id t).mul (HasDerivAt.rpow_const (p := p) hd_log
      (Or.inl (zero_lt_one.trans_le (log_exp_one_add_ge_one ht.le)).ne'))).congr_deriv
      (by dsimp [w']; ring)
  have hconv : ConvexOn ℝ (Ici 0) w := by
    have hint_eq : interior (Ici (0 : ℝ)) = Ioi 0 := interior_Ici
    refine MonotoneOn.convexOn_of_deriv (convex_Ici 0) hcont ?_ ?_
    · rw [hint_eq]; exact fun t ht ↦ (hderiv t ht).differentiableAt.differentiableWithinAt
    · rw [hint_eq]; intro a (ha : 0 < a) b (hb : 0 < b) hab
      rw [(hderiv a ha).deriv, (hderiv b hb).deriv]
      have hlog_a : 1 ≤ Real.log (Real.exp 1 + a) := log_exp_one_add_ge_one ha.le
      have hlog_le : Real.log (Real.exp 1 + a) ≤ Real.log (Real.exp 1 + b) :=
        Real.log_le_log (by positivity) (by linarith)
      have h2 : a / (Real.exp 1 + a) ≤ b / (Real.exp 1 + b) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith [Real.exp_pos (1 : ℝ)]
      dsimp only [w']; rw [mul_assoc, mul_assoc]
      exact add_le_add (Real.rpow_le_rpow (zero_le_one.trans hlog_a) hlog_le hp0.le)
        (mul_le_mul_of_nonneg_left
          (mul_le_mul h2 (Real.rpow_le_rpow (zero_le_one.trans hlog_a) hlog_le (sub_pos.2 hp1).le)
            (Real.rpow_nonneg (zero_le_one.trans hlog_a) _) (by positivity)) hp0.le)
  have hsup : Tendsto (fun t ↦ w t / t) atTop atTop :=
    ((tendsto_rpow_atTop hp0).comp (Real.tendsto_log_atTop.comp
      (tendsto_atTop_add_const_left _ (Real.exp 1) tendsto_id))).congr'
      ((eventually_gt_atTop (0 : ℝ)).mono fun _ ht ↦ by
        dsimp [w]; rw [mul_div_cancel_left₀ _ ht.ne'])
  have hyoung := isYoungFunction_ofRealYoung_of_superlinear (by simp [w]) hconv hcont hnn hsup
  have hΔ2 : SatisfiesAsympDelta2 (ofRealYoung w) := by
    rw [satisfiesAsympDelta2_iff]
    refine ⟨Real.toNNReal (2 ^ (p + 1)), 0, fun t _ ↦ ofRealYoung_le_mul_of_real (by positivity) ?_⟩
    have hlog_ge1 : 1 ≤ Real.log (Real.exp 1 + (t : ℝ)) := log_exp_one_add_ge_one t.coe_nonneg
    have hlog2t : Real.log (Real.exp 1 + 2 * (t : ℝ)) ≤ 2 * Real.log (Real.exp 1 + (t : ℝ)) := by
      have hlog2_le1 : Real.log 2 ≤ 1 := (Real.log_le_sub_one_of_pos two_pos).trans (by norm_num)
      exact (Real.log_le_log (by positivity) (by linarith [Real.exp_pos (1 : ℝ)]) :
        Real.log (Real.exp 1 + 2 * (t : ℝ)) ≤ Real.log (2 * (Real.exp 1 + (t : ℝ)))).trans
        ((Real.log_mul two_ne_zero (by positivity)).trans_le (by linarith))
    dsimp [w]
    exact (mul_le_mul_of_nonneg_left (Real.mul_rpow two_pos.le (zero_le_one.trans hlog_ge1) ▸
      Real.rpow_le_rpow (zero_le_one.trans (log_exp_one_add_ge_one (by positivity))) hlog2t hp0.le)
      (by positivity)).trans_eq (by rw [Real.rpow_add two_pos, Real.rpow_one]; ring)
  let h : ℝ → ℝ := fun u ↦ max 2 (u ^ p)
  have hh_int : IntegrableOn (fun u ↦ (h u) ^ (-(1 : ℝ) / (n : ℝ))) (Ioi 1) := by
    have h_exp_lt : -p / (n : ℝ) < -1 := by rw [div_lt_iff₀ hn0]; linarith
    refine (integrableOn_Ioi_rpow_of_lt h_exp_lt zero_lt_one).mono'
      ((measurable_const.max (measurable_id.pow_const p)).pow_const _).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 1 < u)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]
    exact (Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos (zero_lt_one.trans hu) p)
      (le_max_right 2 _) (div_nonpos_of_nonpos_of_nonneg (by norm_num) hn0.le)).trans_eq
      (by rw [← Real.rpow_mul (zero_lt_one.trans hu).le]; congr 1; ring)
  have hasymp : AsympEquivPos w (orliczProfile h) := by
    rw [asympEquivPos_iff]
    refine ⟨1, 1, Real.exp 2, zero_lt_one, zero_lt_one, fun t ht ↦ ?_⟩
    have hh_eq : h (Real.log (Real.exp 1 + t)) = (Real.log (Real.exp 1 + t)) ^ p :=
      max_eq_right ((Real.rpow_one 2).symm.trans_le
        ((Real.rpow_le_rpow_of_exponent_le one_le_two hp1.le).trans
          (Real.rpow_le_rpow two_pos.le (log_exp_one_add_ge_of_exp_le ht) hp0.le)))
    simp [w, orliczProfile_apply, hh_eq]
  exact isKolodziejWeight_iff.2 ⟨hyoung, hΔ2, hnn, hsup, ⟨h, fun _ ha _ _ hab ↦
    max_le_max_left 2 (Real.rpow_le_rpow (zero_le_one.trans ha) hab hp0.le),
    fun _ _ ↦ one_lt_two.trans_le (le_max_left 2 _), hh_int, hasymp⟩⟩

/-- **Logarithmic weights `t ↦ t * (log (e + t)) ^ p` (`p > 2 * n`, `n ≥ 1`) satisfy Condition
`(I)`**. -/
theorem satisfiesConditionI_logPow {n : ℕ} (hn : 1 ≤ n) {p : ℝ} (hp : 2 * (n : ℝ) < p) :
    SatisfiesConditionI n (fun t : ℝ ↦ t * (Real.log (Real.exp 1 + t)) ^ p) := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  set q : ℝ := p / 2; set b : ℝ := ((n : ℝ) + q) / 2
  have hqn : (n : ℝ) < q := by dsimp [q]; linarith
  have hq0 : 0 < q := hn0.trans hqn; have hb0 : 0 < b := by dsimp [b]; linarith
  rw [satisfiesConditionI_iff]
  refine ⟨isKolodziejWeight_logPow hn (by linarith),
    fun t : ℝ ↦ t * (Real.log (Real.exp 1 + t)) ^ q, isKolodziejWeight_logPow hn hqn,
    fun a ha ↦ ?_⟩
  let k : ℝ → ℝ := fun s ↦ s ^ b
  have hk_int : IntegrableOn (fun s ↦ (k s) ^ (-(1 : ℝ) / (n : ℝ))) (Ioi 1) := by
    have hlt : -b / (n : ℝ) < -1 := by rw [div_lt_iff₀ hn0]; dsimp [b, q]; linarith
    refine (integrableOn_Ioi_rpow_of_lt hlt zero_lt_one).congr_fun (fun s (hs : 1 < s) ↦ ?_)
      measurableSet_Ioi
    dsimp [k]; rw [← Real.rpow_mul (zero_lt_one.trans hs).le]; congr 1; ring
  set K : ℝ := max 2 (2 / a); have hK_pos : 0 < K := lt_of_lt_of_le two_pos (le_max_left 2 _)
  set C₁ : ℝ := K ^ b * (1 + b * K) ^ q; set D : ℝ := (1 + b + a / 2) ^ q
  have hD_pos : 0 < D := by positivity
  have h_little : Tendsto (fun s : ℝ ↦ s ^ (b + q) * Real.exp (-(a / 2) * s)) atTop (𝓝 0) := by
    simpa [neg_mul] using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (b + q) (a / 2) (half_pos ha)
  obtain ⟨S₀, hS₀⟩ := eventually_atTop.1
    ((Metric.tendsto_nhds.1 h_little 1 zero_lt_one).and (eventually_ge_atTop (2 : ℝ)))
  set C₂ : ℝ := max D (D * S₀ ^ (b + q)); set C_a : ℝ := max 1 (max C₁ C₂)
  have hCa_pos : 0 < C_a := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
  refine ⟨k, C_a, fun _ hx _ _ hxy ↦ Real.rpow_le_rpow (zero_le_one.trans hx) hxy hb0.le,
    fun s hs ↦ Real.rpow_pos_of_pos (zero_lt_one.trans_le hs) b, hk_int, hCa_pos,
    fun t ht s hs ↦ ?_⟩
  have hs0 : 0 < s := lt_of_lt_of_le two_pos hs; have hs1 : 1 ≤ s := one_le_two.trans hs
  set L : ℝ := Real.log (Real.exp 1 + t)
  have hL_ge1 : 1 ≤ L := log_exp_one_add_ge_one ht
  have hL_pos : 0 < L := zero_lt_one.trans_le hL_ge1
  have hwt_nn : 0 ≤ t * L ^ p := mul_nonneg ht (Real.rpow_nonneg hL_pos.le p)
  have hexp_pos : 0 < Real.exp (a * s) := Real.exp_pos _
  have hsb_ge1 : 1 ≤ s ^ b := Real.one_le_rpow hs1 hb0.le
  have hlog_ts_nn : 0 ≤ Real.log (Real.exp 1 + t * s ^ b) :=
    zero_le_one.trans (log_exp_one_add_ge_one (mul_nonneg ht (by positivity)))
  rcases le_or_gt s (K * L) with hs_le | hs_gt
  · have hsb : s ^ b ≤ K ^ b * L ^ b :=
      Real.mul_rpow hK_pos.le hL_pos.le ▸ Real.rpow_le_rpow hs0.le hs_le hb0.le
    have hlog_ts : Real.log (Real.exp 1 + t * s ^ b) ≤ (1 + b * K) * L := by
      have hlogs_le : Real.log s ≤ K * L := (Real.log_le_sub_one_of_pos hs0).trans (by linarith)
      have hmul_eq : Real.log ((Real.exp 1 + t) * s ^ b) = L + b * Real.log s := by
        rw [Real.log_mul (by positivity) (by positivity), Real.log_rpow hs0]
      exact (Real.log_le_log (by positivity) (by nlinarith [Real.exp_pos (1 : ℝ)])).trans
        (hmul_eq.trans_le (by linarith [mul_le_mul_of_nonneg_left hlogs_le hb0.le]))
    have hrpow_ts : (Real.log (Real.exp 1 + t * s ^ b)) ^ q ≤ (1 + b * K) ^ q * L ^ q := by
      rw [← Real.mul_rpow (by positivity) hL_pos.le]
      exact Real.rpow_le_rpow hlog_ts_nn hlog_ts hq0.le
    have hLbq : L ^ b * L ^ q ≤ L ^ p :=
      Real.rpow_add hL_pos b q ▸ Real.rpow_le_rpow_of_exponent_le hL_ge1 (by dsimp [b, q]; linarith)
    have hcase1 : t * s ^ b * (Real.log (Real.exp 1 + t * s ^ b)) ^ q ≤ C₁ * (t * L ^ p) :=
      ((mul_le_mul (mul_le_mul_of_nonneg_left hsb ht) hrpow_ts (Real.rpow_nonneg hlog_ts_nn q)
        (by positivity)).trans_eq (by dsimp [C₁]; ring :
          t * (K ^ b * L ^ b) * ((1 + b * K) ^ q * L ^ q) = C₁ * (t * (L ^ b * L ^ q)))).trans
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hLbq ht) (by positivity))
    dsimp [k]
    exact (hcase1.trans (mul_le_mul_of_nonneg_right
      ((le_max_left _ _).trans (le_max_right 1 _)) hwt_nn)).trans
      (mul_le_mul_of_nonneg_left (by linarith) hCa_pos.le)
  · have hL_lt : L < (a / 2) * s :=
      ((lt_div_iff₀ hK_pos).2 (by linarith) : L < s / K).trans_le
        ((div_le_iff₀ hK_pos).2 (by nlinarith [(div_le_iff₀ ha).1 (le_max_right 2 _ : 2 / a ≤ K)]))
    have ht_lt : t < Real.exp ((a / 2) * s) := by
      have hexpL : Real.exp L = Real.exp 1 + t := Real.exp_log (by positivity)
      linarith [Real.exp_lt_exp.2 hL_lt, Real.exp_pos (1 : ℝ)]
    have hlog_ts : Real.log (Real.exp 1 + t * s ^ b) ≤ (1 + b + a / 2) * s := by
      set P : ℝ := Real.exp ((a / 2) * s) * s ^ b
      have hP1 : 1 ≤ P :=
        one_le_mul_of_one_le_of_one_le (Real.one_le_exp (by positivity)) hsb_ge1
      have harg : Real.exp 1 + t * s ^ b ≤ (2 * Real.exp 1) * P :=
        (add_le_add (le_mul_of_one_le_right (Real.exp_pos 1).le hP1)
          (mul_le_mul_of_nonneg_right ht_lt.le (by positivity))).trans
          (by nlinarith [Real.add_one_le_exp (1 : ℝ)])
      have hlog_2e : Real.log (2 * Real.exp 1) ≤ s := by
        rw [Real.log_mul two_ne_zero (Real.exp_pos 1).ne', Real.log_exp]
        linarith [(Real.log_le_sub_one_of_pos two_pos).trans (by norm_num : (2 : ℝ) - 1 ≤ 1)]
      have hlogs_le : Real.log s ≤ s := (Real.log_le_sub_one_of_pos hs0).trans (by linarith)
      have hlog_eq : Real.log ((2 * Real.exp 1) * P) =
          Real.log (2 * Real.exp 1) + (a / 2) * s + b * Real.log s := by
        dsimp [P]
        rw [Real.log_mul (by positivity) (by positivity),
          Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp, Real.log_rpow hs0]
        ring
      exact (Real.log_le_log (by positivity) harg).trans
        (hlog_eq.trans_le (by linarith [mul_le_mul_of_nonneg_left hlogs_le hb0.le]))
    have hrpow_ts : (Real.log (Real.exp 1 + t * s ^ b)) ^ q ≤ D * s ^ q := by
      dsimp [D]; rw [← Real.mul_rpow (by positivity) hs0.le]
      exact Real.rpow_le_rpow hlog_ts_nn hlog_ts hq0.le
    have hprod_le : t * s ^ b * (Real.log (Real.exp 1 + t * s ^ b)) ^ q ≤
        D * (Real.exp ((a / 2) * s) * s ^ (b + q)) :=
      (mul_le_mul (mul_le_mul_of_nonneg_right ht_lt.le (by positivity)) hrpow_ts
        (Real.rpow_nonneg hlog_ts_nn q) (by positivity)).trans_eq (by rw [Real.rpow_add hs0]; ring)
    have hcase2 : D * (Real.exp ((a / 2) * s) * s ^ (b + q)) ≤ C₂ * Real.exp (a * s) := by
      rcases le_or_gt S₀ s with hs_ge | hs_lt
      · have hdist := (hS₀ s hs_ge).1
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hdist
        have hm := mul_lt_mul_of_pos_right hdist (Real.exp_pos ((a / 2) * s))
        rw [one_mul, mul_assoc, ← Real.exp_add,
          show -(a / 2) * s + (a / 2) * s = 0 by ring, Real.exp_zero, mul_one] at hm
        exact (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hm.le
          (Real.exp_pos _).le).trans_eq (by rw [← Real.exp_add]; congr 1; ring)) hD_pos.le).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) hexp_pos.le)
      · have hstep : D * (Real.exp ((a / 2) * s) * s ^ (b + q)) ≤
            (D * S₀ ^ (b + q)) * Real.exp (a * s) :=
          (mul_le_mul_of_nonneg_left (mul_le_mul (Real.exp_le_exp.2 (by linarith))
            (Real.rpow_le_rpow hs0.le hs_lt.le (by positivity)) (by positivity) hexp_pos.le)
            hD_pos.le).trans_eq (by ring)
        exact hstep.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hexp_pos.le)
    change t * k s * (Real.log (Real.exp 1 + t * k s)) ^ q ≤
      C_a * (1 + t * L ^ p + Real.exp (a * s))
    dsimp [k]
    exact ((hprod_le.trans hcase2).trans
      (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right 1 _)) hexp_pos.le)).trans
      (mul_le_mul_of_nonneg_left (by linarith) hCa_pos.le)

/-- **Failure of asymptotic `Δ₂` for `expYoung`**. -/
theorem not_satisfiesAsympDelta2_expYoung : ¬ SatisfiesAsympDelta2 expYoung := by
  intro hΔ
  obtain ⟨K, t₀, hK⟩ := satisfiesAsympDelta2_iff.1 hΔ
  set t : ℝ≥0 := max t₀ (K + 1); have ht_K : K + 1 ≤ t := le_max_right t₀ (K + 1)
  have hexp_pos : 0 < Real.exp (t : ℝ) - 1 :=
    sub_pos.2 (Real.one_lt_exp_iff.2 (lt_of_lt_of_le (by positivity) (NNReal.coe_le_coe.2 ht_K)))
  have hle := hK t (le_max_left t₀ (K + 1))
  rw [expYoung_apply, expYoung_apply, ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_mul (NNReal.coe_nonneg K),
    ENNReal.ofReal_le_ofReal_iff (mul_nonneg (NNReal.coe_nonneg K) hexp_pos.le),
    show Real.exp ((2 * t : ℝ≥0) : ℝ) - 1 = (Real.exp (t : ℝ) + 1) * (Real.exp (t : ℝ) - 1) by
      push_cast; rw [two_mul, Real.exp_add]; ring] at hle
  have hcast : (K : ℝ) + 1 ≤ (t : ℝ) := by exact_mod_cast ht_K
  linarith [le_of_mul_le_mul_right hle hexp_pos, Real.add_one_le_exp (t : ℝ)]

/-- Positive non-vacuity witness for `MeasureTheory.SatisfiesAsympDelta2`. -/
theorem exists_satisfiesAsympDelta2 :
    ∃ Φ : ℝ≥0 → ℝ≥0∞, IsYoungFunction Φ ∧ SatisfiesAsympDelta2 Φ :=
  ⟨powerYoung 1, isYoungFunction_powerYoung le_rfl,
    (satisfiesDelta2_powerYoung zero_le_one).satisfiesAsympDelta2⟩

/-- Negative non-tautology witness for `MeasureTheory.SatisfiesAsympDelta2`. -/
theorem exists_not_satisfiesAsympDelta2 :
    ∃ Φ : ℝ≥0 → ℝ≥0∞, IsYoungFunction Φ ∧ ¬ SatisfiesAsympDelta2 Φ :=
  ⟨expYoung, isYoungFunction_expYoung, not_satisfiesAsympDelta2_expYoung⟩

/-- The linear Young weight `t ↦ t` fails Condition `(K)` (`IsKolodziejWeight`) in every dimension
`n` because `t / t → 1 ≠ ∞`. -/
theorem not_isKolodziejWeight_id (n : ℕ) : ¬ IsKolodziejWeight n (fun t : ℝ ↦ t) := by
  intro hkol
  obtain ⟨t, ht2, ht0⟩ := (((isKolodziejWeight_iff.1 hkol).2.2.2.1.eventually
    (eventually_ge_atTop (2 : ℝ))).and (eventually_gt_atTop (0 : ℝ))).exists
  rw [div_self ht0.ne'] at ht2; linarith

/-- Positive non-vacuity witness for `MeasureTheory.IsKolodziejWeight` (`1 ≤ n`). -/
theorem exists_isKolodziejWeight {n : ℕ} (hn : 1 ≤ n) : ∃ w : ℝ → ℝ, IsKolodziejWeight n w :=
  ⟨fun t ↦ t ^ (2 : ℝ), isKolodziejWeight_rpow hn one_lt_two⟩

/-- Negative non-tautology witness for `MeasureTheory.IsKolodziejWeight` among Young weights. -/
theorem exists_not_isKolodziejWeight (n : ℕ) :
    ∃ w : ℝ → ℝ, IsYoungFunction (ofRealYoung w) ∧ ¬ IsKolodziejWeight n w :=
  ⟨fun t ↦ t, (by ext t; simp [ofRealYoung_apply, powerYoung_apply] :
    ofRealYoung (fun t : ℝ ↦ t) = powerYoung 1) ▸ isYoungFunction_powerYoung le_rfl,
    not_isKolodziejWeight_id n⟩

/-- The linear Young weight `t ↦ t` fails Condition `(I)` (`SatisfiesConditionI`) in every
dimension `n`. -/
theorem not_satisfiesConditionI_id (n : ℕ) : ¬ SatisfiesConditionI n (fun t : ℝ ↦ t) :=
  fun h ↦ not_isKolodziejWeight_id n (satisfiesConditionI_iff.1 h).1

/-- Positive non-vacuity witness for `MeasureTheory.SatisfiesConditionI` (`1 ≤ n`). -/
theorem exists_satisfiesConditionI {n : ℕ} (hn : 1 ≤ n) : ∃ w : ℝ → ℝ, SatisfiesConditionI n w :=
  ⟨fun t ↦ t ^ (2 : ℝ), satisfiesConditionI_rpow hn one_lt_two⟩

/-- Negative non-tautology witness for `MeasureTheory.SatisfiesConditionI` among Young weights. -/
theorem exists_not_satisfiesConditionI (n : ℕ) :
    ∃ w : ℝ → ℝ, IsYoungFunction (ofRealYoung w) ∧ ¬ SatisfiesConditionI n w :=
  let ⟨w, hw, hnot⟩ := exists_not_isKolodziejWeight n
  ⟨w, hw, fun hI ↦ hnot (satisfiesConditionI_iff.1 hI).1⟩

end CanonicalExamplesAndWitnesses

end MeasureTheory
