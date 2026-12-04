module

public import PaperLib.Probability.CentralLimitTheorem.StableAttraction
public import PaperLib.Probability.LevyProcess.AlphaStableProcess
public import PaperLib.Probability.SkorokhodSpace.Tightness

import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Probability.Independence.CharacteristicFunction
import TauCeti.Probability.Independence.InfinitePi

/-!
# Prokhorov's Functional Limit Theorem for Strictly $\alpha$-Stable Random Walks

This module establishes Prokhorov's functional limit theorem on the Skorokhod space
`ProbabilityTheory.SkorokhodD01` ($\mathcal{D}[0, 1]$) for rescaled i.i.d. partial-sum processes
$t \mapsto n^{-1/\alpha} \sum_{j < \lfloor n t \rfloor} X_j$ in the domain of normal attraction of
a mean-zero totally skewed strictly $\alpha$-stable Lévy process ($\alpha \in (1, 2)$), together
with finite-dimensional characteristic-function convergence, Portmanteau strip and endpoint
inequalities for discrete partial sums, and a `[Nontrivial]` non-vacuity witness on the centered
Pareto($\alpha$) distribution.

## Main declarations

* `ProbabilityTheory.tendstoInDistribution_stable_fidi_of_right_tail`,
  `ProbabilityTheory.tendstoInDistribution_stable_fidi_of_left_tail`: convergence in distribution
  of all finite-dimensional marginals of the rescaled partial-sum process to the canonical
  strictly $\alpha$-stable spectrally positive / negative Lévy process.
* `ProbabilityTheory.tendstoInDistribution_skorokhodD01_stable_of_right_tail`,
  `ProbabilityTheory.tendstoInDistribution_skorokhodD01_stable_of_left_tail`: Prokhorov's
  functional limit theorem in `SkorokhodD01` for centered i.i.d. walks with one-sided Pareto tails.
* `ProbabilityTheory.limsup_measure_walk_strip_Icc_le_of_right_tail`,
  `ProbabilityTheory.limsup_measure_walk_strip_Icc_endpoint_le_of_right_tail`,
  `ProbabilityTheory.le_liminf_measure_walk_strip_Ioo_of_right_tail`,
  `ProbabilityTheory.le_liminf_measure_walk_strip_Ioo_endpoint_of_right_tail`, and their
  `_of_left_tail` counterparts: Portmanteau upper and lower bounds for discrete partial-sum strip
  and endpoint events.
* `ProbabilityTheory.exists_tendstoInDistribution_skorokhodD01_stable_centeredPareto`:
  `[Nontrivial]` non-vacuity witness on `ℕ → ℝ` with `centeredParetoMeasure α` innovations.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Real Set WithLp
open scoped ENNReal NNReal RealInnerProductSpace Topology unitInterval

namespace ProbabilityTheory

/-! ### Section 1: Auxiliary Algebraic, Scaling, and Characteristic-Function Helpers -/

section Helpers

private lemma rpow_neg_one_div_eq_inv {n : ℕ} {α : ℝ} :
    (n : ℝ) ^ (-(1 / α)) = ((n : ℝ) ^ (1 / α))⁻¹ :=
  Real.rpow_neg (Nat.cast_nonneg n) (1 / α)

private lemma continuous_neg_skorokhodD01 : Continuous (fun f : SkorokhodD01 ↦ -f) :=
  Metric.continuous_iff.mpr fun f ε hε ↦ ⟨ε, hε, fun g hg ↦ by
    have hneg : dist (-g) (-f) = dist g f := by
      simp only [SkorokhodD01.dist_eq, skorokhodJ1Dist_def]; congr 1; ext lam
      simp only [skorokhodJ1Cost_def, SkorokhodD01.neg_apply]; congr 2; ext t
      rw [show -g (lam t) - -f t = -(g (lam t) - f t) by ring, abs_neg]
    simpa only [hneg] using hg⟩

private lemma neg_flatRightInterpD01 (f : ℕ → ℝ) (n : ℕ) :
    -(flatRightInterpD01 f n) = flatRightInterpD01 (fun k ↦ -f k) n := by
  ext t; simp [flatRightInterpD01_apply]

private lemma neg_strictlyAlphaStablePosD01 (α c₀ : ℝ) (ω : Measure (ℝ × ℝ)) :
    -(strictlyAlphaStablePosD01 α c₀ ω) = strictlyAlphaStableNegD01 α c₀ ω := by
  ext t; rfl

private lemma isProbabilityMeasure_map_neg' (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (μ.map (fun x : ℝ ↦ -x)) :=
  (Measure.isProbabilityMeasure_map_iff measurable_neg.aemeasurable).mpr inferInstance

private lemma integrable_id_map_neg' {μ : Measure ℝ} (hInt : Integrable id μ) :
    Integrable id (μ.map (fun x : ℝ ↦ -x)) :=
  (integrable_map_measure aestronglyMeasurable_id measurable_neg.aemeasurable).mpr
    (show Integrable (fun x : ℝ ↦ -x) μ from hInt.neg)

private lemma integral_id_map_neg' {μ : Measure ℝ} (hMean : ∫ x, x ∂μ = 0) :
    ∫ x, x ∂(μ.map (fun x : ℝ ↦ -x)) = 0 := by
  have h1 := integral_map (μ := μ) (φ := fun x : ℝ ↦ -x) (f := id)
    measurable_neg.aemeasurable aestronglyMeasurable_id
  dsimp only [id_eq] at h1; rw [h1, integral_neg, hMean, neg_zero]

private lemma map_neg_real_Ici' (μ : Measure ℝ) (y : ℝ) :
    (μ.map (fun x : ℝ ↦ -x)).real (Ici y) = μ.real (Iic (-y)) := by
  rw [map_measureReal_apply measurable_neg measurableSet_Ici]; congr 1; ext x; simp

private lemma map_neg_real_Iic' (μ : Measure ℝ) (y : ℝ) :
    (μ.map (fun x : ℝ ↦ -x)).real (Iic (-y)) = μ.real (Ici y) := by
  rw [map_measureReal_apply measurable_neg measurableSet_Iic]; congr 1; ext x; simp

/-- If `m_n / n → δ ≥ 0` and `n * (z_n - 1) → w`, then `z_n ^ m_n → exp (δ * w)`. -/
private lemma tendsto_pow_exp_of_tendsto_mul_sub_one_ratio {z : ℕ → ℂ} {m : ℕ → ℕ} {δ : ℝ} {w : ℂ}
    (hdiv : Tendsto (fun n : ℕ ↦ (m n : ℝ) / (n : ℝ)) atTop (𝓝 δ))
    (h : Tendsto (fun n : ℕ ↦ (n : ℂ) * (z n - 1)) atTop (𝓝 w)) :
    Tendsto (fun n : ℕ ↦ z n ^ m n) atTop (𝓝 (Complex.exp ((δ : ℂ) * w))) := by
  have hdivC : Tendsto (fun n : ℕ ↦ ((m n : ℝ) / (n : ℝ) : ℂ)) atTop (𝓝 (δ : ℂ)) := by
    simpa only [Function.comp_def, Complex.ofReal_div, Complex.ofReal_natCast] using
      (Complex.continuous_ofReal.tendsto δ).comp hdiv
  have hm_sub : Tendsto (fun n : ℕ ↦ (m n : ℂ) * (z n - 1)) atTop (𝓝 ((δ : ℂ) * w)) := by
    refine (hdivC.mul h).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast; field_simp [hnC]
  have hz_sub : Tendsto (fun n : ℕ ↦ z n - 1) atTop (𝓝 0) := by
    have hinv : Tendsto (fun n : ℕ ↦ ((n : ℂ))⁻¹) atTop (𝓝 0) :=
      ((Complex.continuous_ofReal.tendsto 0).comp
        (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)).congr fun n ↦ by simp
    have hmul := hinv.mul h; rw [zero_mul] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    simp [inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr (by omega) : (n : ℂ) ≠ 0)]
  have hz_norm : Tendsto (fun n : ℕ ↦ ‖z n - 1‖) atTop (𝓝 0) := by
    simpa only [norm_zero] using hz_sub.norm
  have hlog : Tendsto (fun n : ℕ ↦ (m n : ℂ) * Complex.log (z n)) atTop (𝓝 ((δ : ℂ) * w)) := by
    have hdiff : Tendsto (fun n : ℕ ↦ (m n : ℂ) * (Complex.log (z n) - (z n - 1)))
        atTop (𝓝 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
        (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
        (by simpa only [mul_zero] using hm_sub.norm.mul hz_norm))
      filter_upwards [hz_norm.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))] with n hn
      have hlog_bd :=
        Complex.norm_log_one_add_sub_self_le (z := z n - 1) (lt_trans hn (by norm_num))
      rw [show 1 + (z n - 1) = z n by ring] at hlog_bd
      have hinv2 : (1 - ‖z n - 1‖)⁻¹ ≤ 2 := by rw [inv_le_comm₀ (by linarith) two_pos]; linarith
      calc ‖(m n : ℂ) * (Complex.log (z n) - (z n - 1))‖
          = ‖(m n : ℂ)‖ * ‖Complex.log (z n) - (z n - 1)‖ := norm_mul _ _
        _ ≤ ‖(m n : ℂ)‖ * (‖z n - 1‖ ^ 2 * (1 - ‖z n - 1‖)⁻¹ / 2) := by gcongr
        _ ≤ ‖(m n : ℂ)‖ * (‖z n - 1‖ ^ 2 * 2 / 2) := by gcongr
        _ = ‖(m n : ℂ) * (z n - 1)‖ * ‖z n - 1‖ := by rw [norm_mul]; ring
    simpa only [zero_add] using (hdiff.add hm_sub).congr fun n ↦ by ring
  refine (Complex.continuous_exp.tendsto ((δ : ℂ) * w) |>.comp hlog).congr' ?_
  filter_upwards [hz_norm.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))] with n hn
  have hzne : z n ≠ 0 := by intro h0; rw [h0, zero_sub, norm_neg, norm_one] at hn; linarith
  change Complex.exp ((m n : ℂ) * Complex.log (z n)) = z n ^ m n
  rw [Complex.exp_nat_mul, Complex.exp_log hzne]

private lemma tendsto_floor_sub_floor_div {t₀ t₁ : ℝ} (ht₀ : 0 ≤ t₀) (hle : t₀ ≤ t₁) :
    Tendsto (fun n : ℕ ↦ ((⌊(n : ℝ) * t₁⌋₊ - ⌊(n : ℝ) * t₀⌋₊ : ℕ) : ℝ) / (n : ℝ))
      atTop (𝓝 (t₁ - t₀)) := by
  have ht₁ : 0 ≤ t₁ := ht₀.trans hle
  have ha_le_b (n : ℕ) : ⌊(n : ℝ) * t₀⌋₊ ≤ ⌊(n : ℝ) * t₁⌋₊ :=
    Nat.floor_mono (mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg n))
  have hinv : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa using tendsto_const_nhds.sub hinv)
    (by simpa using tendsto_const_nhds.add hinv) ?_ ?_
  · filter_upwards [Filter.Ici_mem_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    rw [le_div_iff₀ hn_pos, sub_mul, inv_mul_cancel₀ hn_pos.ne', Nat.cast_sub (ha_le_b n)]
    linarith [Nat.lt_floor_add_one ((n : ℝ) * t₁), Nat.floor_le (mul_nonneg hn_pos.le ht₀)]
  · filter_upwards [Filter.Ici_mem_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    rw [div_le_iff₀ hn_pos, add_mul, inv_mul_cancel₀ hn_pos.ne', Nat.cast_sub (ha_le_b n)]
    linarith [Nat.floor_le (mul_nonneg hn_pos.le ht₁), Nat.lt_floor_add_one ((n : ℝ) * t₀)]

private lemma tendsto_charFun_pow_sub_floor_stable {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {α c : ℝ} (hα : α ∈ Ioo 1 2) (hc : 0 < c) (hInt : Integrable id μ) (hMean : ∫ x, x ∂μ = 0)
    (hRight : Tendsto (fun y : ℝ ↦ y ^ α * μ.real (Ici y)) atTop (𝓝 c))
    (hLeft : Tendsto (fun y : ℝ ↦ y ^ α * μ.real (Iic (-y))) atTop (𝓝 0))
    {t₀ t₁ : ℝ} (ht₀ : 0 ≤ t₀) (hle : t₀ ≤ t₁) (η : ℝ) :
    Tendsto
      (fun n : ℕ ↦
        (charFun μ (((n : ℝ) ^ (1 / α))⁻¹ * η)) ^ (⌊(n : ℝ) * t₁⌋₊ - ⌊(n : ℝ) * t₀⌋₊))
      atTop
      (𝓝 (Complex.exp (-(((t₁ - t₀) * (stableAttrScale α c : ℝ) ^ α : ℝ) : ℂ) *
        ((|η| ^ α : ℝ) : ℂ) *
        (1 - Complex.I * (Real.sign η : ℂ) * (Real.tan (Real.pi * α / 2) : ℂ))))) := by
  have hα0 : 0 < α := by linarith [hα.1]
  rcases eq_or_ne η 0 with rfl | hη
  · simp [Real.zero_rpow hα0.ne']
  · have hu_zero : Tendsto (fun n : ℕ ↦ ((n : ℝ) ^ (1 / α))⁻¹ * η) atTop (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (by simpa using (tendsto_inv_atTop_zero.comp ((tendsto_rpow_atTop
          (by positivity : (0 : ℝ) < 1 / α)).comp tendsto_natCast_atTop_atTop)).mul_const η) ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      exact mul_ne_zero (inv_ne_zero (Real.rpow_pos_of_pos
        (Nat.cast_pos.mpr (by omega)) _).ne') hη
    let a_η : ℂ := ((|η| ^ α : ℝ) : ℂ)
    let b_s : ℂ := (((stableAttrScale α c : ℝ) ^ α : ℝ) : ℂ)
    let c_i : ℂ := 1 - ((Real.sign η * Real.tan (Real.pi * α / 2) : ℝ) : ℂ) * Complex.I
    have hmul : Tendsto (fun n : ℕ ↦
        (n : ℂ) * (charFun μ (((n : ℝ) ^ (1 / α))⁻¹ * η) - 1))
        atTop (𝓝 (-(a_η * (b_s * c_i)))) := by
      have hscaled := (((tendsto_charFun_sub_one_div_rpow_of_right_tail hα hc hInt hMean hRight
        hLeft).comp hu_zero).const_mul a_η).sub_const (a_η * (b_s * c_i))
      simp only [mul_zero, zero_sub] at hscaled
      refine hscaled.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      have hrp : 0 < ((n : ℝ) ^ (1 / α))⁻¹ := inv_pos.mpr (Real.rpow_pos_of_pos hn0 _)
      have habs : |((n : ℝ) ^ (1 / α))⁻¹ * η| ^ α = (n : ℝ)⁻¹ * |η| ^ α := by
        rw [abs_mul, abs_of_pos hrp, Real.mul_rpow hrp.le (abs_nonneg η),
          Real.inv_rpow (Real.rpow_nonneg hn0.le _), ← Real.rpow_mul hn0.le,
          one_div_mul_cancel hα0.ne', Real.rpow_one]
      have hsign : Real.sign (((n : ℝ) ^ (1 / α))⁻¹ * η) = Real.sign η := by
        rcases lt_or_gt_of_ne hη with hlt | hgt
        · rw [Real.sign_of_neg (mul_neg_of_pos_of_neg hrp hlt), Real.sign_of_neg hlt]
        · rw [Real.sign_of_pos (mul_pos hrp hgt), Real.sign_of_pos hgt]
      simp only [Function.comp_apply, habs, hsign]
      have hηα : a_η ≠ 0 := by
        dsimp only [a_η]; exact_mod_cast (Real.rpow_pos_of_pos (abs_pos.mpr hη) α).ne'
      have hnC : ((n : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hn0.ne'
      dsimp only [a_η, b_s, c_i] at hηα ⊢; push_cast; field_simp [hηα, hnC]; ring
    have hpow := tendsto_pow_exp_of_tendsto_mul_sub_one_ratio
      (tendsto_floor_sub_floor_div ht₀ hle) hmul
    have hexp : Complex.exp (((t₁ - t₀ : ℝ) : ℂ) * -(a_η * (b_s * c_i))) =
        Complex.exp (-(((t₁ - t₀) * (stableAttrScale α c : ℝ) ^ α : ℝ) : ℂ) *
          ((|η| ^ α : ℝ) : ℂ) *
          (1 - Complex.I * (Real.sign η : ℂ) * (Real.tan (Real.pi * α / 2) : ℂ))) := by
      congr 1; dsimp only [a_η, b_s, c_i]; push_cast; ring
    rwa [hexp] at hpow

end Helpers

/-! ### Section 2: Ordered Time Partitions and Finite-Dimensional Convergence -/

section FidiConvergence

private noncomputable def fidiExtNode (J : Finset I) : Fin (J.card + 1) → ℝ :=
  Fin.cases 0 (fun ℓ ↦ ((J.orderIsoOfFin rfl ℓ : J) : ℝ))

private lemma fidiExtNode_zero (J : Finset I) : fidiExtNode J 0 = 0 := Fin.cases_zero

private lemma fidiExtNode_succ (J : Finset I) (ℓ : Fin J.card) :
    fidiExtNode J ℓ.succ = ((J.orderIsoOfFin rfl ℓ : J) : ℝ) := by simp [fidiExtNode]

private lemma fidiExtNode_nonneg (J : Finset I) (i : Fin (J.card + 1)) :
    0 ≤ fidiExtNode J i :=
  Fin.cases (le_refl 0) (fun ℓ ↦ (J.orderIsoOfFin rfl ℓ : J).1.2.1) i

private lemma monotone_fidiExtNode (J : Finset I) : Monotone (fidiExtNode J) := by
  intro i j
  refine Fin.cases (fun _ ↦ fidiExtNode_zero J ▸ fidiExtNode_nonneg J j) (fun ℓ₁ ↦ ?_) i
  refine Fin.cases (fun h ↦ (Fin.not_lt_zero _ (Fin.lt_of_lt_of_le (Fin.succ_pos ℓ₁) h)).elim)
    (fun ℓ₂ h ↦ ?_) j
  rw [fidiExtNode_succ, fidiExtNode_succ]
  exact Subtype.coe_le_coe.mpr
    (Subtype.coe_le_coe.mpr ((J.orderIsoOfFin rfl).monotone (Fin.succ_le_succ_iff.mp h)))

private lemma filter_castSucc_lt_succ' {r : ℕ} (q : Fin r) :
    Finset.univ.filter (fun ℓ : Fin r ↦ ℓ.castSucc < q.succ) =
      insert q (Finset.univ.filter (fun ℓ : Fin r ↦ ℓ.castSucc < q.castSucc)) := by
  ext ℓ
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.castSucc_lt_succ_iff,
    Finset.mem_insert, Fin.castSucc_lt_castSucc_iff, le_iff_eq_or_lt]

private noncomputable def fidiFloorIdx (J : Finset I) (n : ℕ) (i : Fin (J.card + 1)) : ℕ :=
  ⌊(n : ℝ) * fidiExtNode J i⌋₊

private lemma fidiFloorIdx_zero (J : Finset I) (n : ℕ) : fidiFloorIdx J n 0 = 0 := by
  simp [fidiFloorIdx, fidiExtNode_zero]

private lemma fidiFloorIdx_succ (J : Finset I) (n : ℕ) (ℓ : Fin J.card) :
    fidiFloorIdx J n ℓ.succ = ⌊(n : ℝ) * ((J.orderIsoOfFin rfl ℓ : J) : ℝ)⌋₊ := by
  simp [fidiFloorIdx, fidiExtNode_succ]

private lemma monotone_fidiFloorIdx (J : Finset I) (n : ℕ) : Monotone (fidiFloorIdx J n) :=
  fun _ _ hij ↦
    Nat.floor_mono (mul_le_mul_of_nonneg_left (monotone_fidiExtNode J hij) (Nat.cast_nonneg n))

private lemma pairwiseDisjoint_Ico_fidiFloorIdx (J : Finset I) (n : ℕ) :
    (↑(Finset.univ : Finset (Fin J.card)) : Set (Fin J.card)).PairwiseDisjoint
      (fun ℓ ↦ Finset.Ico (fidiFloorIdx J n ℓ.castSucc) (fidiFloorIdx J n ℓ.succ)) := by
  intro ℓ₁ _ ℓ₂ _ hne
  rw [Function.onFun, Finset.disjoint_left]
  intro j hj₁ hj₂
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle := monotone_fidiFloorIdx J n (Fin.succ_le_castSucc_iff.mpr hlt)
    exact ((Finset.mem_Ico.mp hj₁).2.trans_le hle).not_ge (Finset.mem_Ico.mp hj₂).1
  · have hle := monotone_fidiFloorIdx J n (Fin.succ_le_castSucc_iff.mpr hgt)
    exact ((Finset.mem_Ico.mp hj₂).2.trans_le hle).not_ge (Finset.mem_Ico.mp hj₁).1

private lemma sum_Ico_fidiFloorIdx_lt {M : Type*} [AddCommMonoid M] (J : Finset I) (n : ℕ)
    (z : ℕ → M) :
    ∀ i : Fin (J.card + 1),
      (∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin J.card ↦ ℓ.castSucc < i),
        ∑ j ∈ Finset.Ico (fidiFloorIdx J n ℓ.castSucc) (fidiFloorIdx J n ℓ.succ), z j) =
        ∑ j ∈ Finset.range (fidiFloorIdx J n i), z j := by
  refine Fin.induction ?_ fun q ih ↦ ?_
  · have hemp : Finset.univ.filter (fun ℓ : Fin J.card ↦ ℓ.castSucc < (0 : Fin (J.card + 1))) =
        ∅ := by ext ℓ; simp
    rw [hemp, Finset.sum_empty, fidiFloorIdx_zero, Finset.range_zero, Finset.sum_empty]
  · rw [filter_castSucc_lt_succ' q, Finset.sum_insert (by simp), ih, add_comm,
      Finset.sum_range_add_sum_Ico z (monotone_fidiFloorIdx J n q.castSucc_le_succ)]

private lemma sum_Ico_fidiFloorIdx_eq {M : Type*} [AddCommMonoid M] (J : Finset I) (n : ℕ)
    (z : ℕ → M) (q : Fin J.card) :
    (∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin J.card ↦ ℓ ≤ q),
      ∑ j ∈ Finset.Ico (fidiFloorIdx J n ℓ.castSucc) (fidiFloorIdx J n ℓ.succ), z j) =
      ∑ j ∈ Finset.range (fidiFloorIdx J n q.succ), z j := by
  have hfilt : Finset.univ.filter (fun ℓ : Fin J.card ↦ ℓ ≤ q) =
      Finset.univ.filter (fun ℓ : Fin J.card ↦ ℓ.castSucc < q.succ) := by
    ext ℓ; simp [Fin.castSucc_lt_succ_iff]
  rw [hfilt, sum_Ico_fidiFloorIdx_lt]

private noncomputable def fidiBlockCoeff (J : Finset I) (α : ℝ) (n : ℕ)
    (ξ : EuclideanSpace ℝ J) (j : ℕ) : ℝ :=
  ∑ ℓ : Fin J.card,
    if j ∈ Finset.Ico (fidiFloorIdx J n ℓ.castSucc) (fidiFloorIdx J n ℓ.succ) then
      ((n : ℝ) ^ (1 / α))⁻¹ * ∑ q ∈ Finset.univ.filter (fun q : Fin J.card ↦ ℓ ≤ q),
        ξ.ofLp (J.orderIsoOfFin rfl q)
    else 0

private lemma fidiBlockCoeff_of_mem (J : Finset I) (α : ℝ) (n : ℕ) (ξ : EuclideanSpace ℝ J)
    (ℓ₀ : Fin J.card) {j : ℕ}
    (hj : j ∈ Finset.Ico (fidiFloorIdx J n ℓ₀.castSucc) (fidiFloorIdx J n ℓ₀.succ)) :
    fidiBlockCoeff J α n ξ j =
      ((n : ℝ) ^ (1 / α))⁻¹ * ∑ q ∈ Finset.univ.filter (fun q : Fin J.card ↦ ℓ₀ ≤ q),
        ξ.ofLp (J.orderIsoOfFin rfl q) := by
  have hdisj := pairwiseDisjoint_Ico_fidiFloorIdx J n
  dsimp only [fidiBlockCoeff]
  rw [Finset.sum_eq_single ℓ₀]
  · simp [hj]
  · intro ℓ _ hne
    have hnot : j ∉ Finset.Ico (fidiFloorIdx J n ℓ.castSucc) (fidiFloorIdx J n ℓ.succ) :=
      Finset.disjoint_left.mp (hdisj (Finset.mem_coe.mpr (Finset.mem_univ ℓ₀))
        (Finset.mem_coe.mpr (Finset.mem_univ ℓ)) hne.symm) hj
    simp [hnot]
  · simp

private noncomputable def fidiWalkVec {Ω : Type*} (J : Finset I) (α : ℝ) (n : ℕ)
    (X : ℕ → Ω → ℝ) (ω : Ω) : EuclideanSpace ℝ J :=
  toLp 2 fun s : J ↦ ((n : ℝ) ^ (1 / α))⁻¹ * ∑ j ∈ Finset.range ⌊(n : ℝ) * (s : ℝ)⌋₊, X j ω

private lemma aemeasurable_fidiWalkVec {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} (hX : ∀ j, AEMeasurable (X j) P) (J : Finset I) (α : ℝ) (n : ℕ) :
    AEMeasurable (fidiWalkVec J α n X) P :=
  (PiLp.continuous_toLp 2 _).measurable.comp_aemeasurable
    (aemeasurable_pi_iff.mpr fun _ ↦
      (Finset.aemeasurable_fun_sum _ fun j _ ↦ hX j).const_mul _)

private lemma inner_fidiWalkVec_eq_sum_biUnion {Ω : Type*} (J : Finset I) (α : ℝ) (n : ℕ)
    (X : ℕ → Ω → ℝ) (ξ : EuclideanSpace ℝ J) (ω : Ω) :
    ⟪fidiWalkVec J α n X ω, ξ⟫ =
      ∑ j ∈ Finset.univ.biUnion
          (fun ℓ : Fin J.card ↦ Finset.Ico (fidiFloorIdx J n ℓ.castSucc) (fidiFloorIdx J n ℓ.succ)),
        fidiBlockCoeff J α n ξ j * X j ω := by
  let e : Fin J.card ≃o J := J.orderIsoOfFin rfl
  let B (ℓ : Fin J.card) : Finset ℕ :=
    Finset.Ico (fidiFloorIdx J n ℓ.castSucc) (fidiFloorIdx J n ℓ.succ)
  let η (ℓ : Fin J.card) : ℝ :=
    ∑ q ∈ Finset.univ.filter (fun q : Fin J.card ↦ ℓ ≤ q), ξ.ofLp (e q)
  rw [Finset.sum_biUnion (pairwiseDisjoint_Ico_fidiFloorIdx J n)]
  have hrhs : (∑ ℓ : Fin J.card, ∑ j ∈ B ℓ, fidiBlockCoeff J α n ξ j * X j ω) =
      ∑ ℓ : Fin J.card, η ℓ * (((n : ℝ) ^ (1 / α))⁻¹ * ∑ j ∈ B ℓ, X j ω) := by
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    rw [← mul_assoc, mul_comm (η ℓ), Finset.mul_sum]
    exact Finset.sum_congr rfl fun j hj ↦ by rw [fidiBlockCoeff_of_mem J α n ξ ℓ hj]
  rw [hrhs, PiLp.inner_apply, ← e.toEquiv.sum_comp]
  simp_rw [e.coe_toEquiv]
  have hlhs : (∑ q : Fin J.card,
        inner ℝ ((fidiWalkVec J α n X ω).ofLp (e q)) (ξ.ofLp (e q))) =
      ∑ q : Fin J.card, ∑ ℓ : Fin J.card,
        if ℓ ≤ q then ξ.ofLp (e q) * (((n : ℝ) ^ (1 / α))⁻¹ * ∑ j ∈ B ℓ, X j ω) else 0 := by
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    simp only [fidiWalkVec, ofLp_toLp, RCLike.inner_apply, conj_trivial]
    rw [← fidiFloorIdx_succ J n q, ← sum_Ico_fidiFloorIdx_eq J n (fun j ↦ X j ω) q,
      Finset.mul_sum, Finset.mul_sum, Finset.sum_filter]
  rw [hlhs, Finset.sum_comm]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  dsimp only [η]; rw [Finset.sum_mul, Finset.sum_filter]

private lemma charFun_map_fidiWalkVec {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μ : Measure ℝ} {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P) (hLaw : ∀ k, HasLaw (X k) μ P)
    (J : Finset I) (α : ℝ) (n : ℕ) (ξ : EuclideanSpace ℝ J) :
    charFun (P.map (fidiWalkVec J α n X)) ξ =
      ∏ ℓ : Fin J.card,
        (charFun μ
          (((n : ℝ) ^ (1 / α))⁻¹ * ∑ q ∈ Finset.univ.filter (fun q : Fin J.card ↦ ℓ ≤ q),
            ξ.ofLp (J.orderIsoOfFin rfl q))) ^
          (fidiFloorIdx J n ℓ.succ - fidiFloorIdx J n ℓ.castSucc) := by
  have hX_meas (j : ℕ) : AEMeasurable (X j) P := (hLaw j).aemeasurable
  let B (ℓ : Fin J.card) : Finset ℕ :=
    Finset.Ico (fidiFloorIdx J n ℓ.castSucc) (fidiFloorIdx J n ℓ.succ)
  let Z (j : ℕ) (ω : Ω) : ℝ := fidiBlockCoeff J α n ξ j * X j ω
  have hZ_indep : iIndepFun Z P :=
    hindep.comp (fun j x ↦ fidiBlockCoeff J α n ξ j * x) (fun _ ↦ by fun_prop)
  have hZ_meas (j : ℕ) : AEMeasurable (Z j) P := (hX_meas j).const_mul (fidiBlockCoeff J α n ξ j)
  rw [charFun_map_eq_charFun_map_inner_one (aemeasurable_fidiWalkVec hX_meas J α n) ξ]
  have hinner_fun : (fun ω : Ω ↦ ⟪fidiWalkVec J α n X ω, ξ⟫) =
      fun ω ↦ ∑ j ∈ Finset.univ.biUnion B, Z j ω :=
    funext (inner_fidiWalkVec_eq_sum_biUnion J α n X ξ)
  rw [hinner_fun]
  have hprod := congrFun
    ((hZ_indep.restrict (Finset.univ.biUnion B)).charFun_map_fun_finsetSum_eq_prod
      (fun j _ ↦ hZ_meas j)) (1 : ℝ)
  simp only [Finset.prod_apply] at hprod
  rw [hprod, Finset.prod_biUnion (pairwiseDisjoint_Ico_fidiFloorIdx J n)]
  refine Finset.prod_congr rfl fun ℓ _ ↦ ?_
  have hconst : (∏ j ∈ B ℓ, charFun (P.map (Z j)) 1) =
      ∏ _j ∈ B ℓ, charFun μ
        (((n : ℝ) ^ (1 / α))⁻¹ * ∑ q ∈ Finset.univ.filter (fun q : Fin J.card ↦ ℓ ≤ q),
          ξ.ofLp (J.orderIsoOfFin rfl q)) := by
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    dsimp only [Z]
    rw [charFun_map_mul_comp (hX_meas j), (hLaw j).map_eq,
      fidiBlockCoeff_of_mem J α n ξ ℓ hj, mul_one]
  rw [hconst, Finset.prod_const, Nat.card_Ico]

/-- Joint characteristic function of finite-dimensional evaluations of the canonical strictly
$\alpha$-stable spectrally positive Lévy process on `J : Finset I`. -/
private lemma charFun_map_fidiStablePosVec {α c₀ : ℝ} (hα1 : 1 < α) (hα2 : α < 2) (hc₀ : 0 < c₀)
    (J : Finset I) (ξ : EuclideanSpace ℝ J) :
    charFun ((strictlyAlphaStableLaw α c₀).map
        (fun ω ↦ toLp 2 fun s : J ↦ strictlyAlphaStablePosD01 α c₀ ω s.1)) ξ =
      ∏ ℓ : Fin J.card,
        Complex.exp (-(((fidiExtNode J ℓ.succ - fidiExtNode J ℓ.castSucc) * c₀ : ℝ) : ℂ) *
          ((|∑ q ∈ Finset.univ.filter (fun q : Fin J.card ↦ ℓ ≤ q),
              ξ.ofLp (J.orderIsoOfFin rfl q)| ^ α : ℝ) : ℂ) *
          (1 - Complex.I *
            (Real.sign (∑ q ∈ Finset.univ.filter (fun q : Fin J.card ↦ ℓ ≤ q),
              ξ.ofLp (J.orderIsoOfFin rfl q)) : ℂ) *
            (Real.tan (Real.pi * α / 2) : ℂ))) := by
  let P := strictlyAlphaStableLaw α c₀
  let Y := strictlyAlphaStablePosProcess α c₀
  have hLevy := isSpectrallyPositiveLevyProcess_strictlyAlphaStablePosProcess hα1 hα2 hc₀
  let e : Fin J.card ≃o J := J.orderIsoOfFin rfl
  let tNN : Fin (J.card + 1) → ℝ≥0 := fun i ↦ ⟨fidiExtNode J i, fidiExtNode_nonneg J i⟩
  have htNN_mono : Monotone tNN := fun _ _ hij ↦ monotone_fidiExtNode J hij
  let η (ℓ : Fin J.card) : ℝ :=
    ∑ q ∈ Finset.univ.filter (fun q : Fin J.card ↦ ℓ ≤ q), ξ.ofLp (e q)
  let Δ (ℓ : Fin J.card) (ω : Measure (ℝ × ℝ)) : ℝ :=
    Y (fidiExtNode J ℓ.succ) ω - Y (fidiExtNode J ℓ.castSucc) ω
  have hΔ_indep : iIndepFun Δ P := hLevy.1.hasIndepIncrements J.card tNN htNN_mono
  have hΔ_meas (ℓ : Fin J.card) : Measurable (Δ ℓ) :=
    (measurable_strictlyAlphaStablePosProcess α c₀ _).sub
      (measurable_strictlyAlphaStablePosProcess α c₀ _)
  have hvec_meas : Measurable (fun ω ↦ toLp 2 fun s : J ↦ strictlyAlphaStablePosD01 α c₀ ω s.1) :=
    (PiLp.continuous_toLp 2 _).measurable.comp
      (Measurable.of_eval fun s : J ↦ measurable_strictlyAlphaStablePosProcess α c₀ (s.1 : ℝ))
  have htele (ω : Measure (ℝ × ℝ)) : ∀ i : Fin (J.card + 1),
      (∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin J.card ↦ ℓ.castSucc < i), Δ ℓ ω) =
        Y (fidiExtNode J i) ω := by
    refine Fin.induction ?_ fun q ih ↦ ?_
    · have hemp : Finset.univ.filter (fun ℓ : Fin J.card ↦ ℓ.castSucc < (0 : Fin (J.card + 1))) =
          ∅ := by ext ℓ; simp
      rw [hemp, Finset.sum_empty, fidiExtNode_zero]
      exact (strictlyAlphaStablePosProcess_zero α c₀ ω).symm
    · rw [filter_castSucc_lt_succ' q, Finset.sum_insert (by simp), ih]
      dsimp only [Δ]; ring
  have hinner_eq : (fun ω ↦ ⟪toLp 2 fun s : J ↦ strictlyAlphaStablePosD01 α c₀ ω s.1, ξ⟫) =
      fun ω ↦ ∑ ℓ : Fin J.card, η ℓ * Δ ℓ ω := by
    ext ω
    rw [PiLp.inner_apply, ← e.toEquiv.sum_comp]
    simp_rw [e.coe_toEquiv]
    have hlhs : (∑ q : Fin J.card,
          inner ℝ (strictlyAlphaStablePosD01 α c₀ ω (e q).1) (ξ.ofLp (e q))) =
        ∑ q : Fin J.card, ∑ ℓ : Fin J.card, if ℓ ≤ q then ξ.ofLp (e q) * Δ ℓ ω else 0 := by
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      simp only [RCLike.inner_apply, conj_trivial, strictlyAlphaStablePosD01_apply]
      have hfilt : Finset.univ.filter (fun ℓ : Fin J.card ↦ ℓ ≤ q) =
          Finset.univ.filter (fun ℓ : Fin J.card ↦ ℓ.castSucc < q.succ) := by
        ext ℓ; simp [Fin.castSucc_lt_succ_iff]
      rw [show strictlyAlphaStablePosProcess α c₀ ((e q).1 : ℝ) ω =
            Y (fidiExtNode J q.succ) ω by rw [fidiExtNode_succ],
        ← htele ω q.succ, ← hfilt, Finset.mul_sum, Finset.sum_filter]
    rw [hlhs, Finset.sum_comm]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    dsimp only [η]; rw [Finset.sum_mul, Finset.sum_filter]
  rw [charFun_map_eq_charFun_map_inner_one hvec_meas.aemeasurable ξ, hinner_eq]
  have hprod := congrFun
    ((hΔ_indep.comp (fun ℓ x ↦ η ℓ * x) (fun _ ↦ by fun_prop)).charFun_map_fun_sum_eq_prod
      (fun ℓ ↦ (hΔ_meas ℓ).aemeasurable.const_mul (η ℓ))) (1 : ℝ)
  simp only [Finset.prod_apply] at hprod
  rw [hprod]
  refine Finset.prod_congr rfl fun ℓ _ ↦ ?_
  have hst : fidiExtNode J ℓ.castSucc ≤ fidiExtNode J ℓ.succ :=
    monotone_fidiExtNode J ℓ.castSucc_le_succ
  rw [charFun_map_mul_comp (hΔ_meas ℓ).aemeasurable, mul_one,
    hLevy.1.map_sub_eq (fidiExtNode_nonneg J ℓ.castSucc) hst,
    charFun_map_strictlyAlphaStablePosProcess hα1 hα2 hc₀ (sub_nonneg.mpr hst) (η ℓ)]

private lemma tendstoInDistribution_stable_fidi_finset_of_right_tail {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ} {α c : ℝ}
    (hα : α ∈ Ioo 1 2) (hc : 0 < c)
    (hIndep : iIndepFun X P) (hLaw : ∀ k, HasLaw (X k) μ P)
    (hInt : Integrable id μ) (hMean : ∫ x, x ∂μ = 0)
    (hRight : Tendsto (fun y : ℝ ↦ y ^ α * μ.real (Ici y)) atTop (𝓝 c))
    (hLeft : Tendsto (fun y : ℝ ↦ y ^ α * μ.real (Iic (-y))) atTop (𝓝 0))
    (J : Finset I) :
    TendstoInDistribution
      (fun (n : ℕ) ω (s : J) ↦
        flatRightInterpD01 (fun k ↦ (n : ℝ) ^ (-(1 / α)) * ∑ j ∈ Finset.range k, X j ω) n s.1)
      atTop
      (fun ω (s : J) ↦ strictlyAlphaStablePosD01 α ((stableAttrScale α c : ℝ) ^ α) ω s.1)
      (fun _ ↦ P) (strictlyAlphaStableLaw α ((stableAttrScale α c : ℝ) ^ α)) := by
  let c₀ : ℝ := (stableAttrScale α c : ℝ) ^ α
  have hc₀ : 0 < c₀ := Real.rpow_pos_of_pos (NNReal.coe_pos.mpr (stableAttrScale_pos hα hc)) α
  have hX_meas (j : ℕ) : AEMeasurable (X j) P := (hLaw j).aemeasurable
  let Yvec : Measure (ℝ × ℝ) → EuclideanSpace ℝ J :=
    fun ω ↦ toLp 2 fun s : J ↦ strictlyAlphaStablePosD01 α c₀ ω s.1
  have hYvec_meas : Measurable Yvec :=
    (PiLp.continuous_toLp 2 _).measurable.comp
      (Measurable.of_eval fun s : J ↦ measurable_strictlyAlphaStablePosProcess α c₀ (s.1 : ℝ))
  have hLp : TendstoInDistribution (fun n ↦ fidiWalkVec J α n X) atTop Yvec
      (fun _ ↦ P) (strictlyAlphaStableLaw α c₀) := by
    refine TendstoInDistribution.of_tendsto_charFun
      (fun n ↦ aemeasurable_fidiWalkVec hX_meas J α n) hYvec_meas.aemeasurable fun ξ ↦ ?_
    rw [charFun_map_fidiStablePosVec hα.1 hα.2 hc₀ J ξ]
    have hprod : Tendsto (fun n : ℕ ↦ ∏ ℓ : Fin J.card,
          (charFun μ (((n : ℝ) ^ (1 / α))⁻¹ *
            ∑ q ∈ Finset.univ.filter (fun q : Fin J.card ↦ ℓ ≤ q),
              ξ.ofLp (J.orderIsoOfFin rfl q))) ^
            (fidiFloorIdx J n ℓ.succ - fidiFloorIdx J n ℓ.castSucc))
        atTop (𝓝 (∏ ℓ : Fin J.card,
          Complex.exp (-(((fidiExtNode J ℓ.succ - fidiExtNode J ℓ.castSucc) * c₀ : ℝ) : ℂ) *
            ((|∑ q ∈ Finset.univ.filter (fun q : Fin J.card ↦ ℓ ≤ q),
                ξ.ofLp (J.orderIsoOfFin rfl q)| ^ α : ℝ) : ℂ) *
            (1 - Complex.I *
              (Real.sign (∑ q ∈ Finset.univ.filter (fun q : Fin J.card ↦ ℓ ≤ q),
                ξ.ofLp (J.orderIsoOfFin rfl q)) : ℂ) *
              (Real.tan (Real.pi * α / 2) : ℂ))))) :=
      tendsto_finsetProd Finset.univ fun ℓ _ ↦
        tendsto_charFun_pow_sub_floor_stable hα hc hInt hMean hRight hLeft
          (fidiExtNode_nonneg J ℓ.castSucc) (monotone_fidiExtNode J ℓ.castSucc_le_succ) _
    exact hprod.congr fun n ↦ (charFun_map_fidiWalkVec hIndep hLaw J α n ξ).symm
  have hpi := hLp.continuous_comp (PiLp.continuous_ofLp 2 (fun _ : J ↦ ℝ))
  have hEq : (fun n : ℕ ↦ (ofLp (p := 2) (V := J → ℝ)) ∘ fidiWalkVec J α n X) =
      fun (n : ℕ) ω (s : J) ↦
        flatRightInterpD01 (fun k ↦ (n : ℝ) ^ (-(1 / α)) * ∑ j ∈ Finset.range k, X j ω) n s.1 := by
    ext n ω s
    simp only [Function.comp_apply, fidiWalkVec, ofLp_toLp, flatRightInterpD01_apply,
      rpow_neg_one_div_eq_inv]
  have hEqR : ((ofLp (p := 2) (V := J → ℝ)) ∘ Yvec) =
      fun ω (s : J) ↦ strictlyAlphaStablePosD01 α c₀ ω s.1 := by
    ext ω s; simp [Yvec]
  rw [hEq, hEqR] at hpi
  exact hpi

/-- **Finite-dimensional convergence of normalized i.i.d. partial-sum processes (right Pareto
tail)**: for $\alpha \in (1, 2)$, $c > 0$, centered i.i.d. innovations $(X_k)$ with one-sided right
Pareto tail $\mu([y, \infty)) \sim c y^{-\alpha}$ and negligible left tail, and any finite tuple of
times $t : \mathrm{Fin}\,k \to [0, 1]$, the finite-dimensional vector
$(n^{-1/\alpha} \sum_{j < \lfloor n t_i \rfloor} X_j)_{i < k}$ converges in distribution to the
canonical strictly $\alpha$-stable spectrally positive Lévy process evaluated at $t$, with scale
parameter $c_0 = (\mathrm{stableAttrScale}(\alpha, c))^\alpha$. -/
theorem tendstoInDistribution_stable_fidi_of_right_tail {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} {α c : ℝ} (hα : α ∈ Ioo 1 2) (hc : 0 < c)
    (hIndep : iIndepFun X P) (hLaw : ∀ k, HasLaw (X k) μ P)
    (hInt : Integrable id μ) (hMean : ∫ x, x ∂μ = 0)
    (hRight : Tendsto (fun y : ℝ ↦ y ^ α * μ.real (Ici y)) atTop (𝓝 c))
    (hLeft : Tendsto (fun y : ℝ ↦ y ^ α * μ.real (Iic (-y))) atTop (𝓝 0))
    (k : ℕ) (t : Fin k → I) :
    TendstoInDistribution
      (fun (n : ℕ) ω (i : Fin k) ↦
        flatRightInterpD01 (fun m ↦ (n : ℝ) ^ (-(1 / α)) * ∑ j ∈ Finset.range m, X j ω) n (t i))
      atTop
      (fun ω (i : Fin k) ↦ strictlyAlphaStablePosD01 α ((stableAttrScale α c : ℝ) ^ α) ω (t i))
      (fun _ ↦ P) (strictlyAlphaStableLaw α ((stableAttrScale α c : ℝ) ^ α)) := by
  classical
  let J : Finset I := Finset.univ.image t
  let g : (J → ℝ) → (Fin k → ℝ) := fun v i ↦ v ⟨t i, Finset.mem_image_of_mem t (Finset.mem_univ i)⟩
  have hg : Continuous g := continuous_pi fun i ↦ continuous_apply _
  simpa only [Function.comp_def, g] using
    (tendstoInDistribution_stable_fidi_finset_of_right_tail hα hc hIndep hLaw hInt hMean
      hRight hLeft J).continuous_comp hg

/-- **Finite-dimensional convergence of normalized i.i.d. partial-sum processes (left Pareto
tail)**: spectrally negative counterpart of `tendstoInDistribution_stable_fidi_of_right_tail`,
converging in distribution to the canonical strictly $\alpha$-stable spectrally negative Lévy
process `strictlyAlphaStableNegD01`. -/
theorem tendstoInDistribution_stable_fidi_of_left_tail {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} {α c : ℝ} (hα : α ∈ Ioo 1 2) (hc : 0 < c)
    (hIndep : iIndepFun X P) (hLaw : ∀ k, HasLaw (X k) μ P)
    (hInt : Integrable id μ) (hMean : ∫ x, x ∂μ = 0)
    (hLeft : Tendsto (fun y : ℝ ↦ y ^ α * μ.real (Iic (-y))) atTop (𝓝 c))
    (hRight : Tendsto (fun y : ℝ ↦ y ^ α * μ.real (Ici y)) atTop (𝓝 0))
    (k : ℕ) (t : Fin k → I) :
    TendstoInDistribution
      (fun (n : ℕ) ω (i : Fin k) ↦
        flatRightInterpD01 (fun m ↦ (n : ℝ) ^ (-(1 / α)) * ∑ j ∈ Finset.range m, X j ω) n (t i))
      atTop
      (fun ω (i : Fin k) ↦ strictlyAlphaStableNegD01 α ((stableAttrScale α c : ℝ) ^ α) ω (t i))
      (fun _ ↦ P) (strictlyAlphaStableLaw α ((stableAttrScale α c : ℝ) ^ α)) := by
  have _ := isProbabilityMeasure_map_neg' μ
  have hLaw' : ∀ j, HasLaw (fun ω ↦ -X j ω) (μ.map (fun x : ℝ ↦ -x)) P := fun j ↦
    ⟨measurable_neg.comp_aemeasurable (hLaw j).aemeasurable, by
      change P.map ((fun x : ℝ ↦ -x) ∘ X j) = _
      rw [← AEMeasurable.map_map_of_aemeasurable measurable_neg.aemeasurable
        (hLaw j).aemeasurable, (hLaw j).map_eq]⟩
  have hpos := tendstoInDistribution_stable_fidi_of_right_tail hα hc
    (hIndep.comp (fun _ x ↦ -x) (fun _ ↦ measurable_neg)) hLaw'
    (integrable_id_map_neg' hInt) (integral_id_map_neg' hMean)
    (hLeft.congr fun y ↦ by rw [← map_neg_real_Ici'])
    (hRight.congr fun y ↦ by rw [← map_neg_real_Iic']) k t
  have hneg := hpos.continuous_comp (continuous_neg (G := Fin k → ℝ))
  have hEqL : (fun (n : ℕ) ↦ (fun v : Fin k → ℝ ↦ -v) ∘ fun ω (i : Fin k) ↦
        flatRightInterpD01 (fun m ↦ (n : ℝ) ^ (-(1 / α)) *
          ∑ j ∈ Finset.range m, ((fun x : ℝ ↦ -x) ∘ X j) ω) n (t i)) =
      fun (n : ℕ) ω (i : Fin k) ↦
        flatRightInterpD01 (fun m ↦ (n : ℝ) ^ (-(1 / α)) *
          ∑ j ∈ Finset.range m, X j ω) n (t i) := by
    ext n ω i
    simp [flatRightInterpD01_apply, Finset.sum_neg_distrib]
  have hEqR : ((fun v : Fin k → ℝ ↦ -v) ∘ fun ω (i : Fin k) ↦
        strictlyAlphaStablePosD01 α ((stableAttrScale α c : ℝ) ^ α) ω (t i)) =
      fun ω (i : Fin k) ↦
        strictlyAlphaStableNegD01 α ((stableAttrScale α c : ℝ) ^ α) ω (t i) := by
    ext ω i; rfl
  rw [hEqL, hEqR] at hneg
  exact hneg

end FidiConvergence

/-! ### Section 3: Prokhorov Functional Limit Theorem in $\mathcal{D}[0, 1]$ -/

section StableProkhorov

private lemma tendsto_abs_tail_of_one_sided {μ : Measure ℝ} [IsProbabilityMeasure μ] {α c₁ c₂ : ℝ}
    (hRight : Tendsto (fun y : ℝ ↦ y ^ α * μ.real (Ici y)) atTop (𝓝 c₁))
    (hLeft : Tendsto (fun y : ℝ ↦ y ^ α * μ.real (Iic (-y))) atTop (𝓝 c₂)) :
    Tendsto (fun y : ℝ ↦ y ^ α * μ.real {x : ℝ | y ≤ |x|}) atTop (𝓝 (c₁ + c₂)) := by
  refine (hRight.add hLeft).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
  have hdisj : Disjoint (Ici y) (Iic (-y)) :=
    Set.disjoint_left.mpr fun x hx1 hx2 ↦ by linarith [mem_Ici.mp hx1, mem_Iic.mp hx2]
  have hunion : {x : ℝ | y ≤ |x|} = Ici y ∪ Iic (-y) := by
    ext x; simp only [mem_ofPred_eq, mem_union, mem_Ici, mem_Iic, le_abs]
    constructor <;> rintro (h | h)
    · exact Or.inl h
    · exact Or.inr (by linarith)
    · exact Or.inl h
    · exact Or.inr (by linarith)
  rw [hunion, measureReal_union hdisj measurableSet_Iic, mul_add]

/-- **Prokhorov's functional limit theorem for strictly $\alpha$-stable random walks (right Pareto
tail)**: for $\alpha \in (1, 2)$, $c > 0$, and centered i.i.d. real random variables $(X_k)$ with
law $\mu$ satisfying $y^\alpha \mu([y, \infty)) \to c$ and $y^\alpha \mu((-\infty, -y]) \to 0$,
the càdlàg rescaled partial-sum process
$$W_n(t) = n^{-1/\alpha} \sum_{j < \lfloor n t \rfloor} X_j, \qquad t \in [0, 1],$$
converges in distribution in `SkorokhodD01` ($\mathcal{D}[0, 1]$ with Billingsley's $J_1$ metric)
to the canonical strictly $\alpha$-stable spectrally positive Lévy process
`strictlyAlphaStablePosD01 α ((stableAttrScale α c) ^ α)`. -/
theorem tendstoInDistribution_skorokhodD01_stable_of_right_tail {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} {α c : ℝ} (hα : α ∈ Ioo 1 2) (hc : 0 < c)
    (hIndep : iIndepFun X P) (hLaw : ∀ k, HasLaw (X k) μ P)
    (hInt : Integrable id μ) (hMean : ∫ x, x ∂μ = 0)
    (hRight : Tendsto (fun y : ℝ ↦ y ^ α * μ.real (Ici y)) atTop (𝓝 c))
    (hLeft : Tendsto (fun y : ℝ ↦ y ^ α * μ.real (Iic (-y))) atTop (𝓝 0)) :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦
        flatRightInterpD01 (fun k ↦ (n : ℝ) ^ (-(1 / α)) * ∑ j ∈ Finset.range k, X j ω) n)
      atTop
      (strictlyAlphaStablePosD01 α ((stableAttrScale α c : ℝ) ^ α))
      (fun _ ↦ P) (strictlyAlphaStableLaw α ((stableAttrScale α c : ℝ) ^ α)) := by
  let c₀ : ℝ := (stableAttrScale α c : ℝ) ^ α
  let Xn (n j : ℕ) (ω : Ω) : ℝ := (n : ℝ) ^ (-(1 / α)) * X j ω
  have hW_eq : (fun (n : ℕ) ω ↦
        flatRightInterpD01 (fun k ↦ (n : ℝ) ^ (-(1 / α)) * ∑ j ∈ Finset.range k, X j ω) n) =
      fun (n : ℕ) ω ↦ flatRightInterpD01 (fun k ↦ ∑ j ∈ Finset.range k, Xn n j ω) n := by
    ext n ω t; simp [flatRightInterpD01_apply, Xn, Finset.mul_sum]
  rw [hW_eq]
  have hXn_meas : ∀ n j, j < n → AEMeasurable (Xn n j) P := fun n j _ ↦
    (hLaw j).aemeasurable.const_mul _
  have hXn_indep : ∀ n, iIndepFun (Xn n) P := fun n ↦
    hIndep.comp (fun _ x ↦ (n : ℝ) ^ (-(1 / α)) * x) (fun _ ↦ by fun_prop)
  have hW_meas : ∀ n, AEMeasurable
      (fun ω ↦ flatRightInterpD01 (fun k ↦ ∑ j ∈ Finset.range k, Xn n j ω) n) P := fun n ↦
    aemeasurable_flatRightInterpD01 fun k hk ↦
      Finset.aemeasurable_fun_sum _ fun j hj ↦
        (hLaw j).aemeasurable.const_mul _
  obtain ⟨C, hC_pos, htail⟩ := exists_block_tail_bound_of_stable_tail hα hIndep hLaw hInt hMean
    (tendsto_abs_tail_of_one_sided hRight hLeft)
  have hTight : IsTightMeasureSet (Set.range fun n ↦
      P.map (fun ω ↦ flatRightInterpD01 (fun k ↦ ∑ j ∈ Finset.range k, Xn n j ω) n)) :=
    isTightMeasureSet_flatRightInterpD01_of_tail_bound
      (Ω := fun _ ↦ Ω) (P := fun _ ↦ P) (m := id) (X := Xn)
      hXn_meas hXn_indep (N₀ := 1) (C := C) (α := α) hC_pos.le (by linarith [hα.1]) (fun n hn ↦ hn)
      fun n hn a b hab hbn ε hε ↦ by
        have hsum_eq : ∀ ω, ∑ j ∈ Finset.Ico a b, Xn n j ω =
            ((n : ℝ) ^ (1 / α))⁻¹ * ∑ j ∈ Finset.Ico a b, X j ω := fun ω ↦ by
          simp only [Xn, ← Finset.mul_sum, rpow_neg_one_div_eq_inv]
        simpa only [hsum_eq, id_eq] using htail n hn a b hab hbn ε hε
  refine tendstoInDistribution_skorokhodD01_of_isTightMeasureSet_of_fidi
    hW_meas (measurable_strictlyAlphaStablePosD01 α c₀).aemeasurable hTight fun k t ↦ ?_
  have hfidi := tendstoInDistribution_stable_fidi_of_right_tail hα hc hIndep hLaw hInt hMean
    hRight hLeft k t
  have hEqFidi : (fun (n : ℕ) ω (i : Fin k) ↦
        flatRightInterpD01 (fun m ↦ (n : ℝ) ^ (-(1 / α)) * ∑ j ∈ Finset.range m, X j ω) n (t i)) =
      fun (n : ℕ) ω (i : Fin k) ↦
        flatRightInterpD01 (fun m ↦ ∑ j ∈ Finset.range m, Xn n j ω) n (t i) := by
    ext n ω i; simp [flatRightInterpD01_apply, Xn, Finset.mul_sum]
  rw [hEqFidi] at hfidi
  exact hfidi

/-- **Prokhorov's functional limit theorem for strictly $\alpha$-stable random walks (left Pareto
tail)**: spectrally negative counterpart of
`tendstoInDistribution_skorokhodD01_stable_of_right_tail`, converging in distribution in
`SkorokhodD01` to the canonical strictly $\alpha$-stable spectrally negative Lévy process
`strictlyAlphaStableNegD01 α ((stableAttrScale α c) ^ α)`. -/
theorem tendstoInDistribution_skorokhodD01_stable_of_left_tail {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} {α c : ℝ} (hα : α ∈ Ioo 1 2) (hc : 0 < c)
    (hIndep : iIndepFun X P) (hLaw : ∀ k, HasLaw (X k) μ P)
    (hInt : Integrable id μ) (hMean : ∫ x, x ∂μ = 0)
    (hLeft : Tendsto (fun y : ℝ ↦ y ^ α * μ.real (Iic (-y))) atTop (𝓝 c))
    (hRight : Tendsto (fun y : ℝ ↦ y ^ α * μ.real (Ici y)) atTop (𝓝 0)) :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦
        flatRightInterpD01 (fun k ↦ (n : ℝ) ^ (-(1 / α)) * ∑ j ∈ Finset.range k, X j ω) n)
      atTop
      (strictlyAlphaStableNegD01 α ((stableAttrScale α c : ℝ) ^ α))
      (fun _ ↦ P) (strictlyAlphaStableLaw α ((stableAttrScale α c : ℝ) ^ α)) := by
  have _ := isProbabilityMeasure_map_neg' μ
  have hLaw' : ∀ j, HasLaw (fun ω ↦ -X j ω) (μ.map (fun x : ℝ ↦ -x)) P := fun j ↦
    ⟨measurable_neg.comp_aemeasurable (hLaw j).aemeasurable, by
      change P.map ((fun x : ℝ ↦ -x) ∘ X j) = _
      rw [← AEMeasurable.map_map_of_aemeasurable measurable_neg.aemeasurable
        (hLaw j).aemeasurable, (hLaw j).map_eq]⟩
  have hpos := tendstoInDistribution_skorokhodD01_stable_of_right_tail hα hc
    (hIndep.comp (fun _ x ↦ -x) (fun _ ↦ measurable_neg)) hLaw'
    (integrable_id_map_neg' hInt) (integral_id_map_neg' hMean)
    (hLeft.congr fun y ↦ by rw [← map_neg_real_Ici'])
    (hRight.congr fun y ↦ by rw [← map_neg_real_Iic'])
  have hneg := hpos.continuous_comp continuous_neg_skorokhodD01
  have hEqL : (fun (n : ℕ) ↦ (fun f : SkorokhodD01 ↦ -f) ∘ fun ω ↦
        flatRightInterpD01 (fun k ↦ (n : ℝ) ^ (-(1 / α)) *
          ∑ j ∈ Finset.range k, ((fun x : ℝ ↦ -x) ∘ X j) ω) n) =
      fun (n : ℕ) ω ↦
        flatRightInterpD01 (fun k ↦ (n : ℝ) ^ (-(1 / α)) * ∑ j ∈ Finset.range k, X j ω) n := by
    ext n ω t
    simp [flatRightInterpD01_apply, Finset.sum_neg_distrib]
  have hEqR : ((fun f : SkorokhodD01 ↦ -f) ∘
        strictlyAlphaStablePosD01 α ((stableAttrScale α c : ℝ) ^ α)) =
      strictlyAlphaStableNegD01 α ((stableAttrScale α c : ℝ) ^ α) := by
    ext ω t; rfl
  rw [hEqL, hEqR] at hneg
  exact hneg

end StableProkhorov

/-! ### Section 4: Portmanteau Strip and Endpoint Inequalities for Rescaled Walks -/

section StripPortmanteau

private lemma strip_Icc_flatRight_iff (f : ℕ → ℝ) (n : ℕ) (a b : ℝ) :
    (∀ t : I, a ≤ flatRightInterpD01 f n t ∧ flatRightInterpD01 f n t ≤ b) ↔
      ∀ k ≤ n, a ≤ f k ∧ f k ≤ b := by
  constructor
  · intro h k hk
    rcases eq_or_lt_of_le (Nat.zero_le n) with rfl | hn
    · have hk0 : k = 0 := Nat.le_zero.mp hk
      subst hk0; simpa [flatRightInterpD01_zero] using h 0
    · have hmem : (k : ℝ) / (n : ℝ) ∈ I :=
        unitInterval.div_mem (Nat.cast_nonneg k) (Nat.cast_nonneg n) (Nat.cast_le.mpr hk)
      simpa [flatRightInterpD01_grid f hn hmem] using h ⟨(k : ℝ) / (n : ℝ), hmem⟩
  · intro h t
    have hle : ⌊(n : ℝ) * (t : ℝ)⌋₊ ≤ n :=
      Nat.floor_le_of_le (by simpa using mul_le_mul_of_nonneg_left t.2.2 (Nat.cast_nonneg n))
    exact h _ hle

private lemma strip_Ioo_flatRight_iff (f : ℕ → ℝ) (n : ℕ) (a b : ℝ) :
    (a < infFunctional (flatRightInterpD01 f n) ∧ supFunctional (flatRightInterpD01 f n) < b) ↔
      ∀ k ≤ n, a < f k ∧ f k < b := by
  rw [infFunctional_flatRightInterpD01, supFunctional_flatRightInterpD01,
    Finset.lt_inf'_iff, Finset.sup'_lt_iff]
  constructor
  · rintro ⟨ha, hb⟩ k hk
    exact ⟨ha k (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)),
      hb k (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))⟩
  · intro h
    exact ⟨fun k hk ↦ (h k (Nat.le_of_lt_succ (Finset.mem_range.mp hk))).1,
      fun k hk ↦ (h k (Nat.le_of_lt_succ (Finset.mem_range.mp hk))).2⟩

/-- **Portmanteau closed-strip upper bound (right Pareto tail)**: the limsup of the probability
that the rescaled partial-sum walk stays in `[a, b]` up to time `n` is bounded above by the
corresponding closed-strip probability for `strictlyAlphaStablePosD01`. -/
theorem limsup_measure_walk_strip_Icc_le_of_right_tail {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} {α c : ℝ} (hα : α ∈ Ioo 1 2) (hc : 0 < c)
    (hIndep : iIndepFun X P) (hLaw : ∀ k, HasLaw (X k) μ P)
    (hInt : Integrable id μ) (hMean : ∫ x, x ∂μ = 0)
    (hRight : Tendsto (fun y : ℝ ↦ y ^ α * μ.real (Ici y)) atTop (𝓝 c))
    (hLeft : Tendsto (fun y : ℝ ↦ y ^ α * μ.real (Iic (-y))) atTop (𝓝 0))
    (a b : ℝ) :
    atTop.limsup (fun n : ℕ ↦ P {ω | ∀ k ≤ n,
        a ≤ (n : ℝ) ^ (-(1 / α)) * ∑ j ∈ Finset.range k, X j ω ∧
          (n : ℝ) ^ (-(1 / α)) * ∑ j ∈ Finset.range k, X j ω ≤ b}) ≤
      strictlyAlphaStableLaw α ((stableAttrScale α c : ℝ) ^ α)
        {ω | ∀ t : I,
          a ≤ strictlyAlphaStablePosD01 α ((stableAttrScale α c : ℝ) ^ α) ω t ∧
            strictlyAlphaStablePosD01 α ((stableAttrScale α c : ℝ) ^ α) ω t ≤ b} := by
  have h := limsup_measure_strip_Icc_le_of_tendstoInDistribution
    (tendstoInDistribution_skorokhodD01_stable_of_right_tail hα hc hIndep hLaw hInt hMean
      hRight hLeft) a b
  simpa only [strip_Icc_flatRight_iff] using h

/-- **Portmanteau closed-strip with endpoint upper bound (right Pareto tail)**. -/
theorem limsup_measure_walk_strip_Icc_endpoint_le_of_right_tail {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} {α c : ℝ} (hα : α ∈ Ioo 1 2) (hc : 0 < c)
    (hIndep : iIndepFun X P) (hLaw : ∀ k, HasLaw (X k) μ P)
    (hInt : Integrable id μ) (hMean : ∫ x, x ∂μ = 0)
    (hRight : Tendsto (fun y : ℝ ↦ y ^ α * μ.real (Ici y)) atTop (𝓝 c))
    (hLeft : Tendsto (fun y : ℝ ↦ y ^ α * μ.real (Iic (-y))) atTop (𝓝 0))
    (a b u v : ℝ) :
    atTop.limsup (fun n : ℕ ↦ P {ω |
        (∀ k ≤ n, a ≤ (n : ℝ) ^ (-(1 / α)) * ∑ j ∈ Finset.range k, X j ω ∧
          (n : ℝ) ^ (-(1 / α)) * ∑ j ∈ Finset.range k, X j ω ≤ b) ∧
        u ≤ (n : ℝ) ^ (-(1 / α)) * ∑ j ∈ Finset.range n, X j ω ∧
        (n : ℝ) ^ (-(1 / α)) * ∑ j ∈ Finset.range n, X j ω ≤ v}) ≤
      strictlyAlphaStableLaw α ((stableAttrScale α c : ℝ) ^ α)
        {ω | (∀ t : I,
          a ≤ strictlyAlphaStablePosD01 α ((stableAttrScale α c : ℝ) ^ α) ω t ∧
            strictlyAlphaStablePosD01 α ((stableAttrScale α c : ℝ) ^ α) ω t ≤ b) ∧
          u ≤ strictlyAlphaStablePosD01 α ((stableAttrScale α c : ℝ) ^ α) ω 1 ∧
          strictlyAlphaStablePosD01 α ((stableAttrScale α c : ℝ) ^ α) ω 1 ≤ v} := by
  have h := limsup_measure_strip_Icc_endpoint_le_of_tendstoInDistribution
    (tendstoInDistribution_skorokhodD01_stable_of_right_tail hα hc hIndep hLaw hInt hMean
      hRight hLeft) a b u v
  simpa only [strip_Icc_flatRight_iff, flatRightInterpD01_one] using h

/-- **Portmanteau open-strip lower bound (right Pareto tail)**: the liminf of the probability
that the rescaled partial-sum walk stays strictly inside `(a, b)` up to time `n` is bounded below
by the corresponding open-strip probability for `strictlyAlphaStablePosD01`. -/
theorem le_liminf_measure_walk_strip_Ioo_of_right_tail {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} {α c : ℝ} (hα : α ∈ Ioo 1 2) (hc : 0 < c)
    (hIndep : iIndepFun X P) (hLaw : ∀ k, HasLaw (X k) μ P)
    (hInt : Integrable id μ) (hMean : ∫ x, x ∂μ = 0)
    (hRight : Tendsto (fun y : ℝ ↦ y ^ α * μ.real (Ici y)) atTop (𝓝 c))
    (hLeft : Tendsto (fun y : ℝ ↦ y ^ α * μ.real (Iic (-y))) atTop (𝓝 0))
    (a b : ℝ) :
    strictlyAlphaStableLaw α ((stableAttrScale α c : ℝ) ^ α)
        {ω | a < infFunctional (strictlyAlphaStablePosD01 α ((stableAttrScale α c : ℝ) ^ α) ω) ∧
          supFunctional (strictlyAlphaStablePosD01 α ((stableAttrScale α c : ℝ) ^ α) ω) < b} ≤
      atTop.liminf (fun n : ℕ ↦ P {ω | ∀ k ≤ n,
        a < (n : ℝ) ^ (-(1 / α)) * ∑ j ∈ Finset.range k, X j ω ∧
          (n : ℝ) ^ (-(1 / α)) * ∑ j ∈ Finset.range k, X j ω < b}) := by
  have h := le_liminf_measure_strip_Ioo_of_tendstoInDistribution
    (tendstoInDistribution_skorokhodD01_stable_of_right_tail hα hc hIndep hLaw hInt hMean
      hRight hLeft) a b
  simpa only [strip_Ioo_flatRight_iff] using h

/-- **Portmanteau open-strip with endpoint lower bound (right Pareto tail)**. -/
theorem le_liminf_measure_walk_strip_Ioo_endpoint_of_right_tail {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} {α c : ℝ} (hα : α ∈ Ioo 1 2) (hc : 0 < c)
    (hIndep : iIndepFun X P) (hLaw : ∀ k, HasLaw (X k) μ P)
    (hInt : Integrable id μ) (hMean : ∫ x, x ∂μ = 0)
    (hRight : Tendsto (fun y : ℝ ↦ y ^ α * μ.real (Ici y)) atTop (𝓝 c))
    (hLeft : Tendsto (fun y : ℝ ↦ y ^ α * μ.real (Iic (-y))) atTop (𝓝 0))
    (a b u v : ℝ) :
    strictlyAlphaStableLaw α ((stableAttrScale α c : ℝ) ^ α)
        {ω | a < infFunctional (strictlyAlphaStablePosD01 α ((stableAttrScale α c : ℝ) ^ α) ω) ∧
          supFunctional (strictlyAlphaStablePosD01 α ((stableAttrScale α c : ℝ) ^ α) ω) < b ∧
          u < strictlyAlphaStablePosD01 α ((stableAttrScale α c : ℝ) ^ α) ω 1 ∧
          strictlyAlphaStablePosD01 α ((stableAttrScale α c : ℝ) ^ α) ω 1 < v} ≤
      atTop.liminf (fun n : ℕ ↦ P {ω |
        (∀ k ≤ n, a < (n : ℝ) ^ (-(1 / α)) * ∑ j ∈ Finset.range k, X j ω ∧
          (n : ℝ) ^ (-(1 / α)) * ∑ j ∈ Finset.range k, X j ω < b) ∧
        u < (n : ℝ) ^ (-(1 / α)) * ∑ j ∈ Finset.range n, X j ω ∧
        (n : ℝ) ^ (-(1 / α)) * ∑ j ∈ Finset.range n, X j ω < v}) := by
  have h := le_liminf_measure_strip_Ioo_endpoint_of_tendstoInDistribution
    (tendstoInDistribution_skorokhodD01_stable_of_right_tail hα hc hIndep hLaw hInt hMean
      hRight hLeft) a b u v
  refine h.trans_eq (congrArg atTop.liminf (funext fun n ↦ congrArg P ?_))
  ext ω; simp only [mem_ofPred_eq, flatRightInterpD01_one, ← and_assoc, strip_Ioo_flatRight_iff]

/-- **Portmanteau closed-strip upper bound (left Pareto tail)**. -/
theorem limsup_measure_walk_strip_Icc_le_of_left_tail {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} {α c : ℝ} (hα : α ∈ Ioo 1 2) (hc : 0 < c)
    (hIndep : iIndepFun X P) (hLaw : ∀ k, HasLaw (X k) μ P)
    (hInt : Integrable id μ) (hMean : ∫ x, x ∂μ = 0)
    (hLeft : Tendsto (fun y : ℝ ↦ y ^ α * μ.real (Iic (-y))) atTop (𝓝 c))
    (hRight : Tendsto (fun y : ℝ ↦ y ^ α * μ.real (Ici y)) atTop (𝓝 0))
    (a b : ℝ) :
    atTop.limsup (fun n : ℕ ↦ P {ω | ∀ k ≤ n,
        a ≤ (n : ℝ) ^ (-(1 / α)) * ∑ j ∈ Finset.range k, X j ω ∧
          (n : ℝ) ^ (-(1 / α)) * ∑ j ∈ Finset.range k, X j ω ≤ b}) ≤
      strictlyAlphaStableLaw α ((stableAttrScale α c : ℝ) ^ α)
        {ω | ∀ t : I,
          a ≤ strictlyAlphaStableNegD01 α ((stableAttrScale α c : ℝ) ^ α) ω t ∧
            strictlyAlphaStableNegD01 α ((stableAttrScale α c : ℝ) ^ α) ω t ≤ b} := by
  have h := limsup_measure_strip_Icc_le_of_tendstoInDistribution
    (tendstoInDistribution_skorokhodD01_stable_of_left_tail hα hc hIndep hLaw hInt hMean
      hLeft hRight) a b
  simpa only [strip_Icc_flatRight_iff] using h

/-- **Portmanteau closed-strip with endpoint upper bound (left Pareto tail)**. -/
theorem limsup_measure_walk_strip_Icc_endpoint_le_of_left_tail {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} {α c : ℝ} (hα : α ∈ Ioo 1 2) (hc : 0 < c)
    (hIndep : iIndepFun X P) (hLaw : ∀ k, HasLaw (X k) μ P)
    (hInt : Integrable id μ) (hMean : ∫ x, x ∂μ = 0)
    (hLeft : Tendsto (fun y : ℝ ↦ y ^ α * μ.real (Iic (-y))) atTop (𝓝 c))
    (hRight : Tendsto (fun y : ℝ ↦ y ^ α * μ.real (Ici y)) atTop (𝓝 0))
    (a b u v : ℝ) :
    atTop.limsup (fun n : ℕ ↦ P {ω |
        (∀ k ≤ n, a ≤ (n : ℝ) ^ (-(1 / α)) * ∑ j ∈ Finset.range k, X j ω ∧
          (n : ℝ) ^ (-(1 / α)) * ∑ j ∈ Finset.range k, X j ω ≤ b) ∧
        u ≤ (n : ℝ) ^ (-(1 / α)) * ∑ j ∈ Finset.range n, X j ω ∧
        (n : ℝ) ^ (-(1 / α)) * ∑ j ∈ Finset.range n, X j ω ≤ v}) ≤
      strictlyAlphaStableLaw α ((stableAttrScale α c : ℝ) ^ α)
        {ω | (∀ t : I,
          a ≤ strictlyAlphaStableNegD01 α ((stableAttrScale α c : ℝ) ^ α) ω t ∧
            strictlyAlphaStableNegD01 α ((stableAttrScale α c : ℝ) ^ α) ω t ≤ b) ∧
          u ≤ strictlyAlphaStableNegD01 α ((stableAttrScale α c : ℝ) ^ α) ω 1 ∧
          strictlyAlphaStableNegD01 α ((stableAttrScale α c : ℝ) ^ α) ω 1 ≤ v} := by
  have h := limsup_measure_strip_Icc_endpoint_le_of_tendstoInDistribution
    (tendstoInDistribution_skorokhodD01_stable_of_left_tail hα hc hIndep hLaw hInt hMean
      hLeft hRight) a b u v
  simpa only [strip_Icc_flatRight_iff, flatRightInterpD01_one] using h

/-- **Portmanteau open-strip lower bound (left Pareto tail)**. -/
theorem le_liminf_measure_walk_strip_Ioo_of_left_tail {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} {α c : ℝ} (hα : α ∈ Ioo 1 2) (hc : 0 < c)
    (hIndep : iIndepFun X P) (hLaw : ∀ k, HasLaw (X k) μ P)
    (hInt : Integrable id μ) (hMean : ∫ x, x ∂μ = 0)
    (hLeft : Tendsto (fun y : ℝ ↦ y ^ α * μ.real (Iic (-y))) atTop (𝓝 c))
    (hRight : Tendsto (fun y : ℝ ↦ y ^ α * μ.real (Ici y)) atTop (𝓝 0))
    (a b : ℝ) :
    strictlyAlphaStableLaw α ((stableAttrScale α c : ℝ) ^ α)
        {ω | a < infFunctional (strictlyAlphaStableNegD01 α ((stableAttrScale α c : ℝ) ^ α) ω) ∧
          supFunctional (strictlyAlphaStableNegD01 α ((stableAttrScale α c : ℝ) ^ α) ω) < b} ≤
      atTop.liminf (fun n : ℕ ↦ P {ω | ∀ k ≤ n,
        a < (n : ℝ) ^ (-(1 / α)) * ∑ j ∈ Finset.range k, X j ω ∧
          (n : ℝ) ^ (-(1 / α)) * ∑ j ∈ Finset.range k, X j ω < b}) := by
  have h := le_liminf_measure_strip_Ioo_of_tendstoInDistribution
    (tendstoInDistribution_skorokhodD01_stable_of_left_tail hα hc hIndep hLaw hInt hMean
      hLeft hRight) a b
  simpa only [strip_Ioo_flatRight_iff] using h

/-- **Portmanteau open-strip with endpoint lower bound (left Pareto tail)**. -/
theorem le_liminf_measure_walk_strip_Ioo_endpoint_of_left_tail {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} {α c : ℝ} (hα : α ∈ Ioo 1 2) (hc : 0 < c)
    (hIndep : iIndepFun X P) (hLaw : ∀ k, HasLaw (X k) μ P)
    (hInt : Integrable id μ) (hMean : ∫ x, x ∂μ = 0)
    (hLeft : Tendsto (fun y : ℝ ↦ y ^ α * μ.real (Iic (-y))) atTop (𝓝 c))
    (hRight : Tendsto (fun y : ℝ ↦ y ^ α * μ.real (Ici y)) atTop (𝓝 0))
    (a b u v : ℝ) :
    strictlyAlphaStableLaw α ((stableAttrScale α c : ℝ) ^ α)
        {ω | a < infFunctional (strictlyAlphaStableNegD01 α ((stableAttrScale α c : ℝ) ^ α) ω) ∧
          supFunctional (strictlyAlphaStableNegD01 α ((stableAttrScale α c : ℝ) ^ α) ω) < b ∧
          u < strictlyAlphaStableNegD01 α ((stableAttrScale α c : ℝ) ^ α) ω 1 ∧
          strictlyAlphaStableNegD01 α ((stableAttrScale α c : ℝ) ^ α) ω 1 < v} ≤
      atTop.liminf (fun n : ℕ ↦ P {ω |
        (∀ k ≤ n, a < (n : ℝ) ^ (-(1 / α)) * ∑ j ∈ Finset.range k, X j ω ∧
          (n : ℝ) ^ (-(1 / α)) * ∑ j ∈ Finset.range k, X j ω < b) ∧
        u < (n : ℝ) ^ (-(1 / α)) * ∑ j ∈ Finset.range n, X j ω ∧
        (n : ℝ) ^ (-(1 / α)) * ∑ j ∈ Finset.range n, X j ω < v}) := by
  have h := le_liminf_measure_strip_Ioo_endpoint_of_tendstoInDistribution
    (tendstoInDistribution_skorokhodD01_stable_of_left_tail hα hc hIndep hLaw hInt hMean
      hLeft hRight) a b u v
  refine h.trans_eq (congrArg atTop.liminf (funext fun n ↦ congrArg P ?_))
  ext ω; simp only [mem_ofPred_eq, flatRightInterpD01_one, ← and_assoc, strip_Ioo_flatRight_iff]

end StripPortmanteau

/-! ### Section 5: Non-Vacuity Witness on Centered Pareto($\alpha$) Innovations -/

section NonVacuityWitness

/-- **Non-vacuity witness on the `[Nontrivial]` product space `ℕ → ℝ`**: for every
$\alpha \in (1, 2)$, i.i.d. coordinate random variables with `centeredParetoMeasure α` law satisfy
all hypotheses of Prokhorov's functional limit theorem and converge in distribution in
`SkorokhodD01` to `strictlyAlphaStablePosD01 α ((stableAttrScale α 1) ^ α)`. -/
theorem exists_tendstoInDistribution_skorokhodD01_stable_centeredPareto {α : ℝ}
    (hα : α ∈ Ioo 1 2) :
    Nontrivial (ℕ → ℝ) ∧
      ∃ (P : Measure (ℕ → ℝ)) (_ : IsProbabilityMeasure P) (X : ℕ → (ℕ → ℝ) → ℝ),
        iIndepFun X P ∧ (∀ k, HasLaw (X k) (centeredParetoMeasure α) P) ∧
          TendstoInDistribution
            (fun (n : ℕ) ω ↦
              flatRightInterpD01 (fun k ↦ (n : ℝ) ^ (-(1 / α)) * ∑ j ∈ Finset.range k, X j ω) n)
            atTop
            (strictlyAlphaStablePosD01 α ((stableAttrScale α 1 : ℝ) ^ α))
            (fun _ ↦ P) (strictlyAlphaStableLaw α ((stableAttrScale α 1 : ℝ) ^ α)) := by
  have _ := isProbabilityMeasure_centeredParetoMeasure hα.1
  let P : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ centeredParetoMeasure α
  let X (k : ℕ) (ω : ℕ → ℝ) : ℝ := ω k
  have hIndep : iIndepFun X P :=
    TauCeti.Probability.iIndepFun_eval_infinitePi fun _ : ℕ ↦ centeredParetoMeasure α
  have hLaw (k : ℕ) : HasLaw (X k) (centeredParetoMeasure α) P :=
    ⟨(measurable_pi_apply k).aemeasurable,
      Measure.infinitePi_map_eval (μ := fun _ : ℕ ↦ centeredParetoMeasure α) k⟩
  refine ⟨inferInstance, P, inferInstance, X, hIndep, hLaw, ?_⟩
  exact tendstoInDistribution_skorokhodD01_stable_of_right_tail hα zero_lt_one hIndep hLaw
    (integrable_id_centeredParetoMeasure hα.1) (integral_id_centeredParetoMeasure hα.1)
    (tendsto_rpow_mul_centeredParetoMeasure_Ici hα.1)
    (tendsto_rpow_mul_centeredParetoMeasure_Iic_neg hα.1)

end NonVacuityWitness

end ProbabilityTheory
