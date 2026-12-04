module

public import PaperLib.Analysis.Pseudodifferential.Toroidal.KernelWeightedLp

import PaperLib.Analysis.Pseudodifferential.Toroidal.SpatialDecay
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Group.MeasurableEquiv
import TauCeti.Analysis.Fourier.Monomial
import TauCeti.MeasureTheory.Integral.NormRpow
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

/-!
# Zero-Dimensional Base Case and Translation-Phase Weighted Sharpness

This module provides two results (under standard Lean axioms) complementing the critical-order
weighted
$L^p_w(\mathbb{T}^n)$ Calderón–Zygmund theory for toroidal pseudodifferential operators:

1. **Zero-dimensional unconditional bound** (`exists_weighted_lp_toroidalQuantize_zero_dim`):
   for $n = 0$, `modulatedToroidalOp 0 a` reduces to pointwise multiplication by `a 0 0` on a
   one-point probability space, yielding an unconditional weighted $L^{p_0}_w(\mathbb{T}^0)$ bound
   under standard Lean axioms.
2. **Non-degenerate translation-phase $A_2(\mathbb{T}^1)$ sharpness**
   (`isMuckenhouptWeight_power_three_quarters`,
   `not_exists_weighted_L2_bound_halfShift_neg_quarter`):
   for $n = 1$, symbol $a(x, \xi) = \langle \xi \rangle^{-1/4} \in S^{-1/4}_{1, 0}$, and
   half-period translation phase $\psi(\xi) = \xi / 2$, the power weight
   $w(x) = \|x\|_{\mathbb{T}^1}^{3/4}$ lies in $A_2(\mathbb{T}^1)$, yet
   `modulatedToroidalOp ψ a` fails to be bounded on $L^2_w(\mathbb{T}^1)$, as shown via Fejér
   trigonometric polynomials.

## Main declarations

* `PaperLib.UnitAddTorus.exists_weighted_lp_toroidalQuantize_zero_dim`: unconditional $n = 0$
  weighted $L^{p_0}_w$ bound.
* `PaperLib.UnitAddTorus.isMuckenhouptWeight_power_three_quarters`:
  $w(x) = \|x\|_{\mathbb{T}^1}^{3/4}$ lies in $A_2(\mathbb{T}^1)$.
* `PaperLib.UnitAddTorus.not_exists_weighted_L2_bound_halfShift_neg_quarter`: failure of weighted
  $L^2_w(\mathbb{T}^1)$ boundedness for the half-period translation phase at order $m = -1/4$.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology UnitAddTorus
open scoped BigOperators ENNReal NNReal Real

namespace PaperLib.UnitAddTorus

/-! ### 1. Unconditional Zero-Dimensional Weighted $L^{p_0}_w$ Bound -/

section ZeroDimBaseCase

/-- **Unconditional zero-dimensional weighted $L^{p_0}_w$ bound**: on `UnitAddTorus (Fin 0)`,
`modulatedToroidalOp 0 a f x = a 0 0 * f 0`, so for every $m, \rho, \delta \in \mathbb{R}$,
$1 < p_0 < \infty$, and $a \in S^m_{\rho,\delta}(\mathbb{T}^0 \times \mathbb{Z}^0)$, there is a
positive constant operator bound independent of $w$ and $\kappa$ (proved in Lean with standard
axioms). -/
theorem exists_weighted_lp_toroidalQuantize_zero_dim {m ρ δ p₀ : ℝ}
    (hp₀ : 1 < p₀) {a : UnitAddTorus (Fin 0) → (Fin 0 → ℤ) → ℂ}
    (ha : IsToroidalSymbol m ρ δ a) :
    ∃ N₀ : ℝ≥0 → ℝ≥0, Monotone N₀ ∧ (∀ κ : ℝ≥0, 0 < N₀ κ) ∧
      ∀ (w : UnitAddTorus (Fin 0) → ℝ≥0∞) (κ : ℝ≥0),
        IsMuckenhouptWeight volume p₀ w →
        muckenhouptConst volume p₀ w ≤ κ →
        ∀ {f : UnitAddTorus (Fin 0) → ℂ},
          f ∈ TauCeti.UnitAddTorus.smoothFunctions (Fin 0) →
          (∫⁻ x : UnitAddTorus (Fin 0),
              ‖modulatedToroidalOp 0 a f x‖ₑ ^ p₀ * w x) ^ (1 / p₀) ≤
            (N₀ κ : ℝ≥0∞) *
              (∫⁻ x : UnitAddTorus (Fin 0), ‖f x‖ₑ ^ p₀ * w x) ^ (1 / p₀) := by
  have hp₀_pos : 0 < p₀ := zero_lt_one.trans hp₀
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := ha.exists_norm_le
  let C0 : ℝ≥0 := ⟨C₀, hC₀_pos.le⟩
  refine ⟨fun _ ↦ C0, fun _ _ _ ↦ le_rfl, fun _ ↦ hC₀_pos, fun w _ _ _ {f} _ ↦ ?_⟩
  have hmfc : mFourierCoeff f (0 : Fin 0 → ℤ) = f 0 := by
    rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume, show (fun t : UnitAddTorus (Fin 0) ↦
      mFourier (-(0 : Fin 0 → ℤ)) t • f t) = fun _ ↦ f 0 from funext fun t ↦ by
        rw [Subsingleton.elim t 0, neg_zero, mFourier_zero, ContinuousMap.one_apply, one_smul],
      integral_const, MeasureTheory.probReal_univ, one_smul]
  have hop_eq : ∀ x : UnitAddTorus (Fin 0), modulatedToroidalOp 0 a f x = a 0 0 * f 0 := fun x ↦ by
    rw [modulatedToroidalOp_apply, tsum_eq_single (0 : Fin 0 → ℤ) (fun ξ hξ ↦
        absurd (Subsingleton.elim ξ 0) hξ),
      Subsingleton.elim x 0, mFourier_zero, ContinuousMap.one_apply, hmfc]; simp
  have hlin_eq : ∀ g : UnitAddTorus (Fin 0) → ℝ≥0∞, (∫⁻ x : UnitAddTorus (Fin 0), g x) = g 0 :=
    fun g ↦ by rw [show g = fun _ ↦ g 0 from funext fun x ↦ congrArg g (Subsingleton.elim x 0),
      lintegral_const, measure_univ, mul_one]
  rw [hlin_eq, hlin_eq, hop_eq 0, eNorm_mul]
  calc ((‖a 0 0‖ₑ * ‖f 0‖ₑ) ^ p₀ * w 0) ^ (1 / p₀)
      = (‖a 0 0‖ₑ ^ p₀ * (‖f 0‖ₑ ^ p₀ * w 0)) ^ (1 / p₀) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ hp₀_pos.le, mul_assoc]
    _ = ‖a 0 0‖ₑ * (‖f 0‖ₑ ^ p₀ * w 0) ^ (1 / p₀) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
            mul_one_div_cancel hp₀_pos.ne', ENNReal.rpow_one]
    _ ≤ (C0 : ℝ≥0∞) * (‖f 0‖ₑ ^ p₀ * w 0) ^ (1 / p₀) := by
          refine mul_le_mul_of_nonneg_right ?_ (zero_le : (0 : ℝ≥0∞) ≤ _)
          have h0 := hC₀ 0 0
          rw [japaneseBracket_def] at h0
          simp only [Pi.zero_apply, Int.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
            zero_pow, Finset.sum_const_zero, add_zero, Real.sqrt_one, Real.one_rpow, mul_one] at h0
          rw [← ofReal_norm, ← ENNReal.ofReal_coe_nnreal]; exact ENNReal.ofReal_le_ofReal h0

end ZeroDimBaseCase

/-! ### 2. One-Dimensional Torus Measure & Ball Helpers -/

section TorusOneDim

private lemma lintegral_unitAddTorus_fin1_eq_Ioc (g : UnitAddTorus (Fin 1) → ℝ≥0∞) (a₀ : ℝ) :
    ∫⁻ x : UnitAddTorus (Fin 1), g x =
      ∫⁻ t : ℝ in Ioc a₀ (a₀ + 1), g (fun _ ↦ (t : UnitAddCircle)) := by
  let e : (Fin 1 → ℝ) ≃ᵐ ℝ := MeasurableEquiv.funUnique (Fin 1) ℝ
  have hset : {x : Fin 1 → ℝ | ∀ i : Fin 1, x i ∈ Ioc a₀ (a₀ + 1)} = e ⁻¹' Ioc a₀ (a₀ + 1) := by
    ext x; simp [e, Unique.forall_iff]
  have hcongr : (∫⁻ (x : Fin 1 → ℝ) in e ⁻¹' Ioc a₀ (a₀ + 1), g (fun i ↦ ↑(x i))) =
      ∫⁻ (x : Fin 1 → ℝ) in e ⁻¹' Ioc a₀ (a₀ + 1), g (fun _ ↦ ↑(e x)) :=
    setLIntegral_congr_fun (measurableSet_Ioc.preimage e.measurable) fun x _ ↦ by
      congr 1; ext i; rw [Subsingleton.elim i 0]; rfl
  have hpre := UnitAddTorus.lintegral_preimage g (fun _ : Fin 1 ↦ a₀)
  rw [show (∫⁻ x : UnitAddTorus (Fin 1), g x) =
      ∫⁻ x : UnitAddTorus (Fin 1), g x ∂(Measure.pi fun _ ↦ AddCircle.haarAddCircle) from by
    congr 1; exact TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle]
  refine hpre.trans ?_
  rw [hset, hcongr]
  exact (volume_preserving_funUnique (Fin 1) ℝ).setLIntegral_comp_preimage_emb
    (MeasurableEquiv.funUnique (Fin 1) ℝ).measurableEmbedding
    (fun t : ℝ ↦ g (fun _ ↦ (t : UnitAddCircle))) (Ioc a₀ (a₀ + 1))

private lemma norm_unitAddTorus_fin1_coe {t : ℝ} (ht : |t| ≤ 1 / 2) :
    ‖(fun _ : Fin 1 ↦ (t : UnitAddCircle) : UnitAddTorus (Fin 1))‖ = |t| := by
  rw [show ‖(fun _ : Fin 1 ↦ (t : UnitAddCircle) : UnitAddTorus (Fin 1))‖ =
    ‖(t : UnitAddCircle)‖ from by rw [Pi.norm_def, Finset.univ_unique, Finset.sup_singleton]; simp]
  exact (AddCircle.norm_coe_eq_abs_iff (p := (1 : ℝ)) one_ne_zero).mpr (by simpa using ht)

private lemma dist_unitAddTorus_fin1_coe {t t₀ : ℝ} (ht : |t - t₀| ≤ 1 / 2) :
    dist (fun _ : Fin 1 ↦ (t : UnitAddCircle) : UnitAddTorus (Fin 1))
      (fun _ : Fin 1 ↦ (t₀ : UnitAddCircle)) = |t - t₀| := by
  rw [dist_eq_norm, show (fun _ : Fin 1 ↦ (t : UnitAddCircle)) -
    (fun _ : Fin 1 ↦ (t₀ : UnitAddCircle)) = fun _ ↦ ((t - t₀ : ℝ) : UnitAddCircle) from by
    ext _; simp]
  exact norm_unitAddTorus_fin1_coe ht

private lemma volume_ball_unitAddTorus_fin1 (x₀ : UnitAddTorus (Fin 1)) {r : ℝ}
    (_hr₀ : 0 < r) (hr₁ : r ≤ 1 / 2) : volume (Metric.ball x₀ r) = ENNReal.ofReal (2 * r) := by
  obtain ⟨t₀, ht₀⟩ := QuotientAddGroup.mk_surjective (x₀ 0)
  have hx₀ : x₀ = fun _ : Fin 1 ↦ (t₀ : UnitAddCircle) := by ext i; rw [Subsingleton.elim i 0, ht₀]
  rw [← one_mul (volume (Metric.ball x₀ r)), ← lintegral_indicator_const measurableSet_ball,
    lintegral_unitAddTorus_fin1_eq_Ioc _ (t₀ - 1 / 2), show t₀ - 1 / 2 + 1 = t₀ + 1 / 2 by ring]
  have hcongr : ∫⁻ t : ℝ in Ioc (t₀ - 1 / 2) (t₀ + 1 / 2),
      (Metric.ball x₀ r).indicator (fun _ ↦ (1 : ℝ≥0∞)) (fun _ ↦ (t : UnitAddCircle)) =
      ∫⁻ t : ℝ in Ioc (t₀ - 1 / 2) (t₀ + 1 / 2),
        (Ioo (t₀ - r) (t₀ + r)).indicator (fun _ ↦ (1 : ℝ≥0∞)) t := by
    refine setLIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
    have habs : |t - t₀| ≤ 1 / 2 := abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hmem : (fun _ : Fin 1 ↦ (t : UnitAddCircle)) ∈ Metric.ball x₀ r ↔
        t ∈ Ioo (t₀ - r) (t₀ + r) := by
      rw [Metric.mem_ball, hx₀, dist_unitAddTorus_fin1_coe habs, abs_lt, mem_Ioo]
      constructor <;> intro h <;> exact ⟨by linarith [h.1, h.2], by linarith [h.1, h.2]⟩
    by_cases h : t ∈ Ioo (t₀ - r) (t₀ + r)
    · rw [indicator_of_mem (hmem.2 h), indicator_of_mem h]
    · rw [indicator_of_notMem (mt hmem.1 h), indicator_of_notMem h]
  have hsub : Ioo (t₀ - r) (t₀ + r) ⊆ Ioc (t₀ - 1 / 2) (t₀ + 1 / 2) := fun t ht ↦
    ⟨by linarith [ht.1, hr₁], by linarith [ht.2, hr₁]⟩
  rw [hcongr, ← lintegral_indicator measurableSet_Ioc, Set.indicator_indicator,
    inter_eq_right.2 hsub, lintegral_indicator_const measurableSet_Ioo, one_mul, Real.volume_Ioo]
  congr 1; ring

private lemma volume_ball_unitAddTorus_fin1_ge_of_le (x₀ : UnitAddTorus (Fin 1)) {r : ℝ}
    (hr : 1 / 8 ≤ r) : (1 / 4 : ℝ≥0∞) ≤ volume (Metric.ball x₀ r) := by
  have hvol := volume_ball_unitAddTorus_fin1 x₀ (r := (1 / 8 : ℝ)) (by norm_num) (by norm_num)
  have h14 : (1 / 4 : ℝ≥0∞) = ENNReal.ofReal (2 * (1 / 8)) := by
    rw [show (2 : ℝ) * (1 / 8) = 4⁻¹ by norm_num, ENNReal.ofReal_inv_of_pos (by norm_num),
      ENNReal.ofReal_ofNat, one_div]
  rw [h14, ← hvol]; exact measure_mono (Metric.ball_subset_ball hr)

end TorusOneDim

/-! ### 3. Muckenhoupt $A_2(\mathbb{T}^1)$ Membership of `‖x‖ ^ (3 / 4)` -/

section PowerWeightA2

private def powerWeightThreeQuarters (x : UnitAddTorus (Fin 1)) : ℝ≥0∞ :=
  ENNReal.ofReal (‖x‖ ^ (3 / 4 : ℝ))

private lemma powerWeightThreeQuarters_dual_eq (x : UnitAddTorus (Fin 1)) :
    powerWeightThreeQuarters x ^ (-1 : ℝ) = ‖x‖ₑ ^ (-3 / 4 : ℝ) := by
  rw [powerWeightThreeQuarters, ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg x) (by norm_num),
    ofReal_norm, ← ENNReal.rpow_mul]
  congr 1; norm_num

private lemma setLIntegral_closedBall_real_dual_le {R : ℝ} (hR₀ : 0 < R) :
    ∫⁻ t : ℝ in Metric.closedBall (0 : ℝ) R, ‖t‖ₑ ^ (-3 / 4 : ℝ) ≤
      ENNReal.ofReal (8 * R ^ (1 / 4 : ℝ)) := by
  have htau := TauCeti.setLIntegral_closedBall_enorm_sub_rpow (E := ℝ) (mu := volume)
    (s := (-3 / 4 : ℝ)) (by norm_num) hR₀.le (0 : ℝ)
  have hvr : (volume : Measure ℝ).real (Metric.ball (0 : ℝ) 1) = 2 := by
    rw [Real.volume_real_ball (by norm_num)]; norm_num
  simp only [zero_sub, eNorm_neg, Module.finrank_self, Nat.cast_one, hvr] at htau
  rw [htau]; refine ENNReal.ofReal_le_ofReal ?_
  rw [show (1 : ℝ) + (-3 / 4 : ℝ) = 1 / 4 by norm_num]; ring_nf; exact le_rfl

private lemma setLIntegral_ball_zero_dual_le {R : ℝ} (hR₀ : 0 < R) :
    ∫⁻ y in Metric.ball (0 : UnitAddTorus (Fin 1)) R,
      powerWeightThreeQuarters y ^ (-1 : ℝ) ≤ ENNReal.ofReal (8 * R ^ (1 / 4 : ℝ)) := by
  have hcongr : (∫⁻ y in Metric.ball (0 : UnitAddTorus (Fin 1)) R,
      powerWeightThreeQuarters y ^ (-1 : ℝ)) = ∫⁻ y : UnitAddTorus (Fin 1),
        (Metric.ball (0 : UnitAddTorus (Fin 1)) R).indicator (fun z ↦ ‖z‖ₑ ^ (-3 / 4 : ℝ)) y := by
    rw [← lintegral_indicator measurableSet_ball]
    exact lintegral_congr fun y ↦ by
      by_cases hy : y ∈ Metric.ball (0 : UnitAddTorus (Fin 1)) R
      · rw [indicator_of_mem hy, indicator_of_mem hy, powerWeightThreeQuarters_dual_eq]
      · simp [hy]
  rw [hcongr, lintegral_unitAddTorus_fin1_eq_Ioc _ (-1 / 2), show (-1 / 2 : ℝ) + 1 = 1 / 2 by ring]
  refine ((setLIntegral_mono_ae' measurableSet_Ioc (.of_forall fun t ht ↦ ?_)).trans
    (setLIntegral_le_lintegral _ _)).trans (by
      rw [lintegral_indicator measurableSet_closedBall]
      exact setLIntegral_closedBall_real_dual_le hR₀)
  have habs : |t| ≤ 1 / 2 := abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hdist : dist (fun _ : Fin 1 ↦ (t : UnitAddCircle)) (0 : UnitAddTorus (Fin 1)) = |t| := by
    rw [dist_zero_right, norm_unitAddTorus_fin1_coe habs]
  by_cases hm : |t| < R
  · rw [indicator_of_mem (by simpa [Metric.mem_ball, hdist] using hm), indicator_of_mem (by
      simpa [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] using hm.le),
      ← ofReal_norm, ← ofReal_norm, norm_unitAddTorus_fin1_coe habs, Real.norm_eq_abs]
  · rw [indicator_of_notMem (by simpa [Metric.mem_ball, hdist] using hm)]
    exact (zero_le : (0 : ℝ≥0∞) ≤ _)

private lemma lintegral_dual_univ_le :
    ∫⁻ y : UnitAddTorus (Fin 1), powerWeightThreeQuarters y ^ (-1 : ℝ) ≤ ENNReal.ofReal 8 := by
  rw [show (fun y ↦ powerWeightThreeQuarters y ^ (-1 : ℝ)) =
      fun y ↦ ‖y‖ₑ ^ (-3 / 4 : ℝ) from funext powerWeightThreeQuarters_dual_eq,
    lintegral_unitAddTorus_fin1_eq_Ioc _ (-1 / 2), show (-1 / 2 : ℝ) + 1 = 1 / 2 by ring,
    show (∫⁻ t : ℝ in Ioc (-1 / 2) (1 / 2),
        ‖(fun _ : Fin 1 ↦ (t : UnitAddCircle) : UnitAddTorus (Fin 1))‖ₑ ^ (-3 / 4 : ℝ)) =
      ∫⁻ t : ℝ in Ioc (-1 / 2) (1 / 2), ‖t‖ₑ ^ (-3 / 4 : ℝ) from
      setLIntegral_congr_fun measurableSet_Ioc fun t ht ↦ by
        have habs : |t| ≤ 1 / 2 := abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
        rw [← ofReal_norm, ← ofReal_norm, norm_unitAddTorus_fin1_coe habs, Real.norm_eq_abs]]
  have hsub : Ioc (-1 / 2 : ℝ) (1 / 2) ⊆ Metric.closedBall (0 : ℝ) (1 / 2) := fun t ht ↦ by
    simpa [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] using
      abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
  exact (lintegral_mono_set hsub).trans ((setLIntegral_closedBall_real_dual_le (by norm_num)).trans
    (ENNReal.ofReal_le_ofReal (by
      linarith [Real.rpow_le_one (by norm_num) (by norm_num : (1 / 2 : ℝ) ≤ 1)
        (by norm_num : (0 : ℝ) ≤ 1 / 4)])))

/-- **Muckenhoupt $A_2(\mathbb{T}^1)$ membership of $\|x\|^{3/4}$**: the power weight
`w x = ENNReal.ofReal (‖x‖ ^ (3 / 4 : ℝ))` on `UnitAddTorus (Fin 1)` satisfies
`IsMuckenhouptWeight volume 2 w`. -/
theorem isMuckenhouptWeight_power_three_quarters :
    IsMuckenhouptWeight (volume : Measure (UnitAddTorus (Fin 1))) 2
      (fun x ↦ ENNReal.ofReal (‖x‖ ^ (3 / 4 : ℝ))) := by
  change IsMuckenhouptWeight volume 2 powerWeightThreeQuarters
  have hm : AEMeasurable powerWeightThreeQuarters (volume : Measure (UnitAddTorus (Fin 1))) :=
    (ENNReal.continuous_ofReal.comp (continuous_norm.rpow_const
      (fun _ ↦ Or.inr (by norm_num)))).measurable.aemeasurable
  have hae : ∀ᵐ x : UnitAddTorus (Fin 1),
      0 < powerWeightThreeQuarters x ∧ powerWeightThreeQuarters x < ∞ := by
    have hsingleton : (volume : Measure (UnitAddTorus (Fin 1))) {0} = 0 := by
      by_contra hne
      have hlt_top : volume ({0} : Set (UnitAddTorus (Fin 1))) < ∞ :=
        (measure_mono (Set.subset_univ _)).trans_lt (by rw [measure_univ]; exact ENNReal.one_lt_top)
      set c := (volume ({0} : Set (UnitAddTorus (Fin 1)))).toReal
      have hc_pos : 0 < c := ENNReal.toReal_pos hne hlt_top.ne
      have hsub : ({0} : Set (UnitAddTorus (Fin 1))) ⊆ Metric.ball 0 (min (c / 4) (1 / 2)) := by
        intro x hx; rw [Set.mem_singleton_iff] at hx; rw [hx]
        exact Metric.mem_ball_self (by positivity : 0 < min (c / 4) (1 / 2))
      have hle_c := (measure_mono hsub).trans_eq
        (volume_ball_unitAddTorus_fin1 0 (by positivity) (min_le_right _ _))
      rw [← ENNReal.ofReal_toReal hlt_top.ne, ENNReal.ofReal_le_ofReal_iff (by positivity)] at hle_c
      linarith [min_le_left (c / 4) (1 / 2)]
    filter_upwards [compl_mem_ae_iff.2 hsingleton] with x hx
    exact ⟨ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos (norm_pos_iff.2 hx) _), ENNReal.ofReal_lt_top⟩
  have hmc : muckenhouptConst (volume : Measure (UnitAddTorus (Fin 1))) 2
      powerWeightThreeQuarters ≤ 128 := by
    rw [muckenhouptConst_le_iff]; intro x₀ r hr
    rw [show (2 : ℝ) - 1 = 1 by norm_num, ENNReal.rpow_one,
      show -(1 / (1 : ℝ)) = (-1 : ℝ) by norm_num]
    by_cases hr_big : 1 / 8 ≤ r
    · have hvol := volume_ball_unitAddTorus_fin1_ge_of_le x₀ hr_big
      have hw_int : ∫⁻ y in Metric.ball x₀ r, powerWeightThreeQuarters y ≤ 1 :=
        (setLIntegral_mono' measurableSet_ball fun y _ ↦ ENNReal.ofReal_le_ofReal
          (Real.rpow_le_one (norm_nonneg _) ((norm_unitAddTorus_le_half y).trans (by norm_num))
            (by norm_num))).trans (by
          rw [setLIntegral_const, ENNReal.ofReal_one, one_mul]
          exact (measure_mono (Set.subset_univ _)).trans_eq measure_univ)
      have hdual_int := (setLIntegral_le_lintegral (Metric.ball x₀ r)
        fun y ↦ powerWeightThreeQuarters y ^ (-1 : ℝ)).trans lintegral_dual_univ_le
      have h14 : (1 / 4 : ℝ≥0∞) = ENNReal.ofReal (1 / 4) := by
        rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
      have havg1 : (∫⁻ y in Metric.ball x₀ r, powerWeightThreeQuarters y) /
          volume (Metric.ball x₀ r) ≤ ENNReal.ofReal 4 := (ENNReal.div_le_div hw_int hvol).trans (by
        rw [h14, ← ENNReal.ofReal_one, ← ENNReal.ofReal_div_of_pos (by norm_num)]
        exact ENNReal.ofReal_le_ofReal (by norm_num))
      have havg2 : (∫⁻ y in Metric.ball x₀ r,
          powerWeightThreeQuarters y ^ (-1 : ℝ)) / volume (Metric.ball x₀ r) ≤
          ENNReal.ofReal 32 := (ENNReal.div_le_div hdual_int hvol).trans (by
        rw [h14, ← ENNReal.ofReal_div_of_pos (by norm_num)]
        exact ENNReal.ofReal_le_ofReal (by norm_num))
      rw [setLAverage_eq, setLAverage_eq]
      refine (mul_le_mul' havg1 havg2).trans ?_
      rw [← ENNReal.ofReal_mul (by norm_num),
        show (128 : ℝ≥0∞) = ENNReal.ofReal 128 from (ENNReal.ofReal_ofNat 128).symm]
      exact ENNReal.ofReal_le_ofReal (by norm_num)
    · push Not at hr_big
      have hvol := volume_ball_unitAddTorus_fin1 x₀ hr (hr_big.le.trans (by norm_num))
      have hvol_pos : (0 : ℝ) < 2 * r := by positivity
      by_cases hx_small : ‖x₀‖ ≤ 3 * r
      · have hsub : Metric.ball x₀ r ⊆ Metric.ball (0 : UnitAddTorus (Fin 1)) (4 * r) :=
          fun y hy ↦ by
            have := norm_add_le (y - x₀) x₀; rw [sub_add_cancel] at this
            have hyx : ‖y - x₀‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hy
            rw [Metric.mem_ball, dist_zero_right]; linarith
        have hw_int : ∫⁻ y in Metric.ball x₀ r, powerWeightThreeQuarters y ≤
            ENNReal.ofReal (8 * r * (4 * r) ^ (3 / 4 : ℝ)) := by
          refine ((lintegral_mono_set hsub).trans (setLIntegral_mono' measurableSet_ball
            (g := fun _ ↦ ENNReal.ofReal ((4 * r) ^ (3 / 4 : ℝ))) fun y hy ↦
              ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (norm_nonneg _)
                (by rw [Metric.mem_ball, dist_zero_right] at hy; exact hy.le)
                (by norm_num)))).trans_eq ?_
          rw [setLIntegral_const, volume_ball_unitAddTorus_fin1 0 (by positivity) (by linarith),
            ← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
        have hdual_int := (lintegral_mono_set hsub).trans
          (setLIntegral_ball_zero_dual_le (by positivity : 0 < 4 * r))
        rw [setLAverage_eq, setLAverage_eq, hvol]
        have havg1 : (∫⁻ y in Metric.ball x₀ r, powerWeightThreeQuarters y) /
            ENNReal.ofReal (2 * r) ≤ ENNReal.ofReal (4 * (4 * r) ^ (3 / 4 : ℝ)) :=
          (ENNReal.div_le_div_right hw_int _).trans_eq (by
            rw [← ENNReal.ofReal_div_of_pos hvol_pos]; congr 1; field_simp [hr.ne']; ring)
        have havg2 : (∫⁻ y in Metric.ball x₀ r,
            powerWeightThreeQuarters y ^ (-1 : ℝ)) / ENNReal.ofReal (2 * r) ≤
            ENNReal.ofReal (4 * (4 * r) ^ (1 / 4 : ℝ) / r) :=
          (ENNReal.div_le_div_right hdual_int _).trans_eq (by
            rw [← ENNReal.ofReal_div_of_pos hvol_pos]; congr 1; field_simp [hr.ne']; ring)
        refine (mul_le_mul' havg1 havg2).trans ?_
        rw [← ENNReal.ofReal_mul (by positivity)]
        have hpow : (4 * r) ^ (3 / 4 : ℝ) * (4 * r) ^ (1 / 4 : ℝ) = 4 * r := by
          rw [← Real.rpow_add (by positivity)]; norm_num
        rw [show (4 * (4 * r) ^ (3 / 4 : ℝ)) * (4 * (4 * r) ^ (1 / 4 : ℝ) / r) = 64 from by
          calc _ = 16 * ((4 * r) ^ (3 / 4 : ℝ) * (4 * r) ^ (1 / 4 : ℝ)) / r := by ring
            _ = 16 * (4 * r) / r := by rw [hpow]
            _ = 64 := by field_simp [hr.ne']; norm_num,
          show (128 : ℝ≥0∞) = ENNReal.ofReal 128 from (ENNReal.ofReal_ofNat 128).symm]
        exact ENNReal.ofReal_le_ofReal (by norm_num)
      · push Not at hx_small
        have hx_pos : 0 < ‖x₀‖ := by linarith
        have havg_bound : ∀ {g : UnitAddTorus (Fin 1) → ℝ≥0∞} {c : ℝ},
            (∀ y ∈ Metric.ball x₀ r, g y ≤ ENNReal.ofReal c) →
            ⨍⁻ y in Metric.ball x₀ r, g y ≤ ENNReal.ofReal c := fun {g c} hpt ↦ by
          rw [setLAverage_eq]
          refine (ENNReal.div_le_div_right
            (setLIntegral_mono' measurableSet_ball hpt) _).trans_eq ?_
          rw [setLIntegral_const, ENNReal.mul_div_cancel_right
            (hvol ▸ (ENNReal.ofReal_pos.2 hvol_pos).ne') (hvol ▸ ENNReal.ofReal_ne_top)]
        have havg1 := havg_bound (g := powerWeightThreeQuarters) (c := (4 / 3 * ‖x₀‖) ^ (3 / 4 : ℝ))
          fun y hy ↦ by
            have hyx : ‖y - x₀‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hy
            have := norm_add_le (y - x₀) x₀; rw [sub_add_cancel] at this
            exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (norm_nonneg _)
              (by linarith) (by norm_num))
        have havg2 := havg_bound (g := fun y ↦ powerWeightThreeQuarters y ^ (-1 : ℝ))
          (c := (2 / 3 * ‖x₀‖) ^ (-3 / 4 : ℝ)) fun y hy ↦ by
            have hyx : ‖x₀ - y‖ < r := by
              rw [norm_sub_rev]; simpa [Metric.mem_ball, dist_eq_norm] using hy
            have := norm_add_le (x₀ - y) y; rw [sub_add_cancel] at this
            have h23 : 2 / 3 * ‖x₀‖ ≤ ‖y‖ := by linarith
            have hy_pos : 0 < ‖y‖ := lt_of_lt_of_le (by positivity) h23
            rw [powerWeightThreeQuarters_dual_eq, ← ofReal_norm,
              ENNReal.ofReal_rpow_of_pos hy_pos]
            exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos (by positivity) h23
              (by norm_num))
        refine (mul_le_mul' havg1 havg2).trans ?_
        rw [← ENNReal.ofReal_mul (by positivity),
          show (128 : ℝ≥0∞) = ENNReal.ofReal 128 from (ENNReal.ofReal_ofNat 128).symm]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [Real.mul_rpow (by norm_num) hx_pos.le, Real.mul_rpow (by norm_num) hx_pos.le]
        have hx_cancel : ‖x₀‖ ^ (3 / 4 : ℝ) * ‖x₀‖ ^ (-3 / 4 : ℝ) = 1 := by
          rw [← Real.rpow_add hx_pos, show (3 / 4 : ℝ) + -3 / 4 = 0 by norm_num, Real.rpow_zero]
        have hconst : (4 / 3 : ℝ) ^ (3 / 4 : ℝ) * (2 / 3 : ℝ) ^ (-3 / 4 : ℝ) =
            (2 : ℝ) ^ (3 / 4 : ℝ) := by
          rw [show (-3 / 4 : ℝ) = -(3 / 4 : ℝ) by norm_num, Real.rpow_neg (by norm_num),
            ← div_eq_mul_inv, ← Real.div_rpow (by norm_num) (by norm_num)]
          congr 1; norm_num
        calc _ = ((4 / 3 : ℝ) ^ (3 / 4 : ℝ) * (2 / 3 : ℝ) ^ (-3 / 4 : ℝ)) *
                (‖x₀‖ ^ (3 / 4 : ℝ) * ‖x₀‖ ^ (-3 / 4 : ℝ)) := by ring
          _ = (2 : ℝ) ^ (3 / 4 : ℝ) := by rw [hconst, hx_cancel, mul_one]
          _ ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          _ = 2 := Real.rpow_one 2
          _ ≤ 128 := by norm_num
  exact ⟨hm, hae, hmc.trans_lt (by norm_num)⟩

end PowerWeightA2

/-! ### 4. Translation-Phase $A_2(\mathbb{T}^1)$ Sharpness Counterexample via Fejér Polynomials -/

section TranslationPhaseCounterexample

private def fejerPoly (N : ℕ) (x : UnitAddTorus (Fin 1)) : ℂ :=
  ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
    ((1 - |(k : ℝ)| / ((N : ℝ) + 1) : ℝ) : ℂ) • mFourier (fun _ ↦ k) x

private lemma fejerPoly_mem_smoothFunctions (N : ℕ) :
    fejerPoly N ∈ TauCeti.UnitAddTorus.smoothFunctions (Fin 1) := by
  rw [show fejerPoly N = ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
      ((1 - |(k : ℝ)| / ((N : ℝ) + 1) : ℝ) : ℂ) •
        (mFourier (fun _ ↦ k) : UnitAddTorus (Fin 1) → ℂ) from by funext x; simp [fejerPoly]]
  exact Submodule.sum_mem _ fun k _ ↦
    Submodule.smul_mem _ _ (TauCeti.UnitAddTorus.mFourier_mem_smoothFunctions _)

private lemma mFourierCoeff_fejerPoly (N : ℕ) (ξ : Fin 1 → ℤ) :
    mFourierCoeff (fejerPoly N) ξ =
      if |ξ 0| ≤ (N : ℤ) then ((1 - |(ξ 0 : ℝ)| / ((N : ℝ) + 1) : ℝ) : ℂ) else 0 := by
  rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
  have hsm : ∀ k : ℤ, Integrable (fun x : UnitAddTorus (Fin 1) ↦ mFourier (-ξ) x •
      (((1 - |(k : ℝ)| / ((N : ℝ) + 1) : ℝ) : ℂ) • mFourier (fun _ ↦ k) x)) volume := fun k ↦
    (TauCeti.UnitAddTorus.integrable_of_mem_smoothFunctions (Submodule.smul_mem _ _
      (TauCeti.UnitAddTorus.mFourier_mem_smoothFunctions ((fun _ ↦ k) - ξ)))).congr
      (.of_forall fun x ↦ by
        simp only [Pi.smul_apply, smul_eq_mul]
        rw [show (fun _ : Fin 1 ↦ k) - ξ = -ξ + (fun _ ↦ k) from sub_eq_neg_add _ _, mFourier_add]
        ring)
  simp_rw [fejerPoly, Finset.smul_sum]; rw [integral_finsetSum _ fun k _ ↦ hsm k]
  have heval : ∀ k : ℤ, (∫ x : UnitAddTorus (Fin 1), mFourier (-ξ) x •
      (((1 - |(k : ℝ)| / ((N : ℝ) + 1) : ℝ) : ℂ) • mFourier (fun _ ↦ k) x)) =
      if (fun _ : Fin 1 ↦ k) = ξ then ((1 - |(k : ℝ)| / ((N : ℝ) + 1) : ℝ) : ℂ) else 0 :=
    fun k ↦ by
      have hint := TauCeti.UnitAddTorus.mFourierCoeff_mFourier (d := Fin 1) (fun _ ↦ k) ξ
      rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume] at hint
      rw [show (∫ x : UnitAddTorus (Fin 1), mFourier (-ξ) x •
          (((1 - |(k : ℝ)| / ((N : ℝ) + 1) : ℝ) : ℂ) • mFourier (fun _ ↦ k) x)) =
          ((1 - |(k : ℝ)| / ((N : ℝ) + 1) : ℝ) : ℂ) •
            ∫ x : UnitAddTorus (Fin 1), mFourier (-ξ) x • mFourier (fun _ ↦ k) x from by
        rw [← integral_smul]
        exact integral_congr_ae (.of_forall fun x ↦ by simp [smul_eq_mul]; ring), hint]
      simp [smul_eq_mul, Pi.single_apply, eq_comm]
  simp_rw [heval]
  by_cases hle : |ξ 0| ≤ (N : ℤ)
  · simp only [hle, ↓reduceIte]; rw [Finset.sum_eq_single (ξ 0)]
    · simp [show (fun _ : Fin 1 ↦ ξ 0) = ξ from by ext i; rw [Subsingleton.elim i 0]]
    · intro k _ hk; simp [show (fun _ : Fin 1 ↦ k) ≠ ξ from fun h ↦ hk (congrFun h 0)]
    · intro hnot; exact absurd (Finset.mem_Icc.2 (abs_le.1 hle)) hnot
  · simp only [hle, ↓reduceIte]; exact Finset.sum_eq_zero fun k hk ↦ by
      simp [show (fun _ : Fin 1 ↦ k) ≠ ξ from fun heq ↦ hle (by
        rw [← congrFun heq 0]; exact abs_le.2 (Finset.mem_Icc.1 hk))]

private lemma card_pair_sub_eq (N : ℕ) (k : ℤ) (hk : k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ)) :
    ((Finset.range (N + 1) ×ˢ Finset.range (N + 1)).filter
      fun p : ℕ × ℕ ↦ (p.1 : ℤ) - (p.2 : ℤ) = k).card = N + 1 - k.natAbs := by
  have hk_abs : k.natAbs ≤ N := Int.ofNat_le.1 (by
    rw [Int.natCast_natAbs]; exact abs_le.2 (Finset.mem_Icc.1 hk))
  conv_rhs => rw [← Finset.card_range (N + 1 - k.natAbs)]
  refine Finset.card_bij (fun (p : ℕ × ℕ) _ ↦ min p.1 p.2)
    (fun p hp ↦ by
      rcases Finset.mem_filter.1 hp with ⟨hp', hsub⟩
      rcases Finset.mem_product.1 hp' with ⟨h1, h2⟩
      rw [Finset.mem_range] at h1 h2 ⊢; omega)
    (fun p₁ hp₁ p₂ hp₂ h ↦ by
      have h1 := (Finset.mem_filter.1 hp₁).2
      have h2 := (Finset.mem_filter.1 hp₂).2
      rcases le_total p₁.1 p₁.2 with ha | ha <;> rcases le_total p₂.1 p₂.2 with hb | hb <;>
        simp only [Nat.min_eq_left, Nat.min_eq_right, ha, hb] at h <;> ext <;> omega)
    (fun i hi ↦ ?_)
  rw [Finset.mem_range] at hi; by_cases hk0 : 0 ≤ k
  · have hka : (k.natAbs : ℤ) = k := Int.natAbs_of_nonneg hk0
    exact ⟨(i + k.natAbs, i), Finset.mem_filter.2 ⟨Finset.mem_product.2
      ⟨Finset.mem_range.2 (by omega), Finset.mem_range.2 (by omega)⟩, by omega⟩,
      Nat.min_eq_right (Nat.le_add_right i k.natAbs)⟩
  · have hka : (k.natAbs : ℤ) = -k := Int.ofNat_natAbs_of_nonpos (le_of_not_ge hk0)
    exact ⟨(i, i + k.natAbs), Finset.mem_filter.2 ⟨Finset.mem_product.2
      ⟨Finset.mem_range.2 (by omega), Finset.mem_range.2 (by omega)⟩, by omega⟩,
      Nat.min_eq_left (Nat.le_add_right i k.natAbs)⟩

private lemma fejerPoly_mul_succ_norm (N : ℕ) (x : UnitAddTorus (Fin 1)) :
    ((N : ℝ) + 1) * ‖fejerPoly N x‖ =
      ‖∑ j ∈ Finset.range (N + 1), (mFourier (fun _ ↦ (1 : ℤ)) x) ^ j‖ ^ 2 := by
  let z : ℂ := mFourier (fun _ ↦ (1 : ℤ)) x
  have hz_ne : z ≠ 0 := fun h0 ↦ by
    have h1 := UnitAddTorus.norm_mFourier_apply (fun _ : Fin 1 ↦ (1 : ℤ)) x
    change ‖z‖ = 1 at h1; rw [h0, norm_zero] at h1; norm_num at h1
  have hz_star : star z = mFourier (fun _ ↦ (-1 : ℤ)) x := by
    change starRingEnd ℂ (mFourier (fun _ ↦ (1 : ℤ)) x) = mFourier (-(fun _ ↦ (1 : ℤ))) x
    rw [← mFourier_neg]
  have hz_inv : z⁻¹ = mFourier (fun _ ↦ (-1 : ℤ)) x := inv_eq_of_mul_eq_one_right (by
    dsimp [z]; rw [← mFourier_add, show (fun _ : Fin 1 ↦ (1 : ℤ)) + (fun _ ↦ -1) = 0 from by
      ext _; simp, mFourier_zero]; rfl)
  have hz_pow : ∀ (k : ℤ), z ^ k = mFourier (fun _ ↦ k) x := fun k ↦ by
    induction k using Int.induction_on with
    | zero => change (1 : ℂ) = mFourier 0 x; rw [mFourier_zero]; rfl
    | succ n ih => rw [zpow_add_one₀ hz_ne, ih]; dsimp [z]; rw [← mFourier_add]; rfl
    | pred n ih =>
      rw [zpow_sub_one₀ hz_ne, ih, hz_inv, ← mFourier_add]
      exact congrArg (fun f ↦ mFourier f x) (funext fun _ ↦ (sub_eq_add_neg _ _).symm)
  have hnorm_sq : ((‖∑ j ∈ Finset.range (N + 1), z ^ j‖ ^ 2 : ℝ) : ℂ) =
      ∑ p ∈ Finset.range (N + 1) ×ˢ Finset.range (N + 1),
        mFourier (fun _ ↦ (p.1 : ℤ) - (p.2 : ℤ)) x := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sum, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_product (f := fun p : ℕ × ℕ ↦ mFourier (fun _ ↦ (p.1 : ℤ) - (p.2 : ℤ)) x)]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    rw [map_pow, show (starRingEnd ℂ) z = star z from rfl, hz_star, ← hz_inv,
      ← zpow_natCast z j, ← zpow_natCast z⁻¹ l, inv_zpow, ← zpow_neg,
      ← zpow_add₀ hz_ne, hz_pow ((j : ℤ) + -(l : ℤ)), sub_eq_add_neg]
  have hmaps : ∀ p ∈ Finset.range (N + 1) ×ˢ Finset.range (N + 1),
      (p.1 : ℤ) - (p.2 : ℤ) ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) := fun p hp ↦ by
    simp only [Finset.mem_product, Finset.mem_range, Finset.mem_Icc] at hp ⊢; omega
  have hfib : (∑ p ∈ Finset.range (N + 1) ×ˢ Finset.range (N + 1),
      mFourier (fun _ ↦ (p.1 : ℤ) - (p.2 : ℤ)) x) =
      ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        (((N + 1 - k.natAbs : ℕ) : ℝ) : ℂ) * mFourier (fun _ ↦ k) x := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]; refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.sum_congr rfl (fun p hp ↦ by rw [(Finset.mem_filter.1 hp).2]),
      Finset.sum_const, card_pair_sub_eq N k hk, nsmul_eq_mul]; norm_cast
  have heq_c : ((((N : ℝ) + 1 : ℝ) : ℂ) * fejerPoly N x) =
      ((‖∑ j ∈ Finset.range (N + 1), z ^ j‖ ^ 2 : ℝ) : ℂ) := by
    rw [hnorm_sq, hfib, fejerPoly, Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_abs : k.natAbs ≤ N := Int.ofNat_le.1 (by
      rw [Int.natCast_natAbs]; exact abs_le.2 (Finset.mem_Icc.1 hk))
    have hnat : ((N + 1 - k.natAbs : ℕ) : ℝ) = (N : ℝ) + 1 - |(k : ℝ)| := by
      have habs_int : ((k.natAbs : ℤ) : ℝ) = |(k : ℝ)| := by exact_mod_cast Int.natCast_natAbs k
      rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one, ← habs_int, Int.cast_natCast]
    rw [smul_eq_mul, ← mul_assoc, ← Complex.ofReal_mul]
    congr 2; rw [hnat]; field_simp [show (N : ℝ) + 1 ≠ 0 by positivity]
  have hN1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have heq := congrArg norm heq_c
  rwa [norm_mul, Complex.norm_real, Real.norm_of_nonneg hN1.le, Complex.norm_real,
    Real.norm_of_nonneg (sq_nonneg _)] at heq

private lemma norm_fejerPoly_le (N : ℕ) (x : UnitAddTorus (Fin 1)) :
    ‖fejerPoly N x‖ ≤ (N : ℝ) + 1 := by
  have hN1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hsum : ‖∑ j ∈ Finset.range (N + 1), (mFourier (fun _ ↦ (1 : ℤ)) x) ^ j‖ ≤ (N : ℝ) + 1 :=
    (norm_sum_le _ _).trans_eq (by
      rw [Finset.sum_congr rfl fun j _ ↦ by
        rw [norm_pow, UnitAddTorus.norm_mFourier_apply, one_pow]]
      simp)
  exact le_of_mul_le_mul_left
    (by rw [fejerPoly_mul_succ_norm, ← sq]; exact pow_le_pow_left₀ (norm_nonneg _) hsum 2) hN1

private lemma mFourier_fin1_coe (k : ℤ) (t : ℝ) :
    mFourier (fun _ : Fin 1 ↦ k) (fun _ ↦ (t : UnitAddCircle)) =
      Complex.exp (2 * Real.pi * Complex.I * (k : ℝ) * t) := by
  have hm : mFourier (fun _ : Fin 1 ↦ k) (fun _ ↦ (t : UnitAddCircle)) =
      fourier k (t : UnitAddCircle) := by simp [mFourier]
  rw [hm, fourier_coe_apply, Complex.ofReal_intCast]; simp

private lemma norm_mFourier_one_sub_one_ge {t : ℝ} (ht : |t| ≤ 1 / 2) :
    4 * |t| ≤ ‖mFourier (fun _ : Fin 1 ↦ (1 : ℤ)) (fun _ ↦ (t : UnitAddCircle)) - 1‖ := by
  rw [mFourier_fin1_coe 1 t]; simp only [Int.cast_one, Complex.ofReal_one, mul_one]
  have hfac : Complex.exp (2 * Real.pi * Complex.I * t) - 1 =
      Complex.exp (Real.pi * Complex.I * t) * (2 * Complex.I * Real.sin (Real.pi * t)) := by
    have hsin : (2 * Complex.I * (Real.sin (Real.pi * t) : ℂ)) =
        Complex.exp (Real.pi * Complex.I * t) - Complex.exp (-(Real.pi * Complex.I * t)) := by
      rw [Complex.ofReal_sin, Complex.sin, Complex.ofReal_mul]
      have h1 : Complex.exp (-((Real.pi : ℂ) * t) * Complex.I) =
          Complex.exp (-(Real.pi * Complex.I * t)) := by congr 2; ring
      have h2 : Complex.exp ((Real.pi : ℂ) * t * Complex.I) =
          Complex.exp (Real.pi * Complex.I * t) := by congr 1; ring
      rw [h1, h2]
      calc 2 * Complex.I * ((Complex.exp (-(Real.pi * Complex.I * t)) -
            Complex.exp (Real.pi * Complex.I * t)) * Complex.I / 2)
          = (Complex.exp (-(Real.pi * Complex.I * t)) -
              Complex.exp (Real.pi * Complex.I * t)) * Complex.I ^ 2 := by ring
        _ = Complex.exp (Real.pi * Complex.I * t) - Complex.exp (-(Real.pi * Complex.I * t)) := by
            rw [Complex.I_sq]; ring
    rw [hsin, mul_sub, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    · congr 1; ring
    · rw [show Real.pi * Complex.I * (t : ℂ) + -(Real.pi * Complex.I * t) = 0 by ring,
        Complex.exp_zero]
  rw [hfac, norm_mul, show ‖Complex.exp (Real.pi * Complex.I * (t : ℂ))‖ = 1 from by
    rw [show Real.pi * Complex.I * (t : ℂ) = ↑(Real.pi * t) * Complex.I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _, one_mul, norm_mul, norm_mul, Complex.norm_ofNat, norm_I,
    mul_one, Complex.norm_real, Real.norm_eq_abs]
  have hjordan := Real.mul_abs_le_abs_sin (show |Real.pi * t| ≤ Real.pi / 2 by
    rw [abs_mul, abs_of_pos Real.pi_pos]; nlinarith [Real.pi_pos])
  rw [abs_mul, abs_of_pos Real.pi_pos] at hjordan
  have hsimp : 2 / Real.pi * (Real.pi * |t|) = 2 * |t| := by field_simp [Real.pi_pos.ne']
  linarith

private lemma norm_fejerPoly_le_inv_sq (N : ℕ) {t : ℝ} (ht : |t| ≤ 1 / 2) (ht0 : t ≠ 0) :
    ‖fejerPoly N (fun _ : Fin 1 ↦ (t : UnitAddCircle))‖ ≤
      1 / (4 * ((N : ℝ) + 1) * t ^ 2) := by
  let x : UnitAddTorus (Fin 1) := fun _ ↦ (t : UnitAddCircle)
  let z : ℂ := mFourier (fun _ ↦ (1 : ℤ)) x
  have hgeom : ‖∑ j ∈ Finset.range (N + 1), z ^ j‖ ≤ 1 / (2 * |t|) := by
    have hmul_eq : (z - 1) * ∑ j ∈ Finset.range (N + 1), z ^ j = z ^ (N + 1) - 1 := by
      have hgen : ∀ n : ℕ, (z - 1) * ∑ j ∈ Finset.range n, z ^ j = z ^ n - 1 := fun n ↦ by
        induction n with
        | zero => simp
        | succ n ih => rw [Finset.sum_range_succ, mul_add, ih, pow_succ]; ring
      exact hgen (N + 1)
    have hmul : ‖z - 1‖ * ‖∑ j ∈ Finset.range (N + 1), z ^ j‖ = ‖z ^ (N + 1) - 1‖ := by
      rw [← norm_mul, hmul_eq]
    have hnum : ‖z ^ (N + 1) - 1‖ ≤ 2 := (norm_sub_le _ _).trans_eq (by
      rw [norm_pow, UnitAddTorus.norm_mFourier_apply, one_pow, norm_one]; norm_num)
    rw [le_div_iff₀ (by have : 0 < |t| := abs_pos.2 ht0; positivity)]
    linarith [(mul_le_mul_of_nonneg_right (norm_mFourier_one_sub_one_ge ht)
      (norm_nonneg _)).trans (hmul ▸ hnum)]
  have hsq : ‖∑ j ∈ Finset.range (N + 1), z ^ j‖ ^ 2 ≤ 1 / (4 * t ^ 2) :=
    (pow_le_pow_left₀ (norm_nonneg _) hgeom 2).trans_eq (by
      rw [div_pow, one_pow, mul_pow, sq_abs]; ring)
  change ‖fejerPoly N x‖ ≤ _; rw [le_div_iff₀ (by positivity)]
  calc ‖fejerPoly N x‖ * (4 * ((N : ℝ) + 1) * t ^ 2)
      = (((N : ℝ) + 1) * ‖fejerPoly N x‖) * (4 * t ^ 2) := by ring
    _ = ‖∑ j ∈ Finset.range (N + 1), z ^ j‖ ^ 2 * (4 * t ^ 2) := by rw [fejerPoly_mul_succ_norm]
    _ ≤ (1 / (4 * t ^ 2)) * (4 * t ^ 2) := mul_le_mul_of_nonneg_right hsq (by positivity)
    _ = 1 := by field_simp [ht0]

private lemma fejerPoly_neg_norm (N : ℕ) (t : ℝ) :
    ‖fejerPoly N (fun _ : Fin 1 ↦ ((-t : ℝ) : UnitAddCircle))‖ =
      ‖fejerPoly N (fun _ : Fin 1 ↦ (t : UnitAddCircle))‖ := by
  have hconj : fejerPoly N (fun _ : Fin 1 ↦ ((-t : ℝ) : UnitAddCircle)) =
      star (fejerPoly N (fun _ : Fin 1 ↦ (t : UnitAddCircle))) := by
    simp only [fejerPoly, star_sum, smul_eq_mul]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Complex.star_def, map_mul, Complex.conj_ofReal, mFourier_fin1_coe, mFourier_fin1_coe,
      ← Complex.exp_conj]
    congr 2
    simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg]; ring
  rw [hconj, norm_star]

private lemma fejerPoly_weighted_L2_le {N : ℕ} (hN : 1 ≤ N) :
    ∫⁻ x : UnitAddTorus (Fin 1), ‖fejerPoly N x‖ₑ ^ (2 : ℝ) * powerWeightThreeQuarters x ≤
      ENNReal.ofReal (3 * ((N : ℝ) + 1) ^ (1 / 4 : ℝ)) := by
  let G : ℝ → ℝ≥0∞ := fun t ↦ ENNReal.ofReal (‖fejerPoly N (fun _ ↦ (t : UnitAddCircle))‖ ^ 2 *
    ‖(fun _ : Fin 1 ↦ (t : UnitAddCircle) : UnitAddTorus (Fin 1))‖ ^ (3 / 4 : ℝ))
  have hG_even : ∀ t : ℝ, G (-t) = G t := fun t ↦ by
    have hcoe : (fun _ : Fin 1 ↦ -(t : UnitAddCircle)) =
        fun _ ↦ ((-t : ℝ) : UnitAddCircle) := by ext _; simp
    have hfe : ‖fejerPoly N fun _ ↦ -(t : UnitAddCircle)‖ =
        ‖fejerPoly N fun _ ↦ (t : UnitAddCircle)‖ := by rw [hcoe, fejerPoly_neg_norm]
    have hne : ‖(fun _ : Fin 1 ↦ -(t : UnitAddCircle) : UnitAddTorus (Fin 1))‖ =
        ‖(fun _ : Fin 1 ↦ (t : UnitAddCircle) : UnitAddTorus (Fin 1))‖ :=
      norm_neg (fun _ : Fin 1 ↦ (t : UnitAddCircle))
    exact congrArg ENNReal.ofReal (by dsimp; rw [hfe, hne])
  have heq_int : (fun x : UnitAddTorus (Fin 1) ↦
      ‖fejerPoly N x‖ₑ ^ (2 : ℝ) * powerWeightThreeQuarters x) =
      fun x ↦ ENNReal.ofReal (‖fejerPoly N x‖ ^ 2 * ‖x‖ ^ (3 / 4 : ℝ)) := funext fun x ↦ by
    rw [ENNReal.rpow_two, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
      powerWeightThreeQuarters, ← ENNReal.ofReal_mul (sq_nonneg _)]
  rw [heq_int, lintegral_unitAddTorus_fin1_eq_Ioc _ (-1 / 2), show (-1 / 2 : ℝ) + 1 = 1 / 2 by ring]
  change (∫⁻ t in Ioc (-1 / 2) (1 / 2), G t) ≤ _
  have hneg_half : (∫⁻ t in Ioc (-1 / 2 : ℝ) 0, G t) = ∫⁻ s in Ioc (0 : ℝ) (1 / 2), G s := by
    have hpre : Ioc (-1 / 2 : ℝ) 0 = Neg.neg ⁻¹' Ico (0 : ℝ) (1 / 2) := by
      ext t; rw [mem_Ioc, mem_preimage, mem_Ico]
      constructor <;> intro h <;> exact ⟨by linarith [h.1, h.2], by linarith [h.1, h.2]⟩
    rw [show (∫⁻ t in Ioc (-1 / 2 : ℝ) 0, G t) =
        ∫⁻ t in Neg.neg ⁻¹' Ico (0 : ℝ) (1 / 2), G (-t) from by
        rw [← hpre]; exact setLIntegral_congr_fun measurableSet_Ioc fun t _ ↦ (hG_even t).symm,
      (Measure.measurePreserving_neg (volume : Measure ℝ)).setLIntegral_comp_preimage_emb
        (MeasurableEquiv.neg ℝ).measurableEmbedding G (Ico (0 : ℝ) (1 / 2)),
      Measure.restrict_congr_set Ico_ae_eq_Ioc]
  set r₀ : ℝ := 1 / ((N : ℝ) + 1); have hr₀_pos : 0 < r₀ := by positivity
  have hr₀_half : r₀ ≤ 1 / 2 := div_le_div_of_nonneg_left zero_le_one (by norm_num)
    (by exact_mod_cast Nat.succ_le_succ hN)
  have hpiece1 : (∫⁻ t in Ioc (0 : ℝ) r₀, G t) ≤ ENNReal.ofReal (((N : ℝ) + 1) ^ (1 / 4 : ℝ)) := by
    have hpt : ∀ t ∈ Ioc (0 : ℝ) r₀, G t ≤ ENNReal.ofReal (((N : ℝ) + 1) ^ 2 * r₀ ^ (3 / 4 : ℝ)) :=
      fun t ht ↦ by
        have habs : |t| ≤ r₀ := abs_le.2 ⟨by linarith [ht.1, hr₀_pos], ht.2⟩
        have hfn := pow_le_pow_left₀ (norm_nonneg _)
          (norm_fejerPoly_le N (fun _ ↦ (t : UnitAddCircle))) 2
        have htn : ‖(fun _ : Fin 1 ↦ (t : UnitAddCircle) : UnitAddTorus (Fin 1))‖ ^ (3 / 4 : ℝ) ≤
            r₀ ^ (3 / 4 : ℝ) := by
          rw [norm_unitAddTorus_fin1_coe (habs.trans hr₀_half)]
          exact Real.rpow_le_rpow (abs_nonneg _) habs (by norm_num)
        exact ENNReal.ofReal_le_ofReal (mul_le_mul hfn htn (Real.rpow_nonneg (norm_nonneg _) _)
          (by positivity))
    refine (setLIntegral_mono' measurableSet_Ioc hpt).trans ?_
    rw [setLIntegral_const, Real.volume_Ioc, sub_zero, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_; have hN1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    have hsplit : ((N : ℝ) + 1) = ((N : ℝ) + 1) ^ (3 / 4 : ℝ) * ((N : ℝ) + 1) ^ (1 / 4 : ℝ) := by
      conv_lhs => rw [← Real.rpow_one ((N : ℝ) + 1)]
      rw [← Real.rpow_add hN1]; congr 1; norm_num
    have hne1 : ((N : ℝ) + 1) ^ (3 / 4 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hN1 _).ne'
    dsimp [r₀]; rw [one_div, Real.inv_rpow hN1.le]
    calc ((N : ℝ) + 1) ^ 2 * (((N : ℝ) + 1) ^ (3 / 4 : ℝ))⁻¹ * ((N : ℝ) + 1)⁻¹
        = ((N : ℝ) + 1) * (((N : ℝ) + 1) ^ (3 / 4 : ℝ))⁻¹ := by field_simp [hN1.ne']
      _ = (((N : ℝ) + 1) ^ (3 / 4 : ℝ) * ((N : ℝ) + 1) ^ (1 / 4 : ℝ)) *
            (((N : ℝ) + 1) ^ (3 / 4 : ℝ))⁻¹ := by rw [← hsplit]
      _ ≤ ((N : ℝ) + 1) ^ (1 / 4 : ℝ) := by field_simp [hne1]; exact le_rfl
  have hpiece2 : (∫⁻ t in Ioc r₀ (1 / 2), G t) ≤
      ENNReal.ofReal ((1 / 36 : ℝ) * ((N : ℝ) + 1) ^ (1 / 4 : ℝ)) := by
    have hpt : ∀ t ∈ Ioc r₀ (1 / 2),
        G t ≤ ENNReal.ofReal ((1 / (16 * ((N : ℝ) + 1) ^ 2)) * t ^ (-13 / 4 : ℝ)) := fun t ht ↦ by
      have ht_pos : 0 < t := hr₀_pos.trans ht.1
      have habs : |t| ≤ 1 / 2 := abs_le.2 ⟨by linarith [ht.1], ht.2⟩
      have hfn := pow_le_pow_left₀ (norm_nonneg _) (norm_fejerPoly_le_inv_sq N habs ht_pos.ne') 2
      dsimp [G]; rw [norm_unitAddTorus_fin1_coe habs, abs_of_pos ht_pos]
      refine ENNReal.ofReal_le_ofReal ?_
      have htp : t ^ (-13 / 4 : ℝ) = t ^ (-4 : ℝ) * t ^ (3 / 4 : ℝ) := by
        rw [← Real.rpow_add ht_pos]; congr 1; norm_num
      have hN1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
      calc ‖fejerPoly N (fun _ ↦ (t : UnitAddCircle))‖ ^ 2 * t ^ (3 / 4 : ℝ)
          ≤ (1 / (4 * ((N : ℝ) + 1) * t ^ 2)) ^ 2 * t ^ (3 / 4 : ℝ) :=
            mul_le_mul_of_nonneg_right hfn (Real.rpow_nonneg ht_pos.le _)
        _ = (1 / (16 * ((N : ℝ) + 1) ^ 2)) * t ^ (-13 / 4 : ℝ) := by
            rw [htp, show (-4 : ℝ) = -((4 : ℕ) : ℝ) by norm_num, Real.rpow_neg ht_pos.le,
              Real.rpow_natCast]; field_simp [ht_pos.ne', hN1.ne']; ring
    refine (setLIntegral_mono' measurableSet_Ioc hpt).trans ?_
    simp_rw [ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 1 / (16 * ((N : ℝ) + 1) ^ 2))]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hnot0 : (0 : ℝ) ∉ Set.uIcc r₀ (1 / 2) := by
      rw [Set.uIcc_of_le hr₀_half]; intro h; exact absurd h.1 (by linarith)
    have hi : IntervalIntegrable (fun t : ℝ ↦ t ^ (-13 / 4 : ℝ)) volume r₀ (1 / 2) :=
      (continuousOn_id.rpow_const fun t ht ↦ Or.inl (by
        rw [Set.uIcc_of_le hr₀_half] at ht; dsimp at *; linarith [ht.1])).intervalIntegrable
    have hint_rpow : (∫⁻ t in Ioc r₀ (1 / 2), ENNReal.ofReal (t ^ (-13 / 4 : ℝ))) ≤
        ENNReal.ofReal (4 / 9 * ((N : ℝ) + 1) ^ (9 / 4 : ℝ)) := by
      rw [← ofReal_integral_eq_lintegral_ofReal
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le hr₀_half).1 hi)
          (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦
            Real.rpow_nonneg (hr₀_pos.trans ht.1).le _),
        ← intervalIntegral.integral_of_le hr₀_half, integral_rpow (Or.inr ⟨by norm_num, hnot0⟩)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [show (-13 / 4 : ℝ) + 1 = -9 / 4 by norm_num, show r₀ ^ (-9 / 4 : ℝ) =
        ((N : ℝ) + 1) ^ (9 / 4 : ℝ) from by
          dsimp [r₀]; rw [one_div, Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity)]
          norm_num]
      linarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (-9 / 4 : ℝ)]
    refine (mul_le_mul_of_nonneg_left hint_rpow (zero_le : (0 : ℝ≥0∞) ≤ _)).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]; refine ENNReal.ofReal_le_ofReal ?_
    have hN1_pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    have hpow_div : ((N : ℝ) + 1) ^ (9 / 4 : ℝ) / ((N : ℝ) + 1) ^ 2 =
        ((N : ℝ) + 1) ^ (1 / 4 : ℝ) := by
      rw [← Real.rpow_natCast ((N : ℝ) + 1) 2, ← Real.rpow_sub hN1_pos]; congr 1; norm_num
    rw [← hpow_div]; field_simp [hN1_pos.ne']; norm_num
  have hpos_half : (∫⁻ t in Ioc (0 : ℝ) (1 / 2), G t) ≤
      ENNReal.ofReal ((3 / 2 : ℝ) * ((N : ℝ) + 1) ^ (1 / 4 : ℝ)) :=
    (lintegral_mono_set fun t ht ↦ by
        rcases le_or_gt t r₀ with h | h <;> [exact Or.inl ⟨ht.1, h⟩; exact Or.inr ⟨h, ht.2⟩]).trans
      ((lintegral_union_le _ _ _).trans ((add_le_add hpiece1 hpiece2).trans (by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        exact ENNReal.ofReal_le_ofReal (by
          linarith [Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ (N : ℝ) + 1) (1 / 4 : ℝ)]))))
  calc (∫⁻ t in Ioc (-1 / 2 : ℝ) (1 / 2), G t)
      ≤ (∫⁻ t in Ioc (-1 / 2) 0, G t) + ∫⁻ t in Ioc 0 (1 / 2), G t :=
          (lintegral_mono_set fun t ht ↦ by
            rcases le_or_gt t 0 with h | h
            · exact Or.inl ⟨ht.1, h⟩
            · exact Or.inr ⟨h, ht.2⟩).trans (lintegral_union_le _ _ _)
    _ = (∫⁻ t in Ioc (0 : ℝ) (1 / 2), G t) + ∫⁻ t in Ioc (0 : ℝ) (1 / 2), G t := by rw [hneg_half]
    _ ≤ ENNReal.ofReal ((3 / 2 : ℝ) * ((N : ℝ) + 1) ^ (1 / 4 : ℝ)) +
          ENNReal.ofReal ((3 / 2 : ℝ) * ((N : ℝ) + 1) ^ (1 / 4 : ℝ)) :=
        add_le_add hpos_half hpos_half
    _ = ENNReal.ofReal (3 * ((N : ℝ) + 1) ^ (1 / 4 : ℝ)) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring

private lemma modulatedToroidalOp_halfShift_fejer_re_ge {N : ℕ} (hN : 2 ≤ N)
    {t : ℝ} (ht₁ : 1 / 2 - 1 / (10 * ((N : ℝ) + 1)) ≤ t) (ht₂ : t ≤ 1 / 2) :
    let ψ : (Fin 1 → ℤ) → ℝ := fun ξ ↦ (ξ 0 : ℝ) / 2
    let a : UnitAddTorus (Fin 1) → (Fin 1 → ℤ) → ℂ :=
      fun _ ξ ↦ ((japaneseBracket ξ ^ (-1 / 4 : ℝ) : ℝ) : ℂ)
    ((N : ℝ) / 24) * (N : ℝ) ^ (-1 / 4 : ℝ) ≤
      (modulatedToroidalOp ψ a (fejerPoly N) (fun _ ↦ (t : UnitAddCircle))).re := by
  intro ψ a; let x : UnitAddTorus (Fin 1) := fun _ ↦ (t : UnitAddCircle)
  rw [modulatedToroidalOp_apply]
  have hsupp : (∑' ξ : Fin 1 → ℤ,
        mFourier ξ x * Complex.exp (2 * Real.pi * Complex.I * ψ ξ) * a x ξ *
          mFourierCoeff (fejerPoly N) ξ) =
      ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        mFourier (fun _ ↦ k) x * Complex.exp (2 * Real.pi * Complex.I * ((k : ℂ) / 2)) *
          a x (fun _ ↦ k) * ((1 - |(k : ℝ)| / ((N : ℝ) + 1) : ℝ) : ℂ) := by
    have hsub : (∑' ξ : Fin 1 → ℤ,
        mFourier ξ x * Complex.exp (2 * Real.pi * Complex.I * ψ ξ) * a x ξ *
          mFourierCoeff (fejerPoly N) ξ) =
        ∑ ξ ∈ (Finset.Icc (-(N : ℤ)) (N : ℤ)).image (fun (k : ℤ) (_ : Fin 1) ↦ k),
          mFourier ξ x * Complex.exp (2 * Real.pi * Complex.I * ψ ξ) * a x ξ *
            mFourierCoeff (fejerPoly N) ξ := tsum_eq_sum fun ξ hξ ↦ by
      have hgt : ¬ |ξ 0| ≤ (N : ℤ) := fun hle ↦ hξ (Finset.mem_image.2
        ⟨ξ 0, Finset.mem_Icc.2 (abs_le.1 hle), by ext i; rw [Subsingleton.elim i 0]⟩)
      simp [mFourierCoeff_fejerPoly, hgt]
    rw [hsub, Finset.sum_image (fun k₁ _ k₂ _ h ↦ congrFun h 0)]
    exact Finset.sum_congr rfl fun k hk ↦ by
      simp [ψ, mFourierCoeff_fejerPoly, abs_le.2 (Finset.mem_Icc.1 hk)]
  rw [hsupp, Complex.re_sum]
  have hterm_eq : ∀ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
      (mFourier (fun _ ↦ k) x * Complex.exp (2 * Real.pi * Complex.I * ((k : ℂ) / 2)) *
          a x (fun _ ↦ k) * ((1 - |(k : ℝ)| / ((N : ℝ) + 1) : ℝ) : ℂ)).re =
        (1 - |(k : ℝ)| / ((N : ℝ) + 1)) * japaneseBracket (fun _ : Fin 1 ↦ k) ^ (-1 / 4 : ℝ) *
          Real.cos (2 * Real.pi * (k : ℝ) * (t - 1 / 2)) := fun k _ ↦ by
    have hexp : Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * t) *
        Complex.exp (2 * Real.pi * Complex.I * ((k : ℂ) / 2)) =
        Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (t - 1 / 2)) := by
      rw [← Complex.exp_add, show 2 * Real.pi * Complex.I * (k : ℂ) * t +
        2 * Real.pi * Complex.I * ((k : ℂ) / 2) = 2 * Real.pi * Complex.I * (k : ℂ) * (t - 1 / 2) +
          (k : ℤ) * (2 * Real.pi * Complex.I) by ring,
        Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    dsimp [x, a]; rw [mFourier_fin1_coe]; simp only [Complex.ofReal_intCast]
    rw [mul_assoc (Complex.exp _), ← mul_assoc (Complex.exp _), hexp,
      mul_assoc (Complex.exp _), ← Complex.ofReal_mul, Complex.mul_re, Complex.ofReal_im,
      mul_zero, sub_zero, Complex.ofReal_re,
      show 2 * Real.pi * Complex.I * (k : ℂ) * (t - 1 / 2) =
        ((2 * Real.pi * (k : ℝ) * (t - 1 / 2) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_ofReal_mul_I_re]; ring
  rw [Finset.sum_congr rfl hterm_eq]
  have hcos_ge : ∀ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
      1 / 2 ≤ Real.cos (2 * Real.pi * (k : ℝ) * (t - 1 / 2)) := fun k hk ↦ by
    have hk_le : |(k : ℝ)| ≤ (N : ℝ) := by exact_mod_cast abs_le.2 (Finset.mem_Icc.1 hk)
    have ht_abs : |t - 1 / 2| ≤ 1 / (10 * ((N : ℝ) + 1)) := abs_le.2 ⟨by linarith, by linarith⟩
    have hN1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    have harg : |2 * Real.pi * (k : ℝ) * (t - 1 / 2)| ≤ Real.pi / 3 := by
      rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
      calc 2 * Real.pi * |(k : ℝ)| * |t - 1 / 2|
          ≤ 2 * Real.pi * (N : ℝ) * (1 / (10 * ((N : ℝ) + 1))) := by gcongr
        _ = Real.pi / 5 * ((N : ℝ) / ((N : ℝ) + 1)) := by field_simp [hN1.ne']; ring
        _ ≤ Real.pi / 5 * 1 :=
            mul_le_mul_of_nonneg_left ((div_le_one hN1).2 (by linarith)) (by positivity)
        _ ≤ Real.pi / 3 := by linarith [Real.pi_pos]
    rw [← Real.cos_abs (2 * Real.pi * (k : ℝ) * (t - 1 / 2))]
    exact Real.cos_pi_div_three.symm.trans_le (Real.strictAntiOn_cos.antitoneOn
      ⟨abs_nonneg _, harg.trans (by linarith [Real.pi_pos])⟩
      ⟨by positivity, by linarith [Real.pi_pos]⟩ harg)
  let S : Finset ℤ := Finset.Icc (1 : ℤ) ((N / 2 : ℕ) : ℤ)
  have hS_sub : S ⊆ Finset.Icc (-(N : ℤ)) (N : ℤ) := fun k hk ↦ by
    rw [Finset.mem_Icc] at hk ⊢; omega
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hS_sub fun k hk _ ↦ by
    have hk_le : |(k : ℝ)| ≤ (N : ℝ) := by exact_mod_cast abs_le.2 (Finset.mem_Icc.1 hk)
    exact mul_nonneg (mul_nonneg (by rw [sub_nonneg, div_le_one (by positivity)]; linarith)
      (japaneseBracket_rpow_pos _ _).le) (by linarith [hcos_ge k hk]))
  have hterm_low : ∀ k ∈ S, (1 / 4 : ℝ) * ((2 : ℝ) ^ (-1 / 8 : ℝ) * (N : ℝ) ^ (-1 / 4 : ℝ)) ≤
      (1 - |(k : ℝ)| / ((N : ℝ) + 1)) * japaneseBracket (fun _ : Fin 1 ↦ k) ^ (-1 / 4 : ℝ) *
        Real.cos (2 * Real.pi * (k : ℝ) * (t - 1 / 2)) := fun k hk ↦ by
    have hk' := Finset.mem_Icc.1 hk
    have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : (0 : ℤ) < k)
    have hk_le_half : (k : ℝ) ≤ (N : ℝ) / 2 := (Int.cast_le.2 hk'.2).trans (by
      rw [le_div_iff₀ (by norm_num)]; exact_mod_cast Nat.div_mul_le_self N 2)
    have h1_ge : 1 / 2 ≤ 1 - |(k : ℝ)| / ((N : ℝ) + 1) := by
      rw [abs_of_pos hk_pos]
      have : (k : ℝ) / ((N : ℝ) + 1) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      linarith
    have hjb_le : japaneseBracket (fun _ : Fin 1 ↦ k) ≤ Real.sqrt 2 * (N : ℝ) := by
      have hkN : (k : ℝ) ≤ N := by linarith [hk_le_half, show (0 : ℝ) ≤ N by positivity]
      have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
      rw [japaneseBracket_def]
      calc Real.sqrt (1 + ∑ i : Fin 1, (((fun _ : Fin 1 ↦ k) i : ℝ) ^ 2))
          = Real.sqrt (1 + (k : ℝ) ^ 2) := by simp
        _ ≤ Real.sqrt ((N : ℝ) ^ 2 + (N : ℝ) ^ 2) :=
            Real.sqrt_le_sqrt (add_le_add (by nlinarith [hN1]) (by nlinarith [hkN]))
        _ = Real.sqrt 2 * (N : ℝ) := by
            rw [← two_mul, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by positivity)]
    have hjb_ge : (2 : ℝ) ^ (-1 / 8 : ℝ) * (N : ℝ) ^ (-1 / 4 : ℝ) ≤
        japaneseBracket (fun _ : Fin 1 ↦ k) ^ (-1 / 4 : ℝ) :=
      (show (Real.sqrt 2 * (N : ℝ)) ^ (-1 / 4 : ℝ) =
        (2 : ℝ) ^ (-1 / 8 : ℝ) * (N : ℝ) ^ (-1 / 4 : ℝ) from by
          rw [Real.mul_rpow (Real.sqrt_nonneg 2) (by positivity), Real.sqrt_eq_rpow,
            ← Real.rpow_mul (by norm_num)]; norm_num) ▸
        Real.rpow_le_rpow_of_nonpos (japaneseBracket_pos _) hjb_le (by norm_num)
    have hfac1 : 1 / 4 ≤ (1 - |(k : ℝ)| / ((N : ℝ) + 1)) *
        Real.cos (2 * Real.pi * (k : ℝ) * (t - 1 / 2)) :=
      (by norm_num : (1 / 4 : ℝ) = 1 / 2 * (1 / 2)) ▸
        mul_le_mul h1_ge (hcos_ge k (hS_sub hk)) (by norm_num) (by linarith)
    calc _ ≤ ((1 - |(k : ℝ)| / ((N : ℝ) + 1)) * Real.cos (2 * Real.pi * (k : ℝ) * (t - 1 / 2))) *
            japaneseBracket (fun _ : Fin 1 ↦ k) ^ (-1 / 4 : ℝ) :=
          mul_le_mul hfac1 hjb_ge (by positivity) (by linarith)
      _ = _ := by ring
  refine le_trans ?_ (Finset.sum_le_sum hterm_low)
  have hcard : S.card = N / 2 := by dsimp [S]; rw [Int.card_Icc]; omega
  rw [Finset.sum_const, nsmul_eq_mul, hcard]
  have hN_card : (N : ℝ) / 3 ≤ ((N / 2 : ℕ) : ℝ) := by
    have h1 : (N : ℝ) ≤ 2 * ((N / 2 : ℕ) : ℝ) + 1 := by
      exact_mod_cast (by omega : N ≤ 2 * (N / 2) + 1)
    have h2 : (1 : ℝ) ≤ ((N / 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ N / 2)
    linarith
  have h2_ge : (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (-1 / 8 : ℝ) := by
    simpa [Real.rpow_neg_one] using Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (by norm_num : (-1 : ℝ) ≤ -1 / 8)
  calc ((N : ℝ) / 24) * (N : ℝ) ^ (-1 / 4 : ℝ)
      = ((N : ℝ) / 3) * ((1 / 4 : ℝ) * ((1 / 2 : ℝ) * (N : ℝ) ^ (-1 / 4 : ℝ))) := by ring
    _ ≤ ((N / 2 : ℕ) : ℝ) * ((1 / 4 : ℝ) * ((2 : ℝ) ^ (-1 / 8 : ℝ) * (N : ℝ) ^ (-1 / 4 : ℝ))) := by
        gcongr

/-- **Non-degenerate translation-phase $A_2(\mathbb{T}^1)$ sharpness counterexample**:
on `UnitAddTorus (Fin 1)`, the symbol $a(x, \xi) = \langle \xi \rangle^{-1/4}$ belongs to
$S^{-1/4}_{1, 0}$, the weight $w(x) = \|x\|^{3/4}$ belongs to $A_2(\mathbb{T}^1)$, and the
half-period translation phase $\psi(\xi) = \xi_0 / 2$ yields an operator `modulatedToroidalOp ψ a`
that is unbounded on $L^2_w(\mathbb{T}^1)$. -/
theorem not_exists_weighted_L2_bound_halfShift_neg_quarter :
    let ψ : (Fin 1 → ℤ) → ℝ := fun ξ ↦ (ξ 0 : ℝ) / 2
    let a : UnitAddTorus (Fin 1) → (Fin 1 → ℤ) → ℂ :=
      fun _ ξ ↦ ((japaneseBracket ξ ^ (-1 / 4 : ℝ) : ℝ) : ℂ)
    let w : UnitAddTorus (Fin 1) → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (‖x‖ ^ (3 / 4 : ℝ))
    IsToroidalSymbol (-1 / 4 : ℝ) 1 0 a ∧
      IsMuckenhouptWeight (volume : Measure (UnitAddTorus (Fin 1))) 2 w ∧
      ¬ ∃ C : ℝ≥0, ∀ f : UnitAddTorus (Fin 1) → ℂ,
        f ∈ TauCeti.UnitAddTorus.smoothFunctions (Fin 1) →
          ∫⁻ x : UnitAddTorus (Fin 1), ‖modulatedToroidalOp ψ a f x‖ₑ ^ (2 : ℝ) * w x ≤
            (C : ℝ≥0∞) * ∫⁻ x : UnitAddTorus (Fin 1), ‖f x‖ₑ ^ (2 : ℝ) * w x := by
  intro ψ a w
  refine ⟨isToroidalSymbol_japaneseBracket_rpow 1 (-1 / 4),
    isMuckenhouptWeight_power_three_quarters, ?_⟩
  rintro ⟨C, hC⟩
  have hlow : ∀ {N : ℕ}, 2 ≤ N →
      ENNReal.ofReal
          (((1 / 4 : ℝ) ^ (3 / 4 : ℝ) / 5760) * ((N : ℝ) ^ (3 / 2 : ℝ) / ((N : ℝ) + 1))) ≤
        ∫⁻ x : UnitAddTorus (Fin 1),
          ‖modulatedToroidalOp ψ a (fejerPoly N) x‖ₑ ^ (2 : ℝ) * w x := by
    intro N hN; let J : Set ℝ := Icc (1 / 2 - 1 / (10 * ((N : ℝ) + 1))) (1 / 2)
    have hlen : 1 / (10 * ((N : ℝ) + 1)) ≤ 1 / 4 := by
      have hN3 : (3 : ℝ) ≤ (N : ℝ) + 1 := by exact_mod_cast (by omega : 3 ≤ N + 1)
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    have heq_int : (fun x : UnitAddTorus (Fin 1) ↦
        ‖modulatedToroidalOp ψ a (fejerPoly N) x‖ₑ ^ (2 : ℝ) * w x) =
        fun x ↦ ENNReal.ofReal
          (‖modulatedToroidalOp ψ a (fejerPoly N) x‖ ^ 2 * ‖x‖ ^ (3 / 4 : ℝ)) :=
      funext fun x ↦ by
        rw [ENNReal.rpow_two, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
          ← ENNReal.ofReal_mul (sq_nonneg _)]
    rw [heq_int, lintegral_unitAddTorus_fin1_eq_Ioc _ (-1 / 2),
      show (-1 / 2 : ℝ) + 1 = 1 / 2 by ring]
    refine (lintegral_mono_set (show J ⊆ Ioc (-1 / 2 : ℝ) (1 / 2) from fun t ht ↦
      ⟨by linarith [ht.1, hlen], ht.2⟩)).trans' ?_
    have hpt : ∀ t ∈ J, ENNReal.ofReal (((1 / 4 : ℝ) ^ (3 / 4 : ℝ) / 576) * (N : ℝ) ^ (3 / 2 : ℝ)) ≤
        ENNReal.ofReal (‖modulatedToroidalOp ψ a (fejerPoly N) (fun _ ↦ (t : UnitAddCircle))‖ ^ 2 *
          ‖(fun _ : Fin 1 ↦ (t : UnitAddCircle) : UnitAddTorus (Fin 1))‖ ^ (3 / 4 : ℝ)) :=
      fun t ht ↦ by
        have hnorm := (modulatedToroidalOp_halfShift_fejer_re_ge hN ht.1 ht.2).trans
          (Complex.re_le_norm _)
        have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
        have h1 : (N : ℝ) * (N : ℝ) ^ (-1 / 4 : ℝ) = (N : ℝ) ^ (3 / 4 : ℝ) := by
          conv_lhs => arg 1; rw [← Real.rpow_one (N : ℝ)]
          rw [← Real.rpow_add hN_pos]; congr 1; norm_num
        have hsq : (N : ℝ) ^ (3 / 2 : ℝ) / 576 ≤
            ‖modulatedToroidalOp ψ a (fejerPoly N) (fun _ ↦ (t : UnitAddCircle))‖ ^ 2 := by
          have hpow_lhs : ((N : ℝ) / 24 * (N : ℝ) ^ (-1 / 4 : ℝ)) ^ 2 =
              (N : ℝ) ^ (3 / 2 : ℝ) / 576 := by
            rw [show (N : ℝ) / 24 * (N : ℝ) ^ (-1 / 4 : ℝ) =
                ((N : ℝ) * (N : ℝ) ^ (-1 / 4 : ℝ)) / 24 by ring, h1, div_pow,
              ← Real.rpow_natCast _ 2, ← Real.rpow_mul hN_pos.le]; norm_num
          exact hpow_lhs ▸ pow_le_pow_left₀ (by positivity) hnorm 2
        have hw_t : (1 / 4 : ℝ) ^ (3 / 4 : ℝ) ≤
            ‖(fun _ : Fin 1 ↦ (t : UnitAddCircle) : UnitAddTorus (Fin 1))‖ ^ (3 / 4 : ℝ) := by
          have ht_ge : 1 / 4 ≤ t := by linarith [ht.1, hlen]
          rw [norm_unitAddTorus_fin1_coe (abs_le.2 ⟨by linarith, ht.2⟩), abs_of_pos (by linarith)]
          exact Real.rpow_le_rpow (by norm_num) ht_ge (by norm_num)
        refine ENNReal.ofReal_le_ofReal ?_
        calc _ = ((N : ℝ) ^ (3 / 2 : ℝ) / 576) * (1 / 4 : ℝ) ^ (3 / 4 : ℝ) := by ring
          _ ≤ _ := mul_le_mul hsq hw_t (by positivity) (sq_nonneg _)
    refine (setLIntegral_mono' measurableSet_Icc hpt).trans' ?_
    rw [setLIntegral_const, Real.volume_Icc, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    have hlen_eq : (1 / 2 : ℝ) - (1 / 2 - 1 / (10 * ((N : ℝ) + 1))) = 1 / (10 * ((N : ℝ) + 1)) := by
      ring
    have h10 : 10 * ((N : ℝ) + 1) ≠ 0 := by positivity
    rw [hlen_eq]; field_simp [h10, show (N : ℝ) + 1 ≠ 0 by positivity]; ring
  let c₀ : ℝ := (1 / 4 : ℝ) ^ (3 / 4 : ℝ) / 5760; have hc₀_pos : 0 < c₀ := by positivity
  have htend : Tendsto (fun N : ℕ ↦ (N : ℝ) ^ (1 / 4 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp tendsto_natCast_atTop_atTop
  obtain ⟨N, hN_gt, hN_ge2⟩ := (htend.eventually_gt_atTop ((12 * (C : ℝ) + 1) / c₀)).and
    (Filter.eventually_ge_atTop 2) |>.exists
  have hcomb : ENNReal.ofReal (c₀ * ((N : ℝ) ^ (3 / 2 : ℝ) / ((N : ℝ) + 1))) ≤
      (C : ℝ≥0∞) * ENNReal.ofReal (3 * ((N : ℝ) + 1) ^ (1 / 4 : ℝ)) :=
    (hlow hN_ge2).trans ((hC (fejerPoly N) (fejerPoly_mem_smoothFunctions N)).trans
      (mul_le_mul_of_nonneg_left (fejerPoly_weighted_L2_le (by omega : 1 ≤ N))
        (zero_le : (0 : ℝ≥0∞) ≤ _)))
  rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at hcomb
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN1_le : (N : ℝ) + 1 ≤ 2 * (N : ℝ) := by exact_mod_cast (by omega : N + 1 ≤ 2 * N)
  have hlhs_ge :
      (c₀ / 2) * (N : ℝ) ^ (1 / 2 : ℝ) ≤ c₀ * ((N : ℝ) ^ (3 / 2 : ℝ) / ((N : ℝ) + 1)) := by
    have h1 : (N : ℝ) ^ (1 / 2 : ℝ) / 2 ≤ (N : ℝ) ^ (3 / 2 : ℝ) / ((N : ℝ) + 1) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      have h32 : (N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) = (N : ℝ) ^ (3 / 2 : ℝ) := by
        conv_rhs =>
          rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.rpow_add hN_pos, Real.rpow_one]
      nlinarith [Real.rpow_pos_of_pos hN_pos (1 / 2 : ℝ)]
    linarith [mul_le_mul_of_nonneg_left h1 hc₀_pos.le]
  have hrhs_le :
      (C : ℝ) * (3 * ((N : ℝ) + 1) ^ (1 / 4 : ℝ)) ≤ 6 * (C : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) := by
    have h1 : ((N : ℝ) + 1) ^ (1 / 4 : ℝ) ≤ 2 * (N : ℝ) ^ (1 / 4 : ℝ) :=
      (Real.rpow_le_rpow (by positivity) hN1_le (by norm_num)).trans (by
        rw [Real.mul_rpow (by norm_num) hN_pos.le]
        exact mul_le_mul_of_nonneg_right ((Real.rpow_le_rpow_of_exponent_le (by norm_num)
          (by norm_num)).trans_eq (Real.rpow_one 2)) (by positivity))
    nlinarith [C.coe_nonneg]
  have h14 : (N : ℝ) ^ (1 / 4 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) = (N : ℝ) ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_add hN_pos]; congr 1; norm_num
  have hgt' : 12 * (C : ℝ) + 1 < c₀ * (N : ℝ) ^ (1 / 4 : ℝ) := by
    rw [div_lt_iff₀ hc₀_pos] at hN_gt; linarith
  have h12 : c₀ * (N : ℝ) ^ (1 / 2 : ℝ) ≤ 12 * (C : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) := by
    nlinarith [hlhs_ge, hrhs_le, hcomb]
  have hcontra : (12 * (C : ℝ) + 1) * (N : ℝ) ^ (1 / 4 : ℝ) < c₀ * (N : ℝ) ^ (1 / 2 : ℝ) := by
    rw [← h14]; nlinarith [Real.rpow_pos_of_pos hN_pos (1 / 4 : ℝ)]
  have hlt : 12 * (C : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) < (12 * (C : ℝ) + 1) * (N : ℝ) ^ (1 / 4 : ℝ) := by
    nlinarith [Real.rpow_pos_of_pos hN_pos (1 / 4 : ℝ)]
  linarith [h12, hcontra, hlt]

end TranslationPhaseCounterexample

end PaperLib.UnitAddTorus

end
