module

public import PaperLib.Analysis.HarmonicAnalysis.LocalMuckenhoupt.Basic

import Mathlib.Topology.MetricSpace.CoveringNumbers
import TauCeti.Analysis.SpecialFunctions.Pow.NNReal
import TauCeti.MeasureTheory.Covering.PackingNumber
import TauCeti.MeasureTheory.Covering.Vitali
import TauCeti.MeasureTheory.Integral.Average
import TauCeti.MeasureTheory.Integral.Marcinkiewicz.Basic

/-!
# Local Muckenhoupt Weighted Maximal Theory and Radius Self-Improvement

This module extends `PaperLib.Analysis.HarmonicAnalysis.LocalMuckenhoupt.Basic` with weighted
local doubling of `μ.withDensity w`, unweighted local weak-type $(1, 1)$ and strong-type $(p, p)$
Hardy–Littlewood maximal inequalities for locally doubling measures, Lerner's local pointwise
dual-maximal domination, local Muckenhoupt weighted weak-type $(p, p)$ and strong-type $(p, p)$
maximal inequalities for $w \in A_{p, \mathrm{loc}}(R)$ ($1 < p < \infty$), and the covering-chain
radius self-improvement theorem upgrading $A_{p, \mathrm{loc}}(R_1)$ to $A_{p, \mathrm{loc}}(R_2)$
on locally doubling spaces with bounded-length metric chains.

## Main declarations

* `MeasureTheory.IsLocallyDoublingWith.measure_closedBall_two_pow_mul_le`,
  `MeasureTheory.IsLocalMuckenhouptWeight.isLocallyDoublingWith_withDensity`: local dyadic
  iteration and weighted local closed-ball doubling of `μ.withDensity w`.
* `MeasureTheory.IsLocallyDoublingWith.truncatedUncenteredMaximalFunction_le`,
  `MeasureTheory.IsLocallyDoublingWith.mul_measure_lt_truncatedMaximalFunction_le`,
  `MeasureTheory.IsLocallyDoublingWith.mul_measure_lt_truncatedUncenteredMaximalFunction_le`,
  `MeasureTheory.IsLocallyDoublingWith.lintegral_rpow_truncatedUncenteredMaximalFunction_ennreal_le`
  and `MeasureTheory.IsLocallyDoublingWith.lintegral_rpow_truncatedUncenteredMaximalFunction_le`,
  `MeasureTheory.IsLocallyDoublingWith.lintegral_rpow_truncatedMaximalFunction_le`: unweighted
  local weak-type $(1, 1)$ and Marcinkiewicz strong-type $(p, p)$ maximal bounds for locally
  doubling measures.
* `MeasureTheory.truncatedUncenteredMaximalFunction_le_localMuckenhouptConst_mul_dual`: local
  Lerner pointwise dual-maximal domination.
* `MeasureTheory.localMuckenhouptMaximalBound`, `MeasureTheory.localMuckenhouptMaximalBound_def`,
  `MeasureTheory.localMuckenhouptMaximalBound_mono`,
  `MeasureTheory.localMuckenhouptMaximalBound_pos`,
  `MeasureTheory.rpow_mul_withDensity_lt_truncatedMaximalFunction_le`,
  `MeasureTheory.lintegral_rpow_truncatedUncenteredMaximalFunction_withDensity_le`,
  `MeasureTheory.lintegral_rpow_truncatedMaximalFunction_withDensity_le`,
  `MeasureTheory.exists_lintegral_rpow_truncatedMaximalFunction_withDensity_le`: local Muckenhoupt
  weighted weak-type $(p, p)$ and quantitative strong-type $(p, p)$ maximal inequalities.
* `MeasureTheory.IsLocallyDoublingWith.exists_finset_cover_ball`,
  `MeasureTheory.IsLocalMuckenhouptWeight.upgrade_radius`: uniform finite ball-covering bound from
  local doubling and the covering-chain radius self-improvement theorem
  $A_{p, \mathrm{loc}}(R_1) \Longrightarrow A_{p, \mathrm{loc}}(R_2)$.

## References

* A. K. Lerner, *An elementary approach to several results on the Hardy–Littlewood maximal
  operator*, Proc. Amer. Math. Soc. **136** (2008), 2829–2833.
* V. S. Rychkov, *Littlewood–Paley theory and function spaces with $A_p^{\mathrm{loc}}$ weights*,
  Math. Nachr. **224** (2001), 145–180.
-/

public section

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

namespace MeasureTheory

/-! ### 1. Local Dyadic Volume Iteration and Weighted Local Doubling -/

section LocalDoublingHelpers

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

private lemma ae_pos_lt_top_rpow_neg {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {w : α → ℝ≥0∞} (hw : ∀ᵐ x ∂μ, 0 < w x ∧ w x < ∞) {s : ℝ} (hs : 0 ≤ s) :
    ∀ᵐ x ∂μ, 0 < w x ^ (-s) ∧ w x ^ (-s) < ∞ :=
  hw.mono fun _ ⟨hx0, hxtop⟩ ↦ by
    rw [ENNReal.rpow_neg]
    exact ⟨ENNReal.inv_pos.mpr (ENNReal.rpow_ne_top_of_nonneg hs hxtop.ne),
      ENNReal.inv_lt_top.mpr (ENNReal.rpow_pos hx0 hxtop.ne)⟩

private lemma mul_rpow_sub_one_eq_rpow {a : ℝ≥0∞} (ha₀ : a ≠ 0) (ha_top : a ≠ ∞) (p : ℝ) :
    a * a ^ (p - 1) = a ^ p := by
  have h := (ENNReal.rpow_add (x := a) 1 (p - 1) ha₀ ha_top).symm
  rwa [ENNReal.rpow_one, add_sub_cancel] at h

private lemma lintegral_mul_le_Lp_mul_Lq_of_right_ae_pos_lt_top {α : Type*} [MeasurableSpace α]
    (ν : Measure α) {p q : ℝ} (hpq : p.HolderConjugate q) (f : α → ℝ≥0∞) {g : α → ℝ≥0∞}
    (hg : AEMeasurable g ν) (hg_pos : ∀ᵐ a ∂ν, 0 < g a ∧ g a < ∞) :
    ∫⁻ a, f a * g a ∂ν ≤ (∫⁻ a, f a ^ p ∂ν) ^ (1 / p) * (∫⁻ a, g a ^ q ∂ν) ^ (1 / q) := by
  obtain ⟨u, hum, hule, hueq⟩ := exists_measurable_le_lintegral_eq ν (fun a ↦ f a * g a)
  let f₀ : α → ℝ≥0∞ := fun a ↦ u a * (g a)⁻¹
  have h1 : ∫⁻ a, f a * g a ∂ν = ∫⁻ a, (f₀ * g) a ∂ν :=
    hueq.trans <| lintegral_congr_ae <| hg_pos.mono fun a ⟨ha0, hatop⟩ ↦ by
      dsimp [f₀]; rw [mul_assoc, ENNReal.inv_mul_cancel ha0.ne' hatop.ne, mul_one]
  have h2 : ∀ᵐ a ∂ν, f₀ a ^ p ≤ f a ^ p := hg_pos.mono fun a ⟨ha0, hatop⟩ ↦
    ENNReal.rpow_le_rpow ((mul_le_mul_left (hule a) _).trans_eq <| by
      rw [mul_assoc, ENNReal.mul_inv_cancel ha0.ne' hatop.ne, mul_one]) hpq.nonneg
  exact h1 ▸ (ENNReal.lintegral_mul_le_Lp_mul_Lq ν hpq (hum.aemeasurable.mul hg.inv) hg).trans
    (mul_le_mul_left (ENNReal.rpow_le_rpow (lintegral_mono_ae h2) (by positivity [hpq.pos])) _)

private lemma setLIntegral_ball_rpow_le_withDensity_mul_dual [OpensMeasurableSpace X]
    {μ : Measure X} {p : ℝ} (hp : 1 < p) {w : X → ℝ≥0∞} (hw_meas : AEMeasurable w μ)
    (hw_pos : ∀ᵐ y ∂μ, 0 < w y ∧ w y < ∞) (f : X → ℝ≥0∞) (x : X) (r : ℝ) :
    (∫⁻ y in ball x r, f y ∂μ) ^ p ≤
      (∫⁻ y in ball x r, f y ^ p ∂(μ.withDensity w)) *
        (∫⁻ y in ball x r, w y ^ (-(1 / (p - 1))) ∂μ) ^ (p - 1) := by
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hpq : p.HolderConjugate (p / (p - 1)) :=
    (Real.holderConjugate_iff_eq_conjExponent hp).mpr rfl
  let B := ball x r
  let g₁ : X → ℝ≥0∞ := fun y ↦ f y * w y ^ (1 / p)
  let g₂ : X → ℝ≥0∞ := fun y ↦ w y ^ (-(1 / p))
  have h1 : ∫⁻ y in B, f y ∂μ = ∫⁻ y in B, g₁ y * g₂ y ∂μ :=
    lintegral_congr_ae <| (ae_restrict_of_ae hw_pos).mono fun y ⟨hy0, hytop⟩ ↦ by
      dsimp [g₁, g₂]
      rw [mul_assoc, ← ENNReal.rpow_add _ _ hy0.ne' hytop.ne, add_neg_cancel, ENNReal.rpow_zero,
        mul_one]
  have hhold := lintegral_mul_le_Lp_mul_Lq_of_right_ae_pos_lt_top (μ.restrict B) hpq g₁
    (g := g₂) (hw_meas.restrict.pow_const _)
    (ae_restrict_of_ae (ae_pos_lt_top_rpow_neg hw_pos (s := 1 / p) (by positivity)))
  have hg₁p : ∫⁻ y in B, g₁ y ^ p ∂μ = ∫⁻ y in B, f y ^ p ∂(μ.withDensity w) := by
    rw [setLIntegral_withDensity_eq_setLIntegral_mul_non_measurable₀ μ hw_meas.restrict _
      measurableSet_ball (ae_restrict_of_ae (hw_pos.mono fun _ h ↦ h.2))]
    exact lintegral_congr_ae (.of_forall fun y ↦ by
      dsimp [g₁]; rw [ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le, ← ENNReal.rpow_mul,
        one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one, mul_comm])
  have hg₂q : ∀ y, g₂ y ^ (p / (p - 1)) = w y ^ (-(1 / (p - 1))) := fun y ↦ by
    dsimp [g₂]; rw [← ENNReal.rpow_mul]; congr 1; field_simp [hp_pos.ne', hp1.ne']
  exact (h1 ▸ ENNReal.rpow_le_rpow hhold hp_pos.le).trans_eq <| by
    simp_rw [hg₂q, one_div_div, hg₁p]
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
      one_div_mul_cancel hp_pos.ne', div_mul_cancel₀ _ hp_pos.ne', ENNReal.rpow_one]

/-- Local dyadic closed-ball iteration: if `IsLocallyDoublingWith D R μ`, `0 < r`, and
`2 ^ k * r ≤ 2 * R`, then `μ (closedBall x (2 ^ k * r)) ≤ D ^ k * μ (closedBall x r)`. -/
theorem IsLocallyDoublingWith.measure_closedBall_two_pow_mul_le {D : ℝ≥0} {R : ℝ} {μ : Measure X}
    (h : IsLocallyDoublingWith D R μ) (k : ℕ) (x : X) {r : ℝ} (hr : 0 < r)
    (hk : (2 : ℝ) ^ k * r ≤ 2 * R) :
    μ (closedBall x ((2 : ℝ) ^ k * r)) ≤ (D : ℝ≥0∞) ^ k * μ (closedBall x r) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hkr : (2 : ℝ) ^ k * r ≤ R := by
      have : (2 : ℝ) * ((2 : ℝ) ^ k * r) ≤ 2 * R := by rwa [← mul_assoc, ← pow_succ']
      linarith
    have hR : 0 < R := (mul_pos (by positivity) hr).trans_le hkr
    calc μ (closedBall x ((2 : ℝ) ^ (k + 1) * r))
      _ = μ (closedBall x (2 * ((2 : ℝ) ^ k * r))) := by rw [pow_succ', mul_assoc]
      _ ≤ (D : ℝ≥0∞) * μ (closedBall x ((2 : ℝ) ^ k * r)) := h x (by positivity) hkr
      _ ≤ (D : ℝ≥0∞) * ((D : ℝ≥0∞) ^ k * μ (closedBall x r)) :=
        mul_le_mul_right (ih (by linarith)) _
      _ = (D : ℝ≥0∞) ^ (k + 1) * μ (closedBall x r) := by rw [pow_succ', mul_assoc]

private lemma withDensity_ball_le_localMuckenhoupt_mul [OpensMeasurableSpace X]
    {D : ℝ≥0} {R : ℝ} {μ : Measure X} {p : ℝ} {w : X → ℝ≥0∞} (hp : 1 < p)
    (hw : IsLocalMuckenhouptWeight R μ p w) {x : X} {r : ℝ} (hr : 0 < r) (hrR : r ≤ R)
    (hB_pos : 0 < μ (ball x r)) (hB_top : μ (ball x r) ≠ ∞) {S : Set X} (hSm : MeasurableSet S)
    (hSB : S ⊆ ball x r) (hvol : μ (ball x r) ≤ (D : ℝ≥0∞) ^ 3 * μ S) :
    (μ.withDensity w) (ball x r) ≤
      localMuckenhouptConst R μ p w * (D : ℝ≥0∞) ^ (3 * p) * (μ.withDensity w) S := by
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hD_pos : 0 < D := by
    by_contra hD0; rw [not_lt, nonpos_iff_eq_zero] at hD0
    exact hB_pos.not_ge (by simpa [hD0] using hvol)
  have hD3_pos : (D : ℝ≥0∞) ^ 3 ≠ 0 := pow_ne_zero 3 (ENNReal.coe_ne_zero.mpr hD_pos.ne')
  have hD3_top : (D : ℝ≥0∞) ^ 3 ≠ ∞ := ENNReal.pow_ne_top ENNReal.coe_ne_top
  have hdiv : ((D : ℝ≥0∞) ^ 3)⁻¹ ≤ μ S / μ (ball x r) := by
    rw [ENNReal.le_div_iff_mul_le (Or.inl hB_pos.ne') (Or.inl hB_top)]
    exact (mul_le_mul_right hvol _).trans_eq <| by
      rw [← mul_assoc, ENNReal.inv_mul_cancel hD3_pos hD3_top, one_mul]
  have hratio : ((D : ℝ≥0∞) ^ (3 * p))⁻¹ ≤ (μ S / μ (ball x r)) ^ p := by
    rw [show (D : ℝ≥0∞) ^ (3 * p) = ((D : ℝ≥0∞) ^ 3) ^ p by
      rw [← ENNReal.rpow_ofNat, ← ENNReal.rpow_mul], ← ENNReal.inv_rpow]
    exact ENNReal.rpow_le_rpow hdiv hp_pos.le
  have hconc := (mul_le_mul_left hratio _).trans
    (hw.rpow_div_measure_mul_withDensity_ball_le hp hr hrR hB_pos hB_top hSm hSB)
  exact ((mul_le_mul_right hconc ((D : ℝ≥0∞) ^ (3 * p))).trans_eq (by ring)).trans_eq' <| by
    rw [← mul_assoc, ENNReal.mul_inv_cancel (ENNReal.rpow_pos (ENNReal.coe_pos.mpr hD_pos)
      ENNReal.coe_ne_top).ne' (ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.coe_ne_top),
      one_mul]

/-- Weighted local closed-ball doubling of `μ.withDensity w`: if
`IsLocallyDoublingWith D (2 * R) μ`, open balls of radius `0 < r ≤ 4 * R` have positive finite
`μ`-measure, `1 < p`, and `w ∈ A_{p, \mathrm{loc}}(4 * R)`, then `μ.withDensity w` is locally
doubling up to radius `R` with constant
`(localMuckenhouptConst (4 * R) μ p w).toNNReal * D ^ (3 * p)`. -/
theorem IsLocalMuckenhouptWeight.isLocallyDoublingWith_withDensity [OpensMeasurableSpace X]
    {D : ℝ≥0} {R : ℝ} {μ : Measure X} (hD : IsLocallyDoublingWith D (2 * R) μ)
    (hball : ∀ (x : X) {r : ℝ}, 0 < r → r ≤ 4 * R → 0 < μ (ball x r) ∧ μ (ball x r) < ∞)
    {p : ℝ} {w : X → ℝ≥0∞} (hw : IsLocalMuckenhouptWeight (4 * R) μ p w) (hp : 1 < p) :
    IsLocallyDoublingWith ((localMuckenhouptConst (4 * R) μ p w).toNNReal * D ^ (3 * p)) R
      (μ.withDensity w) := fun x r hr hrR ↦ by
  obtain ⟨hB4_pos, hB4_top⟩ := hball x (by positivity : 0 < 4 * r) (by linarith)
  have hvol : μ (ball x (4 * r)) ≤ (D : ℝ≥0∞) ^ 3 * μ (ball x r) :=
    (measure_mono ball_subset_closedBall).trans
      (hD.measure_closedBall_four_mul_le_ball x hr (by linarith))
  exact (measure_mono (closedBall_subset_ball (by linarith))).trans <|
    (withDensity_ball_le_localMuckenhoupt_mul hp hw (by positivity) (by linarith)
      hB4_pos hB4_top.ne measurableSet_ball (ball_subset_ball (by linarith : r ≤ 4 * r))
      hvol).trans <| by
      rw [ENNReal.coe_mul, ENNReal.coe_toNNReal hw.2.2.ne,
        ENNReal.coe_rpow_of_nonneg _ (by positivity)]
      exact mul_le_mul_right (measure_mono ball_subset_closedBall) _

end LocalDoublingHelpers

/-! ### 2. Unweighted Local Weak-Type `(1, 1)` and Strong-Type `(p, p)` Maximal Bounds -/

section UnweightedLocalMaximal

private lemma ofReal_marcinkiewicz_const_eq (p : ℝ) (A : ℝ≥0∞) :
    ENNReal.ofReal (p * (2 : ℝ)⁻¹ ^ (1 - p) / (p - 1)) * (ENNReal.ofReal (2 : ℝ)⁻¹⁻¹ * A) =
      ENNReal.ofReal (p * 2 ^ p / (p - 1)) * A := by
  rw [inv_inv, ENNReal.ofReal_ofNat, ENNReal.ofReal_mul_inv_two_rpow_div_mul_two_mul,
    show 2 * p * 2 ^ (p - 1) / (p - 1) = p * 2 ^ p / (p - 1) by
      rw [show 2 * p * 2 ^ (p - 1) = p * ((2 : ℝ) ^ (1 : ℝ) * 2 ^ (p - 1)) by simp; ring,
        ← Real.rpow_add zero_lt_two, add_sub_cancel]]

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- Pointwise centered–uncentered comparability for truncated maximal operators: if
`IsLocallyDoublingWith D (2 * R) μ`, then
`truncatedUncenteredMaximalFunction R μ f x ≤ D ^ 3 * truncatedMaximalFunction (2 * R) μ f x`. -/
theorem IsLocallyDoublingWith.truncatedUncenteredMaximalFunction_le {F : Type*} [ENorm F]
    {D : ℝ≥0} {R : ℝ} {μ : Measure X} (hD : IsLocallyDoublingWith D (2 * R) μ) (f : X → F)
    (x : X) :
    truncatedUncenteredMaximalFunction R μ f x ≤
      (D : ℝ≥0∞) ^ 3 * truncatedMaximalFunction (2 * R) μ f x := by
  refine MeasureTheory.truncatedUncenteredMaximalFunction_le fun z r hr hrR hx ↦ ?_
  rcases eq_or_ne (μ (ball z r)) 0 with h0 | h0
  · simp [setLAverage_eq, setLIntegral_measure_zero _ _ h0]
  rcases eq_or_ne (μ (ball z r)) ∞ with htop | htop
  · simp [setLAverage_eq, htop]
  have hsub₁ : ball z r ⊆ ball x (2 * r) := fun y hy ↦ by
    rw [mem_ball] at hx hy ⊢; linarith [dist_triangle y z x, dist_comm x z]
  have hsub₂ : ball x (2 * r) ⊆ closedBall z (4 * r) := fun y hy ↦ by
    rw [mem_ball] at hx hy; rw [mem_closedBall]; linarith [dist_triangle y x z]
  have hvol : μ (ball x (2 * r)) ≤ (D : ℝ≥0∞) ^ 3 * μ (ball z r) :=
    (measure_mono hsub₂).trans (hD.measure_closedBall_four_mul_le_ball z hr (by linarith))
  have h2r_top : μ (ball x (2 * r)) ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.coe_ne_top) htop) hvol
  exact (TauCeti.setLAverage_le_div_mul_setLAverage_of_subset hsub₁ h2r_top).trans <|
    mul_le_mul' (ENNReal.div_le_of_le_mul hvol)
      (setLAverage_le_truncatedMaximalFunction (2 * R) μ f x (by positivity) (by linarith))

section SeparableOpens

variable [TopologicalSpace.SeparableSpace X] [OpensMeasurableSpace X]

/-- Unweighted local weak-type `(1, 1)` maximal inequality for the truncated centered operator:
under `IsLocallyDoublingWith D (2 * R) μ`,
`t * μ {x | t < truncatedMaximalFunction R μ f x} ≤ D ^ 3 * ∫⁻ y, ‖f y‖ₑ ∂μ`. -/
theorem IsLocallyDoublingWith.mul_measure_lt_truncatedMaximalFunction_le {F : Type*} [ENorm F]
    {D : ℝ≥0} {R : ℝ} {μ : Measure X} (hD : IsLocallyDoublingWith D (2 * R) μ) (f : X → F)
    (t : ℝ≥0∞) :
    t * μ {x | t < truncatedMaximalFunction R μ f x} ≤ (D : ℝ≥0∞) ^ 3 * ∫⁻ y, ‖f y‖ₑ ∂μ := by
  have hD3_top : (D : ℝ≥0∞) ^ 3 ≠ ∞ := ENNReal.pow_ne_top ENNReal.coe_ne_top
  rw [← lintegral_const_mul' _ _ hD3_top]
  refine TauCeti.mul_measure_le_lintegral_of_forall_exists_ball (R := R) fun x hx ↦ ?_
  obtain ⟨r, hr, hrR, hlt⟩ := lt_truncatedMaximalFunction_iff.mp hx
  refine ⟨r, ⟨hr, hrR⟩, ?_⟩
  rw [setLAverage_eq] at hlt
  exact ((mul_le_mul_right (hD.measure_closedBall_four_mul_le_ball x hr (by linarith)) t).trans_eq
    (by ring)).trans <| (mul_le_mul_right (ENNReal.mul_lt_of_lt_div hlt).le _).trans_eq
      (lintegral_const_mul' _ _ hD3_top).symm

/-- Unweighted local weak-type `(1, 1)` maximal inequality for the truncated uncentered operator:
under `IsLocallyDoublingWith D (4 * R) μ`,
`t * μ {x | t < truncatedUncenteredMaximalFunction R μ f x} ≤ D ^ 6 * ∫⁻ y, ‖f y‖ₑ ∂μ`. -/
theorem IsLocallyDoublingWith.mul_measure_lt_truncatedUncenteredMaximalFunction_le {F : Type*}
    [ENorm F] {D : ℝ≥0} {R : ℝ} {μ : Measure X} (hD : IsLocallyDoublingWith D (4 * R) μ)
    (f : X → F) (t : ℝ≥0∞) :
    t * μ {x | t < truncatedUncenteredMaximalFunction R μ f x} ≤
      (D : ℝ≥0∞) ^ 6 * ∫⁻ y, ‖f y‖ₑ ∂μ := by
  have hD2 : IsLocallyDoublingWith D (2 * R) μ := by
    by_cases hR : 0 ≤ R <;>
      [exact hD.mono le_rfl (by linarith); exact fun _ _ hr hr2R ↦ by linarith]
  rcases eq_or_ne D 0 with rfl | hD0
  · have hempty : {x | t < truncatedUncenteredMaximalFunction R μ f x} = ∅ := by
      ext x; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
      exact ((hD2.truncatedUncenteredMaximalFunction_le f x).trans_eq (by simp)).trans zero_le
    simp [hempty]
  · let c3 : ℝ≥0∞ := (D : ℝ≥0∞) ^ 3
    have hc3_0 : c3 ≠ 0 := pow_ne_zero 3 (ENNReal.coe_ne_zero.mpr hD0)
    have hc3_top : c3 ≠ ∞ := ENNReal.pow_ne_top ENNReal.coe_ne_top
    have hsub : {x | t < truncatedUncenteredMaximalFunction R μ f x} ⊆
        {x | c3⁻¹ * t < truncatedMaximalFunction (2 * R) μ f x} := fun x hx ↦ by
      simp only [mem_ofPred_eq] at hx ⊢
      by_contra! hge
      exact (hx.trans_le (hD2.truncatedUncenteredMaximalFunction_le f x)).not_ge <|
        (mul_le_mul_right hge c3).trans_eq <| by
          rw [← mul_assoc, ENNReal.mul_inv_cancel hc3_0 hc3_top, one_mul]
    calc t * μ {x | t < truncatedUncenteredMaximalFunction R μ f x}
      _ = c3 * ((c3⁻¹ * t) * μ {x | t < truncatedUncenteredMaximalFunction R μ f x}) := by
        rw [← mul_assoc, ← mul_assoc, ENNReal.mul_inv_cancel hc3_0 hc3_top, one_mul]
      _ ≤ c3 * ((c3⁻¹ * t) * μ {x | c3⁻¹ * t < truncatedMaximalFunction (2 * R) μ f x}) :=
        mul_le_mul_right (mul_le_mul_right (measure_mono hsub) _) _
      _ ≤ c3 * (c3 * ∫⁻ y, ‖f y‖ₑ ∂μ) := mul_le_mul_right
        ((show IsLocallyDoublingWith D (2 * (2 * R)) μ from fun x _ hr hr2 ↦
          hD x hr (by linarith)).mul_measure_lt_truncatedMaximalFunction_le f (c3⁻¹ * t)) _
      _ = (D : ℝ≥0∞) ^ 6 * ∫⁻ y, ‖f y‖ₑ ∂μ := by dsimp [c3]; ring

/-- Unweighted local strong-type `(p, p)` maximal inequality (`1 < p < ∞`) for
`truncatedUncenteredMaximalFunction` applied to an `ℝ≥0∞`-valued almost everywhere measurable map
`g`, under `IsLocallyDoublingWith D (4 * R) μ`. -/
theorem IsLocallyDoublingWith.lintegral_rpow_truncatedUncenteredMaximalFunction_ennreal_le
    {D : ℝ≥0} {R : ℝ} {μ : Measure X} (hD : IsLocallyDoublingWith D (4 * R) μ) {g : X → ℝ≥0∞}
    (hg : AEMeasurable g μ) {p : ℝ} (hp : 1 < p) :
    ∫⁻ x, truncatedUncenteredMaximalFunction R μ g x ^ p ∂μ ≤
      ENNReal.ofReal (p * 2 ^ p / (p - 1)) * (D : ℝ≥0∞) ^ 6 * ∫⁻ x, g x ^ p ∂μ := by
  have hT := TauCeti.lintegral_rpow_le_of_mul_meas_lt_le_of_le_eLpNormEssSup
    (T := fun u : X → ℝ≥0∞ ↦ truncatedUncenteredMaximalFunction R μ u)
    (A := (D : ℝ≥0∞) ^ 6) (b := 1) (c := 2⁻¹) (d := 2⁻¹) hg
    (measurable_truncatedUncenteredMaximalFunction R μ g).aemeasurable hp
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun u₁ u₂ hu₁ _ ↦ .of_forall fun y ↦
      truncatedUncenteredMaximalFunction_add_le (by simpa only [eNorm_eq_self] using hu₁) y)
    (fun u _ s ↦ by
      simpa only [eNorm_eq_self] using hD.mul_measure_lt_truncatedUncenteredMaximalFunction_le u s)
    (fun u _ ↦ .of_forall fun y ↦ by
      simpa only [ENNReal.ofReal_one, one_mul] using
        truncatedUncenteredMaximalFunction_le_eLpNormEssSup R μ u y)
  rwa [ofReal_marcinkiewicz_const_eq,
    show (fun x ↦ ‖g x‖ₑ ^ p) = fun x ↦ g x ^ p by ext x; simp] at hT

/-- Unweighted local strong-type `(p, p)` maximal inequality (`1 < p < ∞`) for
`truncatedUncenteredMaximalFunction` on a separable opens-measurable locally doubling space. -/
theorem IsLocallyDoublingWith.lintegral_rpow_truncatedUncenteredMaximalFunction_le
    {F : Type*} [ENorm F] {D : ℝ≥0} {R : ℝ} {μ : Measure X}
    (hD : IsLocallyDoublingWith D (4 * R) μ) {f : X → F}
    (hf : AEMeasurable (fun x ↦ ‖f x‖ₑ) μ) {p : ℝ} (hp : 1 < p) :
    ∫⁻ x, truncatedUncenteredMaximalFunction R μ f x ^ p ∂μ ≤
      ENNReal.ofReal (p * 2 ^ p / (p - 1)) * (D : ℝ≥0∞) ^ 6 * ∫⁻ x, ‖f x‖ₑ ^ p ∂μ := by
  rw [← truncatedUncenteredMaximalFunction_enorm R μ f]
  exact hD.lintegral_rpow_truncatedUncenteredMaximalFunction_ennreal_le hf hp

/-- Unweighted local strong-type `(p, p)` maximal inequality (`1 < p < ∞`) for
`truncatedMaximalFunction` on a separable opens-measurable locally doubling space. -/
theorem IsLocallyDoublingWith.lintegral_rpow_truncatedMaximalFunction_le
    {F : Type*} [ENorm F] {D : ℝ≥0} {R : ℝ} {μ : Measure X}
    (hD : IsLocallyDoublingWith D (4 * R) μ) {f : X → F}
    (hf : AEMeasurable (fun x ↦ ‖f x‖ₑ) μ) {p : ℝ} (hp : 1 < p) :
    ∫⁻ x, truncatedMaximalFunction R μ f x ^ p ∂μ ≤
      ENNReal.ofReal (p * 2 ^ p / (p - 1)) * (D : ℝ≥0∞) ^ 6 * ∫⁻ x, ‖f x‖ₑ ^ p ∂μ :=
  (lintegral_mono fun x ↦ ENNReal.rpow_le_rpow
    (truncatedMaximalFunction_le_truncatedUncenteredMaximalFunction R μ f x)
    (zero_lt_one.trans hp).le).trans
    (hD.lintegral_rpow_truncatedUncenteredMaximalFunction_le hf hp)

end SeparableOpens

end UnweightedLocalMaximal

/-! ### 3. Local Lerner Pointwise Dual-Maximal Domination -/

section LocalLerner

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]

/-- **Local Lerner pointwise dual-maximal domination**: for `1 < p`, `w ∈ A_{p, \mathrm{loc}}(R)`,
dual weight `σ z = w z ^ (-(1 / (p - 1)))`, and any `g : X → ℝ≥0∞`, when open balls of radius
`0 < r ≤ R` have positive finite `μ`-measure, `truncatedUncenteredMaximalFunction R μ g x` is
bounded by `[w]_{A_{p,loc}(R)}^{1/(p-1)}` times the `(p - 1)`-st root of the `w dμ`-truncated
maximal function of `(M_{R, σ dμ}^u (g σ⁻¹))^{p - 1} w⁻¹`. -/
theorem truncatedUncenteredMaximalFunction_le_localMuckenhouptConst_mul_dual
    {R : ℝ} {μ : Measure X}
    (hball : ∀ (c : X) {r : ℝ}, 0 < r → r ≤ R → 0 < μ (ball c r) ∧ μ (ball c r) < ∞)
    {p : ℝ} (hp : 1 < p) {w : X → ℝ≥0∞} (hw : IsLocalMuckenhouptWeight R μ p w)
    (g : X → ℝ≥0∞) (x : X) :
    truncatedUncenteredMaximalFunction R μ g x ≤
      localMuckenhouptConst R μ p w ^ (1 / (p - 1)) *
        truncatedUncenteredMaximalFunction R (μ.withDensity w)
          (fun y ↦ truncatedUncenteredMaximalFunction R
            (μ.withDensity fun z ↦ w z ^ (-(1 / (p - 1))))
            (fun z ↦ g z * (w z ^ (-(1 / (p - 1))))⁻¹) y ^ (p - 1) * (w y)⁻¹) x ^
          (1 / (p - 1)) := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hpq : p.HolderConjugate (p / (p - 1)) :=
    (Real.holderConjugate_iff_eq_conjExponent hp).mpr rfl
  let σ : X → ℝ≥0∞ := fun z ↦ w z ^ (-(1 / (p - 1)))
  let ν : Measure X := μ.withDensity w
  let lam : Measure X := μ.withDensity σ
  let h : X → ℝ≥0∞ := fun y ↦
    truncatedUncenteredMaximalFunction R lam (fun z ↦ g z * (σ z)⁻¹) y ^ (p - 1) * (w y)⁻¹
  have hσ_wt : IsLocalMuckenhouptWeight R μ (p / (p - 1)) σ :=
    (isLocalMuckenhouptWeight_dual_iff hpq hw.1 hw.2.1).mpr hw
  refine truncatedUncenteredMaximalFunction_le fun c r hr hrR hx ↦ ?_
  obtain ⟨hB0, hBtop⟩ := hball c hr hrR
  let B := ball c r
  have hνBtop : ν B ≠ ∞ := (hw.withDensity_ball_lt_top hp hr hrR hBtop).ne
  have hlamBtop : lam B ≠ ∞ := (hσ_wt.withDensity_ball_lt_top hpq.symm.lt hr hrR hBtop).ne
  have hg_int : ∫⁻ z in B, g z ∂μ = ∫⁻ z in B, g z * (σ z)⁻¹ ∂lam := by
    rw [setLIntegral_withDensity_eq_setLIntegral_mul_non_measurable₀ μ hσ_wt.1.restrict _
      measurableSet_ball (ae_restrict_of_ae (hσ_wt.2.1.mono fun _ hs ↦ hs.2))]
    exact lintegral_congr_ae (ae_restrict_of_ae (hσ_wt.2.1.mono fun z ⟨hz0, hztop⟩ ↦ by
      dsimp; rw [mul_comm (σ z), mul_assoc, ENNReal.inv_mul_cancel hz0.ne' hztop.ne, mul_one]))
  let A_lam : ℝ≥0∞ := ⨍⁻ z in B, g z * (σ z)⁻¹ ∂lam
  have havg_g : ⨍⁻ z in B, g z ∂μ = (lam B / μ B) * A_lam := by
    rw [setLAverage_eq, hg_int, ← measure_mul_setLAverage _ hlamBtop,
      ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul]; ring
  have hμ_bound : μ B * A_lam ^ (p - 1) ≤ ν B * truncatedUncenteredMaximalFunction R ν h x := by
    have hh_int : ∫⁻ y in B, h y ∂ν = ∫⁻ y in B, truncatedUncenteredMaximalFunction R lam
        (fun z ↦ g z * (σ z)⁻¹) y ^ (p - 1) ∂μ := by
      rw [setLIntegral_withDensity_eq_setLIntegral_mul_non_measurable₀ μ hw.1.restrict _
        measurableSet_ball (ae_restrict_of_ae (hw.2.1.mono fun _ hs ↦ hs.2))]
      exact lintegral_congr_ae (ae_restrict_of_ae (hw.2.1.mono fun y ⟨hy0, hytop⟩ ↦ by
        dsimp [h]
        rw [mul_comm (w y), mul_assoc, ENNReal.inv_mul_cancel hy0.ne' hytop.ne, mul_one]))
    calc μ B * A_lam ^ (p - 1) = ∫⁻ _ in B, A_lam ^ (p - 1) ∂μ := by
          rw [setLIntegral_const, mul_comm]
      _ ≤ ∫⁻ y in B, h y ∂ν := hh_int.symm ▸ setLIntegral_mono' measurableSet_ball fun y hy ↦
          ENNReal.rpow_le_rpow (by simpa only [eNorm_eq_self] using
            setLAverage_le_truncatedUncenteredMaximalFunction R lam (fun z ↦ g z * (σ z)⁻¹) hrR hy)
            hp1.le
      _ = ν B * ⨍⁻ y in B, h y ∂ν := (measure_mul_setLAverage _ hνBtop).symm
      _ ≤ ν B * truncatedUncenteredMaximalFunction R ν h x := mul_le_mul_right
          (by simpa only [eNorm_eq_self] using
            setLAverage_le_truncatedUncenteredMaximalFunction R ν h hrR hx) (ν B)
  have hpow_bound : (⨍⁻ z in B, g z ∂μ) ^ (p - 1) ≤
      localMuckenhouptConst R μ p w * truncatedUncenteredMaximalFunction R ν h x := by
    have hAp_ball : (ν B / μ B) * (lam B / μ B) ^ (p - 1) ≤ localMuckenhouptConst R μ p w := by
      rw [show ν B = ∫⁻ y in B, w y ∂μ from withDensity_apply _ measurableSet_ball,
        show lam B = ∫⁻ y in B, σ y ∂μ from withDensity_apply _ measurableSet_ball,
        ← setLAverage_eq, ← setLAverage_eq]
      exact mul_rpow_setLAverage_le_localMuckenhouptConst R μ p w c hr hrR
    calc (⨍⁻ z in B, g z ∂μ) ^ (p - 1)
      _ = ((lam B / μ B) ^ (p - 1) * (μ B)⁻¹) * (μ B * A_lam ^ (p - 1)) := by
        rw [havg_g, ENNReal.mul_rpow_of_nonneg _ _ hp1.le,
          show ((lam B / μ B) ^ (p - 1) * (μ B)⁻¹) * (μ B * A_lam ^ (p - 1)) =
            ((μ B)⁻¹ * μ B) * ((lam B / μ B) ^ (p - 1) * A_lam ^ (p - 1)) by ring,
          ENNReal.inv_mul_cancel hB0.ne' hBtop.ne, one_mul]
      _ ≤ ((ν B / μ B) * (lam B / μ B) ^ (p - 1)) *
            truncatedUncenteredMaximalFunction R ν h x :=
        (mul_le_mul_right hμ_bound _).trans_eq <| by
          rw [show ν B / μ B = (μ B)⁻¹ * ν B from ENNReal.div_eq_inv_mul]; ring
      _ ≤ localMuckenhouptConst R μ p w * truncatedUncenteredMaximalFunction R ν h x :=
        mul_le_mul_left hAp_ball _
  exact ((ENNReal.rpow_le_rpow hpow_bound (by positivity)).trans_eq
    (ENNReal.mul_rpow_of_nonneg _ _ (by positivity))).trans_eq' <| by
      simp only [eNorm_eq_self]
      rw [← ENNReal.rpow_mul, mul_one_div_cancel hp1.ne', ENNReal.rpow_one]

end LocalLerner

/-! ### 4. Local Muckenhoupt Weighted Weak-Type and Strong-Type Maximal Inequalities -/

section WeightedLocalMaximal

/-- Quantitative strong-type `(p, p)` constant `localMuckenhouptMaximalBound D p κ` for the local
Muckenhoupt weighted maximal inequality at local doubling constant `D`, exponent `p`, and
$A_{p, \mathrm{loc}}$ bound `κ`. -/
@[expose]
noncomputable def localMuckenhouptMaximalBound (D : ℝ≥0) (p : ℝ) (κ : ℝ≥0) : ℝ≥0 :=
  if 1 < p then
    let q : ℝ := p / (p - 1)
    (Real.toNNReal (q * 2 ^ q / (q - 1)) * Real.toNNReal (p * 2 ^ p / (p - 1))) ^ (1 / p) *
      D ^ (18 * p / (p - 1)) * κ ^ (7 / (p - 1))
  else 0

/-- Definitional unfolding of `MeasureTheory.localMuckenhouptMaximalBound`. -/
theorem localMuckenhouptMaximalBound_def (D : ℝ≥0) (p : ℝ) (κ : ℝ≥0) :
    localMuckenhouptMaximalBound D p κ = if 1 < p then
      let q : ℝ := p / (p - 1)
      (Real.toNNReal (q * 2 ^ q / (q - 1)) * Real.toNNReal (p * 2 ^ p / (p - 1))) ^ (1 / p) *
        D ^ (18 * p / (p - 1)) * κ ^ (7 / (p - 1))
    else 0 := rfl

/-- Monotonicity of `localMuckenhouptMaximalBound D p` in the $A_{p, \mathrm{loc}}$ bound `κ`. -/
theorem localMuckenhouptMaximalBound_mono (D : ℝ≥0) (p : ℝ) :
    Monotone (localMuckenhouptMaximalBound D p) := fun _ _ hκ ↦ by
  rw [localMuckenhouptMaximalBound_def, localMuckenhouptMaximalBound_def]
  split_ifs with hp
  · have : 0 < p - 1 := sub_pos.mpr hp; dsimp only; gcongr
  · exact le_rfl

/-- Strict positivity of `localMuckenhouptMaximalBound D p κ` for `0 < D`, `1 < p`, and `0 < κ`. -/
theorem localMuckenhouptMaximalBound_pos {D : ℝ≥0} (hD : 0 < D) {p : ℝ} (hp : 1 < p) {κ : ℝ≥0}
    (hκ : 0 < κ) : 0 < localMuckenhouptMaximalBound D p κ := by
  rw [localMuckenhouptMaximalBound_def, ite_eq_left_iff.mpr fun hnp ↦ (hnp hp).elim]
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hq : 1 < p / (p - 1) := ((Real.holderConjugate_iff_eq_conjExponent hp).mpr rfl).symm.lt
  dsimp only
  exact mul_pos (mul_pos (NNReal.rpow_pos (mul_pos
    (Real.toNNReal_pos.mpr (div_pos (mul_pos (zero_lt_one.trans hq)
      (Real.rpow_pos_of_pos two_pos _)) (sub_pos.mpr hq)))
    (Real.toNNReal_pos.mpr (div_pos (mul_pos hp_pos (Real.rpow_pos_of_pos two_pos _)) hp1))))
    (NNReal.rpow_pos hD)) (NNReal.rpow_pos hκ)

private lemma localMuckenhouptMaximalBound_rpow_eq {D κ : ℝ≥0} {p : ℝ} (hp : 1 < p) :
    let q : ℝ := p / (p - 1)
    let m_q : ℝ≥0 := Real.toNNReal (q * 2 ^ q / (q - 1))
    let m_p : ℝ≥0 := Real.toNNReal (p * 2 ^ p / (p - 1))
    ((κ : ℝ≥0∞) ^ q * ((m_q : ℝ≥0∞) * ((κ * D ^ (3 * p) : ℝ≥0) : ℝ≥0∞) ^ 6) *
      ((m_p : ℝ≥0∞) * ((κ ^ (q - 1) * D ^ (3 * q) : ℝ≥0) : ℝ≥0∞) ^ 6)) =
      (localMuckenhouptMaximalBound D p κ : ℝ≥0∞) ^ p := by
  intro q m_q m_p
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hq_pos : 0 < q := div_pos hp_pos hp1
  rw [localMuckenhouptMaximalBound_def, ite_eq_left_iff.mpr fun hnp ↦ (hnp hp).elim]; dsimp only
  have hnn : (κ ^ q * (m_q * (κ * D ^ (3 * p)) ^ 6) * (m_p * (κ ^ (q - 1) * D ^ (3 * q)) ^ 6) :
      ℝ≥0) = ((m_q * m_p) ^ (1 / p) * D ^ (18 * p / (p - 1)) * κ ^ (7 / (p - 1))) ^ p := by
    rw [NNReal.mul_rpow, NNReal.mul_rpow, ← NNReal.rpow_mul, one_div_mul_cancel hp_pos.ne',
      NNReal.rpow_one, ← NNReal.rpow_mul, ← NNReal.rpow_mul, mul_pow, mul_pow,
      ← NNReal.rpow_natCast _ 6, ← NNReal.rpow_natCast _ 6, ← NNReal.rpow_natCast _ 6,
      ← NNReal.rpow_natCast _ 6, ← NNReal.rpow_mul, ← NNReal.rpow_mul, ← NNReal.rpow_mul]
    have hD_prod : D ^ (3 * p * (6 : ℕ)) * D ^ (3 * q * (6 : ℕ)) = D ^ (18 * p / (p - 1) * p) := by
      rw [← NNReal.rpow_add' (by positivity)]; congr 1; dsimp [q]; field_simp [hp1.ne']; ring
    have hκ_prod : κ ^ q * κ ^ (6 : ℝ) * κ ^ ((q - 1) * (6 : ℕ)) = κ ^ (7 / (p - 1) * p) := by
      have hq1 : 0 ≤ q - 1 := sub_nonneg.mpr
        ((Real.holderConjugate_iff_eq_conjExponent hp).mpr rfl).symm.lt.le
      rw [← NNReal.rpow_add' (by positivity), ← NNReal.rpow_add' (by positivity)]
      congr 1; dsimp [q]; field_simp [hp1.ne']; ring
    calc κ ^ q * (m_q * (κ ^ ((6 : ℕ) : ℝ) * D ^ (3 * p * (6 : ℕ)))) *
          (m_p * (κ ^ ((q - 1) * (6 : ℕ)) * D ^ (3 * q * (6 : ℕ))))
      _ = (m_q * m_p) * (D ^ (3 * p * (6 : ℕ)) * D ^ (3 * q * (6 : ℕ))) *
            (κ ^ q * κ ^ (6 : ℝ) * κ ^ ((q - 1) * (6 : ℕ))) := by push_cast; ring
      _ = _ := by rw [hD_prod, hκ_prod]
  simpa only [ENNReal.coe_mul, ENNReal.coe_pow, ENNReal.coe_rpow_of_nonneg _ hq_pos.le,
    ENNReal.coe_rpow_of_nonneg _ hp_pos.le] using congrArg ((↑) : ℝ≥0 → ℝ≥0∞) hnn

variable {X : Type*} [PseudoMetricSpace X] [TopologicalSpace.SeparableSpace X]
  [MeasurableSpace X] [OpensMeasurableSpace X]

/-- **Local Muckenhoupt weighted weak-type `(p, p)` maximal inequality**: under
`IsLocallyDoublingWith D (4 * R) μ`, positive finite ball measures up to `8 * R`, `1 < p`, and
`w ∈ A_{p, \mathrm{loc}}(8 * R)`, `t ^ p * (μ.withDensity w) {x | t < M_R f x}` is bounded by
`localMuckenhouptConst (8 * R) μ p w * D ^ (4 * p) * ∫⁻ x, ‖f x‖ₑ ^ p ∂(μ.withDensity w)`. -/
theorem rpow_mul_withDensity_lt_truncatedMaximalFunction_le
    {F : Type*} [ENorm F] {D : ℝ≥0} {R : ℝ} {μ : Measure X}
    (hD : IsLocallyDoublingWith D (4 * R) μ)
    (hball : ∀ (x : X) {r : ℝ}, 0 < r → r ≤ 8 * R → 0 < μ (ball x r) ∧ μ (ball x r) < ∞)
    {p : ℝ} (hp : 1 < p) {w : X → ℝ≥0∞} (hw : IsLocalMuckenhouptWeight (8 * R) μ p w)
    (f : X → F) (t : ℝ≥0∞) :
    t ^ p * (μ.withDensity w) {x | t < truncatedMaximalFunction R μ f x} ≤
      localMuckenhouptConst (8 * R) μ p w * (D : ℝ≥0∞) ^ (4 * p) *
        ∫⁻ x, ‖f x‖ₑ ^ p ∂(μ.withDensity w) := by
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  rcases eq_or_ne t ∞ with rfl | _
  · simp
  let ν : Measure X := μ.withDensity w
  let C_const : ℝ≥0∞ := localMuckenhouptConst (8 * R) μ p w * (D : ℝ≥0∞) ^ (4 * p)
  have hC_top : C_const ≠ ∞ :=
    ENNReal.mul_ne_top hw.2.2.ne (ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.coe_ne_top)
  rw [← lintegral_const_mul' _ _ hC_top]
  refine TauCeti.mul_measure_le_lintegral_of_forall_exists_ball (μ := ν) (ν := ν) (R := R)
    fun x hx ↦ ?_
  obtain ⟨r, hr, hrR, hlt⟩ := lt_truncatedMaximalFunction_iff.mp hx
  refine ⟨r, ⟨hr, hrR⟩, ?_⟩
  obtain ⟨hB0, hBtop⟩ := hball x hr (by linarith)
  obtain ⟨hB8_0, hB8_top⟩ := hball x (by positivity : 0 < 8 * r) (by linarith)
  have hvol8p : μ (ball x (8 * r)) ^ p ≤ (D : ℝ≥0∞) ^ (4 * p) * μ (ball x r) ^ p :=
    (ENNReal.rpow_le_rpow ((measure_mono ball_subset_closedBall).trans
      (hD.measure_closedBall_eight_mul_le_ball x hr (by linarith))) hp_pos.le).trans_eq <| by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le, ← ENNReal.rpow_ofNat, ← ENNReal.rpow_mul]
  rw [setLAverage_eq] at hlt
  have htBp : t ^ p * μ (ball x r) ^ p ≤ (∫⁻ y in ball x r, ‖f y‖ₑ ^ p ∂ν) *
      (∫⁻ y in ball x (8 * r), w y ^ (-(1 / (p - 1))) ∂μ) ^ (p - 1) :=
    (ENNReal.mul_rpow_of_nonneg t (μ (ball x r)) hp_pos.le).symm.trans_le <|
      (ENNReal.rpow_le_rpow (ENNReal.mul_lt_of_lt_div hlt).le hp_pos.le).trans <|
        (setLIntegral_ball_rpow_le_withDensity_mul_dual hp hw.1 hw.2.1 (fun y ↦ ‖f y‖ₑ) x r).trans
          (mul_le_mul_right (ENNReal.rpow_le_rpow
            (lintegral_mono_set (ball_subset_ball (by linarith))) hp1.le) _)
  have hBp_pos : μ (ball x r) ^ p ≠ 0 := (ENNReal.rpow_pos hB0 hBtop.ne).ne'
  have hBp_top : μ (ball x r) ^ p ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg hp_pos.le hBtop.ne
  rw [lintegral_const_mul' _ _ hC_top]
  calc t ^ p * ν (closedBall x (4 * r))
    _ ≤ ((μ (ball x r) ^ p)⁻¹ * (t ^ p * μ (ball x r) ^ p)) * ν (ball x (8 * r)) := by
      rw [mul_left_comm (μ (ball x r) ^ p)⁻¹, ENNReal.inv_mul_cancel hBp_pos hBp_top, mul_one]
      exact mul_le_mul_right (measure_mono (closedBall_subset_ball (by linarith))) _
    _ ≤ ((μ (ball x r) ^ p)⁻¹ * ((∫⁻ y in ball x r, ‖f y‖ₑ ^ p ∂ν) *
          (∫⁻ y in ball x (8 * r), w y ^ (-(1 / (p - 1))) ∂μ) ^ (p - 1))) * ν (ball x (8 * r)) :=
      mul_le_mul_left (mul_le_mul_right htBp _) _
    _ = ((μ (ball x r) ^ p)⁻¹ * μ (ball x (8 * r)) ^ p) *
          (((⨍⁻ y in ball x (8 * r), w y ∂μ) *
            (⨍⁻ y in ball x (8 * r), w y ^ (-(1 / (p - 1))) ∂μ) ^ (p - 1)) *
            ∫⁻ y in ball x r, ‖f y‖ₑ ^ p ∂ν) := by
      rw [show ν (ball x (8 * r)) = μ (ball x (8 * r)) * ⨍⁻ y in ball x (8 * r), w y ∂μ by
          rw [withDensity_apply _ measurableSet_ball, measure_mul_setLAverage _ hB8_top.ne],
        ← measure_mul_setLAverage (fun y ↦ w y ^ (-(1 / (p - 1)))) hB8_top.ne,
        ENNReal.mul_rpow_of_nonneg _ _ hp1.le,
        ← mul_rpow_sub_one_eq_rpow hB8_0.ne' hB8_top.ne p]; ring
    _ ≤ ((μ (ball x r) ^ p)⁻¹ * ((D : ℝ≥0∞) ^ (4 * p) * μ (ball x r) ^ p)) *
          (localMuckenhouptConst (8 * R) μ p w * ∫⁻ y in ball x r, ‖f y‖ₑ ^ p ∂ν) :=
      mul_le_mul (mul_le_mul_right hvol8p _) (mul_le_mul_left
        (mul_rpow_setLAverage_le_localMuckenhouptConst (8 * R) μ p w x
          (by positivity : 0 < 8 * r) (by linarith)) _) zero_le zero_le
    _ = C_const * ∫⁻ y in ball x r, ‖f y‖ₑ ^ p ∂ν := by
      dsimp [C_const]
      rw [mul_left_comm (μ (ball x r) ^ p)⁻¹, ENNReal.inv_mul_cancel hBp_pos hBp_top, mul_one]; ring

/-- **Local Muckenhoupt quantitative strong-type `(p, p)` maximal theorem** (uncentered operator):
on a separable opens-measurable pseudometric space with `0 < R`,
`IsLocallyDoublingWith D (8 * R) μ`, positive finite ball measures up to `16 * R`, `1 < p`,
`w ∈ A_{p, \mathrm{loc}}(16 * R)` with `localMuckenhouptConst (16 * R) μ p w ≤ κ`, and
`x ↦ ‖f x‖ₑ` `μ`-a.e. measurable,
`∫⁻ x, truncatedUncenteredMaximalFunction R μ f x ^ p ∂(μ.withDensity w) ≤
  (localMuckenhouptMaximalBound D p κ : ℝ≥0∞) ^ p * ∫⁻ x, ‖f x‖ₑ ^ p ∂(μ.withDensity w)`. -/
theorem lintegral_rpow_truncatedUncenteredMaximalFunction_withDensity_le
    {F : Type*} [ENorm F] {D : ℝ≥0} {R : ℝ} (hR : 0 < R) {μ : Measure X}
    (hD : IsLocallyDoublingWith D (8 * R) μ)
    (hball : ∀ (x : X) {r : ℝ}, 0 < r → r ≤ 16 * R → 0 < μ (ball x r) ∧ μ (ball x r) < ∞)
    {p : ℝ} (hp : 1 < p) {w : X → ℝ≥0∞} (hw : IsLocalMuckenhouptWeight (16 * R) μ p w)
    {κ : ℝ≥0} (hκ : localMuckenhouptConst (16 * R) μ p w ≤ κ) {f : X → F}
    (hf : AEMeasurable (fun x ↦ ‖f x‖ₑ) μ) :
    ∫⁻ x, truncatedUncenteredMaximalFunction R μ f x ^ p ∂(μ.withDensity w) ≤
      (localMuckenhouptMaximalBound D p κ : ℝ≥0∞) ^ p *
        ∫⁻ x, ‖f x‖ₑ ^ p ∂(μ.withDensity w) := by
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  let q : ℝ := p / (p - 1)
  have hpq : p.HolderConjugate q := (Real.holderConjugate_iff_eq_conjExponent hp).mpr rfl
  have hq : 1 < q := hpq.symm.lt
  have hq_pos : 0 < q := zero_lt_one.trans hq
  have hq1 : 0 < q - 1 := sub_pos.mpr hq
  let σ : X → ℝ≥0∞ := fun z ↦ w z ^ (-(1 / (p - 1)))
  let ν : Measure X := μ.withDensity w
  let lam : Measure X := μ.withDensity σ
  have hσ_wt : IsLocalMuckenhouptWeight (16 * R) μ q σ :=
    (isLocalMuckenhouptWeight_dual_iff hpq hw.1 hw.2.1).mpr hw
  have hσ_const : localMuckenhouptConst (16 * R) μ q σ ≤ (κ ^ (q - 1) : ℝ≥0) := by
    rw [localMuckenhouptConst_dual_eq hpq hw.2.1, ENNReal.coe_rpow_of_nonneg _ hq1.le]
    exact ENNReal.rpow_le_rpow hκ hq1.le
  have hD' : IsLocallyDoublingWith D (2 * (4 * R)) μ := by
    simpa only [show (2 : ℝ) * (4 * R) = 8 * R by ring] using hD
  have hball' : ∀ (x : X) {r : ℝ}, 0 < r → r ≤ 4 * (4 * R) → 0 < μ (ball x r) ∧ μ (ball x r) < ∞ :=
    fun x _ hr hr16 ↦ hball x hr (by linarith)
  have hw' : IsLocalMuckenhouptWeight (4 * (4 * R)) μ p w := by
    simpa only [show (4 : ℝ) * (4 * R) = 16 * R by ring] using hw
  have hσ' : IsLocalMuckenhouptWeight (4 * (4 * R)) μ q σ := by
    simpa only [show (4 : ℝ) * (4 * R) = 16 * R by ring] using hσ_wt
  have hD_ν : IsLocallyDoublingWith (κ * D ^ (3 * p)) (4 * R) ν :=
    (hw'.isLocallyDoublingWith_withDensity hD' hball' hp).mono
      (mul_le_mul_left (((ENNReal.toNNReal_le_toNNReal hw'.2.2.ne ENNReal.coe_ne_top).mpr
        (by simpa only [show (4 : ℝ) * (4 * R) = 16 * R by ring] using hκ)).trans_eq
        (ENNReal.toNNReal_coe κ)) _) le_rfl
  have hD_lam : IsLocallyDoublingWith (κ ^ (q - 1) * D ^ (3 * q)) (4 * R) lam :=
    (hσ'.isLocallyDoublingWith_withDensity hD' hball' hq).mono
      (mul_le_mul_left (((ENNReal.toNNReal_le_toNNReal hσ'.2.2.ne ENNReal.coe_ne_top).mpr
        (by simpa only [show (4 : ℝ) * (4 * R) = 16 * R by ring] using hσ_const)).trans_eq
        (ENNReal.toNNReal_coe (κ ^ (q - 1)))) _) le_rfl
  let g : X → ℝ≥0∞ := fun z ↦ ‖f z‖ₑ
  let u : X → ℝ≥0∞ := fun z ↦ g z * (σ z)⁻¹
  let h : X → ℝ≥0∞ := fun y ↦ truncatedUncenteredMaximalFunction R lam u y ^ (p - 1) * (w y)⁻¹
  have hu_meas : AEMeasurable u lam :=
    (hf.mul hσ_wt.1.inv).mono_ac (withDensity_absolutelyContinuous μ σ)
  have hh_meas : AEMeasurable h ν :=
    (((measurable_truncatedUncenteredMaximalFunction R lam u).pow_const (p - 1)).aemeasurable.mul
      hw.1.inv).mono_ac (withDensity_absolutelyContinuous μ w)
  have hlerner_p : ∀ x, truncatedUncenteredMaximalFunction R μ f x ^ p ≤
      (κ : ℝ≥0∞) ^ q * truncatedUncenteredMaximalFunction R ν h x ^ q := fun x ↦ by
    rw [← truncatedUncenteredMaximalFunction_enorm R μ f]
    have hκ_R : localMuckenhouptConst R μ p w ≤ κ :=
      (localMuckenhouptConst_mono_radius (by linarith) μ p w).trans hκ
    have hl := (truncatedUncenteredMaximalFunction_le_localMuckenhouptConst_mul_dual
      (fun c _ hr hrR ↦ hball c hr (by linarith)) hp (hw.mono_radius (by linarith)) g x).trans
      (mul_le_mul_left (ENNReal.rpow_le_rpow hκ_R (by positivity)) _)
    exact (ENNReal.rpow_le_rpow hl hp_pos.le).trans_eq <| by
      rw [ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
        show 1 / (p - 1) * p = q by dsimp [q]; ring]
  have hh_int : ∫⁻ y, h y ^ q ∂ν = ∫⁻ y, truncatedUncenteredMaximalFunction R lam u y ^ p ∂lam := by
    rw [lintegral_withDensity_eq_lintegral_mul_non_measurable₀ μ hw.1 (hw.2.1.mono fun _ s ↦ s.2),
      lintegral_withDensity_eq_lintegral_mul_non_measurable₀ μ hσ_wt.1
        (hσ_wt.2.1.mono fun _ s ↦ s.2)]
    refine lintegral_congr_ae (hw.2.1.mono fun y ⟨hy0, hytop⟩ ↦ ?_)
    dsimp [h, σ]
    rw [ENNReal.mul_rpow_of_nonneg _ _ hq_pos.le, ← ENNReal.rpow_mul, hpq.sub_one_mul_conj,
      ENNReal.inv_rpow, ← ENNReal.rpow_neg,
      show w y * (truncatedUncenteredMaximalFunction R lam u y ^ p * w y ^ (-q)) =
        (w y ^ (1 : ℝ) * w y ^ (-q)) * truncatedUncenteredMaximalFunction R lam u y ^ p by
          rw [ENNReal.rpow_one]; ring,
      ← ENNReal.rpow_add _ _ hy0.ne' hytop.ne,
      show (1 : ℝ) + -q = -(1 / (p - 1)) by dsimp [q]; field_simp [hp1.ne']; ring]
  have hu_int : ∫⁻ z, u z ^ p ∂lam = ∫⁻ z, g z ^ p ∂ν := by
    rw [lintegral_withDensity_eq_lintegral_mul_non_measurable₀ μ hσ_wt.1
        (hσ_wt.2.1.mono fun _ s ↦ s.2),
      lintegral_withDensity_eq_lintegral_mul_non_measurable₀ μ hw.1 (hw.2.1.mono fun _ s ↦ s.2)]
    exact lintegral_congr_ae (hw.2.1.mono fun z ⟨hz0, hztop⟩ ↦ by
      dsimp [u, σ]
      rw [ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le, ENNReal.inv_rpow, ← ENNReal.rpow_neg,
        ← ENNReal.rpow_mul,
        show w z ^ (-(1 / (p - 1))) * (g z ^ p * w z ^ (-(1 / (p - 1)) * -p)) =
          (w z ^ (-(1 / (p - 1))) * w z ^ (-(1 / (p - 1)) * -p)) * g z ^ p by ring,
        ← ENNReal.rpow_add _ _ hz0.ne' hztop.ne,
        show -(1 / (p - 1)) + -(1 / (p - 1)) * -p = 1 by field_simp [hp1.ne']; ring,
        ENNReal.rpow_one])
  have hstep1 := hD_ν.lintegral_rpow_truncatedUncenteredMaximalFunction_ennreal_le hh_meas hq
  have hstep2 := hD_lam.lintegral_rpow_truncatedUncenteredMaximalFunction_ennreal_le hu_meas hp
  simp only [ENNReal.ofReal] at hstep1 hstep2
  calc ∫⁻ x, truncatedUncenteredMaximalFunction R μ f x ^ p ∂ν
    _ ≤ (κ : ℝ≥0∞) ^ q * ∫⁻ x, truncatedUncenteredMaximalFunction R ν h x ^ q ∂ν :=
      (lintegral_mono hlerner_p).trans_eq
        (lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hq_pos.le ENNReal.coe_ne_top))
    _ ≤ (κ : ℝ≥0∞) ^ q * (((Real.toNNReal (q * 2 ^ q / (q - 1)) : ℝ≥0∞) *
          ((κ * D ^ (3 * p) : ℝ≥0) : ℝ≥0∞) ^ 6) *
          (((Real.toNNReal (p * 2 ^ p / (p - 1)) : ℝ≥0∞) *
            ((κ ^ (q - 1) * D ^ (3 * q) : ℝ≥0) : ℝ≥0∞) ^ 6) * ∫⁻ z, u z ^ p ∂lam)) :=
      mul_le_mul_right (hstep1.trans (mul_le_mul_right (hh_int ▸ hstep2) _)) _
    _ = (localMuckenhouptMaximalBound D p κ : ℝ≥0∞) ^ p * ∫⁻ z, g z ^ p ∂ν := by
      rw [hu_int, ← localMuckenhouptMaximalBound_rpow_eq (D := D) (κ := κ) hp]; ring

/-- **Local Muckenhoupt quantitative strong-type `(p, p)` maximal theorem** (centered operator):
under the same hypotheses as `lintegral_rpow_truncatedUncenteredMaximalFunction_withDensity_le`,
`∫⁻ x, truncatedMaximalFunction R μ f x ^ p ∂(μ.withDensity w) ≤
  (localMuckenhouptMaximalBound D p κ : ℝ≥0∞) ^ p * ∫⁻ x, ‖f x‖ₑ ^ p ∂(μ.withDensity w)`. -/
theorem lintegral_rpow_truncatedMaximalFunction_withDensity_le
    {F : Type*} [ENorm F] {D : ℝ≥0} {R : ℝ} (hR : 0 < R) {μ : Measure X}
    (hD : IsLocallyDoublingWith D (8 * R) μ)
    (hball : ∀ (x : X) {r : ℝ}, 0 < r → r ≤ 16 * R → 0 < μ (ball x r) ∧ μ (ball x r) < ∞)
    {p : ℝ} (hp : 1 < p) {w : X → ℝ≥0∞} (hw : IsLocalMuckenhouptWeight (16 * R) μ p w)
    {κ : ℝ≥0} (hκ : localMuckenhouptConst (16 * R) μ p w ≤ κ) {f : X → F}
    (hf : AEMeasurable (fun x ↦ ‖f x‖ₑ) μ) :
    ∫⁻ x, truncatedMaximalFunction R μ f x ^ p ∂(μ.withDensity w) ≤
      (localMuckenhouptMaximalBound D p κ : ℝ≥0∞) ^ p *
        ∫⁻ x, ‖f x‖ₑ ^ p ∂(μ.withDensity w) :=
  (lintegral_mono fun x ↦ ENNReal.rpow_le_rpow
    (truncatedMaximalFunction_le_truncatedUncenteredMaximalFunction R μ f x)
    (zero_lt_one.trans hp).le).trans
    (lintegral_rpow_truncatedUncenteredMaximalFunction_withDensity_le hR hD hball hp hw hκ hf)

/-- **Local Muckenhoupt weighted strong-type `(p, p)` maximal theorem** (existential bound-function
form for the truncated centered operator): for `0 < R`, `1 < p`, and
`IsLocallyDoublingWith D (8 * R) μ`, there exists a monotone strictly positive `K : ℝ≥0 → ℝ≥0` such
that every `w ∈ A_{p, \mathrm{loc}}(16 * R)` with `localMuckenhouptConst (16 * R) μ p w ≤ κ`
satisfies `∫⁻ x, truncatedMaximalFunction R μ f x ^ p ∂(μ.withDensity w) ≤
  (K κ : ℝ≥0∞) ^ p * ∫⁻ x, ‖f x‖ₑ ^ p ∂(μ.withDensity w)`. -/
theorem exists_lintegral_rpow_truncatedMaximalFunction_withDensity_le
    {F : Type*} [ENorm F] {D : ℝ≥0} {R : ℝ} (hR : 0 < R) {μ : Measure X}
    (hD : IsLocallyDoublingWith D (8 * R) μ)
    (hball : ∀ (x : X) {r : ℝ}, 0 < r → r ≤ 16 * R → 0 < μ (ball x r) ∧ μ (ball x r) < ∞)
    {p : ℝ} (hp : 1 < p) :
    ∃ K : ℝ≥0 → ℝ≥0, Monotone K ∧ (∀ κ : ℝ≥0, 0 < K κ) ∧
      ∀ {w : X → ℝ≥0∞}, IsLocalMuckenhouptWeight (16 * R) μ p w → ∀ {κ : ℝ≥0},
        localMuckenhouptConst (16 * R) μ p w ≤ κ → ∀ {f : X → F},
          AEMeasurable (fun x ↦ ‖f x‖ₑ) μ →
            ∫⁻ x, truncatedMaximalFunction R μ f x ^ p ∂(μ.withDensity w) ≤
              (K κ : ℝ≥0∞) ^ p * ∫⁻ x, ‖f x‖ₑ ^ p ∂(μ.withDensity w) :=
  ⟨fun κ ↦ localMuckenhouptMaximalBound D p κ + 1,
    fun _ _ h ↦ add_le_add_left (localMuckenhouptMaximalBound_mono D p h) 1,
    fun _ ↦ add_pos_of_nonneg_of_pos zero_le one_pos, fun hw _ hκ _ hf ↦
      (lintegral_rpow_truncatedMaximalFunction_withDensity_le hR hD hball hp hw hκ hf).trans
        (mul_le_mul_left (ENNReal.rpow_le_rpow (ENNReal.coe_le_coe.mpr le_self_add)
          (zero_lt_one.trans hp).le) _)⟩

end WeightedLocalMaximal

/-! ### 5. Uniform Ball Covering and Radius Self-Improvement for $A_{p, \mathrm{loc}}$ -/

section RadiusUpgrade

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]

/-- **Uniform finite ball covering from local doubling**: if `0 < r₀`, `0 < R`, `r₀ ≤ R`,
`IsLocallyDoublingWith D (4 * R) μ`, and open balls of radius `0 < ρ ≤ 4 * R` have positive finite
`μ`-measure, then there exists a uniform `N : ℕ` (independent of `x`) such that every `ball x R` is
covered by at most `N` open balls `ball y r₀` with centers `y ∈ ball x R`. -/
theorem IsLocallyDoublingWith.exists_finset_cover_ball {D : ℝ≥0} {r₀ R : ℝ} {μ : Measure X}
    (hr₀ : 0 < r₀) (hR : 0 < R) (hr₀R : r₀ ≤ R) (hD : IsLocallyDoublingWith D (4 * R) μ)
    (hball : ∀ (x : X) {ρ : ℝ}, 0 < ρ → ρ ≤ 4 * R → 0 < μ (ball x ρ) ∧ μ (ball x ρ) < ∞) :
    ∃ N : ℕ, ∀ x : X, ∃ s : Finset X, s.card ≤ N ∧ (∀ y ∈ s, y ∈ ball x R) ∧
      ball x R ⊆ ⋃ y ∈ s, ball y r₀ := by
  have hex : ∃ n : ℕ, 2 * R + r₀ ≤ (2 : ℝ) ^ n * (r₀ / 4) := by
    obtain ⟨k, hk⟩ := exists_nat_gt ((2 * R + r₀) / (r₀ / 4))
    have hk2 : (k : ℝ) < (2 : ℝ) ^ k := by exact_mod_cast Nat.lt_two_pow_self (n := k)
    exact ⟨k, by
      have := (div_lt_iff₀ (by positivity : (0 : ℝ) < r₀ / 4)).mp (hk.trans hk2); linarith⟩
  classical
  let m : ℕ := Nat.find hex
  have hm_ge : 2 * R + r₀ ≤ (2 : ℝ) ^ m * (r₀ / 4) := Nat.find_spec hex
  have hm_le : (2 : ℝ) ^ m * (r₀ / 4) ≤ 2 * (4 * R) := by
    cases hm : m with
    | zero => simp; linarith
    | succ n =>
      have hlt := Nat.find_min hex (lt_of_lt_of_eq (Nat.lt_succ_self n) hm.symm)
      push Not at hlt; rw [pow_succ', mul_assoc]; linarith
  let ε : ℝ≥0 := Real.toNNReal (r₀ / 2)
  have hε_eq : (ε : ℝ) = r₀ / 2 := Real.coe_toNNReal (r₀ / 2) (by positivity)
  refine ⟨Nat.ceil ((D : ℝ) ^ m), fun x ↦ ?_⟩
  let A : Set X := ball x R
  have hcthick : cthickening ((ε : ℝ) / 2) A ⊆ closedBall x (R + r₀ / 2) := fun z hz ↦ by
    have hinf : infEDist z A < ENNReal.ofReal (r₀ / 2) := (mem_cthickening_iff.mp hz).trans_lt
      ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by rw [hε_eq]; linarith))
    obtain ⟨w, hwA, hzw⟩ := infEDist_lt_iff.mp hinf
    rw [edist_dist, ENNReal.ofReal_lt_ofReal_iff (by positivity)] at hzw
    rw [mem_closedBall]; rw [mem_ball] at hwA; linarith [dist_triangle z w x]
  have hM_top : μ (closedBall x (R + r₀ / 2)) ≠ ∞ :=
    ne_top_of_le_ne_top (hball x (by positivity) (by linarith)).2.ne
      (measure_mono (closedBall_subset_ball (by linarith : R + r₀ / 2 < 2 * R)))
  have hM_pos : 0 < μ (closedBall x (R + r₀ / 2)) := (hball x hR (by linarith)).1.trans_le
    (measure_mono (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))))
  have hD_pos : 0 < D := by
    by_contra hD0; rw [not_lt, nonpos_iff_eq_zero] at hD0
    have h0 : μ (closedBall x (2 * R)) ≤ 0 := by simpa [hD0] using hD x hR (by linarith)
    exact (hball x hR (by linarith)).1.not_ge ((measure_mono (ball_subset_closedBall.trans
      (closedBall_subset_closedBall (by linarith)))).trans h0)
  have hDm_pos : (D : ℝ≥0∞) ^ m ≠ 0 := pow_ne_zero m (ENNReal.coe_ne_zero.mpr hD_pos.ne')
  have hDm_top : (D : ℝ≥0∞) ^ m ≠ ∞ := ENNReal.pow_ne_top ENNReal.coe_ne_top
  let lb : ℝ≥0∞ := ((D : ℝ≥0∞) ^ m)⁻¹ * μ (closedBall x (R + r₀ / 2))
  have hlb_pos : lb ≠ 0 := mul_ne_zero (ENNReal.inv_ne_zero.mpr hDm_top) hM_pos.ne'
  have hlb_le : ∀ y ∈ A, lb ≤ μ (closedBall y ((ε : ℝ) / 2)) := fun y hyA ↦ by
    have hsub : closedBall x (R + r₀ / 2) ⊆ closedBall y ((2 : ℝ) ^ m * (r₀ / 4)) := fun z hz ↦ by
      rw [mem_ball] at hyA; rw [mem_closedBall] at hz ⊢
      linarith [dist_triangle z x y, dist_comm x y]
    have hvol : μ (closedBall x (R + r₀ / 2)) ≤ (D : ℝ≥0∞) ^ m * μ (closedBall y ((ε : ℝ) / 2)) :=
      (measure_mono hsub).trans <| (hD.measure_closedBall_two_pow_mul_le m y (by positivity) hm_le
        ).trans_eq (by rw [hε_eq, show r₀ / 2 / 2 = r₀ / 4 by ring])
    exact (mul_le_mul_right hvol _).trans_eq <| by
      rw [← mul_assoc, ENNReal.inv_mul_cancel hDm_pos hDm_top, one_mul]
  obtain ⟨s, hsA, hscov, _, hscard⟩ := TauCeti.exists_finset_isCover_pairwiseDisjoint_closedBall
    hlb_le hlb_pos (ne_top_of_le_ne_top hM_top (measure_mono hcthick))
  have h1 : ((s.card : ℝ≥0) : ℝ≥0∞) ≤ ((D ^ m : ℝ≥0) : ℝ≥0∞) := by
    simpa using (ENNReal.mul_le_mul_iff_left hlb_pos
      (ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hDm_pos) hM_top)).mp <| by
        rw [show (D : ℝ≥0∞) ^ m * lb = μ (closedBall x (R + r₀ / 2)) by
          dsimp [lb]; rw [← mul_assoc, ENNReal.mul_inv_cancel hDm_pos hDm_top, one_mul]]
        exact hscard.trans (measure_mono hcthick)
  refine ⟨s, Nat.cast_le.mp (show (s.card : ℝ) ≤ Nat.ceil ((D : ℝ) ^ m) from
    (by exact_mod_cast ENNReal.coe_le_coe.mp h1 : (s.card : ℝ) ≤ (D : ℝ) ^ m).trans
      (Nat.le_ceil _)), fun y hy ↦ hsA hy, fun z hz ↦ ?_⟩
  obtain ⟨y, hy, hzy⟩ := hscov hz; rw [mem_iUnion₂]
  have hzy' : dist z y ≤ (ε : ℝ) := by
    simpa [edist_dist, ENNReal.ofReal_le_ofReal_iff (NNReal.coe_nonneg ε)] using hzy
  exact ⟨y, hy, mem_ball.mpr (by linarith)⟩

private lemma withDensity_ball_chain_le {R₁ : ℝ} {D : ℝ≥0} {μ : Measure X} {p : ℝ} {w : X → ℝ≥0∞}
    (hR₁ : 0 < R₁) (hp : 1 < p) (hD : IsLocallyDoublingWith D R₁ μ)
    (hball : ∀ (x : X) {ρ : ℝ}, 0 < ρ → ρ ≤ R₁ → 0 < μ (ball x ρ) ∧ μ (ball x ρ) < ∞)
    (hw : IsLocalMuckenhouptWeight R₁ μ p w) {k : ℕ} {γ : ℕ → X}
    (hγ : ∀ i < k, dist (γ i) (γ (i + 1)) < R₁ / 4) :
    (μ.withDensity w) (ball (γ k) (R₁ / 2)) ≤
      (localMuckenhouptConst R₁ μ p w * (D : ℝ≥0∞) ^ (3 * p)) ^ k *
        (μ.withDensity w) (ball (γ 0) (R₁ / 2)) := by
  let c : ℝ≥0∞ := localMuckenhouptConst R₁ μ p w * (D : ℝ≥0∞) ^ (3 * p)
  change (μ.withDensity w) (ball (γ k) (R₁ / 2)) ≤ c ^ k * (μ.withDensity w) (ball (γ 0) (R₁ / 2))
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨hB1_pos, hB1_top⟩ := hball (γ k) hR₁ le_rfl
    have hvol : μ (ball (γ k) R₁) ≤ (D : ℝ≥0∞) ^ 3 * μ (ball (γ k) (R₁ / 4)) := by
      have h4 := hD.measure_closedBall_four_mul_le_ball (γ k) (by positivity : 0 < R₁ / 4)
        (by linarith)
      rw [show (4 : ℝ) * (R₁ / 4) = R₁ by ring] at h4
      exact (measure_mono ball_subset_closedBall).trans h4
    have hsub_b : ball (γ (k + 1)) (R₁ / 2) ⊆ ball (γ k) R₁ := fun z hz ↦ by
      rw [mem_ball] at hz ⊢
      linarith [dist_triangle z (γ (k + 1)) (γ k), dist_comm (γ k) (γ (k + 1)),
        hγ k (Nat.lt_succ_self k)]
    have hstep : (μ.withDensity w) (ball (γ (k + 1)) (R₁ / 2)) ≤
        c * (μ.withDensity w) (ball (γ k) (R₁ / 2)) :=
      (measure_mono hsub_b).trans <|
        (withDensity_ball_le_localMuckenhoupt_mul hp hw hR₁ le_rfl hB1_pos hB1_top.ne
          measurableSet_ball (ball_subset_ball (by linarith : R₁ / 4 ≤ R₁)) hvol).trans
          (mul_le_mul_right (measure_mono (ball_subset_ball (by linarith))) c)
    exact (hstep.trans (mul_le_mul_right (ih fun i hi ↦ hγ i (hi.trans (Nat.lt_succ_self k))) c)
      ).trans_eq (by dsimp [c]; ring)

private lemma setLAverage_ball_le_of_cover_chain {D : ℝ≥0} {R₁ R₂ : ℝ} {K N : ℕ} {μ : Measure X}
    {p : ℝ} {w : X → ℝ≥0∞} (hR₁ : 0 < R₁) (hp : 1 < p) (hD1 : IsLocallyDoublingWith D R₁ μ)
    (hball1 : ∀ (x : X) {ρ : ℝ}, 0 < ρ → ρ ≤ R₁ → 0 < μ (ball x ρ) ∧ μ (ball x ρ) < ∞)
    (hw : IsLocalMuckenhouptWeight R₁ μ p w)
    (hchain : ∀ (x y : X), dist x y < R₂ →
      ∃ (k : ℕ) (γ : ℕ → X), k ≤ K ∧ γ 0 = x ∧ γ k = y ∧
        ∀ i < k, dist (γ i) (γ (i + 1)) < R₁ / 4)
    {x : X} {r : ℝ} (hr1 : R₁ < r) (hrR₂ : r ≤ R₂) {s : Finset X} (hscard : s.card ≤ N)
    (hs_mem : ∀ y ∈ s, y ∈ ball x R₂) (hs_cov : ball x R₂ ⊆ ⋃ y ∈ s, ball y (R₁ / 2)) :
    ⨍⁻ y in ball x r, w y ∂μ ≤
      ((N : ℝ≥0∞) * max 1 (localMuckenhouptConst R₁ μ p w * (D : ℝ≥0∞) ^ (3 * p)) ^ K) *
        ⨍⁻ y in ball x (R₁ / 2), w y ∂μ := by
  let C_w : ℝ≥0∞ := max 1 (localMuckenhouptConst R₁ μ p w * (D : ℝ≥0∞) ^ (3 * p))
  have hw_y : ∀ y ∈ s, (μ.withDensity w) (ball y (R₁ / 2)) ≤
      C_w ^ K * (μ.withDensity w) (ball x (R₁ / 2)) := fun y hy ↦ by
    obtain ⟨k, γ, hkK, hγ0, hγk, hγstep⟩ :=
      hchain x y (by simpa [mem_ball, dist_comm] using hs_mem y hy)
    have hch := withDensity_ball_chain_le hR₁ hp hD1 hball1 hw hγstep
    rw [hγ0, hγk] at hch
    exact hch.trans <| (mul_le_mul_left (pow_le_pow_left' (le_max_right _ _) k) _).trans
      (mul_le_mul_left (pow_le_pow_right₀ (le_max_left _ _) hkK) _)
  have hw_sum : (μ.withDensity w) (ball x r) ≤
      (N : ℝ≥0∞) * C_w ^ K * (μ.withDensity w) (ball x (R₁ / 2)) :=
    (measure_mono ((ball_subset_ball hrR₂).trans hs_cov)).trans <|
      (measure_biUnion_finset_le s _).trans <| (Finset.sum_le_sum hw_y).trans <| by
        rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]
        exact mul_le_mul_left (Nat.cast_le.mpr hscard) _
  rw [setLAverage_eq, setLAverage_eq, ← withDensity_apply w measurableSet_ball,
    ← withDensity_apply w measurableSet_ball, ← mul_div_assoc]
  exact (ENNReal.div_le_div_right hw_sum _).trans
    (ENNReal.div_le_div_left (measure_mono (ball_subset_ball (by linarith))) _)

/-- **Covering-chain radius self-improvement theorem for $A_{p, \mathrm{loc}}$**: on a locally
doubling pseudometric measure space (`IsLocallyDoublingWith D (4 * R₂) μ`) with positive finite
open ball measures up to `4 * R₂`, if every pair of points at distance `< R₂` can be joined by a
chain of at most `K` steps of length `< R₁ / 4` (`0 < R₁ ≤ R₂`), then every
`w ∈ A_{p, \mathrm{loc}}(R₁)` (`1 < p`) automatically belongs to `A_{p, \mathrm{loc}}(R₂)`. -/
theorem IsLocalMuckenhouptWeight.upgrade_radius {D : ℝ≥0} {R₁ R₂ : ℝ} {K : ℕ} {μ : Measure X}
    {p : ℝ} {w : X → ℝ≥0∞} (hR₁ : 0 < R₁) (hR₁₂ : R₁ ≤ R₂) (hp : 1 < p)
    (hD : IsLocallyDoublingWith D (4 * R₂) μ)
    (hball : ∀ (x : X) {ρ : ℝ}, 0 < ρ → ρ ≤ 4 * R₂ → 0 < μ (ball x ρ) ∧ μ (ball x ρ) < ∞)
    (hchain : ∀ (x y : X), dist x y < R₂ →
      ∃ (k : ℕ) (γ : ℕ → X), k ≤ K ∧ γ 0 = x ∧ γ k = y ∧
        ∀ i < k, dist (γ i) (γ (i + 1)) < R₁ / 4)
    (hw : IsLocalMuckenhouptWeight R₁ μ p w) :
    IsLocalMuckenhouptWeight R₂ μ p w := by
  have hR₂ : 0 < R₂ := hR₁.trans_le hR₁₂; have hp1 : 0 < p - 1 := sub_pos.mpr hp
  let q : ℝ := p / (p - 1)
  have hpq : p.HolderConjugate q := (Real.holderConjugate_iff_eq_conjExponent hp).mpr rfl
  let σ : X → ℝ≥0∞ := fun z ↦ w z ^ (-(1 / (p - 1)))
  have hσ_wt : IsLocalMuckenhouptWeight R₁ μ q σ :=
    (isLocalMuckenhouptWeight_dual_iff hpq hw.1 hw.2.1).mpr hw
  obtain ⟨N, hcov⟩ := hD.exists_finset_cover_ball (r₀ := R₁ / 2) (by positivity) hR₂ (by linarith)
    hball
  let C_w : ℝ≥0∞ := max 1 (localMuckenhouptConst R₁ μ p w * (D : ℝ≥0∞) ^ (3 * p))
  let C_σ : ℝ≥0∞ := max 1 (localMuckenhouptConst R₁ μ q σ * (D : ℝ≥0∞) ^ (3 * q))
  have hCw_top : C_w ≠ ∞ := (max_lt ENNReal.one_lt_top (ENNReal.mul_lt_top hw.2.2
    (ENNReal.rpow_lt_top_of_nonneg (by positivity) ENNReal.coe_ne_top))).ne
  have hCσ_top : C_σ ≠ ∞ := (max_lt ENNReal.one_lt_top (ENNReal.mul_lt_top hσ_wt.2.2
    (ENNReal.rpow_lt_top_of_nonneg (by positivity) ENNReal.coe_ne_top))).ne
  let B_const : ℝ≥0∞ := max (localMuckenhouptConst R₁ μ p w)
    (((N : ℝ≥0∞) * C_w ^ K) * ((N : ℝ≥0∞) * C_σ ^ K) ^ (p - 1) * localMuckenhouptConst R₁ μ p w)
  have hB_lt : B_const < ∞ := max_lt hw.2.2 (ENNReal.mul_lt_top (ENNReal.mul_lt_top
    (ENNReal.mul_lt_top (ENNReal.natCast_ne_top N).lt_top (ENNReal.pow_lt_top hCw_top.lt_top))
    (ENNReal.rpow_lt_top_of_nonneg hp1.le
      (ENNReal.mul_ne_top (ENNReal.natCast_ne_top N) (ENNReal.pow_ne_top hCσ_top)))) hw.2.2)
  refine ⟨hw.1, hw.2.1, (localMuckenhouptConst_le_iff.mpr fun x r hr hrR₂ ↦ ?_).trans_lt hB_lt⟩
  rcases le_or_gt r R₁ with hr1 | hr1
  · exact (mul_rpow_setLAverage_le_localMuckenhouptConst R₁ μ p w x hr hr1).trans (le_max_left _ _)
  · obtain ⟨s, hscard, hs_mem, hs_cov⟩ := hcov x
    have hD1 : IsLocallyDoublingWith D R₁ μ := hD.mono le_rfl (by linarith)
    have hball1 : ∀ (y : X) {ρ : ℝ}, 0 < ρ → ρ ≤ R₁ → 0 < μ (ball y ρ) ∧ μ (ball y ρ) < ∞ :=
      fun y _ hρ hρ1 ↦ hball y hρ (by linarith)
    have havg_w := setLAverage_ball_le_of_cover_chain hR₁ hp hD1 hball1 hw hchain hr1 hrR₂
      hscard hs_mem hs_cov
    have havg_σ := setLAverage_ball_le_of_cover_chain hR₁ hpq.symm.lt hD1 hball1 hσ_wt hchain hr1
      hrR₂ hscard hs_mem hs_cov
    have hAp_half := mul_rpow_setLAverage_le_localMuckenhouptConst R₁ μ p w x
      (by positivity : 0 < R₁ / 2) (by linarith)
    exact ((mul_le_mul havg_w (ENNReal.rpow_le_rpow havg_σ hp1.le) zero_le zero_le).trans_eq
      (by rw [ENNReal.mul_rpow_of_nonneg _ _ hp1.le]; ring)).trans
      ((mul_le_mul_right hAp_half _).trans (le_max_right _ _))

end RadiusUpgrade

end MeasureTheory

end
