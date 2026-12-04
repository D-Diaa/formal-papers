/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.NonlinearPotentialPDE.CapacityCutoffs
public import PaperLib.Analysis.NonlinearPotentialPDE.GradientConvergence

import PaperLib.MeasureTheory.Function.VitaliConvergence

/-!
# Smooth Ramp Cutoffs, Exact Tail Identities, and Renormalized Energy Testing

This module develops the smooth ramp test-function machinery, exact renormalized tail balance
identities, and asymptotic transition-layer energy bounds used in the Dal Maso–Murat–Orsina–Prignet
renormalized stability proof.

## Main declarations

* `TauCeti.PDE.rampPos`, `TauCeti.PDE.rampNeg`, `TauCeti.PDE.bumpPlateau` (with unfolding lemmas
  `rampPos_def`, `rampNeg_def`, `bumpPlateau_def`, properties `rampPos_props`, `rampNeg_props`,
  `bumpPlateau_props`, `exists_deriv_rampPos_bound`, and `@[simp]` lemmas `rampNeg_neg`,
  `bumpPlateau_neg`, `rampPos_zero`, `rampNeg_zero`, `bumpPlateau_zero`): smooth `C^1` transition
  ramps and plateau cutoffs with explicit `O(1 / M)` derivative bounds.
* `TauCeti.PDE.renorm_tail_pos_eq`: exact positive-tail renormalized identity pairing
  `h(T_{M₀}(u)) ψ` against a signed renormalized $p$-Laplace solution as `R → ∞`.
* `TauCeti.PDE.eventually_integral_deriv_rampPos_le`,
  `TauCeti.PDE.eventually_integral_deriv_rampNeg_le`: asymptotic upper bounds controlling the
  positive and negative transition-layer gradient energies by twice the singular limit measures
  `μsPos` and `μsNeg`.
-/

public section
noncomputable section

open Bornology Filter Function MeasureTheory Metric Module Set TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace NNReal Topology

namespace TauCeti.PDE

open PaperLib.Analysis.NonlinearPotentialPDE PaperLib.MeasureTheory

/-! ### 1. Smooth Ramp and Plateau Cutoffs -/

section SmoothRamps

/-- Smooth increasing ramp `t ↦ Real.smoothTransition ((t - M) / M)`, vanishing on `(-∞, M]` and
identically `1` on `[2 * M, ∞)` for `M > 0`. -/
def rampPos (M t : ℝ) : ℝ := Real.smoothTransition ((t - M) / M)

/-- Sign-reversed smooth ramp `t ↦ rampPos M (-t)`, vanishing on `[-M, ∞)` and identically `1` on
`(-∞, -2 * M]` for `M > 0`. -/
def rampNeg (M t : ℝ) : ℝ := rampPos M (-t)

/-- Smooth compactly supported plateau `t ↦ 1 - rampPos M t - rampNeg M t`, identically `1` on
`[-M, M]` and `0` on `{t | 2 * M ≤ |t|}` for `M > 0`. -/
def bumpPlateau (M t : ℝ) : ℝ := 1 - rampPos M t - rampNeg M t

/-- Definitional unfolding of `rampPos`. -/
theorem rampPos_def (M t : ℝ) : rampPos M t = Real.smoothTransition ((t - M) / M) := by rfl

/-- Definitional unfolding of `rampNeg`. -/
theorem rampNeg_def (M t : ℝ) : rampNeg M t = rampPos M (-t) := by rfl

/-- Definitional unfolding of `bumpPlateau`. -/
theorem bumpPlateau_def (M t : ℝ) : bumpPlateau M t = 1 - rampPos M t - rampNeg M t := by rfl

private lemma deriv_smoothTransition_eq_zero_of_nonpos {t : ℝ} (ht : t ≤ 0) :
    deriv Real.smoothTransition t = 0 := by
  rcases lt_or_eq_of_le ht with hlt | rfl
  · refine (EventuallyEq.deriv_eq
      (eventually_of_mem (Iio_mem_nhds hlt) fun s hs ↦
        Real.smoothTransition.zero_of_nonpos (le_of_lt hs))).trans (deriv_const t (0 : ℝ))
  · have hcd : ContDiff ℝ (⊤ : ℕ∞) Real.smoothTransition := Real.smoothTransition.contDiff
    have hcont : Continuous (deriv Real.smoothTransition) := hcd.continuous_deriv (by simp)
    have hlim : Tendsto (deriv Real.smoothTransition) (𝓝[<] (0 : ℝ))
        (𝓝 (deriv Real.smoothTransition 0)) :=
      hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hev : deriv Real.smoothTransition =ᶠ[𝓝[<] (0 : ℝ)] fun _ ↦ (0 : ℝ) := by
      filter_upwards [self_mem_nhdsWithin] with s (hs : s < 0)
      exact (EventuallyEq.deriv_eq
        (eventually_of_mem (Iio_mem_nhds hs) fun r hr ↦
          Real.smoothTransition.zero_of_nonpos (le_of_lt hr))).trans (deriv_const s (0 : ℝ))
    exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr' hev.symm)

private lemma deriv_smoothTransition_eq_zero_of_one_le {t : ℝ} (ht : 1 ≤ t) :
    deriv Real.smoothTransition t = 0 := by
  rcases lt_or_eq_of_le ht with hgt | rfl
  · refine (EventuallyEq.deriv_eq
      (eventually_of_mem (Ioi_mem_nhds hgt) fun s hs ↦
        Real.smoothTransition.one_of_one_le (le_of_lt hs))).trans (deriv_const t (1 : ℝ))
  · have hcd : ContDiff ℝ (⊤ : ℕ∞) Real.smoothTransition := Real.smoothTransition.contDiff
    have hcont : Continuous (deriv Real.smoothTransition) := hcd.continuous_deriv (by simp)
    have hlim : Tendsto (deriv Real.smoothTransition) (𝓝[>] (1 : ℝ))
        (𝓝 (deriv Real.smoothTransition 1)) :=
      hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hev : deriv Real.smoothTransition =ᶠ[𝓝[>] (1 : ℝ)] fun _ ↦ (0 : ℝ) := by
      filter_upwards [self_mem_nhdsWithin] with s (hs : 1 < s)
      exact (EventuallyEq.deriv_eq
        (eventually_of_mem (Ioi_mem_nhds hs) fun r hr ↦
          Real.smoothTransition.one_of_one_le (le_of_lt hr))).trans (deriv_const s (1 : ℝ))
    exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr' hev.symm)

/-- Smoothness, range, support, and derivative formula for `rampPos M` when `M > 0`. -/
theorem rampPos_props {M : ℝ} (hM : 0 < M) :
    ContDiff ℝ 1 (rampPos M) ∧
    (∀ t : ℝ, 0 ≤ rampPos M t ∧ rampPos M t ≤ 1) ∧
    (∀ t : ℝ, t ≤ M → rampPos M t = 0) ∧
    (∀ t : ℝ, 2 * M ≤ t → rampPos M t = 1) ∧
    (∀ t : ℝ, deriv (rampPos M) t = M⁻¹ * deriv Real.smoothTransition ((t - M) / M)) := by
  have hcd_top : ContDiff ℝ (⊤ : ℕ∞) Real.smoothTransition := Real.smoothTransition.contDiff
  have hcd_st : ContDiff ℝ 1 Real.smoothTransition := hcd_top.of_le (by simp)
  have haff : ContDiff ℝ 1 (fun t : ℝ ↦ (t - M) / M) :=
    (contDiff_id.sub contDiff_const).div_const M
  refine ⟨hcd_st.comp haff,
    fun t ↦ ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩,
    fun t ht ↦ Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith)
      hM.le),
    fun t ht ↦ Real.smoothTransition.one_of_one_le ((one_le_div hM).mpr (by linarith)),
    fun t ↦ ?_⟩
  have h1 : HasDerivAt (fun s : ℝ ↦ (s - M) / M) (1 / M) t :=
    ((hasDerivAt_id t).sub_const M).div_const M
  have h2 : HasDerivAt Real.smoothTransition
      (deriv Real.smoothTransition ((t - M) / M)) ((t - M) / M) :=
    (hcd_st.differentiable one_ne_zero ((t - M) / M)).hasDerivAt
  have hcomp : HasDerivAt (rampPos M) (deriv Real.smoothTransition ((t - M) / M) * (1 / M)) t :=
    h2.comp t h1
  rw [hcomp.deriv]
  ring

/-- Derivative sign, support, and uniform `O(1/M)` bound for `rampPos M`. -/
theorem exists_deriv_rampPos_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ {M : ℝ}, 0 < M → ∀ t : ℝ,
      0 ≤ deriv (rampPos M) t ∧ deriv (rampPos M) t ≤ C / M ∧
      (t ≤ M → deriv (rampPos M) t = 0) ∧ (2 * M ≤ t → deriv (rampPos M) t = 0) := by
  obtain ⟨C, hC, hCb⟩ := exists_deriv_smTrans_bound
  refine ⟨C, hC, fun {M} hM t ↦ ?_⟩
  have hdeq := (rampPos_props hM).2.2.2.2 t
  have hnn : 0 ≤ deriv Real.smoothTransition ((t - M) / M) :=
    deriv_smoothTransition_nonneg _
  have hle : deriv Real.smoothTransition ((t - M) / M) ≤ C := by
    have hb := hCb ((t - M) / M)
    rwa [Real.norm_eq_abs, abs_of_nonneg hnn] at hb
  refine ⟨by rw [hdeq]; exact mul_nonneg (inv_nonneg.mpr hM.le) hnn,
    by
      rw [hdeq, show C / M = M⁻¹ * C by ring]
      exact mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hM.le),
    fun ht ↦ ?_, fun ht ↦ ?_⟩
  · rw [hdeq, deriv_smoothTransition_eq_zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) hM.le), mul_zero]
  · rw [hdeq, deriv_smoothTransition_eq_zero_of_one_le ((one_le_div hM).mpr (by linarith)),
      mul_zero]

/-- Smoothness, range, support, and derivative of `rampNeg M` for `M > 0`. -/
theorem rampNeg_props {M : ℝ} (hM : 0 < M) :
    ContDiff ℝ 1 (rampNeg M) ∧
    (∀ t : ℝ, 0 ≤ rampNeg M t ∧ rampNeg M t ≤ 1) ∧
    (∀ t : ℝ, -M ≤ t → rampNeg M t = 0) ∧
    (∀ t : ℝ, t ≤ -(2 * M) → rampNeg M t = 1) ∧
    (∀ t : ℝ, deriv (rampNeg M) t = -deriv (rampPos M) (-t)) := by
  rcases rampPos_props hM with ⟨hcd, hrng, hz, ho, _⟩
  refine ⟨hcd.comp contDiff_neg, fun t ↦ hrng (-t), fun t ht ↦ hz (-t) (by linarith),
    fun t ht ↦ ho (-t) (by linarith), fun t ↦ ?_⟩
  have hd1 : HasDerivAt (fun s : ℝ ↦ -s) (-1) t := (hasDerivAt_id t).neg
  have hd2 : HasDerivAt (rampPos M) (deriv (rampPos M) (-t)) (-t) :=
    (hcd.differentiable one_ne_zero (-t)).hasDerivAt
  have hcomp : HasDerivAt (rampNeg M) (deriv (rampPos M) (-t) * (-1)) t := hd2.comp t hd1
  rw [hcomp.deriv]; ring

/-- Smoothness, range, support, and derivative of `bumpPlateau M` for `M > 0`. -/
theorem bumpPlateau_props {M : ℝ} (hM : 0 < M) :
    ContDiff ℝ 1 (bumpPlateau M) ∧
    (∀ t : ℝ, 0 ≤ bumpPlateau M t ∧ bumpPlateau M t ≤ 1) ∧
    (∀ t : ℝ, |t| ≤ M → bumpPlateau M t = 1) ∧
    (∀ t : ℝ, 2 * M ≤ |t| → bumpPlateau M t = 0) ∧
    (∀ t : ℝ, deriv (bumpPlateau M) t = -deriv (rampPos M) t - deriv (rampNeg M) t) := by
  rcases rampPos_props hM with ⟨hcdP, hrP, hzP, hoP, _⟩
  rcases rampNeg_props hM with ⟨hcdN, hrN, hzN, hoN, _⟩
  refine ⟨(contDiff_const.sub hcdP).sub hcdN, fun t ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ ?_,
    fun t ↦ ?_⟩
  · dsimp only [bumpPlateau]
    rcases le_total 0 t with ht0 | ht0
    · rw [hzN t (by linarith)]; constructor <;> linarith [(hrP t).1, (hrP t).2]
    · rw [hzP t (by linarith)]; constructor <;> linarith [(hrN t).1, (hrN t).2]
  · dsimp only [bumpPlateau]
    rw [hzP t (abs_le.mp ht).2, hzN t (abs_le.mp ht).1]; ring
  · dsimp only [bumpPlateau]
    rcases le_total 0 t with ht0 | ht0
    · rw [abs_of_nonneg ht0] at ht
      rw [hoP t ht, hzN t (by linarith)]; ring
    · rw [abs_of_nonpos ht0] at ht
      rw [hzP t (by linarith), hoN t (by linarith)]; ring
  · have hdP := (hcdP.differentiable one_ne_zero t).hasDerivAt
    have hdN := (hcdN.differentiable one_ne_zero t).hasDerivAt
    have hcomp : HasDerivAt (bumpPlateau M) (0 - deriv (rampPos M) t - deriv (rampNeg M) t) t :=
      ((hasDerivAt_const t (1 : ℝ)).sub hdP).sub hdN
    rw [hcomp.deriv]; ring

/-- Evaluating `rampNeg M` at `-t` recovers `rampPos M t`. -/
@[simp]
theorem rampNeg_neg (M t : ℝ) : rampNeg M (-t) = rampPos M t := by
  simp only [rampNeg, neg_neg]

/-- Evenness of `bumpPlateau M`: `bumpPlateau M (-t) = bumpPlateau M t`. -/
@[simp]
theorem bumpPlateau_neg (M t : ℝ) : bumpPlateau M (-t) = bumpPlateau M t := by
  simp only [bumpPlateau, rampNeg, neg_neg]; ring

/-- For `M > 0`, `rampPos M` vanishes at `0`. -/
@[simp]
theorem rampPos_zero {M : ℝ} (hM : 0 < M) : rampPos M 0 = 0 :=
  (rampPos_props hM).2.2.1 0 hM.le

/-- For `M > 0`, `rampNeg M` vanishes at `0`. -/
@[simp]
theorem rampNeg_zero {M : ℝ} (hM : 0 < M) : rampNeg M 0 = 0 := by
  rw [rampNeg_def, neg_zero, rampPos_zero hM]

/-- For `M > 0`, `bumpPlateau M` equals `1` at `0`. -/
@[simp]
theorem bumpPlateau_zero {M : ℝ} (hM : 0 < M) : bumpPlateau M 0 = 1 :=
  (bumpPlateau_props hM).2.2.1 0 (by simpa using hM.le)

end SmoothRamps

/-! ### 2. Exact Renormalized Tail Identity -/

section TailIdentity

variable {N : ℕ}

private lemma integrable_norm_rpow_of_memLp {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {μ : Measure α} {r : ℝ} (hr : 0 < r) {v : α → E}
    (hv : MemLp v (ENNReal.ofReal r) μ) :
    Integrable (fun x ↦ ‖v x‖ ^ r) μ := by
  have h := memLp_one_iff_integrable.mp
    (hv.norm_rpow (ENNReal.ofReal_pos.mpr hr).ne' ENNReal.ofReal_ne_top)
  simpa only [ENNReal.toReal_ofReal hr.le] using h

/-- **Exact positive-tail renormalized identity**: for `h ∈ C^1(ℝ)` vanishing on `(-∞, 0]` and
`1` on `[M₀, ∞)` (`M₀ > 0`), and bounded `ψ ∈ C^1(ℝ^N)` with bounded gradient, testing
`h(T_{M₀}(u)) ψ` at `R_m → ∞` yields the exact balance identity with `μsPos`. -/
theorem renorm_tail_pos_eq {p : ℝ}
    (hp1 : 1 < p) (hpN : p ≤ (N : ℝ))
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {μ₀Pos μ₀Neg μsPos μsNeg : Measure (EuclideanSpace ℝ (Fin N))}
    {f : EuclideanSpace ℝ (Fin N) → ℝ}
    {g : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {u : EuclideanSpace ℝ (Fin N) → EReal}
    (hu : IsSignedRenormalizedPLaplaceSol p Ω μ₀Pos μ₀Neg μsPos μsNeg f g u)
    {M₀ : ℝ} (hM₀ : 0 < M₀) {h : ℝ → ℝ} (hh_cd : ContDiff ℝ 1 h)
    (hh_zero : ∀ t : ℝ, t ≤ 0 → h t = 0)
    (hh_one : ∀ t : ℝ, M₀ ≤ t → h t = 1)
    {ψ : EuclideanSpace ℝ (Fin N) → ℝ} (hψ_cd : ContDiff ℝ 1 ψ)
    {Bψ Gψ : ℝ} (hBψ : 0 ≤ Bψ) (hGψ : 0 ≤ Gψ)
    (hψ_b : ∀ x, |ψ x| ≤ Bψ) (hψ_g : ∀ x, ‖gradient ψ x‖ ≤ Gψ) :
    (∫ x in Ω,
        deriv h (symmTruncEReal M₀ (u x)) * ψ x * ‖renormGradTrunc hu M₀ x‖ ^ p ∂volume) +
      (∫ x in Ω, h (symmTruncEReal M₀ (u x)) *
        ⟪pLaplaceVec p (renormGradU hu x), gradient ψ x⟫_ℝ ∂volume) -
      (∫ x in Ω, ψ x ∂μsPos) =
    (∫ x in Ω, f x * (h (symmTruncEReal M₀ (u x)) * ψ x) ∂volume) +
      (∫ x in Ω, ⟪(deriv h (symmTruncEReal M₀ (u x)) * ψ x) • renormGradTrunc hu M₀ x +
        h (symmTruncEReal M₀ (u x)) • gradient ψ x, g x⟫_ℝ ∂volume) := by
  have : IsFiniteMeasure (volume.restrict Ω) :=
    ⟨by simpa [Measure.restrict_apply_univ] using hΩb.measure_lt_top⟩
  rcases isSignedCapacityDecomp_iff.mp hu.2.1 with
    ⟨hμ0P_fin, hμ0N_fin, _, _, hμ0P_dif, hμ0N_dif, _, _, _, _, _, _⟩
  obtain ⟨Mh0, hMh0⟩ :=
    (isCompact_Icc (a := (0 : ℝ)) (b := M₀)).exists_bound_of_continuousOn
      hh_cd.continuous.continuousOn
  obtain ⟨Dh0, hDh0⟩ :=
    (isCompact_Icc (a := (0 : ℝ)) (b := M₀)).exists_bound_of_continuousOn
      (hh_cd.continuous_deriv le_rfl).continuousOn
  set Mh := max Mh0 1
  set Dh := max Dh0 0
  have hMh_nn : 0 ≤ Mh := le_trans zero_le_one (le_max_right _ _)
  have hDh_nn : 0 ≤ Dh := le_max_right _ _
  have hh_b : ∀ t, |h t| ≤ Mh := fun t ↦ by
    by_cases ht0 : t ≤ 0
    · rw [hh_zero t ht0, abs_zero]; exact hMh_nn
    · push Not at ht0
      by_cases htM : M₀ ≤ t
      · rw [hh_one t htM, abs_one]; exact le_max_right _ _
      · push Not at htM
        have hb := hMh0 t ⟨ht0.le, htM.le⟩
        rw [Real.norm_eq_abs] at hb
        exact hb.trans (le_max_left _ _)
  have hh_db : ∀ t, |deriv h t| ≤ Dh := fun t ↦ by
    by_cases ht0 : t < 0
    · have heq : h =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) :=
        eventually_of_mem (Iio_mem_nhds ht0) fun s hs ↦ hh_zero s (le_of_lt hs)
      rw [heq.deriv_eq, deriv_const, abs_zero]; exact hDh_nn
    · push Not at ht0
      by_cases htM : M₀ < t
      · have heq : h =ᶠ[𝓝 t] fun _ ↦ (1 : ℝ) :=
          eventually_of_mem (Ioi_mem_nhds htM) fun s hs ↦ hh_one s (le_of_lt hs)
        rw [heq.deriv_eq, deriv_const, abs_zero]; exact hDh_nn
      · push Not at htM
        have hb := hDh0 t ⟨ht0, htM⟩
        rw [Real.norm_eq_abs] at hb
        exact hb.trans (le_max_left _ _)
  have hcomp_hw := (hasWeakDirichletGrad_renormGradTrunc hu hM₀).comp_contDiff_zero hp1 hΩ hh_cd
    (hh_zero 0 le_rfl) hDh_nn hh_db
  let φ : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ h (symmTruncEReal M₀ (u x)) * ψ x
  let gφ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) :=
    Ω.indicator fun x ↦
      ψ x • (Ω.indicator
        (fun y ↦ deriv h (symmTruncEReal M₀ (u y)) • renormGradTrunc hu M₀ y) x) +
      h (symmTruncEReal M₀ (u x)) • gradient ψ x
  have hφ_hw : HasWeakDirichletGrad p Ω φ gφ :=
    hcomp_hw.mul_contDiff_bounded hp1 hΩ hψ_cd hBψ hGψ hψ_b hψ_g
  have hφ_b : ∀ x, |φ x| ≤ Mh * Bψ := fun x ↦ by
    rw [abs_mul]; exact mul_le_mul (hh_b _) (hψ_b x) (abs_nonneg _) hMh_nn
  have hφ_meas : Measurable φ :=
    (hh_cd.continuous.measurable.comp
      ((continuous_symmTruncEReal hM₀.le).measurable.comp hu.1)).mul
      hψ_cd.continuous.measurable
  have hN2 : (1 : ℝ) < (N : ℝ) := lt_of_lt_of_le hp1 hpN
  have hNm1 : 0 < (N : ℝ) - 1 := sub_pos.mpr hN2
  have hNfrac : 1 < (N : ℝ) / ((N : ℝ) - 1) := (one_lt_div hNm1).mpr (by linarith)
  set r₀ := (1 + (N : ℝ) / ((N : ℝ) - 1)) / 2
  have hr₀1 : 1 < r₀ := by dsimp only [r₀]; linarith
  have hr₀N : r₀ < (N : ℝ) / ((N : ℝ) - 1) := by dsimp only [r₀]; linarith
  have hJ_int : Integrable (fun x ↦ pLaplaceVec p (renormGradU hu x)) (volume.restrict Ω) :=
    memLp_one_iff_integrable.mp
      ((memLp_pLaplaceVec_renormGradU hu hr₀1 hr₀N).mono_exponent
        (ENNReal.one_le_ofReal.mpr hr₀1.le))
  have hgt_lp : MemLp (renormGradTrunc hu M₀) (ENNReal.ofReal p) (volume.restrict Ω) :=
    (hasWeakDirichletGrad_iff.mp (hasWeakDirichletGrad_renormGradTrunc hu hM₀)).2.2.1
  have hterm1_int : Integrable
      (fun x ↦ deriv h (symmTruncEReal M₀ (u x)) * ψ x * ‖renormGradTrunc hu M₀ x‖ ^ p)
      (volume.restrict Ω) := by
    have hnorm_int := integrable_norm_rpow_of_memLp (zero_lt_one.trans hp1) hgt_lp
    refine (hnorm_int.const_mul (Dh * Bψ)).mono
      ((((hh_cd.continuous_deriv le_rfl).measurable.comp
        ((continuous_symmTruncEReal hM₀.le).measurable.comp hu.1)).mul
        hψ_cd.continuous.measurable).aestronglyMeasurable.mul hnorm_int.aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
      Real.norm_eq_abs, abs_mul, abs_of_nonneg (mul_nonneg hDh_nn hBψ),
      abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (hh_db _) (hψ_b x) (abs_nonneg _) hDh_nn)
      (Real.rpow_nonneg (norm_nonneg _) _)
  have hterm2_int : Integrable
      (fun x ↦ h (symmTruncEReal M₀ (u x)) * ⟪pLaplaceVec p (renormGradU hu x), gradient ψ x⟫_ℝ)
      (volume.restrict Ω) := by
    refine (hJ_int.norm.const_mul (Mh * Gψ)).mono
      (((hh_cd.continuous.measurable.comp
        ((continuous_symmTruncEReal hM₀.le).measurable.comp hu.1)).aestronglyMeasurable).mul
        (hJ_int.aestronglyMeasurable.inner
          (hψ_cd.continuous_gradient one_ne_zero).aestronglyMeasurable))
      (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (mul_nonneg hMh_nn hGψ) (norm_nonneg _))]
    calc |h (symmTruncEReal M₀ (u x))| * |⟪pLaplaceVec p (renormGradU hu x), gradient ψ x⟫_ℝ|
        ≤ Mh * (‖pLaplaceVec p (renormGradU hu x)‖ * ‖gradient ψ x‖) :=
          mul_le_mul (hh_b _) (abs_real_inner_le_norm _ _) (abs_nonneg _) hMh_nn
      _ ≤ Mh * (‖pLaplaceVec p (renormGradU hu x)‖ * Gψ) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (hψ_g x) (norm_nonneg _)) hMh_nn
      _ = Mh * Gψ * ‖pLaplaceVec p (renormGradU hu x)‖ := by ring
  let R : ℕ → ℝ := fun m ↦ (m : ℝ) + M₀ + 1
  have hR_gt : ∀ m, M₀ < R m := fun m ↦ by
    dsimp only [R]; linarith [Nat.cast_nonneg (α := ℝ) m]
  have hR_pos : ∀ m, 0 < R m := fun m ↦ hM₀.trans (hR_gt m)
  have hR_top : Tendsto R atTop atTop :=
    (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_add tendsto_const_nhds
  let S : ℕ → Set (EuclideanSpace ℝ (Fin N)) :=
    fun m ↦ {y | y ∈ Ω ∧ ((-(R m) : ℝ) : EReal) < u y ∧ u y < (R m : EReal)}
  have hS_m : ∀ m, MeasurableSet (S m) := fun m ↦
    hΩ.measurableSet.inter ((measurableSet_lt measurable_const hu.1).inter
      (measurableSet_lt hu.1 measurable_const))
  have hS_sub : ∀ m, S m ⊆ Ω := fun _ _ hy ↦ hy.1
  have hS_tend : ∀ {ν : Measure (EuclideanSpace ℝ (Fin N))},
      (∀ᵐ x ∂(ν.restrict Ω), u x ≠ ⊥ ∧ u x ≠ ⊤) →
      ∀ {F : EuclideanSpace ℝ (Fin N) → ℝ},
      ∀ᵐ x ∂(ν.restrict Ω), Tendsto (fun m ↦ (S m).indicator F x) atTop (𝓝 (F x)) :=
    fun {ν} hfin {F} ↦ by
      filter_upwards [ae_restrict_mem hΩ.measurableSet, hfin] with x hxΩ ⟨hbot, htop⟩
      cases hux : u x with
      | bot => exact absurd hux hbot
      | top => exact absurd hux htop
      | coe t =>
        obtain ⟨m₀, hm₀⟩ := exists_nat_gt |t|
        refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨m₀, fun m hm ↦ ?_⟩)
        have hlt : |t| < R m := by
          have : (m₀ : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm
          dsimp only [R]; linarith
        have hxS : x ∈ S m := ⟨hxΩ, hux ▸ EReal.coe_lt_coe_iff.mpr (abs_lt.mp hlt).1,
          hux ▸ EReal.coe_lt_coe_iff.mpr (abs_lt.mp hlt).2⟩
        exact (indicator_of_mem hxS F).symm
  have hLHS_eq : ∀ m,
      (∫ x in S m, ⟪pLaplaceVec p (renormGradU hu x), gφ x⟫_ℝ ∂volume) -
        (∫ x in Ω, φ x ∂(renormLamPos hu (R m))) + (∫ x in Ω, φ x ∂(renormLamNeg hu (R m))) =
      (∫ x in Ω,
        deriv h (symmTruncEReal M₀ (u x)) * ψ x * ‖renormGradTrunc hu M₀ x‖ ^ p ∂volume) +
        (∫ x in Ω, (S m).indicator (fun x ↦ h (symmTruncEReal M₀ (u x)) *
          ⟪pLaplaceVec p (renormGradU hu x), gradient ψ x⟫_ℝ) x ∂volume) -
        (∫ x in Ω, ψ x ∂(renormLamPos hu (R m))) := fun m ↦ by
    have hlamN : ∫ x in Ω, φ x ∂(renormLamNeg hu (R m)) = 0 := by
      rw [setIntegral_eq_const_mul_toReal_of_concentrated
        (concentrated_renormLamNeg hu (hR_pos m)) (c := 0) (fun x _ hx ↦ by
          dsimp only [φ]
          have htr : symmTruncEReal M₀ (u x) = -M₀ := by
            rw [hx, symmTruncEReal_coe, symmTrunc_def, min_eq_right (by linarith [hR_gt m]),
              max_eq_left (by linarith [hR_gt m])]
          rw [htr, hh_zero (-M₀) (by linarith), zero_mul]), zero_mul]
    have hlamP : ∫ x in Ω, φ x ∂(renormLamPos hu (R m)) =
        ∫ x in Ω, ψ x ∂(renormLamPos hu (R m)) := by
      refine integral_congr_ae ?_
      rw [Filter.EventuallyEq, ae_iff]
      have hsub : {x | ¬ φ x = ψ x} ⊆ {x | x ∈ Ω ∧ u x = (R m : EReal)}ᶜ := by
        intro x hx hmem
        refine hx ?_
        dsimp only [φ]
        have htr : symmTruncEReal M₀ (u x) = M₀ := by
          rw [hmem.2, symmTruncEReal_coe, symmTrunc_def, min_eq_left (hR_gt m).le,
            max_eq_right (by linarith)]
        rw [htr, hh_one M₀ le_rfl, one_mul]
      exact measure_mono_null hsub (nonpos_iff_eq_zero.mp
        ((Measure.restrict_apply_le _ _).trans_eq
          (concentrated_renormLamPos hu (hR_pos m))))
    have hgrad_split : ∫ x in S m, ⟪pLaplaceVec p (renormGradU hu x), gφ x⟫_ℝ ∂volume =
        (∫ x in Ω,
          deriv h (symmTruncEReal M₀ (u x)) * ψ x * ‖renormGradTrunc hu M₀ x‖ ^ p ∂volume) +
        (∫ x in Ω, (S m).indicator (fun x ↦ h (symmTruncEReal M₀ (u x)) *
          ⟪pLaplaceVec p (renormGradU hu x), gradient ψ x⟫_ℝ) x ∂volume) := by
      conv_lhs => rw [← inter_eq_right.mpr (hS_sub m), ← setIntegral_indicator (hS_m m)]
      have hae : (S m).indicator (fun x ↦ ⟪pLaplaceVec p (renormGradU hu x), gφ x⟫_ℝ)
          =ᵐ[volume.restrict Ω]
          fun x ↦ (deriv h (symmTruncEReal M₀ (u x)) * ψ x * ‖renormGradTrunc hu M₀ x‖ ^ p) +
            (S m).indicator (fun y ↦ h (symmTruncEReal M₀ (u y)) *
              ⟪pLaplaceVec p (renormGradU hu y), gradient ψ y⟫_ℝ) x := by
        filter_upwards [ae_restrict_mem hΩ.measurableSet,
          gradTrunc_ae_strict hu hp1 hΩ hΩb hM₀] with x hxΩ hgt
        by_cases hxS : x ∈ S m
        · rw [indicator_of_mem hxS, indicator_of_mem hxS]
          dsimp only [gφ]
          rw [indicator_of_mem hxΩ, indicator_of_mem hxΩ, inner_add_right, inner_smul_right,
            inner_smul_right, inner_smul_right]
          have h1 : deriv h (symmTruncEReal M₀ (u x)) * ψ x *
              ⟪pLaplaceVec p (renormGradU hu x), renormGradTrunc hu M₀ x⟫_ℝ =
              deriv h (symmTruncEReal M₀ (u x)) * ψ x * ‖renormGradTrunc hu M₀ x‖ ^ p := by
            rw [hgt]
            by_cases hlt : ((-M₀ : ℝ) : EReal) < u x ∧ u x < (M₀ : EReal)
            · simp only [hlt, and_self, ↓reduceIte, inner_pLaplaceVec_self hp1]
            · simp only [hlt, ↓reduceIte, inner_zero_right, norm_zero,
                Real.zero_rpow (zero_lt_one.trans hp1).ne']
          linarith
        · rw [indicator_of_notMem hxS, indicator_of_notMem hxS, add_zero]
          have hnot : ¬(((-M₀ : ℝ) : EReal) < u x ∧ u x < (M₀ : EReal)) := by
            rintro ⟨h1, h2⟩
            exact hxS ⟨hxΩ,
              lt_trans (EReal.coe_lt_coe_iff.mpr (by linarith [hR_gt m])) h1,
              lt_trans h2 (EReal.coe_lt_coe_iff.mpr (hR_gt m))⟩
          rw [hgt]
          simp only [hnot, ↓reduceIte, norm_zero,
            Real.zero_rpow (zero_lt_one.trans hp1).ne', mul_zero]
      rw [integral_congr_ae hae, integral_add hterm1_int (hterm2_int.indicator (hS_m m))]
    rw [hgrad_split, hlamP, hlamN, add_zero]
  have hLHS_tend : Tendsto (fun m ↦
      (∫ x in S m, ⟪pLaplaceVec p (renormGradU hu x), gφ x⟫_ℝ ∂volume) -
        (∫ x in Ω, φ x ∂(renormLamPos hu (R m))) + (∫ x in Ω, φ x ∂(renormLamNeg hu (R m)))) atTop
      (𝓝 ((∫ x in Ω,
        deriv h (symmTruncEReal M₀ (u x)) * ψ x * ‖renormGradTrunc hu M₀ x‖ ^ p ∂volume) +
        (∫ x in Ω, h (symmTruncEReal M₀ (u x)) *
          ⟪pLaplaceVec p (renormGradU hu x), gradient ψ x⟫_ℝ ∂volume) -
        (∫ x in Ω, ψ x ∂μsPos))) := by
    simp_rw [hLHS_eq]
    have ht2 : Tendsto (fun m ↦ ∫ x in Ω, (S m).indicator
        (fun x ↦ h (symmTruncEReal M₀ (u x)) *
          ⟪pLaplaceVec p (renormGradU hu x), gradient ψ x⟫_ℝ) x ∂volume) atTop
        (𝓝 (∫ x in Ω, h (symmTruncEReal M₀ (u x)) *
          ⟪pLaplaceVec p (renormGradU hu x), gradient ψ x⟫_ℝ ∂volume)) :=
      tendsto_integral_of_dominated_convergence
        (fun x ↦ ‖h (symmTruncEReal M₀ (u x)) *
          ⟪pLaplaceVec p (renormGradU hu x), gradient ψ x⟫_ℝ‖)
        (fun m ↦ (hterm2_int.indicator (hS_m m)).aestronglyMeasurable) hterm2_int.norm
        (fun m ↦ Eventually.of_forall fun x ↦ by
          by_cases hx : x ∈ S m
          · rw [indicator_of_mem hx]
          · rw [indicator_of_notMem hx, norm_zero]; exact norm_nonneg _)
        (hS_tend hu.2.2.2.1)
    have ht3 : Tendsto (fun m ↦ ∫ x in Ω, ψ x ∂(renormLamPos hu (R m))) atTop
        (𝓝 (∫ x in Ω, ψ x ∂μsPos)) :=
      ((tendstoNarrowOn_iff.mp (tendstoNarrowOn_renormLamPos hu)) ψ hψ_cd.continuous
        ⟨Bψ, hψ_b⟩).comp hR_top
    exact (tendsto_const_nhds.add ht2).sub ht3
  have hmu_tend : ∀ (ν : Measure (EuclideanSpace ℝ (Fin N))),
      IsFiniteMeasure (ν.restrict Ω) → IsPCapDiffuseOn p Ω ν →
      Tendsto (fun m ↦ ∫ x in S m, φ x ∂ν) atTop (𝓝 (∫ x in Ω, φ x ∂ν)) :=
    fun ν hνf hνd ↦ by
      have : IsFiniteMeasure (ν.restrict Ω) := hνf
      have heq : ∀ m, ∫ x in S m, φ x ∂ν = ∫ x in Ω, (S m).indicator φ x ∂ν :=
        fun m ↦ by rw [setIntegral_indicator (hS_m m), inter_eq_right.mpr (hS_sub m)]
      simp_rw [heq]
      exact tendsto_integral_of_dominated_convergence (fun _ ↦ Mh * Bψ)
        (fun m ↦ (hφ_meas.indicator (hS_m m)).aestronglyMeasurable) (integrable_const _)
        (fun m ↦ Eventually.of_forall fun x ↦ by
          by_cases hx : x ∈ S m
          · rw [indicator_of_mem hx, Real.norm_eq_abs]; exact hφ_b x
          · rw [indicator_of_notMem hx, norm_zero]; exact mul_nonneg hMh_nn hBψ)
        (hS_tend (ae_ne_bot_and_top hu hp1 hΩ hΩb hνd))
  have hRHS_tend : Tendsto (fun m ↦
      (∫ x in S m, φ x ∂μ₀Pos) - (∫ x in S m, φ x ∂μ₀Neg)) atTop
      (𝓝 ((∫ x in Ω, φ x ∂μ₀Pos) - (∫ x in Ω, φ x ∂μ₀Neg))) :=
    (hmu_tend μ₀Pos hμ0P_fin hμ0P_dif).sub (hmu_tend μ₀Neg hμ0N_fin hμ0N_dif)
  have hEq_m : (fun m ↦
      (∫ x in S m, ⟪pLaplaceVec p (renormGradU hu x), gφ x⟫_ℝ ∂volume) -
        (∫ x in Ω, φ x ∂(renormLamPos hu (R m))) + (∫ x in Ω, φ x ∂(renormLamNeg hu (R m)))) =
      fun m ↦ (∫ x in S m, φ x ∂μ₀Pos) - (∫ x in S m, φ x ∂μ₀Neg) :=
    funext fun m ↦ renorm_eq_of_isSignedRenormalizedPLaplaceSol hu (hR_pos m) hφ_hw ⟨Mh * Bψ, hφ_b⟩
  have huniq := tendsto_nhds_unique hLHS_tend (hEq_m ▸ hRHS_tend)
  rw [huniq, signedCapacityDecomp_pairing_of_hasWeakDirichletGrad hp1 hu.2.1 hφ_hw
    (mul_nonneg hMh_nn hBψ) hφ_b]
  congr 1
  refine setIntegral_congr_fun hΩ.measurableSet fun x hxΩ ↦ ?_
  dsimp only [gφ]
  rw [indicator_of_mem hxΩ, indicator_of_mem hxΩ, smul_smul, mul_comm (ψ x)]

end TailIdentity

/-! ### 3. Transition-Layer Energy Bounds -/

section RampEnergyBounds

variable {N : ℕ}

/-- Pairing a uniformly bounded a.e.-convergent scalar sequence against an `L^1`-convergent vector
field and a bounded test vector field `V` passes to the limit. -/
private theorem tendsto_integral_mul_inner_of_eLpNorm_one
    {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {hSeq : ℕ → EuclideanSpace ℝ (Fin N) → ℝ} {hLim : EuclideanSpace ℝ (Fin N) → ℝ}
    (hhSeq_m : ∀ n, AEStronglyMeasurable (hSeq n) (volume.restrict Ω))
    (hhLim_m : AEStronglyMeasurable hLim (volume.restrict Ω))
    (hhSeq_b : ∀ n x, |hSeq n x| ≤ 1) (hhLim_b : ∀ x, |hLim x| ≤ 1)
    (hh_ae : ∀ᵐ x ∂(volume.restrict Ω), Tendsto (fun n ↦ hSeq n x) atTop (𝓝 (hLim x)))
    {FSeq : ℕ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {FLim : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hFSeq_int : ∀ n, Integrable (FSeq n) (volume.restrict Ω))
    (hFLim_int : Integrable FLim (volume.restrict Ω))
    (hF_L1 : Tendsto (fun n ↦ eLpNorm (fun x ↦ FSeq n x - FLim x) 1 (volume.restrict Ω))
      atTop (𝓝 0))
    {V : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hV_m : AEStronglyMeasurable V (volume.restrict Ω))
    {GV : ℝ} (hGV : 0 ≤ GV) (hV_b : ∀ x, ‖V x‖ ≤ GV) :
    Tendsto (fun n ↦ ∫ x in Ω, hSeq n x * ⟪FSeq n x, V x⟫_ℝ ∂volume) atTop
      (𝓝 (∫ x in Ω, hLim x * ⟪FLim x, V x⟫_ℝ ∂volume)) := by
  have hint_prod : ∀ {a : EuclideanSpace ℝ (Fin N) → ℝ}
      {F : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)},
      AEStronglyMeasurable a (volume.restrict Ω) → (∀ x, |a x| ≤ 1) →
      Integrable F (volume.restrict Ω) →
      Integrable (fun x ↦ a x * ⟪F x, V x⟫_ℝ) (volume.restrict Ω) :=
    fun {a F} ham hab hFi ↦
      (hFi.norm.const_mul GV).mono (ham.mul (hFi.aestronglyMeasurable.inner hV_m))
        (Eventually.of_forall fun x ↦ by
          rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs,
            abs_of_nonneg (mul_nonneg hGV (norm_nonneg _))]
          calc |a x| * |⟪F x, V x⟫_ℝ| ≤ 1 * (‖F x‖ * ‖V x‖) :=
                mul_le_mul (hab x) (abs_real_inner_le_norm _ _) (abs_nonneg _) zero_le_one
            _ ≤ 1 * (‖F x‖ * GV) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hV_b x) (norm_nonneg _))
                  zero_le_one
            _ = GV * ‖F x‖ := by ring)
  have hpart2 : Tendsto
      (fun n ↦ ∫ x in Ω, (hSeq n x - hLim x) * ⟪FLim x, V x⟫_ℝ ∂volume)
      atTop (𝓝 0) := by
    have h0 : ∫ x in Ω, (0 : ℝ) ∂volume = 0 := integral_zero _ _
    rw [← h0]
    refine tendsto_integral_of_dominated_convergence (fun x ↦ 2 * GV * ‖FLim x‖)
      (fun n ↦ ((hhSeq_m n).sub hhLim_m).mul (hFLim_int.aestronglyMeasurable.inner hV_m))
      (hFLim_int.norm.const_mul (2 * GV)) (fun n ↦ Eventually.of_forall fun x ↦ ?_) ?_
    · rw [Real.norm_eq_abs, abs_mul]
      calc |hSeq n x - hLim x| * |⟪FLim x, V x⟫_ℝ|
          ≤ 2 * (‖FLim x‖ * ‖V x‖) :=
            mul_le_mul (by linarith [abs_sub (hSeq n x) (hLim x), hhSeq_b n x, hhLim_b x])
              (abs_real_inner_le_norm _ _) (abs_nonneg _) (by norm_num)
        _ ≤ 2 * (‖FLim x‖ * GV) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hV_b x) (norm_nonneg _))
              (by norm_num)
        _ = 2 * GV * ‖FLim x‖ := by ring
    · filter_upwards [hh_ae] with x hx
      simpa using (hx.sub (tendsto_const_nhds (x := hLim x))).mul_const ⟪FLim x, V x⟫_ℝ
  have hpart1 : Tendsto
      (fun n ↦ ∫ x in Ω, hSeq n x * ⟪FSeq n x - FLim x, V x⟫_ℝ ∂volume)
      atTop (𝓝 0) := by
    have hL1_real : Tendsto (fun n ↦
        GV * (eLpNorm (fun x ↦ FSeq n x - FLim x) 1 (volume.restrict Ω)).toReal)
        atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hF_L1)
    refine squeeze_zero_norm (fun n ↦ ?_) hL1_real
    have hdiff_int : Integrable (fun x ↦ FSeq n x - FLim x) (volume.restrict Ω) :=
      (hFSeq_int n).sub hFLim_int
    have hlin : ∫ x in Ω, ‖FSeq n x - FLim x‖ ∂volume =
        (eLpNorm (fun x ↦ FSeq n x - FLim x) 1 (volume.restrict Ω)).toReal := by
      rw [eLpNorm_one_eq_lintegral_eNorm hdiff_int.aestronglyMeasurable,
        integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ norm_nonneg _)
          hdiff_int.norm.aestronglyMeasurable]
      congr 1; exact lintegral_congr fun x ↦ by rw [ofReal_norm]
    calc ‖∫ x in Ω, hSeq n x * ⟪FSeq n x - FLim x, V x⟫_ℝ ∂volume‖
        ≤ ∫ x in Ω, ‖hSeq n x * ⟪FSeq n x - FLim x, V x⟫_ℝ‖ ∂volume :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ x in Ω, GV * ‖FSeq n x - FLim x‖ ∂volume := by
          refine integral_mono (hint_prod (hhSeq_m n) (hhSeq_b n) hdiff_int).norm
            (hdiff_int.norm.const_mul GV) fun x ↦ ?_
          rw [Real.norm_eq_abs, abs_mul]
          calc |hSeq n x| * |⟪FSeq n x - FLim x, V x⟫_ℝ|
              ≤ 1 * (‖FSeq n x - FLim x‖ * ‖V x‖) :=
                mul_le_mul (hhSeq_b n x) (abs_real_inner_le_norm _ _) (abs_nonneg _) zero_le_one
            _ ≤ 1 * (‖FSeq n x - FLim x‖ * GV) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hV_b x) (norm_nonneg _))
                  zero_le_one
            _ = GV * ‖FSeq n x - FLim x‖ := by ring
      _ = GV * (eLpNorm (fun x ↦ FSeq n x - FLim x) 1 (volume.restrict Ω)).toReal := by
          rw [integral_const_mul, hlin]
  have hsplit : ∀ n, (∫ x in Ω, hSeq n x * ⟪FSeq n x, V x⟫_ℝ ∂volume) =
      (∫ x in Ω, hLim x * ⟪FLim x, V x⟫_ℝ ∂volume) +
      (∫ x in Ω, hSeq n x * ⟪FSeq n x - FLim x, V x⟫_ℝ ∂volume) +
      (∫ x in Ω, (hSeq n x - hLim x) * ⟪FLim x, V x⟫_ℝ ∂volume) := fun n ↦ by
    have hi1 := hint_prod hhLim_m hhLim_b hFLim_int
    have hdiff_int : Integrable (fun x ↦ FSeq n x - FLim x) (volume.restrict Ω) :=
      (hFSeq_int n).sub hFLim_int
    have hi2 := hint_prod (hhSeq_m n) (hhSeq_b n) hdiff_int
    have hi12 : Integrable
        (fun x ↦ hLim x * ⟪FLim x, V x⟫_ℝ + hSeq n x * ⟪FSeq n x - FLim x, V x⟫_ℝ)
        (volume.restrict Ω) := hi1.add hi2
    have hi3 : Integrable
        (fun x ↦ (hSeq n x - hLim x) * ⟪FLim x, V x⟫_ℝ) (volume.restrict Ω) :=
      ((hint_prod (hhSeq_m n) (hhSeq_b n) hFLim_int).sub hi1).congr
        (Eventually.of_forall fun x ↦ by simp only [Pi.sub_apply, ← sub_mul])
    rw [← integral_add hi1 hi2, ← integral_add hi12 hi3]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [inner_sub_left]; ring
  simp_rw [hsplit]
  simpa using (tendsto_const_nhds.add hpart1).add hpart2

/-- Positive transition-layer energy bound: under `1 < p ≤ N` on a bounded open set `Ω`, for any
nonnegative bounded `C^1` function `η` with bounded gradient and any `ε > 0`, there exists `M₀ > 0`
such that for all `M ≥ M₀`, eventually in `n` the positive ramp-transition energy
`∫_Ω (rampPos M)'(T_{2M}(u_n)) η ‖∇T_{2M}(u_n)‖^p` is bounded by `2 ∫_Ω η dμsPos + ε`. -/
theorem eventually_integral_deriv_rampPos_le {p : ℝ}
    (hp1 : 1 < p) (hpN : p ≤ (N : ℝ))
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {μ₀PosSeq μ₀NegSeq μsPosSeq μsNegSeq : ℕ → Measure (EuclideanSpace ℝ (Fin N))}
    {fSeq : ℕ → EuclideanSpace ℝ (Fin N) → ℝ}
    {gSeq : ℕ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {uSeq : ℕ → EuclideanSpace ℝ (Fin N) → EReal}
    (huSeq : ∀ n, IsSignedRenormalizedPLaplaceSol p Ω (μ₀PosSeq n) (μ₀NegSeq n)
      (μsPosSeq n) (μsNegSeq n) (fSeq n) (gSeq n) (uSeq n))
    {μsPos : Measure (EuclideanSpace ℝ (Fin N))}
    {f : EuclideanSpace ℝ (Fin N) → ℝ}
    {g : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hf : IntegrableOn f Ω volume)
    (hf_weak : ∀ ψ : EuclideanSpace ℝ (Fin N) → ℝ,
      Measurable ψ → (∃ M : ℝ, ∀ x, |ψ x| ≤ M) →
      Tendsto (fun n ↦ ∫ x in Ω, fSeq n x * ψ x ∂volume) atTop
        (𝓝 (∫ x in Ω, f x * ψ x ∂volume)))
    (hg_lp : MemLp g (ENNReal.ofReal (p / (p - 1))) (volume.restrict Ω))
    (hg_conv : Tendsto (fun n ↦ eLpNorm (fun x ↦ gSeq n x - g x)
      (ENNReal.ofReal (p / (p - 1))) (volume.restrict Ω)) atTop (𝓝 0))
    (hμsPos : TendstoNarrowOn Ω atTop μsPosSeq μsPos)
    {uLim : EuclideanSpace ℝ (Fin N) → EReal}
    {gradULim : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hu_fin : ∀ᵐ x ∂(volume.restrict Ω), uLim x ≠ ⊥ ∧ uLim x ≠ ⊤)
    (hu_ae : ∀ᵐ x ∂(volume.restrict Ω), Tendsto (fun n ↦ uSeq n x) atTop (𝓝 (uLim x)))
    (hJ_int : Integrable (fun x ↦ pLaplaceVec p (gradULim x)) (volume.restrict Ω))
    (hJ_L1 : Tendsto (fun n ↦ eLpNorm
      (fun x ↦ pLaplaceVec p (renormGradU (huSeq n) x) - pLaplaceVec p (gradULim x))
      1 (volume.restrict Ω)) atTop (𝓝 0))
    {η : EuclideanSpace ℝ (Fin N) → ℝ} (hη_cd : ContDiff ℝ 1 η)
    {Bη Gη : ℝ} (hBη : 0 ≤ Bη) (hGη : 0 ≤ Gη)
    (hη_nn : ∀ x, 0 ≤ η x) (hη_b : ∀ x, η x ≤ Bη)
    (hη_g : ∀ x, ‖gradient η x‖ ≤ Gη)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ M₀ : ℝ, 0 < M₀ ∧ ∀ M : ℝ, M₀ ≤ M → ∀ᶠ n in atTop,
      ∫ x in Ω, deriv (rampPos M) (symmTruncEReal (2 * M) (uSeq n x)) * η x *
        ‖renormGradTrunc (huSeq n) (2 * M) x‖ ^ p ∂volume ≤
          2 * (∫ x in Ω, η x ∂μsPos) + ε := by
  have : IsFiniteMeasure (volume.restrict Ω) :=
    ⟨by simpa [Measure.restrict_apply_univ] using hΩb.measure_lt_top⟩
  have hp0 : 0 < p := zero_lt_one.trans hp1
  set q := p / (p - 1)
  have hq1 : 1 < q := (one_lt_div (sub_pos.mpr hp1)).mpr (by linarith)
  have hq0 : 0 < q := zero_lt_one.trans hq1
  have hpq : p.HolderConjugate q := real_holderConjugate_conj hp1
  have hη_abs : ∀ x, |η x| ≤ Bη := fun x ↦ by rw [abs_of_nonneg (hη_nn x)]; exact hη_b x
  have hN2 : (1 : ℝ) < (N : ℝ) := lt_of_lt_of_le hp1 hpN
  have hNfrac : 1 < (N : ℝ) / ((N : ℝ) - 1) := (one_lt_div (sub_pos.mpr hN2)).mpr (by linarith)
  set r₀ := (1 + (N : ℝ) / ((N : ℝ) - 1)) / 2
  have hr₀1 : 1 < r₀ := by dsimp only [r₀]; linarith
  have hr₀N : r₀ < (N : ℝ) / ((N : ℝ) - 1) := by dsimp only [r₀]; linarith
  have hJn_int : ∀ n,
      Integrable (fun x ↦ pLaplaceVec p (renormGradU (huSeq n) x)) (volume.restrict Ω) :=
    fun n ↦ memLp_one_iff_integrable.mp
      ((memLp_pLaplaceVec_renormGradU (huSeq n) hr₀1 hr₀N).mono_exponent
        (ENNReal.one_le_ofReal.mpr hr₀1.le))
  have hfSeq_int : ∀ n, IntegrableOn (fSeq n) Ω volume :=
    fun n ↦ (isSignedCapacityDecomp_iff.mp (huSeq n).2.1).2.2.2.2.2.2.2.2.2.1
  have hgSeq_lp : ∀ n, MemLp (gSeq n) (ENNReal.ofReal q) (volume.restrict Ω) :=
    fun n ↦ (isSignedCapacityDecomp_iff.mp (huSeq n).2.1).2.2.2.2.2.2.2.2.2.2.1
  have hgSeq_int : ∀ n, Integrable (gSeq n) (volume.restrict Ω) :=
    fun n ↦ memLp_one_iff_integrable.mp
      ((hgSeq_lp n).mono_exponent (ENNReal.one_le_ofReal.mpr hq1.le))
  have hg_int : Integrable g (volume.restrict Ω) :=
    memLp_one_iff_integrable.mp (hg_lp.mono_exponent (ENNReal.one_le_ofReal.mpr hq1.le))
  have hg_L1 : Tendsto (fun n ↦ eLpNorm (fun x ↦ gSeq n x - g x) 1 (volume.restrict Ω))
      atTop (𝓝 0) := by
    have h1q : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q := ENNReal.one_le_ofReal.mpr hq1.le
    have hmul : Tendsto (fun n ↦ eLpNorm (fun x ↦ gSeq n x - g x) (ENNReal.ofReal q)
        (volume.restrict Ω) * (volume.restrict Ω Set.univ) ^ (1 - 1 / q)) atTop (𝓝 0) := by
      have hfin : (volume.restrict Ω Set.univ) ^ (1 - 1 / q) ≠ ⊤ :=
        ENNReal.rpow_ne_top_of_nonneg (by rw [sub_nonneg, div_le_one hq0]; exact hq1.le)
          (measure_ne_top _ _)
      simpa using ENNReal.Tendsto.mul_const hg_conv (Or.inr hfin)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmul (fun _ ↦ zero_le)
      fun n ↦ ?_
    have hle := eLpNorm_le_eLpNorm_mul_rpow_measure_univ h1q
      ((hgSeq_lp n).sub hg_lp).aestronglyMeasurable
    rwa [ENNReal.toReal_one, ENNReal.toReal_ofReal hq0.le, one_div_one] at hle
  set c_p : ℝ := (p / 2) ^ (1 / p)
  have hcp_pos : 0 < c_p := Real.rpow_pos_of_pos (by positivity) _
  set C_p : ℝ := (c_p⁻¹) ^ q / q
  have hCp_nn : 0 ≤ C_p := by positivity
  obtain ⟨C_st, hCst_pos, hCst⟩ := exists_deriv_rampPos_bound
  set Cg : ℝ := ((eLpNorm g (ENNReal.ofReal q) (volume.restrict Ω)).toReal + 1) ^ q
  have hCg_nn : 0 ≤ Cg := by positivity
  have hgn_ev : ∀ᶠ n in atTop, ∫ x in Ω, ‖gSeq n x‖ ^ q ∂volume ≤ Cg := by
    have h1 : ∀ᶠ n in atTop, eLpNorm (fun x ↦ gSeq n x - g x) (ENNReal.ofReal q)
        (volume.restrict Ω) ≤ 1 :=
      eventually_atTop.mpr (ENNReal.tendsto_atTop_zero.mp hg_conv 1 zero_lt_one)
    filter_upwards [h1] with n hn
    have htri : eLpNorm (gSeq n) (ENNReal.ofReal q) (volume.restrict Ω) ≤
        eLpNorm (fun x ↦ gSeq n x - g x) (ENNReal.ofReal q) (volume.restrict Ω) +
        eLpNorm g (ENNReal.ofReal q) (volume.restrict Ω) := by
      have heq : gSeq n = (fun x ↦ gSeq n x - g x) + g := funext fun x ↦ by simp
      conv_lhs => rw [heq]
      exact eLpNorm_add_le (ENNReal.one_le_ofReal.mpr hq1.le)
    have htr : (eLpNorm (gSeq n) (ENNReal.ofReal q) (volume.restrict Ω)).toReal ≤
        (eLpNorm g (ENNReal.ofReal q) (volume.restrict Ω)).toReal + 1 := by
      have hne : eLpNorm (fun x ↦ gSeq n x - g x) (ENNReal.ofReal q)
          (volume.restrict Ω) ≠ ⊤ := (hn.trans_lt ENNReal.one_lt_top).ne
      have hle := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hne, hg_lp.eLpNorm_ne_top⟩) htri
      rw [ENNReal.toReal_add hne hg_lp.eLpNorm_ne_top] at hle
      have h1r : (eLpNorm (fun x ↦ gSeq n x - g x) (ENNReal.ofReal q)
          (volume.restrict Ω)).toReal ≤ 1 := by
        simpa using ENNReal.toReal_mono ENNReal.one_ne_top hn
      linarith
    rw [← eLpNorm_toReal_rpow_eq_integral hq0 (hgSeq_lp n)]
    exact Real.rpow_le_rpow ENNReal.toReal_nonneg htr hq0.le
  let hLimM : ℝ → EuclideanSpace ℝ (Fin N) → ℝ :=
    fun M x ↦ rampPos M (symmTruncEReal (2 * M) (uLim x))
  have hhLimM_ae0 :
      ∀ᵐ x ∂(volume.restrict Ω), Tendsto (fun M ↦ hLimM M x) atTop (𝓝 0) := by
    filter_upwards [hu_fin] with x ⟨hbot, htop⟩
    cases hux : uLim x with
    | bot => exact absurd hux hbot
    | top => exact absurd hux htop
    | coe t =>
      refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨max |t| 1, fun M hM ↦ ?_⟩)
      have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one ((le_max_right _ _).trans hM)
      have htM : |t| ≤ M := (le_max_left _ _).trans hM
      dsimp only [hLimM]
      rw [hux, symmTruncEReal_coe, symmTrunc_def, min_eq_right (by linarith [(abs_le.mp htM).2]),
        max_eq_right (by linarith [(abs_le.mp htM).1]),
        ((rampPos_props hM_pos).2.2.1 t (abs_le.mp htM).2)]
  have hlim_M_err : Tendsto (fun M : ℝ ↦
      -(2 * ∫ x in Ω, hLimM M x *
        ⟪pLaplaceVec p (gradULim x), gradient η x⟫_ℝ ∂volume) +
      2 * (∫ x in Ω, f x * (hLimM M x * η x) ∂volume) +
      2 * (∫ x in Ω, hLimM M x * ⟪gradient η x, g x⟫_ℝ ∂volume) +
      2 * (C_p * C_st * Bη / M) * Cg) atTop (𝓝 0) := by
    have hM_meas : ∀ᶠ M : ℝ in atTop,
        AEStronglyMeasurable (hLimM M) (volume.restrict Ω) :=
      eventually_atTop.mpr ⟨1, fun M hM ↦
        ((rampPos_props (by linarith)).1.continuous.comp
          (continuous_symmTruncEReal (by linarith))).comp_aestronglyMeasurable
          (aestronglyMeasurable_of_tendsto_ae atTop
            (fun n ↦ (huSeq n).1.aestronglyMeasurable) hu_ae)⟩
    have hhM_b : ∀ M x, |hLimM M x| ≤ 1 := fun M x ↦ by
      dsimp only [hLimM, rampPos]
      rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]
      exact Real.smoothTransition.le_one _
    have htJ : Tendsto (fun M : ℝ ↦
        ∫ x in Ω, hLimM M x * ⟪pLaplaceVec p (gradULim x), gradient η x⟫_ℝ ∂volume)
        atTop (𝓝 0) := by
      have h0 : ∫ x in Ω, (0 : ℝ) ∂volume = 0 := integral_zero _ _
      rw [← h0]
      refine tendsto_integral_filter_of_dominated_convergence
        (fun x ↦ Gη * ‖pLaplaceVec p (gradULim x)‖)
        (hM_meas.mono fun M hM ↦ hM.mul (hJ_int.aestronglyMeasurable.inner
          (hη_cd.continuous_gradient one_ne_zero).aestronglyMeasurable))
        (Eventually.of_forall fun M ↦ Eventually.of_forall fun x ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          calc |hLimM M x| * |⟪pLaplaceVec p (gradULim x), gradient η x⟫_ℝ|
              ≤ 1 * (‖pLaplaceVec p (gradULim x)‖ * ‖gradient η x‖) :=
                mul_le_mul (hhM_b M x) (abs_real_inner_le_norm _ _) (abs_nonneg _) zero_le_one
            _ ≤ 1 * (‖pLaplaceVec p (gradULim x)‖ * Gη) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hη_g x) (norm_nonneg _))
                  zero_le_one
            _ = Gη * ‖pLaplaceVec p (gradULim x)‖ := by ring)
        (hJ_int.norm.const_mul Gη)
        (hhLimM_ae0.mono fun x hx ↦ by simpa using hx.mul_const _)
    have htf : Tendsto (fun M : ℝ ↦
        ∫ x in Ω, f x * (hLimM M x * η x) ∂volume) atTop (𝓝 0) := by
      have h0 : ∫ x in Ω, (0 : ℝ) ∂volume = 0 := integral_zero _ _
      rw [← h0]
      refine tendsto_integral_filter_of_dominated_convergence (fun x ↦ Bη * ‖f x‖)
        (hM_meas.mono fun M hM ↦ hf.aestronglyMeasurable.mul
          (hM.mul hη_cd.continuous.aestronglyMeasurable))
        (Eventually.of_forall fun M ↦ Eventually.of_forall fun x ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_mul, Real.norm_eq_abs]
          calc |f x| * (|hLimM M x| * |η x|) ≤ |f x| * (1 * Bη) :=
                mul_le_mul_of_nonneg_left (mul_le_mul (hhM_b M x) (hη_abs x) (abs_nonneg _)
                  zero_le_one) (abs_nonneg _)
            _ = Bη * |f x| := by ring)
        (hf.norm.const_mul Bη)
        (hhLimM_ae0.mono fun x hx ↦ by simpa using tendsto_const_nhds.mul (hx.mul_const (η x)))
    have htg : Tendsto (fun M : ℝ ↦
        ∫ x in Ω, hLimM M x * ⟪gradient η x, g x⟫_ℝ ∂volume) atTop (𝓝 0) := by
      have h0 : ∫ x in Ω, (0 : ℝ) ∂volume = 0 := integral_zero _ _
      rw [← h0]
      refine tendsto_integral_filter_of_dominated_convergence (fun x ↦ Gη * ‖g x‖)
        (hM_meas.mono fun M hM ↦ hM.mul
          ((hη_cd.continuous_gradient one_ne_zero).aestronglyMeasurable.inner
            hg_int.aestronglyMeasurable))
        (Eventually.of_forall fun M ↦ Eventually.of_forall fun x ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          calc |hLimM M x| * |⟪gradient η x, g x⟫_ℝ|
              ≤ 1 * (‖gradient η x‖ * ‖g x‖) :=
                mul_le_mul (hhM_b M x) (abs_real_inner_le_norm _ _) (abs_nonneg _) zero_le_one
            _ ≤ 1 * (Gη * ‖g x‖) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hη_g x) (norm_nonneg _))
                  zero_le_one
            _ = Gη * ‖g x‖ := by ring)
        (hg_int.norm.const_mul Gη)
        (hhLimM_ae0.mono fun x hx ↦ by simpa using hx.mul_const _)
    have ht_inv : Tendsto (fun M : ℝ ↦ 2 * (C_p * C_st * Bη / M) * Cg) atTop (𝓝 0) := by
      have h1 : Tendsto (fun M : ℝ ↦ (2 * (C_p * C_st * Bη) * Cg) * M⁻¹)
          atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := 2 * (C_p * C_st * Bη) * Cg)).mul
          tendsto_inv_atTop_zero
      exact h1.congr fun M ↦ by ring
    simpa using (((tendsto_const_nhds.mul htJ).neg.add (tendsto_const_nhds.mul htf)).add
      (tendsto_const_nhds.mul htg)).add ht_inv
  obtain ⟨M₁, hM₁⟩ :=
    eventually_atTop.mp (hlim_M_err.eventually (Iio_mem_nhds (half_pos hε)))
  refine ⟨max M₁ 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun M hM ↦ ?_⟩
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one ((le_max_right _ _).trans hM)
  have h2M_pos : 0 < 2 * M := by linarith
  have hM_err :
      -(2 * ∫ x in Ω, hLimM M x *
        ⟪pLaplaceVec p (gradULim x), gradient η x⟫_ℝ ∂volume) +
      2 * (∫ x in Ω, f x * (hLimM M x * η x) ∂volume) +
      2 * (∫ x in Ω, hLimM M x * ⟪gradient η x, g x⟫_ℝ ∂volume) +
      2 * (C_p * C_st * Bη / M) * Cg < ε / 2 := hM₁ M ((le_max_left _ _).trans hM)
  rcases rampPos_props hM_pos with ⟨hcd_r, hr_rng, hr_z, hr_o, _⟩
  let hSeqM : ℕ → EuclideanSpace ℝ (Fin N) → ℝ :=
    fun n x ↦ rampPos M (symmTruncEReal (2 * M) (uSeq n x))
  have hhSeqM_m : ∀ n, AEStronglyMeasurable (hSeqM n) (volume.restrict Ω) := fun n ↦
    (hcd_r.continuous.measurable.comp
      ((continuous_symmTruncEReal h2M_pos.le).measurable.comp (huSeq n).1)).aestronglyMeasurable
  have hhLimM_m : AEStronglyMeasurable (hLimM M) (volume.restrict Ω) :=
    (hcd_r.continuous.comp (continuous_symmTruncEReal h2M_pos.le)).comp_aestronglyMeasurable
      (aestronglyMeasurable_of_tendsto_ae atTop
        (fun n ↦ (huSeq n).1.aestronglyMeasurable) hu_ae)
  have hhSeqM_b : ∀ n x, |hSeqM n x| ≤ 1 := fun n x ↦ by
    rw [abs_of_nonneg (hr_rng _).1]; exact (hr_rng _).2
  have hhLimM_b : ∀ x, |hLimM M x| ≤ 1 := fun x ↦ by
    rw [abs_of_nonneg (hr_rng _).1]; exact (hr_rng _).2
  have hh_ae : ∀ᵐ x ∂(volume.restrict Ω),
      Tendsto (fun n ↦ hSeqM n x) atTop (𝓝 (hLimM M x)) :=
    hu_ae.mono fun x hx ↦
      ((hcd_r.continuous.comp (continuous_symmTruncEReal h2M_pos.le)).continuousAt.tendsto).comp hx
  have ht_mu : Tendsto (fun n ↦ ∫ x in Ω, η x ∂(μsPosSeq n)) atTop
      (𝓝 (∫ x in Ω, η x ∂μsPos)) :=
    (tendstoNarrowOn_iff.mp hμsPos) η hη_cd.continuous ⟨Bη, hη_abs⟩
  have ht_J : Tendsto (fun n ↦
      ∫ x in Ω, hSeqM n x * ⟪pLaplaceVec p (renormGradU (huSeq n) x), gradient η x⟫_ℝ ∂volume)
      atTop (𝓝 (∫ x in Ω, hLimM M x *
        ⟪pLaplaceVec p (gradULim x), gradient η x⟫_ℝ ∂volume)) :=
    tendsto_integral_mul_inner_of_eLpNorm_one hhSeqM_m hhLimM_m hhSeqM_b hhLimM_b hh_ae
      hJn_int hJ_int hJ_L1 (hη_cd.continuous_gradient one_ne_zero).aestronglyMeasurable hGη hη_g
  have ht_f : Tendsto (fun n ↦ ∫ x in Ω, fSeq n x * (hSeqM n x * η x) ∂volume)
      atTop (𝓝 (∫ x in Ω, f x * (hLimM M x * η x) ∂volume)) :=
    tendsto_integral_mul_of_weakL1_ae hfSeq_int hf hf_weak
      (fun n ↦ (hhSeqM_m n).mul hη_cd.continuous.aestronglyMeasurable)
      (hhLimM_m.mul hη_cd.continuous.aestronglyMeasurable) hBη
      (fun n ↦ Eventually.of_forall fun x ↦ by
        rw [abs_mul]
        exact (mul_le_mul (hhSeqM_b n x) (hη_abs x) (abs_nonneg _) zero_le_one).trans_eq
          (one_mul _))
      (Eventually.of_forall fun x ↦ by
        rw [abs_mul]
        exact (mul_le_mul (hhLimM_b x) (hη_abs x) (abs_nonneg _) zero_le_one).trans_eq
          (one_mul _))
      (hh_ae.mono fun x hx ↦ hx.mul_const (η x))
  have ht_g : Tendsto
      (fun n ↦ ∫ x in Ω, hSeqM n x * ⟪gradient η x, gSeq n x⟫_ℝ ∂volume)
      atTop (𝓝 (∫ x in Ω, hLimM M x * ⟪gradient η x, g x⟫_ℝ ∂volume)) := by
    have hsw1 : ∀ n, (∫ x in Ω, hSeqM n x * ⟪gradient η x, gSeq n x⟫_ℝ ∂volume) =
        ∫ x in Ω, hSeqM n x * ⟪gSeq n x, gradient η x⟫_ℝ ∂volume := fun n ↦
      integral_congr_ae (Eventually.of_forall fun x ↦ by dsimp only; rw [real_inner_comm])
    have hsw2 : (∫ x in Ω, hLimM M x * ⟪gradient η x, g x⟫_ℝ ∂volume) =
        ∫ x in Ω, hLimM M x * ⟪g x, gradient η x⟫_ℝ ∂volume :=
      integral_congr_ae (Eventually.of_forall fun x ↦ by dsimp only; rw [real_inner_comm])
    simp_rw [hsw1]; rw [hsw2]
    exact tendsto_integral_mul_inner_of_eLpNorm_one hhSeqM_m hhLimM_m hhSeqM_b hhLimM_b hh_ae
      hgSeq_int hg_int hg_L1 (hη_cd.continuous_gradient one_ne_zero).aestronglyMeasurable
      hGη hη_g
  have ht_rhs : Tendsto (fun n ↦
      2 * (∫ x in Ω, η x ∂(μsPosSeq n)) -
      2 * (∫ x in Ω, hSeqM n x *
        ⟪pLaplaceVec p (renormGradU (huSeq n) x), gradient η x⟫_ℝ ∂volume) +
      2 * (∫ x in Ω, fSeq n x * (hSeqM n x * η x) ∂volume) +
      2 * (∫ x in Ω, hSeqM n x * ⟪gradient η x, gSeq n x⟫_ℝ ∂volume)) atTop
      (𝓝 (2 * (∫ x in Ω, η x ∂μsPos) -
        2 * (∫ x in Ω, hLimM M x *
          ⟪pLaplaceVec p (gradULim x), gradient η x⟫_ℝ ∂volume) +
        2 * (∫ x in Ω, f x * (hLimM M x * η x) ∂volume) +
        2 * (∫ x in Ω, hLimM M x * ⟪gradient η x, g x⟫_ℝ ∂volume))) :=
    (((tendsto_const_nhds.mul ht_mu).sub (tendsto_const_nhds.mul ht_J)).add
      (tendsto_const_nhds.mul ht_f)).add (tendsto_const_nhds.mul ht_g)
  have hev_rhs : ∀ᶠ n in atTop,
      2 * (∫ x in Ω, η x ∂(μsPosSeq n)) -
      2 * (∫ x in Ω, hSeqM n x *
        ⟪pLaplaceVec p (renormGradU (huSeq n) x), gradient η x⟫_ℝ ∂volume) +
      2 * (∫ x in Ω, fSeq n x * (hSeqM n x * η x) ∂volume) +
      2 * (∫ x in Ω, hSeqM n x * ⟪gradient η x, gSeq n x⟫_ℝ ∂volume) +
      2 * (C_p * C_st * Bη / M) * Cg < 2 * (∫ x in Ω, η x ∂μsPos) + ε := by
    refine (ht_rhs.add tendsto_const_nhds).eventually (Iio_mem_nhds ?_)
    linarith
  filter_upwards [hev_rhs, hgn_ev] with n hn_rhs hn_g
  have htail := renorm_tail_pos_eq hp1 hpN hΩ hΩb (huSeq n) h2M_pos hcd_r
    (fun t ht ↦ hr_z t (by linarith)) (fun t ht ↦ hr_o t ht)
    hη_cd hBη hGη hη_abs hη_g
  have hgt_lp : MemLp (renormGradTrunc (huSeq n) (2 * M)) (ENNReal.ofReal p)
      (volume.restrict Ω) :=
    (hasWeakDirichletGrad_iff.mp (hasWeakDirichletGrad_renormGradTrunc (huSeq n) h2M_pos)).2.2.1
  have hnorm_p_int := integrable_norm_rpow_of_memLp hp0 hgt_lp
  have hgn_q_int := integrable_norm_rpow_of_memLp hq0 (hgSeq_lp n)
  have hder_m : AEStronglyMeasurable
      (fun x ↦ deriv (rampPos M) (symmTruncEReal (2 * M) (uSeq n x)) * η x)
      (volume.restrict Ω) :=
    (((hcd_r.continuous_deriv le_rfl).measurable.comp
      ((continuous_symmTruncEReal h2M_pos.le).measurable.comp (huSeq n).1)).mul
      hη_cd.continuous.measurable).aestronglyMeasurable
  have hA_int : Integrable (fun x ↦ deriv (rampPos M) (symmTruncEReal (2 * M) (uSeq n x)) * η x *
      ‖renormGradTrunc (huSeq n) (2 * M) x‖ ^ p) (volume.restrict Ω) :=
    (hnorm_p_int.const_mul (C_st / M * Bη)).mono (hder_m.mul hnorm_p_int.aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ by
        have hd := hCst hM_pos (symmTruncEReal (2 * M) (uSeq n x))
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hd.1, abs_of_nonneg (hη_nn x),
          abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), Real.norm_eq_abs,
          abs_of_nonneg (mul_nonneg (mul_nonneg (div_nonneg hCst_pos.le hM_pos.le) hBη)
            (Real.rpow_nonneg (norm_nonneg _) _))]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul hd.2.1 (hη_b x) (hη_nn x) (div_nonneg hCst_pos.le hM_pos.le))
          (Real.rpow_nonneg (norm_nonneg _) _))
  have hg_term1_int : Integrable
      (fun x ↦ ⟪(deriv (rampPos M) (symmTruncEReal (2 * M) (uSeq n x)) * η x) •
        renormGradTrunc (huSeq n) (2 * M) x, gSeq n x⟫_ℝ) (volume.restrict Ω) := by
    have hsm : MemLp (fun x ↦ (deriv (rampPos M) (symmTruncEReal (2 * M) (uSeq n x)) * η x) •
        renormGradTrunc (huSeq n) (2 * M) x) (ENNReal.ofReal p) (volume.restrict Ω) :=
      (hgt_lp.const_smul (C_st / M * Bη)).mono (hder_m.smul hgt_lp.aestronglyMeasurable)
        (Eventually.of_forall fun x ↦ by
          have hd := hCst hM_pos (symmTruncEReal (2 * M) (uSeq n x))
          simp only [Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hd.1,
            abs_of_nonneg (hη_nn x), abs_of_nonneg (div_nonneg hCst_pos.le hM_pos.le),
            abs_of_nonneg hBη]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul hd.2.1 (hη_b x) (hη_nn x) (div_nonneg hCst_pos.le hM_pos.le))
            (norm_nonneg _))
    exact integrable_inner_of_memLp hp1 hsm (hgSeq_lp n)
  have hg_term2_int : Integrable (fun x ↦ hSeqM n x * ⟪gradient η x, gSeq n x⟫_ℝ)
      (volume.restrict Ω) :=
    ((hgSeq_int n).norm.const_mul Gη).mono
      ((hhSeqM_m n).mul ((hη_cd.continuous_gradient one_ne_zero).aestronglyMeasurable.inner
        (hgSeq_int n).aestronglyMeasurable))
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs,
          abs_of_nonneg (mul_nonneg hGη (norm_nonneg _))]
        calc |hSeqM n x| * |⟪gradient η x, gSeq n x⟫_ℝ|
            ≤ 1 * (‖gradient η x‖ * ‖gSeq n x‖) :=
              mul_le_mul (hhSeqM_b n x) (abs_real_inner_le_norm _ _) (abs_nonneg _) zero_le_one
          _ ≤ 1 * (Gη * ‖gSeq n x‖) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hη_g x) (norm_nonneg _))
                zero_le_one
          _ = Gη * ‖gSeq n x‖ := by ring)
  have hg_split : ∫ x in Ω, ⟪(deriv (rampPos M) (symmTruncEReal (2 * M) (uSeq n x)) * η x) •
      renormGradTrunc (huSeq n) (2 * M) x + hSeqM n x • gradient η x, gSeq n x⟫_ℝ ∂volume =
      (∫ x in Ω, ⟪(deriv (rampPos M) (symmTruncEReal (2 * M) (uSeq n x)) * η x) •
        renormGradTrunc (huSeq n) (2 * M) x, gSeq n x⟫_ℝ ∂volume) +
      (∫ x in Ω, hSeqM n x * ⟪gradient η x, gSeq n x⟫_ℝ ∂volume) := by
    rw [← integral_add hg_term1_int hg_term2_int]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [inner_add_left, inner_smul_left, inner_smul_left, RCLike.conj_to_real,
      RCLike.conj_to_real]
  have hyoung_int :
      ∫ x in Ω, ⟪(deriv (rampPos M) (symmTruncEReal (2 * M) (uSeq n x)) * η x) •
        renormGradTrunc (huSeq n) (2 * M) x, gSeq n x⟫_ℝ ∂volume ≤
      (1 / 2 : ℝ) * (∫ x in Ω, deriv (rampPos M) (symmTruncEReal (2 * M) (uSeq n x)) * η x *
        ‖renormGradTrunc (huSeq n) (2 * M) x‖ ^ p ∂volume) +
      (C_p * C_st * Bη / M) * (∫ x in Ω, ‖gSeq n x‖ ^ q ∂volume) := by
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add (hA_int.const_mul _) (hgn_q_int.const_mul _)]
    refine integral_mono hg_term1_int
      ((hA_int.const_mul _).add (hgn_q_int.const_mul _)) fun x ↦ ?_
    have hd := hCst hM_pos (symmTruncEReal (2 * M) (uSeq n x))
    have hw_nn : 0 ≤ deriv (rampPos M) (symmTruncEReal (2 * M) (uSeq n x)) * η x :=
      mul_nonneg hd.1 (hη_nn x)
    have hya : 0 ≤ c_p * ‖renormGradTrunc (huSeq n) (2 * M) x‖ :=
      mul_nonneg hcp_pos.le (norm_nonneg _)
    have hyb : 0 ≤ c_p⁻¹ * ‖gSeq n x‖ :=
      mul_nonneg (inv_nonneg.mpr hcp_pos.le) (norm_nonneg _)
    have hy := Real.young_inequality_of_nonneg hya hyb hpq
    have hcp_pow : c_p ^ p = p / 2 := by
      dsimp only [c_p]
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hp0.ne', Real.rpow_one]
    have hy_simp : ‖renormGradTrunc (huSeq n) (2 * M) x‖ * ‖gSeq n x‖ ≤
        (1 / 2 : ℝ) * ‖renormGradTrunc (huSeq n) (2 * M) x‖ ^ p + C_p * ‖gSeq n x‖ ^ q := by
      have hlhs : (c_p * ‖renormGradTrunc (huSeq n) (2 * M) x‖) * (c_p⁻¹ * ‖gSeq n x‖) =
          ‖renormGradTrunc (huSeq n) (2 * M) x‖ * ‖gSeq n x‖ := by
        field_simp [hcp_pos.ne']
      have hrhs1 : (c_p * ‖renormGradTrunc (huSeq n) (2 * M) x‖) ^ p / p =
          (1 / 2 : ℝ) * ‖renormGradTrunc (huSeq n) (2 * M) x‖ ^ p := by
        rw [Real.mul_rpow hcp_pos.le (norm_nonneg _), hcp_pow]; field_simp [hp0.ne']
      have hrhs2 : (c_p⁻¹ * ‖gSeq n x‖) ^ q / q = C_p * ‖gSeq n x‖ ^ q := by
        rw [Real.mul_rpow (inv_nonneg.mpr hcp_pos.le) (norm_nonneg _)]; dsimp only [C_p]; ring
      linarith
    have hw_le :
        deriv (rampPos M) (symmTruncEReal (2 * M) (uSeq n x)) * η x ≤ C_st * Bη / M := by
      calc deriv (rampPos M) (symmTruncEReal (2 * M) (uSeq n x)) * η x
          ≤ (C_st / M) * Bη :=
            mul_le_mul hd.2.1 (hη_b x) (hη_nn x) (div_nonneg hCst_pos.le hM_pos.le)
        _ = C_st * Bη / M := by ring
    calc ⟪(deriv (rampPos M) (symmTruncEReal (2 * M) (uSeq n x)) * η x) •
            renormGradTrunc (huSeq n) (2 * M) x, gSeq n x⟫_ℝ
        = (deriv (rampPos M) (symmTruncEReal (2 * M) (uSeq n x)) * η x) *
            ⟪renormGradTrunc (huSeq n) (2 * M) x, gSeq n x⟫_ℝ := by
          rw [inner_smul_left]; simp
      _ ≤ (deriv (rampPos M) (symmTruncEReal (2 * M) (uSeq n x)) * η x) *
            (‖renormGradTrunc (huSeq n) (2 * M) x‖ * ‖gSeq n x‖) :=
          mul_le_mul_of_nonneg_left (real_inner_le_norm _ _) hw_nn
      _ ≤ (deriv (rampPos M) (symmTruncEReal (2 * M) (uSeq n x)) * η x) *
            ((1 / 2 : ℝ) * ‖renormGradTrunc (huSeq n) (2 * M) x‖ ^ p + C_p * ‖gSeq n x‖ ^ q) :=
          mul_le_mul_of_nonneg_left hy_simp hw_nn
      _ ≤ (1 / 2 : ℝ) * (deriv (rampPos M) (symmTruncEReal (2 * M) (uSeq n x)) * η x *
            ‖renormGradTrunc (huSeq n) (2 * M) x‖ ^ p) +
          (C_p * C_st * Bη / M) * ‖gSeq n x‖ ^ q := by
          have h2 : (deriv (rampPos M) (symmTruncEReal (2 * M) (uSeq n x)) * η x) *
              (C_p * ‖gSeq n x‖ ^ q) ≤ (C_p * C_st * Bη / M) * ‖gSeq n x‖ ^ q := by
            calc (deriv (rampPos M) (symmTruncEReal (2 * M) (uSeq n x)) * η x) *
                  (C_p * ‖gSeq n x‖ ^ q)
                ≤ (C_st * Bη / M) * (C_p * ‖gSeq n x‖ ^ q) :=
                  mul_le_mul_of_nonneg_right hw_le
                    (mul_nonneg hCp_nn (Real.rpow_nonneg (norm_nonneg _) _))
              _ = (C_p * C_st * Bη / M) * ‖gSeq n x‖ ^ q := by ring
          linarith
  have hgn_mul : 2 * (C_p * C_st * Bη / M) * (∫ x in Ω, ‖gSeq n x‖ ^ q ∂volume) ≤
      2 * (C_p * C_st * Bη / M) * Cg :=
    mul_le_mul_of_nonneg_left hn_g (by positivity)
  change (∫ x in Ω, deriv (rampPos M) (symmTruncEReal (2 * M) (uSeq n x)) * η x *
      ‖renormGradTrunc (huSeq n) (2 * M) x‖ ^ p ∂volume) +
    (∫ x in Ω, hSeqM n x * ⟪pLaplaceVec p (renormGradU (huSeq n) x), gradient η x⟫_ℝ ∂volume) -
    (∫ x in Ω, η x ∂(μsPosSeq n)) =
    (∫ x in Ω, fSeq n x * (hSeqM n x * η x) ∂volume) +
    (∫ x in Ω, ⟪(deriv (rampPos M) (symmTruncEReal (2 * M) (uSeq n x)) * η x) •
      renormGradTrunc (huSeq n) (2 * M) x + hSeqM n x • gradient η x,
      gSeq n x⟫_ℝ ∂volume) at htail
  rw [hg_split] at htail
  linarith

/-- Negative transition-layer energy bound: sign-symmetric counterpart of
`eventually_integral_deriv_rampPos_le` (via `isSignedRenormalizedPLaplaceSol_neg`), bounding the
negative ramp-transition energy `∫_Ω (-(rampNeg M)'(T_{2M}(u_n))) η ‖∇T_{2M}(u_n)‖^p` by
`2 ∫_Ω η dμsNeg + ε` for all sufficiently large `M` and eventually all `n`. -/
theorem eventually_integral_deriv_rampNeg_le {p : ℝ}
    (hp1 : 1 < p) (hpN : p ≤ (N : ℝ))
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {μ₀PosSeq μ₀NegSeq μsPosSeq μsNegSeq : ℕ → Measure (EuclideanSpace ℝ (Fin N))}
    {fSeq : ℕ → EuclideanSpace ℝ (Fin N) → ℝ}
    {gSeq : ℕ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {uSeq : ℕ → EuclideanSpace ℝ (Fin N) → EReal}
    (huSeq : ∀ n, IsSignedRenormalizedPLaplaceSol p Ω (μ₀PosSeq n) (μ₀NegSeq n)
      (μsPosSeq n) (μsNegSeq n) (fSeq n) (gSeq n) (uSeq n))
    {μsNeg : Measure (EuclideanSpace ℝ (Fin N))}
    {f : EuclideanSpace ℝ (Fin N) → ℝ}
    {g : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hf : IntegrableOn f Ω volume)
    (hf_weak : ∀ ψ : EuclideanSpace ℝ (Fin N) → ℝ,
      Measurable ψ → (∃ M : ℝ, ∀ x, |ψ x| ≤ M) →
      Tendsto (fun n ↦ ∫ x in Ω, fSeq n x * ψ x ∂volume) atTop
        (𝓝 (∫ x in Ω, f x * ψ x ∂volume)))
    (hg_lp : MemLp g (ENNReal.ofReal (p / (p - 1))) (volume.restrict Ω))
    (hg_conv : Tendsto (fun n ↦ eLpNorm (fun x ↦ gSeq n x - g x)
      (ENNReal.ofReal (p / (p - 1))) (volume.restrict Ω)) atTop (𝓝 0))
    (hμsNeg : TendstoNarrowOn Ω atTop μsNegSeq μsNeg)
    {uLim : EuclideanSpace ℝ (Fin N) → EReal}
    {gradULim : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hu_fin : ∀ᵐ x ∂(volume.restrict Ω), uLim x ≠ ⊥ ∧ uLim x ≠ ⊤)
    (hu_ae : ∀ᵐ x ∂(volume.restrict Ω), Tendsto (fun n ↦ uSeq n x) atTop (𝓝 (uLim x)))
    (hJ_int : Integrable (fun x ↦ pLaplaceVec p (gradULim x)) (volume.restrict Ω))
    (hJ_L1 : Tendsto (fun n ↦ eLpNorm
      (fun x ↦ pLaplaceVec p (renormGradU (huSeq n) x) - pLaplaceVec p (gradULim x))
      1 (volume.restrict Ω)) atTop (𝓝 0))
    {η : EuclideanSpace ℝ (Fin N) → ℝ} (hη_cd : ContDiff ℝ 1 η)
    {Bη Gη : ℝ} (hBη : 0 ≤ Bη) (hGη : 0 ≤ Gη)
    (hη_nn : ∀ x, 0 ≤ η x) (hη_b : ∀ x, η x ≤ Bη)
    (hη_g : ∀ x, ‖gradient η x‖ ≤ Gη)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ M₀ : ℝ, 0 < M₀ ∧ ∀ M : ℝ, M₀ ≤ M → ∀ᶠ n in atTop,
      ∫ x in Ω, (-deriv (rampNeg M) (symmTruncEReal (2 * M) (uSeq n x))) * η x *
        ‖renormGradTrunc (huSeq n) (2 * M) x‖ ^ p ∂volume ≤
          2 * (∫ x in Ω, η x ∂μsNeg) + ε := by
  have hneg := eventually_integral_deriv_rampPos_le (uLim := -uLim) (gradULim := -gradULim)
    hp1 hpN hΩ hΩb (fun n ↦ isSignedRenormalizedPLaplaceSol_neg hp1 hΩ (huSeq n)) hf.neg
    (fun ψ hψm hψb ↦ by
      have h1 : ∀ n, ∫ x in Ω, (-fSeq n) x * ψ x ∂volume =
          -(∫ x in Ω, fSeq n x * ψ x ∂volume) := fun n ↦ by
        rw [← integral_neg]; refine integral_congr_ae (Eventually.of_forall fun x ↦ by simp)
      have h2 : ∫ x in Ω, (-f) x * ψ x ∂volume = -(∫ x in Ω, f x * ψ x ∂volume) := by
        rw [← integral_neg]; refine integral_congr_ae (Eventually.of_forall fun x ↦ by simp)
      simp_rw [h1]; rw [h2]; exact (hf_weak ψ hψm hψb).neg)
    hg_lp.neg
    (by
      refine hg_conv.congr fun n ↦ ?_
      have heq : (fun x ↦ (-gSeq n) x - (-g) x) = -(fun x ↦ gSeq n x - g x) :=
        funext fun x ↦ by simp only [Pi.neg_apply]; abel
      rw [heq, eLpNorm_neg])
    hμsNeg
    (hu_fin.mono fun x ⟨hb, ht⟩ ↦
      ⟨fun h ↦ ht (by simpa using congrArg Neg.neg h),
       fun h ↦ hb (by simpa using congrArg Neg.neg h)⟩)
    (hu_ae.mono fun x hx ↦ continuous_neg.continuousAt.tendsto.comp hx)
    (hJ_int.neg.congr (Eventually.of_forall fun x ↦ by simp [pLaplaceVec_neg]))
    (by
      refine hJ_L1.congr fun n ↦ ?_
      have hae : (fun x ↦ pLaplaceVec p (renormGradU
          (isSignedRenormalizedPLaplaceSol_neg hp1 hΩ (huSeq n)) x) -
          pLaplaceVec p ((-gradULim) x)) =ᵐ[volume.restrict Ω]
          -(fun x ↦ pLaplaceVec p (renormGradU (huSeq n) x) - pLaplaceVec p (gradULim x)) := by
        filter_upwards [renormGradU_neg_ae hp1 hΩ hΩb (huSeq n)] with x hx
        simp only [hx, Pi.neg_apply, pLaplaceVec_neg]
        abel
      rw [eLpNorm_congr_ae hae, eLpNorm_neg])
    hη_cd hBη hGη hη_nn hη_b hη_g hε
  obtain ⟨M₀, hM₀, hbound⟩ := hneg
  refine ⟨M₀, hM₀, fun M hM ↦ ?_⟩
  have hM_pos : 0 < M := hM₀.trans_le hM
  have h2M_pos : 0 < 2 * M := by linarith
  filter_upwards [hbound M hM] with n hn
  refine le_trans ?_ hn
  refine le_of_eq (integral_congr_ae ?_)
  filter_upwards [renormGradTrunc_neg_ae hp1 hΩ hΩb (huSeq n) h2M_pos] with x hg
  have hd := (rampNeg_props hM_pos).2.2.2.2 (symmTruncEReal (2 * M) (uSeq n x))
  have htr : symmTruncEReal (2 * M) ((-uSeq n) x) = -symmTruncEReal (2 * M) (uSeq n x) :=
    symmTruncEReal_neg (by linarith) (uSeq n x)
  have hgr : ‖renormGradTrunc (isSignedRenormalizedPLaplaceSol_neg hp1 hΩ (huSeq n)) (2 * M) x‖ =
      ‖renormGradTrunc (huSeq n) (2 * M) x‖ := by
    rw [hg, Pi.neg_apply, norm_neg]
  rw [htr, hgr, hd, neg_neg]

end RampEnergyBounds

end TauCeti.PDE

end
