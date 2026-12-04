/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.SemigroupMultiplier.Oscillation

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Bounded `P`-Harmonic Weights, Doob `h`-Transform, and Hölder Kernel Estimates

Existence and uniqueness of a bounded positive `P`-harmonic weight `ω` for symmetric heat kernels
satisfying polynomial volume doubling, upper and lower Gaussian bounds, joint measurability,
a.e. Chapman–Kolmogorov `HasChapmanKolmogorov`, and positive finite ball volumes, together with
the Doob `h`-transform Markov kernel, weighted pointwise and `L¹` Hölder regularity estimates,
and concrete examples and sharpness counterexamples on `(ℝ, volume)`.

## Main declarations

* `MeasureTheory.IsHarmonicWeight`: predicate for a measurable function `ω : Y → ℝ` bounded above
  and away from `0` satisfying `∫ y, P t x y * ω y ∂μ = ω x` for all `t > 0` and `x : Y`.
* `MeasureTheory.exists_isHarmonicWeight_normalized`, `MeasureTheory.exists_isHarmonicWeight`:
  direct Cauchy construction `ω(x) = lim_{t → ∞} heatMass μ P t x / heatMass μ P t x₀` using
  `oscillation_decay_holder` (no Arzelà–Ascoli, compactness, or separability required).
* `MeasureTheory.isHarmonic_ratio_eq_const`,
  `MeasureTheory.isHarmonicWeight_unique_up_to_pos_scalar`,
  `MeasureTheory.isHarmonicWeight_unique_of_eq_at`: Liouville rigidity and uniqueness of `ω` up to
  positive scaling.
* `MeasureTheory.doobMeasure`, `MeasureTheory.doobKernel`: Doob `h`-transform weighted measure
  `dμ̃ = ω² dμ` and Markov kernel `P̃_t(x, y) = P_t(x, y) / (ω(x) ω(y))`, preserving symmetry,
  joint measurability, Markov property (`∫ P̃_t(x, y) dμ̃(y) = 1`), `(D)`, `(UG)`, `(LG)`, and both
  a.e. and pointwise Chapman–Kolmogorov.
* `MeasureTheory.regKernel` propagation, `MeasureTheory.IsHarmonicWeight.holder_regKernel_div`,
  `MeasureTheory.IsHarmonicWeight.holder_kernel_div_ae`,
  `MeasureTheory.IsHarmonicWeight.holder_kernel_div`: pointwise weighted Hölder regularity for
  `regKernel μ P t x y / ω y` everywhere (and for `P t x y / ω y` a.e. under `HasChapmanKolmogorov`
  and everywhere under `HasPointwiseChapmanKolmogorov`).
* `MeasureTheory.IsHarmonicWeight.lintegral_abs_sub_kernel_div_le`,
  `MeasureTheory.IsHarmonicWeight.integral_abs_sub_kernel_div_le`: `L¹` Hölder continuity
  `∫ |P_t(x, y)/ω(y) - P_t(x, z)/ω(z)| dμ(x) ≤ C (dist y z / √t)^γ` under only a.e.
  `HasChapmanKolmogorov`.
* `MeasureTheory.perturbedGaussianKernel`: concrete counterexample on `(ℝ, volume)` showing that
  pointwise `holder_kernel_div` fails if `HasPointwiseChapmanKolmogorov` is weakened to a.e.
  `HasChapmanKolmogorov`.
-/

namespace MeasureTheory

/-- A bounded-above-and-below multiplicative function `lam : (0, ∞) → (0, ∞)` is constantly `1`. -/
private lemma multiplicative_eq_one_of_bounds {lam : ℝ → ℝ} {L_lo L_hi : ℝ}
    (hlo : 0 < L_lo)
    (hb : ∀ t : ℝ, 0 < t → L_lo ≤ lam t ∧ lam t ≤ L_hi)
    (hmul : ∀ s : ℝ, 0 < s → ∀ t : ℝ, 0 < t → lam (s + t) = lam s * lam t) :
    ∀ s : ℝ, 0 < s → lam s = 1 := by
  have hpow : ∀ (s : ℝ), 0 < s → ∀ n : ℕ, lam (((n + 1 : ℕ) : ℝ) * s) = lam s ^ (n + 1) := by
    intro s hs n
    induction n with
    | zero => simp
    | succ n ih =>
      have hpos : 0 < ((n + 1 : ℕ) : ℝ) * s := by positivity
      have heq : (((n + 1 + 1 : ℕ) : ℝ) * s) = ((n + 1 : ℕ) : ℝ) * s + s := by push_cast; ring
      rw [heq, hmul _ hpos s hs, ih, ← pow_succ]
  intro s hs
  have hls_pos : 0 < lam s := hlo.trans_le (hb s hs).1
  rcases lt_trichotomy (lam s) 1 with hlt | heq | hgt
  · have hten := tendsto_pow_atTop_nhds_zero_of_lt_one hls_pos.le hlt
    obtain ⟨n, hn⟩ := (hten.eventually (gt_mem_nhds hlo)).exists
    have hge : L_lo ≤ lam s ^ (n + 1) := by
      rw [← hpow s hs n]; exact (hb _ (by positivity)).1
    have hle_n : lam s ^ (n + 1) ≤ lam s ^ n := by
      rw [pow_succ]; nlinarith [pow_nonneg hls_pos.le n]
    linarith
  · exact heq
  · obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (max L_hi 1) hgt
    have hle : lam s ^ (n + 1) ≤ L_hi := by
      rw [← hpow s hs n]; exact (hb _ (by positivity)).2
    have hge_n : lam s ^ n ≤ lam s ^ (n + 1) := by
      rw [pow_succ]; nlinarith [pow_nonneg hls_pos.le n]
    linarith [le_max_left L_hi 1]

end MeasureTheory

@[expose] public section

noncomputable section

open scoped ENNReal NNReal Topology
open Filter Metric Set PaperLib.MeasureTheory

namespace MeasureTheory

/-! ### 1. Harmonic Weight Predicate and API -/

section Defs

variable {Y : Type*} [MeasurableSpace Y] {μ : Measure Y}

/-- A function `ω : Y → ℝ` is a bounded positive `P`-harmonic weight if it is measurable,
bounded above and below away from `0`, and satisfies `∫ y, P t x y * ω y ∂μ = ω x` for all
`t > 0` and all `x : Y`. -/
def IsHarmonicWeight (μ : Measure Y) (P : ℝ → Y → Y → ℝ) (ω : Y → ℝ) : Prop :=
  Measurable ω ∧
  (∃ c C : ℝ, 0 < c ∧ c ≤ C ∧ ∀ x : Y, c ≤ ω x ∧ ω x ≤ C) ∧
  ∀ t : ℝ, 0 < t → ∀ x : Y, ∫ y, P t x y * ω y ∂μ = ω x

/-- Definitional unfolding of `MeasureTheory.IsHarmonicWeight`. -/
theorem isHarmonicWeight_def (μ : Measure Y) (P : ℝ → Y → Y → ℝ) (ω : Y → ℝ) :
    IsHarmonicWeight μ P ω =
      (Measurable ω ∧
        (∃ c C : ℝ, 0 < c ∧ c ≤ C ∧ ∀ x : Y, c ≤ ω x ∧ ω x ≤ C) ∧
        ∀ t : ℝ, 0 < t → ∀ x : Y, ∫ y, P t x y * ω y ∂μ = ω x) :=
  rfl

/-- Logical characterization of `MeasureTheory.IsHarmonicWeight`. -/
@[grind =]
theorem isHarmonicWeight_iff {P : ℝ → Y → Y → ℝ} {ω : Y → ℝ} :
    IsHarmonicWeight μ P ω ↔
      Measurable ω ∧
      (∃ c C : ℝ, 0 < c ∧ c ≤ C ∧ ∀ x : Y, c ≤ ω x ∧ ω x ≤ C) ∧
      ∀ t : ℝ, 0 < t → ∀ x : Y, ∫ y, P t x y * ω y ∂μ = ω x :=
  Iff.rfl

/-- A bounded harmonic weight is measurable. -/
theorem IsHarmonicWeight.measurable {P : ℝ → Y → Y → ℝ} {ω : Y → ℝ}
    (h : IsHarmonicWeight μ P ω) : Measurable ω := h.1

/-- A bounded harmonic weight admits uniform positive lower and upper bounds. -/
theorem IsHarmonicWeight.bounds {P : ℝ → Y → Y → ℝ} {ω : Y → ℝ}
    (h : IsHarmonicWeight μ P ω) :
    ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧ ∀ x : Y, c ≤ ω x ∧ ω x ≤ C := h.2.1

/-- A bounded harmonic weight is strictly positive everywhere. -/
theorem IsHarmonicWeight.pos {P : ℝ → Y → Y → ℝ} {ω : Y → ℝ}
    (h : IsHarmonicWeight μ P ω) (x : Y) : 0 < ω x := by
  obtain ⟨c, _, hc, _, hb⟩ := h.bounds
  exact hc.trans_le (hb x).1

/-- A bounded harmonic weight is nonzero everywhere. -/
theorem IsHarmonicWeight.ne_zero {P : ℝ → Y → Y → ℝ} {ω : Y → ℝ}
    (h : IsHarmonicWeight μ P ω) (x : Y) : ω x ≠ 0 := (h.pos x).ne'

/-- Pointwise `P`-harmonicity `∫ y, P t x y * ω y ∂μ = ω x` for every `t > 0` and `x : Y`. -/
theorem IsHarmonicWeight.harmonic {P : ℝ → Y → Y → ℝ} {ω : Y → ℝ}
    (h : IsHarmonicWeight μ P ω) {t : ℝ} (ht : 0 < t) (x : Y) :
    ∫ y, P t x y * ω y ∂μ = ω x := h.2.2 t ht x

/-- Positive scalar multiples of a bounded harmonic weight remain bounded harmonic weights. -/
theorem IsHarmonicWeight.const_mul {P : ℝ → Y → Y → ℝ} {ω : Y → ℝ}
    (h : IsHarmonicWeight μ P ω) {κ : ℝ} (hκ : 0 < κ) :
    IsHarmonicWeight μ P (fun x ↦ κ * ω x) := by
  obtain ⟨c, C, hc, hle, hb⟩ := h.bounds
  refine ⟨measurable_const.mul h.measurable,
    ⟨κ * c, κ * C, by positivity, by gcongr, fun x ↦
      ⟨mul_le_mul_of_nonneg_left (hb x).1 hκ.le,
       mul_le_mul_of_nonneg_left (hb x).2 hκ.le⟩⟩, fun t ht x ↦ ?_⟩
  calc ∫ y, P t x y * (κ * ω y) ∂μ
    _ = ∫ y, κ * (P t x y * ω y) ∂μ := by congr 1; ext y; ring
    _ = κ * ∫ y, P t x y * ω y ∂μ := integral_const_mul κ _
    _ = κ * ω x := by rw [h.harmonic ht x]

end Defs

/-! ### 2. Existence and Uniqueness of the Harmonic Weight -/

section ExistenceUniqueness

variable {Y : Type*} [PseudoMetricSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
  {μ : Measure Y}

/-- Existence of a normalized bounded `P`-harmonic weight `ω` with `ω x₀ = 1` via direct
Cauchy convergence of `t ↦ heatMass μ P t x / heatMass μ P t x₀` as `t → ∞`. Requires no
separability, compactness, or Arzelà–Ascoli theorem. -/
theorem exists_isHarmonicWeight_normalized {P : ℝ → Y → Y → ℝ} {d C_d C₁ c₁ C₂ c₂ : ℝ}
    (hD : IsPolyDoublingMeasure μ d C_d) (hUG : HasUpperGaussianBound μ P C₂ c₂)
    (hLG : HasLowerGaussianBound μ P C₁ c₁)
    (hSymm : ∀ t : ℝ, 0 < t → ∀ x y : Y, P t x y = P t y x)
    (hMeas : ∀ t : ℝ, 0 < t → Measurable (Function.uncurry (P t)))
    (hCK : HasChapmanKolmogorov μ P)
    (hBall : ∀ x : Y, ∀ r > 0, 0 < μ (ball x r) ∧ μ (ball x r) < ⊤)
    (x₀ : Y) :
    ∃ ω : Y → ℝ, IsHarmonicWeight μ P ω ∧ ω x₀ = 1 := by
  obtain ⟨a₂, ha₂_pos, ha₂_le⟩ := exists_heatMass_le hD hUG hSymm
  set a₁ : ℝ := C₁ * Real.exp (-1 / c₁)
  have ha₁_pos : 0 < a₁ := by have := hLG.1; positivity
  set u : ℝ → Y → ℝ := fun t x ↦ heatMass μ P t x
  have hu_bounds : ∀ t : ℝ, 0 < t → ∀ x : Y, a₁ ≤ u t x ∧ u t x ≤ a₂ := fun t ht x ↦
    ⟨le_heatMass hD hUG hLG hSymm hMeas hBall ht x, (ha₂_le t ht x).2⟩
  have ha₁_le_a₂ : a₁ ≤ a₂ :=
    (hu_bounds 1 zero_lt_one x₀).1.trans (hu_bounds 1 zero_lt_one x₀).2
  have hu_meas : ∀ t > 0, Measurable (u t) := fun t ht ↦ measurable_heatMass hD hMeas hBall ht
  have hu_add : ∀ s > 0, ∀ τ > 0, ∀ x : Y, u (s + τ) x = ∫ w, P s x w * u τ w ∂μ :=
    fun s hs τ hτ x ↦ heatMass_add hD hUG hSymm hMeas hCK hBall hs hτ x
  obtain ⟨γ, C_osc, hγ_pos, hC_osc_pos, hosc⟩ :=
    oscillation_decay_holder hD hUG hLG hSymm hMeas hBall ha₁_pos ha₁_le_a₂
  set h : ℝ → Y → ℝ := fun t x ↦ u t x / u t x₀
  have hh_bounds : ∀ t > 0, ∀ x : Y, a₁ / a₂ ≤ h t x ∧ h t x ≤ a₂ / a₁ := fun t ht x ↦ by
    have hx := hu_bounds t ht x
    have hx0 := hu_bounds t ht x₀
    have h0_pos : 0 < u t x₀ := ha₁_pos.trans_le hx0.1
    refine ⟨?_, ?_⟩
    · exact div_le_div₀ (ha₁_pos.le.trans hx.1) hx.1 h0_pos hx0.2
    · exact div_le_div₀ ha₂_pos.le hx.2 ha₁_pos hx0.1
  have hh_cauchy_est : ∀ t₁ t₂ : ℝ, 0 < t₁ → t₁ ≤ t₂ → ∀ x : Y,
      |h t₂ x - h t₁ x| ≤ (a₂ / a₁) ^ 2 * C_osc * (dist x x₀ / Real.sqrt t₁) ^ γ := by
    intro t₁ t₂ ht₁ hle x
    rcases eq_or_lt_of_le hle with rfl | hlt
    · simp only [sub_self, abs_zero]; positivity
    · set Δ : ℝ := t₂ - t₁
      have hΔ : 0 < Δ := sub_pos.mpr hlt
      have ht₂ : 0 < t₂ := ht₁.trans hlt
      have ht₂_eq : t₁ + Δ = t₂ := by dsimp [Δ]; ring
      have hratio_osc : ∀ τ > 0, ∀ p q : Y,
          |u (τ + Δ) p / u τ p - u (τ + Δ) q / u τ q| ≤ a₂ / a₁ := fun τ hτ p q ↦ by
        have hp1 : 0 ≤ u (τ + Δ) p / u τ p :=
          div_nonneg (ha₁_pos.le.trans (hu_bounds _ (add_pos hτ hΔ) p).1)
            (ha₁_pos.le.trans (hu_bounds _ hτ p).1)
        have hp2 : u (τ + Δ) p / u τ p ≤ a₂ / a₁ :=
          div_le_div₀ ha₂_pos.le (hu_bounds _ (add_pos hτ hΔ) p).2 ha₁_pos (hu_bounds _ hτ p).1
        have hq1 : 0 ≤ u (τ + Δ) q / u τ q :=
          div_nonneg (ha₁_pos.le.trans (hu_bounds _ (add_pos hτ hΔ) q).1)
            (ha₁_pos.le.trans (hu_bounds _ hτ q).1)
        have hq2 : u (τ + Δ) q / u τ q ≤ a₂ / a₁ :=
          div_le_div₀ ha₂_pos.le (hu_bounds _ (add_pos hτ hΔ) q).2 ha₁_pos (hu_bounds _ hτ q).1
        rw [abs_le]; constructor <;> linarith
      have hdec := hosc (fun τ w ↦ u (τ + Δ) w) u (a₂ / a₁) (by positivity)
        hu_meas (fun τ hτ ↦ hu_meas (τ + Δ) (add_pos hτ hΔ)) hu_bounds hu_add
        (fun s hs τ hτ w ↦ by rw [add_assoc]; exact hu_add s hs (τ + Δ) (add_pos hτ hΔ) w)
        hratio_osc t₁ ht₁ x x₀
      rw [ht₂_eq] at hdec
      have hu1x : 0 < u t₁ x := ha₁_pos.trans_le (hu_bounds t₁ ht₁ x).1
      have hu1x0 : 0 < u t₁ x₀ := ha₁_pos.trans_le (hu_bounds t₁ ht₁ x₀).1
      have hu2x0 : 0 < u t₂ x₀ := ha₁_pos.trans_le (hu_bounds t₂ ht₂ x₀).1
      have halg : h t₂ x - h t₁ x =
          (u t₁ x / u t₂ x₀) * (u t₂ x / u t₁ x - u t₂ x₀ / u t₁ x₀) := by
        dsimp [h]; field_simp [hu1x.ne', hu1x0.ne', hu2x0.ne']
      have hfac : u t₁ x / u t₂ x₀ ≤ a₂ / a₁ :=
        div_le_div₀ ha₂_pos.le (hu_bounds t₁ ht₁ x).2 ha₁_pos (hu_bounds t₂ ht₂ x₀).1
      rw [halg, abs_mul, abs_of_pos (div_pos hu1x hu2x0)]
      calc (u t₁ x / u t₂ x₀) * |u t₂ x / u t₁ x - u t₂ x₀ / u t₁ x₀|
        _ ≤ (a₂ / a₁) * (C_osc * (dist x x₀ / Real.sqrt t₁) ^ γ * (a₂ / a₁)) :=
          mul_le_mul hfac hdec (abs_nonneg _) (by positivity)
        _ = (a₂ / a₁) ^ 2 * C_osc * (dist x x₀ / Real.sqrt t₁) ^ γ := by ring
  have hten_zero : ∀ x : Y,
      Tendsto (fun t : ℝ ↦ (a₂ / a₁) ^ 2 * C_osc * (dist x x₀ / Real.sqrt t) ^ γ)
        atTop (𝓝 0) := fun x ↦ by
    have hsqrt : Tendsto Real.sqrt atTop atTop :=
      Real.tendsto_sqrt_atTop
    have hdiv : Tendsto (fun t : ℝ ↦ dist x x₀ / Real.sqrt t) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hsqrt
    have hrpow : Tendsto (fun t : ℝ ↦ (dist x x₀ / Real.sqrt t) ^ γ) atTop (𝓝 0) := by
      have h0 : (0 : ℝ) ^ γ = 0 := Real.zero_rpow hγ_pos.ne'
      rw [← h0]
      exact (Real.continuous_rpow_const hγ_pos.le).continuousAt.tendsto.comp hdiv
    simpa [mul_zero] using hrpow.const_mul ((a₂ / a₁) ^ 2 * C_osc)
  have hcauchy_seq : ∀ x : Y, CauchySeq (fun n : ℕ ↦ h ((n : ℝ) + 1) x) := fun x ↦ by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hten := (hten_zero x).comp
      (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hten) ε hε
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    rw [Real.dist_eq]
    wlog hmn : m ≤ n generalizing m n
    · rw [abs_sub_comm]; exact this n hn m hm (le_of_not_ge hmn)
    have ht1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hle : (m : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hmn 1
    have hbound := hh_cauchy_est ((m : ℝ) + 1) ((n : ℝ) + 1) ht1 hle x
    have hNm := hN m hm
    dsimp only [Function.comp_apply] at hNm
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (by positivity)
      (Real.rpow_nonneg (div_nonneg dist_nonneg (Real.sqrt_nonneg _)) γ))] at hNm
    rw [abs_sub_comm]
    exact hbound.trans_lt hNm
  set ω : Y → ℝ := fun x ↦ limUnder atTop (fun n : ℕ ↦ h ((n : ℝ) + 1) x)
  have hω_tendsto_nat : ∀ x : Y, Tendsto (fun n : ℕ ↦ h ((n : ℝ) + 1) x) atTop (𝓝 (ω x)) :=
    fun x ↦ (cauchySeq_tendsto_of_complete (hcauchy_seq x)).choose_spec.trans_eq
      (by exact congrArg nhds (tendsto_nhds_unique
        (cauchySeq_tendsto_of_complete (hcauchy_seq x)).choose_spec
        (tendsto_nhds_limUnder ⟨_, (cauchySeq_tendsto_of_complete (hcauchy_seq x)).choose_spec⟩)))
  have hω_tendsto_real : ∀ x : Y, Tendsto (fun t : ℝ ↦ h t x) atTop (𝓝 (ω x)) := fun x ↦ by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp (hω_tendsto_nat x)) (ε / 2) (half_pos hε)
    obtain ⟨T₂, hT₂⟩ := (Metric.tendsto_atTop.mp (hten_zero x)) (ε / 2) (half_pos hε)
    set N : ℕ := max N₁ (Nat.ceil (max T₂ 1))
    refine ⟨(N : ℝ) + 1, fun t ht ↦ ?_⟩
    have hN1 : N₁ ≤ N := le_max_left _ _
    have hNT : T₂ ≤ (N : ℝ) + 1 := by
      have : max T₂ 1 ≤ (N : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast le_max_right N₁ _)
      linarith [le_max_left T₂ 1]
    have h1 := hN₁ N hN1
    have h2 := hT₂ ((N : ℝ) + 1) hNT
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (by positivity)
      (Real.rpow_nonneg (div_nonneg dist_nonneg (Real.sqrt_nonneg _)) γ))] at h2
    have h3 := hh_cauchy_est ((N : ℝ) + 1) t (by positivity) ht x
    rw [Real.dist_eq] at h1 ⊢
    calc |h t x - ω x|
      _ ≤ |h t x - h ((N : ℝ) + 1) x| + |h ((N : ℝ) + 1) x - ω x| := abs_sub_le _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add (h3.trans_lt h2) h1
      _ = ε := add_halves ε
  have hω_meas : Measurable ω :=
    measurable_of_tendsto_metrizable (fun n ↦ (hu_meas _ (by positivity)).div measurable_const)
      (tendsto_pi_nhds.mpr hω_tendsto_nat)
  have hω_bounds : ∀ x : Y, a₁ / a₂ ≤ ω x ∧ ω x ≤ a₂ / a₁ := fun x ↦
    ⟨ge_of_tendsto' (hω_tendsto_nat x) fun n ↦ (hh_bounds _ (by positivity) x).1,
     le_of_tendsto' (hω_tendsto_nat x) fun n ↦ (hh_bounds _ (by positivity) x).2⟩
  have hω_x0 : ω x₀ = 1 := by
    have h1 : ∀ n : ℕ, h ((n : ℝ) + 1) x₀ = 1 := fun n ↦
      div_self (ha₁_pos.trans_le (hu_bounds _ (by positivity) x₀).1).ne'
    have ht := hω_tendsto_nat x₀
    simp_rw [h1] at ht
    exact tendsto_nhds_unique ht tendsto_const_nhds
  set lam : ℝ → ℝ := fun s ↦ ∫ y, P s x₀ y * ω y ∂μ
  have h_eig : ∀ s > 0, ∀ x : Y, ∫ y, P s x y * ω y ∂μ = lam s * ω x := by
    intro s hs x
    have hdom : ∀ u₀ : Y,
        Tendsto (fun n : ℕ ↦ ∫ y, P s u₀ y * h ((n : ℝ) + 1) y ∂μ) atTop
          (𝓝 (∫ y, P s u₀ y * ω y ∂μ)) := fun u₀ ↦ by
      have hp_int := hUG.integrable_kernel_real hD hSymm hs u₀
        ((hMeas s hs).comp (measurable_const.prodMk measurable_id))
      refine tendsto_integral_of_dominated_convergence
        (bound := fun y ↦ P s u₀ y * (a₂ / a₁))
        (fun n ↦ (((hMeas s hs).comp (measurable_const.prodMk measurable_id)).mul
          ((hu_meas _ (by positivity)).div measurable_const)).aestronglyMeasurable)
        (hp_int.mul_const (a₂ / a₁))
        (fun n ↦ .of_forall fun y ↦ ?_)
        (.of_forall fun y ↦ (hω_tendsto_nat y).const_mul (P s u₀ y))
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hLG.kernel_nonneg hs u₀ y),
        abs_of_nonneg (le_trans (by positivity) (hh_bounds _ (by positivity) y).1)]
      exact mul_le_mul_of_nonneg_left (hh_bounds _ (by positivity) y).2
        (hLG.kernel_nonneg hs u₀ y)
    have hrewrite : ∀ (u₀ : Y) (n : ℕ),
        ∫ y, P s u₀ y * h ((n : ℝ) + 1) y ∂μ =
          (∫ y, P s x₀ y * h ((n : ℝ) + 1) y ∂μ) * h (s + ((n : ℝ) + 1)) u₀ := fun u₀ n ↦ by
      have ht : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hst : 0 < s + ((n : ℝ) + 1) := add_pos hs ht
      have h1 : ∀ z : Y, ∫ y, P s z y * h ((n : ℝ) + 1) y ∂μ =
          u (s + ((n : ℝ) + 1)) z / u ((n : ℝ) + 1) x₀ := fun z ↦ by
        have : (fun y ↦ P s z y * h ((n : ℝ) + 1) y) =
            fun y ↦ (P s z y * u ((n : ℝ) + 1) y) / u ((n : ℝ) + 1) x₀ := by
          ext y; dsimp [h]; ring
        rw [this, integral_div, ← hu_add s hs ((n : ℝ) + 1) ht z]
      rw [h1 u₀, h1 x₀]
      have hpos := ha₁_pos.trans_le (hu_bounds _ hst x₀).1
      dsimp [h]; field_simp [hpos.ne']
    have hshift : Tendsto (fun n : ℕ ↦ h (s + ((n : ℝ) + 1)) x) atTop (𝓝 (ω x)) :=
      (hω_tendsto_real x).comp
        (tendsto_const_nhds.add_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    have hrhs : Tendsto (fun n : ℕ ↦
        (∫ y, P s x₀ y * h ((n : ℝ) + 1) y ∂μ) * h (s + ((n : ℝ) + 1)) x) atTop
          (𝓝 (lam s * ω x)) := (hdom x₀).mul hshift
    have hlhs := hdom x
    simp_rw [hrewrite x] at hlhs
    exact tendsto_nhds_unique hlhs hrhs
  have hlam_mul : ∀ s > 0, ∀ t > 0, lam (s + t) = lam s * lam t := fun s hs t ht ↦ by
    have hfub := integral_kernel_mul_integral_kernel_mul hD hUG hSymm hMeas hCK hBall
      hω_meas ⟨a₂ / a₁, by positivity, fun y ↦ by
        rw [abs_of_nonneg (le_trans (by positivity) (hω_bounds y).1)]; exact (hω_bounds y).2⟩
      hs ht x₀
    change (∫ y, P (s + t) x₀ y * ω y ∂μ) = lam s * lam t
    rw [← hfub]
    simp_rw [h_eig t ht]
    calc ∫ w, P s x₀ w * (lam t * ω w) ∂μ
      _ = ∫ w, lam t * (P s x₀ w * ω w) ∂μ := by congr 1; ext w; ring
      _ = lam t * ∫ w, P s x₀ w * ω w ∂μ := integral_const_mul _ _
      _ = lam s * lam t := mul_comm (lam t) (lam s)
  have hlam_bounds : ∀ t > 0, a₁ * (a₁ / a₂) ≤ lam t ∧ lam t ≤ a₂ * (a₂ / a₁) := fun t ht ↦ by
    have hp_int := hUG.integrable_kernel_real hD hSymm ht x₀
      ((hMeas t ht).comp (measurable_const.prodMk measurable_id))
    have hpw_int : Integrable (fun y ↦ P t x₀ y * ω y) μ :=
      hp_int.mul_bdd (c := a₂ / a₁) hω_meas.aestronglyMeasurable
        (.of_forall fun y ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (le_trans (by positivity) (hω_bounds y).1)]
          exact (hω_bounds y).2)
    constructor
    · calc a₁ * (a₁ / a₂)
        _ ≤ u t x₀ * (a₁ / a₂) := by gcongr; exact (hu_bounds t ht x₀).1
        _ = ∫ y, P t x₀ y * (a₁ / a₂) ∂μ := by rw [integral_mul_const]; rfl
        _ ≤ ∫ y, P t x₀ y * ω y ∂μ :=
          integral_mono (hp_int.mul_const _) hpw_int fun y ↦
            mul_le_mul_of_nonneg_left (hω_bounds y).1 (hLG.kernel_nonneg ht x₀ y)
    · calc ∫ y, P t x₀ y * ω y ∂μ
        _ ≤ ∫ y, P t x₀ y * (a₂ / a₁) ∂μ :=
          integral_mono hpw_int (hp_int.mul_const _) fun y ↦
            mul_le_mul_of_nonneg_left (hω_bounds y).2 (hLG.kernel_nonneg ht x₀ y)
        _ = u t x₀ * (a₂ / a₁) := by rw [integral_mul_const]; rfl
        _ ≤ a₂ * (a₂ / a₁) := by gcongr; exact (hu_bounds t ht x₀).2
  have hlam_one : ∀ s > 0, lam s = 1 :=
    multiplicative_eq_one_of_bounds (by positivity) hlam_bounds hlam_mul
  refine ⟨ω, ⟨hω_meas, ⟨a₁ / a₂, a₂ / a₁, by positivity, ?_, hω_bounds⟩, fun s hs x ↦ ?_⟩, hω_x0⟩
  · exact div_le_div₀ ha₂_pos.le ha₁_le_a₂ ha₁_pos ha₁_le_a₂
  · rw [h_eig s hs x, hlam_one s hs, one_mul]

/-- Unconditional existence of a bounded `P`-harmonic weight `ω` (without `[Nonempty Y]`). -/
theorem exists_isHarmonicWeight {P : ℝ → Y → Y → ℝ} {d C_d C₁ c₁ C₂ c₂ : ℝ}
    (hD : IsPolyDoublingMeasure μ d C_d) (hUG : HasUpperGaussianBound μ P C₂ c₂)
    (hLG : HasLowerGaussianBound μ P C₁ c₁)
    (hSymm : ∀ t : ℝ, 0 < t → ∀ x y : Y, P t x y = P t y x)
    (hMeas : ∀ t : ℝ, 0 < t → Measurable (Function.uncurry (P t)))
    (hCK : HasChapmanKolmogorov μ P)
    (hBall : ∀ x : Y, ∀ r > 0, 0 < μ (ball x r) ∧ μ (ball x r) < ⊤) :
    ∃ ω : Y → ℝ, IsHarmonicWeight μ P ω := by
  by_cases hne : Nonempty Y
  · obtain ⟨x₀⟩ := hne
    obtain ⟨ω, hω, _⟩ :=
      exists_isHarmonicWeight_normalized hD hUG hLG hSymm hMeas hCK hBall x₀
    exact ⟨ω, hω⟩
  · have : IsEmpty Y := not_nonempty_iff.mp hne
    exact ⟨fun _ ↦ 1, measurable_const,
      ⟨1, 1, zero_lt_one, le_rfl, fun x ↦ isEmptyElim x⟩, fun _ _ x ↦ isEmptyElim x⟩

/-- Liouville rigidity: for any harmonic weight `ω` and any bounded measurable `P`-harmonic
function `v`, the ratio `v / ω` is constant on `Y`. -/
theorem isHarmonic_ratio_eq_const {P : ℝ → Y → Y → ℝ} {d C_d C₁ c₁ C₂ c₂ : ℝ}
    (hD : IsPolyDoublingMeasure μ d C_d) (hUG : HasUpperGaussianBound μ P C₂ c₂)
    (hLG : HasLowerGaussianBound μ P C₁ c₁)
    (hSymm : ∀ t : ℝ, 0 < t → ∀ x y : Y, P t x y = P t y x)
    (hMeas : ∀ t : ℝ, 0 < t → Measurable (Function.uncurry (P t)))
    (hBall : ∀ x : Y, ∀ r > 0, 0 < μ (ball x r) ∧ μ (ball x r) < ⊤)
    {ω v : Y → ℝ} (hω : IsHarmonicWeight μ P ω)
    (hv_meas : Measurable v) (hv_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ x : Y, |v x| ≤ M)
    (hv_harm : ∀ t : ℝ, 0 < t → ∀ x : Y, ∫ y, P t x y * v y ∂μ = v x)
    (x y : Y) : v x / ω x = v y / ω y := by
  obtain ⟨c_ω, C_ω, hc_ω, hle_ω, hωb⟩ := hω.bounds
  obtain ⟨M, hM, hvM⟩ := hv_bdd
  obtain ⟨γ, C_osc, hγ_pos, _, hosc⟩ :=
    oscillation_decay_holder hD hUG hLG hSymm hMeas hBall hc_ω hle_ω
  have hG_osc : ∀ τ : ℝ, 0 < τ → ∀ p q : Y, |v p / ω p - v q / ω q| ≤ 2 * M / c_ω :=
    fun _ _ p q ↦ by
      have hp : |v p / ω p| ≤ M / c_ω := by
        rw [abs_div, abs_of_pos (hω.pos p)]
        exact div_le_div₀ hM (hvM p) hc_ω (hωb p).1
      have hq : |v q / ω q| ≤ M / c_ω := by
        rw [abs_div, abs_of_pos (hω.pos q)]
        exact div_le_div₀ hM (hvM q) hc_ω (hωb q).1
      calc |v p / ω p - v q / ω q|
        _ ≤ |v p / ω p| + |v q / ω q| := abs_sub _ _
        _ ≤ M / c_ω + M / c_ω := add_le_add hp hq
        _ = 2 * M / c_ω := by ring
  have hbound : ∀ t : ℝ, 0 < t →
      |v x / ω x - v y / ω y| ≤ C_osc * (dist x y / Real.sqrt t) ^ γ * (2 * M / c_ω) :=
    fun t ht ↦ hosc (fun _ ↦ v) (fun _ ↦ ω) (2 * M / c_ω) (by positivity)
      (fun _ _ ↦ hω.measurable) (fun _ _ ↦ hv_meas) (fun _ _ ↦ hωb)
      (fun s hs _ _ u ↦ (hω.harmonic hs u).symm)
      (fun s hs _ _ u ↦ (hv_harm s hs u).symm) hG_osc t ht x y
  have hten : Tendsto (fun t : ℝ ↦ C_osc * (dist x y / Real.sqrt t) ^ γ * (2 * M / c_ω))
      atTop (𝓝 0) := by
    have hdiv : Tendsto (fun t : ℝ ↦ dist x y / Real.sqrt t) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop Real.tendsto_sqrt_atTop
    have hrpow : Tendsto (fun t : ℝ ↦ (dist x y / Real.sqrt t) ^ γ) atTop (𝓝 0) := by
      rw [← Real.zero_rpow hγ_pos.ne']
      exact (Real.continuous_rpow_const hγ_pos.le).continuousAt.tendsto.comp hdiv
    simpa [mul_zero] using (hrpow.const_mul C_osc).mul_const (2 * M / c_ω)
  have hzero : |v x / ω x - v y / ω y| = 0 :=
    le_antisymm (ge_of_tendsto hten (eventually_gt_atTop 0 |>.mono hbound)) (abs_nonneg _)
  exact sub_eq_zero.mp (abs_eq_zero.mp hzero)

/-- Uniqueness of the bounded positive `P`-harmonic weight up to a positive multiplicative
scalar. -/
theorem isHarmonicWeight_unique_up_to_pos_scalar {P : ℝ → Y → Y → ℝ} {d C_d C₁ c₁ C₂ c₂ : ℝ}
    (hD : IsPolyDoublingMeasure μ d C_d) (hUG : HasUpperGaussianBound μ P C₂ c₂)
    (hLG : HasLowerGaussianBound μ P C₁ c₁)
    (hSymm : ∀ t : ℝ, 0 < t → ∀ x y : Y, P t x y = P t y x)
    (hMeas : ∀ t : ℝ, 0 < t → Measurable (Function.uncurry (P t)))
    (hBall : ∀ x : Y, ∀ r > 0, 0 < μ (ball x r) ∧ μ (ball x r) < ⊤)
    {ω₁ ω₂ : Y → ℝ} (h₁ : IsHarmonicWeight μ P ω₁) (h₂ : IsHarmonicWeight μ P ω₂)
    (x₀ : Y) :
    ∃ κ > 0, ∀ x : Y, ω₁ x = κ * ω₂ x := by
  obtain ⟨c₁', C₁', hc₁', hle₁', hb₁⟩ := h₁.bounds
  refine ⟨ω₁ x₀ / ω₂ x₀, div_pos (h₁.pos x₀) (h₂.pos x₀), fun x ↦ ?_⟩
  have hratio := isHarmonic_ratio_eq_const hD hUG hLG hSymm hMeas hBall h₂ h₁.measurable
    ⟨C₁', hc₁'.le.trans hle₁', fun y ↦ by rw [abs_of_pos (h₁.pos y)]; exact (hb₁ y).2⟩
    (fun t ht y ↦ h₁.harmonic ht y) x x₀
  exact (div_eq_iff (h₂.ne_zero x)).mp hratio

/-- Two harmonic weights agreeing at a single point `x₀ : Y` are identically equal. -/
theorem isHarmonicWeight_unique_of_eq_at {P : ℝ → Y → Y → ℝ} {d C_d C₁ c₁ C₂ c₂ : ℝ}
    (hD : IsPolyDoublingMeasure μ d C_d) (hUG : HasUpperGaussianBound μ P C₂ c₂)
    (hLG : HasLowerGaussianBound μ P C₁ c₁)
    (hSymm : ∀ t : ℝ, 0 < t → ∀ x y : Y, P t x y = P t y x)
    (hMeas : ∀ t : ℝ, 0 < t → Measurable (Function.uncurry (P t)))
    (hBall : ∀ x : Y, ∀ r > 0, 0 < μ (ball x r) ∧ μ (ball x r) < ⊤)
    {ω₁ ω₂ : Y → ℝ} (h₁ : IsHarmonicWeight μ P ω₁) (h₂ : IsHarmonicWeight μ P ω₂)
    {x₀ : Y} (heq : ω₁ x₀ = ω₂ x₀) : ω₁ = ω₂ := by
  obtain ⟨κ, _, hκ⟩ :=
    isHarmonicWeight_unique_up_to_pos_scalar hD hUG hLG hSymm hMeas hBall h₁ h₂ x₀
  have hκ1 : κ = 1 := by
    have h0 := hκ x₀
    rw [heq] at h0
    exact mul_right_cancel₀ (h₂.ne_zero x₀) (by linarith [one_mul (ω₂ x₀)])
  ext x; rw [hκ x, hκ1, one_mul]

end ExistenceUniqueness

/-! ### 3. Doob `h`-Transform Weighted Measure and Markov Kernel -/

section DoobTransform

variable {Y : Type*} [MeasurableSpace Y] {μ : Measure Y}

/-- Doob `h`-transform weighted measure `dμ̃ = ω² dμ`. -/
def doobMeasure (μ : Measure Y) (ω : Y → ℝ) : Measure Y :=
  μ.withDensity (fun x ↦ ENNReal.ofReal (ω x ^ 2))

/-- Definitional unfolding of `MeasureTheory.doobMeasure`. -/
theorem doobMeasure_def (μ : Measure Y) (ω : Y → ℝ) :
    doobMeasure μ ω = μ.withDensity (fun x ↦ ENNReal.ofReal (ω x ^ 2)) :=
  rfl

/-- The Doob measure for the constant weight `1` equals `μ`. -/
@[simp]
theorem doobMeasure_one (μ : Measure Y) : doobMeasure μ (fun _ ↦ 1) = μ := by
  simp [doobMeasure_def]

/-- Doob `h`-transform Markov kernel `P̃_t(x, y) = P_t(x, y) / (ω(x) ω(y))`. -/
def doobKernel (P : ℝ → Y → Y → ℝ) (ω : Y → ℝ) (t : ℝ) (x y : Y) : ℝ :=
  P t x y / (ω x * ω y)

omit [MeasurableSpace Y] in
/-- Definitional unfolding of `MeasureTheory.doobKernel`. -/
theorem doobKernel_def (P : ℝ → Y → Y → ℝ) (ω : Y → ℝ) (t : ℝ) (x y : Y) :
    doobKernel P ω t x y = P t x y / (ω x * ω y) :=
  rfl

omit [MeasurableSpace Y] in
/-- The Doob kernel for the constant weight `1` equals `P`. -/
@[simp]
theorem doobKernel_one (P : ℝ → Y → Y → ℝ) (t : ℝ) (x y : Y) :
    doobKernel P (fun _ ↦ 1) t x y = P t x y := by
  simp [doobKernel_def]

omit [MeasurableSpace Y] in
/-- Symmetry of the Doob `h`-transform kernel. -/
theorem doobKernel_symm {P : ℝ → Y → Y → ℝ} {ω : Y → ℝ}
    (hSymm : ∀ t : ℝ, 0 < t → ∀ x y : Y, P t x y = P t y x)
    {t : ℝ} (ht : 0 < t) (x y : Y) :
    doobKernel P ω t x y = doobKernel P ω t y x := by
  rw [doobKernel_def, doobKernel_def, hSymm t ht x y, mul_comm (ω x)]

/-- Joint measurability of the Doob `h`-transform kernel. -/
theorem measurable_doobKernel {P : ℝ → Y → Y → ℝ} {ω : Y → ℝ} {t : ℝ}
    (hP : Measurable (Function.uncurry (P t))) (hω : Measurable ω) :
    Measurable (Function.uncurry (doobKernel P ω t)) :=
  hP.div ((hω.comp measurable_fst).mul (hω.comp measurable_snd))

/-- Markov property: `∫ y, doobKernel P ω t x y ∂(doobMeasure μ ω) = 1` for all `t > 0`, `x : Y`. -/
theorem IsHarmonicWeight.integral_doobKernel_eq_one {P : ℝ → Y → Y → ℝ} {ω : Y → ℝ}
    (hω : IsHarmonicWeight μ P ω) {t : ℝ} (ht : 0 < t) (x : Y) :
    ∫ y, doobKernel P ω t x y ∂(doobMeasure μ ω) = 1 := by
  have hm : Measurable (fun y ↦ ENNReal.ofReal (ω y ^ 2)) :=
    ENNReal.measurable_ofReal.comp (hω.measurable.pow_const 2)
  rw [doobMeasure_def, integral_withDensity_eq_integral_toReal_smul hm
    (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  have hsimp : (fun y ↦ (ENNReal.ofReal (ω y ^ 2)).toReal • doobKernel P ω t x y) =
      fun y ↦ (ω x)⁻¹ * (P t x y * ω y) := by
    ext y
    rw [smul_eq_mul, ENNReal.toReal_ofReal (sq_nonneg _), doobKernel_def]
    field_simp [hω.ne_zero x, hω.ne_zero y]
  rw [hsimp, integral_const_mul, hω.harmonic ht x, inv_mul_cancel₀ (hω.ne_zero x)]

/-- Two-sided measure equivalence `c² μ(A) ≤ doobMeasure μ ω A ≤ C² μ(A)` on measurable sets. -/
theorem doobMeasure_bounds (μ : Measure Y) {ω : Y → ℝ} {c C : ℝ} (hc : 0 < c)
    (hb : ∀ x : Y, c ≤ ω x ∧ ω x ≤ C) {A : Set Y} (hA : MeasurableSet A) :
    ENNReal.ofReal (c ^ 2) * μ A ≤ doobMeasure μ ω A ∧
      doobMeasure μ ω A ≤ ENNReal.ofReal (C ^ 2) * μ A := by
  rw [doobMeasure_def, withDensity_apply _ hA]
  constructor
  · calc ENNReal.ofReal (c ^ 2) * μ A
      _ = ∫⁻ _ in A, ENNReal.ofReal (c ^ 2) ∂μ := by simp
      _ ≤ ∫⁻ y in A, ENNReal.ofReal (ω y ^ 2) ∂μ :=
        setLIntegral_mono' hA fun y _ ↦
          ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hc.le (hb y).1 2)
  · calc ∫⁻ y in A, ENNReal.ofReal (ω y ^ 2) ∂μ
      _ ≤ ∫⁻ _ in A, ENNReal.ofReal (C ^ 2) ∂μ :=
        setLIntegral_mono' hA fun y _ ↦
          ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (hc.le.trans (hb y).1) (hb y).2 2)
      _ = ENNReal.ofReal (C ^ 2) * μ A := by simp

/-- Chapman–Kolmogorov (a.e.) transfers to `doobKernel` with respect to `doobMeasure`. -/
theorem IsHarmonicWeight.hasChapmanKolmogorov_doobKernel {P : ℝ → Y → Y → ℝ} {ω : Y → ℝ}
    (hω : IsHarmonicWeight μ P ω) (hCK : HasChapmanKolmogorov μ P) :
    HasChapmanKolmogorov (doobMeasure μ ω) (doobKernel P ω) := by
  intro s hs t ht y
  have hm : Measurable (fun w ↦ ENNReal.ofReal (ω w ^ 2)) :=
    ENNReal.measurable_ofReal.comp (hω.measurable.pow_const 2)
  have hsimp : ∀ x : Y,
      (fun w ↦ (ENNReal.ofReal (ω w ^ 2)).toReal •
        (doobKernel P ω s x w * doobKernel P ω t w y)) =
      fun w ↦ (ω x * ω y)⁻¹ * (P s x w * P t w y) := fun x ↦ by
    ext w
    rw [smul_eq_mul, ENNReal.toReal_ofReal (sq_nonneg _), doobKernel_def, doobKernel_def]
    field_simp [hω.ne_zero x, hω.ne_zero y, hω.ne_zero w]
  refine ⟨?_, ?_⟩
  · rw [doobMeasure_def]
    refine (withDensity_absolutelyContinuous μ _).ae_le ?_
    filter_upwards [hCK.ae_integrable hs ht y] with x hx
    rw [integrable_withDensity_iff hm (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    have heq : (fun w ↦ doobKernel P ω s x w * doobKernel P ω t w y *
        (ENNReal.ofReal (ω w ^ 2)).toReal) =
        fun w ↦ (ω x * ω y)⁻¹ * (P s x w * P t w y) := by
      rw [← hsimp x]; ext w; rw [smul_eq_mul, mul_comm]
    rw [heq]
    exact hx.const_mul (ω x * ω y)⁻¹
  · refine (withDensity_absolutelyContinuous μ _).ae_eq ?_
    filter_upwards [hCK.ae_eq hs ht y] with x hx
    rw [doobMeasure_def, integral_withDensity_eq_integral_toReal_smul hm
      (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    rw [hsimp x, integral_const_mul, ← hx, doobKernel_def, div_eq_inv_mul]

/-- Pointwise Chapman–Kolmogorov transfers to `doobKernel` with respect to `doobMeasure`. -/
theorem IsHarmonicWeight.hasPointwiseChapmanKolmogorov_doobKernel {P : ℝ → Y → Y → ℝ} {ω : Y → ℝ}
    (hω : IsHarmonicWeight μ P ω) (hPCK : HasPointwiseChapmanKolmogorov μ P) :
    HasPointwiseChapmanKolmogorov (doobMeasure μ ω) (doobKernel P ω) := by
  intro s hs t ht x y
  have hm : Measurable (fun w ↦ ENNReal.ofReal (ω w ^ 2)) :=
    ENNReal.measurable_ofReal.comp (hω.measurable.pow_const 2)
  rw [doobMeasure_def, integral_withDensity_eq_integral_toReal_smul hm
    (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  have hsimp : (fun w ↦ (ENNReal.ofReal (ω w ^ 2)).toReal •
      (doobKernel P ω s x w * doobKernel P ω t w y)) =
      fun w ↦ (ω x * ω y)⁻¹ * (P s x w * P t w y) := by
    ext w
    rw [smul_eq_mul, ENNReal.toReal_ofReal (sq_nonneg _), doobKernel_def, doobKernel_def]
    field_simp [hω.ne_zero x, hω.ne_zero y, hω.ne_zero w]
  rw [hsimp, integral_const_mul, ← hPCK s hs t ht x y, doobKernel_def, div_eq_inv_mul]

end DoobTransform

section DoobMetric

variable {Y : Type*} [PseudoMetricSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
  {μ : Measure Y}

/-- The Doob `h`-transform measure `doobMeasure μ ω` preserves polynomial volume doubling `(D)`. -/
theorem isPolyDoublingMeasure_doobMeasure {ω : Y → ℝ} {d C_d c C : ℝ}
    (hD : IsPolyDoublingMeasure μ d C_d)
    (hc : 0 < c) (hle : c ≤ C) (hb : ∀ x : Y, c ≤ ω x ∧ ω x ≤ C) :
    IsPolyDoublingMeasure (doobMeasure μ ω) d (C_d * (C / c) ^ 2) := by
  have hC : 0 < C := hc.trans_le hle
  refine ⟨hD.dim_pos, by have := hD.const_pos; positivity, fun x r hr γ hγ ↦ ?_⟩
  have h1 := (doobMeasure_bounds μ hc hb measurableSet_ball (A := ball x (γ * r))).2
  have h2 := (doobMeasure_bounds μ hc hb measurableSet_ball (A := ball x r)).1
  have hd := hD.measure_ball_mul_le x hr hγ
  calc doobMeasure μ ω (ball x (γ * r))
    _ ≤ ENNReal.ofReal (C ^ 2) * μ (ball x (γ * r)) := h1
    _ ≤ ENNReal.ofReal (C ^ 2) * (ENNReal.ofReal (C_d * γ ^ d) * μ (ball x r)) := by gcongr
    _ = ENNReal.ofReal (C_d * (C / c) ^ 2 * γ ^ d) * (ENNReal.ofReal (c ^ 2) * μ (ball x r)) := by
      rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (sq_nonneg C),
        ← ENNReal.ofReal_mul (by have := hD.const_pos.le; positivity)]
      congr 2; field_simp [hc.ne']
    _ ≤ ENNReal.ofReal (C_d * (C / c) ^ 2 * γ ^ d) * doobMeasure μ ω (ball x r) := by gcongr

/-- The Doob `h`-transform kernel satisfies `(UG)` with respect to `doobMeasure μ ω`. -/
theorem hasUpperGaussianBound_doobKernel {P : ℝ → Y → Y → ℝ} {ω : Y → ℝ}
    {C₂ c₂ c C : ℝ} (hUG : HasUpperGaussianBound μ P C₂ c₂)
    (hc : 0 < c) (hle : c ≤ C) (hb : ∀ x : Y, c ≤ ω x ∧ ω x ≤ C) :
    HasUpperGaussianBound (doobMeasure μ ω) (doobKernel P ω) (C₂ * (C / c) ^ 2) c₂ := by
  have hC : 0 < C := hc.trans_le hle
  have hω_pos : ∀ x : Y, 0 < ω x := fun x ↦ hc.trans_le (hb x).1
  refine ⟨by have := hUG.1; positivity, hUG.2.1, fun t ht x y ↦ ?_⟩
  have hbm := doobMeasure_bounds μ hc hb (A := ball y (Real.sqrt t)) measurableSet_ball
  rcases eq_or_ne (μ (ball y (Real.sqrt t))) 0 with h0 | h0
  · have hP0 : P t x y = 0 := by
      have hu := hUG.2.2 t ht x y; rw [h0, ENNReal.toReal_zero, inv_zero, mul_zero, zero_mul] at hu
      exact abs_nonpos_iff.mp hu
    rw [doobKernel_def, hP0, zero_div, abs_zero]
    have : 0 ≤ (doobMeasure μ ω (ball y (Real.sqrt t))).toReal⁻¹ :=
      inv_nonneg.mpr ENNReal.toReal_nonneg
    have := hUG.1.le; positivity
  rcases eq_or_ne (μ (ball y (Real.sqrt t))) ⊤ with htop | htop
  · have hP0 : P t x y = 0 := by
      have hu := hUG.2.2 t ht x y; rw [htop, ENNReal.toReal_top, inv_zero, mul_zero, zero_mul] at hu
      exact abs_nonpos_iff.mp hu
    rw [doobKernel_def, hP0, zero_div, abs_zero]
    have : 0 ≤ (doobMeasure μ ω (ball y (Real.sqrt t))).toReal⁻¹ :=
      inv_nonneg.mpr ENNReal.toReal_nonneg
    have := hUG.1.le; positivity
  have hv_pos : 0 < (μ (ball y (Real.sqrt t))).toReal := ENNReal.toReal_pos h0 htop
  have hdm_fin : doobMeasure μ ω (ball y (Real.sqrt t)) ≠ ⊤ :=
    (hbm.2.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lt_top_iff_ne_top.mpr htop))).ne
  have hdm_pos : 0 < (doobMeasure μ ω (ball y (Real.sqrt t))).toReal :=
    ENNReal.toReal_pos
      ((ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (sq_pos_of_pos hc)).ne' h0).trans_le hbm.1).ne'
      hdm_fin
  have hdm_le : (doobMeasure μ ω (ball y (Real.sqrt t))).toReal ≤
      C ^ 2 * (μ (ball y (Real.sqrt t))).toReal := by
    have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top htop) hbm.2
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg C)] at this
  have hinv_le : (μ (ball y (Real.sqrt t))).toReal⁻¹ ≤
      C ^ 2 * (doobMeasure μ ω (ball y (Real.sqrt t))).toReal⁻¹ := by
    rw [inv_eq_one_div, inv_eq_one_div, mul_one_div, div_le_div_iff₀ hv_pos hdm_pos]; linarith
  have hω_prod : c ^ 2 ≤ ω x * ω y := by nlinarith [(hb x).1, (hb y).1]
  rw [doobKernel_def, abs_div, abs_of_pos (mul_pos (hω_pos x) (hω_pos y))]
  calc |P t x y| / (ω x * ω y)
    _ ≤ (C₂ * (μ (ball y (Real.sqrt t))).toReal⁻¹ * Real.exp (-(dist x y) ^ 2 / (c₂ * t))) /
          c ^ 2 := div_le_div₀ (by have := hUG.1.le; positivity) (hUG.2.2 t ht x y)
            (sq_pos_of_pos hc) hω_prod
    _ ≤ (C₂ * (C ^ 2 * (doobMeasure μ ω (ball y (Real.sqrt t))).toReal⁻¹) *
          Real.exp (-(dist x y) ^ 2 / (c₂ * t))) / c ^ 2 := by
      have := hUG.1.le; gcongr
    _ = C₂ * (C / c) ^ 2 * (doobMeasure μ ω (ball y (Real.sqrt t))).toReal⁻¹ *
          Real.exp (-(dist x y) ^ 2 / (c₂ * t)) := by field_simp [hc.ne']

/-- The Doob `h`-transform kernel satisfies `(LG)` with respect to `doobMeasure μ ω`. -/
theorem hasLowerGaussianBound_doobKernel {P : ℝ → Y → Y → ℝ} {ω : Y → ℝ}
    {C₁ c₁ c C : ℝ} (hLG : HasLowerGaussianBound μ P C₁ c₁)
    (hc : 0 < c) (hle : c ≤ C) (hb : ∀ x : Y, c ≤ ω x ∧ ω x ≤ C) :
    HasLowerGaussianBound (doobMeasure μ ω) (doobKernel P ω) (C₁ * (c / C) ^ 2) c₁ := by
  have hC : 0 < C := hc.trans_le hle
  have hω_pos : ∀ x : Y, 0 < ω x := fun x ↦ hc.trans_le (hb x).1
  refine ⟨by have := hLG.1; positivity, hLG.2.1, fun t ht x y ↦ ?_⟩
  have hbm := doobMeasure_bounds μ hc hb (A := ball y (Real.sqrt t)) measurableSet_ball
  rcases eq_or_ne (μ (ball y (Real.sqrt t))) 0 with h0 | h0
  · have hdm0 : doobMeasure μ ω (ball y (Real.sqrt t)) = 0 :=
      le_antisymm (by simpa [h0] using hbm.2) zero_le
    rw [hdm0, ENNReal.toReal_zero, inv_zero, mul_zero, zero_mul, doobKernel_def]
    exact div_nonneg (hLG.kernel_nonneg ht x y) (mul_pos (hω_pos x) (hω_pos y)).le
  rcases eq_or_ne (μ (ball y (Real.sqrt t))) ⊤ with htop | htop
  · have hdmtop : doobMeasure μ ω (ball y (Real.sqrt t)) = ⊤ :=
      eq_top_iff.mpr ((by rw [htop, ENNReal.mul_top
        (ENNReal.ofReal_pos.mpr (sq_pos_of_pos hc)).ne'] :
          ⊤ = ENNReal.ofReal (c ^ 2) * μ (ball y (Real.sqrt t))) ▸ hbm.1)
    rw [hdmtop, ENNReal.toReal_top, inv_zero, mul_zero, zero_mul, doobKernel_def]
    exact div_nonneg (hLG.kernel_nonneg ht x y) (mul_pos (hω_pos x) (hω_pos y)).le
  have hv_pos : 0 < (μ (ball y (Real.sqrt t))).toReal := ENNReal.toReal_pos h0 htop
  have hdm_fin : doobMeasure μ ω (ball y (Real.sqrt t)) ≠ ⊤ :=
    (hbm.2.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lt_top_iff_ne_top.mpr htop))).ne
  have hdm_pos : 0 < (doobMeasure μ ω (ball y (Real.sqrt t))).toReal :=
    ENNReal.toReal_pos
      ((ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (sq_pos_of_pos hc)).ne' h0).trans_le hbm.1).ne'
      hdm_fin
  have hdm_ge : c ^ 2 * (μ (ball y (Real.sqrt t))).toReal ≤
      (doobMeasure μ ω (ball y (Real.sqrt t))).toReal := by
    have := ENNReal.toReal_mono hdm_fin hbm.1
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg c)] at this
  have hinv_ge : c ^ 2 * (doobMeasure μ ω (ball y (Real.sqrt t))).toReal⁻¹ ≤
      (μ (ball y (Real.sqrt t))).toReal⁻¹ := by
    rw [inv_eq_one_div, inv_eq_one_div, mul_one_div, div_le_div_iff₀ hdm_pos hv_pos]; linarith
  have hω_prod : ω x * ω y ≤ C ^ 2 := by nlinarith [(hb x).2, (hb y).2, hc.le.trans (hb x).1]
  rw [doobKernel_def]
  calc C₁ * (c / C) ^ 2 * (doobMeasure μ ω (ball y (Real.sqrt t))).toReal⁻¹ *
        Real.exp (-(dist x y) ^ 2 / (c₁ * t))
    _ = (C₁ * (c ^ 2 * (doobMeasure μ ω (ball y (Real.sqrt t))).toReal⁻¹) *
          Real.exp (-(dist x y) ^ 2 / (c₁ * t))) / C ^ 2 := by field_simp [hC.ne']
    _ ≤ (C₁ * (μ (ball y (Real.sqrt t))).toReal⁻¹ *
          Real.exp (-(dist x y) ^ 2 / (c₁ * t))) / C ^ 2 := by have := hLG.1.le; gcongr
    _ ≤ P t x y / (ω x * ω y) :=
      div_le_div₀ (hLG.kernel_nonneg ht x y) (hLG.2.2 t ht x y)
        (mul_pos (hω_pos x) (hω_pos y)) hω_prod

end DoobMetric

/-! ### 4. Weighted Pointwise and `L¹` Hölder Regularity -/

section HolderEstimates

variable {Y : Type*} [PseudoMetricSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
  {μ : Measure Y}

/-- Pointwise weighted Hölder regularity for the canonical regularized kernel
`regKernel μ P`, holding everywhere for all `t > 0`, `x, y, z : Y` with `dist y z ≤ √t`, under
only a.e. `HasChapmanKolmogorov`. -/
theorem IsHarmonicWeight.holder_regKernel_div {P : ℝ → Y → Y → ℝ} {ω : Y → ℝ}
    {d C_d C₁ c₁ C₂ c₂ : ℝ}
    (hω : IsHarmonicWeight μ P ω)
    (hD : IsPolyDoublingMeasure μ d C_d) (hUG : HasUpperGaussianBound μ P C₂ c₂)
    (hLG : HasLowerGaussianBound μ P C₁ c₁)
    (hSymm : ∀ t : ℝ, 0 < t → ∀ x y : Y, P t x y = P t y x)
    (hMeas : ∀ t : ℝ, 0 < t → Measurable (Function.uncurry (P t)))
    (hCK : HasChapmanKolmogorov μ P)
    (hBall : ∀ x : Y, ∀ r > 0, 0 < μ (ball x r) ∧ μ (ball x r) < ⊤) :
    ∃ γ c C : ℝ, 0 < γ ∧ 0 < c ∧ 0 < C ∧
      ∀ t : ℝ, 0 < t → ∀ x y z : Y, dist y z ≤ Real.sqrt t →
        |regKernel μ P t x y / ω y - regKernel μ P t x z / ω z| ≤
          C * (μ (ball x (Real.sqrt t))).toReal⁻¹ *
            (dist y z / Real.sqrt t) ^ γ * Real.exp (-(dist x y) ^ 2 / (c * t)) := by
  obtain ⟨c_ω, C_ω, hc_ω, hle_ω, hωb⟩ := hω.bounds
  obtain ⟨γ₀, C_osc, hγ₀, hC_osc, hosc⟩ :=
    oscillation_decay_holder hD hUG hLG hSymm hMeas hBall hc_ω hle_ω
  obtain ⟨C_r, hC_r, hreg_ug⟩ := regKernel_le_gaussian hD hUG hSymm hMeas hBall
  set K : ℝ := C_d * (Real.sqrt 2) ^ d
  have hK : 0 < K := by
    have := hD.const_pos
    have : 0 < (Real.sqrt 2) ^ d := Real.rpow_pos_of_pos (Real.sqrt_pos.mpr two_pos) d
    positivity
  set C_A : ℝ := C_osc * (Real.sqrt 2) ^ γ₀ * (C_r * K / c_ω)
  have hCA_pos : 0 < C_A := by
    have : 0 < (Real.sqrt 2) ^ γ₀ := Real.rpow_pos_of_pos (Real.sqrt_pos.mpr two_pos) γ₀
    positivity
  set C_B : ℝ := (C_r / c_ω) * (1 + Real.exp (1 / (4 * c₂)))
  have hCB_pos : 0 < C_B := by positivity
  refine ⟨γ₀ / 2, 16 * c₂, Real.sqrt (C_A * C_B), half_pos hγ₀,
    by have := hUG.2.1; positivity, Real.sqrt_pos.mpr (mul_pos hCA_pos hCB_pos), ?_⟩
  intro t ht x y z hyz
  have hrt : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have ht2 : 0 < t / 2 := half_pos ht
  have hrt2 : 0 < Real.sqrt (t / 2) := Real.sqrt_pos.mpr ht2
  have hrt_eq : Real.sqrt t = Real.sqrt 2 * Real.sqrt (t / 2) := by
    conv_lhs => rw [show t = 2 * (t / 2) by ring]
    rw [Real.sqrt_mul two_pos.le]
  have hv_t : 0 < (μ (ball x (Real.sqrt t))).toReal :=
    ENNReal.toReal_pos (hBall x _ hrt).1.ne' (hBall x _ hrt).2.ne
  have hv_t2 : 0 < (μ (ball x (Real.sqrt (t / 2)))).toReal :=
    ENNReal.toReal_pos (hBall x _ hrt2).1.ne' (hBall x _ hrt2).2.ne
  have hvol_cmp : (μ (ball x (Real.sqrt (t / 2)))).toReal⁻¹ ≤
      K * (μ (ball x (Real.sqrt t))).toReal⁻¹ := by
    have h1 : (1 : ℝ) ≤ Real.sqrt 2 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
    have hD2 := hD.measure_ball_mul_le x hrt2 h1
    rw [← hrt_eq] at hD2
    have htr := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hBall x _ hrt2).2.ne) hD2
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by dsimp [K] at hK; exact hK.le)] at htr
    rw [inv_eq_one_div, inv_eq_one_div, mul_one_div, div_le_div_iff₀ hv_t2 hv_t, one_mul]
    linarith [show (μ (ball x (Real.sqrt t))).toReal ≤
        K * (μ (ball x (Real.sqrt (t / 2)))).toReal from by simpa [K] using htr]
  set G : ℝ := (C_r * K / c_ω) * (μ (ball x (Real.sqrt t))).toReal⁻¹
  have hG_nn : 0 ≤ G := by positivity
  have hf_bdd : ∀ τ > 0, ∀ w : Y,
      0 ≤ regKernel μ P (τ + t / 2) x w / ω w ∧
      regKernel μ P (τ + t / 2) x w / ω w ≤ G := fun τ hτ w ↦ by
    have hnn := regKernel_nonneg hLG (add_pos hτ ht2) x w
    refine ⟨div_nonneg hnn (hω.pos w).le, ?_⟩
    have hug := hreg_ug (τ + t / 2) (add_pos hτ ht2) x w
    rw [abs_of_nonneg hnn] at hug
    have hexp : Real.exp (-(dist x w) ^ 2 / (4 * c₂ * (τ + t / 2))) ≤ 1 := by
      refine Real.exp_le_one_iff.mpr ?_
      rw [neg_div]; exact neg_nonpos.mpr (by have := hUG.2.1; positivity)
    have hmono : μ (ball x (Real.sqrt (t / 2))) ≤ μ (ball x (Real.sqrt (τ + t / 2))) :=
      measure_mono (ball_subset_ball (Real.sqrt_le_sqrt (by linarith)))
    have hrt_τ : 0 < Real.sqrt (τ + t / 2) := Real.sqrt_pos.mpr (add_pos hτ ht2)
    have htr_le : (μ (ball x (Real.sqrt (t / 2)))).toReal ≤
        (μ (ball x (Real.sqrt (τ + t / 2)))).toReal :=
      ENNReal.toReal_mono (hBall x _ hrt_τ).2.ne hmono
    have hinv_τ : (μ (ball x (Real.sqrt (τ + t / 2)))).toReal⁻¹ ≤
        (μ (ball x (Real.sqrt (t / 2)))).toReal⁻¹ :=
      inv_anti₀ hv_t2 htr_le
    have hmul_ug : regKernel μ P (τ + t / 2) x w ≤
        C_r * (μ (ball x (Real.sqrt (τ + t / 2)))).toReal⁻¹ := by
      have := hug.trans (mul_le_mul_of_nonneg_left hexp (by positivity))
      rwa [mul_one] at this
    calc regKernel μ P (τ + t / 2) x w / ω w
      _ ≤ (C_r * (μ (ball x (Real.sqrt (τ + t / 2)))).toReal⁻¹) / c_ω :=
        div_le_div₀ (by positivity) hmul_ug hc_ω (hωb w).1
      _ = (C_r / c_ω) * (μ (ball x (Real.sqrt (τ + t / 2)))).toReal⁻¹ := by ring
      _ ≤ (C_r / c_ω) * (K * (μ (ball x (Real.sqrt t))).toReal⁻¹) := by
        gcongr; exact hinv_τ.trans hvol_cmp
      _ = G := by dsimp [G]; ring
  have hA : |regKernel μ P t x y / ω y - regKernel μ P t x z / ω z| ≤
      C_A * (μ (ball x (Real.sqrt t))).toReal⁻¹ * (dist y z / Real.sqrt t) ^ γ₀ := by
    have hdec := hosc (fun τ w ↦ regKernel μ P (τ + t / 2) x w) (fun _ ↦ ω) G hG_nn
      (fun _ _ ↦ hω.measurable)
      (fun τ hτ ↦ measurable_regKernel_right hD hSymm hMeas hBall (add_pos hτ ht2) x)
      (fun _ _ ↦ hωb) (fun s hs _ _ u ↦ (hω.harmonic hs u).symm)
      (fun s hs τ hτ u ↦ by
        rw [add_assoc]
        exact regKernel_add hD hUG hSymm hMeas hCK hBall hs (add_pos hτ ht2) x u)
      (fun τ hτ p q ↦ by
        rw [abs_le]; constructor <;> linarith [hf_bdd τ hτ p, hf_bdd τ hτ q])
      (t / 2) ht2 y z
    rw [add_halves] at hdec
    have hscale : (dist y z / Real.sqrt (t / 2)) ^ γ₀ =
        (Real.sqrt 2) ^ γ₀ * (dist y z / Real.sqrt t) ^ γ₀ := by
      rw [show dist y z / Real.sqrt (t / 2) = Real.sqrt 2 * (dist y z / Real.sqrt t) by
        rw [hrt_eq]; field_simp [hrt2.ne', (Real.sqrt_pos.mpr two_pos).ne']]
      exact Real.mul_rpow (Real.sqrt_nonneg 2) (div_nonneg dist_nonneg hrt.le)
    rw [hscale] at hdec
    linarith [show C_osc * ((Real.sqrt 2) ^ γ₀ * (dist y z / Real.sqrt t) ^ γ₀) * G =
        C_A * (μ (ball x (Real.sqrt t))).toReal⁻¹ * (dist y z / Real.sqrt t) ^ γ₀ by
      dsimp [C_A, G]; ring]
  have hB : |regKernel μ P t x y / ω y - regKernel μ P t x z / ω z| ≤
      C_B * (μ (ball x (Real.sqrt t))).toReal⁻¹ * Real.exp (-(dist x y) ^ 2 / (8 * c₂ * t)) := by
    have hc2 : 0 < c₂ := hUG.2.1
    have hy_nn := regKernel_nonneg hLG ht x y
    have hz_nn := regKernel_nonneg hLG ht x z
    have hy_ug := hreg_ug t ht x y; rw [abs_of_nonneg hy_nn] at hy_ug
    have hz_ug := hreg_ug t ht x z; rw [abs_of_nonneg hz_nn] at hz_ug
    have htri : (dist x y) ^ 2 ≤ 2 * (dist x z) ^ 2 + 2 * t := by
      have h1 : dist x y ≤ dist x z + Real.sqrt t :=
        (dist_triangle x z y).trans (by rw [dist_comm z y]; linarith)
      have h2 := pow_le_pow_left₀ dist_nonneg h1 2
      have h3 : (dist x z + Real.sqrt t) ^ 2 ≤ 2 * (dist x z) ^ 2 + 2 * (Real.sqrt t) ^ 2 := by
        nlinarith [sq_nonneg (dist x z - Real.sqrt t)]
      rw [Real.sq_sqrt ht.le] at h3
      linarith
    have hexp_z : Real.exp (-(dist x z) ^ 2 / (4 * c₂ * t)) ≤
        Real.exp (1 / (4 * c₂)) * Real.exp (-(dist x y) ^ 2 / (8 * c₂ * t)) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have h1 : -(dist x z) ^ 2 / (4 * c₂ * t) * (8 * c₂ * t) = -2 * (dist x z) ^ 2 := by
        field_simp [hc2.ne', ht.ne']; ring
      have h2 : (1 / (4 * c₂) + -(dist x y) ^ 2 / (8 * c₂ * t)) * (8 * c₂ * t) =
          2 * t - (dist x y) ^ 2 := by field_simp [hc2.ne', ht.ne']; ring
      rw [← mul_le_mul_iff_left₀ (show 0 < 8 * c₂ * t by positivity), h1, h2]
      linarith
    have hexp_y : Real.exp (-(dist x y) ^ 2 / (4 * c₂ * t)) ≤
        Real.exp (-(dist x y) ^ 2 / (8 * c₂ * t)) := by
      refine Real.exp_le_exp.mpr ?_
      rw [neg_div, neg_div, neg_le_neg_iff, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [sq_nonneg (dist x y), mul_pos hc2 ht]
    have hy_div : regKernel μ P t x y / ω y ≤
        (C_r / c_ω) * (μ (ball x (Real.sqrt t))).toReal⁻¹ *
          Real.exp (-(dist x y) ^ 2 / (8 * c₂ * t)) := by
      calc regKernel μ P t x y / ω y
        _ ≤ (C_r * (μ (ball x (Real.sqrt t))).toReal⁻¹ *
              Real.exp (-(dist x y) ^ 2 / (4 * c₂ * t))) / c_ω :=
          div_le_div₀ (by positivity) hy_ug hc_ω (hωb y).1
        _ = (C_r / c_ω) * (μ (ball x (Real.sqrt t))).toReal⁻¹ *
              Real.exp (-(dist x y) ^ 2 / (4 * c₂ * t)) := by ring
        _ ≤ _ := by gcongr
    have hz_div : regKernel μ P t x z / ω z ≤
        (C_r / c_ω) * Real.exp (1 / (4 * c₂)) * (μ (ball x (Real.sqrt t))).toReal⁻¹ *
          Real.exp (-(dist x y) ^ 2 / (8 * c₂ * t)) := by
      calc regKernel μ P t x z / ω z
        _ ≤ (C_r * (μ (ball x (Real.sqrt t))).toReal⁻¹ *
              Real.exp (-(dist x z) ^ 2 / (4 * c₂ * t))) / c_ω :=
          div_le_div₀ (by positivity) hz_ug hc_ω (hωb z).1
        _ = (C_r / c_ω) * (μ (ball x (Real.sqrt t))).toReal⁻¹ *
              Real.exp (-(dist x z) ^ 2 / (4 * c₂ * t)) := by ring
        _ ≤ (C_r / c_ω) * (μ (ball x (Real.sqrt t))).toReal⁻¹ *
              (Real.exp (1 / (4 * c₂)) * Real.exp (-(dist x y) ^ 2 / (8 * c₂ * t))) := by gcongr
        _ = _ := by ring
    have hdiff : |regKernel μ P t x y / ω y - regKernel μ P t x z / ω z| ≤
        regKernel μ P t x y / ω y + regKernel μ P t x z / ω z := by
      have ha : 0 ≤ regKernel μ P t x y / ω y := div_nonneg hy_nn (hω.pos y).le
      have hb' : 0 ≤ regKernel μ P t x z / ω z := div_nonneg hz_nn (hω.pos z).le
      rw [abs_le]; constructor <;> linarith
    linarith [show C_B * (μ (ball x (Real.sqrt t))).toReal⁻¹ *
        Real.exp (-(dist x y) ^ 2 / (8 * c₂ * t)) =
        (C_r / c_ω) * (μ (ball x (Real.sqrt t))).toReal⁻¹ *
          Real.exp (-(dist x y) ^ 2 / (8 * c₂ * t)) +
        (C_r / c_ω) * Real.exp (1 / (4 * c₂)) * (μ (ball x (Real.sqrt t))).toReal⁻¹ *
          Real.exp (-(dist x y) ^ 2 / (8 * c₂ * t)) by dsimp [C_B]; ring]
  set Δ := |regKernel μ P t x y / ω y - regKernel μ P t x z / ω z|
  have hsq : Δ ^ 2 ≤
      (C_A * C_B) * ((μ (ball x (Real.sqrt t))).toReal⁻¹) ^ 2 *
        (dist y z / Real.sqrt t) ^ γ₀ * Real.exp (-(dist x y) ^ 2 / (8 * c₂ * t)) := by
    calc Δ ^ 2 = Δ * Δ := sq Δ
      _ ≤ (C_A * (μ (ball x (Real.sqrt t))).toReal⁻¹ * (dist y z / Real.sqrt t) ^ γ₀) *
            (C_B * (μ (ball x (Real.sqrt t))).toReal⁻¹ *
              Real.exp (-(dist x y) ^ 2 / (8 * c₂ * t))) :=
        mul_le_mul hA hB (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have h_rhs_sq :
      (Real.sqrt (C_A * C_B) * (μ (ball x (Real.sqrt t))).toReal⁻¹ *
        (dist y z / Real.sqrt t) ^ (γ₀ / 2) *
        Real.exp (-(dist x y) ^ 2 / (16 * c₂ * t))) ^ 2 =
      (C_A * C_B) * ((μ (ball x (Real.sqrt t))).toReal⁻¹) ^ 2 *
        (dist y z / Real.sqrt t) ^ γ₀ * Real.exp (-(dist x y) ^ 2 / (8 * c₂ * t)) := by
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (mul_pos hCA_pos hCB_pos).le]
    have hrp : ((dist y z / Real.sqrt t) ^ (γ₀ / 2)) ^ 2 = (dist y z / Real.sqrt t) ^ γ₀ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (div_nonneg dist_nonneg hrt.le)]
      congr 1; push_cast; ring
    have hexp : (Real.exp (-(dist x y) ^ 2 / (16 * c₂ * t))) ^ 2 =
        Real.exp (-(dist x y) ^ 2 / (8 * c₂ * t)) := by
      rw [sq, ← Real.exp_add]; congr 1; field_simp [hUG.2.1.ne', ht.ne']; ring
    rw [hrp, hexp]
  rw [← Real.sqrt_sq (show 0 ≤ Δ from abs_nonneg _)]
  calc Real.sqrt (Δ ^ 2)
    _ ≤ Real.sqrt ((Real.sqrt (C_A * C_B) * (μ (ball x (Real.sqrt t))).toReal⁻¹ *
          (dist y z / Real.sqrt t) ^ (γ₀ / 2) *
          Real.exp (-(dist x y) ^ 2 / (16 * c₂ * t))) ^ 2) := by
      rw [h_rhs_sq]; exact Real.sqrt_le_sqrt hsq
    _ = Real.sqrt (C_A * C_B) * (μ (ball x (Real.sqrt t))).toReal⁻¹ *
          (dist y z / Real.sqrt t) ^ (γ₀ / 2) *
          Real.exp (-(dist x y) ^ 2 / (16 * c₂ * t)) :=
      Real.sqrt_sq (by positivity)

/-- Almost-everywhere weighted Hölder regularity for `P` itself under only a.e.
`HasChapmanKolmogorov`. -/
theorem IsHarmonicWeight.holder_kernel_div_ae {P : ℝ → Y → Y → ℝ} {ω : Y → ℝ}
    {d C_d C₁ c₁ C₂ c₂ : ℝ}
    (hω : IsHarmonicWeight μ P ω)
    (hD : IsPolyDoublingMeasure μ d C_d) (hUG : HasUpperGaussianBound μ P C₂ c₂)
    (hLG : HasLowerGaussianBound μ P C₁ c₁)
    (hSymm : ∀ t : ℝ, 0 < t → ∀ x y : Y, P t x y = P t y x)
    (hMeas : ∀ t : ℝ, 0 < t → Measurable (Function.uncurry (P t)))
    (hCK : HasChapmanKolmogorov μ P)
    (hBall : ∀ x : Y, ∀ r > 0, 0 < μ (ball x r) ∧ μ (ball x r) < ⊤) :
    ∃ γ c C : ℝ, 0 < γ ∧ 0 < c ∧ 0 < C ∧
      ∀ t : ℝ, 0 < t → ∀ y z : Y, dist y z ≤ Real.sqrt t →
        ∀ᵐ x ∂μ, |P t x y / ω y - P t x z / ω z| ≤
          C * (μ (ball x (Real.sqrt t))).toReal⁻¹ *
            (dist y z / Real.sqrt t) ^ γ * Real.exp (-(dist x y) ^ 2 / (c * t)) := by
  obtain ⟨γ, c, C, hγ, hc, hC, hreg⟩ :=
    hω.holder_regKernel_div hD hUG hLG hSymm hMeas hCK hBall
  refine ⟨γ, c, C, hγ, hc, hC, fun t ht y z hyz ↦ ?_⟩
  filter_upwards [regKernel_ae_eq hCK ht y, regKernel_ae_eq hCK ht z] with x hxy hxz
  rw [hxy, hxz]
  exact hreg t ht x y z hyz

/-- Pointwise weighted Hölder regularity for `P` everywhere under
`HasPointwiseChapmanKolmogorov`. -/
theorem IsHarmonicWeight.holder_kernel_div {P : ℝ → Y → Y → ℝ} {ω : Y → ℝ}
    {d C_d C₁ c₁ C₂ c₂ : ℝ}
    (hω : IsHarmonicWeight μ P ω)
    (hD : IsPolyDoublingMeasure μ d C_d) (hUG : HasUpperGaussianBound μ P C₂ c₂)
    (hLG : HasLowerGaussianBound μ P C₁ c₁)
    (hSymm : ∀ t : ℝ, 0 < t → ∀ x y : Y, P t x y = P t y x)
    (hMeas : ∀ t : ℝ, 0 < t → Measurable (Function.uncurry (P t)))
    (hPCK : HasPointwiseChapmanKolmogorov μ P)
    (hBall : ∀ x : Y, ∀ r > 0, 0 < μ (ball x r) ∧ μ (ball x r) < ⊤) :
    ∃ γ c C : ℝ, 0 < γ ∧ 0 < c ∧ 0 < C ∧
      ∀ t : ℝ, 0 < t → ∀ x y z : Y, dist y z ≤ Real.sqrt t →
        |P t x y / ω y - P t x z / ω z| ≤
          C * (μ (ball x (Real.sqrt t))).toReal⁻¹ *
            (dist y z / Real.sqrt t) ^ γ * Real.exp (-(dist x y) ^ 2 / (c * t)) := by
  have hInt : ∀ s : ℝ, 0 < s → ∀ t : ℝ, 0 < t → ∀ y : Y,
      ∀ᵐ x ∂μ, Integrable (fun w ↦ P s x w * P t w y) μ := fun s hs t ht y ↦
    .of_forall fun x ↦ by
      have h1 := hUG.integrable_kernel_real hD hSymm ht y
        ((hMeas t ht).comp (measurable_const.prodMk measurable_id))
      have h2 : Integrable (fun w ↦ P t w y) μ := by
        simpa only [fun w ↦ hSymm t ht y w] using h1
      exact h2.bdd_mul
        ((hMeas s hs).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
        (.of_forall fun w ↦ by
          rw [Real.norm_eq_abs, hSymm s hs x w]; exact hUG.abs_kernel_le_bound hs w x)
  obtain ⟨γ, c, C, hγ, hc, hC, hreg⟩ :=
    hω.holder_regKernel_div hD hUG hLG hSymm hMeas (hPCK.toHasChapmanKolmogorov hInt) hBall
  refine ⟨γ, c, C, hγ, hc, hC, fun t ht x y z hyz ↦ ?_⟩
  rw [← regKernel_eq_of_pointwise hPCK ht x y, ← regKernel_eq_of_pointwise hPCK ht x z]
  exact hreg t ht x y z hyz

/-- Lower Lebesgue integral `L¹` Hölder estimate (`lippt`) for `P` itself under only a.e.
`HasChapmanKolmogorov`. -/
theorem IsHarmonicWeight.lintegral_abs_sub_kernel_div_le {P : ℝ → Y → Y → ℝ} {ω : Y → ℝ}
    {d C_d C₁ c₁ C₂ c₂ : ℝ}
    (hω : IsHarmonicWeight μ P ω)
    (hD : IsPolyDoublingMeasure μ d C_d) (hUG : HasUpperGaussianBound μ P C₂ c₂)
    (hLG : HasLowerGaussianBound μ P C₁ c₁)
    (hSymm : ∀ t : ℝ, 0 < t → ∀ x y : Y, P t x y = P t y x)
    (hMeas : ∀ t : ℝ, 0 < t → Measurable (Function.uncurry (P t)))
    (hCK : HasChapmanKolmogorov μ P)
    (hBall : ∀ x : Y, ∀ r > 0, 0 < μ (ball x r) ∧ μ (ball x r) < ⊤) :
    ∃ γ C : ℝ, 0 < γ ∧ 0 < C ∧
      ∀ t : ℝ, 0 < t → ∀ y z : Y, dist y z ≤ Real.sqrt t →
        ∫⁻ x, ENNReal.ofReal |P t x y / ω y - P t x z / ω z| ∂μ ≤
          ENNReal.ofReal (C * (dist y z / Real.sqrt t) ^ γ) := by
  obtain ⟨γ, c, C₀, hγ, hc, hC₀, hae⟩ :=
    hω.holder_kernel_div_ae hD hUG hLG hSymm hMeas hCK hBall
  obtain ⟨C_int, hC_int, htail⟩ := lintegral_poly_mul_exp_le hD (α := d) (c := c) hD.dim_pos.le hc
  refine ⟨γ, C₀ * C_d * C_int, hγ, by have := hD.const_pos; positivity, fun t ht y z hyz ↦ ?_⟩
  have hrt : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have hby_pos : 0 < (μ (ball y (Real.sqrt t))).toReal :=
    ENNReal.toReal_pos (hBall y _ hrt).1.ne' (hBall y _ hrt).2.ne
  set coeff : ℝ := C₀ * C_d * (μ (ball y (Real.sqrt t))).toReal⁻¹ *
      (dist y z / Real.sqrt t) ^ γ
  have hcoeff_nn : 0 ≤ coeff := by have := hD.const_pos.le; positivity
  have hpt : ∀ᵐ x ∂μ,
      ENNReal.ofReal |P t x y / ω y - P t x z / ω z| ≤
        ENNReal.ofReal coeff *
          ENNReal.ofReal ((1 + dist y x / Real.sqrt t) ^ d *
            Real.exp (-(dist y x) ^ 2 / (c * (Real.sqrt t) ^ 2))) := by
    filter_upwards [hae t ht y z hyz] with x hx
    rw [← ENNReal.ofReal_mul hcoeff_nn]
    refine ENNReal.ofReal_le_ofReal ?_
    have hinv := hD.inv_toReal_ball_le_mul y x hrt
    rw [Real.sq_sqrt ht.le, dist_comm y x]
    calc |P t x y / ω y - P t x z / ω z|
      _ ≤ C₀ * (μ (ball x (Real.sqrt t))).toReal⁻¹ * (dist y z / Real.sqrt t) ^ γ *
            Real.exp (-(dist x y) ^ 2 / (c * t)) := hx
      _ ≤ C₀ * (C_d * (1 + dist x y / Real.sqrt t) ^ d * (μ (ball y (Real.sqrt t))).toReal⁻¹) *
            (dist y z / Real.sqrt t) ^ γ * Real.exp (-(dist x y) ^ 2 / (c * t)) := by
        have hinv' : (μ (ball x (Real.sqrt t))).toReal⁻¹ ≤
            C_d * (1 + dist x y / Real.sqrt t) ^ d * (μ (ball y (Real.sqrt t))).toReal⁻¹ := by
          simpa [dist_comm] using hinv
        gcongr
      _ = coeff * ((1 + dist x y / Real.sqrt t) ^ d * Real.exp (-(dist x y) ^ 2 / (c * t))) := by
        dsimp [coeff]; ring
  calc ∫⁻ x, ENNReal.ofReal |P t x y / ω y - P t x z / ω z| ∂μ
    _ ≤ ∫⁻ x, ENNReal.ofReal coeff *
          ENNReal.ofReal ((1 + dist y x / Real.sqrt t) ^ d *
            Real.exp (-(dist y x) ^ 2 / (c * (Real.sqrt t) ^ 2))) ∂μ := lintegral_mono_ae hpt
    _ = ENNReal.ofReal coeff *
          ∫⁻ x, ENNReal.ofReal ((1 + dist y x / Real.sqrt t) ^ d *
            Real.exp (-(dist y x) ^ 2 / (c * (Real.sqrt t) ^ 2))) ∂μ :=
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal coeff * (ENNReal.ofReal C_int * μ (ball y (Real.sqrt t))) := by
      gcongr; exact htail y hrt
    _ = ENNReal.ofReal (C₀ * C_d * C_int * (dist y z / Real.sqrt t) ^ γ) := by
      rw [← mul_assoc, ← ENNReal.ofReal_mul hcoeff_nn,
        ← ENNReal.ofReal_toReal (hBall y _ hrt).2.ne, ← ENNReal.ofReal_mul (by positivity)]
      congr 1; dsimp [coeff]; field_simp [hby_pos.ne']

/-- Bochner `L¹` Hölder estimate (`lippt`) for `P` itself under only a.e.
`HasChapmanKolmogorov`, together with `Integrable`. -/
theorem IsHarmonicWeight.integral_abs_sub_kernel_div_le {P : ℝ → Y → Y → ℝ} {ω : Y → ℝ}
    {d C_d C₁ c₁ C₂ c₂ : ℝ}
    (hω : IsHarmonicWeight μ P ω)
    (hD : IsPolyDoublingMeasure μ d C_d) (hUG : HasUpperGaussianBound μ P C₂ c₂)
    (hLG : HasLowerGaussianBound μ P C₁ c₁)
    (hSymm : ∀ t : ℝ, 0 < t → ∀ x y : Y, P t x y = P t y x)
    (hMeas : ∀ t : ℝ, 0 < t → Measurable (Function.uncurry (P t)))
    (hCK : HasChapmanKolmogorov μ P)
    (hBall : ∀ x : Y, ∀ r > 0, 0 < μ (ball x r) ∧ μ (ball x r) < ⊤) :
    ∃ γ C : ℝ, 0 < γ ∧ 0 < C ∧
      ∀ t : ℝ, 0 < t → ∀ y z : Y, dist y z ≤ Real.sqrt t →
        Integrable (fun x ↦ |P t x y / ω y - P t x z / ω z|) μ ∧
        ∫ x, |P t x y / ω y - P t x z / ω z| ∂μ ≤ C * (dist y z / Real.sqrt t) ^ γ := by
  obtain ⟨γ, C, hγ, hC, hlin⟩ :=
    hω.lintegral_abs_sub_kernel_div_le hD hUG hLG hSymm hMeas hCK hBall
  refine ⟨γ, C, hγ, hC, fun t ht y z hyz ↦ ?_⟩
  have hmeas : Measurable (fun x ↦ |P t x y / ω y - P t x z / ω z|) :=
    continuous_abs.measurable.comp
      ((((hMeas t ht).comp (measurable_id.prodMk measurable_const)).div_const _).sub
        (((hMeas t ht).comp (measurable_id.prodMk measurable_const)).div_const _))
  have hl := hlin t ht y z hyz
  have hint : Integrable (fun x ↦ |P t x y / ω y - P t x z / ω z|) μ := by
    refine ⟨hmeas.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    calc ∫⁻ x, ‖|P t x y / ω y - P t x z / ω z|‖ₑ ∂μ
      _ = ∫⁻ x, ENNReal.ofReal |P t x y / ω y - P t x z / ω z| ∂μ :=
        lintegral_congr fun x ↦ by rw [← ofReal_norm, Real.norm_eq_abs, abs_abs]
      _ ≤ ENNReal.ofReal (C * (dist y z / Real.sqrt t) ^ γ) := hl
      _ < ⊤ := ENNReal.ofReal_lt_top
  refine ⟨hint, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ ↦ abs_nonneg _)
    hmeas.aestronglyMeasurable]
  calc (∫⁻ x, ENNReal.ofReal |P t x y / ω y - P t x z / ω z| ∂μ).toReal
    _ ≤ (ENNReal.ofReal (C * (dist y z / Real.sqrt t) ^ γ)).toReal :=
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hl
    _ = C * (dist y z / Real.sqrt t) ^ γ := ENNReal.toReal_ofReal (by positivity)

end HolderEstimates

/-! ### 5. Concrete Nontrivial Witnesses and Sharpness Counterexample on `ℝ` -/

section RealWitnesses

/-- The 1D Euclidean Gaussian heat kernel has unit total mass `∫ y, realGaussianKernel t x y = 1`
for every `t > 0` and `x : ℝ`. -/
theorem integral_realGaussianKernel {t : ℝ} (ht : 0 < t) (x : ℝ) :
    ∫ y : ℝ, realGaussianKernel t x y ∂volume = 1 := by
  have h1 : (fun y : ℝ ↦ realGaussianKernel t x y) =
      fun y : ℝ ↦ (Real.sqrt (4 * Real.pi * t))⁻¹ *
        Real.exp (-((4 * t)⁻¹) * (y - x) ^ 2) := by
    ext y; rw [realGaussianKernel_def]; congr 2; field_simp [ht.ne']; ring
  rw [h1, integral_const_mul, integral_sub_right_eq_self (f := fun u : ℝ ↦
    Real.exp (-((4 * t)⁻¹) * u ^ 2)) x, integral_gaussian ((4 * t)⁻¹)]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hdiv : Real.pi / (4 * t)⁻¹ = 4 * Real.pi * t := by field_simp [ht.ne']
  rw [hdiv, inv_mul_cancel₀ (Real.sqrt_pos.mpr (by positivity)).ne']

/-- The 1D Gaussian heat kernel satisfies pointwise Chapman–Kolmogorov everywhere on
`(ℝ, volume)`. -/
theorem hasPointwiseChapmanKolmogorov_realGaussianKernel :
    HasPointwiseChapmanKolmogorov (volume : Measure ℝ) realGaussianKernel := by
  intro s hs t ht x y
  have hst : 0 < s + t := add_pos hs ht
  have hpi : 0 < Real.pi := Real.pi_pos
  set a : ℝ := (4 * s)⁻¹ + (4 * t)⁻¹
  have ha : 0 < a := by positivity
  set m : ℝ := (t * x + s * y) / (s + t)
  have hsq : ∀ w : ℝ, -(x - w) ^ 2 / (4 * s) + -(w - y) ^ 2 / (4 * t) =
      -(x - y) ^ 2 / (4 * (s + t)) + (-a * (w - m) ^ 2) := fun w ↦ by
    dsimp [a, m]; field_simp [hs.ne', ht.ne', hst.ne']; ring
  have hint_eq : (fun w : ℝ ↦ realGaussianKernel s x w * realGaussianKernel t w y) =
      fun w : ℝ ↦ ((Real.sqrt (4 * Real.pi * s))⁻¹ * (Real.sqrt (4 * Real.pi * t))⁻¹ *
        Real.exp (-(x - y) ^ 2 / (4 * (s + t)))) * Real.exp (-a * (w - m) ^ 2) := by
    ext w
    rw [realGaussianKernel_def, realGaussianKernel_def,
      show (Real.sqrt (4 * Real.pi * s))⁻¹ * Real.exp (-(x - w) ^ 2 / (4 * s)) *
          ((Real.sqrt (4 * Real.pi * t))⁻¹ * Real.exp (-(w - y) ^ 2 / (4 * t))) =
        (Real.sqrt (4 * Real.pi * s))⁻¹ * (Real.sqrt (4 * Real.pi * t))⁻¹ *
          (Real.exp (-(x - w) ^ 2 / (4 * s)) * Real.exp (-(w - y) ^ 2 / (4 * t))) by ring,
      ← Real.exp_add, hsq w, Real.exp_add]
    ring
  rw [hint_eq, integral_const_mul, integral_sub_right_eq_self (f := fun u : ℝ ↦
    Real.exp (-a * u ^ 2)) m, integral_gaussian a, realGaussianKernel_def]
  have ha_eq : a = (s + t) / (4 * s * t) := by dsimp [a]; field_simp [hs.ne', ht.ne']; ring
  have hsqrt_eq : (Real.sqrt (4 * Real.pi * s))⁻¹ * (Real.sqrt (4 * Real.pi * t))⁻¹ *
      Real.sqrt (Real.pi / a) = (Real.sqrt (4 * Real.pi * (s + t)))⁻¹ := by
    rw [ha_eq, show Real.pi / ((s + t) / (4 * s * t)) = (4 * Real.pi * s * t) / (s + t) by
      field_simp [hs.ne', ht.ne', hst.ne']]
    have hL : 0 < Real.sqrt (4 * Real.pi * s) := Real.sqrt_pos.mpr (by positivity)
    have hR : 0 < Real.sqrt (4 * Real.pi * t) := Real.sqrt_pos.mpr (by positivity)
    have hS : 0 < Real.sqrt (4 * Real.pi * (s + t)) := Real.sqrt_pos.mpr (by positivity)
    apply mul_left_cancel₀ (mul_pos (mul_pos hL hR) hS).ne'
    have hsq_eq : ((Real.sqrt (4 * Real.pi * s) * Real.sqrt (4 * Real.pi * t) *
        Real.sqrt (4 * Real.pi * (s + t))) *
        ((Real.sqrt (4 * Real.pi * s))⁻¹ * (Real.sqrt (4 * Real.pi * t))⁻¹ *
          Real.sqrt (4 * Real.pi * s * t / (s + t)))) ^ 2 =
        ((Real.sqrt (4 * Real.pi * s) * Real.sqrt (4 * Real.pi * t) *
          Real.sqrt (4 * Real.pi * (s + t))) *
          (Real.sqrt (4 * Real.pi * (s + t)))⁻¹) ^ 2 := by
      have h1 : Real.sqrt (4 * Real.pi * s) * Real.sqrt (4 * Real.pi * t) *
          Real.sqrt (4 * Real.pi * (s + t)) *
          ((Real.sqrt (4 * Real.pi * s))⁻¹ * (Real.sqrt (4 * Real.pi * t))⁻¹ *
            Real.sqrt (4 * Real.pi * s * t / (s + t))) =
          Real.sqrt (4 * Real.pi * (s + t)) * Real.sqrt (4 * Real.pi * s * t / (s + t)) := by
        field_simp [hL.ne', hR.ne']
      have h2 : Real.sqrt (4 * Real.pi * s) * Real.sqrt (4 * Real.pi * t) *
          Real.sqrt (4 * Real.pi * (s + t)) * (Real.sqrt (4 * Real.pi * (s + t)))⁻¹ =
          Real.sqrt (4 * Real.pi * s) * Real.sqrt (4 * Real.pi * t) := by
        field_simp [hS.ne']
      rw [h1, h2, mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
        Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      field_simp [hst.ne']
    have hnn1 : 0 ≤ Real.sqrt (4 * Real.pi * s) * Real.sqrt (4 * Real.pi * t) *
        Real.sqrt (4 * Real.pi * (s + t)) *
        ((Real.sqrt (4 * Real.pi * s))⁻¹ * (Real.sqrt (4 * Real.pi * t))⁻¹ *
          Real.sqrt (4 * Real.pi * s * t / (s + t))) := by positivity
    have hnn2 : 0 ≤ Real.sqrt (4 * Real.pi * s) * Real.sqrt (4 * Real.pi * t) *
        Real.sqrt (4 * Real.pi * (s + t)) * (Real.sqrt (4 * Real.pi * (s + t)))⁻¹ := by positivity
    nlinarith [sq_nonneg ((Real.sqrt (4 * Real.pi * s) * Real.sqrt (4 * Real.pi * t) *
        Real.sqrt (4 * Real.pi * (s + t))) *
        ((Real.sqrt (4 * Real.pi * s))⁻¹ * (Real.sqrt (4 * Real.pi * t))⁻¹ *
          Real.sqrt (4 * Real.pi * s * t / (s + t))) -
        (Real.sqrt (4 * Real.pi * s) * Real.sqrt (4 * Real.pi * t) *
          Real.sqrt (4 * Real.pi * (s + t))) * (Real.sqrt (4 * Real.pi * (s + t)))⁻¹)]
  rw [show (Real.sqrt (4 * Real.pi * s))⁻¹ * (Real.sqrt (4 * Real.pi * t))⁻¹ *
      Real.exp (-(x - y) ^ 2 / (4 * (s + t))) * Real.sqrt (Real.pi / a) =
      ((Real.sqrt (4 * Real.pi * s))⁻¹ * (Real.sqrt (4 * Real.pi * t))⁻¹ *
        Real.sqrt (Real.pi / a)) * Real.exp (-(x - y) ^ 2 / (4 * (s + t))) by ring, hsqrt_eq]

/-- Positive witness: every positive constant `c > 0` is a harmonic weight for `realGaussianKernel`
on `(ℝ, volume)`. -/
theorem isHarmonicWeight_realGaussianKernel_const {c : ℝ} (hc : 0 < c) :
    IsHarmonicWeight (volume : Measure ℝ) realGaussianKernel (fun _ ↦ c) := by
  refine ⟨measurable_const, ⟨c, c, hc, le_rfl, fun _ ↦ ⟨le_rfl, le_rfl⟩⟩, fun t ht x ↦ ?_⟩
  rw [integral_mul_const, integral_realGaussianKernel ht x, one_mul]

/-- Uniqueness witness: every `IsHarmonicWeight` for `realGaussianKernel` on `(ℝ, volume)` is a
positive constant. -/
theorem isHarmonicWeight_realGaussianKernel_eq_const {ω : ℝ → ℝ}
    (hω : IsHarmonicWeight (volume : Measure ℝ) realGaussianKernel ω) :
    ∃ c > 0, ∀ x : ℝ, ω x = c := by
  have hmeas : ∀ t : ℝ, 0 < t → Measurable (Function.uncurry (realGaussianKernel t)) :=
    fun t _ ↦ by
      have : Function.uncurry (realGaussianKernel t) = fun p : ℝ × ℝ ↦
          (Real.sqrt (4 * Real.pi * t))⁻¹ * Real.exp (-(p.1 - p.2) ^ 2 / (4 * t)) := by
        ext ⟨x, y⟩; exact realGaussianKernel_def t x y
      rw [this]
      exact (continuous_const.mul (Real.continuous_exp.comp
        ((((continuous_fst.sub continuous_snd).pow 2).neg).div_const _))).measurable
  have hball : ∀ x : ℝ, ∀ r > 0, 0 < (volume : Measure ℝ) (ball x r) ∧
      (volume : Measure ℝ) (ball x r) < ⊤ := fun x _ hr ↦
    ⟨hasBijectiveBallVolume_volume_real.measure_ball_pos x hr,
     hasBijectiveBallVolume_volume_real.measure_ball_lt_top x hr⟩
  obtain ⟨κ, hκ, h⟩ := isHarmonicWeight_unique_up_to_pos_scalar
    isPolyDoublingMeasure_volume_real hasUpperGaussianBound_realGaussianKernel
    hasLowerGaussianBound_realGaussianKernel (fun t _ x y ↦ realGaussianKernel_symm t x y)
    hmeas hball hω (isHarmonicWeight_realGaussianKernel_const zero_lt_one) 0
  exact ⟨κ, hκ, fun x ↦ by simpa using h x⟩

/-- Negative witness: the zero function is not a harmonic weight. -/
theorem not_isHarmonicWeight_realGaussianKernel_zero :
    ¬ IsHarmonicWeight (volume : Measure ℝ) realGaussianKernel (fun _ ↦ (0 : ℝ)) := fun h ↦
  (h.pos 0).ne' rfl

/-- Negative witness: the unbounded harmonic function `x ↦ x` is not a bounded harmonic weight. -/
theorem not_isHarmonicWeight_realGaussianKernel_id :
    ¬ IsHarmonicWeight (volume : Measure ℝ) realGaussianKernel id := fun h ↦ by
  obtain ⟨c, C, hc, _, hb⟩ := h.bounds
  have hC1 : (id : ℝ → ℝ) (C + 1) ≤ C := (hb (C + 1)).2
  simp only [id_eq] at hC1
  linarith

/-- Single-point perturbation of the 1D Gaussian kernel at `(0, 0)`: demonstrates that pointwise
`conlip` genuinely requires pointwise `HasPointwiseChapmanKolmogorov` rather than a.e.
`HasChapmanKolmogorov`. -/
def perturbedGaussianKernel (t x y : ℝ) : ℝ :=
  if x = 0 ∧ y = 0 then 3 * realGaussianKernel t 0 0 else realGaussianKernel t x y

/-- Definitional unfolding of `MeasureTheory.perturbedGaussianKernel`. -/
theorem perturbedGaussianKernel_def (t x y : ℝ) :
    perturbedGaussianKernel t x y =
      if x = 0 ∧ y = 0 then 3 * realGaussianKernel t 0 0 else realGaussianKernel t x y :=
  rfl

/-- Evaluation of `perturbedGaussianKernel` at `(0, 0)`. -/
@[simp]
theorem perturbedGaussianKernel_zero (t : ℝ) :
    perturbedGaussianKernel t 0 0 = 3 * realGaussianKernel t 0 0 := by
  simp [perturbedGaussianKernel_def]

/-- Evaluation of `perturbedGaussianKernel` away from `x = 0`. -/
@[simp]
theorem perturbedGaussianKernel_of_ne_left {t x y : ℝ} (hx : x ≠ 0) :
    perturbedGaussianKernel t x y = realGaussianKernel t x y := by
  simp [perturbedGaussianKernel_def, hx]

/-- Evaluation of `perturbedGaussianKernel` away from `y = 0`. -/
@[simp]
theorem perturbedGaussianKernel_of_ne_right {t x y : ℝ} (hy : y ≠ 0) :
    perturbedGaussianKernel t x y = realGaussianKernel t x y := by
  simp [perturbedGaussianKernel_def, hy]

/-- Symmetry of the single-point perturbed Gaussian kernel `perturbedGaussianKernel`. -/
theorem perturbedGaussianKernel_symm (t x y : ℝ) :
    perturbedGaussianKernel t x y = perturbedGaussianKernel t y x := by
  simp only [perturbedGaussianKernel_def]
  by_cases h : x = 0 ∧ y = 0
  · rcases h with ⟨rfl, rfl⟩; simp
  · have h' : ¬(y = 0 ∧ x = 0) := fun ⟨hy, hx⟩ ↦ h ⟨hx, hy⟩
    simp [h, h', realGaussianKernel_symm]

/-- Joint measurability of `perturbedGaussianKernel t` on `ℝ × ℝ`. -/
theorem perturbedGaussianKernel_measurable (t : ℝ) :
    Measurable (Function.uncurry (perturbedGaussianKernel t)) := by
  have heq : Function.uncurry (perturbedGaussianKernel t) =
      fun p : ℝ × ℝ ↦ if p ∈ ({((0 : ℝ), (0 : ℝ))} : Set (ℝ × ℝ)) then
        3 * realGaussianKernel t 0 0
      else (Real.sqrt (4 * Real.pi * t))⁻¹ * Real.exp (-(p.1 - p.2) ^ 2 / (4 * t)) := by
    ext ⟨x, y⟩; simp [perturbedGaussianKernel_def, realGaussianKernel_def, Prod.ext_iff]
  rw [heq]
  exact Measurable.ite (measurableSet_singleton _) measurable_const
    (continuous_const.mul (Real.continuous_exp.comp
      ((((continuous_fst.sub continuous_snd).pow 2).neg).div_const _))).measurable

/-- Upper Gaussian bound `(UG)` for `perturbedGaussianKernel` on `(ℝ, volume)`. -/
theorem hasUpperGaussianBound_perturbedGaussianKernel :
    HasUpperGaussianBound (volume : Measure ℝ) perturbedGaussianKernel
      (3 * (Real.sqrt Real.pi)⁻¹) 4 := by
  have hug := hasUpperGaussianBound_realGaussianKernel
  refine ⟨by have := hug.1; positivity, hug.2.1, fun t ht x y ↦ ?_⟩
  rw [perturbedGaussianKernel_def]
  split_ifs with h
  · rcases h with ⟨rfl, rfl⟩
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    have h1 := hug.2.2 t ht 0 0
    linarith [show 3 * ((Real.sqrt Real.pi)⁻¹ *
        ((volume : Measure ℝ) (ball (0 : ℝ) (Real.sqrt t))).toReal⁻¹ *
          Real.exp (-(dist (0 : ℝ) 0) ^ 2 / (4 * t))) =
        3 * (Real.sqrt Real.pi)⁻¹ *
          ((volume : Measure ℝ) (ball (0 : ℝ) (Real.sqrt t))).toReal⁻¹ *
          Real.exp (-(dist (0 : ℝ) 0) ^ 2 / (4 * t)) by ring]
  · have h1 := hug.2.2 t ht x y
    have hnn : 0 ≤ (Real.sqrt Real.pi)⁻¹ *
        ((volume : Measure ℝ) (ball y (Real.sqrt t))).toReal⁻¹ *
        Real.exp (-(dist x y) ^ 2 / (4 * t)) := by
      have : 0 ≤ ((volume : Measure ℝ) (ball y (Real.sqrt t))).toReal⁻¹ :=
        inv_nonneg.mpr ENNReal.toReal_nonneg
      positivity
    linarith [show 3 * (Real.sqrt Real.pi)⁻¹ *
        ((volume : Measure ℝ) (ball y (Real.sqrt t))).toReal⁻¹ *
        Real.exp (-(dist x y) ^ 2 / (4 * t)) =
        3 * ((Real.sqrt Real.pi)⁻¹ *
          ((volume : Measure ℝ) (ball y (Real.sqrt t))).toReal⁻¹ *
          Real.exp (-(dist x y) ^ 2 / (4 * t))) by ring]

/-- Lower Gaussian bound `(LG)` for `perturbedGaussianKernel` on `(ℝ, volume)`. -/
theorem hasLowerGaussianBound_perturbedGaussianKernel :
    HasLowerGaussianBound (volume : Measure ℝ) perturbedGaussianKernel (Real.sqrt Real.pi)⁻¹ 4 := by
  have hlg := hasLowerGaussianBound_realGaussianKernel
  refine ⟨hlg.1, hlg.2.1, fun t ht x y ↦ ?_⟩
  rw [perturbedGaussianKernel_def]
  split_ifs with h
  · rcases h with ⟨rfl, rfl⟩
    have h1 := hlg.2.2 t ht 0 0
    linarith [realGaussianKernel_nonneg t 0 0]
  · exact hlg.2.2 t ht x y

/-- Almost-everywhere Chapman–Kolmogorov identity for `perturbedGaussianKernel` on `(ℝ, volume)`. -/
theorem hasChapmanKolmogorov_perturbedGaussianKernel :
    HasChapmanKolmogorov (volume : Measure ℝ) perturbedGaussianKernel := by
  intro s hs t ht y
  have hae0 : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ 0 := by
    rw [ae_iff]; simp
  have hcongr : ∀ {x : ℝ}, x ≠ 0 →
      (fun w : ℝ ↦ perturbedGaussianKernel s x w * perturbedGaussianKernel t w y) =ᵐ[volume]
      fun w : ℝ ↦ realGaussianKernel s x w * realGaussianKernel t w y := fun hx ↦ by
    filter_upwards [hae0] with w hw
    simp [hx, hw]
  refine ⟨?_, ?_⟩
  · filter_upwards [hae0] with x hx
    rw [integrable_congr (hcongr hx)]
    set a : ℝ := (4 * s)⁻¹ + (4 * t)⁻¹
    have ha : 0 < a := by positivity
    set m : ℝ := (t * x + s * y) / (s + t)
    have hsq : ∀ w : ℝ, -(x - w) ^ 2 / (4 * s) + -(w - y) ^ 2 / (4 * t) =
        -(x - y) ^ 2 / (4 * (s + t)) + (-a * (w - m) ^ 2) := fun w ↦ by
      dsimp [a, m]; field_simp [hs.ne', ht.ne', (add_pos hs ht).ne']; ring
    have hint_eq : (fun w : ℝ ↦ realGaussianKernel s x w * realGaussianKernel t w y) =
        fun w : ℝ ↦ ((Real.sqrt (4 * Real.pi * s))⁻¹ * (Real.sqrt (4 * Real.pi * t))⁻¹ *
          Real.exp (-(x - y) ^ 2 / (4 * (s + t)))) * Real.exp (-a * (w - m) ^ 2) := by
      ext w
      rw [realGaussianKernel_def, realGaussianKernel_def,
        show (Real.sqrt (4 * Real.pi * s))⁻¹ * Real.exp (-(x - w) ^ 2 / (4 * s)) *
            ((Real.sqrt (4 * Real.pi * t))⁻¹ * Real.exp (-(w - y) ^ 2 / (4 * t))) =
          (Real.sqrt (4 * Real.pi * s))⁻¹ * (Real.sqrt (4 * Real.pi * t))⁻¹ *
            (Real.exp (-(x - w) ^ 2 / (4 * s)) * Real.exp (-(w - y) ^ 2 / (4 * t))) by ring,
        ← Real.exp_add, hsq w, Real.exp_add]
      ring
    rw [hint_eq]
    exact ((integrable_exp_neg_mul_sq ha).comp_sub_right m).const_mul _
  · filter_upwards [hae0] with x hx
    rw [perturbedGaussianKernel_of_ne_left hx, integral_congr_ae (hcongr hx)]
    exact hasPointwiseChapmanKolmogorov_realGaussianKernel s hs t ht x y

/-- The constant function `1` is a bounded harmonic weight for `perturbedGaussianKernel`. -/
theorem isHarmonicWeight_perturbedGaussianKernel_one :
    IsHarmonicWeight (volume : Measure ℝ) perturbedGaussianKernel (fun _ ↦ 1) := by
  refine ⟨measurable_const, ⟨1, 1, zero_lt_one, le_rfl, fun _ ↦ ⟨le_rfl, le_rfl⟩⟩,
    fun t ht x ↦ ?_⟩
  have hae0 : ∀ᵐ y ∂(volume : Measure ℝ), y ≠ 0 := by
    rw [ae_iff]; simp
  have hcongr : (fun y : ℝ ↦ perturbedGaussianKernel t x y * 1) =ᵐ[volume]
      fun y : ℝ ↦ realGaussianKernel t x y := by
    filter_upwards [hae0] with y hy
    simp [hy]
  rw [integral_congr_ae hcongr, integral_realGaussianKernel ht x]

/-- Sharpness counterexample: `perturbedGaussianKernel` satisfies symmetry, joint measurability,
`(UG)`, `(LG)`, a.e. `HasChapmanKolmogorov`, and `IsHarmonicWeight _ _ (fun _ ↦ 1)`, yet violates
the pointwise-everywhere `conlip` estimate at `(x, y) = (0, 0)`. -/
theorem not_pointwise_holder_perturbedGaussianKernel :
    ¬ ∃ γ c C : ℝ, 0 < γ ∧ 0 < c ∧ 0 < C ∧
      ∀ t : ℝ, 0 < t → ∀ x y z : ℝ, dist y z ≤ Real.sqrt t →
        |perturbedGaussianKernel t x y / (1 : ℝ) - perturbedGaussianKernel t x z / (1 : ℝ)| ≤
          C * ((volume : Measure ℝ) (ball x (Real.sqrt t))).toReal⁻¹ *
            (dist y z / Real.sqrt t) ^ γ * Real.exp (-(dist x y) ^ 2 / (c * t)) := by
  rintro ⟨γ, c, C, hγ, _, _, hbound⟩
  have hval : 0 < realGaussianKernel 1 0 0 := by
    rw [realGaussianKernel_def]; positivity
  have hten_rhs : Tendsto (fun z : ℝ ↦ C * (1 / 2) * (z ^ γ)) (𝓝[>] 0) (𝓝 0) := by
    have h0 : (0 : ℝ) ^ γ = 0 := Real.zero_rpow hγ.ne'
    have h1 : Tendsto (fun z : ℝ ↦ z ^ γ) (𝓝[>] 0) (𝓝 0) :=
      ((Real.continuous_rpow_const hγ.le).continuousAt.tendsto.congr'
        (.of_forall fun z ↦ rfl)).mono_left (nhdsWithin_le_nhds) |>.trans_eq (by rw [h0])
    simpa [mul_zero] using h1.const_mul (C * (1 / 2))
  have hten_lhs : Tendsto (fun z : ℝ ↦ 3 * realGaussianKernel 1 0 0 - realGaussianKernel 1 0 z)
      (𝓝[>] 0) (𝓝 (2 * realGaussianKernel 1 0 0)) := by
    have hcont : Continuous (fun z : ℝ ↦ realGaussianKernel 1 0 z) := by
      have heq : (fun z : ℝ ↦ realGaussianKernel 1 0 z) =
          fun z : ℝ ↦ (Real.sqrt (4 * Real.pi * 1))⁻¹ * Real.exp (-(0 - z) ^ 2 / (4 * 1)) := by
        ext z; exact realGaussianKernel_def 1 0 z
      rw [heq]
      exact continuous_const.mul (Real.continuous_exp.comp
        ((((continuous_const.sub continuous_id).pow 2).neg).div_const _))
    have h1 : Tendsto (fun z : ℝ ↦ realGaussianKernel 1 0 z) (𝓝[>] 0)
        (𝓝 (realGaussianKernel 1 0 0)) :=
      hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hsub : Tendsto (fun z : ℝ ↦ 3 * realGaussianKernel 1 0 0 - realGaussianKernel 1 0 z)
        (𝓝[>] 0) (𝓝 (3 * realGaussianKernel 1 0 0 - realGaussianKernel 1 0 0)) :=
      tendsto_const_nhds.sub h1
    simpa [show 3 * realGaussianKernel 1 0 0 - realGaussianKernel 1 0 0 =
      2 * realGaussianKernel 1 0 0 by ring] using hsub
  have hev1 : ∀ᶠ z in 𝓝[>] (0 : ℝ), z ≤ 1 ∧ 0 < z := by
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one), self_mem_nhdsWithin]
      with z hz1 hz0
    exact ⟨le_of_lt hz1, hz0⟩
  have hev2 : ∀ᶠ z in 𝓝[>] (0 : ℝ), C * (1 / 2) * z ^ γ < realGaussianKernel 1 0 0 :=
    hten_rhs.eventually (gt_mem_nhds hval)
  have hev3 : ∀ᶠ z in 𝓝[>] (0 : ℝ),
      realGaussianKernel 1 0 0 < 3 * realGaussianKernel 1 0 0 - realGaussianKernel 1 0 z :=
    hten_lhs.eventually (lt_mem_nhds (by linarith))
  obtain ⟨z, ⟨hz1, hz0⟩, hzr, hzl⟩ := (hev1.and (hev2.and hev3)).exists
  have hb := hbound 1 zero_lt_one 0 0 z (by
    rw [Real.sqrt_one, Real.dist_eq, zero_sub, abs_neg, abs_of_pos hz0]; exact hz1)
  have hvol : ((volume : Measure ℝ) (ball (0 : ℝ) (Real.sqrt 1))).toReal⁻¹ = 1 / 2 := by
    rw [Real.volume_ball, Real.sqrt_one, mul_one, ENNReal.toReal_ofReal (by norm_num)]; norm_num
  have hdist : dist (0 : ℝ) z = z := by rw [Real.dist_eq, zero_sub, abs_neg, abs_of_pos hz0]
  rw [hvol, Real.sqrt_one, div_one, div_one, hdist, dist_self, show -(0 : ℝ) ^ 2 / (c * 1) = 0 by
    ring, Real.exp_zero, mul_one, perturbedGaussianKernel_zero,
    perturbedGaussianKernel_of_ne_right hz0.ne', div_one] at hb
  have hle : 3 * realGaussianKernel 1 0 0 - realGaussianKernel 1 0 z ≤
      |3 * realGaussianKernel 1 0 0 - realGaussianKernel 1 0 z| := le_abs_self _
  linarith

end RealWitnesses

end MeasureTheory
