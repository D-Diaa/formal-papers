/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.GeodesicFlow.LiouvilleMeasure
public import PaperLib.Geometry.Riemannian.GeodesicFlow.UnitTangent
public import PaperLib.Geometry.Riemannian.BoundedVariation.SphereJacobian
public import PaperLib.Geometry.Riemannian.BoundedVariation.TotalVariation

import PaperLib.Geometry.Riemannian.BoundedVariation.SmoothApprox
import PaperLib.Geometry.Riemannian.ConjugateIndex
import TauCeti.Geometry.Manifold.Riemannian.Distance
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Compact
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Basic
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Gradient
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Null

/-!
# Radial Mollifiers, Mollified Variation, and Geodesic Quotient Upper Bound

This module defines `RiemannianBV.IsRadialMollifier` for families of radial mollifiers
`(ρ_s)_{s ∈ (0, 1)}` on `(0, ∞)` in dimension `n`, establishes automatic compact `(0, ∞)` decay
together with blow-up at `0`, constructs the canonical truncated radial indicator mollifier
`RiemannianBV.indicatorRadialMollifier`, defines the mollified variation
`RiemannianBV.mollifiedVariation`, and proves the unconditional geodesic difference-quotient upper
bound `RiemannianBV.expQuotient_le_totalVariation` in `ℝ≥0∞`.

## Main declarations

* `RiemannianBV.IsRadialMollifier`, `RiemannianBV.isRadialMollifier_iff`: radial mollifier family
  on `(0, ∞)` normalized by `(roundSphereVolume (n - 1))⁻¹`.
* `RiemannianBV.IsRadialMollifier.tendsto_at_pos`,
  `RiemannianBV.IsRadialMollifier.tendsto_uniform_compact`: pointwise and uniform compact `(0, ∞)`
  decay derived from monotonicity and tail decay.
* `RiemannianBV.not_tendsto_zero_of_isRadialMollifier`: no antitone radial mollifier family on
  `[0, ∞)` can tend to `0` at `r = 0`.
* `RiemannianBV.indicatorRadialMollifier`,
  `RiemannianBV.isRadialMollifier_indicatorRadialMollifier`: canonical truncated indicator
  mollifier.
* `RiemannianBV.mollifiedVariation`, `RiemannianBV.mollifiedVariation_def`: mollified non-local
  variation `I_ρ(f)` in `ℝ≥0∞`.
* `RiemannianBV.expQuotient_le_totalVariation`: geodesic difference-quotient upper bound
  `Q_f(r) ≤ k_d * V[f]` in `ℝ≥0∞` for every `f ∈ L¹(M)` and `r > 0`.
-/

public section
noncomputable section
open Bundle ContinuousLinearMap Filter Function MeasureTheory Metric Module
  PaperLib.Geometry.Riemannian Set TauCeti TauCeti.Manifold Topology
open scoped ContDiff ENNReal InnerProductSpace Manifold NNReal Real Topology

namespace RiemannianBV

/-! ### Section 1: Radial Mollifiers, Compact Decay, and Indicator Example -/

section RadialMollifierDefs

/-- A family `ρ : ℝ → ℝ → ℝ` indexed by `s ∈ (0, 1)` is a **radial mollifier** in dimension `n`
if each `ρ s` is nonnegative and antitone on `(0, ∞)` with `(n - 1)`-weighted integral equal to
`(roundSphereVolume (n - 1))⁻¹` on `(0, ∞)` and vanishing tails on `(δ, ∞)` as `s → 0⁺` for
every `δ > 0`. -/
structure IsRadialMollifier (n : ℕ) (ρ : ℝ → ℝ → ℝ) : Prop where
  /-- Nonnegativity on `(0, ∞)` for every `s ∈ (0, 1)`. -/
  nonneg : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ r ∈ Ioi (0 : ℝ), 0 ≤ ρ s r
  /-- Monotonicity (non-increasing) on `(0, ∞)` for every `s ∈ (0, 1)`. -/
  antitone : ∀ s ∈ Ioo (0 : ℝ) 1, AntitoneOn (ρ s) (Ioi (0 : ℝ))
  /-- Weighted integrability of `r ↦ ρ s r * r ^ (n - 1)` on `(0, ∞)`. -/
  integrable : ∀ s ∈ Ioo (0 : ℝ) 1,
    IntegrableOn (fun r : ℝ ↦ ρ s r * r ^ (n - 1)) (Ioi (0 : ℝ))
  /-- Normalization `∫_{(0, ∞)} ρ s r * r ^ (n - 1) dr = (roundSphereVolume (n - 1))⁻¹`. -/
  integral_eq : ∀ s ∈ Ioo (0 : ℝ) 1,
    ∫ r in Ioi (0 : ℝ), ρ s r * r ^ (n - 1) = (roundSphereVolume (n - 1))⁻¹
  /-- Vanishing tail mass on `(δ, ∞)` as `s → 0⁺` for every `δ > 0`. -/
  tail_tendsto : ∀ δ > (0 : ℝ),
    Tendsto (fun s : ℝ ↦ ∫ r in Ioi δ, ρ s r * r ^ (n - 1)) (𝓝[>] 0) (𝓝 0)

/-- Characterization equivalence for `RiemannianBV.IsRadialMollifier`. -/
theorem isRadialMollifier_iff {n : ℕ} {ρ : ℝ → ℝ → ℝ} :
    IsRadialMollifier n ρ ↔
      (∀ s ∈ Ioo (0 : ℝ) 1, ∀ r ∈ Ioi (0 : ℝ), 0 ≤ ρ s r) ∧
      (∀ s ∈ Ioo (0 : ℝ) 1, AntitoneOn (ρ s) (Ioi (0 : ℝ))) ∧
      (∀ s ∈ Ioo (0 : ℝ) 1,
        IntegrableOn (fun r : ℝ ↦ ρ s r * r ^ (n - 1)) (Ioi (0 : ℝ))) ∧
      (∀ s ∈ Ioo (0 : ℝ) 1,
        ∫ r in Ioi (0 : ℝ), ρ s r * r ^ (n - 1) = (roundSphereVolume (n - 1))⁻¹) ∧
      (∀ δ > (0 : ℝ),
        Tendsto (fun s : ℝ ↦ ∫ r in Ioi δ, ρ s r * r ^ (n - 1)) (𝓝[>] 0) (𝓝 0)) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5⟩, fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨h1, h2, h3, h4, h5⟩⟩

/-- Pointwise decay `ρ s a → 0` as `s → 0⁺` for every `a > 0`, derived automatically from
monotonicity and tail decay when `1 ≤ n`. -/
theorem IsRadialMollifier.tendsto_at_pos {n : ℕ} (hn : 1 ≤ n) {ρ : ℝ → ℝ → ℝ}
    (hρ : IsRadialMollifier n ρ) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun s : ℝ ↦ ρ s a) (𝓝[>] 0) (𝓝 0) := by
  let c : ℝ := ∫ r in Ioo (a / 2) a, r ^ (n - 1)
  have hc_pos : 0 < c := by
    have h_eq : c = ∫ r in (a / 2)..a, r ^ (n - 1) :=
      (setIntegral_congr_set Ioo_ae_eq_Ioc).trans
        (intervalIntegral.integral_of_le (by linarith)).symm
    rw [h_eq, intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun r : ℝ ↦ r ^ n / (n : ℝ))
        (fun r _ ↦ by
          have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          convert (hasDerivAt_pow n r).div_const (n : ℝ) using 1; field_simp [hn0])
        ((continuous_pow (n - 1)).intervalIntegrable _ _)]
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    rw [← sub_div]
    exact div_pos (sub_pos.mpr (pow_lt_pow_left₀ (by linarith : a / 2 < a) (by positivity)
      (by omega))) hn_pos
  have hle : ∀ᶠ s in 𝓝[>] (0 : ℝ),
      0 ≤ ρ s a ∧ ρ s a ≤ c⁻¹ * ∫ r in Ioi (a / 2), ρ s r * r ^ (n - 1) := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with s hs
    refine ⟨hρ.nonneg s hs a ha, ?_⟩
    have hmono : ∫ r in Ioo (a / 2) a, ρ s a * r ^ (n - 1) ≤
        ∫ r in Ioo (a / 2) a, ρ s r * r ^ (n - 1) := by
      refine setIntegral_mono_on
        ((continuous_const.mul (continuous_pow (n - 1))).continuousOn.integrableOn_Icc.mono_set
          Ioo_subset_Icc_self)
        ((hρ.integrable s hs).mono_set
          (Ioo_subset_Ioi_self.trans (Ioi_subset_Ioi (by linarith))))
        measurableSet_Ioo fun r hr ↦
          mul_le_mul_of_nonneg_right
            (hρ.antitone s hs (lt_trans (half_pos ha) hr.1) ha hr.2.le)
            (pow_nonneg (by linarith [hr.1]) _)
    have hsub : ∫ r in Ioo (a / 2) a, ρ s r * r ^ (n - 1) ≤
        ∫ r in Ioi (a / 2), ρ s r * r ^ (n - 1) :=
      setIntegral_mono_set ((hρ.integrable s hs).mono_set (Ioi_subset_Ioi (by linarith)))
        (ae_restrict_of_forall_mem measurableSet_Ioi fun r hr ↦
          mul_nonneg (hρ.nonneg s hs r (lt_trans (half_pos ha) hr))
            (pow_nonneg (lt_trans (half_pos ha) hr).le _))
        Ioo_subset_Ioi_self.eventuallySubset
    rw [integral_const_mul] at hmono
    calc ρ s a = c⁻¹ * (ρ s a * c) := by field_simp [hc_pos.ne']
      _ ≤ c⁻¹ * ∫ r in Ioi (a / 2), ρ s r * r ^ (n - 1) :=
          mul_le_mul_of_nonneg_left (hmono.trans hsub) (inv_nonneg.mpr hc_pos.le)
  have hlim : Tendsto (fun s : ℝ ↦ c⁻¹ * ∫ r in Ioi (a / 2), ρ s r * r ^ (n - 1))
      (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero] using (hρ.tail_tendsto (a / 2) (half_pos ha)).const_mul c⁻¹
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (hle.mono fun _ h ↦ h.1) (hle.mono fun _ h ↦ h.2)

/-- Uniform decay on compact subsets `K ⊆ (0, ∞)` as `s → 0⁺`. -/
theorem IsRadialMollifier.tendsto_uniform_compact {n : ℕ} (hn : 1 ≤ n) {ρ : ℝ → ℝ → ℝ}
    (hρ : IsRadialMollifier n ρ) {K : Set ℝ} (hK : IsCompact K) (hK_pos : K ⊆ Ioi (0 : ℝ)) :
    ∀ ε > (0 : ℝ), ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ r ∈ K, ρ s r < ε := by
  intro ε hε
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact Eventually.of_forall fun _ _ h ↦ h.elim
  obtain ⟨a, ha_mem, ha_min⟩ := hK.exists_isMinOn hne continuousOn_id
  have ha_pos : 0 < a := hK_pos ha_mem
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one,
    (hρ.tendsto_at_pos hn ha_pos).eventually (gt_mem_nhds hε)] with s hs hρa r hr
  exact ((hρ.antitone s hs) ha_pos (hK_pos hr) (ha_min hr)).trans_lt hρa

/-- No antitone radial mollifier family defined on `[0, ∞)` can converge to `0` at `r = 0`. -/
theorem not_tendsto_zero_of_isRadialMollifier {n : ℕ} (hn : 1 ≤ n) {ρ : ℝ → ℝ → ℝ}
    (hρ : IsRadialMollifier n ρ)
    (hzero : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ r ∈ Ioi (0 : ℝ), ρ s r ≤ ρ s 0) :
    ¬ Tendsto (fun s : ℝ ↦ ρ s 0) (𝓝[>] 0) (𝓝 0) := by
  intro hlim
  have hmass : Tendsto (fun s : ℝ ↦ ∫ r in Ioc (0 : ℝ) 1, ρ s r * r ^ (n - 1)) (𝓝[>] 0)
      (𝓝 (roundSphereVolume (n - 1))⁻¹) := by
    have hsub : ∀ᶠ s in 𝓝[>] (0 : ℝ),
        ∫ r in Ioc (0 : ℝ) 1, ρ s r * r ^ (n - 1) =
          (roundSphereVolume (n - 1))⁻¹ - ∫ r in Ioi (1 : ℝ), ρ s r * r ^ (n - 1) := by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with s hs
      have hint := hρ.integrable s hs
      have hadd := setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hint.mono_set Ioc_subset_Ioi_self) (hint.mono_set (Ioi_subset_Ioi zero_le_one))
      rw [Ioc_union_Ioi_eq_Ioi zero_le_one, hρ.integral_eq s hs] at hadd
      linarith
    simpa only [sub_zero] using
      (tendsto_const_nhds.sub (hρ.tail_tendsto 1 zero_lt_one)).congr' (hsub.mono fun _ h ↦ h.symm)
  have hle : ∀ᶠ s in 𝓝[>] (0 : ℝ),
      ∫ r in Ioc (0 : ℝ) 1, ρ s r * r ^ (n - 1) ≤ ρ s 0 / (n : ℝ) := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with s hs
    have h1 : ∫ r in Ioc (0 : ℝ) 1, ρ s r * r ^ (n - 1) ≤
        ∫ r in Ioc (0 : ℝ) 1, ρ s 0 * r ^ (n - 1) := by
      refine setIntegral_mono_on ((hρ.integrable s hs).mono_set Ioc_subset_Ioi_self)
        ((continuous_const.mul (continuous_pow (n - 1))).continuousOn.integrableOn_Icc.mono_set
          Ioc_subset_Icc_self)
        measurableSet_Ioc fun r hr ↦
          mul_le_mul_of_nonneg_right (hzero s hs r hr.1) (pow_nonneg hr.1.le _)
    have h2 : ∫ r in Ioc (0 : ℝ) 1, r ^ (n - 1) = (n : ℝ)⁻¹ := by
      rw [← intervalIntegral.integral_of_le zero_le_one,
        intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun r : ℝ ↦ r ^ n / (n : ℝ))
          (fun r _ ↦ by
            have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
            convert (hasDerivAt_pow n r).div_const (n : ℝ) using 1; field_simp [hn0])
          ((continuous_pow (n - 1)).intervalIntegrable _ _)]
      rw [one_pow, zero_pow (by omega), zero_div, sub_zero, one_div]
    rw [integral_const_mul, h2, ← div_eq_mul_inv] at h1
    exact h1
  exact le_of_tendsto_of_tendsto hmass
    (by simpa only [zero_div] using hlim.div_const (n : ℝ)) hle |>.not_gt
    (inv_pos.mpr (roundSphereVolume_pos (n - 1)))

/-- Canonical truncated radial indicator mollifier
`ρ_s(r) = 1_{(0, s]}(r) / (σ_{n - 1} s r^{n - 1})`. -/
def indicatorRadialMollifier (n : ℕ) (s r : ℝ) : ℝ :=
  Set.indicator (Ioc 0 s) (fun r ↦ (roundSphereVolume (n - 1) * s * r ^ (n - 1))⁻¹) r

/-- Unfolding of `RiemannianBV.indicatorRadialMollifier`. -/
theorem indicatorRadialMollifier_def (n : ℕ) (s r : ℝ) :
    indicatorRadialMollifier n s r =
      Set.indicator (Ioc 0 s) (fun r ↦ (roundSphereVolume (n - 1) * s * r ^ (n - 1))⁻¹) r := by
  rw [indicatorRadialMollifier]

/-- Vanishing of `RiemannianBV.indicatorRadialMollifier` at `r = 0`. -/
@[simp] theorem indicatorRadialMollifier_zero (n : ℕ) (s : ℝ) :
    indicatorRadialMollifier n s 0 = 0 := by
  simp [indicatorRadialMollifier_def]

/-- For every `n : ℕ`, `RiemannianBV.indicatorRadialMollifier n` satisfies
`RiemannianBV.IsRadialMollifier n`. -/
theorem isRadialMollifier_indicatorRadialMollifier (n : ℕ) :
    IsRadialMollifier n (indicatorRadialMollifier n) := by
  have hσ : 0 < roundSphereVolume (n - 1) := roundSphereVolume_pos (n - 1)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro s hs r hr
    rw [indicatorRadialMollifier_def]
    by_cases hmem : r ∈ Ioc 0 s
    · rw [indicator_of_mem hmem]
      exact inv_nonneg.mpr (mul_nonneg (mul_nonneg hσ.le hs.1.le) (pow_nonneg hr.le _))
    · rw [indicator_of_notMem hmem]
  · intro s hs r₁ hr₁ r₂ hr₂ hle
    rw [indicatorRadialMollifier_def, indicatorRadialMollifier_def]
    by_cases h₂ : r₂ ∈ Ioc 0 s
    · have h₁ : r₁ ∈ Ioc 0 s := ⟨hr₁, hle.trans h₂.2⟩
      rw [indicator_of_mem h₁, indicator_of_mem h₂]
      refine inv_anti₀ (mul_pos (mul_pos hσ hs.1) (pow_pos hr₁ _)) ?_
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr₁.le hle _) (mul_pos hσ hs.1).le
    · rw [indicator_of_notMem h₂]
      by_cases h₁ : r₁ ∈ Ioc 0 s
      · rw [indicator_of_mem h₁]
        exact inv_nonneg.mpr (mul_nonneg (mul_pos hσ hs.1).le (pow_nonneg hr₁.le _))
      · rw [indicator_of_notMem h₁]
  · intro s hs
    have heq : EqOn (fun r ↦ indicatorRadialMollifier n s r * r ^ (n - 1))
        ((Ioc 0 s).indicator (fun _ ↦ (roundSphereVolume (n - 1) * s)⁻¹)) (Ioi 0) := by
      intro r (hr : 0 < r)
      dsimp only
      rw [indicatorRadialMollifier_def]
      by_cases hm : r ∈ Ioc 0 s
      · rw [indicator_of_mem hm, indicator_of_mem hm, mul_inv, mul_inv, mul_assoc,
          inv_mul_cancel₀ (pow_pos hr _).ne', mul_one]
      · rw [indicator_of_notMem hm, indicator_of_notMem hm, zero_mul]
    have hint_full : Integrable ((Ioc (0 : ℝ) s).indicator
        (fun _ ↦ (roundSphereVolume (n - 1) * s)⁻¹)) :=
      (integrableOn_const (hs := measure_Ioc_lt_top.ne)).integrable_indicator measurableSet_Ioc
    exact hint_full.integrableOn.congr_fun heq.symm measurableSet_Ioi
  · intro s hs
    have heq : EqOn (fun r ↦ indicatorRadialMollifier n s r * r ^ (n - 1))
        ((Ioc 0 s).indicator (fun _ ↦ (roundSphereVolume (n - 1) * s)⁻¹)) (Ioi 0) := by
      intro r (hr : 0 < r)
      dsimp only
      rw [indicatorRadialMollifier_def]
      by_cases hm : r ∈ Ioc 0 s
      · rw [indicator_of_mem hm, indicator_of_mem hm, mul_inv, mul_inv, mul_assoc,
          inv_mul_cancel₀ (pow_pos hr _).ne', mul_one]
      · rw [indicator_of_notMem hm, indicator_of_notMem hm, zero_mul]
    rw [setIntegral_congr_fun measurableSet_Ioi heq,
      setIntegral_indicator measurableSet_Ioc, inter_eq_right.mpr Ioc_subset_Ioi_self,
      setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hs.1.le, sub_zero]
    field_simp [hs.1.ne', hσ.ne']
  · intro δ hδ
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hδ] with s hs
    symm
    refine setIntegral_eq_zero_of_forall_eq_zero fun r (hr : δ < r) ↦ ?_
    rw [indicatorRadialMollifier_def,
      indicator_of_notMem (fun hm : r ∈ Ioc 0 s ↦ (hm.2.trans_lt hs.2).not_gt hr), zero_mul]

/-- Any nonnegative antitone function on `(0, ∞)` extended by `0` outside `(0, ∞)` is
Borel-measurable on `ℝ`. -/
theorem measurable_indicator_Ioi_of_antitoneOn {g : ℝ → ℝ}
    (hg_nn : ∀ r ∈ Ioi (0 : ℝ), 0 ≤ g r) (hg_anti : AntitoneOn g (Ioi (0 : ℝ))) :
    Measurable ((Ioi (0 : ℝ)).indicator g) := by
  refine measurable_of_Iic fun c ↦ ?_
  rcases lt_or_ge c 0 with hc | hc
  · have h_empty : (Ioi (0 : ℝ)).indicator g ⁻¹' Iic c = ∅ := by
      ext r; simp only [mem_preimage, mem_Iic, mem_empty_iff_false, iff_false, not_le]
      by_cases hr : (0 : ℝ) < r
      · rw [indicator_of_mem (mem_Ioi.mpr hr)]; exact hc.trans_le (hg_nn r hr)
      · rw [indicator_of_notMem (fun h : r ∈ Ioi (0 : ℝ) ↦ hr h)]; exact hc
    rw [h_empty]; exact MeasurableSet.empty
  · have h_eq : (Ioi (0 : ℝ)).indicator g ⁻¹' Iic c =
        Iic (0 : ℝ) ∪ {r ∈ Ioi (0 : ℝ) | g r ≤ c} := by
      ext r; simp only [mem_preimage, mem_Iic, mem_union, mem_Ioi]
      by_cases hr : (0 : ℝ) < r
      · simp [hr, hr.not_ge]
      · simp [hr, not_lt.mp hr, hc]
    have h_ord : ({r ∈ Ioi (0 : ℝ) | g r ≤ c}).OrdConnected :=
      ⟨fun r₁ hr₁ r₂ hr₂ r₃ hr₃ ↦
        ⟨hr₁.1.trans_le hr₃.1, (hg_anti hr₁.1 (hr₁.1.trans_le hr₃.1) hr₃.1).trans hr₁.2⟩⟩
    rw [h_eq]; exact measurableSet_Iic.union h_ord.measurableSet

end RadialMollifierDefs

/-! ### Section 2: Mollified Non-Local Variation and Difference-Quotient Upper Bound -/

section MollifiedVariationDef

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [SecondCountableTopology M]
  [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

local instance instRiemBVMollifierContinuousBundle :
    IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)

/-- The **mollified non-local variation** `I_ρ(f)` of `f : M → ℝ` against a radial kernel
`ρ : ℝ → ℝ`:
`∫⁻ x, ∫⁻ y, ENNReal.ofReal (|f x - f y| / d(x, y) * ρ (d(x, y))) dV(y) dV(x)` in `ℝ≥0∞`, where
`d(x, y) = (Manifold.riemannianEDist I x y).toReal`. -/
def mollifiedVariation (ρ : ℝ → ℝ) (f : M → ℝ) : ℝ≥0∞ :=
  ∫⁻ x : M, ∫⁻ y : M,
    ENNReal.ofReal (|f x - f y| / (Manifold.riemannianEDist I x y).toReal *
      ρ (Manifold.riemannianEDist I x y).toReal)
    ∂riemannianVolume I M ∂riemannianVolume I M

variable {I M}

/-- Unfolding of `RiemannianBV.mollifiedVariation`. -/
theorem mollifiedVariation_def (ρ : ℝ → ℝ) (f : M → ℝ) :
    mollifiedVariation I M ρ f =
      ∫⁻ x : M, ∫⁻ y : M,
        ENNReal.ofReal (|f x - f y| / (Manifold.riemannianEDist I x y).toReal *
          ρ (Manifold.riemannianEDist I x y).toReal)
        ∂riemannianVolume I M ∂riemannianVolume I M := by
  rw [mollifiedVariation]

/-- Mollified non-local variation of the zero function is zero. -/
@[simp] theorem mollifiedVariation_zero (ρ : ℝ → ℝ) :
    mollifiedVariation I M ρ 0 = 0 := by
  simp [mollifiedVariation_def]

/-- Mollified non-local variation of a constant function is zero. -/
@[simp] theorem mollifiedVariation_const (ρ : ℝ → ℝ) (c : ℝ) :
    mollifiedVariation I M ρ (fun _ ↦ c) = 0 := by
  simp [mollifiedVariation_def]

/-- Negation invariance of `RiemannianBV.mollifiedVariation`. -/
@[simp] theorem mollifiedVariation_neg (ρ : ℝ → ℝ) (f : M → ℝ) :
    mollifiedVariation I M ρ (-f) = mollifiedVariation I M ρ f := by
  simp only [mollifiedVariation_def, Pi.neg_apply, neg_sub_neg, abs_sub_comm]

end MollifiedVariationDef

section ExpQuotientUpperBound

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [SecondCountableTopology M]
  [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

local instance instRiemBVMollifierCont2 :
    IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)

omit [I.Boundaryless] [T2Space M] [CompactSpace M] in
/-- A.e.-equal functions have equal `mollifiedVariation`. -/
theorem mollifiedVariation_congr_ae {f g : M → ℝ}
    (hfg : f =ᵐ[riemannianVolume I M] g) (ρ : ℝ → ℝ) :
    mollifiedVariation I M ρ f = mollifiedVariation I M ρ g := by
  rw [mollifiedVariation_def, mollifiedVariation_def]
  exact lintegral_congr_ae (hfg.mono fun x hx ↦
    lintegral_congr_ae (hfg.mono fun y hy ↦ by dsimp only; rw [hx, hy]))

omit [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M] in
private lemma hasDerivAt_comp_completeGeodesicFlow_proj
    {h : M → ℝ} (hh : ContMDiff I 𝓘(ℝ) 1 h) (z : TangentBundle I M) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ h (completeGeodesicFlow I M s z).proj)
      (mvfderiv I h (completeGeodesicFlow I M t z).proj (completeGeodesicFlow I M t z).2) t := by
  let γ : ℝ → M := maximalGeodesic I M z.proj z.2
  have hγ_geo : IsGeodesicCurveOn I γ univ :=
    (isGeodesicCurveOnFrom_maximalGeodesic_univ_of_compactSpace
      (I := I) z.proj z.2).isGeodesicCurveOn
  have hγ_md : MDifferentiableAt 𝓘(ℝ, ℝ) I γ t :=
    (hγ_geo.contMDiffOn.contMDiffAt (mem_univ t |> IsOpen.mem_nhds isOpen_univ)).mdifferentiableAt
      two_ne_zero
  have hvel : HasMFDerivAt 𝓘(ℝ, ℝ) I γ t ((1 : ℝ →L[ℝ] ℝ).smulRight (curveVelocity I γ t)) :=
    hasMFDerivAt_curveVelocity hγ_md
  have hcomp := hasDerivAt_comp_curve ((hh (γ t)).mdifferentiableAt one_ne_zero) hvel
  have hpt : (fun w : TangentBundle I M ↦ mvfderiv I h w.proj w.2)
      (TotalSpace.mk' E (γ t) (curveVelocity I γ t)) =
      (fun w : TangentBundle I M ↦ mvfderiv I h w.proj w.2)
        (completeGeodesicFlow I M t z) := by
    congr 1
    exact (completeGeodesicFlow_eq_mk_curveVelocity (by
      rw [geodesicInterval_eq_preimage_expDomain, expDomain_eq_univ_of_compactSpace, preimage_univ]
      exact mem_univ t)).symm
  dsimp only at hpt
  rw [hpt] at hcomp
  have hfun : (h ∘ γ) = fun s : ℝ ↦ h (completeGeodesicFlow I M s z).proj :=
    funext fun s ↦ by dsimp only [Function.comp_apply, γ]; rw [completeGeodesicFlow_proj]
  rwa [hfun] at hcomp

section ExpQuotientExplicitIM
variable (I M)

omit [I.Boundaryless] [T2Space M] [CompactSpace M] in
/-- Pullback of an integrable function on `M` along `UnitTangentBundle.proj` is
Liouville-integrable. -/
theorem integrable_comp_proj_unitTangent
    [MeasurableSpace (TangentBundle I M)] [BorelSpace (TangentBundle I M)]
    (hd : 1 ≤ Module.finrank ℝ E) {f : M → ℝ} (hf : Integrable f (riemannianVolume I M)) :
    Integrable (fun θ : UnitTangentBundle I M ↦ f θ.1.proj) (unitTangentLiouvilleMeasure I M) := by
  let _ : BorelSpace (UnitTangentBundle I M) :=
    Subtype.borelSpace (fun z : TangentBundle I M ↦ z ∈ unitTangentSet I M)
  let μ_SM := unitTangentLiouvilleMeasure I M
  let g := hf.aestronglyMeasurable.mk f
  have hfg := hf.aestronglyMeasurable.ae_eq_mk
  have hg_meas := hf.aestronglyMeasurable.measurable_mk
  obtain ⟨N, hN_sub, hN_meas, hN_zero⟩ := exists_measurable_superset_of_null hfg
  let πp : UnitTangentBundle I M → M := fun θ ↦ θ.1.proj
  have hπ_meas : Measurable πp :=
    ((FiberBundle.continuous_proj E (TangentSpace I)).comp continuous_subtype_val).measurable
  have hae_N : ∀ᵐ x ∂riemannianVolume I M, x ∉ N :=
    ae_iff.mpr (by simpa only [not_not, Set.ofPred_mem_eq] using hN_zero)
  have hpre_zero : μ_SM (πp ⁻¹' N) = 0 := by
    refine unitTangentLiouvilleMeasure_apply_eq_zero (hN_meas.preimage hπ_meas) ?_
    filter_upwards [hae_N] with x hx
    let _ : MeasurableSpace (TangentSpace I x) := borel (TangentSpace I x)
    have _ : BorelSpace (TangentSpace I x) := ⟨rfl⟩
    exact ae_of_all _ fun w hw ↦ hx hw
  have hae_pre : ∀ᵐ θ ∂μ_SM, θ ∉ πp ⁻¹' N := by
    dsimp only [μ_SM]
    exact ae_iff.mpr (by simpa only [not_not, Set.ofPred_mem_eq] using hpre_zero)
  have hae_SM : (fun θ : UnitTangentBundle I M ↦ f θ.1.proj) =ᵐ[μ_SM] fun θ ↦ g θ.1.proj :=
    hae_pre.mono fun θ hθ ↦ not_not.mp fun hne ↦ hθ (hN_sub hne)
  refine ⟨(hg_meas.comp hπ_meas).aestronglyMeasurable.congr hae_SM.symm, ?_⟩
  have hfin_g : ∫⁻ θ : UnitTangentBundle I M, ‖g θ.1.proj‖ₑ ∂μ_SM < ⊤ := by
    change ∫⁻ θ : UnitTangentBundle I M, ((fun x ↦ ‖g x‖ₑ) ∘ πp) θ
      ∂unitTangentLiouvilleMeasure I M < ⊤
    rw [lintegral_unitTangentLiouvilleMeasure (hg_meas.eNorm.comp hπ_meas)]
    have hfib : ∀ x : M,
        (let _ : MeasurableSpace (TangentSpace I x) := borel (TangentSpace I x)
         have _ : BorelSpace (TangentSpace I x) := ⟨rfl⟩
         ∫⁻ w : sphere (0 : TangentSpace I x) 1,
           ((fun y ↦ ‖g y‖ₑ) ∘ πp)
             ⟨⟨x, w.1⟩, (mem_unitTangentSet_iff I M).mpr (mem_sphere_zero_iff_norm.mp w.2)⟩
           ∂Measure.toSphere (volume : Measure (TangentSpace I x))) =
        ENNReal.ofReal (roundSphereVolume (Module.finrank ℝ E - 1)) * ‖g x‖ₑ := fun x ↦ by
      let _ : MeasurableSpace (TangentSpace I x) := borel (TangentSpace I x)
      have _ : BorelSpace (TangentSpace I x) := ⟨rfl⟩
      dsimp only [Function.comp_apply, πp]
      rw [lintegral_const, toSphere_volume_apply_univ, TauCeti.finrank_tangentSpace (I := I) x,
        roundSphereVolume_eq_two_mul_pi_rpow_div_Gamma (Module.finrank ℝ E - 1),
        show ((Module.finrank ℝ E - 1 : ℕ) : ℝ) + 1 = (Module.finrank ℝ E : ℝ) by
          exact_mod_cast Nat.sub_add_cancel hd, mul_comm]
    rw [lintegral_congr hfib, lintegral_const_mul _ hg_meas.eNorm]
    refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
    have h_en : ∫⁻ x, ‖g x‖ₑ ∂riemannianVolume I M = ∫⁻ x, ‖f x‖ₑ ∂riemannianVolume I M :=
      lintegral_congr_ae (hfg.symm.mono fun x hx ↦ by dsimp only [g]; rw [hx])
    rw [h_en]
    exact hf.2
  change ∫⁻ θ : UnitTangentBundle I M, ‖f θ.1.proj‖ₑ ∂μ_SM < ⊤
  have h_eq : ∫⁻ θ : UnitTangentBundle I M, ‖f θ.1.proj‖ₑ ∂μ_SM =
      ∫⁻ θ : UnitTangentBundle I M, ‖g θ.1.proj‖ₑ ∂μ_SM :=
    lintegral_congr_ae (hae_SM.mono fun θ hθ ↦ by dsimp only at hθ ⊢; rw [hθ])
  rwa [h_eq]

/-- Integrability of `θ ↦ |f(π(Φ_r θ)) - f(π(θ))|` against the Liouville measure. -/
theorem integrable_diff_unitGeodesicFlow
    [MeasurableSpace (TangentBundle I M)] [BorelSpace (TangentBundle I M)]
    (hd : 1 ≤ Module.finrank ℝ E) {f : M → ℝ} (hf : Integrable f (riemannianVolume I M))
    (r : ℝ) :
    Integrable (fun θ : UnitTangentBundle I M ↦ |f (unitGeodesicFlow I M r θ).1.proj - f θ.1.proj|)
      (unitTangentLiouvilleMeasure I M) := by
  let _ : BorelSpace (UnitTangentBundle I M) :=
    Subtype.borelSpace (fun z : TangentBundle I M ↦ z ∈ unitTangentSet I M)
  have hcomp : ∀ p : M, IsGeodesicallyCompleteAt I M p := isGeodesicallyCompleteAt_of_compactSpace
  have hf_proj := integrable_comp_proj_unitTangent I M hd hf
  have hme : MeasurableEmbedding (unitGeodesicFlow I M r) := by
    have he : unitGeodesicFlow I M r = ⇑((unitTangentGeodesicFlow I M hcomp).toHomeomorph r) :=
      funext fun θ ↦ (unitTangentGeodesicFlow_apply hcomp r θ).symm
    rw [he]
    exact ((unitTangentGeodesicFlow I M hcomp).toHomeomorph r).measurableEmbedding
  have hf_r : Integrable (fun θ : UnitTangentBundle I M ↦ f (unitGeodesicFlow I M r θ).1.proj)
      (unitTangentLiouvilleMeasure I M) :=
    ((measurePreserving_unitGeodesicFlow hd hcomp r).integrable_comp_emb hme
      (g := fun θ : UnitTangentBundle I M ↦ f θ.1.proj)).mpr hf_proj
  simpa only [Real.norm_eq_abs, Pi.sub_apply] using (hf_r.sub hf_proj).norm

/-- Equality between the exponential-map fiber form and the Liouville flow form of the geodesic
difference quotient. -/
theorem expQuotient_eq_unitGeodesicFlow
    [MeasurableSpace (TangentBundle I M)] [BorelSpace (TangentBundle I M)]
    (hd : 2 ≤ Module.finrank ℝ E) {f : M → ℝ} (hf : Integrable f (riemannianVolume I M))
    (r : ℝ) :
    r⁻¹ * ∫ x : M, (roundSphereVolume (Module.finrank ℝ E - 1))⁻¹ *
        (let _ : MeasurableSpace (TangentSpace I x) := borel (TangentSpace I x)
         have _ : BorelSpace (TangentSpace I x) := ⟨rfl⟩
         ∫ w : sphere (0 : TangentSpace I x) 1, |f (riemannianExp I M x (r • w.1)) - f x|
           ∂Measure.toSphere (volume : Measure (TangentSpace I x)))
        ∂riemannianVolume I M =
      (roundSphereVolume (Module.finrank ℝ E - 1))⁻¹ * r⁻¹ *
        ∫ θ : UnitTangentBundle I M, |f (unitGeodesicFlow I M r θ).1.proj - f θ.1.proj|
          ∂unitTangentLiouvilleMeasure I M := by
  let _ : BorelSpace (UnitTangentBundle I M) :=
    Subtype.borelSpace (fun z : TangentBundle I M ↦ z ∈ unitTangentSet I M)
  have h_int := integrable_diff_unitGeodesicFlow I M (by omega) hf r
  symm
  rw [integral_unitTangentLiouvilleMeasure h_int, mul_assoc, mul_left_comm, ← integral_const_mul]
  refine congrArg (r⁻¹ * ·) (integral_congr_ae (.of_forall fun x ↦ ?_))
  let _ : MeasurableSpace (TangentSpace I x) := borel (TangentSpace I x)
  have _ : BorelSpace (TangentSpace I x) := ⟨rfl⟩
  refine congrArg ((roundSphereVolume (Module.finrank ℝ E - 1))⁻¹ * ·)
    (integral_congr_ae (.of_forall fun w ↦ ?_))
  dsimp only
  rw [unitGeodesicFlow_val, completeGeodesicFlow_proj, riemannianExp_smul]

end ExpQuotientExplicitIM

private lemma expQuotient_le_of_contMDiff
    [MeasurableSpace (TangentBundle I M)] [BorelSpace (TangentBundle I M)]
    (hd : 2 ≤ Module.finrank ℝ E) {φ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ) ∞ φ)
    {r : ℝ} (hr : 0 < r) :
    (roundSphereVolume (Module.finrank ℝ E - 1))⁻¹ * r⁻¹ *
        ∫ θ : UnitTangentBundle I M, |φ (unitGeodesicFlow I M r θ).1.proj - φ θ.1.proj|
          ∂unitTangentLiouvilleMeasure I M ≤
      sphereVolumeRatio (Module.finrank ℝ E) *
        ∫ x : M, ‖mgradient I φ x‖ ∂riemannianVolume I M := by
  let _ : CompactSpace (UnitTangentBundle I M) := compactSpace_unitTangentBundle I M
  let _ : BorelSpace (UnitTangentBundle I M) :=
    Subtype.borelSpace (fun z : TangentBundle I M ↦ z ∈ unitTangentSet I M)
  let _ : IsFiniteMeasure (riemannianVolume I M) := ⟨isCompact_univ.measure_lt_top⟩
  let _ : IsFiniteMeasure (unitTangentLiouvilleMeasure I M) := inferInstance
  have hcomp : ∀ p : M, IsGeodesicallyCompleteAt I M p := isGeodesicallyCompleteAt_of_compactSpace
  let μ_SM := unitTangentLiouvilleMeasure I M
  let Ψ : ℝ → UnitTangentBundle I M → ℝ := fun s θ ↦
    ⟪mgradient I φ (unitGeodesicFlow I M s θ).1.proj, (unitGeodesicFlow I M s θ).1.2⟫_ℝ
  have hgrad_cont : Continuous (fun z : TangentBundle I M ↦ ⟪mgradient I φ z.proj, z.2⟫_ℝ) := by
    have _ : IsManifold I ((0 : ℕ∞ω) + 1) M := IsManifold.of_le (n := ∞) (by simp)
    have _ : IsContMDiffRiemannianBundle I 0 E (fun x : M ↦ TangentSpace I x) :=
      IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
    have hgr := (contMDiff_mgradient (I := I) (n := (0 : ℕ∞ω))
      (hφ.of_le (by simp))).continuous
    exact Continuous.inner_bundle (E := fun x : M ↦ TangentSpace I x) (b := TotalSpace.proj)
      (hgr.comp (FiberBundle.continuous_proj E (TangentSpace I))) continuous_id
  have hΨ_cont : Continuous (fun p : ℝ × UnitTangentBundle I M ↦ |Ψ p.1 p.2|) :=
    (hgrad_cont.comp ((continuous_subtype_val.comp (continuous_unitGeodesicFlow hcomp)))).abs
  have hftc : ∀ θ : UnitTangentBundle I M,
      |φ (unitGeodesicFlow I M r θ).1.proj - φ θ.1.proj| ≤
        ∫ s in (0 : ℝ)..r, |Ψ s θ| := fun θ ↦ by
    have hderiv : ∀ s ∈ uIcc (0 : ℝ) r,
        HasDerivAt (fun t : ℝ ↦ φ (unitGeodesicFlow I M t θ).1.proj) (Ψ s θ) s := fun s _ ↦ by
      have hd_raw := hasDerivAt_comp_completeGeodesicFlow_proj (hφ.of_le (by simp)) θ.1 s
      have heq_fn : (fun t : ℝ ↦ φ (completeGeodesicFlow I M t θ.1).proj) =
          fun t : ℝ ↦ φ (unitGeodesicFlow I M t θ).1.proj :=
        funext fun t ↦ by rw [unitGeodesicFlow_val]
      rw [heq_fn] at hd_raw
      refine hd_raw.congr_deriv ?_
      dsimp only [Ψ]
      rw [← unitGeodesicFlow_val, inner_mgradient]
    have hint_s : IntervalIntegrable (fun s : ℝ ↦ Ψ s θ) volume 0 r :=
      ((hgrad_cont.comp (continuous_subtype_val.comp ((continuous_unitGeodesicFlow hcomp).comp
        (continuous_id.prodMk continuous_const))))).intervalIntegrable 0 r
    have hsub := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_s
    rw [unitGeodesicFlow_zero] at hsub
    rw [← hsub]
    simpa only [Real.norm_eq_abs] using
      intervalIntegral.norm_integral_le_integral_norm (f := fun s ↦ Ψ s θ) hr.le
  have h_int_SM : Integrable
      (fun θ : UnitTangentBundle I M ↦ |φ (unitGeodesicFlow I M r θ).1.proj - φ θ.1.proj|)
      μ_SM :=
    integrable_diff_unitGeodesicFlow I M (by omega)
      (hφ.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) r
  have h_int_prod : Integrable (fun p : ℝ × UnitTangentBundle I M ↦ |Ψ p.1 p.2|)
      ((volume.restrict (Ioc 0 r)).prod μ_SM) := by
    have h_on : IntegrableOn (fun p : ℝ × UnitTangentBundle I M ↦ |Ψ p.1 p.2|)
        (Icc 0 r ×ˢ univ) (volume.prod μ_SM) :=
      hΨ_cont.continuousOn.integrableOn_compact ((isCompact_Icc (a := (0 : ℝ)) (b := r)).prod
        isCompact_univ)
    rw [IntegrableOn, ← Measure.prod_restrict, Measure.restrict_univ] at h_on
    exact h_on.mono_measure (Measure.prod_mono (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)
      le_rfl)
  have h_outer : Integrable
      (fun θ : UnitTangentBundle I M ↦ ∫ s in (0 : ℝ)..r, |Ψ s θ|) μ_SM := by
    refine h_int_prod.integral_prod_right.congr (.of_forall fun θ ↦ ?_)
    dsimp only; rw [intervalIntegral.integral_of_le hr.le]
  have hle_swap :
      ∫ θ : UnitTangentBundle I M, |φ (unitGeodesicFlow I M r θ).1.proj - φ θ.1.proj| ∂μ_SM ≤
        ∫ s in Ioc 0 r, ∫ θ : UnitTangentBundle I M, |Ψ s θ| ∂μ_SM := by
    refine (integral_mono h_int_SM h_outer hftc).trans_eq ?_
    have hcongr : ∫ θ : UnitTangentBundle I M, (∫ s in (0 : ℝ)..r, |Ψ s θ|) ∂μ_SM =
        ∫ θ : UnitTangentBundle I M, (∫ s in Ioc 0 r, |Ψ s θ|) ∂μ_SM :=
      integral_congr_ae (.of_forall fun θ ↦ intervalIntegral.integral_of_le hr.le)
    rw [hcongr]
    exact (MeasureTheory.integral_integral_swap h_int_prod).symm
  have hslice : ∀ s : ℝ, ∫ θ : UnitTangentBundle I M, |Ψ s θ| ∂μ_SM =
      roundSphereVolume (Module.finrank ℝ E - 1) * sphereVolumeRatio (Module.finrank ℝ E) *
        ∫ x : M, ‖mgradient I φ x‖ ∂riemannianVolume I M := fun s ↦ by
    have hinv : ∫ θ : UnitTangentBundle I M, |Ψ s θ| ∂μ_SM =
        ∫ θ : UnitTangentBundle I M, |⟪mgradient I φ θ.1.proj, θ.1.2⟫_ℝ| ∂μ_SM :=
      integral_unitTangentLiouvilleMeasure_comp_unitGeodesicFlow (by omega) hcomp s
        (fun θ ↦ |⟪mgradient I φ θ.1.proj, θ.1.2⟫_ℝ|)
    have h_int_fib : Integrable (fun θ : UnitTangentBundle I M ↦
        |⟪mgradient I φ θ.1.proj, θ.1.2⟫_ℝ|) μ_SM :=
      (hgrad_cont.abs.comp continuous_subtype_val).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [hinv, integral_unitTangentLiouvilleMeasure h_int_fib, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    let _ : MeasurableSpace (TangentSpace I x) := borel (TangentSpace I x)
    have _ : BorelSpace (TangentSpace I x) := ⟨rfl⟩
    have hsph := integral_sphere_abs_inner_eq_mul_norm
      (by rwa [TauCeti.finrank_tangentSpace (I := I) x]) (mgradient I φ x)
    rw [TauCeti.finrank_tangentSpace (I := I) x] at hsph
    calc ∫ w : sphere (0 : TangentSpace I x) 1, |⟪mgradient I φ x, w.1⟫_ℝ|
          ∂Measure.toSphere (volume : Measure (TangentSpace I x))
        = roundSphereVolume (Module.finrank ℝ E - 1) *
            ((roundSphereVolume (Module.finrank ℝ E - 1))⁻¹ *
              ∫ w : sphere (0 : TangentSpace I x) 1, |⟪mgradient I φ x, w.1⟫_ℝ|
                ∂Measure.toSphere (volume : Measure (TangentSpace I x))) := by
            rw [mul_inv_cancel_left₀ (roundSphereVolume_pos _).ne']
      _ = roundSphereVolume (Module.finrank ℝ E - 1) *
            (sphereVolumeRatio (Module.finrank ℝ E) * ‖mgradient I φ x‖) := by rw [hsph]
      _ = (roundSphereVolume (Module.finrank ℝ E - 1) *
            sphereVolumeRatio (Module.finrank ℝ E)) * ‖mgradient I φ x‖ := by ring
  have hconst_int : ∫ s in Ioc 0 r, ∫ θ : UnitTangentBundle I M, |Ψ s θ| ∂μ_SM =
      r * (roundSphereVolume (Module.finrank ℝ E - 1) * sphereVolumeRatio (Module.finrank ℝ E) *
        ∫ x : M, ‖mgradient I φ x‖ ∂riemannianVolume I M) := by
    simp_rw [hslice]
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hr.le, sub_zero]
  have hσ_pos : 0 < roundSphereVolume (Module.finrank ℝ E - 1) := roundSphereVolume_pos _
  have hmul_le := mul_le_mul_of_nonneg_left (hle_swap.trans_eq hconst_int)
    (mul_nonneg (inv_nonneg.mpr hσ_pos.le) (inv_nonneg.mpr hr.le))
  refine hmul_le.trans_eq ?_
  field_simp [hσ_pos.ne', hr.ne']

/-- **Geodesic difference-quotient upper bound**: for any `f ∈ L¹(M)` on a compact boundaryless
smooth Hausdorff Riemannian manifold of dimension `d ≥ 2` and any `r > 0`,
`ENNReal.ofReal (Q_f(r)) ≤ ENNReal.ofReal (sphereVolumeRatio d) * totalVariation I M f` in
`ℝ≥0∞`. -/
theorem expQuotient_le_totalVariation
    (hd : 2 ≤ Module.finrank ℝ E) {f : M → ℝ} (hf : Integrable f (riemannianVolume I M))
    {r : ℝ} (hr : 0 < r) :
    ENNReal.ofReal (r⁻¹ * ∫ x : M, (roundSphereVolume (Module.finrank ℝ E - 1))⁻¹ *
      (let _ : MeasurableSpace (TangentSpace I x) := borel (TangentSpace I x)
       have _ : BorelSpace (TangentSpace I x) := ⟨rfl⟩
       ∫ w : sphere (0 : TangentSpace I x) 1,
         |f (riemannianExp I M x (r • w.1)) - f x|
         ∂Measure.toSphere (volume : Measure (TangentSpace I x)))
      ∂riemannianVolume I M) ≤
      ENNReal.ofReal (sphereVolumeRatio (Module.finrank ℝ E)) * totalVariation I M f := by
  rcases eq_top_or_lt_top (totalVariation I M f) with htop | hlt
  · rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (sphereVolumeRatio_pos hd)).ne']
    exact le_top
  let _ : MeasurableSpace (TangentBundle I M) := borel (TangentBundle I M)
  have _ : BorelSpace (TangentBundle I M) := ⟨rfl⟩
  let _ : BorelSpace (UnitTangentBundle I M) :=
    Subtype.borelSpace (fun z : TangentBundle I M ↦ z ∈ unitTangentSet I M)
  let _ : CompactSpace (UnitTangentBundle I M) := compactSpace_unitTangentBundle I M
  let _ : IsFiniteMeasure (riemannianVolume I M) := ⟨isCompact_univ.measure_lt_top⟩
  let _ : IsFiniteMeasure (unitTangentLiouvilleMeasure I M) := inferInstance
  have hcomp : ∀ p : M, IsGeodesicallyCompleteAt I M p := isGeodesicallyCompleteAt_of_compactSpace
  let μ_SM := unitTangentLiouvilleMeasure I M
  let vol := riemannianVolume I M
  let k_d := sphereVolumeRatio (Module.finrank ℝ E)
  let V := (totalVariation I M f).toReal
  have hk_pos : 0 < k_d := sphereVolumeRatio_pos hd
  have hσ_pos : 0 < roundSphereVolume (Module.finrank ℝ E - 1) := roundSphereVolume_pos _
  rw [expQuotient_eq_unitGeodesicFlow I M hd hf r, ← ENNReal.ofReal_toReal hlt.ne,
    ← ENNReal.ofReal_mul hk_pos.le]
  refine ENNReal.ofReal_le_ofReal ?_
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  let δ : ℝ := ε / (2 / r + k_d + 1)
  have hδ_pos : 0 < δ := by positivity
  have hbv : MemBV I M f := memBV_iff.mpr ⟨hf, hlt⟩
  obtain ⟨φ, hφ_sm, hφ_approx⟩ := exists_contMDiff_approx_memBV hbv hδ_pos
  have hφ_int : Integrable φ vol :=
    hφ_sm.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hf_proj := integrable_comp_proj_unitTangent I M (by omega) hf
  have hφ_proj := integrable_comp_proj_unitTangent I M (by omega) hφ_int
  have hme : MeasurableEmbedding (unitGeodesicFlow I M r) := by
    have he : unitGeodesicFlow I M r = ⇑((unitTangentGeodesicFlow I M hcomp).toHomeomorph r) :=
      funext fun θ ↦ (unitTangentGeodesicFlow_apply hcomp r θ).symm
    rw [he]
    exact ((unitTangentGeodesicFlow I M hcomp).toHomeomorph r).measurableEmbedding
  have hf_r : Integrable (fun θ : UnitTangentBundle I M ↦ f (unitGeodesicFlow I M r θ).1.proj)
      μ_SM := ((measurePreserving_unitGeodesicFlow (by omega) hcomp r).integrable_comp_emb hme
    (g := fun θ : UnitTangentBundle I M ↦ f θ.1.proj)).mpr hf_proj
  have hφ_r : Integrable (fun θ : UnitTangentBundle I M ↦ φ (unitGeodesicFlow I M r θ).1.proj)
      μ_SM := ((measurePreserving_unitGeodesicFlow (by omega) hcomp r).integrable_comp_emb hme
    (g := fun θ : UnitTangentBundle I M ↦ φ θ.1.proj)).mpr hφ_proj
  have htri : ∀ θ : UnitTangentBundle I M,
      |f (unitGeodesicFlow I M r θ).1.proj - f θ.1.proj| ≤
        |f (unitGeodesicFlow I M r θ).1.proj - φ (unitGeodesicFlow I M r θ).1.proj| +
          |φ (unitGeodesicFlow I M r θ).1.proj - φ θ.1.proj| +
          |φ θ.1.proj - f θ.1.proj| := fun θ ↦
    by linarith [abs_sub_le (f (unitGeodesicFlow I M r θ).1.proj)
        (φ (unitGeodesicFlow I M r θ).1.proj) (f θ.1.proj),
      abs_sub_le (φ (unitGeodesicFlow I M r θ).1.proj) (φ θ.1.proj) (f θ.1.proj)]
  have h1_int : Integrable (fun θ : UnitTangentBundle I M ↦
      |f (unitGeodesicFlow I M r θ).1.proj - φ (unitGeodesicFlow I M r θ).1.proj|) μ_SM := by
    simpa only [Real.norm_eq_abs, Pi.sub_apply] using (hf_r.sub hφ_r).norm
  have h2_int := integrable_diff_unitGeodesicFlow I M (by omega) hφ_int r
  have h3_int : Integrable (fun θ : UnitTangentBundle I M ↦ |φ θ.1.proj - f θ.1.proj|) μ_SM := by
    simpa only [Real.norm_eq_abs, Pi.sub_apply] using (hφ_proj.sub hf_proj).norm
  have h_sum_int : ∫ θ : UnitTangentBundle I M,
        |f (unitGeodesicFlow I M r θ).1.proj - f θ.1.proj| ∂μ_SM ≤
      ∫ θ : UnitTangentBundle I M,
        |f (unitGeodesicFlow I M r θ).1.proj - φ (unitGeodesicFlow I M r θ).1.proj| ∂μ_SM +
      ∫ θ : UnitTangentBundle I M,
        |φ (unitGeodesicFlow I M r θ).1.proj - φ θ.1.proj| ∂μ_SM +
      ∫ θ : UnitTangentBundle I M, |φ θ.1.proj - f θ.1.proj| ∂μ_SM := by
    have h12 : Integrable (fun θ : UnitTangentBundle I M ↦
        |f (unitGeodesicFlow I M r θ).1.proj - φ (unitGeodesicFlow I M r θ).1.proj| +
          |φ (unitGeodesicFlow I M r θ).1.proj - φ θ.1.proj|) μ_SM := h1_int.add h2_int
    refine (integral_mono (integrable_diff_unitGeodesicFlow I M (by omega) hf r)
      (h12.add h3_int) htri).trans_eq ?_
    simp only [Pi.add_apply]
    rw [integral_add h12 h3_int, integral_add h1_int h2_int]
  have h_shift_L1 : ∫ θ : UnitTangentBundle I M,
        |f (unitGeodesicFlow I M r θ).1.proj - φ (unitGeodesicFlow I M r θ).1.proj| ∂μ_SM =
      ∫ θ : UnitTangentBundle I M, |f θ.1.proj - φ θ.1.proj| ∂μ_SM :=
    integral_unitTangentLiouvilleMeasure_comp_unitGeodesicFlow (by omega) hcomp r
      (fun θ ↦ |f θ.1.proj - φ θ.1.proj|)
  have h_dis_L1 : ∫ θ : UnitTangentBundle I M, |f θ.1.proj - φ θ.1.proj| ∂μ_SM =
      roundSphereVolume (Module.finrank ℝ E - 1) * ∫ x : M, |f x - φ x| ∂vol := by
    have h_sub_abs : Integrable (fun θ : UnitTangentBundle I M ↦ |f θ.1.proj - φ θ.1.proj|)
        μ_SM := by
      simpa only [Real.norm_eq_abs, Pi.sub_apply] using (hf_proj.sub hφ_proj).norm
    rw [integral_unitTangentLiouvilleMeasure h_sub_abs, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only
    have hdim : 1 ≤ Module.finrank ℝ (TangentSpace I x) := by
      rw [TauCeti.finrank_tangentSpace (I := I) x]; omega
    have hfin_pos : (0 : ℝ) < Module.finrank ℝ E := Nat.cast_pos.mpr (by omega)
    simp only [integral_const, smul_eq_mul, measureReal_def, toSphere_volume_apply_univ,
      TauCeti.finrank_tangentSpace (I := I) x,
      roundSphereVolume_eq_two_mul_pi_rpow_div_Gamma (Module.finrank ℝ E - 1),
      show ((Module.finrank ℝ E - 1 : ℕ) : ℝ) + 1 = (Module.finrank ℝ E : ℝ) by
        exact_mod_cast Nat.sub_add_cancel (by omega),
      mul_comm]
    rw [ENNReal.toReal_ofReal (by positivity)]
  have h_abs_symm : ∫ θ : UnitTangentBundle I M, |φ θ.1.proj - f θ.1.proj| ∂μ_SM =
      ∫ θ : UnitTangentBundle I M, |f θ.1.proj - φ θ.1.proj| ∂μ_SM :=
    integral_congr_ae (.of_forall fun θ ↦ abs_sub_comm _ _)
  have hφ_bd := expQuotient_le_of_contMDiff hd hφ_sm hr
  have hφ_tv : ∫ x : M, ‖mgradient I φ x‖ ∂vol = (totalVariation I M φ).toReal := by
    rw [totalVariation_eq_ofReal_integral_mgradient_of_contMDiff (hφ_sm.of_le (by simp)),
      ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)]
  have hL1_lt : ∫ x : M, |f x - φ x| ∂vol < δ :=
    lt_of_le_of_lt (le_add_of_nonneg_right (abs_nonneg _)) hφ_approx
  have hV_lt : (totalVariation I M φ).toReal < V + δ := by
    have h2 : |V - (totalVariation I M φ).toReal| < δ :=
      lt_of_le_of_lt (le_add_of_nonneg_left (integral_nonneg fun _ ↦ abs_nonneg _)) hφ_approx
    linarith [(abs_lt.mp h2).1]
  have hc_pos : 0 ≤ (roundSphereVolume (Module.finrank ℝ E - 1))⁻¹ * r⁻¹ :=
    mul_nonneg (inv_nonneg.mpr hσ_pos.le) (inv_nonneg.mpr hr.le)
  have h_quot : (roundSphereVolume (Module.finrank ℝ E - 1))⁻¹ * r⁻¹ *
        ∫ θ : UnitTangentBundle I M, |f (unitGeodesicFlow I M r θ).1.proj - f θ.1.proj| ∂μ_SM ≤
      (2 / r) * ∫ x : M, |f x - φ x| ∂vol + k_d * (totalVariation I M φ).toReal := by
    calc (roundSphereVolume (Module.finrank ℝ E - 1))⁻¹ * r⁻¹ *
          ∫ θ : UnitTangentBundle I M, |f (unitGeodesicFlow I M r θ).1.proj - f θ.1.proj| ∂μ_SM
        ≤ (roundSphereVolume (Module.finrank ℝ E - 1))⁻¹ * r⁻¹ *
            (2 * (roundSphereVolume (Module.finrank ℝ E - 1) * ∫ x : M, |f x - φ x| ∂vol) +
              ∫ θ : UnitTangentBundle I M,
                |φ (unitGeodesicFlow I M r θ).1.proj - φ θ.1.proj| ∂μ_SM) := by
          refine mul_le_mul_of_nonneg_left ?_ hc_pos
          calc ∫ θ : UnitTangentBundle I M,
                |f (unitGeodesicFlow I M r θ).1.proj - f θ.1.proj| ∂μ_SM
              ≤ _ := h_sum_int
            _ = 2 * (roundSphereVolume (Module.finrank ℝ E - 1) * ∫ x : M, |f x - φ x| ∂vol) +
                  ∫ θ : UnitTangentBundle I M,
                    |φ (unitGeodesicFlow I M r θ).1.proj - φ θ.1.proj| ∂μ_SM := by
                rw [h_shift_L1, h_abs_symm, h_dis_L1]; ring
      _ = (2 / r) * ∫ x : M, |f x - φ x| ∂vol +
            (roundSphereVolume (Module.finrank ℝ E - 1))⁻¹ * r⁻¹ *
              ∫ θ : UnitTangentBundle I M,
                |φ (unitGeodesicFlow I M r θ).1.proj - φ θ.1.proj| ∂μ_SM := by
          field_simp [hσ_pos.ne', hr.ne']
      _ ≤ (2 / r) * ∫ x : M, |f x - φ x| ∂vol + k_d * (totalVariation I M φ).toReal :=
          add_le_add le_rfl (hφ_bd.trans_eq (by rw [hφ_tv]))
  have h_delta_lt : (2 / r) * δ + k_d * δ < ε := by
    have hdiv : (2 / r + k_d) * δ < ε := by
      dsimp only [δ]
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
      nlinarith
    linarith
  calc (roundSphereVolume (Module.finrank ℝ E - 1))⁻¹ * r⁻¹ *
        ∫ θ : UnitTangentBundle I M, |f (unitGeodesicFlow I M r θ).1.proj - f θ.1.proj| ∂μ_SM
      ≤ (2 / r) * ∫ x : M, |f x - φ x| ∂vol + k_d * (totalVariation I M φ).toReal := h_quot
    _ < (2 / r) * δ + k_d * (V + δ) := by gcongr
    _ = k_d * V + ((2 / r) * δ + k_d * δ) := by ring
    _ < k_d * V + ε := by linarith

end ExpQuotientUpperBound

end RiemannianBV
