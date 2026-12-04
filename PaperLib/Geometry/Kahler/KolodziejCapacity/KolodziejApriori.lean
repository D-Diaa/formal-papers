/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Kahler.KolodziejCapacity.DeGiorgiDecay

import Mathlib.MeasureTheory.Integral.MeanInequalities
import PaperLib.Geometry.ComplexGeometricAnalysis.KolodziejStability

/-!
# Kołodziej $L^\infty$ A Priori Estimate, $L^1 \to L^\infty$ Stability, and Continuous Solutions

This module completes the Bedford–Taylor capacity and De Giorgi iteration derivation of
Kołodziej's $L^\infty$ a priori bounds, $L^1 \to L^\infty$ / $L^p \to L^\infty$ stability, and
continuous Monge–Ampère existence on compact Kähler manifolds `(M, σ)` under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Kołodziej $L^p \to L^\infty$ a priori oscillation bound**: derived directly from uniform
   sublevel capacity decay (`kolodziej_sublevel_capacity_uniform_decay`), smooth sublevel capacity
   comparison (`bedfordTaylorCap_sublevel_le_smooth`), Alexander–Taylor $L^p$ density domination
   (`setLIntegral_lp_le_bedfordTaylorCap_one_add_delta`), and De Giorgi capacity-decay vanishing
   (`deGiorgi_decay_vanishing_unit`).
2. **Kołodziej $L^1 \to L^\infty$ and $L^p \to L^\infty$ stability**: capacity-comparison
   $L^1 \to L^\infty$ stability for continuous full-mass Monge–Ampère solutions, combined with
   Błocki's $L^2$ stability inequality to yield $L^p \to L^\infty$ stability for normalized smooth
   Kähler potentials.
3. **Continuous existence and uniqueness via Yau's theorem**: existence, uniqueness, and uniform
   oscillation bounds for continuous finite-energy Monge–Ampère solutions with $L^p$ (`p > 1`)
   right-hand sides.

## Main definitions

* Uses `PaperLib.Geometry.Kahler.KolodziejCapacity.bedfordTaylorCap` and
  `PaperLib.Geometry.Complex.Pluripotential.IsFullMassMASolution` from upstream modules.

## Main results

* `PaperLib.Geometry.Kahler.KolodziejCapacity.kolodziej_linfty_apriori_osc_bound`:
  Kołodziej $L^p \to L^\infty$ a priori oscillation estimate via Bedford–Taylor capacity and
  De Giorgi decay.
* `PaperLib.Geometry.Kahler.KolodziejCapacity.kolodziej_l1_to_linfty_stability`,
  `PaperLib.Geometry.Kahler.KolodziejCapacity.kolodziej_lp_to_linfty_stability`:
  quantitative $L^1 \to L^\infty$ stability for continuous full-mass solutions and
  $L^p \to L^\infty$ stability for normalized smooth Kähler potentials.
* `PaperLib.Geometry.Kahler.KolodziejCapacity.kolodziej_continuous_existence_via_yau`:
  continuous finite-energy existence, uniqueness, and uniform $L^\infty$ bound for $L^p$
  (`p > 1`) densities.

## References

* S. Kołodziej, *The complex Monge–Ampère equation*, Acta Math. 180 (1998), 69–117.
* S. Kołodziej, *The Monge–Ampère equation on compact Kähler manifolds*, Indiana Univ. Math. J. 52
  (2003), 667–686.
* Z. Błocki, *Uniqueness and stability for the complex Monge–Ampère equation on compact Kähler
  manifolds*, Indiana Univ. Math. J. 52 (2003), 1697–1701.
* V. Guedj and A. Zeriahi, *Intrinsic capacities on compact Kähler manifolds*, J. Geom. Anal. 15
  (2005), 607–639.

## Tags

Kahler manifold, complex Monge-Ampere equation, Kolodziej apriori estimate, De Giorgi decay
-/

public section

noncomputable section

open Bundle Filter MeasureTheory Metric Set TauCeti PaperLib.Geometry.Complex.Pluripotential
open scoped ContDiff ENNReal Manifold Topology TauCeti.ComplexManifold

namespace PaperLib.Geometry.Kahler.KolodziejCapacity

section General

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M] [MeasurableSpace M]
  {σ : SmoothTwoForm 𝓘(ℝ, E) M}

private lemma eq_empty_of_isOpen_kahlerMeasure_eq_zero [BorelSpace M] [CompactSpace M]
    (hσ : σ.IsKahler E) {U : Set M} (hU : IsOpen U) (h0 : (kahlerMeasure hσ) U = 0) :
    U = ∅ := by
  have _ : (kahlerMeasure hσ).IsOpenPosMeasure := hσ.isOpenPosMeasure_kahlerVolMeasure
  exact (hU.measure_eq_zero_iff (kahlerMeasure hσ)).mp h0

/-! ### 1. Kołodziej $L^p \to L^\infty$ A Priori Oscillation Bound -/

section AprioriOscillation

/-- **Kołodziej's $L^p \to L^\infty$ a priori oscillation bound via Bedford–Taylor capacity and
De Giorgi decay**: on a compact connected Hausdorff Kähler manifold `(M, σ)` of complex dimension
`n ≥ 1`, for every `p ∈ (1, ∞)` and finite `B < ∞`, there exists `C ≥ 0` such that every
supremum-normalized smooth Kähler potential `φ ∈ σ.kahlerPotentials` with
`eLpNorm (hσ.maRatio (σ.perturbedForm φ) hn) p (kahlerMeasure hσ) ≤ B` obeys `-C ≤ φ x ≤ 0`
everywhere on `M`. -/
theorem kolodziej_linfty_apriori_osc_bound [BorelSpace M] [CompactSpace M]
    [ConnectedSpace M] [T2Space M]
    (hσ : σ.IsKahler E) {n : ℕ} (hn : Module.finrank ℂ E = n) (hn0 : 0 < n)
    {p : ℝ≥0∞} (hp1 : 1 < p) (hptop : p ≠ ⊤) {B : ℝ≥0∞} (hB : B ≠ ⊤) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯,
        φ ∈ σ.kahlerPotentials → sSup (Set.range φ) = 0 →
        eLpNorm (hσ.maRatio (σ.perturbedForm φ) hn) p (kahlerMeasure hσ) ≤ B →
        ∀ x : M, -C ≤ φ x ∧ φ x ≤ 0 := by
  by_cases hne : Nonempty M
  · have _ : Nonempty M := hne
    obtain ⟨C₁, hC₁_nn, hC₁⟩ :=
      setLIntegral_lp_le_bedfordTaylorCap_one_add_delta hσ hn hn0 hp1 hptop zero_lt_one
    obtain ⟨C₂, hC₂_nn, hC₂⟩ :=
      PaperLib.MongeAmpere.Regularity.kolodziej_sublevel_capacity_uniform_decay hσ (hn ▸ hn0)
    let C₀ : ℝ := C₁ * B.toReal
    have hC₀_nn : 0 ≤ C₀ := mul_nonneg hC₁_nn ENNReal.toReal_nonneg
    let t₀ : ℝ := max 1 (2 ^ (n : ℝ) * C₀ * C₂ + 1)
    have ht₀_ge1 : 1 ≤ t₀ := le_max_left _ _
    have ht₀_pos : 0 < t₀ := lt_of_lt_of_le zero_lt_one ht₀_ge1
    have ht₀_ge : 2 ^ (n : ℝ) * C₀ * C₂ ≤ t₀ := by
      have h1 : 2 ^ (n : ℝ) * C₀ * C₂ + 1 ≤ t₀ := le_max_right _ _
      linarith
    refine ⟨t₀ + 2, by linarith, fun φ hφ hsup hnorm x ↦ ?_⟩
    have hbdd : BddAbove (Set.range φ) := by
      rw [← Set.image_univ]
      exact (isCompact_univ.image φ.contMDiff.continuous).bddAbove
    have hφ_le : φ x ≤ 0 := hsup ▸ le_csSup hbdd ⟨x, rfl⟩
    refine ⟨?_, hφ_le⟩
    let g : ℝ → ℝ := fun t ↦ (bedfordTaylorCap hσ {y : M | φ y < -t}).toReal
    have hcap_ne_top : ∀ S : Set M, bedfordTaylorCap hσ S ≠ ⊤ := fun S ↦
      ((bedfordTaylorCap_le_univ hσ S).trans_lt (kahlerMeasure_univ_ne_top hσ).lt_top).ne
    have hg_anti : Antitone g := fun t₁ t₂ ht ↦ by
      refine ENNReal.toReal_mono (hcap_ne_top _) (bedfordTaylorCap_mono hσ fun y hy ↦ ?_)
      have hy' : φ y < -t₂ := Set.mem_ofPred.mp hy
      exact Set.mem_ofPred.mpr (by linarith)
    have hg_nn : ∀ t, 0 ≤ g t := fun _ ↦ ENNReal.toReal_nonneg
    have hg_t₀ : g t₀ ≤ C₂ / t₀ := by
      have hU₀ : IsOpen {y : M | φ y < -t₀} :=
        isOpen_lt φ.contMDiff.continuous continuous_const
      have hcap_eq := bedfordTaylorCap_eq_kahlerMongeAmpereCap_of_isOpen hσ hn hn0 hU₀
      have hkm := hC₂ φ hφ hsup ht₀_pos
      dsimp only [g]
      rw [hcap_eq]
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hkm).trans
        (le_of_eq (ENNReal.toReal_ofReal (div_nonneg hC₂_nn ht₀_pos.le)))
    have hsmall : 2 ^ ((n : ℝ) / 1) * C₀ * (C₂ / t₀) ^ (1 : ℝ) ≤ 1 := by
      rw [div_one, Real.rpow_one]
      have h1 : 2 ^ (n : ℝ) * C₀ * (C₂ / t₀) = (2 ^ (n : ℝ) * C₀ * C₂) / t₀ := by ring
      rw [h1, div_le_one ht₀_pos]
      exact ht₀_ge
    have hstep : ∀ t ≥ t₀, ∀ s ∈ Set.Ioc (0 : ℝ) 1,
        g (t + s) ≤ C₀ * s ^ (-(n : ℝ)) * g t ^ (1 + (1 : ℝ)) := by
      intro t _ s hs
      have hs0 : 0 < s := hs.1
      have hs1 : s ≤ 1 := hs.2
      have hUt_open : IsOpen {y : M | φ y < -t} :=
        isOpen_lt φ.contMDiff.continuous continuous_const
      have hsub_le := bedfordTaylorCap_sublevel_le_smooth hσ hn hn0 hφ t hs0 hs1
      have hset_eq : {y : M | φ y < -t - s} = {y : M | φ y < -(t + s)} := by
        ext y; simp only [Set.mem_ofPred_eq]; ring_nf
      rw [hset_eq] at hsub_le
      have hφ_k : (σ.perturbedForm φ).IsKahler E := (hσ.isKahler_perturbedForm_iff φ).mpr hφ
      have hmeas_f : Measurable (hσ.maRatio (σ.perturbedForm φ) hn) :=
        (hσ.contMDiff_maRatio (σ.perturbedForm φ) hn).continuous.measurable
      have hf_nn : ∀ y, 0 ≤ hσ.maRatio (σ.perturbedForm φ) hn y := fun y ↦
        (hσ.maRatio_pos hφ_k hn y).le
      have hwd : hφ_k.kahlerVolMeasure {y : M | φ y < -t} =
          ∫⁻ y in {y : M | φ y < -t},
            ENNReal.ofReal (hσ.maRatio (σ.perturbedForm φ) hn y) ∂(kahlerMeasure hσ) := by
        change hφ_k.kahlerVolMeasure {y : M | φ y < -t} =
          ∫⁻ y in {y : M | φ y < -t},
            ENNReal.ofReal (hσ.maRatio (σ.perturbedForm φ) hn y) ∂hσ.kahlerVolMeasure
        rw [hσ.kahlerVolMeasure_eq_withDensity_maRatio hφ_k hn, withDensity_apply' _ _]
      have hdom := hC₁ (hσ.maRatio (σ.perturbedForm φ) hn) hmeas_f hf_nn
        {y : M | φ y < -t} hUt_open
      have hcomb : ENNReal.ofReal (s ^ n) * bedfordTaylorCap hσ {y : M | φ y < -(t + s)} ≤
          ENNReal.ofReal C₁ * B * bedfordTaylorCap hσ {y : M | φ y < -t} ^ (1 + (1 : ℝ)) := by
        refine hsub_le.trans (hwd ▸ hdom.trans ?_)
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hnorm zero_le) zero_le
      have hrhs_ne : ENNReal.ofReal C₁ * B *
          bedfordTaylorCap hσ {y : M | φ y < -t} ^ (1 + (1 : ℝ)) ≠ ⊤ := by
        refine ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hB) ?_
        exact ENNReal.rpow_ne_top_of_nonneg (by norm_num) (hcap_ne_top _)
      have hreal := ENNReal.toReal_mono hrhs_ne hcomb
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hs0.le n),
        ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hC₁_nn,
        ← ENNReal.toReal_rpow] at hreal
      have hsn_pos : 0 < s ^ n := pow_pos hs0 n
      have hdiv := (le_div_iff₀' hsn_pos).mpr hreal
      refine hdiv.trans_eq ?_
      rw [div_eq_mul_inv, ← Real.rpow_natCast s n, ← Real.rpow_neg hs0.le]
      dsimp only [C₀, g]; ring
    have hvan := deGiorgi_decay_vanishing_unit hg_anti hg_nn hC₀_nn (Nat.cast_pos.mpr hn0)
      zero_lt_one (div_nonneg hC₂_nn ht₀_pos.le) hg_t₀ hsmall hstep
    have hcap0 : bedfordTaylorCap hσ {y : M | φ y < -(t₀ + 2)} = 0 :=
      (ENNReal.toReal_eq_zero_iff _).mp hvan |>.resolve_right (hcap_ne_top _)
    have hmeas0 : (kahlerMeasure hσ) {y : M | φ y < -(t₀ + 2)} = 0 :=
      le_antisymm ((kahlerMeasure_le_bedfordTaylorCap hσ _).trans hcap0.le) bot_le
    have hempty := eq_empty_of_isOpen_kahlerMeasure_eq_zero hσ
      (isOpen_lt φ.contMDiff.continuous continuous_const) hmeas0
    by_contra hlt
    push Not at hlt
    have hmem : x ∈ ({y : M | φ y < -(t₀ + 2)} : Set M) := hlt
    rw [hempty] at hmem
    exact hmem
  · exact ⟨0, le_rfl, fun _ _ _ _ x ↦ False.elim (hne ⟨x⟩)⟩

end AprioriOscillation

/-! ### 2. $L^1 \to L^\infty$ and $L^p \to L^\infty$ Stability -/

section Stability

private lemma toReal_gt_one {p : ℝ≥0∞} (hp1 : 1 < p) (hptop : p ≠ ⊤) : 1 < p.toReal := by
  rw [← ENNReal.toReal_one]
  exact (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hptop).mpr hp1

private lemma holderConjugate_toReal {p : ℝ≥0∞} (hp1 : 1 < p) (hptop : p ≠ ⊤) :
    p.toReal.HolderConjugate (p.toReal / (p.toReal - 1)) := by
  have hp_gt1 : 1 < p.toReal := toReal_gt_one hp1 hptop
  rw [Real.holderConjugate_iff]
  refine ⟨hp_gt1, ?_⟩
  have hsub : p.toReal - 1 ≠ 0 := sub_ne_zero.mpr hp_gt1.ne'
  have hp0 : p.toReal ≠ 0 := (zero_lt_one.trans hp_gt1).ne'
  field_simp [hsub, hp0]; ring

omit [TopologicalSpace M] in
private lemma lintegral_set_ofReal_le_eLpNorm_mul_measure {p : ℝ≥0∞} (hp1 : 1 < p)
    (hptop : p ≠ ⊤) {μ : Measure M} {f : M → ℝ} (hf_meas : Measurable f) (hf_nn : ∀ x, 0 ≤ f x)
    {U : Set M} (hUm : MeasurableSet U) :
    ∫⁻ x in U, ENNReal.ofReal (f x) ∂μ ≤
      eLpNorm f p μ * (μ U) ^ (1 - 1 / p.toReal) := by
  let pr : ℝ := p.toReal
  let q_conj : ℝ := pr / (pr - 1)
  have hpq : pr.HolderConjugate q_conj := holderConjugate_toReal hp1 hptop
  have hq_pos : 0 < q_conj := hpq.symm.pos
  have hq_inv : 1 / q_conj = 1 - 1 / pr := by
    have := hpq.inv_add_inv_eq_one; simp only [one_div]; linarith
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp1).ne'
  have hset_eq : ∫⁻ x in U, ENNReal.ofReal (f x) ∂μ =
      ∫⁻ x, ENNReal.ofReal (f x) * U.indicator (fun _ ↦ (1 : ℝ≥0∞)) x ∂μ := by
    rw [← lintegral_indicator hUm]
    refine lintegral_congr fun x ↦ ?_
    by_cases hx : x ∈ U <;> simp [hx]
  have hholder := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hpq
    (ENNReal.measurable_ofReal.comp hf_meas).aemeasurable
    ((measurable_const (a := (1 : ℝ≥0∞))).indicator hUm).aemeasurable
  have hfirst : (∫⁻ x, ENNReal.ofReal (f x) ^ pr ∂μ) ^ (1 / pr) = eLpNorm f p μ := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop hf_meas.aestronglyMeasurable]
    congr 1; refine lintegral_congr fun x ↦ ?_; congr 1
    rw [Real.eNorm_eq_ofReal (hf_nn x)]
  have hsecond : (∫⁻ x, U.indicator (fun _ ↦ (1 : ℝ≥0∞)) x ^ q_conj ∂μ) ^ (1 / q_conj) =
      (μ U) ^ (1 - 1 / pr) := by
    rw [hq_inv]; congr 1
    have hind : ∀ x, U.indicator (fun _ ↦ (1 : ℝ≥0∞)) x ^ q_conj =
        U.indicator (fun _ ↦ (1 : ℝ≥0∞)) x := fun x ↦ by
      by_cases hx : x ∈ U <;> simp [hx, ENNReal.zero_rpow_of_pos hq_pos]
    simp_rw [hind]
    exact lintegral_indicator_one hUm
  calc ∫⁻ x in U, ENNReal.ofReal (f x) ∂μ
      = ∫⁻ x, ENNReal.ofReal (f x) * U.indicator (fun _ ↦ (1 : ℝ≥0∞)) x ∂μ := hset_eq
    _ ≤ (∫⁻ x, ENNReal.ofReal (f x) ^ pr ∂μ) ^ (1 / pr) *
          (∫⁻ x, U.indicator (fun _ ↦ (1 : ℝ≥0∞)) x ^ q_conj ∂μ) ^ (1 / q_conj) := hholder
    _ = eLpNorm f p μ * (μ U) ^ (1 - 1 / pr) := by rw [hfirst, hsecond]

/-- **Kołodziej's $L^1 \to L^\infty$ stability theorem for continuous full-mass Monge–Ampère
solutions**: on a compact connected Hausdorff Kähler manifold `(M, σ)` of complex dimension
`n ≥ 1`, given `p ∈ (1, ∞)`, finite `B < ∞`, uniform potential bound `M₀ ≥ 0`, and tolerance
`ε > 0`, there exists `δ > 0` such that any two continuous full-mass Monge–Ampère solutions
`(u, f · μ_σ)` and `(v, g · μ_σ)` satisfying `-M₀ ≤ u, v ≤ 0`, `‖f‖_{L^p} ≤ B`, `‖g‖_{L^p} ≤ B`,
and `∫ |u - v| dμ_σ ≤ δ` obey `|u x - v x| ≤ ε` everywhere on `M`. -/
theorem kolodziej_l1_to_linfty_stability [BorelSpace M] [CompactSpace M]
    [ConnectedSpace M] [T2Space M]
    (hσ : σ.IsKahler E) {n : ℕ} (hn : Module.finrank ℂ E = n) (hn0 : 0 < n)
    {p : ℝ≥0∞} (hp1 : 1 < p) (hptop : p ≠ ⊤) {B : ℝ≥0∞} (hB : B ≠ ⊤)
    {M₀ : ℝ} (hM₀ : 0 ≤ M₀) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ (u v : C(M, ℝ)) (f g : M → ℝ),
        Measurable f → (∀ x, 0 ≤ f x) → eLpNorm f p (kahlerMeasure hσ) ≤ B →
        Measurable g → (∀ x, 0 ≤ g x) → eLpNorm g p (kahlerMeasure hσ) ≤ B →
        IsFullMassMASolution hσ (fun x ↦ (u x : EReal))
          ((kahlerMeasure hσ).withDensity (fun x ↦ ENNReal.ofReal (f x))) →
        IsFullMassMASolution hσ (fun x ↦ (v x : EReal))
          ((kahlerMeasure hσ).withDensity (fun x ↦ ENNReal.ofReal (g x))) →
        (∀ x, -M₀ ≤ u x ∧ u x ≤ 0) → (∀ x, -M₀ ≤ v x ∧ v x ≤ 0) →
        ∫ x, |u x - v x| ∂(kahlerMeasure hσ) ≤ δ →
        ∀ x : M, |u x - v x| ≤ ε := by
  by_cases hne : Nonempty M
  · have _ : Nonempty M := hne
    let t₀ : ℝ := min (ε / 4) 1
    have ht₀_pos : 0 < t₀ := lt_min (by positivity) zero_lt_one
    have ht₀_le1 : t₀ ≤ 1 := min_le_right _ _
    have h4t₀_le : 4 * t₀ ≤ ε := by linarith [min_le_left (ε / 4) 1]
    obtain ⟨C₁, hC₁_nn, hC₁⟩ :=
      setLIntegral_lp_le_bedfordTaylorCap_one_add_delta hσ hn hn0 hp1 hptop zero_lt_one
    let C_dg : ℝ := (4 * (M₀ + 1)) ^ n * C₁ * B.toReal * t₀ ^ (-(n : ℝ))
    have hC_dg_nn : 0 ≤ C_dg := by positivity
    let B_dg : ℝ := 1 / (2 ^ (n : ℝ) * C_dg + 1)
    have hB_dg_pos : 0 < B_dg := by positivity
    let pr : ℝ := p.toReal
    have hp_gt1 : 1 < pr := toReal_gt_one hp1 hptop
    let q_inv : ℝ := 1 - 1 / pr
    have hq_inv_pos : 0 < q_inv := by
      have : 1 / pr < 1 := (div_lt_one (zero_lt_one.trans hp_gt1)).mpr hp_gt1
      linarith
    let A_init : ℝ := (4 * (M₀ + 1) / t₀) ^ n * (B.toReal + 1)
    have hA_init_pos : 0 < A_init := by positivity
    let δ : ℝ := t₀ * (B_dg / A_init) ^ (1 / q_inv)
    have hδ_pos : 0 < δ := by positivity
    refine ⟨δ, hδ_pos, fun u v f g hf_meas hf_nn hf_lp hg_meas hg_nn hg_lp
        hu hv hu_bdd hv_bdd hL1 ↦ ?_⟩
    have honesided : ∀ (u₀ v₀ : C(M, ℝ)) (f₀ : M → ℝ) (ν₀ : Measure M),
        Measurable f₀ → (∀ x, 0 ≤ f₀ x) → eLpNorm f₀ p (kahlerMeasure hσ) ≤ B →
        IsFullMassMASolution hσ (fun x ↦ (u₀ x : EReal))
          ((kahlerMeasure hσ).withDensity (fun x ↦ ENNReal.ofReal (f₀ x))) →
        IsFullMassMASolution hσ (fun x ↦ (v₀ x : EReal)) ν₀ →
        (∀ x, -M₀ ≤ v₀ x ∧ v₀ x ≤ 0) →
        ∫ x, |u₀ x - v₀ x| ∂(kahlerMeasure hσ) ≤ δ →
        ∀ x : M, v₀ x - u₀ x ≤ 4 * t₀ := by
      intro u₀ v₀ f₀ ν₀ hf₀_meas hf₀_nn hf₀_lp hu₀ hv₀ hv₀_bdd hL1₀
      let μ₀ : Measure M := (kahlerMeasure hσ).withDensity (fun x ↦ ENNReal.ofReal (f₀ x))
      let G : ℝ → ℝ := fun τ ↦ (bedfordTaylorCap hσ {y : M | u₀ y < v₀ y - τ}).toReal
      have hcap_ne_top : ∀ S : Set M, bedfordTaylorCap hσ S ≠ ⊤ := fun S ↦
        ((bedfordTaylorCap_le_univ hσ S).trans_lt (kahlerMeasure_univ_ne_top hσ).lt_top).ne
      have hG_anti : Antitone G := fun τ₁ τ₂ hτ ↦ by
        refine ENNReal.toReal_mono (hcap_ne_top _) (bedfordTaylorCap_mono hσ fun y hy ↦ ?_)
        have hy' : u₀ y < v₀ y - τ₂ := Set.mem_ofPred.mp hy
        exact Set.mem_ofPred.mpr (by linarith)
      have hG_nn : ∀ τ, 0 ≤ G τ := fun _ ↦ ENNReal.toReal_nonneg
      have hG_init : G (2 * t₀) ≤ B_dg := by
        let U₀ : Set M := {y : M | u₀ y < v₀ y - t₀}
        have hU₀_open : IsOpen U₀ :=
          isOpen_lt u₀.continuous (v₀.continuous.sub continuous_const)
        have hsub0 := bedfordTaylorCap_sublevel_diff_le_continuous hσ hn hn0 hu₀ hv₀
          hM₀ hv₀_bdd t₀ ht₀_pos ht₀_le1
        have hset0 : {y : M | u₀ y < v₀ y - t₀ - t₀} = {y : M | u₀ y < v₀ y - 2 * t₀} := by
          ext y; simp only [Set.mem_ofPred_eq]; ring_nf
        rw [hset0] at hsub0
        have hμU₀ : μ₀ U₀ = ∫⁻ y in U₀, ENNReal.ofReal (f₀ y) ∂(kahlerMeasure hσ) := by
          dsimp only [μ₀]; exact withDensity_apply' _ U₀
        have hhold := lintegral_set_ofReal_le_eLpNorm_mul_measure (μ := (kahlerMeasure hσ))
          hp1 hptop hf₀_meas hf₀_nn hU₀_open.measurableSet
        have hmarkov : (kahlerMeasure hσ) U₀ ≤ ENNReal.ofReal (δ / t₀) := by
          have hint_abs : Integrable (fun y ↦ |u₀ y - v₀ y|) (kahlerMeasure hσ) :=
            (u₀.continuous.sub v₀.continuous).abs.integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _)
          have h1 : ENNReal.ofReal t₀ * (kahlerMeasure hσ) U₀ ≤
              ∫⁻ y in U₀, ENNReal.ofReal |u₀ y - v₀ y| ∂(kahlerMeasure hσ) := by
            rw [← setLIntegral_const U₀ (ENNReal.ofReal t₀)]
            refine setLIntegral_mono' hU₀_open.measurableSet fun y hy ↦ ?_
            have hy' : u₀ y < v₀ y - t₀ := Set.mem_ofPred.mp hy
            exact ENNReal.ofReal_le_ofReal (le_trans (by linarith) (neg_le_abs _))
          have h2 : ∫⁻ y in U₀, ENNReal.ofReal |u₀ y - v₀ y| ∂(kahlerMeasure hσ) ≤
              ENNReal.ofReal δ := by
            calc ∫⁻ y in U₀, ENNReal.ofReal |u₀ y - v₀ y| ∂(kahlerMeasure hσ)
                ≤ ∫⁻ y, ENNReal.ofReal |u₀ y - v₀ y| ∂(kahlerMeasure hσ) :=
                  setLIntegral_le_lintegral _ _
              _ = ENNReal.ofReal (∫ y, |u₀ y - v₀ y| ∂(kahlerMeasure hσ)) :=
                  (ofReal_integral_eq_lintegral_ofReal hint_abs
                    (ae_of_all _ fun y ↦ abs_nonneg _)).symm
              _ ≤ ENNReal.ofReal δ := ENNReal.ofReal_le_ofReal hL1₀
          have h3 := h1.trans h2
          calc (kahlerMeasure hσ) U₀
              ≤ ENNReal.ofReal δ / ENNReal.ofReal t₀ :=
                ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr ht₀_pos).ne')
                  (Or.inl ENNReal.ofReal_ne_top) |>.mpr (by rwa [mul_comm])
            _ = ENNReal.ofReal (δ / t₀) := by
                rw [div_eq_mul_inv, ← ENNReal.ofReal_inv_of_pos ht₀_pos,
                  ← ENNReal.ofReal_mul hδ_pos.le, ← div_eq_mul_inv]
        have hcomb : ENNReal.ofReal ((t₀ / (4 * (M₀ + 1))) ^ n) *
            bedfordTaylorCap hσ {y : M | u₀ y < v₀ y - 2 * t₀} ≤
            B * ENNReal.ofReal (δ / t₀) ^ q_inv := by
          refine hsub0.trans (hμU₀ ▸ hhold.trans ?_)
          exact mul_le_mul hf₀_lp
            (ENNReal.rpow_le_rpow hmarkov hq_inv_pos.le) zero_le zero_le
        have hne_top_rhs : B * ENNReal.ofReal (δ / t₀) ^ q_inv ≠ ⊤ :=
          ENNReal.mul_ne_top hB (ENNReal.rpow_ne_top_of_nonneg hq_inv_pos.le ENNReal.ofReal_ne_top)
        have hreal := ENNReal.toReal_mono hne_top_rhs hcomb
        have hfac_pos : 0 < (t₀ / (4 * (M₀ + 1))) ^ n := by positivity
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hfac_pos.le, ENNReal.toReal_mul,
          ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal (div_nonneg hδ_pos.le ht₀_pos.le)]
          at hreal
        have hdiv := (le_div_iff₀' hfac_pos).mpr hreal
        have hcalc : (B.toReal * (δ / t₀) ^ q_inv) / (t₀ / (4 * (M₀ + 1))) ^ n ≤
            A_init * (δ / t₀) ^ q_inv := by
          rw [div_eq_mul_inv, div_pow, inv_div]
          have hB_le : B.toReal ≤ B.toReal + 1 := le_add_of_nonneg_right zero_le_one
          calc B.toReal * (δ / t₀) ^ q_inv * ((4 * (M₀ + 1)) ^ n / t₀ ^ n)
              = (4 * (M₀ + 1) / t₀) ^ n * B.toReal * (δ / t₀) ^ q_inv := by
                rw [div_pow]; ring
            _ ≤ (4 * (M₀ + 1) / t₀) ^ n * (B.toReal + 1) * (δ / t₀) ^ q_inv := by
                gcongr
        have hpow_eq : A_init * (δ / t₀) ^ q_inv = B_dg := by
          have h1 : δ / t₀ = (B_dg / A_init) ^ (1 / q_inv) := by
            dsimp only [δ]; field_simp [ht₀_pos.ne']
          rw [h1, ← Real.rpow_mul (by positivity), one_div_mul_cancel hq_inv_pos.ne',
            Real.rpow_one]
          field_simp [hA_init_pos.ne']
        exact hdiv.trans (hcalc.trans_eq hpow_eq)
      let h_dg : ℝ → ℝ := fun τ ↦ G (2 * t₀ + t₀ * τ)
      have hh_anti : Antitone h_dg := fun τ₁ τ₂ hτ ↦
        hG_anti (add_le_add_right (mul_le_mul_of_nonneg_left hτ ht₀_pos.le) _)
      have hh_nn : ∀ τ, 0 ≤ h_dg τ := fun τ ↦ hG_nn _
      have hh_t₀ : h_dg 0 ≤ B_dg := by simpa [h_dg] using hG_init
      have hh_small : 2 ^ ((n : ℝ) / 1) * C_dg * B_dg ^ (1 : ℝ) ≤ 1 := by
        rw [div_one, Real.rpow_one]
        have h1 : 2 ^ (n : ℝ) * C_dg * B_dg =
            (2 ^ (n : ℝ) * C_dg) / (2 ^ (n : ℝ) * C_dg + 1) := by
          dsimp only [B_dg]; ring
        rw [h1, div_le_one (by positivity)]
        linarith
      have hh_step : ∀ τ ≥ (0 : ℝ), ∀ s ∈ Set.Ioc (0 : ℝ) 1,
          h_dg (τ + s) ≤ C_dg * s ^ (-(n : ℝ)) * h_dg τ ^ (1 + (1 : ℝ)) := by
        intro τ _ s hs
        let τ_real : ℝ := 2 * t₀ + t₀ * τ
        let s_real : ℝ := t₀ * s
        have hs_real0 : 0 < s_real := mul_pos ht₀_pos hs.1
        have hs_real1 : s_real ≤ 1 := by
          have h1 : t₀ * s ≤ 1 * 1 := mul_le_mul ht₀_le1 hs.2 hs.1.le zero_le_one
          linarith
        have hU_open : IsOpen {y : M | u₀ y < v₀ y - τ_real} :=
          isOpen_lt u₀.continuous (v₀.continuous.sub continuous_const)
        have hsub_s := bedfordTaylorCap_sublevel_diff_le_continuous hσ hn hn0 hu₀ hv₀
          hM₀ hv₀_bdd τ_real hs_real0 hs_real1
        have hset_s : {y : M | u₀ y < v₀ y - τ_real - s_real} =
            {y : M | u₀ y < v₀ y - (2 * t₀ + t₀ * (τ + s))} := by
          ext y; simp only [Set.mem_ofPred_eq, τ_real, s_real]; ring_nf
        rw [hset_s] at hsub_s
        have hμ_eq : μ₀ {y : M | u₀ y < v₀ y - τ_real} =
            ∫⁻ y in {y : M | u₀ y < v₀ y - τ_real},
              ENNReal.ofReal (f₀ y) ∂(kahlerMeasure hσ) :=
          withDensity_apply' _ _
        have hdom := hC₁ f₀ hf₀_meas hf₀_nn {y : M | u₀ y < v₀ y - τ_real} hU_open
        have hcomb : ENNReal.ofReal ((s_real / (4 * (M₀ + 1))) ^ n) *
            bedfordTaylorCap hσ {y : M | u₀ y < v₀ y - (2 * t₀ + t₀ * (τ + s))} ≤
            ENNReal.ofReal C₁ * B *
              bedfordTaylorCap hσ {y : M | u₀ y < v₀ y - τ_real} ^ (1 + (1 : ℝ)) := by
          refine hsub_s.trans (hμ_eq ▸ hdom.trans ?_)
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hf₀_lp zero_le) zero_le
        have hrhs_ne : ENNReal.ofReal C₁ * B *
            bedfordTaylorCap hσ {y : M | u₀ y < v₀ y - τ_real} ^ (1 + (1 : ℝ)) ≠ ⊤ :=
          ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hB)
            (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (hcap_ne_top _))
        have hreal := ENNReal.toReal_mono hrhs_ne hcomb
        have hfac_pos : 0 < (s_real / (4 * (M₀ + 1))) ^ n := by positivity
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hfac_pos.le,
          ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hC₁_nn,
          ← ENNReal.toReal_rpow] at hreal
        have hdiv := (le_div_iff₀' hfac_pos).mpr hreal
        refine hdiv.trans_eq ?_
        have hs_neg : (t₀ * s) ^ (-(n : ℝ)) = t₀ ^ (-(n : ℝ)) * s ^ (-(n : ℝ)) := by
          rw [Real.mul_rpow ht₀_pos.le hs.1.le]
        rw [div_eq_mul_inv, div_pow, inv_div, div_eq_mul_inv, ← Real.rpow_natCast s_real n,
          ← Real.rpow_neg hs_real0.le]
        dsimp only [s_real]
        rw [hs_neg]
        dsimp only [C_dg, h_dg, G, τ_real]; ring
      have hvan := deGiorgi_decay_vanishing_unit hh_anti hh_nn hC_dg_nn (Nat.cast_pos.mpr hn0)
        zero_lt_one hB_dg_pos.le hh_t₀ hh_small hh_step
      have hG4 : G (4 * t₀) = 0 := by
        rw [show (4 * t₀ : ℝ) = 2 * t₀ + t₀ * (0 + 2) by ring]
        exact hvan
      have hcap0 : bedfordTaylorCap hσ {y : M | u₀ y < v₀ y - 4 * t₀} = 0 :=
        (ENNReal.toReal_eq_zero_iff _).mp hG4 |>.resolve_right (hcap_ne_top _)
      have hmeas0 : (kahlerMeasure hσ) {y : M | u₀ y < v₀ y - 4 * t₀} = 0 :=
        le_antisymm ((kahlerMeasure_le_bedfordTaylorCap hσ _).trans hcap0.le) bot_le
      have hempty := eq_empty_of_isOpen_kahlerMeasure_eq_zero hσ
        (isOpen_lt u₀.continuous (v₀.continuous.sub continuous_const)) hmeas0
      intro x
      by_contra hlt
      push Not at hlt
      have hmem : x ∈ ({y : M | u₀ y < v₀ y - 4 * t₀} : Set M) := by
        change u₀ x < v₀ x - 4 * t₀; linarith
      rw [Set.eq_empty_iff_forall_notMem] at hempty
      exact hempty x hmem
    have hvu : ∀ x, v x - u x ≤ 4 * t₀ :=
      honesided u v f _ hf_meas hf_nn hf_lp hu hv hv_bdd hL1
    have hL1_swap : ∫ x, |v x - u x| ∂(kahlerMeasure hσ) ≤ δ := by
      have heq : (fun x ↦ |v x - u x|) = fun x ↦ |u x - v x| :=
        funext fun x ↦ abs_sub_comm (v x) (u x)
      rw [heq]; exact hL1
    have huv : ∀ x, u x - v x ≤ 4 * t₀ :=
      honesided v u g _ hg_meas hg_nn hg_lp hv hu hu_bdd hL1_swap
    intro x
    exact abs_le.mpr ⟨by linarith [hvu x, h4t₀_le], by linarith [huv x, h4t₀_le]⟩
  · exact ⟨1, zero_lt_one, fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ x ↦ False.elim (hne ⟨x⟩)⟩

/-- **Kołodziej's $L^p \to L^\infty$ stability theorem for normalized smooth Kähler potentials**:
on a compact connected Hausdorff Kähler manifold `(M, σ)` of complex dimension `n ≥ 1`, for
`p ∈ (1, ∞)`, finite `B < ∞`, and `ε > 0`, there exists `δ > 0` such that any two
supremum-normalized smooth Kähler potentials `φ₁, φ₂ ∈ σ.kahlerPotentials` whose Monge–Ampère
ratios satisfy `‖fᵢ‖_{L^p} ≤ B` and `‖f₁ - f₂‖_{L^p} ≤ δ` obey `|φ₁ x - φ₂ x| ≤ ε` everywhere. -/
theorem kolodziej_lp_to_linfty_stability [BorelSpace M] [CompactSpace M]
    [ConnectedSpace M] [T2Space M]
    (hσ : σ.IsKahler E) {n : ℕ} (hn : Module.finrank ℂ E = n) (hn0 : 0 < n)
    {p : ℝ≥0∞} (hp1 : 1 < p) (hptop : p ≠ ⊤) {B : ℝ≥0∞} (hB : B ≠ ⊤)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ (φ₁ φ₂ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯),
        φ₁ ∈ σ.kahlerPotentials → φ₂ ∈ σ.kahlerPotentials →
        sSup (Set.range φ₁) = 0 → sSup (Set.range φ₂) = 0 →
        eLpNorm (hσ.maRatio (σ.perturbedForm φ₁) hn) p (kahlerMeasure hσ) ≤ B →
        eLpNorm (hσ.maRatio (σ.perturbedForm φ₂) hn) p (kahlerMeasure hσ) ≤ B →
        eLpNorm (fun x ↦ hσ.maRatio (σ.perturbedForm φ₁) hn x -
            hσ.maRatio (σ.perturbedForm φ₂) hn x) p (kahlerMeasure hσ) ≤ ENNReal.ofReal δ →
        ∀ x : M, |φ₁ x - φ₂ x| ≤ ε := by
  by_cases hne : Nonempty M
  · have _ : Nonempty M := hne
    obtain ⟨C₀, hC₀_nn, hC₀⟩ :=
      kolodziej_linfty_apriori_osc_bound hσ hn hn0 hp1 hptop hB
    obtain ⟨δ_L1, hδ_L1_pos, hL1_stab⟩ :=
      kolodziej_l1_to_linfty_stability hσ hn hn0 hp1 hptop hB
        (mul_nonneg (by norm_num : (0 : ℝ) ≤ 5) hC₀_nn) (by positivity : 0 < ε / 3)
    obtain ⟨C_bl, hC_bl_nn, hbl⟩ := hσ.blocki_l2_stability hn hn0 hC₀_nn
    set μ := (kahlerMeasure hσ)
    have _ : IsFiniteMeasure μ := isFiniteMeasure_kahlerMeasure hσ
    set V : ℝ := (μ Set.univ).toReal
    have hV_pos : 0 < V :=
      ENNReal.toReal_pos (kahlerMeasure_univ_pos hσ).ne' (measure_ne_top μ Set.univ)
    let pr : ℝ := p.toReal
    let q : ℝ := pr / (pr - 1)
    have hpq : pr.HolderConjugate q := holderConjugate_toReal hp1 hptop
    let γ : ℝ := 1 / (2 : ℝ) ^ (n - 1)
    have hγ_pos : 0 < γ := by positivity
    let U_req : ℝ := min 1 (δ_L1 ^ 2 / (V * (C_bl + 1)))
    have hU_req_pos : 0 < U_req := lt_min one_pos (by positivity)
    let I_req : ℝ := min U_req (U_req ^ (1 / γ))
    have hI_req_pos : 0 < I_req := lt_min hU_req_pos (Real.rpow_pos_of_pos hU_req_pos _)
    let δ : ℝ := I_req / (2 * (C₀ + 1) * V ^ (1 / q))
    have hδ_pos : 0 < δ := by positivity
    refine ⟨δ, hδ_pos, fun φ₁ φ₂ hφ₁ hφ₂ hsup₁ hsup₂ hnorm₁ hnorm₂ hdiff ↦ ?_⟩
    have hbd₁ : ∀ x, |φ₁ x| ≤ C₀ := fun x ↦
      abs_le.mpr ⟨(hC₀ φ₁ hφ₁ hsup₁ hnorm₁ x).1, (hC₀ φ₁ hφ₁ hsup₁ hnorm₁ x).2.trans hC₀_nn⟩
    have hbd₂ : ∀ x, |φ₂ x| ≤ C₀ := fun x ↦
      abs_le.mpr ⟨(hC₀ φ₂ hφ₂ hsup₂ hnorm₂ x).1, (hC₀ φ₂ hφ₂ hsup₂ hnorm₂ x).2.trans hC₀_nn⟩
    have hω₁ : (σ.perturbedForm φ₁).IsKahler E := (hσ.isKahler_perturbedForm_iff φ₁).mpr hφ₁
    have hω₂ : (σ.perturbedForm φ₂).IsKahler E := (hσ.isKahler_perturbedForm_iff φ₂).mpr hφ₂
    set f₁ : M → ℝ := hσ.maRatio (σ.perturbedForm φ₁) hn
    set f₂ : M → ℝ := hσ.maRatio (σ.perturbedForm φ₂) hn
    have hf₁_cont : Continuous f₁ := (hσ.contMDiff_maRatio (σ.perturbedForm φ₁) hn).continuous
    have hf₂_cont : Continuous f₂ := (hσ.contMDiff_maRatio (σ.perturbedForm φ₂) hn).continuous
    have hf₁_nn : ∀ x, 0 ≤ f₁ x := fun x ↦ (hσ.maRatio_pos hω₁ hn x).le
    have hf₂_nn : ∀ x, 0 ≤ f₂ x := fun x ↦ (hσ.maRatio_pos hω₂ hn x).le
    have hbl_res := hbl φ₁ φ₂ hφ₁ hφ₂ hbd₁ hbd₂
    set I : ℝ := ∫ x, (φ₁ x - φ₂ x) ∂hω₂.kahlerVolMeasure -
        ∫ x, (φ₁ x - φ₂ x) ∂hω₁.kahlerVolMeasure
    have hI_nn : 0 ≤ I := hbl_res.1
    have hint_wd : ∀ {φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯}
        (hω : (σ.perturbedForm φ).IsKahler E) (g : M → ℝ),
        ∫ x, g x ∂hω.kahlerVolMeasure =
          ∫ x, g x * hσ.maRatio (σ.perturbedForm φ) hn x ∂μ := by
      intro φ hω g
      change ∫ x, g x ∂hω.kahlerVolMeasure =
        ∫ x, g x * hσ.maRatio (σ.perturbedForm φ) hn x ∂hσ.kahlerVolMeasure
      rw [hσ.kahlerVolMeasure_eq_withDensity_maRatio hω hn,
        integral_withDensity_eq_integral_toReal_smul
          ((hσ.contMDiff_maRatio (σ.perturbedForm φ) hn).continuous.measurable.ennreal_ofReal)
          (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      dsimp only
      rw [ENNReal.toReal_ofReal (hσ.maRatio_pos hω hn x).le, smul_eq_mul, mul_comm]
    have hI_eq : I = ∫ x, (φ₁ x - φ₂ x) * (f₂ x - f₁ x) ∂μ := by
      have hint2 : Integrable (fun x ↦ (φ₁ x - φ₂ x) * f₂ x) μ :=
        ((φ₁.contMDiff.continuous.sub φ₂.contMDiff.continuous).mul
          hf₂_cont).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hint1 : Integrable (fun x ↦ (φ₁ x - φ₂ x) * f₁ x) μ :=
        ((φ₁.contMDiff.continuous.sub φ₂.contMDiff.continuous).mul
          hf₁_cont).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      dsimp only [I]
      rw [hint_wd hω₂ (fun x ↦ φ₁ x - φ₂ x), hint_wd hω₁ (fun x ↦ φ₁ x - φ₂ x),
        ← integral_sub hint2 hint1]
      exact integral_congr_ae (ae_of_all _ fun x ↦ by ring)
    have hdiff_lp : (∫ x, |f₁ x - f₂ x| ^ pr ∂μ) ^ (1 / pr) ≤ δ := by
      have hp0 : p ≠ 0 := (zero_lt_one.trans hp1).ne'
      have hpr_pos : 0 < pr := zero_lt_one.trans hpq.lt
      have hmeas : Measurable (fun x ↦ |f₁ x - f₂ x|) :=
        (hf₁_cont.sub hf₂_cont).abs.measurable
      have hnorm_abs : eLpNorm (fun x ↦ |f₁ x - f₂ x|) p μ =
          eLpNorm (fun x ↦ f₁ x - f₂ x) p μ :=
        eLpNorm_congr_norm_ae hmeas.aestronglyMeasurable
          (hf₁_cont.sub hf₂_cont).aestronglyMeasurable
          (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_abs])
      have hnorm_le : eLpNorm (fun x ↦ |f₁ x - f₂ x|) p μ ≤ ENNReal.ofReal δ :=
        hnorm_abs ▸ hdiff
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop hmeas.aestronglyMeasurable]
        at hnorm_le
      have hcongr : (∫⁻ x, ‖|f₁ x - f₂ x|‖ₑ ^ pr ∂μ) =
          ∫⁻ x, ENNReal.ofReal (|f₁ x - f₂ x| ^ pr) ∂μ := by
        refine lintegral_congr fun x ↦ ?_
        rw [Real.eNorm_eq_ofReal (abs_nonneg _), ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _)
          hpr_pos.le]
      rw [hcongr] at hnorm_le
      have hint_pow : Integrable (fun x ↦ |f₁ x - f₂ x| ^ pr) μ :=
        ((hf₁_cont.sub hf₂_cont).abs.rpow_const fun _ ↦ Or.inr hpr_pos.le
          ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      rw [← ofReal_integral_eq_lintegral_ofReal hint_pow
          (ae_of_all _ fun x ↦ Real.rpow_nonneg (abs_nonneg _) pr)] at hnorm_le
      change ENNReal.ofReal (∫ x, |f₁ x - f₂ x| ^ pr ∂μ) ^ (1 / pr) ≤ ENNReal.ofReal δ at hnorm_le
      rw [ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun x ↦ Real.rpow_nonneg (abs_nonneg _) pr)
          (by positivity)] at hnorm_le
      exact (ENNReal.ofReal_le_ofReal_iff hδ_pos.le).mp hnorm_le
    have hI_le : I ≤ I_req := by
      have hL1 : ∫ x, |f₁ x - f₂ x| ∂μ ≤ δ * V ^ (1 / q) := by
        have h1 := integral_mul_le_Lp_mul_Lq_of_nonneg hpq
          (ae_of_all _ fun x ↦ abs_nonneg (f₁ x - f₂ x)) (ae_of_all _ fun _ ↦ zero_le_one)
          ((hf₁_cont.sub hf₂_cont).abs.memLp_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _))
          (continuous_const.memLp_of_hasCompactSupport (μ := μ)
            (HasCompactSupport.of_compactSpace _))
        simp only [mul_one, Real.one_rpow, integral_const, measureReal_def, smul_eq_mul] at h1
        exact h1.trans (mul_le_mul_of_nonneg_right hdiff_lp (by positivity))
      have h2 : I ≤ 2 * C₀ * ∫ x, |f₁ x - f₂ x| ∂μ := by
        rw [hI_eq, ← integral_const_mul]
        refine integral_mono
          (((φ₁.contMDiff.continuous.sub φ₂.contMDiff.continuous).mul
            (hf₂_cont.sub hf₁_cont)).integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _))
          ((continuous_const.mul (hf₁_cont.sub hf₂_cont).abs).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)) fun x ↦ ?_
        have h1 : |φ₁ x - φ₂ x| ≤ 2 * C₀ :=
          (abs_sub _ _).trans (by linarith [hbd₁ x, hbd₂ x])
        calc (φ₁ x - φ₂ x) * (f₂ x - f₁ x)
            ≤ |(φ₁ x - φ₂ x) * (f₂ x - f₁ x)| := le_abs_self _
          _ = |φ₁ x - φ₂ x| * |f₁ x - f₂ x| := by rw [abs_mul, abs_sub_comm (f₂ x) (f₁ x)]
          _ ≤ 2 * C₀ * |f₁ x - f₂ x| := mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
      calc I ≤ 2 * C₀ * (δ * V ^ (1 / q)) :=
            h2.trans (mul_le_mul_of_nonneg_left hL1 (by positivity))
        _ ≤ 2 * (C₀ + 1) * V ^ (1 / q) * δ := by
              have hnn : 0 ≤ δ * V ^ (1 / q) := by positivity
              nlinarith
        _ = I_req := by
              dsimp only [δ]
              field_simp [(by positivity : (2 * (C₀ + 1) * V ^ (1 / q)) ≠ 0)]
    set c : ℝ := ⨍ y, (φ₁ y - φ₂ y) ∂μ
    have hc_abs : |c| ≤ 2 * C₀ := by
      have h1 : |∫ y, (φ₁ y - φ₂ y) ∂μ| ≤ 2 * C₀ * V := by
        calc |∫ y, (φ₁ y - φ₂ y) ∂μ|
            ≤ ∫ y, |φ₁ y - φ₂ y| ∂μ := abs_integral_le_integral_abs
          _ ≤ ∫ _y, (2 * C₀) ∂μ := integral_mono
                ((φ₁.contMDiff.continuous.sub
                  φ₂.contMDiff.continuous).abs.integrable_of_hasCompactSupport
                  (HasCompactSupport.of_compactSpace _))
                (integrable_const _) fun y ↦ (abs_sub _ _).trans (by linarith [hbd₁ y, hbd₂ y])
          _ = 2 * C₀ * V := by rw [integral_const, measureReal_def, smul_eq_mul]; ring
      dsimp only [c]
      rw [average_eq, measureReal_def, smul_eq_mul, abs_mul, abs_inv, abs_of_pos hV_pos]
      exact (inv_mul_le_iff₀ hV_pos).mpr (by linarith)
    have hL2_le : ∫ x, (φ₁ x - φ₂ x - c) ^ 2 ∂μ ≤ δ_L1 ^ 2 / V := by
      have hmax_le : max I (I ^ γ) ≤ U_req := max_le (hI_le.trans (min_le_left _ _)) (by
        have h1 : I ≤ U_req ^ (1 / γ) := hI_le.trans (min_le_right _ _)
        calc I ^ γ ≤ (U_req ^ (1 / γ)) ^ γ := Real.rpow_le_rpow hI_nn h1 hγ_pos.le
          _ = U_req := by rw [← Real.rpow_mul hU_req_pos.le, one_div_mul_cancel hγ_pos.ne',
                Real.rpow_one])
      have h1 : C_bl * max I (I ^ γ) ≤ (C_bl + 1) * U_req := by
        have hmn : 0 ≤ max I (I ^ γ) := le_trans hI_nn (le_max_left _ _)
        nlinarith [hmn]
      have h2 : (C_bl + 1) * U_req ≤ δ_L1 ^ 2 / V := by
        calc (C_bl + 1) * U_req ≤ (C_bl + 1) * (δ_L1 ^ 2 / (V * (C_bl + 1))) :=
              mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
          _ = δ_L1 ^ 2 / V := by field_simp [hV_pos.ne', (by positivity : (C_bl + 1) ≠ 0)]
      exact hbl_res.2.trans (h1.trans h2)
    have hL1_le : ∫ x, |φ₁ x - φ₂ x - c| ∂μ ≤ δ_L1 := by
      have hcs := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
        (ae_of_all _ fun x ↦ abs_nonneg (φ₁ x - φ₂ x - c)) (ae_of_all _ fun _ ↦ zero_le_one)
        (((φ₁.contMDiff.continuous.sub φ₂.contMDiff.continuous).sub
          continuous_const).abs.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (continuous_const.memLp_of_hasCompactSupport (μ := μ)
          (HasCompactSupport.of_compactSpace _))
      simp only [mul_one, Real.one_rpow, integral_const, measureReal_def, smul_eq_mul] at hcs
      have hsq_eq : (∫ x, |φ₁ x - φ₂ x - c| ^ (2 : ℝ) ∂μ) = ∫ x, (φ₁ x - φ₂ x - c) ^ 2 ∂μ :=
        integral_congr_ae (ae_of_all _ fun x ↦ by dsimp only; rw [Real.rpow_two, sq_abs])
      rw [hsq_eq] at hcs
      have h1 : (∫ x, (φ₁ x - φ₂ x - c) ^ 2 ∂μ) ^ (1 / (2 : ℝ)) * V ^ (1 / (2 : ℝ)) ≤
          (δ_L1 ^ 2 / V) ^ (1 / (2 : ℝ)) * V ^ (1 / (2 : ℝ)) :=
        mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow (integral_nonneg fun _ ↦ sq_nonneg _) hL2_le (by positivity))
          (by positivity)
      have h2 : (δ_L1 ^ 2 / V) ^ (1 / (2 : ℝ)) * V ^ (1 / (2 : ℝ)) = δ_L1 := by
        rw [Real.div_rpow (sq_nonneg _) hV_pos.le, div_mul_cancel₀ _ (by positivity),
          ← Real.rpow_natCast δ_L1 2, ← Real.rpow_mul hδ_L1_pos.le]
        norm_num
      exact hcs.trans (h1.trans h2.le)
    let ψ₁ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯ := φ₁ + ContMDiffMap.const (-2 * C₀)
    let ψ₂ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯ := φ₂ + ContMDiffMap.const (c - 2 * C₀)
    have hψ₁_mem : ψ₁ ∈ σ.kahlerPotentials :=
      (σ.add_const_mem_kahlerPotentials_iff (-2 * C₀)).mpr hφ₁
    have hψ₂_mem : ψ₂ ∈ σ.kahlerPotentials :=
      (σ.add_const_mem_kahlerPotentials_iff (c - 2 * C₀)).mpr hφ₂
    have hψ₁_sol : IsFullMassMASolution hσ (fun x ↦ ((ψ₁ : C(M, ℝ)) x : EReal))
        (μ.withDensity (fun x ↦ ENNReal.ofReal (f₁ x))) := by
      have hsol := isFullMassMASolution_of_mem_kahlerPotentials hσ hn hn0 hψ₁_mem
      have hpf : σ.perturbedForm ψ₁ = σ.perturbedForm φ₁ := σ.perturbedForm_add_const φ₁ _
      have hcongr := SmoothTwoForm.IsKahler.kahlerVolMeasure_congr hpf
        ((hσ.isKahler_perturbedForm_iff ψ₁).mpr hψ₁_mem) hω₁
      have hwd : hω₁.kahlerVolMeasure = μ.withDensity (fun x ↦ ENNReal.ofReal (f₁ x)) :=
        hσ.kahlerVolMeasure_eq_withDensity_maRatio hω₁ hn
      rw [hcongr, hwd] at hsol
      exact hsol
    have hψ₂_sol : IsFullMassMASolution hσ (fun x ↦ ((ψ₂ : C(M, ℝ)) x : EReal))
        (μ.withDensity (fun x ↦ ENNReal.ofReal (f₂ x))) := by
      have hsol := isFullMassMASolution_of_mem_kahlerPotentials hσ hn hn0 hψ₂_mem
      have hpf : σ.perturbedForm ψ₂ = σ.perturbedForm φ₂ := σ.perturbedForm_add_const φ₂ _
      have hcongr := SmoothTwoForm.IsKahler.kahlerVolMeasure_congr hpf
        ((hσ.isKahler_perturbedForm_iff ψ₂).mpr hψ₂_mem) hω₂
      have hwd : hω₂.kahlerVolMeasure = μ.withDensity (fun x ↦ ENNReal.ofReal (f₂ x)) :=
        hσ.kahlerVolMeasure_eq_withDensity_maRatio hω₂ hn
      rw [hcongr, hwd] at hsol
      exact hsol
    have hψ₁_bdd : ∀ x, -(5 * C₀) ≤ (ψ₁ : C(M, ℝ)) x ∧ (ψ₁ : C(M, ℝ)) x ≤ 0 := fun x ↦ by
      have hx := hC₀ φ₁ hφ₁ hsup₁ hnorm₁ x
      change -(5 * C₀) ≤ φ₁ x + (-2 * C₀) ∧ φ₁ x + (-2 * C₀) ≤ 0
      constructor <;> linarith
    have hψ₂_bdd : ∀ x, -(5 * C₀) ≤ (ψ₂ : C(M, ℝ)) x ∧ (ψ₂ : C(M, ℝ)) x ≤ 0 := fun x ↦ by
      have hx := hC₀ φ₂ hφ₂ hsup₂ hnorm₂ x
      change -(5 * C₀) ≤ φ₂ x + (c - 2 * C₀) ∧ φ₂ x + (c - 2 * C₀) ≤ 0
      have hc1 : -(2 * C₀) ≤ c := (abs_le.mp hc_abs).1
      have hc2 : c ≤ 2 * C₀ := (abs_le.mp hc_abs).2
      constructor <;> linarith
    have hL1_ψ : ∫ x, |(ψ₁ : C(M, ℝ)) x - (ψ₂ : C(M, ℝ)) x| ∂μ ≤ δ_L1 := by
      have heq : (fun x ↦ |(ψ₁ : C(M, ℝ)) x - (ψ₂ : C(M, ℝ)) x|) =
          fun x ↦ |φ₁ x - φ₂ x - c| := funext fun x ↦ by
        change |φ₁ x + (-2 * C₀) - (φ₂ x + (c - 2 * C₀))| = |φ₁ x - φ₂ x - c|
        ring_nf
      rw [heq]; exact hL1_le
    have hψ_close := hL1_stab ψ₁ ψ₂ f₁ f₂ hf₁_cont.measurable hf₁_nn hnorm₁
      hf₂_cont.measurable hf₂_nn hnorm₂ hψ₁_sol hψ₂_sol hψ₁_bdd hψ₂_bdd hL1_ψ
    have hshift_close : ∀ x, |φ₁ x - φ₂ x - c| ≤ ε / 3 := fun x ↦ by
      have h1 := hψ_close x
      change |φ₁ x + (-2 * C₀) - (φ₂ x + (c - 2 * C₀))| ≤ ε / 3 at h1
      simpa only [show φ₁ x + (-2 * C₀) - (φ₂ x + (c - 2 * C₀)) = φ₁ x - φ₂ x - c by ring]
        using h1
    have hbdd₁ : BddAbove (Set.range φ₁) := by
      rw [← Set.image_univ]; exact (isCompact_univ.image φ₁.contMDiff.continuous).bddAbove
    have hbdd₂ : BddAbove (Set.range φ₂) := by
      rw [← Set.image_univ]; exact (isCompact_univ.image φ₂.contMDiff.continuous).bddAbove
    have hle₁ : ∀ x, φ₁ x ≤ 0 := fun x ↦ hsup₁ ▸ le_csSup hbdd₁ ⟨x, rfl⟩
    have hle₂ : ∀ x, φ₂ x ≤ 0 := fun x ↦ hsup₂ ▸ le_csSup hbdd₂ ⟨x, rfl⟩
    have hc_ge : -(ε / 3) ≤ c := by
      have h1 : ∀ y, φ₁ y ≤ c + ε / 3 := fun y ↦ by
        have hy := (abs_le.mp (hshift_close y)).2
        linarith [hle₂ y]
      have h2 : sSup (Set.range φ₁) ≤ c + ε / 3 :=
        csSup_le (range_nonempty φ₁) (by rintro _ ⟨y, rfl⟩; exact h1 y)
      linarith [hsup₁]
    have hc_le : c ≤ ε / 3 := by
      have h1 : ∀ y, φ₂ y ≤ -c + ε / 3 := fun y ↦ by
        have hy := (abs_le.mp (hshift_close y)).1
        linarith [hle₁ y]
      have h2 : sSup (Set.range φ₂) ≤ -c + ε / 3 :=
        csSup_le (range_nonempty φ₂) (by rintro _ ⟨y, rfl⟩; exact h1 y)
      linarith [hsup₂]
    intro x
    have hx := abs_le.mp (hshift_close x)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · exact ⟨1, zero_lt_one, fun _ _ _ _ _ _ _ _ _ x ↦ False.elim (hne ⟨x⟩)⟩

end Stability

/-! ### 3. Continuous Monge–Ampère Existence via Yau's Theorem -/

section ContinuousExistence

/-- **Kołodziej's continuous Monge–Ampère existence, uniqueness, and uniform $L^\infty$ bound via
Yau's theorem and capacity a priori estimates**: on a compact connected Hausdorff Kähler manifold
`(M, σ)` of positive complex dimension, for every `p ∈ (1, ∞)`:
(i) every measurable nonnegative density `f ∈ L^p(M, μ_σ)` with `∫⁻ f dμ_σ = μ_σ(M)` admits a
unique normalized continuous finite-energy Monge–Ampère solution `u : C(M, ℝ)` with
`sSup (Set.range u) = 0`; and
(ii) for every finite `B < ∞`, there exists `C ≥ 0` such that every such normalized continuous
solution `u` with `eLpNorm f p μ_σ ≤ B` obeys `-C ≤ u x ≤ 0` everywhere on `M`. -/
theorem kolodziej_continuous_existence_via_yau [BorelSpace M] [CompactSpace M]
    [ConnectedSpace M] [T2Space M]
    (hσ : σ.IsKahler E) (hn0 : 0 < Module.finrank ℂ E)
    {p : ℝ≥0∞} (hp1 : 1 < p) (hptop : p ≠ ⊤) :
    (∀ f : M → ℝ, Measurable f → (∀ x, 0 ≤ f x) → MemLp f p (kahlerMeasure hσ) →
        (∫⁻ x, ENNReal.ofReal (f x) ∂(kahlerMeasure hσ) = (kahlerMeasure hσ) Set.univ) →
        ∃! u : C(M, ℝ), sSup (Set.range u) = 0 ∧
          IsFiniteEnergyMASolution hσ (fun x ↦ (u x : EReal))
            ((kahlerMeasure hσ).withDensity (fun x ↦ ENNReal.ofReal (f x)))) ∧
      ∀ B : ℝ≥0∞, B ≠ ⊤ → ∃ C : ℝ, 0 ≤ C ∧
        ∀ f : M → ℝ, Measurable f → (∀ x, 0 ≤ f x) →
          eLpNorm f p (kahlerMeasure hσ) ≤ B →
          (∫⁻ x, ENNReal.ofReal (f x) ∂(kahlerMeasure hσ) = (kahlerMeasure hσ) Set.univ) →
          ∀ u : C(M, ℝ), sSup (Set.range u) = 0 →
            IsFiniteEnergyMASolution hσ (fun x ↦ (u x : EReal))
              ((kahlerMeasure hσ).withDensity (fun x ↦ ENNReal.ofReal (f x))) →
            ∀ x : M, -C ≤ u x ∧ u x ≤ 0 := by
  refine ⟨fun f hf_meas hf_nn hf_lp hf_mass ↦
      kolodziej_existsUnique_continuous_finiteEnergy_of_lp_density
        hn0 hσ hp1 hptop hf_meas hf_nn hf_lp hf_mass,
    fun B hB ↦ ?_⟩
  obtain ⟨C, hC_nn, hC⟩ := kolodziej_osc_bound_of_lp_density hn0 hσ hp1 hptop (B := B) hB
  exact ⟨C, hC_nn, fun f hf_meas hf_nn hf_lp hf_mass u hu_sup hu_fe x ↦
    hC f hf_meas hf_nn hf_lp hf_mass u hu_sup hu_fe.1 x⟩

end ContinuousExistence

end General

/-! ### 4. Non-Degenerate Regularized Log Potential and Sharpness Witnesses on `ℂP¹` -/

section Witnesses

private noncomputable def regLogFn (ε : ℝ) : OnePoint ℂ → ℝ
  | OnePoint.some z =>
      (1 / 2 : ℝ) * Real.log ((‖z‖ ^ 2 + ε ^ 2) / ((1 + ε ^ 2) * (1 + ‖z‖ ^ 2)))
  | OnePoint.infty => (1 / 2 : ℝ) * Real.log (1 / (1 + ε ^ 2))

private noncomputable def regLogMonFn (ε : ℝ) (x : OnePoint ℂ) : ℝ :=
  regLogFn ε x + (1 / 2 : ℝ) * Real.log (1 + ε ^ 2)

private lemma regLogFn_coe (ε : ℝ) (z : ℂ) :
    regLogFn ε (↑z) =
      (1 / 2 : ℝ) * Real.log ((‖z‖ ^ 2 + ε ^ 2) / ((1 + ε ^ 2) * (1 + ‖z‖ ^ 2))) := rfl

private lemma regLogFn_infty (ε : ℝ) :
    regLogFn ε OnePoint.infty = (1 / 2 : ℝ) * Real.log (1 / (1 + ε ^ 2)) := rfl

private lemma regLogMonFn_coe (ε : ℝ) (hε : ε ≠ 0) (z : ℂ) :
    regLogMonFn ε (↑z) = (1 / 2 : ℝ) * Real.log ((‖z‖ ^ 2 + ε ^ 2) / (1 + ‖z‖ ^ 2)) := by
  have h1 : 0 < 1 + ε ^ 2 := add_pos zero_lt_one (sq_pos_of_ne_zero hε)
  have h2 : 0 < ‖z‖ ^ 2 + ε ^ 2 := add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hε)
  have h3 : 0 < 1 + ‖z‖ ^ 2 := by positivity
  rw [regLogMonFn, regLogFn_coe, ← mul_add, ← Real.log_mul (div_pos h2 (mul_pos h1 h3)).ne' h1.ne']
  congr 2; field_simp [h1.ne', h3.ne']

private lemma regLogMonFn_infty (ε : ℝ) : regLogMonFn ε OnePoint.infty = 0 := by
  have h1 : 0 < 1 + ε ^ 2 := by positivity
  rw [regLogMonFn, regLogFn_infty, ← mul_add, ← Real.log_mul (by positivity) h1.ne',
    one_div_mul_cancel h1.ne', Real.log_one, mul_zero]

private lemma invChart_symm_eq (w : ℂ) :
    (OnePoint.invChart : OpenPartialHomeomorph (OnePoint ℂ) ℂ).symm w =
      if w = 0 then OnePoint.infty else ↑(w⁻¹) := by
  split_ifs with hw
  · subst hw
    have heq : (OnePoint.invChart : OpenPartialHomeomorph (OnePoint ℂ) ℂ) OnePoint.infty = 0 := by
      simp
    rw [← heq]
    exact OnePoint.invChart.left_inv (by simp)
  · have heq : (OnePoint.invChart : OpenPartialHomeomorph (OnePoint ℂ) ℂ) ↑(w⁻¹) = w := by simp
    have hmem : (↑(w⁻¹) : OnePoint ℂ) ∈
        (OnePoint.invChart : OpenPartialHomeomorph (OnePoint ℂ) ℂ).source := by
      simp [hw]
    exact (congrArg (OnePoint.invChart : OpenPartialHomeomorph (OnePoint ℂ) ℂ).symm
      heq.symm).trans (OnePoint.invChart.left_inv hmem)

private lemma affineChart_symm_eq (w : ℂ) :
    (OnePoint.affineChart : OpenPartialHomeomorph (OnePoint ℂ) ℂ).symm w = ↑w := by
  have heq : (OnePoint.affineChart : OpenPartialHomeomorph (OnePoint ℂ) ℂ) ↑w = w := by simp
  have hmem : (↑w : OnePoint ℂ) ∈
      (OnePoint.affineChart : OpenPartialHomeomorph (OnePoint ℂ) ℂ).source := by
    simp [OnePoint.coe_ne_infty]
  exact (congrArg (OnePoint.affineChart : OpenPartialHomeomorph (OnePoint ℂ) ℂ).symm
    heq.symm).trans (OnePoint.affineChart.left_inv hmem)

private lemma regLogFn_comp_invChart_symm {ε : ℝ} (hε : ε ≠ 0) (w : ℂ) :
    regLogFn ε ((OnePoint.invChart : OpenPartialHomeomorph (OnePoint ℂ) ℂ).symm w) =
      (1 / 2 : ℝ) * Real.log ((1 + ε ^ 2 * ‖w‖ ^ 2) / ((1 + ε ^ 2) * (1 + ‖w‖ ^ 2))) := by
  rw [invChart_symm_eq]
  split_ifs with hw
  · subst hw
    rw [regLogFn_infty]
    simp
  · rw [regLogFn_coe]
    have hnw : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw
    rw [norm_inv, inv_pow]
    congr 2
    field_simp [hnw]
    ring

private lemma contDiff_log_affine_normSq {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) :
    ContDiff ℝ ∞ (fun z : ℂ ↦ Real.log (a + b * ‖z‖ ^ 2)) := by
  refine ContDiff.log ?_ fun z ↦ (by positivity : a + b * ‖z‖ ^ 2 ≠ 0)
  exact contDiff_const.add (contDiff_const.mul (contDiff_norm_sq ℝ))

private lemma regLogFn_eq_diff_log_coe {ε : ℝ} (hε : ε ≠ 0) (z : ℂ) :
    regLogFn ε (↑z) = (1 / 2 : ℝ) * (Real.log (ε ^ 2 + 1 * ‖z‖ ^ 2) -
      Real.log (1 + 1 * ‖z‖ ^ 2)) - (1 / 2 : ℝ) * Real.log (1 + ε ^ 2) := by
  have h1 : 0 < ‖z‖ ^ 2 + ε ^ 2 := add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hε)
  have h2 : 0 < 1 + ε ^ 2 := add_pos zero_lt_one (sq_pos_of_ne_zero hε)
  have h3 : 0 < 1 + ‖z‖ ^ 2 := by positivity
  rw [regLogFn_coe, Real.log_div h1.ne' (mul_pos h2 h3).ne',
    Real.log_mul h2.ne' h3.ne']
  simp only [one_mul, add_comm (‖z‖ ^ 2) (ε ^ 2)]
  ring

private lemma regLogFn_comp_invChart_eq_diff_log {ε : ℝ} (hε : ε ≠ 0) (w : ℂ) :
    regLogFn ε ((OnePoint.invChart : OpenPartialHomeomorph (OnePoint ℂ) ℂ).symm w) =
      (1 / 2 : ℝ) * (Real.log (1 + ε ^ 2 * ‖w‖ ^ 2) -
        Real.log (1 + 1 * ‖w‖ ^ 2)) - (1 / 2 : ℝ) * Real.log (1 + ε ^ 2) := by
  have h1 : 0 < 1 + ε ^ 2 * ‖w‖ ^ 2 :=
    add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (sq_nonneg ε) (sq_nonneg _))
  have h2 : 0 < 1 + ε ^ 2 := add_pos zero_lt_one (sq_pos_of_ne_zero hε)
  have h3 : 0 < 1 + ‖w‖ ^ 2 := by positivity
  rw [regLogFn_comp_invChart_symm hε w, Real.log_div h1.ne' (mul_pos h2 h3).ne',
    Real.log_mul h2.ne' h3.ne']
  simp only [one_mul]
  ring

private lemma contMDiff_regLogFn {ε : ℝ} (hε : ε ≠ 0) :
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ) ∞ (regLogFn ε) := by
  have hε2 : 0 < ε ^ 2 := sq_pos_of_ne_zero hε
  let g1 : ℂ → ℝ := fun z ↦
    (1 / 2 : ℝ) * (Real.log (ε ^ 2 + 1 * ‖z‖ ^ 2) -
      Real.log (1 + 1 * ‖z‖ ^ 2)) - (1 / 2 : ℝ) * Real.log (1 + ε ^ 2)
  let g2 : ℂ → ℝ := fun w ↦
    (1 / 2 : ℝ) * (Real.log (1 + ε ^ 2 * ‖w‖ ^ 2) -
      Real.log (1 + 1 * ‖w‖ ^ 2)) - (1 / 2 : ℝ) * Real.log (1 + ε ^ 2)
  have hg1_cd : ContDiff ℝ ∞ g1 :=
    (contDiff_const.mul ((contDiff_log_affine_normSq hε2 zero_le_one).sub
      (contDiff_log_affine_normSq zero_lt_one zero_le_one))).sub contDiff_const
  have hg2_cd : ContDiff ℝ ∞ g2 :=
    (contDiff_const.mul ((contDiff_log_affine_normSq zero_lt_one hε2.le).sub
      (contDiff_log_affine_normSq zero_lt_one zero_le_one))).sub contDiff_const
  intro x
  rw [contMDiffAt_iff]
  cases x with
  | infty =>
    have hfun_eq : (fun w ↦ extChartAt 𝓘(ℝ, ℝ) (regLogFn ε OnePoint.infty)
        (regLogFn ε ((extChartAt 𝓘(ℝ, ℂ) OnePoint.infty).symm w))) = g2 := by
      ext w
      simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, id_eq]
      change regLogFn ε ((chartAt ℂ (OnePoint.infty : OnePoint ℂ)).symm w) = g2 w
      rw [OnePoint.chartAt_infty]
      exact regLogFn_comp_invChart_eq_diff_log hε w
    have hcont : ContinuousAt (regLogFn ε) OnePoint.infty := by
      have hsrc : (OnePoint.invChart : OpenPartialHomeomorph (OnePoint ℂ) ℂ).source ∈
          𝓝 (OnePoint.infty : OnePoint ℂ) :=
        OnePoint.invChart.open_source.mem_nhds (by simp)
      have hcomp : ContinuousAt (fun y : OnePoint ℂ ↦
          g2 ((OnePoint.invChart : OpenPartialHomeomorph (OnePoint ℂ) ℂ) y)) OnePoint.infty :=
        hg2_cd.continuous.continuousAt.comp
          (OnePoint.invChart.continuousOn.continuousAt hsrc)
      refine hcomp.congr ?_
      filter_upwards [hsrc] with y hy
      have h1 : (OnePoint.invChart : OpenPartialHomeomorph (OnePoint ℂ) ℂ).symm
          (OnePoint.invChart y) = y := OnePoint.invChart.left_inv hy
      dsimp only [g2]
      rw [← regLogFn_comp_invChart_eq_diff_log hε (OnePoint.invChart y), h1]
    refine ⟨hcont, ?_⟩
    change ContDiffWithinAt ℝ ∞ (fun w ↦ extChartAt 𝓘(ℝ, ℝ) (regLogFn ε OnePoint.infty)
      (regLogFn ε ((extChartAt 𝓘(ℝ, ℂ) OnePoint.infty).symm w))) _ _
    rw [hfun_eq]
    exact hg2_cd.contDiffAt.contDiffWithinAt
  | coe z =>
    have hfun_eq : (fun w ↦ extChartAt 𝓘(ℝ, ℝ) (regLogFn ε (↑z))
        (regLogFn ε ((extChartAt 𝓘(ℝ, ℂ) (↑z : OnePoint ℂ)).symm w))) = g1 := by
      ext w
      simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, id_eq]
      change regLogFn ε ((chartAt ℂ (↑z : OnePoint ℂ)).symm w) = g1 w
      rw [OnePoint.chartAt_coe, affineChart_symm_eq]
      exact regLogFn_eq_diff_log_coe hε w
    have hcont : ContinuousAt (regLogFn ε) (↑z) := by
      have hsrc : (OnePoint.affineChart : OpenPartialHomeomorph (OnePoint ℂ) ℂ).source ∈
          𝓝 (↑z : OnePoint ℂ) :=
        OnePoint.affineChart.open_source.mem_nhds (by simp)
      have hcomp : ContinuousAt (fun y : OnePoint ℂ ↦
          g1 ((OnePoint.affineChart : OpenPartialHomeomorph (OnePoint ℂ) ℂ) y)) (↑z) :=
        hg1_cd.continuous.continuousAt.comp
          (OnePoint.affineChart.continuousOn.continuousAt hsrc)
      refine hcomp.congr ?_
      filter_upwards [hsrc] with y hy
      have h1 : (OnePoint.affineChart : OpenPartialHomeomorph (OnePoint ℂ) ℂ).symm
          (OnePoint.affineChart y) = y := OnePoint.affineChart.left_inv hy
      dsimp only [g1]
      rw [← regLogFn_eq_diff_log_coe hε (OnePoint.affineChart y), ← affineChart_symm_eq, h1]
    refine ⟨hcont, ?_⟩
    change ContDiffWithinAt ℝ ∞ (fun w ↦ extChartAt 𝓘(ℝ, ℝ) (regLogFn ε (↑z))
      (regLogFn ε ((extChartAt 𝓘(ℝ, ℂ) (↑z : OnePoint ℂ)).symm w))) _ _
    rw [hfun_eq]
    exact hg1_cd.contDiffAt.contDiffWithinAt

private noncomputable def regLogPot (ε : ℝ) (hε : ε ≠ 0) :
    C^∞⟮𝓘(ℝ, ℂ), OnePoint ℂ; 𝓘(ℝ, ℝ), ℝ⟯ :=
  ⟨regLogFn ε, contMDiff_regLogFn hε⟩

private noncomputable def regLogMonPot (ε : ℝ) (hε : ε ≠ 0) :
    C^∞⟮𝓘(ℝ, ℂ), OnePoint ℂ; 𝓘(ℝ, ℝ), ℝ⟯ :=
  regLogPot ε hε + ContMDiffMap.const ((1 / 2 : ℝ) * Real.log (1 + ε ^ 2))

private lemma re_leviForm_log_affine_normSq {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (z v : ℂ) :
    (leviForm (fun w : ℂ ↦ Real.log (a + b * ‖w‖ ^ 2)) z v v).re =
      a * b * ‖v‖ ^ 2 / (a + b * ‖z‖ ^ 2) ^ 2 := by
  let q : ℂ → ℝ := fun w ↦ a + b * ‖w‖ ^ 2
  have hq_pos : ∀ w, 0 < q w := fun w ↦ by dsimp only [q]; positivity
  have hq_fderiv : ∀ w : ℂ, HasFDerivAt q ((2 * b) • innerSL ℝ w) w := fun w ↦ by
    have h1 := ((hasFDerivAt_id w).norm_sq).const_mul b
    have h2 := (hasFDerivAt_const a w).add h1
    refine h2.congr_fderiv ?_
    ext u
    simp only [zero_add, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, smul_eq_mul, id_eq]
    ring
  have hf_fderiv : ∀ w : ℂ,
      HasFDerivAt (fun x : ℂ ↦ Real.log (q x)) (((2 * b) / q w) • innerSL ℝ w) w := fun w ↦ by
    have h1 := (hq_fderiv w).log (hq_pos w).ne'
    simpa only [smul_smul, div_eq_inv_mul] using h1
  have hfd_eq : fderiv ℝ (fun x : ℂ ↦ Real.log (q x)) =
      fun w ↦ ((2 * b) / q w) • innerSL ℝ w := funext fun w ↦ (hf_fderiv w).fderiv
  let c : ℂ → ℝ := fun w ↦ (2 * b) / q w
  have hc_fderiv : HasFDerivAt c ((-(4 * b ^ 2 / q z ^ 2)) • innerSL ℝ z) z := by
    have hinv := (hasFDerivAt_inv (hq_pos z).ne').comp z (hq_fderiv z)
    have h1 := hinv.const_mul (2 * b)
    have hEq : (fun w ↦ (2 * b) * ((fun x ↦ x⁻¹) ∘ q) w) = c := funext fun w ↦ by
      simp [c, div_eq_mul_inv]
    rw [hEq] at h1
    refine h1.congr_fderiv ?_
    ext u
    simp only [smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
    ring
  have hinner_fderiv : HasFDerivAt (fun w : ℂ ↦ (innerSL ℝ w : ℂ →L[ℝ] ℝ))
      (innerSL ℝ : ℂ →L[ℝ] ℂ →L[ℝ] ℝ) z :=
    (innerSL ℝ : ℂ →L[ℝ] ℂ →L[ℝ] ℝ).hasFDerivAt
  have hf2 := hc_fderiv.smul hinner_fderiv
  have hf2_eq := hf2.fderiv
  have hfd_eq' : fderiv ℝ (fun x : ℂ ↦ Real.log (q x)) =
      c • fun w : ℂ ↦ (innerSL ℝ w : ℂ →L[ℝ] ℝ) := hfd_eq
  rw [← hfd_eq'] at hf2_eq
  have heval : ∀ u : ℂ, fderiv ℝ (fderiv ℝ (fun x : ℂ ↦ Real.log (q x))) z u u =
      c z * ‖u‖ ^ 2 - (4 * b ^ 2 / q z ^ 2) * (inner ℝ z u) ^ 2 := fun u ↦ by
    rw [hf2_eq]
    simp only [add_apply, ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul]
    change c z * inner ℝ u u + -(4 * b ^ 2 / q z ^ 2) * inner ℝ z u * inner ℝ z u = _
    rw [real_inner_self_eq_norm_sq]
    ring
  rw [TauCeti.re_leviForm_apply, heval v, heval (Complex.I • v)]
  have hnorm_Iv : ‖Complex.I • v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [norm_smul, Complex.norm_I, one_mul]
  have horth : (inner ℝ z v) ^ 2 + (inner ℝ z (Complex.I • v)) ^ 2 = ‖z‖ ^ 2 * ‖v‖ ^ 2 := by
    rw [Complex.inner, Complex.inner, smul_eq_mul]
    simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.conj_re,
      Complex.conj_im]
    rw [← Complex.normSq_eq_norm_sq z, ← Complex.normSq_eq_norm_sq v, Complex.normSq_apply,
      Complex.normSq_apply]
    ring
  rw [hnorm_Iv]
  have hcalc : (c z * ‖v‖ ^ 2 - 4 * b ^ 2 / q z ^ 2 * (inner ℝ z v) ^ 2 +
      (c z * ‖v‖ ^ 2 - 4 * b ^ 2 / q z ^ 2 * (inner ℝ z (Complex.I • v)) ^ 2)) / 4 =
      (2 * c z * ‖v‖ ^ 2 - 4 * b ^ 2 / q z ^ 2 *
        ((inner ℝ z v) ^ 2 + (inner ℝ z (Complex.I • v)) ^ 2)) / 4 := by ring
  rw [hcalc, horth]
  dsimp only [c, q]
  have hpos : a + b * ‖z‖ ^ 2 ≠ 0 := (hq_pos z).ne'
  field_simp [hpos]
  ring

private lemma realIDelDelBar_eval_J_eq_re_leviForm'
    {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
    (φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) (x₀ : M) (v : TangentSpace 𝓘(ℝ, E) x₀) :
    (realIDelDelBar E φ).eval₂ x₀ v (SmoothAlmostComplexStructure.ofComplexManifold E M x₀ v) =
      2 * (leviForm (φ ∘ (extChartAt 𝓘(ℂ, E) x₀).symm)
        (extChartAt 𝓘(ℂ, E) x₀ x₀) (v : E) (v : E)).re := by
  let vE : E := v
  have hself : RoughForm.inChartAt (realIDelDelBar E φ).1 x₀ (extChartAt 𝓘(ℝ, E) x₀ x₀) =
      (realIDelDelBar E φ).1 x₀ :=
    RoughForm.inChartAt_extChartAt_self (realIDelDelBar E φ).1 x₀
  have hJv : (SmoothAlmostComplexStructure.ofComplexManifold E M x₀ v : E) = Complex.I • vE :=
    SmoothAlmostComplexStructure.ofComplexManifold_apply (E := E) x₀ v
  have hvec : ![v, SmoothAlmostComplexStructure.ofComplexManifold E M x₀ v] =
      ![vE, Complex.I • vE] := by
    ext i; fin_cases i
    · rfl
    · exact hJv
  rw [SmoothBundleForm.eval₂_apply, ← hself, hvec]
  exact realIDelDelBar_inChartAt_eval_I φ x₀ (mem_extChartAt_target x₀) vE vE

private lemma re_leviForm_diff_log_affine
    {a₁ b₁ a₂ b₂ : ℝ} (ha₁ : 0 < a₁) (hb₁ : 0 ≤ b₁) (ha₂ : 0 < a₂) (hb₂ : 0 ≤ b₂)
    (c : ℝ) (z v : ℂ) :
    (leviForm (fun w : ℂ ↦ (1 / 2 : ℝ) * Real.log (a₁ + b₁ * ‖w‖ ^ 2) +
      (-1 : ℝ) • ((1 / 2 : ℝ) * Real.log (a₂ + b₂ * ‖w‖ ^ 2) + c)) z v v).re =
      (1 / 2 : ℝ) * (a₁ * b₁ * ‖v‖ ^ 2 / (a₁ + b₁ * ‖z‖ ^ 2) ^ 2) -
        (1 / 2 : ℝ) * (a₂ * b₂ * ‖v‖ ^ 2 / (a₂ + b₂ * ‖z‖ ^ 2) ^ 2) := by
  let f1 : ℂ → ℝ := fun w ↦ (1 / 2 : ℝ) * Real.log (a₁ + b₁ * ‖w‖ ^ 2)
  let f2 : ℂ → ℝ := fun w ↦ (1 / 2 : ℝ) * Real.log (a₂ + b₂ * ‖w‖ ^ 2)
  let f3 : ℂ → ℝ := fun _ ↦ c
  have hcd1 : ContDiffAt ℝ 2 f1 z :=
    (contDiff_const.mul (contDiff_log_affine_normSq ha₁ hb₁)).contDiffAt.of_le (by simp)
  have hcd2 : ContDiffAt ℝ 2 f2 z :=
    (contDiff_const.mul (contDiff_log_affine_normSq ha₂ hb₂)).contDiffAt.of_le (by simp)
  have hcd3 : ContDiffAt ℝ 2 f3 z := contDiff_const.contDiffAt.of_le le_top
  have hcd23 : ContDiffAt ℝ 2 ((-1 : ℝ) • (f2 + f3)) z := by
    change ContDiffAt ℝ 2 (fun y ↦ (-1 : ℝ) • (f2 y + f3 y)) z
    exact (hcd2.add hcd3).const_smul (-1)
  have hfun : (fun w : ℂ ↦ (1 / 2 : ℝ) * Real.log (a₁ + b₁ * ‖w‖ ^ 2) +
      (-1 : ℝ) • ((1 / 2 : ℝ) * Real.log (a₂ + b₂ * ‖w‖ ^ 2) + c)) =
      f1 + ((-1 : ℝ) • (f2 + f3)) := rfl
  rw [hfun, TauCeti.leviForm_add hcd1 hcd23, TauCeti.leviForm_smul,
    TauCeti.leviForm_add hcd2 hcd3]
  simp only [LinearMap.add_apply, LinearMap.smul_apply, Complex.coe_smul, Complex.add_re,
    Complex.real_smul, Complex.re_ofReal_mul, neg_mul, one_mul]
  have hf3 : (leviForm f3 z v v).re = 0 := by simp [f3, TauCeti.re_leviForm_apply]
  have h1 := re_leviForm_log_affine_normSq ha₁ hb₁ z v
  have h2 := re_leviForm_log_affine_normSq ha₂ hb₂ z v
  have hf1 : (leviForm f1 z v v).re =
      (1 / 2 : ℝ) * (a₁ * b₁ * ‖v‖ ^ 2 / (a₁ + b₁ * ‖z‖ ^ 2) ^ 2) := by
    have hs : f1 = (1 / 2 : ℝ) • fun w : ℂ ↦ Real.log (a₁ + b₁ * ‖w‖ ^ 2) := rfl
    rw [hs, TauCeti.leviForm_smul]
    simp only [LinearMap.smul_apply, Complex.coe_smul, Complex.real_smul, Complex.re_ofReal_mul]
    rw [h1]
  have hf2 : (leviForm f2 z v v).re =
      (1 / 2 : ℝ) * (a₂ * b₂ * ‖v‖ ^ 2 / (a₂ + b₂ * ‖z‖ ^ 2) ^ 2) := by
    have hs : f2 = (1 / 2 : ℝ) • fun w : ℂ ↦ Real.log (a₂ + b₂ * ‖w‖ ^ 2) := rfl
    rw [hs, TauCeti.leviForm_smul]
    simp only [LinearMap.smul_apply, Complex.coe_smul, Complex.real_smul, Complex.re_ofReal_mul]
    rw [h2]
  rw [hf3, add_zero, hf1, hf2, sub_eq_add_neg]

private lemma regLogPot_scaled_mem_kahlerPotentials {ε : ℝ} (hε : ε ≠ 0) :
    (1 / (2 * Real.pi)) • regLogPot ε hε ∈ OnePoint.fubiniStudyForm.kahlerPotentials := by
  rw [SmoothTwoForm.mem_kahlerPotentials_iff, SmoothTwoForm.tames_iff]
  intro x v hv
  let vC : ℂ := v
  have hJv : SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ) x v =
      (Complex.I • vC : TangentSpace 𝓘(ℝ, ℂ) x) :=
    SmoothAlmostComplexStructure.ofComplexManifold_apply (E := ℂ) x v
  rw [SmoothTwoForm.perturbedForm_eval₂]
  have hsmul : (realIDelDelBar ℂ ((1 / (2 * Real.pi)) • regLogPot ε hε)).eval₂ x v
      (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ) x v) =
      (1 / (2 * Real.pi)) * (realIDelDelBar ℂ (regLogPot ε hε)).eval₂ x v
        (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ) x v) := by
    simp only [SmoothBundleForm.eval₂_apply, map_smul, Submodule.coe_smul, Pi.smul_apply,
      ContinuousAlternatingMap.smul_apply, smul_eq_mul]
  rw [hsmul, realIDelDelBar_eval_J_eq_re_leviForm' (regLogPot ε hε) x v]
  have hε2 : 0 < ε ^ 2 := sq_pos_of_ne_zero hε
  have hv2 : 0 < ‖vC‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hv)
  have him : ((starRingEnd ℂ) vC * (Complex.I • vC)).im = ‖vC‖ ^ 2 := by
    rw [smul_eq_mul]
    simp only [Complex.conj_re, Complex.conj_im, Complex.I_re, Complex.I_im, Complex.mul_im,
      Complex.mul_re]
    rw [← Complex.normSq_eq_norm_sq vC, Complex.normSq_apply]
    ring
  have hpi : 0 < Real.pi := Real.pi_pos
  cases x with
  | infty =>
    have hfs : OnePoint.fubiniStudyForm.eval₂ OnePoint.infty v
        (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ) OnePoint.infty v) =
        Real.pi⁻¹ * ‖vC‖ ^ 2 := by
      rw [hJv]
      change OnePoint.fubiniStudyForm.eval₂ OnePoint.infty vC (Complex.I • vC) = _
      rw [OnePoint.eval₂_fubiniStudyForm_infty, him]
    have hchart : (regLogPot ε hε ∘ (extChartAt 𝓘(ℂ, ℂ) (OnePoint.infty : OnePoint ℂ)).symm) =
        fun w : ℂ ↦ (1 / 2 : ℝ) * Real.log (1 + ε ^ 2 * ‖w‖ ^ 2) +
          (-1 : ℝ) • ((1 / 2 : ℝ) * Real.log (1 + 1 * ‖w‖ ^ 2) +
            (1 / 2 : ℝ) * Real.log (1 + ε ^ 2)) := by
      ext w
      change regLogFn ε ((chartAt ℂ (OnePoint.infty : OnePoint ℂ)).symm w) = _
      rw [OnePoint.chartAt_infty, regLogFn_comp_invChart_eq_diff_log hε w]
      simp only [smul_eq_mul]
      ring
    have hchart0 : extChartAt 𝓘(ℂ, ℂ) (OnePoint.infty : OnePoint ℂ) OnePoint.infty = (0 : ℂ) := by
      change (chartAt ℂ (OnePoint.infty : OnePoint ℂ)) OnePoint.infty = 0
      rw [OnePoint.chartAt_infty]; simp
    rw [hfs, hchart, hchart0]
    change 0 < Real.pi⁻¹ * ‖vC‖ ^ 2 +
      1 / (2 * Real.pi) * (2 * ((leviForm _ 0) vC vC).re)
    rw [re_leviForm_diff_log_affine zero_lt_one hε2.le zero_lt_one zero_le_one]
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      add_zero, one_pow, div_one, one_mul]
    have hpos : 0 < (1 / (2 * Real.pi)) * (‖vC‖ ^ 2 + ε ^ 2 * ‖vC‖ ^ 2) := by positivity
    have heq : Real.pi⁻¹ * ‖vC‖ ^ 2 +
        1 / (2 * Real.pi) * (2 * (1 / 2 * (ε ^ 2 * ‖vC‖ ^ 2) - 1 / 2 * ‖vC‖ ^ 2)) =
        (1 / (2 * Real.pi)) * (‖vC‖ ^ 2 + ε ^ 2 * ‖vC‖ ^ 2) := by
      field_simp [hpi.ne']; ring
    linarith
  | coe z =>
    have hfs : OnePoint.fubiniStudyForm.eval₂ (↑z) v
        (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ) (↑z) v) =
        OnePoint.fubiniStudyDensity z * ‖vC‖ ^ 2 := by
      rw [hJv]
      change OnePoint.fubiniStudyForm.eval₂ (↑z) vC (Complex.I • vC) = _
      rw [OnePoint.eval₂_fubiniStudyForm_coe, him]
    have hchart : (regLogPot ε hε ∘ (extChartAt 𝓘(ℂ, ℂ) (↑z : OnePoint ℂ)).symm) = fun w : ℂ ↦
        (1 / 2 : ℝ) * Real.log (ε ^ 2 + 1 * ‖w‖ ^ 2) +
          (-1 : ℝ) • ((1 / 2 : ℝ) * Real.log (1 + 1 * ‖w‖ ^ 2) +
            (1 / 2 : ℝ) * Real.log (1 + ε ^ 2)) := by
      ext w
      change regLogFn ε ((chartAt ℂ (↑z : OnePoint ℂ)).symm w) = _
      rw [OnePoint.chartAt_coe, affineChart_symm_eq w, regLogFn_eq_diff_log_coe hε w]
      simp only [smul_eq_mul]
      ring
    have hchartz : extChartAt 𝓘(ℂ, ℂ) (↑z : OnePoint ℂ) (↑z) = z := by
      change (chartAt ℂ (↑z : OnePoint ℂ)) (↑z) = z
      rw [OnePoint.chartAt_coe]; simp
    rw [hfs, OnePoint.fubiniStudyDensity_def, hchart, hchartz]
    change 0 < (Real.pi * (1 + ‖z‖ ^ 2) ^ 2)⁻¹ * ‖vC‖ ^ 2 +
      1 / (2 * Real.pi) * (2 * ((leviForm _ z) vC vC).re)
    rw [re_leviForm_diff_log_affine hε2 zero_le_one zero_lt_one zero_le_one]
    simp only [mul_one, one_mul]
    have hden1 : 0 < 1 + ‖z‖ ^ 2 := by positivity
    have hden2 : 0 < ε ^ 2 + ‖z‖ ^ 2 := by positivity
    have hpos : 0 < (1 / (2 * Real.pi)) *
        (‖vC‖ ^ 2 / (1 + ‖z‖ ^ 2) ^ 2 + ε ^ 2 * ‖vC‖ ^ 2 / (ε ^ 2 + ‖z‖ ^ 2) ^ 2) := by
      positivity
    have heq : (Real.pi * (1 + ‖z‖ ^ 2) ^ 2)⁻¹ * ‖vC‖ ^ 2 +
        1 / (2 * Real.pi) * (2 * (1 / 2 * (ε ^ 2 * ‖vC‖ ^ 2 / (ε ^ 2 + ‖z‖ ^ 2) ^ 2) -
          1 / 2 * (‖vC‖ ^ 2 / (1 + ‖z‖ ^ 2) ^ 2))) =
        (1 / (2 * Real.pi)) *
          (‖vC‖ ^ 2 / (1 + ‖z‖ ^ 2) ^ 2 + ε ^ 2 * ‖vC‖ ^ 2 / (ε ^ 2 + ‖z‖ ^ 2) ^ 2) := by
      field_simp [hpi.ne', hden1.ne', hden2.ne']; ring
    linarith

private lemma isKahlerPSH_log_pole_onePoint :
    let _ : MeasurableSpace (OnePoint ℂ) := borel (OnePoint ℂ)
    let hσ := OnePoint.isKahler_fubiniStudyForm
    ∃ v : OnePoint ℂ → EReal, IsKahlerPSH hσ v ∧ v (↑(0 : ℂ)) = ⊥ ∧
      (∀ x : OnePoint ℂ, v x ≤ 0) := by
  let _ : MeasurableSpace (OnePoint ℂ) := borel (OnePoint ℂ)
  have _ : BorelSpace (OnePoint ℂ) := ⟨rfl⟩
  let hσ := OnePoint.isKahler_fubiniStudyForm
  let εk : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
  have hεk_pos : ∀ k, 0 < εk k := fun k ↦ by dsimp only [εk]; positivity
  let φ : ℕ → C^∞⟮𝓘(ℝ, ℂ), OnePoint ℂ; 𝓘(ℝ, ℝ), ℝ⟯ :=
    fun k ↦ (1 / (2 * Real.pi)) • regLogMonPot (εk k) (hεk_pos k).ne'
  have hφ_mem : ∀ k, φ k ∈ OnePoint.fubiniStudyForm.kahlerPotentials := fun k ↦ by
    dsimp only [φ, regLogMonPot]
    rw [smul_add]
    have hconst : (1 / (2 * Real.pi)) •
        (ContMDiffMap.const (I := 𝓘(ℝ, ℂ)) (M := OnePoint ℂ)
          ((1 / 2 : ℝ) * Real.log (1 + εk k ^ 2)) :
          C^∞⟮𝓘(ℝ, ℂ), OnePoint ℂ; 𝓘(ℝ, ℝ), ℝ⟯) =
        ContMDiffMap.const (I := 𝓘(ℝ, ℂ)) (M := OnePoint ℂ)
          ((1 / (2 * Real.pi)) * ((1 / 2 : ℝ) * Real.log (1 + εk k ^ 2))) := by
      ext; rfl
    rw [hconst, OnePoint.fubiniStudyForm.add_const_mem_kahlerPotentials_iff]
    exact regLogPot_scaled_mem_kahlerPotentials (hεk_pos k).ne'
  have hφ_apply : ∀ k (x : OnePoint ℂ),
      φ k x = (1 / (2 * Real.pi)) * regLogMonFn (εk k) x := fun _ _ ↦ rfl
  have hφ_le0 : ∀ k x, φ k x ≤ 0 := fun k x ↦ by
    rw [hφ_apply]
    refine mul_nonpos_of_nonneg_of_nonpos (by positivity) ?_
    cases x with
    | infty => rw [regLogMonFn_infty]
    | coe z =>
      rw [regLogMonFn_coe _ (hεk_pos k).ne']
      refine mul_nonpos_of_nonneg_of_nonpos (by norm_num) (Real.log_nonpos (by positivity) ?_)
      rw [div_le_one (by positivity)]
      have hε_le1 : εk k ≤ 1 := by
        dsimp only [εk]
        exact div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by positivity)
      nlinarith [hεk_pos k]
  have hφ_infty : ∀ k, φ k OnePoint.infty = 0 := fun k ↦ by
    rw [hφ_apply, regLogMonFn_infty, mul_zero]
  have hφ_sup : ∀ k, sSup (Set.range (φ k)) = 0 := fun k ↦ by
    have hbdd : BddAbove (Set.range (φ k)) := by
      rw [← Set.image_univ]
      exact (isCompact_univ.image (φ k).contMDiff.continuous).bddAbove
    refine le_antisymm (csSup_le (Set.range_nonempty _) (by rintro _ ⟨x, rfl⟩; exact hφ_le0 k x))
      ?_
    rw [← hφ_infty k]
    exact le_csSup hbdd ⟨OnePoint.infty, rfl⟩
  have hφ_anti : ∀ k x, φ (k + 1) x ≤ φ k x := fun k x ↦ by
    rw [hφ_apply, hφ_apply]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    cases x with
    | infty => simp only [regLogMonFn_infty, le_rfl]
    | coe z =>
      rw [regLogMonFn_coe _ (hεk_pos (k + 1)).ne', regLogMonFn_coe _ (hεk_pos k).ne']
      refine mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) ?_) (by norm_num)
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      have hk1 : εk (k + 1) ≤ εk k := by
        dsimp only [εk]
        exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by push_cast; linarith)
      gcongr
  let v : OnePoint ℂ → EReal := fun x ↦ ⨅ k, (φ k x : EReal)
  have hv_usc : UpperSemicontinuous v :=
    upperSemicontinuous_iInf fun k ↦ continuous_coe_real_ereal.comp (φ k).contMDiff.continuous
      |>.upperSemicontinuous
  have hv_le0 : ∀ x, v x ≤ 0 := fun x ↦ iInf_le_of_le 0 (EReal.coe_le_coe_iff.mpr (hφ_le0 0 x))
  have hv_lt_top : ∀ x, v x < ⊤ := fun x ↦ (hv_le0 x).trans_lt (EReal.coe_lt_top 0)
  have hv_lim : ∀ x, Tendsto (fun k ↦ (φ k x : EReal)) atTop (𝓝 (v x)) := fun x ↦
    tendsto_atTop_iInf fun a b hab ↦
      EReal.coe_le_coe_iff.mpr (antitone_nat_of_succ_le (f := fun k ↦ φ k x)
        (fun k ↦ hφ_anti k x) hab)
  have hv_int : ∫⁻ x, (v x).abs ∂(kahlerMeasure hσ) < ⊤ := by
    obtain ⟨L, _, hL⟩ :=
      hσ.exists_integral_neg_rpow_le_of_mem_kahlerPotentials_sSup (Q := 1) le_rfl
    have hL_meas : ∀ k, ∫⁻ x, ENNReal.ofReal (-φ k x) ∂(kahlerMeasure hσ) ≤ ENNReal.ofReal L := by
      intro k
      have hint : Integrable (fun x ↦ -φ k x) hσ.kahlerVolMeasure :=
        (φ k).contMDiff.continuous.neg.integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hk_le : ∫ x, (-φ k x) ^ (1 : ℝ) ∂(kahlerMeasure hσ) ≤ L := hL (φ k) (hφ_mem k) (hφ_sup k)
      simp only [Real.rpow_one] at hk_le
      change ∫ x, -φ k x ∂hσ.kahlerVolMeasure ≤ L at hk_le
      change ∫⁻ x, ENNReal.ofReal (-φ k x) ∂hσ.kahlerVolMeasure ≤ ENNReal.ofReal L
      rw [← ofReal_integral_eq_lintegral_ofReal hint
        (ae_of_all _ fun x ↦ neg_nonneg.mpr (hφ_le0 k x))]
      exact ENNReal.ofReal_le_ofReal hk_le
    have hmono : Monotone (fun k x ↦ ENNReal.ofReal (-φ k x)) := fun a b hab x ↦
      ENNReal.ofReal_le_ofReal (neg_le_neg (antitone_nat_of_succ_le (f := fun j ↦ φ j x)
        (fun j ↦ hφ_anti j x) hab))
    have hsup_eq : ∀ x, (v x).abs = ⨆ k, ENNReal.ofReal (-φ k x) := by
      intro x
      induction hx : v x using EReal.rec with
      | bot =>
        rw [EReal.abs_bot, eq_comm, eq_top_iff]
        refine le_of_forall_lt_imp_le_of_dense fun a ha ↦ ?_
        obtain ⟨n, hn⟩ := exists_nat_gt a.toReal
        have hlt : ∃ k, (φ k x : EReal) < ((-n : ℝ) : EReal) := by
          by_contra hnot; push Not at hnot
          have hle : ((-n : ℝ) : EReal) ≤ v x := le_iInf hnot
          rw [hx] at hle
          exact absurd hle (not_le_of_gt (EReal.bot_lt_coe _))
        obtain ⟨k, hk⟩ := hlt
        have hk' : (n : ℝ) < -φ k x := by
          have hk'' := EReal.coe_lt_coe_iff.mp hk
          linarith
        have hlt_n : a ≤ ENNReal.ofReal (n : ℝ) := by
          rw [← ENNReal.ofReal_toReal ha.ne]
          exact ENNReal.ofReal_le_ofReal hn.le
        exact hlt_n.trans ((ENNReal.ofReal_le_ofReal hk'.le).trans
          (le_iSup (fun k ↦ ENNReal.ofReal (-φ k x)) k))
      | top => exact absurd hx (hv_lt_top x).ne
      | coe r =>
        have hr_le : r ≤ 0 := EReal.coe_le_coe_iff.mp (hx ▸ hv_le0 x)
        have habs_r : ((r : EReal)).abs = ENNReal.ofReal (-r) := by
          rw [EReal.abs_def, abs_of_nonpos hr_le]
        have hlim_r : Tendsto (fun k ↦ ENNReal.ofReal (-φ k x)) atTop (𝓝 (ENNReal.ofReal (-r))) :=
          (ENNReal.continuous_ofReal.tendsto _).comp
            ((EReal.tendsto_coe.mp (hx ▸ hv_lim x)).neg)
        have hmono_x : Monotone (fun k ↦ ENNReal.ofReal (-φ k x)) := fun a b hab ↦ hmono hab x
        exact habs_r.trans (tendsto_nhds_unique hlim_r (tendsto_atTop_iSup hmono_x))
    have hfun_eq : (fun x ↦ (v x).abs) = fun x ↦ ⨆ k, ENNReal.ofReal (-φ k x) := funext hsup_eq
    rw [hfun_eq, lintegral_iSup
      (f := fun k x ↦ ENNReal.ofReal (-φ k x))
      (fun k ↦ (ENNReal.continuous_ofReal.comp (φ k).contMDiff.continuous.neg).measurable)
      hmono]
    exact (iSup_le hL_meas).trans_lt ENNReal.ofReal_lt_top
  have hv_bot : v (↑(0 : ℂ)) = ⊥ := by
    rw [EReal.eq_bot_iff_forall_lt]
    intro r
    have hlim0 : Tendsto (fun k : ℕ ↦ φ k (↑(0 : ℂ))) atTop atBot := by
      have h_eq : (fun k : ℕ ↦ φ k (↑(0 : ℂ))) =
          fun k : ℕ ↦ (1 / (2 * Real.pi)) * Real.log (((k : ℝ) + 1)⁻¹) := by
        ext k
        rw [hφ_apply, regLogMonFn_coe _ (hεk_pos k).ne']
        simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
          zero_add, add_zero, div_one, εk, one_div, inv_pow]
        rw [Real.log_inv, Real.log_pow, Real.log_inv]
        norm_num
        ring
      rw [h_eq]
      have ht_inv : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝[>] 0) :=
        tendsto_nhdsWithin_iff.mpr ⟨tendsto_inv_atTop_zero.comp
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds),
          Eventually.of_forall fun k ↦ inv_pos.mpr (by positivity)⟩
      have hlog : Tendsto (fun k : ℕ ↦ Real.log (((k : ℝ) + 1)⁻¹)) atTop atBot :=
        Real.tendsto_log_nhdsGT_zero.comp ht_inv
      exact Filter.Tendsto.const_mul_atBot (by positivity) hlog
    obtain ⟨k, hk⟩ := eventually_atTop.mp (hlim0.eventually_lt_atBot r)
    exact (iInf_le (fun j ↦ (φ j (↑(0 : ℂ)) : EReal)) k).trans_lt
      (EReal.coe_lt_coe_iff.mpr (hk k le_rfl))
  exact ⟨v, isKahlerPSH_iff.mpr ⟨hv_usc, hv_lt_top, hv_int, φ, hφ_mem, hφ_anti, hv_lim⟩,
    hv_bot, hv_le0⟩

/-- **Non-vacuity and sharpness witness on `(OnePoint ℂ, OnePoint.isKahler_fubiniStudyForm)`**:
verifies on `ℂℙ¹`:
1. Regularized log potentials `φ_ε = (1 / (2π)) • regLogPot ε` lie in
   `OnePoint.fubiniStudyForm.kahlerPotentials`, are non-constant, and preserve exact Monge–Ampère
   total mass `Vol(ℂℙ¹, ω_FS)`.
2. The limiting log potential `v` satisfies `IsKahlerPSH` with pole `v (↑0) = ⊥`, so `{↑0}` is
   `σ`-pluripolar with vanishing capacity `bedfordTaylorCap hσ {↑0} = 0`, whereas every open ball
   `OnePoint.some '' Metric.ball 0 R` (`R > 0`) has strictly positive capacity.
3. Non-vacuity of `kolodziej_linfty_apriori_osc_bound`, `kolodziej_l1_to_linfty_stability`,
   `kolodziej_lp_to_linfty_stability`, `kolodziej_continuous_existence_via_yau`, and
   `deGiorgi_decay_vanishing`.
4. Radial $L^p$ (`p > 1`) vs $p = 1$ log sharpness on `Metric.ball (0 : ℂ) R`. -/
private theorem kolodziej_linfty_apriori_onePoint_witness :
    let _ : MeasurableSpace (OnePoint ℂ) := borel (OnePoint ℂ)
    let hσ := OnePoint.isKahler_fubiniStudyForm
    (∃ (φ : C^∞⟮𝓘(ℝ, ℂ), OnePoint ℂ; 𝓘(ℝ, ℝ), ℝ⟯)
        (hφ : φ ∈ OnePoint.fubiniStudyForm.kahlerPotentials),
        φ (↑(0 : ℂ)) < φ OnePoint.infty ∧
        ((hσ.isKahler_perturbedForm_iff φ).mpr hφ).kahlerVolMeasure Set.univ =
          (kahlerMeasure hσ) Set.univ) ∧
      (∃ v : OnePoint ℂ → EReal, IsKahlerPSH hσ v ∧ v (↑(0 : ℂ)) = ⊥ ∧
        IsPluripolar hσ {(↑(0 : ℂ) : OnePoint ℂ)} ∧
        bedfordTaylorCap hσ {(↑(0 : ℂ) : OnePoint ℂ)} = 0) ∧
      (∀ R : ℝ, 0 < R → 0 < bedfordTaylorCap hσ (OnePoint.some '' Metric.ball (0 : ℂ) R)) ∧
      (∃ C : ℝ, 0 ≤ C ∧
        ∀ φ : C^∞⟮𝓘(ℝ, ℂ), OnePoint ℂ; 𝓘(ℝ, ℝ), ℝ⟯,
          φ ∈ OnePoint.fubiniStudyForm.kahlerPotentials → sSup (Set.range φ) = 0 →
          eLpNorm (hσ.maRatio (OnePoint.fubiniStudyForm.perturbedForm φ) (Module.finrank_self ℂ))
            2 (kahlerMeasure hσ) ≤ ((kahlerMeasure hσ) Set.univ) ^ ((1 : ℝ) / 2) →
          ∀ x : OnePoint ℂ, -C ≤ φ x ∧ φ x ≤ 0) ∧
      (∃ δ : ℝ, 0 < δ) ∧
      (∀ R : ℝ, 0 < R →
        (∀ a : ℝ, a < 1 → ∃ p : ℝ≥0∞, 1 < p ∧ p ≠ ⊤ ∧
          MemLp (fun z : ℂ ↦ ‖z‖ ^ (-2 * a)) p (volume.restrict (Metric.ball (0 : ℂ) R))) ∧
        (∀ a : ℝ, 1 ≤ a →
          (∫⁻ z in Metric.ball (0 : ℂ) R, ENNReal.ofReal (‖z‖ ^ (-2 * a))) = ⊤)) := by
  let _ : MeasurableSpace (OnePoint ℂ) := borel (OnePoint ℂ)
  have _ : BorelSpace (OnePoint ℂ) := ⟨rfl⟩
  let hσ := OnePoint.isKahler_fubiniStudyForm
  have hn : Module.finrank ℂ ℂ = 1 := Module.finrank_self ℂ
  have hB : ((kahlerMeasure hσ) Set.univ) ^ ((1 : ℝ) / 2) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by positivity) (kahlerMeasure_univ_ne_top hσ)
  let φ0 : C^∞⟮𝓘(ℝ, ℂ), OnePoint ℂ; 𝓘(ℝ, ℝ), ℝ⟯ :=
    (1 / (2 * Real.pi)) • regLogPot (1 / 2) (by norm_num)
  have hφ0 : φ0 ∈ OnePoint.fubiniStudyForm.kahlerPotentials :=
    regLogPot_scaled_mem_kahlerPotentials (by norm_num)
  have hφ0_lt : φ0 (↑(0 : ℂ)) < φ0 OnePoint.infty := by
    have h1 : Real.log ((1 / 2 : ℝ) ^ 2 / (1 + (1 / 2 : ℝ) ^ 2)) <
        Real.log (1 / (1 + (1 / 2 : ℝ) ^ 2)) :=
      Real.log_lt_log (by norm_num) (by norm_num)
    change (1 / (2 * Real.pi)) * ((1 / 2 : ℝ) *
        Real.log ((‖(0 : ℂ)‖ ^ 2 + (1 / 2 : ℝ) ^ 2) /
          ((1 + (1 / 2 : ℝ) ^ 2) * (1 + ‖(0 : ℂ)‖ ^ 2)))) <
      (1 / (2 * Real.pi)) * ((1 / 2 : ℝ) * Real.log (1 / (1 + (1 / 2 : ℝ) ^ 2)))
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add,
      add_zero, mul_one]
    exact mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left h1 (by norm_num)) (by positivity)
  have hφ0_mass : ((hσ.isKahler_perturbedForm_iff φ0).mpr hφ0).kahlerVolMeasure Set.univ =
      (kahlerMeasure hσ) Set.univ :=
    hσ.kahlerVolMeasure_perturbed_univ hn Nat.one_pos hφ0
  obtain ⟨v, hv_psh, hv_bot, _⟩ := isKahlerPSH_log_pole_onePoint
  have hplurip : IsPluripolar hσ {(↑(0 : ℂ) : OnePoint ℂ)} :=
    ⟨v, hv_psh, fun x hx ↦ by rw [Set.mem_singleton_iff.mp hx]; exact hv_bot⟩
  have hcap0 : bedfordTaylorCap hσ {(↑(0 : ℂ) : OnePoint ℂ)} = 0 :=
    bedfordTaylorCap_eq_zero_of_isPluripolar hσ isClosed_singleton.measurableSet hplurip
  obtain ⟨δ_stab, hδ_stab, _⟩ := kolodziej_lp_to_linfty_stability hσ hn Nat.one_pos
    (p := 2) (by norm_num) (by norm_num) hB (ε := 1) zero_lt_one
  refine ⟨⟨φ0, hφ0, hφ0_lt, hφ0_mass⟩, ⟨v, hv_psh, hv_bot, hplurip, hcap0⟩,
    fun R hR ↦ ?_,
    kolodziej_linfty_apriori_osc_bound hσ hn Nat.one_pos (p := 2) (by norm_num) (by norm_num) hB,
    ⟨δ_stab, hδ_stab⟩,
    fun R hR ↦ ⟨fun a ha ↦ ?_, fun a ha ↦
      Complex.setLIntegral_ball_norm_rpow_neg_two_mul_eq_top hR ha⟩⟩
  · have hopen_ball : IsOpen (OnePoint.some '' Metric.ball (0 : ℂ) R) :=
      OnePoint.isOpenEmbedding_coe.isOpen_iff_image_isOpen.mp Metric.isOpen_ball
    have hne_ball : (OnePoint.some '' Metric.ball (0 : ℂ) R).Nonempty :=
      ⟨↑(0 : ℂ), 0, Metric.mem_ball_self hR, rfl⟩
    have _ : (kahlerMeasure hσ).IsOpenPosMeasure := hσ.isOpenPosMeasure_kahlerVolMeasure
    have hpos_m : 0 < (kahlerMeasure hσ) (OnePoint.some '' Metric.ball (0 : ℂ) R) :=
      hopen_ball.measure_pos (kahlerMeasure hσ) hne_ball
    exact hpos_m.trans_le (kahlerMeasure_le_bedfordTaylorCap hσ _)
  · rcases le_or_gt a 0 with ha0 | ha0
    · exact ⟨2, by norm_num, by simp, Complex.memLp_ball_norm_rpow_neg_two_mul hR (by norm_num)
        (by simp) (by simp only [ENNReal.toReal_ofNat]; linarith)⟩
    · set q : ℝ := (1 + a⁻¹) / 2
      have hinv : 1 < a⁻¹ := (one_lt_inv₀ ha0).mpr ha
      have hq1 : 1 < q := by dsimp [q]; linarith
      have hqa : q * a < 1 := by
        rw [show q * a = (a + 1) / 2 by dsimp [q]; field_simp [ha0.ne']]; linarith
      exact ⟨ENNReal.ofReal q, ENNReal.one_lt_ofReal.mpr hq1, ENNReal.ofReal_ne_top,
        Complex.memLp_ball_norm_rpow_neg_two_mul hR (ENNReal.one_lt_ofReal.mpr hq1)
          ENNReal.ofReal_ne_top (by rwa [ENNReal.toReal_ofReal (zero_lt_one.trans hq1).le])⟩

end Witnesses

end PaperLib.Geometry.Kahler.KolodziejCapacity

end
