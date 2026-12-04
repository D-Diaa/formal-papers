module

public import PaperLib.Analysis.RotationalWaterWaves.SolitaryProfile
public import PaperLib.Analysis.RotationalWaterWaves.StripElliptic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Strict Positive Elevation, $C^2$ Tail Convergence, and Tail Comparison Principle

This module establishes the two global analytic ingredients needed for the infinite-strip
moving-plane method on supercritical Dubreil–Jacotin solitary waves:

1. **Strict positive elevation** (`WaterWave.strict_positive_elevation_of_tendstoLaminar`): sliding
   the supercritical laminar family $H(\cdot; \tau)$ ($\tau \ge s$) from below against $h$ using
   the strong minimum principle, Hopf's boundary-point lemma, and monotonicity of the supercritical
   laminar Bernoulli head $R(\tau)$ yields $h(q, p) > H(p; s)$ on $\mathbb{R} \times (0, 1]$ and
   $h_p(q, 0) > H_p(0; s)$ for all $q \in \mathbb{R}$.
2. **Uniform $C^2$ tail convergence, Sandwich Lemma, and Tail Comparison Principle**
   (`WaterWave.tendsto_second_derivs_atInfty`, `WaterWave.exists_tail_comparison_threshold`):
   combining Hölder second-derivative interpolation with an explicit strictly positive
   supercritical vertical supersolution $g(p) = \varepsilon + \int_0^p (1 - \alpha \tau)
   H_p(\tau; s)^3\,d\tau$ produces a uniform threshold $Q_0 \ge 0$, independent of $\lambda$,
   such that $v^\lambda(q_1, \cdot) \ge 0$ for $q_1 \ge \max(\lambda, Q_0)$ forces
   $v^\lambda \ge 0$ on $[q_1, \infty) \times [0, 1]$.

## Main declarations

- `WaterWave.strict_positive_elevation_of_tendstoLaminar`: strict positive elevation on
  $\mathbb{R} \times (0, 1]$ and strict bottom-derivative elevation on $\mathbb{R}$.
- `WaterWave.tendsto_second_derivs_atInfty`: upgrade from uniform $C^1$ decay to uniform $C^2$
  decay of $(h_{qq}, h_{qp}, h_{pp})$ as $|q| \to \infty$.
- `WaterWave.exists_linear_lower_bound_on_Icc`: uniform linear lower bound
  $c_R p \le h(q, p) - H(p; s)$ on $[-R, R] \times [0, 1]$.
- `WaterWave.exists_tail_comparison_threshold`: uniform tail comparison principle for the
  reflected differences $v^\lambda(q, p) = h(2\lambda - q, p) - h(q, p)$.
-/

@[expose] public section

namespace WaterWave

open Filter MeasureTheory Metric Set intervalIntegral
open scoped Topology

/-! ### Part 1: Strict positive elevation via sliding laminar profiles -/

section SlidingLaminarProfiles

private lemma exists_laminarDerivProfile_min_max {Ω : ℝ → ℝ}
    (hΩ : ContinuousOn Ω (Icc (0 : ℝ) 1)) {s : ℝ} (hs : IsAdmissibleLaminarSpeed Ω s) :
    ∃ m M : ℝ, 0 < m ∧ 0 < M ∧ ∀ p ∈ Icc (0 : ℝ) 1,
      m ≤ laminarDerivProfile Ω s p ∧ laminarDerivProfile Ω s p ≤ M := by
  obtain ⟨p₀, hp₀, hmin⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr (zero_le_one : (0 : ℝ) ≤ 1)) (continuousOn_laminarDerivProfile hΩ hs)
  obtain ⟨M₀, hM₀⟩ :=
    isCompact_Icc.exists_bound_of_continuousOn (continuousOn_laminarDerivProfile hΩ hs)
  exact ⟨laminarDerivProfile Ω s p₀, max M₀ 1, laminarDerivProfile_pos (hs.radicand_pos hp₀),
    zero_lt_one.trans_le (le_max_right _ _),
    fun p hp ↦ ⟨hmin hp, (le_abs_self _).trans ((hM₀ p hp).trans (le_max_left _ _))⟩⟩

private lemma sub_ge_mul_of_derivP_ge {u₁ u₂ : ℝ → ℝ → ℝ}
    (hu₁ : ContDiffOn ℝ 1 (Function.uncurry u₁) closedUnitStrip)
    (hu₂ : ContDiffOn ℝ 1 (Function.uncurry u₂) closedUnitStrip)
    {q c : ℝ} (h0 : u₁ q 0 = u₂ q 0)
    (hderiv : ∀ p ∈ Icc (0 : ℝ) 1, c ≤ stripDerivP u₁ q p - stripDerivP u₂ q p) :
    ∀ p ∈ Icc (0 : ℝ) 1, c * p ≤ u₁ q p - u₂ q p := by
  intro p hp
  rcases eq_or_lt_of_le hp.1 with rfl | hp_pos
  · simp [h0]
  have hsub : Icc (0 : ℝ) p ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_right hp.2
  have hw_cd : ContDiffOn ℝ 1 (Function.uncurry fun q' p' ↦ u₁ q' p' - u₂ q' p') closedUnitStrip :=
    hu₁.sub hu₂
  have hcont : ContinuousOn (fun p' ↦ u₁ q p' - u₂ q p') (Icc (0 : ℝ) p) :=
    (hw_cd.continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
      (fun _ hp' ↦ ⟨mem_univ q, hp'⟩)).mono hsub
  have hdiff : ∀ y ∈ Ioo (0 : ℝ) p, HasDerivAt (fun p' ↦ u₁ q p' - u₂ q p')
      (stripDerivP u₁ q y - stripDerivP u₂ q y) y := by
    intro y hy
    have hy1 : y ∈ Ioo (0 : ℝ) 1 := ⟨hy.1, hy.2.trans_le hp.2⟩
    have hyI : y ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hy1
    have hd1 := hasDerivWithinAt_stripDerivP_of_contDiffOn_one hu₁ (q := q) hyI
    have hd2 := hasDerivWithinAt_stripDerivP_of_contDiffOn_one hu₂ (q := q) hyI
    rw [← stripDerivP_eq_fderivWithin_of_contDiffOn_one hu₁ hyI] at hd1
    rw [← stripDerivP_eq_fderivWithin_of_contDiffOn_one hu₂ hyI] at hd2
    exact (hd1.sub hd2).hasDerivAt (Icc_mem_nhds hy1.1 hy1.2)
  obtain ⟨y, hy, hmv⟩ := exists_hasDerivAt_eq_slope (fun p' ↦ u₁ q p' - u₂ q p')
    (fun y ↦ stripDerivP u₁ q y - stripDerivP u₂ q y) hp_pos hcont hdiff
  rw [h0, sub_self, sub_zero, sub_zero, eq_div_iff hp_pos.ne'] at hmv
  have hge := hderiv y (hsub (Ioo_subset_Icc_self hy))
  nlinarith

private lemma abs_laminarHeightProfile_sub_le_of_deriv_le {Ω : ℝ → ℝ}
    (hΩ : ContinuousOn Ω (Icc (0 : ℝ) 1)) {s₁ s₂ ε : ℝ}
    (hs₁ : IsAdmissibleLaminarSpeed Ω s₁) (hs₂ : IsAdmissibleLaminarSpeed Ω s₂)
    (hε : ∀ p ∈ Icc (0 : ℝ) 1, |laminarDerivProfile Ω s₁ p - laminarDerivProfile Ω s₂ p| ≤ ε)
    {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    |laminarHeightProfile Ω s₁ p - laminarHeightProfile Ω s₂ p| ≤ ε * p := by
  have hi1 : IntervalIntegrable (laminarDerivProfile Ω s₁) volume 0 p :=
    ((continuousOn_laminarDerivProfile hΩ hs₁).mono
      (Icc_subset_Icc_right hp.2)).intervalIntegrable_of_Icc hp.1
  have hi2 : IntervalIntegrable (laminarDerivProfile Ω s₂) volume 0 p :=
    ((continuousOn_laminarDerivProfile hΩ hs₂).mono
      (Icc_subset_Icc_right hp.2)).intervalIntegrable_of_Icc hp.1
  rw [laminarHeightProfile_apply, laminarHeightProfile_apply,
    ← intervalIntegral.integral_sub hi1 hi2]
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := p)
    (C := ε) (f := fun τ ↦ laminarDerivProfile Ω s₁ τ - laminarDerivProfile Ω s₂ τ)
    fun τ hτ ↦ by
      rw [uIoc_of_le hp.1] at hτ
      simpa [Real.norm_eq_abs] using hε τ ⟨hτ.1.le, hτ.2.trans hp.2⟩
  simpa [Real.norm_eq_abs, abs_of_nonneg hp.1, sub_zero] using hnorm

private lemma continuousOn_uncurry_laminarHeightProfile {Ω : ℝ → ℝ}
    (hΩ : ContinuousOn Ω (Icc (0 : ℝ) 1)) {s₁ s₂ : ℝ} (hs₁ : IsAdmissibleLaminarSpeed Ω s₁)
    (_hle : s₁ ≤ s₂) :
    ContinuousOn (Function.uncurry (laminarHeightProfile Ω)) (Icc s₁ s₂ ×ˢ Icc (0 : ℝ) 1) := by
  have hadm : ∀ s' ∈ Icc s₁ s₂, IsAdmissibleLaminarSpeed Ω s' :=
    fun s' hs' ↦ hs₁.of_le hs'.1
  have huc : UniformContinuousOn (Function.uncurry (laminarDerivProfile Ω))
      (Icc s₁ s₂ ×ˢ Icc (0 : ℝ) 1) :=
    (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous
      (continuousOn_uncurry_laminarDerivProfile hΩ hadm)
  obtain ⟨M, hM_bdd⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (continuousOn_uncurry_laminarDerivProfile hΩ hadm)
  set M' := max M 1
  have hM' : 0 < M' := zero_lt_one.trans_le (le_max_right _ _)
  rw [Metric.continuousOn_iff]
  rintro ⟨τ₀, p₀⟩ hmem ε hε
  obtain ⟨δ₁, hδ₁, hδ₁_prop⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / 2) (by positivity)
  refine ⟨min δ₁ (ε / (2 * M')), lt_min hδ₁ (by positivity), ?_⟩
  rintro ⟨τ, p⟩ hmem' hdist
  have hτ_dist : |τ - τ₀| < δ₁ := by
    have h1 : |τ - τ₀| ≤ dist (τ, p) (τ₀, p₀) := by
      rw [Prod.dist_eq, Real.dist_eq]; exact le_max_left _ _
    exact h1.trans_lt (hdist.trans_le (min_le_left _ _))
  have hp_dist : |p - p₀| < ε / (2 * M') := by
    have h1 : |p - p₀| ≤ dist (τ, p) (τ₀, p₀) := by
      rw [Prod.dist_eq, Real.dist_eq]; exact le_max_right _ _
    exact h1.trans_lt (hdist.trans_le (min_le_right _ _))
  have hstep1 : |laminarHeightProfile Ω τ p - laminarHeightProfile Ω τ₀ p| ≤ (ε / 2) * p := by
    refine abs_laminarHeightProfile_sub_le_of_deriv_le hΩ (hadm τ hmem'.1) (hadm τ₀ hmem.1)
      (fun y hy ↦ ?_) hmem'.2
    have hd : dist (τ, y) (τ₀, y) < δ₁ := by
      simpa [Prod.dist_eq, Real.dist_eq] using hτ_dist
    have h := hδ₁_prop (τ, y) ⟨hmem'.1, hy⟩ (τ₀, y) ⟨hmem.1, hy⟩ hd
    rw [Real.dist_eq] at h; exact h.le
  have hstep2 : |laminarHeightProfile Ω τ₀ p - laminarHeightProfile Ω τ₀ p₀| ≤ M' * |p - p₀| := by
    have hcont : ContinuousOn (laminarDerivProfile Ω τ₀) (Icc (0 : ℝ) 1) :=
      continuousOn_laminarDerivProfile hΩ (hadm τ₀ hmem.1)
    have hi1 : IntervalIntegrable (laminarDerivProfile Ω τ₀) volume 0 p :=
      (hcont.mono (Icc_subset_Icc_right hmem'.2.2)).intervalIntegrable_of_Icc hmem'.2.1
    have hi2 : IntervalIntegrable (laminarDerivProfile Ω τ₀) volume 0 p₀ :=
      (hcont.mono (Icc_subset_Icc_right hmem.2.2)).intervalIntegrable_of_Icc hmem.2.1
    have hi3 : IntervalIntegrable (laminarDerivProfile Ω τ₀) volume p₀ p :=
      (hcont.mono (uIcc_subset_Icc hmem.2 hmem'.2)).intervalIntegrable
    have hsub_int : laminarHeightProfile Ω τ₀ p - laminarHeightProfile Ω τ₀ p₀ =
        ∫ y in p₀..p, laminarDerivProfile Ω τ₀ y := by
      rw [laminarHeightProfile_apply, laminarHeightProfile_apply]
      linarith [intervalIntegral.integral_add_adjacent_intervals hi2 hi3]
    rw [hsub_int]
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := p₀) (b := p) (C := M')
      (f := laminarDerivProfile Ω τ₀) fun y hy ↦ by
        have hyI : y ∈ Icc (0 : ℝ) 1 := (uIcc_subset_Icc hmem.2 hmem'.2) (Ioc_subset_Icc_self hy)
        exact (hM_bdd (τ₀, y) ⟨hmem.1, hyI⟩).trans (le_max_left _ _)
    simpa [Real.norm_eq_abs] using hnorm
  rw [Real.dist_eq]
  have h1' : |laminarHeightProfile Ω τ p - laminarHeightProfile Ω τ₀ p| ≤ ε / 2 :=
    hstep1.trans (by nlinarith [hmem'.2.2])
  have h2' : M' * |p - p₀| < ε / 2 := by
    rw [lt_div_iff₀ (by positivity)] at hp_dist; linarith
  calc |laminarHeightProfile Ω τ p - laminarHeightProfile Ω τ₀ p₀|
      = |(laminarHeightProfile Ω τ p - laminarHeightProfile Ω τ₀ p) +
          (laminarHeightProfile Ω τ₀ p - laminarHeightProfile Ω τ₀ p₀)| := by ring_nf
    _ ≤ |laminarHeightProfile Ω τ p - laminarHeightProfile Ω τ₀ p| +
          |laminarHeightProfile Ω τ₀ p - laminarHeightProfile Ω τ₀ p₀| := abs_add_le _ _
    _ < ε / 2 + ε / 2 := by linarith
    _ = ε := add_halves ε

/-- **Strict positive elevation and bottom-derivative elevation** for any non-laminar supercritical
Dubreil–Jacotin solution converging uniformly in $C^1(\overline{S})$ to $H(\cdot; s)$ as
$|q| \to \infty$. -/
theorem strict_positive_elevation_of_tendstoLaminar {γ : ℝ} {ω : ℝ → ℝ}
    (hω : IsStripHolderVorticity γ ω) {r s : ℝ}
    (hs : IsAdmissibleLaminarSpeed (vorticityPrimitive ω) s)
    (hdisp : laminarDispersionIntegral (vorticityPrimitive ω) s < 1)
    (hbern : laminarBernoulli (vorticityPrimitive ω) s = r)
    {h : ℝ → ℝ → ℝ} (hh : IsDubreilJacotinHeightSolution γ ω r h)
    (hnonlam : ∃ q : ℝ, ∃ p ∈ Icc (0 : ℝ) 1,
      h q p ≠ laminarHeightProfile (vorticityPrimitive ω) s p)
    (htend : TendstoLaminarInStripAtInfty (vorticityPrimitive ω) s h) :
    (∀ q : ℝ, ∀ p ∈ Ioc (0 : ℝ) 1, laminarHeightProfile (vorticityPrimitive ω) s p < h q p) ∧
      (∀ q : ℝ, laminarDerivProfile (vorticityPrimitive ω) s 0 < stripDerivP h q 0) := by
  set Ω := vorticityPrimitive ω
  have hω_cont := hω.continuousOn
  have hΩ := continuousOn_vorticityPrimitive_Icc hω_cont
  -- Step 1: define the admissible sliding set `S_low = {τ ≥ s | H(·; τ) ≤ h on closedUnitStrip}`.
  let S_low : Set ℝ := {τ : ℝ | s ≤ τ ∧ ∀ q : ℝ, ∀ p ∈ Icc (0 : ℝ) 1,
    laminarHeightProfile Ω τ p ≤ h q p}
  have hS_ne : S_low.Nonempty := by
    obtain ⟨δ, hδ, hδ_le⟩ := hh.exists_pos_le_stripDerivP
    obtain ⟨MΩ, hMΩ⟩ := isCompact_Icc.exists_bound_of_continuousOn hΩ
    set MΩ' := max MΩ 0
    have hMΩ' : 0 ≤ MΩ' := le_max_right _ _
    set τ₁ := max s (max 1 (2 * MΩ' + δ⁻¹ ^ 2 + 1))
    have hs_le : s ≤ τ₁ := le_max_left _ _
    have h1_le : 1 ≤ τ₁ := le_trans (le_max_left _ _) (le_max_right _ _)
    have hbig : 2 * MΩ' + δ⁻¹ ^ 2 + 1 ≤ τ₁ := le_trans (le_max_right _ _) (le_max_right _ _)
    have hτ₁_adm : IsAdmissibleLaminarSpeed Ω τ₁ := hs.of_le hs_le
    refine ⟨τ₁, hs_le, fun q p hp ↦ ?_⟩
    have hsol := isDubreilJacotinHeightSolution_laminarStripHeight hω hτ₁_adm
    have hge := sub_ge_mul_of_derivP_ge (hh.memStripC2Holder.contDiffOn.of_le one_le_two)
      (hsol.memStripC2Holder.contDiffOn.of_le one_le_two) (q := q) (c := 0)
      (by rw [hh.bot_zero q, laminarStripHeight_apply, laminarHeightProfile_zero])
      (fun y hy ↦ by
        rw [stripDerivP_laminarStripHeight hΩ hτ₁_adm q hy, sub_nonneg]
        have hΩy : Ω y ≤ MΩ' := by
          have hb := hMΩ y hy
          rw [Real.norm_eq_abs] at hb
          exact (le_abs_self _).trans (hb.trans (le_max_left _ _))
        have hrad : δ⁻¹ ^ 2 < laminarRadicand Ω τ₁ y := by
          rw [laminarRadicand_apply]
          have hsq : τ₁ ≤ τ₁ ^ 2 := by nlinarith
          linarith
        have hsqrt : δ⁻¹ < Real.sqrt (laminarRadicand Ω τ₁ y) := by
          have := Real.sqrt_lt_sqrt (sq_nonneg δ⁻¹) hrad
          rwa [Real.sqrt_sq (inv_nonneg.mpr hδ.le)] at this
        have hHp_lt : laminarDerivProfile Ω τ₁ y < δ := by
          rw [laminarDerivProfile_apply]
          have := inv_strictAnti₀ (inv_pos.mpr hδ) hsqrt
          rwa [inv_inv] at this
        exact hHp_lt.le.trans (hδ_le (q, y) ⟨mem_univ q, hy⟩))
      p hp
    rw [laminarStripHeight_apply, zero_mul, sub_nonneg] at hge
    exact hge
  have hS_bdd : BddBelow S_low := ⟨s, fun _ hτ ↦ hτ.1⟩
  set τStar := sInf S_low
  have hs_le_τStar : s ≤ τStar := le_csInf hS_ne fun _ hτ ↦ hτ.1
  have hτStar_adm : IsAdmissibleLaminarSpeed Ω τStar := hs.of_le hs_le_τStar
  -- Step 2: `τStar ∈ S_low` by continuity of `τ ↦ H(p; τ)`.
  have hτStar_mem : τStar ∈ S_low := by
    refine ⟨hs_le_τStar, fun q p hp ↦ ?_⟩
    have hcont := continuousOn_uncurry_laminarHeightProfile hΩ hτStar_adm (s₂ := τStar + 1)
      (by linarith)
    have hcont_τ : ContinuousOn (fun τ ↦ laminarHeightProfile Ω τ p) (Icc τStar (τStar + 1)) :=
      hcont.comp (continuousOn_id.prodMk continuousOn_const) fun τ hτ ↦ ⟨hτ, hp⟩
    have hnear : ∀ ε > 0, laminarHeightProfile Ω τStar p ≤ h q p + ε := by
      intro ε hε
      obtain ⟨δ, hδ, hδ_prop⟩ := Metric.continuousOn_iff.mp hcont_τ τStar
        (left_mem_Icc.mpr (by linarith)) ε hε
      obtain ⟨τ, hτ_S, hτ_lt⟩ := Real.lt_sInf_add_pos hS_ne (lt_min hδ zero_lt_one)
      have hτ_ge : τStar ≤ τ := csInf_le hS_bdd hτ_S
      have hτ_Icc : τ ∈ Icc τStar (τStar + 1) := ⟨hτ_ge, by linarith [min_le_right δ (1 : ℝ)]⟩
      have hdist : dist τ τStar < δ := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hτ_ge)]
        linarith [min_le_left δ (1 : ℝ)]
      have hdiff := hδ_prop τ hτ_Icc hdist
      rw [Real.dist_eq, abs_lt] at hdiff
      linarith [hτ_S.2 q p hp]
    by_contra hlt
    push Not at hlt
    linarith [hnear ((laminarHeightProfile Ω τStar p - h q p) / 2) (by linarith)]
  -- Step 3: prove `τStar = s` by ruling out `s < τStar`.
  have hτStar_eq : τStar = s := by
    by_contra hne
    have hs_lt : s < τStar := lt_of_le_of_ne hs_le_τStar (Ne.symm hne)
    -- Strict uniform gap `H_p(·; τStar) + 2ε ≤ H_p(·; s)` on `[0, 1]`.
    have hgap_cont : ContinuousOn
        (fun p ↦ laminarDerivProfile Ω s p - laminarDerivProfile Ω τStar p) (Icc (0 : ℝ) 1) :=
      (continuousOn_laminarDerivProfile hΩ hs).sub (continuousOn_laminarDerivProfile hΩ hτStar_adm)
    obtain ⟨p_min, hp_min, hp_min_le⟩ := isCompact_Icc.exists_isMinOn
      (nonempty_Icc.mpr (zero_le_one : (0 : ℝ) ≤ 1)) hgap_cont
    set ε := (laminarDerivProfile Ω s p_min - laminarDerivProfile Ω τStar p_min) / 2
    have hε : 0 < ε := by
      have := laminarDerivProfile_strictAnti hs.pos hs_lt (hs.radicand_pos hp_min)
      dsimp only [ε]; linarith
    have hgap : ∀ p ∈ Icc (0 : ℝ) 1,
        laminarDerivProfile Ω τStar p + 2 * ε ≤ laminarDerivProfile Ω s p := fun p hp ↦ by
      have hle_min : laminarDerivProfile Ω s p_min - laminarDerivProfile Ω τStar p_min ≤
          laminarDerivProfile Ω s p - laminarDerivProfile Ω τStar p := hp_min_le hp
      dsimp only [ε]; linarith
    -- Tail `|q| ≥ Q`: `h_p(q, p) > H_p(p; s) - ε ≥ H_p(p; τStar) + ε`.
    obtain ⟨Q₀, hQ₀⟩ := htend ε hε
    set Q := max Q₀ 0
    -- Uniform continuity of `H_p(p; τ)` on `[s, τStar] × [0, 1]`.
    have huc := (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous
      (continuousOn_uncurry_laminarDerivProfile hΩ (s₁ := s) (s₂ := τStar)
        fun τ hτ ↦ hs.of_le hτ.1)
    obtain ⟨δ_u, hδ_u, hδ_u_prop⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / 2) (by positivity)
    set η := min (δ_u / 2) (τStar - s)
    have hη : 0 < η := lt_min (by positivity) (sub_pos.mpr hs_lt)
    have htail_ge : ∀ τ ∈ Icc (τStar - η) τStar, ∀ q : ℝ, Q ≤ |q| → ∀ p ∈ Icc (0 : ℝ) 1,
        (ε / 2) * p ≤ h q p - laminarHeightProfile Ω τ p := by
      intro τ hτ q hq p hp
      have hτ_Icc : τ ∈ Icc s τStar :=
        ⟨by linarith [hτ.1, min_le_right (δ_u / 2) (τStar - s)], hτ.2⟩
      have hτ_adm : IsAdmissibleLaminarSpeed Ω τ := hs.of_le hτ_Icc.1
      have hsol_τ := isDubreilJacotinHeightSolution_laminarStripHeight hω hτ_adm
      refine sub_ge_mul_of_derivP_ge (hh.memStripC2Holder.contDiffOn.of_le one_le_two)
        (hsol_τ.memStripC2Holder.contDiffOn.of_le one_le_two) (q := q) (c := ε / 2)
        (by rw [hh.bot_zero q, laminarStripHeight_apply, laminarHeightProfile_zero])
        (fun y hy ↦ ?_) p hp
      rw [stripDerivP_laminarStripHeight hΩ hτ_adm q hy]
      have hdist : dist (τ, y) (τStar, y) < δ_u := by
        rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_self, abs_zero,
          max_eq_left (abs_nonneg _), abs_of_nonpos (sub_nonpos.mpr hτ.2)]
        linarith [hτ.1, min_le_left (δ_u / 2) (τStar - s)]
      have hclose := hδ_u_prop (τ, y) ⟨hτ_Icc, hy⟩ (τStar, y) ⟨⟨hs_lt.le, le_rfl⟩, hy⟩ hdist
      rw [Real.dist_eq, abs_lt] at hclose
      change -(ε / 2) < laminarDerivProfile Ω τ y - laminarDerivProfile Ω τStar y ∧
        laminarDerivProfile Ω τ y - laminarDerivProfile Ω τStar y < ε / 2 at hclose
      have hhp := (abs_lt.mp (hQ₀ q ((le_max_left _ _).trans hq) y hy).2.2).1
      linarith [hgap y hy]
    -- Strictly positive at `(Q, 1)`, so `h ≢ H(·; τStar)`.
    have hstrict_Q1 : laminarHeightProfile Ω τStar 1 < h Q 1 := by
      have h := htail_ge τStar ⟨by linarith, le_rfl⟩ Q (by rw [abs_of_nonneg (le_max_right _ _)])
        1 (right_mem_Icc.mpr zero_le_one)
      linarith
    have hsol_star := isDubreilJacotinHeightSolution_laminarStripHeight hω hτStar_adm
    -- By the strong minimum principle on `openUnitStrip`, `H(p; τStar) < h(q, p)` on it.
    have hopen_lt : ∀ q : ℝ, ∀ p ∈ Ioo (0 : ℝ) 1, laminarHeightProfile Ω τStar p < h q p := by
      intro q p hp
      refine lt_of_le_of_ne (hτStar_mem.2 q p (Ioo_subset_Icc_self hp)) fun heq ↦ ?_
      have hall := djDiff_strong_min_openStrip hω_cont hh hsol_star
        (fun q' p' hp' ↦ hτStar_mem.2 q' p' (Ioo_subset_Icc_self hp')) hp heq.symm
      have hQ1 := hall Q 1 (right_mem_Icc.mpr zero_le_one)
      rw [laminarStripHeight_apply] at hQ1; linarith
    -- For each `n`, pick violation `(q_n, p_n) ∈ [-Q, Q] × [0, 1]` for `τ_n = τStar - η / (n + 1)`.
    let τSeq : ℕ → ℝ := fun n ↦ τStar - η / ((n : ℝ) + 1)
    have hτSeq_mem : ∀ n : ℕ, τSeq n ∈ Icc (τStar - η) τStar := fun n ↦ by
      have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hle : η / ((n : ℝ) + 1) ≤ η := div_le_self hη.le (by linarith)
      exact ⟨by dsimp [τSeq]; linarith, by dsimp [τSeq]; linarith [div_pos hη hpos]⟩
    have hviol : ∀ n : ℕ, ∃ z ∈ Icc (-Q) Q ×ˢ Icc (0 : ℝ) 1,
        h z.1 z.2 < laminarHeightProfile Ω (τSeq n) z.2 ∧ 0 < z.2 := by
      intro n
      have hlt_star : τSeq n < τStar := by
        dsimp [τSeq]; linarith [div_pos hη (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
      have hnot : τSeq n ∉ S_low := fun hmem ↦ (csInf_le hS_bdd hmem).not_gt hlt_star
      have hs_le_n : s ≤ τSeq n := by
        linarith [(hτSeq_mem n).1, min_le_right (δ_u / 2) (τStar - s)]
      have hex : ∃ q : ℝ, ∃ p ∈ Icc (0 : ℝ) 1, laminarHeightProfile Ω (τSeq n) p > h q p := by
        by_contra hall; push Not at hall
        exact hnot ⟨hs_le_n, hall⟩
      obtain ⟨q, p, hp, hlt⟩ := hex
      have hp_pos : 0 < p := lt_of_le_of_ne hp.1 fun hp0 ↦ by
        rw [← hp0, hh.bot_zero q, laminarHeightProfile_zero] at hlt; exact lt_irrefl _ hlt
      have hq_lt : |q| < Q := by
        by_contra hge; push Not at hge
        have := htail_ge (τSeq n) (hτSeq_mem n) q hge p hp
        nlinarith
      exact ⟨(q, p), ⟨abs_le.mp hq_lt.le, hp⟩, hlt, hp_pos⟩
    choose zSeq hz_mem hz_lt hz_ppos using hviol
    -- Compactness extracts a convergent subsequence `zSeq ∘ φ → (qStar, pStar)`.
    have hcomp : IsCompact (Icc (-Q) Q ×ˢ Icc (0 : ℝ) 1) := isCompact_Icc.prod isCompact_Icc
    obtain ⟨⟨qStar, pStar⟩, hzStar_mem, φ, hφ_mono, hz_tend⟩ := hcomp.tendsto_subseq hz_mem
    have hτ_tend : Tendsto (τSeq ∘ φ) atTop (𝓝 τStar) := by
      have h1 : Tendsto (fun n : ℕ ↦ η / ((n : ℝ) + 1)) atTop (𝓝 0) := by
        simpa [div_eq_mul_inv, mul_zero] using
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul η
      have h2 : Tendsto τSeq atTop (𝓝 τStar) := by
        simpa [τSeq] using tendsto_const_nhds.sub h1
      exact h2.comp hφ_mono.tendsto_atTop
    have hpair_tend : Tendsto (fun n ↦ (τSeq (φ n), (zSeq (φ n)).2)) atTop
        (𝓝[Icc s τStar ×ˢ Icc (0 : ℝ) 1] (τStar, pStar)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (hτ_tend.prodMk_nhds (continuous_snd.continuousAt.tendsto.comp hz_tend))
        (Eventually.of_forall fun n ↦ ?_)
      exact ⟨⟨by linarith [(hτSeq_mem (φ n)).1, min_le_right (δ_u / 2) (τStar - s)],
        (hτSeq_mem (φ n)).2⟩, (hz_mem (φ n)).2⟩
    have hH_tend : Tendsto (fun n ↦ laminarHeightProfile Ω (τSeq (φ n)) (zSeq (φ n)).2) atTop
        (𝓝 (laminarHeightProfile Ω τStar pStar)) :=
      ((continuousOn_uncurry_laminarHeightProfile hΩ hs hs_lt.le) (τStar, pStar)
        ⟨⟨hs_lt.le, le_rfl⟩, hzStar_mem.2⟩).tendsto.comp hpair_tend
    have hh_tend : Tendsto (fun n ↦ h (zSeq (φ n)).1 (zSeq (φ n)).2) atTop (𝓝 (h qStar pStar)) := by
      have hz_w : Tendsto (zSeq ∘ φ) atTop (𝓝[closedUnitStrip] (qStar, pStar)) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hz_tend
          (Eventually.of_forall fun n ↦ ⟨mem_univ _, (hz_mem (φ n)).2⟩)
      exact (hh.memStripC2Holder.contDiffOn.continuousOn (qStar, pStar)
        ⟨mem_univ _, hzStar_mem.2⟩).tendsto.comp hz_w
    have hle_lim : h qStar pStar ≤ laminarHeightProfile Ω τStar pStar :=
      le_of_tendsto_of_tendsto hh_tend hH_tend (Eventually.of_forall fun n ↦ (hz_lt (φ n)).le)
    have heq_star : h qStar pStar = laminarHeightProfile Ω τStar pStar :=
      le_antisymm hle_lim (hτStar_mem.2 qStar pStar hzStar_mem.2)
    -- Case split on `pStar = 0`, `pStar = 1`, or `pStar ∈ (0, 1)`.
    have hpStar_mem : pStar ∈ Icc (0 : ℝ) 1 := hzStar_mem.2
    rcases eq_or_lt_of_le hpStar_mem.1 with hp0 | hp_pos
    · -- Bottom contact `pStar = 0`: MVT gives `h_p(qStar, 0) ≤ H_p(0; τStar)`, contradicting Hopf.
      have hmv_seq : ∀ n : ℕ, ∃ c ∈ Ioo (0 : ℝ) (zSeq (φ n)).2,
          stripDerivP h (zSeq (φ n)).1 c < laminarDerivProfile Ω (τSeq (φ n)) c := by
        intro n
        have hτ_n_adm : IsAdmissibleLaminarSpeed Ω (τSeq (φ n)) :=
          hs.of_le (by linarith [(hτSeq_mem (φ n)).1, min_le_right (δ_u / 2) (τStar - s)])
        have hsol_n := isDubreilJacotinHeightSolution_laminarStripHeight hω hτ_n_adm
        by_contra hge; push Not at hge
        have hp_le : 0 ≤ h (zSeq (φ n)).1 (zSeq (φ n)).2 -
            laminarHeightProfile Ω (τSeq (φ n)) (zSeq (φ n)).2 := by
          have hsub : Icc (0 : ℝ) (zSeq (φ n)).2 ⊆ Icc (0 : ℝ) 1 :=
            Icc_subset_Icc_right (hz_mem (φ n)).2.2
          have hw_cd : ContDiffOn ℝ 1
              (Function.uncurry fun q' p' ↦ h q' p' - laminarStripHeight Ω (τSeq (φ n)) q' p')
              closedUnitStrip :=
            (hh.memStripC2Holder.contDiffOn.of_le one_le_two).sub
              (hsol_n.memStripC2Holder.contDiffOn.of_le one_le_two)
          have hcont : ContinuousOn (fun p' ↦ h (zSeq (φ n)).1 p' -
              laminarHeightProfile Ω (τSeq (φ n)) p') (Icc 0 (zSeq (φ n)).2) :=
            (hw_cd.continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
              (fun _ hp' ↦ ⟨mem_univ _, hp'⟩)).mono hsub
          have hdiff : ∀ y ∈ Ioo (0 : ℝ) (zSeq (φ n)).2,
              HasDerivAt (fun p' ↦ h (zSeq (φ n)).1 p' - laminarHeightProfile Ω (τSeq (φ n)) p')
                (stripDerivP h (zSeq (φ n)).1 y - laminarDerivProfile Ω (τSeq (φ n)) y) y := by
            intro y hy
            have hy1 : y ∈ Ioo (0 : ℝ) 1 := ⟨hy.1, hy.2.trans_le (hz_mem (φ n)).2.2⟩
            have hyI : y ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hy1
            have hd1 := hasDerivWithinAt_stripDerivP_of_contDiffOn_one
              (hh.memStripC2Holder.contDiffOn.of_le one_le_two) (q := (zSeq (φ n)).1) hyI
            rw [← stripDerivP_eq_fderivWithin_of_contDiffOn_one
              (hh.memStripC2Holder.contDiffOn.of_le one_le_two) hyI] at hd1
            have hd2 := hasDerivWithinAt_laminarHeightProfile hΩ hτ_n_adm hyI
            exact (hd1.sub hd2).hasDerivAt (Icc_mem_nhds hy1.1 hy1.2)
          obtain ⟨c, hc, hmv⟩ := exists_hasDerivAt_eq_slope _ _ (hz_ppos (φ n)) hcont hdiff
          rw [hh.bot_zero, laminarHeightProfile_zero, sub_self, sub_zero, sub_zero,
            eq_div_iff (hz_ppos (φ n)).ne'] at hmv
          have := hge c hc
          nlinarith [hz_ppos (φ n)]
        linarith [hz_lt (φ n)]
      choose cSeq hc_mem hc_lt using hmv_seq
      have hc_tend : Tendsto cSeq atTop (𝓝 0) :=
        tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
          (hp0 ▸ continuous_snd.continuousAt.tendsto.comp hz_tend)
          (fun n ↦ (hc_mem n).1.le) (fun n ↦ (hc_mem n).2.le)
      have hhp_tend : Tendsto (fun n ↦ stripDerivP h (zSeq (φ n)).1 (cSeq n)) atTop
          (𝓝 (stripDerivP h qStar 0)) := by
        have hcontP := continuousOn_stripDerivP_of_contDiffOn_one
          (hh.memStripC2Holder.contDiffOn.of_le one_le_two)
        have hpt : Tendsto (fun n ↦ ((zSeq (φ n)).1, cSeq n)) atTop
            (𝓝[closedUnitStrip] (qStar, (0 : ℝ))) :=
          tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
            ((continuous_fst.continuousAt.tendsto.comp hz_tend).prodMk_nhds hc_tend)
            (Eventually.of_forall fun n ↦ ⟨mem_univ _, ⟨(hc_mem n).1.le,
              (hc_mem n).2.le.trans (hz_mem (φ n)).2.2⟩⟩)
        exact (hcontP (qStar, 0) ⟨mem_univ _, left_mem_Icc.mpr zero_le_one⟩).tendsto.comp hpt
      have hHp_tend : Tendsto (fun n ↦ laminarDerivProfile Ω (τSeq (φ n)) (cSeq n)) atTop
          (𝓝 (laminarDerivProfile Ω τStar 0)) := by
        have hpt : Tendsto (fun n ↦ (τSeq (φ n), cSeq n)) atTop
            (𝓝[Icc s τStar ×ˢ Icc (0 : ℝ) 1] (τStar, (0 : ℝ))) :=
          tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (hτ_tend.prodMk_nhds hc_tend)
            (Eventually.of_forall fun n ↦
              ⟨⟨by linarith [(hτSeq_mem (φ n)).1, min_le_right (δ_u / 2) (τStar - s)],
                (hτSeq_mem (φ n)).2⟩, ⟨(hc_mem n).1.le, (hc_mem n).2.le.trans (hz_mem (φ n)).2.2⟩⟩)
        exact ((continuousOn_uncurry_laminarDerivProfile hΩ fun τ hτ ↦ hs.of_le hτ.1)
          (τStar, 0) ⟨⟨hs_lt.le, le_rfl⟩, left_mem_Icc.mpr zero_le_one⟩).tendsto.comp hpt
      have hle_bot : stripDerivP h qStar 0 ≤ laminarDerivProfile Ω τStar 0 :=
        le_of_tendsto_of_tendsto hhp_tend hHp_tend (Eventually.of_forall fun n ↦ (hc_lt n).le)
      have hhopf := djDiff_hopf_bot hω_cont hh hsol_star (a := qStar - 1) (b := qStar + 1)
        (q₀ := qStar) (by linarith) (by linarith) (fun q _ p hp ↦ hopen_lt q p hp)
        (by rw [hh.bot_zero, laminarStripHeight_apply, laminarHeightProfile_zero])
      rw [stripDerivP_laminarStripHeight hΩ hτStar_adm qStar
        (left_mem_Icc.mpr zero_le_one)] at hhopf
      linarith
    · rcases eq_or_lt_of_le hpStar_mem.2 with hp1 | hp_lt1
      · -- Top contact `pStar = 1`: Hopf gives `h_p(qStar, 1) < H_p(1; τStar)`, contradicting `R`.
        rw [hp1] at heq_star
        have hmin_q : IsMinOn (fun q ↦ h q 1) Set.univ qStar := fun q _ ↦ by
          change h qStar 1 ≤ h q 1
          rw [heq_star]; exact hτStar_mem.2 q 1 (right_mem_Icc.mpr zero_le_one)
        have hq0 : stripDerivQ h qStar 1 = 0 := by
          have hd := hasDerivAt_stripDerivQ_of_contDiffOn_one
            (hh.memStripC2Holder.contDiffOn.of_le one_le_two) (q := qStar)
            (right_mem_Icc.mpr zero_le_one)
          rw [← stripDerivQ_eq_fderivWithin_of_contDiffOn_one
            (hh.memStripC2Holder.contDiffOn.of_le one_le_two)
            (right_mem_Icc.mpr zero_le_one)] at hd
          exact (hmin_q.isLocalMin Filter.univ_mem).hasDerivAt_eq_zero hd
        have hhopf := djDiff_hopf_top hω_cont hh hsol_star (a := qStar - 1) (b := qStar + 1)
          (by linarith) (by linarith) (fun q _ p hp ↦ hopen_lt q p hp) heq_star
        rw [stripDerivP_laminarStripHeight hΩ hτStar_adm qStar
          (right_mem_Icc.mpr zero_le_one)] at hhopf
        have hp_pos_h : 0 < stripDerivP h qStar 1 :=
          hh.stripDerivP_pos (right_mem_Icc.mpr zero_le_one)
        have hsq_lt : (stripDerivP h qStar 1) ^ 2 < (laminarDerivProfile Ω τStar 1) ^ 2 :=
          pow_lt_pow_left₀ hhopf hp_pos_h.le two_ne_zero
        have hfrac_gt : 1 / (2 * (laminarDerivProfile Ω τStar 1) ^ 2) <
            1 / (2 * (stripDerivP h qStar 1) ^ 2) :=
          one_div_lt_one_div_of_lt (by positivity) (by linarith)
        have hr_eq := hh.top_bernoulli qStar
        rw [hq0, sq, mul_zero, add_zero, heq_star] at hr_eq
        have hR_star_eq : 1 / (2 * (laminarDerivProfile Ω τStar 1) ^ 2) +
            laminarHeightProfile Ω τStar 1 = laminarBernoulli Ω τStar := by
          rw [laminarBernoulli_apply, laminarDepth_apply,
            interior_bernoulli_laminarDerivProfile
              (hτStar_adm.radicand_pos (right_mem_Icc.mpr zero_le_one))]
        have hR_lt : laminarBernoulli Ω s < laminarBernoulli Ω τStar := by
          have hmono := laminarBernoulli_strictMonoOn_of_dispersion_lt_one hΩ (convex_Icc s τStar)
            (fun τ hτ ↦ hs.of_le hτ.1) (fun τ hτ ↦ by
              rw [interior_Icc] at hτ
              exact (laminarDispersionIntegral_strictAnti hΩ hs hτ.1).trans hdisp)
          exact hmono (left_mem_Icc.mpr hs_lt.le) (right_mem_Icc.mpr hs_lt.le) hs_lt
        linarith
      · -- Interior contact `pStar ∈ (0, 1)`: contradicts `hopen_lt`.
        exact (hopen_lt qStar pStar ⟨hp_pos, hp_lt1⟩).ne' heq_star
  -- Step 4: now `τStar = s`, so `H(·; s) ≤ h` on `closedUnitStrip`; upgrade to strict inequality.
  have hle_s : ∀ q : ℝ, ∀ p ∈ Icc (0 : ℝ) 1, laminarHeightProfile Ω s p ≤ h q p := by
    rw [← hτStar_eq]; exact hτStar_mem.2
  have hsol_s := isDubreilJacotinHeightSolution_laminarStripHeight hω hs
  have hopen_s : ∀ q : ℝ, ∀ p ∈ Ioo (0 : ℝ) 1, laminarHeightProfile Ω s p < h q p := by
    intro q p hp
    refine lt_of_le_of_ne (hle_s q p (Ioo_subset_Icc_self hp)) fun heq ↦ ?_
    have hall := djDiff_strong_min_openStrip hω_cont hh hsol_s
      (fun q' p' hp' ↦ hle_s q' p' (Ioo_subset_Icc_self hp')) hp heq.symm
    obtain ⟨q₁, p₁, hp₁, hne₁⟩ := hnonlam
    exact hne₁ (hall q₁ p₁ hp₁)
  refine ⟨fun q p hp ↦ ?_, fun q ↦ ?_⟩
  · rcases eq_or_lt_of_le hp.2 with rfl | hp_lt1
    · refine lt_of_le_of_ne (hle_s q 1 (right_mem_Icc.mpr zero_le_one)) fun heq ↦ ?_
      have hmin_q : IsMinOn (fun q' ↦ h q' 1) Set.univ q := fun q' _ ↦ by
        change h q 1 ≤ h q' 1
        rw [← heq]; exact hle_s q' 1 (right_mem_Icc.mpr zero_le_one)
      have hq0 : stripDerivQ h q 1 = 0 := by
        have hd := hasDerivAt_stripDerivQ_of_contDiffOn_one
          (hh.memStripC2Holder.contDiffOn.of_le one_le_two) (q := q)
          (right_mem_Icc.mpr zero_le_one)
        rw [← stripDerivQ_eq_fderivWithin_of_contDiffOn_one
          (hh.memStripC2Holder.contDiffOn.of_le one_le_two)
          (right_mem_Icc.mpr zero_le_one)] at hd
        exact (hmin_q.isLocalMin Filter.univ_mem).hasDerivAt_eq_zero hd
      have hhopf := djDiff_hopf_top hω_cont hh hsol_s (a := q - 1) (b := q + 1)
        (by linarith) (by linarith) (fun q' _ p' hp' ↦ hopen_s q' p' hp') heq.symm
      rw [stripDerivP_laminarStripHeight hΩ hs q (right_mem_Icc.mpr zero_le_one)] at hhopf
      have hp_pos_h : 0 < stripDerivP h q 1 := hh.stripDerivP_pos (right_mem_Icc.mpr zero_le_one)
      have hfrac_gt : 1 / (2 * (laminarDerivProfile Ω s 1) ^ 2) <
          1 / (2 * (stripDerivP h q 1) ^ 2) :=
        one_div_lt_one_div_of_lt (by positivity)
          (by nlinarith [pow_lt_pow_left₀ hhopf hp_pos_h.le two_ne_zero])
      have hr_eq := hh.top_bernoulli q
      rw [hq0, sq, mul_zero, add_zero, ← heq] at hr_eq
      have hRs : 1 / (2 * (laminarDerivProfile Ω s 1) ^ 2) + laminarHeightProfile Ω s 1 = r := by
        rw [← hbern, laminarBernoulli_apply, laminarDepth_apply,
          interior_bernoulli_laminarDerivProfile (hs.radicand_pos (right_mem_Icc.mpr zero_le_one))]
      linarith
    · exact hopen_s q p ⟨hp.1, hp_lt1⟩
  · have hhopf := djDiff_hopf_bot hω_cont hh hsol_s (a := q - 1) (b := q + 1) (q₀ := q)
      (by linarith) (by linarith) (fun q' _ p' hp' ↦ hopen_s q' p' hp')
      (by rw [hh.bot_zero, laminarStripHeight_apply, laminarHeightProfile_zero])
    rwa [stripDerivP_laminarStripHeight hΩ hs q (left_mem_Icc.mpr zero_le_one)] at hhopf

end SlidingLaminarProfiles

/-! ### Part 2: Uniform $C^2$ tail convergence, Sandwich Lemma, and Tail Comparison Principle -/

section TailComparison

/-- Uniform $C^2$ convergence at infinity: combining uniform $C^1$ convergence with the global
$\gamma$-Hölder second-derivative bound and the closed-strip PDE yields uniform convergence of
$(h_{qq}, h_{qp}, h_{pp})$ to $(0, 0, \omega H_p^3)$ as $|q| \to \infty$. -/
theorem tendsto_second_derivs_atInfty {γ : ℝ} {ω : ℝ → ℝ}
    (hω : IsStripHolderVorticity γ ω) {r s : ℝ}
    (hs : IsAdmissibleLaminarSpeed (vorticityPrimitive ω) s)
    {h : ℝ → ℝ → ℝ} (hh : IsDubreilJacotinHeightSolution γ ω r h)
    (htend : TendstoLaminarInStripAtInfty (vorticityPrimitive ω) s h) :
    ∀ ε > 0, ∃ Q : ℝ, ∀ q : ℝ, Q ≤ |q| → ∀ p ∈ Icc (0 : ℝ) 1,
      |stripDerivQQ h q p| < ε ∧ |stripDerivQP h q p| < ε ∧
        |stripDerivPP h q p - ω p * (laminarDerivProfile (vorticityPrimitive ω) s p) ^ 3| < ε := by
  set Ω := vorticityPrimitive ω
  have hω_cont := hω.continuousOn
  have hΩ := continuousOn_vorticityPrimitive_Icc hω_cont
  obtain ⟨B, H, hB, hH, hbdd, hhold⟩ := hh.memStripC2Holder.exists_common_bounds
  have hγ₀ := hh.memStripC2Holder.gamma_pos
  have hQ1 := contDiffOn_stripDerivQ_of_contDiffOn_two hh.memStripC2Holder.contDiffOn
  have hP1 := contDiffOn_stripDerivP_of_contDiffOn_two hh.memStripC2Holder.contDiffOn
  -- First prove uniform convergence of `h_qq` and `h_qp` to `0`.
  have hqq_qp : ∀ ε > 0, ∃ Q : ℝ, ∀ q : ℝ, Q ≤ |q| → ∀ p ∈ Icc (0 : ℝ) 1,
      |stripDerivQQ h q p| < ε ∧ |stripDerivQP h q p| < ε := by
    intro ε hε
    set δ := (ε / (2 * (H + 1))) ^ γ⁻¹
    have hδ : 0 < δ := Real.rpow_pos_of_pos (by positivity) _
    have hHδ : H * δ ^ γ < ε / 2 := by
      have hpow : δ ^ γ = ε / (2 * (H + 1)) := by
        dsimp only [δ]
        rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hγ₀.ne', Real.rpow_one]
      rw [hpow]
      have h1 : H / (H + 1) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
      have h2 : H * (ε / (2 * (H + 1))) = (H / (H + 1)) * (ε / 2) := by field_simp
      rw [h2]; nlinarith
    obtain ⟨Q₁, hQ₁⟩ := htend (ε * δ / 6) (by positivity)
    refine ⟨max Q₁ 0 + δ, fun q hq p hp ↦ ?_⟩
    have hq_ge : Q₁ ≤ |q| := by linarith [le_max_left Q₁ 0]
    have hq_shift : Q₁ ≤ |q + δ| := by
      have htri : |q| - δ ≤ |q + δ| := by
        have := abs_sub_abs_le_abs_sub (q + δ) δ
        rw [add_sub_cancel_right, abs_of_pos hδ] at this
        have := abs_add_le (q + δ) (-δ)
        rw [add_neg_cancel_right, abs_neg, abs_of_pos hδ] at this
        linarith
      linarith [le_max_left Q₁ 0]
    -- `h_qq` by MVT on `[q, q + δ]` + Hölder.
    have hqq_lt : |stripDerivQQ h q p| < ε := by
      have hdiff : ∀ x ∈ Icc q (q + δ), HasDerivAt (fun q' ↦ stripDerivQ h q' p)
          (stripDerivQQ h x p) x := fun x _ ↦ by
        have hd := hasDerivAt_stripDerivQ_of_contDiffOn_one hQ1 (q := x) hp
        rwa [← stripDerivQ_eq_fderivWithin_of_contDiffOn_one hQ1 hp] at hd
      obtain ⟨c, hc, hmv⟩ := exists_hasDerivAt_eq_slope (fun q' ↦ stripDerivQ h q' p)
        (fun x ↦ stripDerivQQ h x p) (by linarith : q < q + δ)
        (fun x hx ↦ (hdiff x hx).continuousAt.continuousWithinAt)
        (fun x hx ↦ hdiff x (Ioo_subset_Icc_self hx))
      rw [add_sub_cancel_left] at hmv
      have hdist : dist (q, p) (c, p) ≤ δ := by
        rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_self, abs_zero,
          max_eq_left (abs_nonneg _), abs_of_nonpos (by linarith [hc.1])]
        linarith [hc.2]
      have hhold_c := (hhold (q, p) ⟨mem_univ _, hp⟩ (c, p) ⟨mem_univ _, hp⟩).1
      have hpow_le : dist (q, p) (c, p) ^ γ ≤ δ ^ γ :=
        Real.rpow_le_rpow dist_nonneg hdist hγ₀.le
      have hqq_c : |stripDerivQQ h c p| < ε / 2 := by
        rw [hmv, abs_div, abs_of_pos hδ]
        have h1 := (hQ₁ (q + δ) hq_shift p hp).2.1
        have h2 := (hQ₁ q hq_ge p hp).2.1
        have hnum : |stripDerivQ h (q + δ) p - stripDerivQ h q p| < ε * δ / 3 := by
          have := abs_sub (stripDerivQ h (q + δ) p) (stripDerivQ h q p)
          linarith
        rw [div_lt_iff₀ hδ]; nlinarith
      calc |stripDerivQQ h q p|
          = |(stripDerivQQ h q p - stripDerivQQ h c p) + stripDerivQQ h c p| := by ring_nf
        _ ≤ |stripDerivQQ h q p - stripDerivQQ h c p| + |stripDerivQQ h c p| := abs_add_le _ _
        _ ≤ H * dist (q, p) (c, p) ^ γ + |stripDerivQQ h c p| := by linarith
        _ ≤ H * δ ^ γ + |stripDerivQQ h c p| := by nlinarith
        _ < ε := by linarith
    -- `h_qp` by MVT on `[q, q + δ]` applied to `q' ↦ h_p(q', p) - H_p(p; s)` + Hölder.
    have hqp_lt : |stripDerivQP h q p| < ε := by
      have hdiff : ∀ x ∈ Icc q (q + δ),
          HasDerivAt (fun q' ↦ stripDerivP h q' p - laminarDerivProfile Ω s p)
            (stripDerivQP h x p) x := fun x _ ↦ by
        have hd := hasDerivAt_stripDerivQ_of_contDiffOn_one hP1 (q := x) hp
        rw [← stripDerivQ_eq_fderivWithin_of_contDiffOn_one hP1 hp] at hd
        exact hd.sub_const _
      obtain ⟨c, hc, hmv⟩ := exists_hasDerivAt_eq_slope
        (fun q' ↦ stripDerivP h q' p - laminarDerivProfile Ω s p)
        (fun x ↦ stripDerivQP h x p) (by linarith : q < q + δ)
        (fun x hx ↦ (hdiff x hx).continuousAt.continuousWithinAt)
        (fun x hx ↦ hdiff x (Ioo_subset_Icc_self hx))
      rw [add_sub_cancel_left] at hmv
      have hdist : dist (q, p) (c, p) ≤ δ := by
        rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_self, abs_zero,
          max_eq_left (abs_nonneg _), abs_of_nonpos (by linarith [hc.1])]
        linarith [hc.2]
      have hhold_c := (hhold (q, p) ⟨mem_univ _, hp⟩ (c, p) ⟨mem_univ _, hp⟩).2.1
      have hpow_le : dist (q, p) (c, p) ^ γ ≤ δ ^ γ :=
        Real.rpow_le_rpow dist_nonneg hdist hγ₀.le
      have hqp_c : |stripDerivQP h c p| < ε / 2 := by
        rw [hmv, abs_div, abs_of_pos hδ]
        have h1 := (hQ₁ (q + δ) hq_shift p hp).2.2
        have h2 := (hQ₁ q hq_ge p hp).2.2
        have hnum : |(stripDerivP h (q + δ) p - laminarDerivProfile Ω s p) -
            (stripDerivP h q p - laminarDerivProfile Ω s p)| < ε * δ / 3 := by
          have := abs_sub (stripDerivP h (q + δ) p - laminarDerivProfile Ω s p)
            (stripDerivP h q p - laminarDerivProfile Ω s p)
          linarith
        rw [div_lt_iff₀ hδ]; nlinarith
      calc |stripDerivQP h q p|
          = |(stripDerivQP h q p - stripDerivQP h c p) + stripDerivQP h c p| := by ring_nf
        _ ≤ |stripDerivQP h q p - stripDerivQP h c p| + |stripDerivQP h c p| := abs_add_le _ _
        _ ≤ H * dist (q, p) (c, p) ^ γ + |stripDerivQP h c p| := by linarith
        _ ≤ H * δ ^ γ + |stripDerivQP h c p| := by nlinarith
        _ < ε := by linarith
    exact ⟨hqq_lt, hqp_lt⟩
  -- Now deduce `h_pp → ω H_p^3` directly from the closed-strip PDE!
  intro ε hε
  obtain ⟨mH, MH, hmH, hMH, hHp_bdd⟩ := exists_laminarDerivProfile_min_max hΩ hs
  obtain ⟨Mω, hMω⟩ := isCompact_Icc.exists_bound_of_continuousOn hω_cont
  set Mω' := max Mω 0
  have hMω' : 0 ≤ Mω' := le_max_right _ _
  set C1 := Mω' * (3 * (B + MH) ^ 2 + MH ^ 3) + 2 * B + B ^ 2 + 1
  have hC1 : 0 < C1 := by positivity
  set η := min (min ε 1) (ε / (4 * C1))
  have hη : 0 < η := lt_min (lt_min hε zero_lt_one) (by positivity)
  obtain ⟨Q₁, hQ₁⟩ := htend η hη
  obtain ⟨Q₂, hQ₂⟩ := hqq_qp η hη
  refine ⟨max Q₁ Q₂, fun q hq p hp ↦ ?_⟩
  obtain ⟨_, hq_lt, hp_lt⟩ := hQ₁ q ((le_max_left _ _).trans hq) p hp
  obtain ⟨hqq_lt, hqp_lt⟩ := hQ₂ q ((le_max_right _ _).trans hq) p hp
  have hη_le_ε : η ≤ ε := le_trans (min_le_left _ _) (min_le_left _ _)
  refine ⟨hqq_lt.trans_le hη_le_ε, hqp_lt.trans_le hη_le_ε, ?_⟩
  -- Solve `dubreilJacotinOp ω h q p = 0` for `stripDerivPP h q p`.
  have hpde := hh.pde_closed hω_cont (q := q) hp
  rw [dubreilJacotinOp_apply] at hpde
  have hp_pos : 0 < stripDerivP h q p := hh.stripDerivP_pos hp
  have hden_pos : 0 < 1 + (stripDerivQ h q p) ^ 2 := by positivity
  have hpp_eq : stripDerivPP h q p =
      ((stripDerivP h q p) ^ 2 / (1 + (stripDerivQ h q p) ^ 2)) *
        (ω p * stripDerivP h q p +
          2 * (stripDerivQ h q p / stripDerivP h q p) * stripDerivQP h q p -
          stripDerivQQ h q p) := by
    have h1 : (1 + (stripDerivQ h q p) ^ 2) / (stripDerivP h q p) ^ 2 * stripDerivPP h q p =
        ω p * stripDerivP h q p +
          2 * (stripDerivQ h q p / stripDerivP h q p) * stripDerivQP h q p -
          stripDerivQQ h q p := by linarith
    field_simp [hp_pos.ne', hden_pos.ne'] at h1 ⊢
    linarith
  have hdecomp : stripDerivPP h q p - ω p * (laminarDerivProfile Ω s p) ^ 3 =
      ω p * ((stripDerivP h q p) ^ 3 - (laminarDerivProfile Ω s p) ^ 3) /
          (1 + (stripDerivQ h q p) ^ 2) -
        ω p * (laminarDerivProfile Ω s p) ^ 3 * (stripDerivQ h q p) ^ 2 /
          (1 + (stripDerivQ h q p) ^ 2) +
        (2 * stripDerivP h q p * stripDerivQ h q p * stripDerivQP h q p -
          (stripDerivP h q p) ^ 2 * stripDerivQQ h q p) /
          (1 + (stripDerivQ h q p) ^ 2) := by
    rw [hpp_eq]
    field_simp [hp_pos.ne', hden_pos.ne']
    ring
  have hhpB : |stripDerivP h q p| ≤ B := (hbdd (q, p) ⟨mem_univ _, hp⟩).2.2.1
  have hHpM : |laminarDerivProfile Ω s p| ≤ MH := by
    rw [abs_of_pos (hmH.trans_le (hHp_bdd p hp).1)]; exact (hHp_bdd p hp).2
  have hωp : |ω p| ≤ Mω' := by
    have hb := hMω p hp
    rw [Real.norm_eq_abs] at hb
    exact hb.trans (le_max_left _ _)
  have hden_ge1 : (1 : ℝ) ≤ 1 + (stripDerivQ h q p) ^ 2 := by
    nlinarith [sq_nonneg (stripDerivQ h q p)]
  have hη1 : η ≤ 1 := le_trans (min_le_left _ _) (min_le_right _ _)
  -- Bound each of the 3 terms by `C1 * η`.
  have hterm1 : |ω p * ((stripDerivP h q p) ^ 3 - (laminarDerivProfile Ω s p) ^ 3) /
      (1 + (stripDerivQ h q p) ^ 2)| ≤ Mω' * (3 * (B + MH) ^ 2) * η := by
    rw [abs_div, abs_of_pos hden_pos]
    refine (div_le_self (abs_nonneg _) hden_ge1).trans ?_
    rw [abs_mul]
    have hcube : |(stripDerivP h q p) ^ 3 - (laminarDerivProfile Ω s p) ^ 3| ≤
        3 * (B + MH) ^ 2 * η := by
      have hfac : (stripDerivP h q p) ^ 3 - (laminarDerivProfile Ω s p) ^ 3 =
          (stripDerivP h q p - laminarDerivProfile Ω s p) *
            ((stripDerivP h q p) ^ 2 + stripDerivP h q p * laminarDerivProfile Ω s p +
              (laminarDerivProfile Ω s p) ^ 2) := by ring
      rw [hfac, abs_mul]
      have hquad : |(stripDerivP h q p) ^ 2 + stripDerivP h q p * laminarDerivProfile Ω s p +
          (laminarDerivProfile Ω s p) ^ 2| ≤ 3 * (B + MH) ^ 2 := by
        have h1 : |stripDerivP h q p| ≤ B + MH := by linarith
        have h2 : |laminarDerivProfile Ω s p| ≤ B + MH := by linarith
        have hsq1 : (stripDerivP h q p) ^ 2 ≤ (B + MH) ^ 2 :=
          sq_le_sq.mpr (by rw [abs_of_nonneg (by positivity : 0 ≤ B + MH)]; exact h1)
        have hsq2 : (laminarDerivProfile Ω s p) ^ 2 ≤ (B + MH) ^ 2 :=
          sq_le_sq.mpr (by rw [abs_of_nonneg (by positivity : 0 ≤ B + MH)]; exact h2)
        have hprod : |stripDerivP h q p * laminarDerivProfile Ω s p| ≤ (B + MH) ^ 2 := by
          rw [abs_mul]; nlinarith [abs_nonneg (stripDerivP h q p),
            abs_nonneg (laminarDerivProfile Ω s p)]
        calc |(stripDerivP h q p) ^ 2 + stripDerivP h q p * laminarDerivProfile Ω s p +
              (laminarDerivProfile Ω s p) ^ 2|
            ≤ |(stripDerivP h q p) ^ 2 + stripDerivP h q p * laminarDerivProfile Ω s p| +
                |(laminarDerivProfile Ω s p) ^ 2| := abs_add_le _ _
          _ ≤ |(stripDerivP h q p) ^ 2| + |stripDerivP h q p * laminarDerivProfile Ω s p| +
                |(laminarDerivProfile Ω s p) ^ 2| := by
              have htri := abs_add_le ((stripDerivP h q p) ^ 2)
                (stripDerivP h q p * laminarDerivProfile Ω s p)
              linarith
          _ ≤ 3 * (B + MH) ^ 2 := by
              rw [abs_of_nonneg (sq_nonneg (stripDerivP h q p)),
                abs_of_nonneg (sq_nonneg (laminarDerivProfile Ω s p))]
              linarith
      calc |stripDerivP h q p - laminarDerivProfile Ω s p| *
            |(stripDerivP h q p) ^ 2 + stripDerivP h q p * laminarDerivProfile Ω s p +
              (laminarDerivProfile Ω s p) ^ 2|
          ≤ η * (3 * (B + MH) ^ 2) := mul_le_mul hp_lt.le hquad (abs_nonneg _) hη.le
        _ = 3 * (B + MH) ^ 2 * η := by ring
    calc |ω p| * |(stripDerivP h q p) ^ 3 - (laminarDerivProfile Ω s p) ^ 3|
        ≤ Mω' * (3 * (B + MH) ^ 2 * η) := mul_le_mul hωp hcube (abs_nonneg _) hMω'
      _ = Mω' * (3 * (B + MH) ^ 2) * η := by ring
  have hterm2 : |ω p * (laminarDerivProfile Ω s p) ^ 3 * (stripDerivQ h q p) ^ 2 /
      (1 + (stripDerivQ h q p) ^ 2)| ≤ Mω' * MH ^ 3 * η := by
    rw [abs_div, abs_of_pos hden_pos]
    refine (div_le_self (abs_nonneg _) hden_ge1).trans ?_
    rw [abs_mul, abs_mul, abs_pow, abs_pow]
    have hq2 : |stripDerivQ h q p| ^ 2 ≤ η := by
      calc |stripDerivQ h q p| ^ 2 = |stripDerivQ h q p| * |stripDerivQ h q p| := sq _
        _ ≤ 1 * η := mul_le_mul (hq_lt.le.trans hη1) hq_lt.le (abs_nonneg _) zero_le_one
        _ = η := one_mul η
    have hHp3 : |laminarDerivProfile Ω s p| ^ 3 ≤ MH ^ 3 := pow_le_pow_left₀ (abs_nonneg _) hHpM 3
    exact mul_le_mul (mul_le_mul hωp hHp3 (by positivity) hMω') hq2 (by positivity) (by positivity)
  have hterm3 : |(2 * stripDerivP h q p * stripDerivQ h q p * stripDerivQP h q p -
      (stripDerivP h q p) ^ 2 * stripDerivQQ h q p) / (1 + (stripDerivQ h q p) ^ 2)| ≤
      (2 * B + B ^ 2) * η := by
    rw [abs_div, abs_of_pos hden_pos]
    refine (div_le_self (abs_nonneg _) hden_ge1).trans ?_
    refine (abs_sub _ _).trans ?_
    have h1 : |2 * stripDerivP h q p * stripDerivQ h q p * stripDerivQP h q p| ≤ 2 * B * η := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have hqp_prod : |stripDerivQ h q p| * |stripDerivQP h q p| ≤ η := by
        calc |stripDerivQ h q p| * |stripDerivQP h q p|
            ≤ 1 * η := mul_le_mul (hq_lt.le.trans hη1) hqp_lt.le (abs_nonneg _) zero_le_one
          _ = η := one_mul η
      calc 2 * |stripDerivP h q p| * |stripDerivQ h q p| * |stripDerivQP h q p|
          = 2 * |stripDerivP h q p| * (|stripDerivQ h q p| * |stripDerivQP h q p|) := by ring
        _ ≤ 2 * B * η := mul_le_mul (mul_le_mul_of_nonneg_left hhpB (by norm_num))
            hqp_prod (by positivity) (by positivity)
    have h2 : |(stripDerivP h q p) ^ 2 * stripDerivQQ h q p| ≤ B ^ 2 * η := by
      rw [abs_mul, abs_pow]
      exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hhpB 2) hqq_lt.le (abs_nonneg _)
        (sq_nonneg B)
    linarith
  have hη_C1 : C1 * η ≤ ε / 4 := by
    have h := min_le_right (min ε 1) (ε / (4 * C1))
    have : 4 * C1 * η ≤ ε := by rwa [le_div_iff₀ (by positivity), mul_comm] at h
    linarith
  rw [hdecomp]
  have hsum :
      |ω p * ((stripDerivP h q p) ^ 3 - (laminarDerivProfile Ω s p) ^ 3) /
            (1 + (stripDerivQ h q p) ^ 2) -
          ω p * (laminarDerivProfile Ω s p) ^ 3 * (stripDerivQ h q p) ^ 2 /
            (1 + (stripDerivQ h q p) ^ 2) +
        (2 * stripDerivP h q p * stripDerivQ h q p * stripDerivQP h q p -
          (stripDerivP h q p) ^ 2 * stripDerivQQ h q p) /
          (1 + (stripDerivQ h q p) ^ 2)| ≤ C1 * η := by
    calc _ ≤ |ω p * ((stripDerivP h q p) ^ 3 - (laminarDerivProfile Ω s p) ^ 3) /
            (1 + (stripDerivQ h q p) ^ 2) -
          ω p * (laminarDerivProfile Ω s p) ^ 3 * (stripDerivQ h q p) ^ 2 /
            (1 + (stripDerivQ h q p) ^ 2)| +
        |(2 * stripDerivP h q p * stripDerivQ h q p * stripDerivQP h q p -
          (stripDerivP h q p) ^ 2 * stripDerivQQ h q p) /
          (1 + (stripDerivQ h q p) ^ 2)| := abs_add_le _ _
      _ ≤ |ω p * ((stripDerivP h q p) ^ 3 - (laminarDerivProfile Ω s p) ^ 3) /
            (1 + (stripDerivQ h q p) ^ 2)| +
          |ω p * (laminarDerivProfile Ω s p) ^ 3 * (stripDerivQ h q p) ^ 2 /
            (1 + (stripDerivQ h q p) ^ 2)| +
          |(2 * stripDerivP h q p * stripDerivQ h q p * stripDerivQP h q p -
            (stripDerivP h q p) ^ 2 * stripDerivQQ h q p) /
            (1 + (stripDerivQ h q p) ^ 2)| := by
          linarith [abs_sub
            (ω p * ((stripDerivP h q p) ^ 3 - (laminarDerivProfile Ω s p) ^ 3) /
              (1 + (stripDerivQ h q p) ^ 2))
            (ω p * (laminarDerivProfile Ω s p) ^ 3 * (stripDerivQ h q p) ^ 2 /
              (1 + (stripDerivQ h q p) ^ 2))]
      _ ≤ Mω' * (3 * (B + MH) ^ 2) * η + Mω' * MH ^ 3 * η + (2 * B + B ^ 2) * η := by
          linarith [hterm1, hterm2, hterm3]
      _ ≤ C1 * η := by
          have hsub : Mω' * (3 * (B + MH) ^ 2) + Mω' * MH ^ 3 + (2 * B + B ^ 2) ≤ C1 := by
            dsimp only [C1]; linarith
          have hmul := mul_le_mul_of_nonneg_right hsub hη.le
          linarith
  linarith

/-- Uniform linear lower bound $c_R p \le h(q, p) - H(p; s)$ on any compact box
$[-R, R] \times [0, 1]$, deduced from strict positive elevation and strict bottom-derivative
elevation. -/
theorem exists_linear_lower_bound_on_Icc {γ : ℝ} {ω : ℝ → ℝ}
    (hω : IsStripHolderVorticity γ ω) {r s : ℝ}
    (hs : IsAdmissibleLaminarSpeed (vorticityPrimitive ω) s)
    {h : ℝ → ℝ → ℝ} (hh : IsDubreilJacotinHeightSolution γ ω r h)
    (helev : ∀ q : ℝ, ∀ p ∈ Ioc (0 : ℝ) 1, laminarHeightProfile (vorticityPrimitive ω) s p < h q p)
    (hbot : ∀ q : ℝ, laminarDerivProfile (vorticityPrimitive ω) s 0 < stripDerivP h q 0)
    (R : ℝ) (hR : 0 ≤ R) :
    ∃ c > 0, ∀ q ∈ Icc (-R) R, ∀ p ∈ Icc (0 : ℝ) 1,
      c * p ≤ h q p - laminarHeightProfile (vorticityPrimitive ω) s p := by
  set Ω := vorticityPrimitive ω
  have hΩ := continuousOn_vorticityPrimitive_Icc hω.continuousOn
  have hsol_s := isDubreilJacotinHeightSolution_laminarStripHeight hω hs
  have hP_cont : ContinuousOn
      (fun z : ℝ × ℝ ↦ stripDerivP h z.1 z.2 - laminarDerivProfile Ω s z.2)
      (Icc (-R) R ×ˢ Icc (0 : ℝ) 1) :=
    ((continuousOn_stripDerivP_of_contDiffOn_one
      (hh.memStripC2Holder.contDiffOn.of_le one_le_two)).mono
      (t := Icc (-R) R ×ˢ Icc (0 : ℝ) 1) (fun _ hz ↦ ⟨mem_univ _, hz.2⟩)).sub
      ((continuousOn_laminarDerivProfile hΩ hs).comp
        (continuous_snd.continuousOn (s := Icc (-R) R ×ˢ Icc (0 : ℝ) 1))
        fun _ hz ↦ hz.2)
  have hbot_cont : ContinuousOn (fun q ↦ stripDerivP h q 0 - laminarDerivProfile Ω s 0)
      (Icc (-R) R) :=
    hP_cont.comp (continuousOn_id.prodMk continuousOn_const)
      fun q hq ↦ ⟨hq, left_mem_Icc.mpr zero_le_one⟩
  obtain ⟨q₀, hq₀, hq₀_min⟩ :=
    isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr (by linarith)) hbot_cont
  set m₀ := (stripDerivP h q₀ 0 - laminarDerivProfile Ω s 0) / 2
  have hm₀ : 0 < m₀ := by dsimp only [m₀]; linarith [hbot q₀]
  have huc := (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hP_cont
  obtain ⟨δ₀, hδ₀, hδ₀_prop⟩ := Metric.uniformContinuousOn_iff.mp huc m₀ hm₀
  set δ := min (δ₀ / 2) 1
  have hδ_pos : 0 < δ := lt_min (by positivity) zero_lt_one
  have hδ_le1 : δ ≤ 1 := min_le_right _ _
  have hsmall : ∀ q ∈ Icc (-R) R, ∀ p ∈ Icc 0 δ,
      m₀ * p ≤ h q p - laminarHeightProfile Ω s p := by
    intro q hq p hp
    rcases eq_or_lt_of_le hp.1 with rfl | hp_pos
    · simp [hh.bot_zero q]
    have hsub : Icc (0 : ℝ) p ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_right (hp.2.trans hδ_le1)
    have hcont : ContinuousOn (fun p' ↦ h q p' - laminarHeightProfile Ω s p') (Icc 0 p) :=
      ((hh.memStripC2Holder.contDiffOn.continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
        (fun _ hp' ↦ ⟨mem_univ q, hp'⟩)).sub (continuousOn_laminarHeightProfile hΩ hs)).mono hsub
    have hdiff : ∀ y ∈ Ioo (0 : ℝ) p, HasDerivAt (fun p' ↦ h q p' - laminarHeightProfile Ω s p')
        (stripDerivP h q y - laminarDerivProfile Ω s y) y := by
      intro y hy
      have hy1 : y ∈ Ioo (0 : ℝ) 1 := ⟨hy.1, hy.2.trans_le (hp.2.trans hδ_le1)⟩
      have hyI : y ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hy1
      have hd1 := hasDerivWithinAt_stripDerivP_of_contDiffOn_one
        (hh.memStripC2Holder.contDiffOn.of_le one_le_two) (q := q) hyI
      rw [← stripDerivP_eq_fderivWithin_of_contDiffOn_one
        (hh.memStripC2Holder.contDiffOn.of_le one_le_two) hyI] at hd1
      exact (hd1.sub (hasDerivWithinAt_laminarHeightProfile hΩ hs hyI)).hasDerivAt
        (Icc_mem_nhds hy1.1 hy1.2)
    obtain ⟨c, hc, hmv⟩ := exists_hasDerivAt_eq_slope _ _ hp_pos hcont hdiff
    rw [hh.bot_zero q, laminarHeightProfile_zero, sub_self, sub_zero, sub_zero,
      eq_div_iff hp_pos.ne'] at hmv
    have hdist : dist (q, c) (q, (0 : ℝ)) < δ₀ := by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_self, abs_zero, sub_zero,
        max_eq_right (abs_nonneg _), abs_of_pos hc.1]
      linarith [hc.2, hp.2, min_le_left (δ₀ / 2) (1 : ℝ)]
    have hclose := hδ₀_prop (q, c) ⟨hq, hsub (Ioo_subset_Icc_self hc)⟩
      (q, 0) ⟨hq, left_mem_Icc.mpr zero_le_one⟩ hdist
    rw [Real.dist_eq, abs_lt] at hclose
    have hbot_q : 2 * m₀ ≤ stripDerivP h q 0 - laminarDerivProfile Ω s 0 := by
      have hmin_q : stripDerivP h q₀ 0 - laminarDerivProfile Ω s 0 ≤
          stripDerivP h q 0 - laminarDerivProfile Ω s 0 := hq₀_min hq
      dsimp only [m₀]; linarith
    nlinarith
  have hcomp_hi : IsCompact (Icc (-R) R ×ˢ Icc δ 1) := isCompact_Icc.prod isCompact_Icc
  have hne_hi : (Icc (-R) R ×ˢ Icc δ 1).Nonempty :=
    (nonempty_Icc.mpr (by linarith)).prod (nonempty_Icc.mpr hδ_le1)
  have hdiff_cont : ContinuousOn (fun z : ℝ × ℝ ↦ h z.1 z.2 - laminarHeightProfile Ω s z.2)
      (Icc (-R) R ×ˢ Icc δ 1) :=
    (hh.memStripC2Holder.contDiffOn.continuousOn.mono
      (t := Icc (-R) R ×ˢ Icc δ 1)
      fun _ hz ↦ ⟨mem_univ _, hδ_pos.le.trans hz.2.1, hz.2.2⟩).sub
      ((continuousOn_laminarHeightProfile hΩ hs).comp
        (continuous_snd.continuousOn (s := Icc (-R) R ×ˢ Icc δ 1))
        fun _ hz ↦ ⟨hδ_pos.le.trans hz.2.1, hz.2.2⟩)
  obtain ⟨z₁, hz₁, hz₁_min⟩ := hcomp_hi.exists_isMinOn hne_hi hdiff_cont
  set m₁ := h z₁.1 z₁.2 - laminarHeightProfile Ω s z₁.2
  have hm₁ : 0 < m₁ := sub_pos.mpr (helev z₁.1 z₁.2 ⟨hδ_pos.trans_le hz₁.2.1, hz₁.2.2⟩)
  refine ⟨min m₀ m₁, lt_min hm₀ hm₁, fun q hq p hp ↦ ?_⟩
  by_cases hpδ : p ≤ δ
  · calc min m₀ m₁ * p ≤ m₀ * p := mul_le_mul_of_nonneg_right (min_le_left _ _) hp.1
      _ ≤ h q p - laminarHeightProfile Ω s p := hsmall q hq p ⟨hp.1, hpδ⟩
  · push Not at hpδ
    have hmin_qp : m₁ ≤ h q p - laminarHeightProfile Ω s p :=
      hz₁_min (show (q, p) ∈ Icc (-R) R ×ˢ Icc δ 1 from ⟨hq, hpδ.le, hp.2⟩)
    calc min m₀ m₁ * p ≤ m₁ * 1 := mul_le_mul (min_le_right _ _) hp.2 hp.1 hm₁.le
      _ = m₁ := mul_one m₁
      _ ≤ h q p - laminarHeightProfile Ω s p := hmin_qp

/-- Explicit supercritical strict supersolution $g \in C^2([0, 1])$ satisfying the interior
linearized inequality and top Bernoulli barrier inequality uniformly in an $\eta$-neighborhood of
the laminar $C^2$ jet. -/
private lemma exists_tail_supersolution {γ : ℝ} {ω : ℝ → ℝ}
    (hω : IsStripHolderVorticity γ ω) {s : ℝ}
    (hs : IsAdmissibleLaminarSpeed (vorticityPrimitive ω) s)
    (hdisp : laminarDispersionIntegral (vorticityPrimitive ω) s < 1) :
    ∃ (α η : ℝ) (g g' g'' : ℝ → ℝ), 0 < α ∧ 0 < η ∧ ContDiffOn ℝ 2 g (Icc (0 : ℝ) 1) ∧
      (∀ p ∈ Icc (0 : ℝ) 1, HasDerivWithinAt g (g' p) (Icc (0 : ℝ) 1) p) ∧
      (∀ p ∈ Icc (0 : ℝ) 1, HasDerivWithinAt g' (g'' p) (Icc (0 : ℝ) 1) p) ∧
      (∀ p ∈ Icc (0 : ℝ) 1, α ≤ g p) ∧
      (∀ p ∈ Icc (0 : ℝ) 1, ∀ q₁ p₁ q₂ p₂ qp₂ pp₂ : ℝ,
        |q₁| < η → |p₁ - laminarDerivProfile (vorticityPrimitive ω) s p| < η →
        |q₂| < η → |p₂ - laminarDerivProfile (vorticityPrimitive ω) s p| < η →
        |qp₂| < η → |pp₂ - ω p * (laminarDerivProfile (vorticityPrimitive ω) s p) ^ 3| < η →
        (1 + q₁ ^ 2) / p₁ ^ 2 * g'' p +
          (-((1 + q₂ ^ 2) * (p₁ + p₂)) / (p₁ ^ 2 * p₂ ^ 2) * pp₂ +
            2 * q₂ / (p₁ * p₂) * qp₂ - ω p) * g' p < 0 ∧
        (p = 1 → g 1 < (1 + q₂ ^ 2) * (p₁ + p₂) / (2 * p₁ ^ 2 * p₂ ^ 2) * g' 1)) := by
  set Ω := vorticityPrimitive ω
  have hω_cont := hω.continuousOn
  have hΩ := continuousOn_vorticityPrimitive_Icc hω_cont
  have hdisp_pos := laminarDispersionIntegral_pos hΩ hs
  obtain ⟨mH, _, hmH, _, hHp_bdd⟩ := exists_laminarDerivProfile_min_max hΩ hs
  set α : ℝ := (1 - laminarDispersionIntegral Ω s) / 4
  have hα_pos : 0 < α := by dsimp only [α]; linarith
  have hα_lt : α < 1 / 4 := by dsimp only [α]; linarith
  let g : ℝ → ℝ := fun p ↦ α + ∫ τ in (0 : ℝ)..p, (1 - α * τ) * (laminarDerivProfile Ω s τ) ^ 3
  let g' : ℝ → ℝ := fun p ↦ (1 - α * p) * (laminarDerivProfile Ω s p) ^ 3
  let g'' : ℝ → ℝ := fun p ↦
    -α * (laminarDerivProfile Ω s p) ^ 3 +
      3 * (1 - α * p) * ω p * (laminarDerivProfile Ω s p) ^ 5
  have hg'_cont : ContinuousOn g' (Icc (0 : ℝ) 1) :=
    (continuousOn_const.sub (continuousOn_const.mul continuousOn_id)).mul
      ((continuousOn_laminarDerivProfile hΩ hs).pow 3)
  have hg''_cont : ContinuousOn g'' (Icc (0 : ℝ) 1) :=
    (continuousOn_const.mul ((continuousOn_laminarDerivProfile hΩ hs).pow 3)).add
      (((continuousOn_const.mul
        (continuousOn_const.sub (continuousOn_const.mul continuousOn_id))).mul hω_cont).mul
        ((continuousOn_laminarDerivProfile hΩ hs).pow 5))
  have hdg : ∀ p ∈ Icc (0 : ℝ) 1, HasDerivWithinAt g (g' p) (Icc (0 : ℝ) 1) p := by
    intro p hp; have : Fact (p ∈ Icc (0 : ℝ) 1) := ⟨hp⟩
    have hint : HasDerivWithinAt (fun x ↦ ∫ τ in (0 : ℝ)..x, g' τ) (g' p) (Icc (0 : ℝ) 1) p :=
      integral_hasDerivWithinAt_right
        ((hg'_cont.mono (Icc_subset_Icc_right hp.2)).intervalIntegrable_of_Icc hp.1)
        (hg'_cont.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc p) (hg'_cont p hp)
    exact hint.const_add α
  have hdg' : ∀ p ∈ Icc (0 : ℝ) 1, HasDerivWithinAt g' (g'' p) (Icc (0 : ℝ) 1) p := by
    intro p hp
    have hd1 : HasDerivWithinAt (fun τ : ℝ ↦ 1 - α * τ) (-α) (Icc (0 : ℝ) 1) p := by
      simpa using ((hasDerivAt_id p).const_mul α).const_sub 1 |>.hasDerivWithinAt
    have hd2 : HasDerivWithinAt (fun τ : ℝ ↦ (laminarDerivProfile Ω s τ) ^ 3)
        (3 * (laminarDerivProfile Ω s p) ^ 2 * (ω p * (laminarDerivProfile Ω s p) ^ 3))
        (Icc (0 : ℝ) 1) p :=
      (hasDerivWithinAt_laminarDerivProfile_Icc hω_cont hs hp).pow 3
    exact (hd1.mul hd2).congr_deriv (by dsimp [g'']; ring)
  have hg_cd : ContDiffOn ℝ 2 g (Icc (0 : ℝ) 1) := by
    have huniq := uniqueDiffOn_Icc (zero_lt_one : (0 : ℝ) < 1)
    have hg'_c1 : ContDiffOn ℝ 1 g' (Icc (0 : ℝ) 1) := by
      rw [show (1 : WithTop ℕ∞) = (0 : WithTop ℕ∞) + 1 from rfl,
        contDiffOn_succ_iff_derivWithin huniq]
      refine ⟨fun p hp ↦ (hdg' p hp).differentiableWithinAt, by simp,
        contDiffOn_zero.mpr <| hg''_cont.congr fun p hp ↦ (hdg' p hp).derivWithin (huniq p hp)⟩
    rw [show (2 : WithTop ℕ∞) = (1 : WithTop ℕ∞) + 1 from rfl,
      contDiffOn_succ_iff_derivWithin huniq]
    refine ⟨fun p hp ↦ (hdg p hp).differentiableWithinAt, by simp,
      hg'_c1.congr fun p hp ↦ (hdg p hp).derivWithin (huniq p hp)⟩
  have hg_ge_α : ∀ p ∈ Icc (0 : ℝ) 1, α ≤ g p := fun p hp ↦ by
    have hint_nn : 0 ≤ ∫ τ in (0 : ℝ)..p, g' τ :=
      intervalIntegral.integral_nonneg hp.1 fun τ hτ ↦ by
        have hτI : τ ∈ Icc (0 : ℝ) 1 := ⟨hτ.1, hτ.2.trans hp.2⟩
        exact mul_nonneg (by nlinarith [hτI.2]) (pow_nonneg (hmH.le.trans (hHp_bdd τ hτI).1) 3)
    dsimp only [g]; linarith
  have hg_top_gap : g 1 + 2 * α ≤ g' 1 / (laminarDerivProfile Ω s 1) ^ 3 := by
    have hI_le : ∫ τ in (0 : ℝ)..1, g' τ ≤ laminarDispersionIntegral Ω s := by
      rw [laminarDispersionIntegral_apply]
      refine intervalIntegral.integral_mono_on zero_le_one
        (hg'_cont.intervalIntegrable_of_Icc zero_le_one)
        (((continuousOn_laminarDerivProfile hΩ hs).pow 3).intervalIntegrable_of_Icc zero_le_one)
        fun τ hτ ↦ ?_
      have hpos3 : 0 ≤ (laminarDerivProfile Ω s τ) ^ 3 :=
        pow_nonneg (hmH.le.trans (hHp_bdd τ hτ).1) 3
      calc g' τ = (1 - α * τ) * (laminarDerivProfile Ω s τ) ^ 3 := rfl
        _ ≤ 1 * (laminarDerivProfile Ω s τ) ^ 3 :=
          mul_le_mul_of_nonneg_right (by nlinarith [hτ.1, hα_pos]) hpos3
        _ = (laminarDerivProfile Ω s τ) ^ 3 := one_mul _
    have hHp1_ne : laminarDerivProfile Ω s 1 ≠ 0 :=
      (hmH.trans_le (hHp_bdd 1 (right_mem_Icc.mpr zero_le_one)).1).ne'
    have hdiv : g' 1 / (laminarDerivProfile Ω s 1) ^ 3 = 1 - α := by
      dsimp only [g']; field_simp [hHp1_ne]
    rw [hdiv]; dsimp only [g, α] at hI_le ⊢; linarith
  have hg_ode : ∀ p ∈ Icc (0 : ℝ) 1,
      g'' p / (laminarDerivProfile Ω s p) ^ 2 - 3 * ω p * g' p =
        -α * laminarDerivProfile Ω s p := fun p hp ↦ by
    have hne : laminarDerivProfile Ω s p ≠ 0 := (hmH.trans_le (hHp_bdd p hp).1).ne'
    dsimp only [g', g'']; field_simp [hne]; ring
  set m0 := mH / 2
  have hm0 : 0 < m0 := by positivity
  let P7 := ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ
  let J : Set ℝ := Icc (-m0) m0
  let K : Set P7 := Icc (0 : ℝ) 1 ×ˢ J ×ˢ J ×ˢ J ×ˢ J ×ˢ J ×ˢ J
  have hK_comp : IsCompact K :=
    isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod
      (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)))))
  let p1f (z : P7) : ℝ := laminarDerivProfile Ω s z.1 + z.2.2.1
  let p2f (z : P7) : ℝ := laminarDerivProfile Ω s z.1 + z.2.2.2.2.1
  let pp2f (z : P7) : ℝ := ω z.1 * (laminarDerivProfile Ω s z.1) ^ 3 + z.2.2.2.2.2.2
  let F₁ (z : P7) : ℝ :=
    (1 + z.2.1 ^ 2) / (p1f z) ^ 2 * g'' z.1 +
      (-((1 + z.2.2.2.1 ^ 2) * (p1f z + p2f z)) / ((p1f z) ^ 2 * (p2f z) ^ 2) * pp2f z +
        2 * z.2.2.2.1 / (p1f z * p2f z) * z.2.2.2.2.2.1 - ω z.1) * g' z.1
  have hp1_pos : ∀ z ∈ K, 0 < p1f z := fun z hz ↦ by
    have h1 := (hHp_bdd z.1 hz.1).1; have h2 := hz.2.2.1.1; dsimp only [p1f, m0] at h2 ⊢; linarith
  have hp2_pos : ∀ z ∈ K, 0 < p2f z := fun z hz ↦ by
    have h1 := (hHp_bdd z.1 hz.1).1; have h2 := hz.2.2.2.2.1.1
    dsimp only [p2f, m0] at h2 ⊢; linarith
  have hHp_K : ContinuousOn (fun z : P7 ↦ laminarDerivProfile Ω s z.1) K :=
    (continuousOn_laminarDerivProfile hΩ hs).comp continuous_fst.continuousOn fun _ hz ↦ hz.1
  have hω_K : ContinuousOn (fun z : P7 ↦ ω z.1) K :=
    hω_cont.comp continuous_fst.continuousOn fun _ hz ↦ hz.1
  have hg'_K : ContinuousOn (fun z : P7 ↦ g' z.1) K :=
    hg'_cont.comp continuous_fst.continuousOn fun _ hz ↦ hz.1
  have hg''_K : ContinuousOn (fun z : P7 ↦ g'' z.1) K :=
    hg''_cont.comp continuous_fst.continuousOn fun _ hz ↦ hz.1
  have hp1_K : ContinuousOn p1f K :=
    hHp_K.add (continuous_fst.comp (continuous_snd.comp continuous_snd)).continuousOn
  have hp2_K : ContinuousOn p2f K :=
    hHp_K.add (continuous_fst.comp (continuous_snd.comp
      (continuous_snd.comp (continuous_snd.comp continuous_snd)))).continuousOn
  have hq1_K : ContinuousOn (fun z : P7 ↦ z.2.1) K :=
    (continuous_fst.comp continuous_snd).continuousOn
  have hq2_K : ContinuousOn (fun z : P7 ↦ z.2.2.2.1) K :=
    (continuous_fst.comp (continuous_snd.comp (continuous_snd.comp continuous_snd))).continuousOn
  have hqp2_K : ContinuousOn (fun z : P7 ↦ z.2.2.2.2.2.1) K :=
    (continuous_fst.comp (continuous_snd.comp (continuous_snd.comp
      (continuous_snd.comp (continuous_snd.comp continuous_snd))))).continuousOn
  have hpp2_K : ContinuousOn pp2f K :=
    (hω_K.mul (hHp_K.pow 3)).add (continuous_snd.comp (continuous_snd.comp
      (continuous_snd.comp (continuous_snd.comp
        (continuous_snd.comp continuous_snd))))).continuousOn
  have hF₁_cont : ContinuousOn F₁ K := by
    have ht1 : ContinuousOn (fun z : P7 ↦ (1 + z.2.1 ^ 2) / (p1f z) ^ 2 * g'' z.1) K :=
      (((continuousOn_const.add (hq1_K.pow 2)).div (hp1_K.pow 2)
        fun z hz ↦ pow_ne_zero 2 (hp1_pos z hz).ne').mul hg''_K)
    have ht2a : ContinuousOn (fun z : P7 ↦
        -((1 + z.2.2.2.1 ^ 2) * (p1f z + p2f z)) / ((p1f z) ^ 2 * (p2f z) ^ 2) * pp2f z) K :=
      ((((continuousOn_const.add (hq2_K.pow 2)).mul (hp1_K.add hp2_K)).neg.div
        ((hp1_K.pow 2).mul (hp2_K.pow 2))
        fun z hz ↦ mul_ne_zero (pow_ne_zero 2 (hp1_pos z hz).ne')
          (pow_ne_zero 2 (hp2_pos z hz).ne')).mul hpp2_K)
    have ht2b : ContinuousOn (fun z : P7 ↦ 2 * z.2.2.2.1 / (p1f z * p2f z) * z.2.2.2.2.2.1) K :=
      (((continuousOn_const.mul hq2_K).div (hp1_K.mul hp2_K)
        fun z hz ↦ mul_ne_zero (hp1_pos z hz).ne' (hp2_pos z hz).ne').mul hqp2_K)
    exact ht1.add (((ht2a.add ht2b).sub hω_K).mul hg'_K)
  obtain ⟨δ₁, hδ₁, hUC⟩ := Metric.uniformContinuousOn_iff.mp
    (hK_comp.uniformContinuousOn_of_continuous hF₁_cont) (α * mH / 2) (by positivity)
  set H₁ := laminarDerivProfile Ω s 1
  have hH₁_pos : 0 < H₁ := hmH.trans_le (hHp_bdd 1 (right_mem_Icc.mpr zero_le_one)).1
  let F₂ (w : ℝ × ℝ × ℝ) : ℝ :=
    (1 + w.1 ^ 2) * ((H₁ + w.2.1) + (H₁ + w.2.2)) /
      (2 * (H₁ + w.2.1) ^ 2 * (H₁ + w.2.2) ^ 2) * g' 1
  have hF₂_cont : ContinuousAt F₂ (0, 0, 0) := by
    have hden_ne : 2 * (H₁ + 0) ^ 2 * (H₁ + 0) ^ 2 ≠ 0 := by positivity
    have hnum : ContinuousAt (fun w : ℝ × ℝ × ℝ ↦
        (1 + w.1 ^ 2) * ((H₁ + w.2.1) + (H₁ + w.2.2))) (0, 0, 0) :=
      ((continuousAt_const.add (continuous_fst.continuousAt.pow 2)).mul
        ((continuousAt_const.add (continuous_fst.comp continuous_snd).continuousAt).add
          (continuousAt_const.add (continuous_snd.comp continuous_snd).continuousAt)))
    have hden : ContinuousAt (fun w : ℝ × ℝ × ℝ ↦
        2 * (H₁ + w.2.1) ^ 2 * (H₁ + w.2.2) ^ 2) (0, 0, 0) :=
      ((continuousAt_const.mul
        ((continuousAt_const.add (continuous_fst.comp continuous_snd).continuousAt).pow 2)).mul
        ((continuousAt_const.add (continuous_snd.comp continuous_snd).continuousAt).pow 2))
    exact (hnum.div hden hden_ne).mul continuousAt_const
  obtain ⟨δ₂, hδ₂, hF₂_near⟩ := Metric.continuousAt_iff.mp hF₂_cont α hα_pos
  refine ⟨α, min (min δ₁ δ₂) m0, g, g', g'', hα_pos, lt_min (lt_min hδ₁ hδ₂) hm0,
    hg_cd, hdg, hdg', hg_ge_α, fun p hp q₁ p₁ q₂ p₂ qp₂ pp₂ hq₁ hp₁ hq₂ hp₂ hqp₂ hpp₂ ↦ ?_⟩
  have hη_δ₁ : min (min δ₁ δ₂) m0 ≤ δ₁ := le_trans (min_le_left _ _) (min_le_left _ _)
  have hη_δ₂ : min (min δ₁ δ₂) m0 ≤ δ₂ := le_trans (min_le_left _ _) (min_le_right _ _)
  have hη_m0 : min (min δ₁ δ₂) m0 ≤ m0 := min_le_right _ _
  have h0J : (0 : ℝ) ∈ J := ⟨by linarith, hm0.le⟩
  let z : P7 := (p, q₁, p₁ - laminarDerivProfile Ω s p, q₂, p₂ - laminarDerivProfile Ω s p, qp₂,
    pp₂ - ω p * (laminarDerivProfile Ω s p) ^ 3)
  let z₀ : P7 := (p, 0, 0, 0, 0, 0, 0)
  have hzK : z ∈ K :=
    ⟨hp, abs_le.mp (hq₁.le.trans hη_m0), abs_le.mp (hp₁.le.trans hη_m0),
      abs_le.mp (hq₂.le.trans hη_m0), abs_le.mp (hp₂.le.trans hη_m0),
      abs_le.mp (hqp₂.le.trans hη_m0), abs_le.mp (hpp₂.le.trans hη_m0)⟩
  have hz₀K : z₀ ∈ K := ⟨hp, h0J, h0J, h0J, h0J, h0J, h0J⟩
  have hdist_z : dist z z₀ < δ₁ := by
    simp only [P7, z, z₀, Prod.dist_eq, Real.dist_eq, sub_self, abs_zero, sub_zero, max_lt_iff]
    exact ⟨hδ₁, hq₁.trans_le hη_δ₁, hp₁.trans_le hη_δ₁, hq₂.trans_le hη_δ₁,
      hp₂.trans_le hη_δ₁, hqp₂.trans_le hη_δ₁, hpp₂.trans_le hη_δ₁⟩
  have hF₁_diff := hUC z hzK z₀ hz₀K hdist_z
  rw [Real.dist_eq, abs_lt] at hF₁_diff
  have hF₁_z₀ : F₁ z₀ = -α * laminarDerivProfile Ω s p := by
    have hne : laminarDerivProfile Ω s p ≠ 0 := (hmH.trans_le (hHp_bdd p hp).1).ne'
    have h0 : F₁ z₀ = g'' p / (laminarDerivProfile Ω s p) ^ 2 - 3 * ω p * g' p := by
      dsimp only [F₁, p1f, p2f, pp2f, z₀]
      simp only [add_zero, mul_zero, sq]; field_simp [hne]; ring
    rw [h0, hg_ode p hp]
  have hF₁_z : F₁ z = (1 + q₁ ^ 2) / p₁ ^ 2 * g'' p +
      (-((1 + q₂ ^ 2) * (p₁ + p₂)) / (p₁ ^ 2 * p₂ ^ 2) * pp₂ +
        2 * q₂ / (p₁ * p₂) * qp₂ - ω p) * g' p := by
    have h1 : p1f z = p₁ := by dsimp only [p1f, z]; ring
    have h2 : p2f z = p₂ := by dsimp only [p2f, z]; ring
    have h3 : pp2f z = pp₂ := by dsimp only [pp2f, z]; ring
    dsimp only [F₁]; rw [h1, h2, h3]
  refine ⟨?_, fun hp1 ↦ ?_⟩
  · have hle_mH : -α * laminarDerivProfile Ω s p ≤ -α * mH := by nlinarith [(hHp_bdd p hp).1]
    linarith
  · subst hp1
    let w : ℝ × ℝ × ℝ := (q₂, p₁ - H₁, p₂ - H₁)
    have hdist_w : dist w (0, 0, 0) < δ₂ := by
      simp only [w, Prod.dist_eq, Real.dist_eq, sub_zero, max_lt_iff]
      exact ⟨hq₂.trans_le hη_δ₂, hp₁.trans_le hη_δ₂, hp₂.trans_le hη_δ₂⟩
    have hF₂_diff := hF₂_near hdist_w
    rw [Real.dist_eq, abs_lt] at hF₂_diff
    have hF₂_0 : F₂ (0, 0, 0) = g' 1 / H₁ ^ 3 := by
      dsimp only [F₂]; field_simp [hH₁_pos.ne']; ring
    have hF₂_w : F₂ w = (1 + q₂ ^ 2) * (p₁ + p₂) / (2 * p₁ ^ 2 * p₂ ^ 2) * g' 1 := by
      have h1 : H₁ + (p₁ - H₁) = p₁ := by ring
      have h2 : H₁ + (p₂ - H₁) = p₂ := by ring
      dsimp only [F₂, w]; rw [h1, h2]
    linarith [hg_top_gap]

/-- **Uniform Tail Comparison Principle**: there exists a single threshold $Q_0 \ge 0$, independent
of the reflection plane $\lambda \in \mathbb{R}$, such that whenever $q_1 \ge \max(\lambda, Q_0)$
and $v^\lambda(q_1, p) \ge 0$ for all $p \in [0, 1]$, one has $v^\lambda(q, p) \ge 0$ throughout
$[q_1, \infty) \times [0, 1]$. -/
theorem exists_tail_comparison_threshold {γ : ℝ} {ω : ℝ → ℝ}
    (hω : IsStripHolderVorticity γ ω) {r s : ℝ}
    (hs : IsAdmissibleLaminarSpeed (vorticityPrimitive ω) s)
    (hdisp : laminarDispersionIntegral (vorticityPrimitive ω) s < 1)
    {h : ℝ → ℝ → ℝ} (hh : IsDubreilJacotinHeightSolution γ ω r h)
    (helev : ∀ q : ℝ, ∀ p ∈ Ioc (0 : ℝ) 1, laminarHeightProfile (vorticityPrimitive ω) s p < h q p)
    (hbot : ∀ q : ℝ, laminarDerivProfile (vorticityPrimitive ω) s 0 < stripDerivP h q 0)
    (htend : TendstoLaminarInStripAtInfty (vorticityPrimitive ω) s h) :
    ∃ Q₀ : ℝ, 0 ≤ Q₀ ∧ ∀ lam q₁ : ℝ, lam ≤ q₁ → Q₀ ≤ q₁ →
      (∀ p ∈ Icc (0 : ℝ) 1, h q₁ p ≤ h (2 * lam - q₁) p) →
      ∀ q ≥ q₁, ∀ p ∈ Icc (0 : ℝ) 1, h q p ≤ h (2 * lam - q) p := by
  set Ω := vorticityPrimitive ω
  have hΩ := continuousOn_vorticityPrimitive_Icc hω.continuousOn
  obtain ⟨α, η, g, g', g'', hα_pos, hη, hg_cd, hdg, hdg', hg_ge_α, hcoeff⟩ :=
    exists_tail_supersolution hω hs hdisp
  obtain ⟨R₁, hR₁⟩ := htend η hη
  obtain ⟨R₂, hR₂⟩ := tendsto_second_derivs_atInfty hω hs hh htend η hη
  set R := max (max R₁ R₂) 0
  have hR_nn : 0 ≤ R := le_max_right _ _
  -- Step 3: Sandwich Lemma using `exists_linear_lower_bound_on_Icc`.
  obtain ⟨cR, hcR, hlin_R⟩ := exists_linear_lower_bound_on_Icc hω hs hh helev hbot R hR_nn
  obtain ⟨Q₁, hQ₁⟩ := htend cR hcR
  set Q₀ := max (max Q₁ R) 0
  have hQ₀_nn : 0 ≤ Q₀ := le_max_right _ _
  have hR_le_Q₀ : R ≤ Q₀ := le_trans (le_max_right _ _) (le_max_left _ _)
  have hQ₁_le_Q₀ : Q₁ ≤ Q₀ := le_trans (le_max_left _ _) (le_max_left _ _)
  -- Sandwich property: if `q ≥ Q₀`, `p ∈ (0, 1]`, and `h(2λ - q, p) ≤ h(q, p)`, `|2λ - q| > R`.
  have hsandwich : ∀ lam q : ℝ, Q₀ ≤ |q| → ∀ p ∈ Ioc (0 : ℝ) 1,
      h (2 * lam - q) p ≤ h q p → R < |2 * lam - q| := by
    intro lam q hq p hp hle
    by_contra hle_R; push Not at hle_R
    have hlow := hlin_R (2 * lam - q) (abs_le.mp hle_R) p (Ioc_subset_Icc_self hp)
    -- Meanwhile, `h(q, p) - H(p; s) < cR * p` by MVT on `[0, p]` since `|q| ≥ Q₁`.
    have hhigh : h q p - laminarHeightProfile Ω s p < cR * p := by
      have hsub : Icc (0 : ℝ) p ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_right hp.2
      have hcont : ContinuousOn (fun p' ↦ h q p' - laminarHeightProfile Ω s p') (Icc 0 p) :=
        ((hh.memStripC2Holder.contDiffOn.continuousOn.comp
          (continuousOn_const.prodMk continuousOn_id)
          (fun _ hp' ↦ ⟨mem_univ q, hp'⟩)).sub (continuousOn_laminarHeightProfile hΩ hs)).mono hsub
      have hdiff : ∀ y ∈ Ioo (0 : ℝ) p, HasDerivAt (fun p' ↦ h q p' - laminarHeightProfile Ω s p')
          (stripDerivP h q y - laminarDerivProfile Ω s y) y := by
        intro y hy
        have hy1 : y ∈ Ioo (0 : ℝ) 1 := ⟨hy.1, hy.2.trans_le hp.2⟩
        have hyI : y ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hy1
        have hd1 := hasDerivWithinAt_stripDerivP_of_contDiffOn_one
          (hh.memStripC2Holder.contDiffOn.of_le one_le_two) (q := q) hyI
        rw [← stripDerivP_eq_fderivWithin_of_contDiffOn_one
          (hh.memStripC2Holder.contDiffOn.of_le one_le_two) hyI] at hd1
        exact (hd1.sub (hasDerivWithinAt_laminarHeightProfile hΩ hs hyI)).hasDerivAt
          (Icc_mem_nhds hy1.1 hy1.2)
      obtain ⟨c, hc, hmv⟩ := exists_hasDerivAt_eq_slope _ _ hp.1 hcont hdiff
      rw [hh.bot_zero q, laminarHeightProfile_zero, sub_self, sub_zero, sub_zero,
        eq_div_iff hp.1.ne'] at hmv
      have hlt_c := (abs_lt.mp (hQ₁ q (hQ₁_le_Q₀.trans hq) c
        (hsub (Ioo_subset_Icc_self hc))).2.2).2
      nlinarith [hp.1]
    linarith
  -- Step 4: prove the tail comparison conclusion on `[q₁, ∞) × [0, 1]`.
  refine ⟨Q₀, hQ₀_nn, fun lam q₁ hlam_q₁ hQ₀_q₁ hbdry q hq p hp ↦ ?_⟩
  by_contra hneg_v; push Not at hneg_v
  let u₁ : ℝ → ℝ → ℝ := horizShift (-2 * lam) (horizReflect h)
  have hu₁ : IsDubreilJacotinHeightSolution γ ω r u₁ := (hh.horizReflect).horizShift (-2 * lam)
  have hu₁_eq : ∀ q' p', u₁ q' p' = h (2 * lam - q') p' := fun q' p' ↦ by
    simp [u₁, horizShift_apply, horizReflect_apply]; ring_nf
  have hu₁_dQ : ∀ q' p', stripDerivQ u₁ q' p' = -stripDerivQ h (2 * lam - q') p' := fun q' p' ↦ by
    simp only [u₁, stripDerivQ_horizShift, stripDerivQ_horizReflect]; ring_nf
  have hu₁_dP : ∀ q' p', stripDerivP u₁ q' p' = stripDerivP h (2 * lam - q') p' := fun q' p' ↦ by
    simp only [u₁, stripDerivP_horizShift, stripDerivP_horizReflect]; ring_nf
  let v : ℝ → ℝ → ℝ := fun q' p' ↦ u₁ q' p' - h q' p'
  let z : ℝ → ℝ → ℝ := fun q' p' ↦ v q' p' / g p'
  have hg_pos : ∀ p' ∈ Icc (0 : ℝ) 1, 0 < g p' := fun p' hp' ↦ hα_pos.trans_le (hg_ge_α p' hp')
  have hv_cd : ContDiffOn ℝ 2 (Function.uncurry v) closedUnitStrip :=
    hu₁.memStripC2Holder.contDiffOn.sub hh.memStripC2Holder.contDiffOn
  have hz_cd : ContDiffOn ℝ 2 (Function.uncurry z) closedUnitStrip :=
    hv_cd.div (hg_cd.comp contDiff_snd.contDiffOn fun _ hz ↦ mem_closedUnitStrip_iff.mp hz)
      fun z' hz' ↦ (hg_pos z'.2 (mem_closedUnitStrip_iff.mp hz')).ne'
  have hz_neg : z q p < 0 :=
    div_neg_of_neg_of_pos (by dsimp only [v]; rw [hu₁_eq]; linarith) (hg_pos p hp)
  set δ_z := (-z q p) * α / 4
  have hδ_z : 0 < δ_z := div_pos (mul_pos (neg_pos.mpr hz_neg) hα_pos) (by norm_num)
  obtain ⟨Q_inf, hQ_inf⟩ := htend δ_z hδ_z
  set M := max (max q (max Q_inf 0)) (2 * lam + max Q_inf 0) + 1
  have hq_lt_M : q < M := by
    have := le_trans (le_max_left q (max Q_inf 0)) (le_max_left _ (2 * lam + max Q_inf 0)); linarith
  have hq₁_le_M : q₁ ≤ M := hq.trans hq_lt_M.le
  have htail_z : ∀ q' ≥ M, ∀ p' ∈ Icc (0 : ℝ) 1, z q p < z q' p' := by
    intro q' hq' p' hp'
    have hq'_ge : Q_inf ≤ |q'| := by
      have h1 : max Q_inf 0 ≤ q' := by
        have := le_trans (le_max_right q (max Q_inf 0)) (le_max_left _ (2 * lam + max Q_inf 0))
        linarith
      rw [abs_of_nonneg ((le_max_right Q_inf 0).trans h1)]; exact (le_max_left _ _).trans h1
    have h2q'_ge : Q_inf ≤ |2 * lam - q'| := by
      have h1 : 2 * lam + max Q_inf 0 < q' := by
        have := le_max_right (max q (max Q_inf 0)) (2 * lam + max Q_inf 0); linarith
      rw [abs_of_neg (by linarith [le_max_right Q_inf 0])]; linarith [le_max_left Q_inf 0]
    have h1 := (hQ_inf q' hq'_ge p' hp').1; have h2 := (hQ_inf (2 * lam - q') h2q'_ge p' hp').1
    have hv_abs : |v q' p'| < 2 * δ_z := by
      have : v q' p' = (h (2 * lam - q') p' - laminarHeightProfile Ω s p') -
          (h q' p' - laminarHeightProfile Ω s p') := by dsimp [v]; rw [hu₁_eq]; ring
      rw [this]; linarith [abs_sub (h (2 * lam - q') p' - laminarHeightProfile Ω s p')
        (h q' p' - laminarHeightProfile Ω s p')]
    have hz_abs : |z q' p'| < (-z q p) / 2 := by
      dsimp only [z]; rw [abs_div, abs_of_pos (hg_pos p' hp')]
      calc |v q' p'| / g p' ≤ |v q' p'| / α :=
            div_le_div_of_nonneg_left (abs_nonneg _) hα_pos (hg_ge_α p' hp')
        _ < (2 * δ_z) / α := div_lt_div_of_pos_right hv_abs hα_pos
        _ = (-z q p) / 2 := by dsimp [δ_z]; field_simp [hα_pos.ne']; ring
    linarith [(abs_lt.mp hz_abs).1]
  obtain ⟨⟨qStar, pStar⟩, hmemStar, hminStar⟩ :=
    (isCompact_Icc.prod isCompact_Icc).exists_isMinOn ⟨(q, p), ⟨hq, hq_lt_M.le⟩, hp⟩
      (hz_cd.continuousOn.mono fun _ hz ↦ ⟨mem_univ _, hz.2⟩)
  have hminStar' : ∀ q' p', q' ∈ Icc q₁ M → p' ∈ Icc (0 : ℝ) 1 → z qStar pStar ≤ z q' p' :=
    fun q' p' hq' hp' ↦ @hminStar (q', p') ⟨hq', hp'⟩
  have hzStar_neg : z qStar pStar < 0 := (hminStar' q p ⟨hq, hq_lt_M.le⟩ hp).trans_lt hz_neg
  have hvStar_neg : v qStar pStar < 0 := by
    have : z qStar pStar * g pStar = v qStar pStar :=
      div_mul_cancel₀ _ (hg_pos pStar hmemStar.2).ne'
    nlinarith [hg_pos pStar hmemStar.2]
  have hqStar_gt : q₁ < qStar := lt_of_le_of_ne hmemStar.1.1 fun heq ↦ by
    have : 0 ≤ v qStar pStar := by dsimp [v]; rw [← heq, hu₁_eq]; linarith [hbdry pStar hmemStar.2]
    linarith
  have hqStar_lt : qStar < M := lt_of_le_of_ne hmemStar.1.2 fun heq ↦ by
    linarith [htail_z qStar heq.ge pStar hmemStar.2, hminStar' q p ⟨hq, hq_lt_M.le⟩ hp]
  have hpStar_pos : 0 < pStar := lt_of_le_of_ne hmemStar.2.1 fun heq ↦ by
    have : v qStar pStar = 0 := by dsimp [v]; rw [← heq, hu₁_eq, hh.bot_zero, hh.bot_zero, sub_self]
    linarith
  have hqStar_Q₀ : Q₀ ≤ |qStar| := by
    rw [abs_of_nonneg (hQ₀_nn.trans (hQ₀_q₁.trans hqStar_gt.le))]; linarith
  have hqStar_R : R ≤ |qStar| := hR_le_Q₀.trans hqStar_Q₀
  have h2lam_R : R < |2 * lam - qStar| := hsandwich lam qStar hqStar_Q₀ pStar
    ⟨hpStar_pos, hmemStar.2.2⟩ (by dsimp [v] at hvStar_neg; rw [hu₁_eq] at hvStar_neg; linarith)
  have h1_c1 := hR₁ (2 * lam - qStar) ((le_max_left _ _).trans ((le_max_left _ _).trans h2lam_R.le))
    pStar hmemStar.2
  have h2_c1 := hR₁ qStar ((le_max_left _ _).trans ((le_max_left _ _).trans hqStar_R))
    pStar hmemStar.2
  have h2_c2 := hR₂ qStar ((le_max_right _ _).trans ((le_max_left _ _).trans hqStar_R))
    pStar hmemStar.2
  have hcoeff_star := hcoeff pStar hmemStar.2
    (stripDerivQ u₁ qStar pStar) (stripDerivP u₁ qStar pStar)
    (stripDerivQ h qStar pStar) (stripDerivP h qStar pStar)
    (stripDerivQP h qStar pStar) (stripDerivPP h qStar pStar)
    (by rw [hu₁_dQ, abs_neg]; exact h1_c1.2.1) (by rw [hu₁_dP]; exact h1_c1.2.2)
    h2_c1.2.1 h2_c1.2.2 h2_c2.2.1 h2_c2.2.2
  have hv_eq_mul : ∀ q' p', p' ∈ Icc (0 : ℝ) 1 → v q' p' = g p' * z q' p' := fun q' p' hp' ↦ by
    dsimp only [z]; exact (mul_div_cancel₀ _ (hg_pos p' hp').ne').symm
  have hv_dQ : ∀ q', ∀ p' ∈ Icc (0 : ℝ) 1,
      stripDerivQ v q' p' = g p' * stripDerivQ z q' p' := fun q' p' hp' ↦ by
    have hd := hasDerivAt_stripDerivQ_of_contDiffOn_one (hz_cd.of_le one_le_two) (q := q') hp'
    rw [← stripDerivQ_eq_fderivWithin_of_contDiffOn_one (hz_cd.of_le one_le_two) hp'] at hd
    have hfun : (fun x ↦ v x p') = fun x ↦ g p' * z x p' := funext fun x ↦ hv_eq_mul x p' hp'
    rw [stripDerivQ_apply, hfun]
    exact (hd.const_mul (g p')).deriv
  have hv_dP : ∀ q', ∀ p' ∈ Icc (0 : ℝ) 1,
      stripDerivP v q' p' = g' p' * z q' p' + g p' * stripDerivP z q' p' := fun q' p' hp' ↦ by
    have hdz := hasDerivWithinAt_stripDerivP_of_contDiffOn_one (hz_cd.of_le one_le_two)
      (q := q') hp'
    rw [← stripDerivP_eq_fderivWithin_of_contDiffOn_one (hz_cd.of_le one_le_two) hp'] at hdz
    have heq : EqOn (fun y ↦ v q' y) (fun y ↦ g y * z q' y) (Icc (0 : ℝ) 1) :=
      fun y hy ↦ hv_eq_mul q' y hy
    rw [stripDerivP_apply, derivWithin_congr heq (heq hp')]
    exact (((hdg p' hp').mul hdz).congr_deriv (by ring)).derivWithin
      (uniqueDiffOn_Icc zero_lt_one p' hp')
  -- Case split: `pStar = 1` vs `pStar < 1`.
  have hqStar_mem : qStar ∈ Icc q₁ M := hmemStar.1
  have hpStar_mem : pStar ∈ Icc (0 : ℝ) 1 := hmemStar.2
  rcases eq_or_lt_of_le hpStar_mem.2 with hp1 | hp_lt1
  · -- Top boundary minimum `pStar = 1`.
    have hp1_Icc : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.mpr zero_le_one
    have hzq0 : stripDerivQ z qStar 1 = 0 := by
      have hloc : IsLocalMin (fun q' ↦ z q' 1) qStar := by
        refine Filter.eventually_of_mem (Ioo_mem_nhds hqStar_gt hqStar_lt) fun q' hq' ↦ ?_
        have hle : z qStar pStar ≤ z q' 1 := hminStar' q' 1 (Ioo_subset_Icc_self hq') hp1_Icc
        rwa [hp1] at hle
      have hd := hasDerivAt_stripDerivQ_of_contDiffOn_one (hz_cd.of_le one_le_two)
        (q := qStar) hp1_Icc
      rw [← stripDerivQ_eq_fderivWithin_of_contDiffOn_one (hz_cd.of_le one_le_two) hp1_Icc] at hd
      exact hloc.hasDerivAt_eq_zero hd
    have hzp_le : stripDerivP z qStar 1 ≤ 0 := by
      have hdz := hasDerivWithinAt_stripDerivP_of_contDiffOn_one (hz_cd.of_le one_le_two)
        (q := qStar) hp1_Icc
      rw [← stripDerivP_eq_fderivWithin_of_contDiffOn_one (hz_cd.of_le one_le_two) hp1_Icc] at hdz
      have hslope := hasDerivWithinAt_iff_tendsto_slope.mp hdz
      let seq : ℕ → ℝ := fun n ↦ 1 - 1 / ((n : ℝ) + 2)
      have hseq_mem : ∀ n : ℕ, seq n ∈ Icc (0 : ℝ) 1 \ {1} := fun n ↦ by
        have hd : (0 : ℝ) < (n : ℝ) + 2 := by positivity
        have hlt1 : (1 : ℝ) / ((n : ℝ) + 2) < 1 := (div_lt_one hd).mpr (by linarith)
        exact ⟨⟨by dsimp only [seq]; linarith, by dsimp only [seq]; linarith [div_pos one_pos hd]⟩,
          by simp only [seq, mem_singleton_iff]; linarith [div_pos one_pos hd]⟩
      have hlim : Tendsto seq atTop (𝓝[Icc (0 : ℝ) 1 \ {1}] 1) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
          (Eventually.of_forall hseq_mem)
        have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
          (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr
            fun n ↦ by simp only [Function.comp_apply]; push_cast; ring
        simpa [seq] using tendsto_const_nhds.sub h0
      refine le_of_tendsto (hslope.comp hlim) (Eventually.of_forall fun n ↦ ?_)
      have hle_y : z qStar pStar ≤ z qStar (seq n) := hminStar' qStar (seq n) hqStar_mem
        (hseq_mem n).1
      rw [hp1] at hle_y
      have hlt_1 : seq n < 1 := lt_of_le_of_ne (hseq_mem n).1.2 (hseq_mem n).2
      simp only [Function.comp_apply, slope_def_field]
      exact div_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hle_y) (sub_nonpos.mpr hlt_1.le)
    have hdiff_top := stripDeriv_sub hu₁.memStripC2Holder.contDiffOn
      hh.memStripC2Holder.contDiffOn (q := qStar) hp1_Icc
    have hvq0 : stripDerivQ u₁ qStar 1 - stripDerivQ h qStar 1 = 0 := by
      have h1 : stripDerivQ v qStar 1 = 0 := by rw [hv_dQ qStar 1 hp1_Icc, hzq0, mul_zero]
      linarith [hdiff_top.1]
    have hvp_le : stripDerivP u₁ qStar 1 - stripDerivP h qStar 1 ≤ g' 1 * z qStar 1 := by
      rw [← hdiff_top.2.1, hv_dP qStar 1 hp1_Icc]
      nlinarith [hg_pos 1 hp1_Icc]
    have hbern_sub := top_bernoulli_sub_eq hu₁ hh qStar
    rw [hvq0, mul_zero, add_zero] at hbern_sub
    set β_top := (1 + (stripDerivQ h qStar 1) ^ 2) *
        (stripDerivP u₁ qStar 1 + stripDerivP h qStar 1) /
        (2 * (stripDerivP u₁ qStar 1) ^ 2 * (stripDerivP h qStar 1) ^ 2)
    have hβ_pos : 0 < β_top := by
      have h1 := hu₁.stripDerivP_pos (q := qStar) hp1_Icc
      have h2 := hh.stripDerivP_pos (q := qStar) hp1_Icc
      dsimp only [β_top]; positivity
    have hv_eq_top :
        g 1 * z qStar 1 = β_top * (stripDerivP u₁ qStar 1 - stripDerivP h qStar 1) := by
      rw [← hv_eq_mul qStar 1 hp1_Icc]; dsimp only [v]; linarith
    have htop_strict : g 1 < β_top * g' 1 := by
      have := hcoeff_star.2 hp1
      rwa [hp1] at this
    rw [hp1] at hzStar_neg
    have h1 : β_top * (stripDerivP u₁ qStar 1 - stripDerivP h qStar 1) ≤
        β_top * (g' 1 * z qStar 1) := mul_le_mul_of_nonneg_left hvp_le hβ_pos.le
    have h2 : β_top * g' 1 * z qStar 1 < g 1 * z qStar 1 :=
      mul_lt_mul_of_neg_right htop_strict hzStar_neg
    linarith
  · -- Interior minimum `pStar ∈ (0, 1)`.
    have hpStar_open : pStar ∈ Ioo (0 : ℝ) 1 := ⟨hpStar_pos, hp_lt1⟩
    have hmin_loc : ∃ δ > 0, ∀ q' p' : ℝ, |q' - qStar| < δ → |p' - pStar| < δ →
        z qStar pStar ≤ z q' p' := by
      set δ := min (min (qStar - q₁) (M - qStar)) (min pStar (1 - pStar))
      have hδ : 0 < δ := lt_min (lt_min (sub_pos.mpr hqStar_gt) (sub_pos.mpr hqStar_lt))
        (lt_min hpStar_pos (sub_pos.mpr hp_lt1))
      refine ⟨δ, hδ, fun q' p' hq' hp' ↦ ?_⟩
      rw [abs_lt] at hq' hp'
      have hδ1 : δ ≤ qStar - q₁ := le_trans (min_le_left _ _) (min_le_left _ _)
      have hδ2 : δ ≤ M - qStar := le_trans (min_le_left _ _) (min_le_right _ _)
      have hδ3 : δ ≤ pStar := le_trans (min_le_right _ _) (min_le_left _ _)
      have hδ4 : δ ≤ 1 - pStar := le_trans (min_le_right _ _) (min_le_right _ _)
      exact hminStar' q' p' ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
    obtain ⟨hzq0, hzp0, hquad_ge⟩ := strip_local_min_second_deriv hz_cd hpStar_open hmin_loc
      (stripDerivQ u₁ qStar pStar) (stripDerivP u₁ qStar pStar)
    -- Compute second derivatives of `v = g * z` at `(qStar, pStar)`.
    have hZ_Q1 := contDiffOn_stripDerivQ_of_contDiffOn_two hz_cd
    have hZ_P1 := contDiffOn_stripDerivP_of_contDiffOn_two hz_cd
    have hv_dQQ : stripDerivQQ v qStar pStar = g pStar * stripDerivQQ z qStar pStar := by
      rw [stripDerivQQ_apply, show (fun q' ↦ stripDerivQ v q' pStar) =
        fun q' ↦ g pStar * stripDerivQ z q' pStar from funext fun q' ↦ hv_dQ q' pStar hmemStar.2]
      have hd := hasDerivAt_stripDerivQ_of_contDiffOn_one hZ_Q1 (q := qStar) hmemStar.2
      rw [← stripDerivQ_eq_fderivWithin_of_contDiffOn_one hZ_Q1 hmemStar.2] at hd
      exact (hd.const_mul (g pStar)).deriv
    have hv_dQP : stripDerivQP v qStar pStar =
        g' pStar * stripDerivQ z qStar pStar + g pStar * stripDerivQP z qStar pStar := by
      rw [stripDerivQP_apply, show (fun q' ↦ stripDerivP v q' pStar) =
        fun q' ↦ g' pStar * z q' pStar + g pStar * stripDerivP z q' pStar from
          funext fun q' ↦ hv_dP q' pStar hmemStar.2]
      have hd1 := hasDerivAt_stripDerivQ_of_contDiffOn_one (hz_cd.of_le one_le_two)
        (q := qStar) hmemStar.2
      rw [← stripDerivQ_eq_fderivWithin_of_contDiffOn_one (hz_cd.of_le one_le_two) hmemStar.2]
        at hd1
      have hd2 := hasDerivAt_stripDerivQ_of_contDiffOn_one hZ_P1 (q := qStar) hmemStar.2
      rw [← stripDerivQ_eq_fderivWithin_of_contDiffOn_one hZ_P1 hmemStar.2] at hd2
      exact ((hd1.const_mul (g' pStar)).add (hd2.const_mul (g pStar))).deriv
    have hv_dPP : stripDerivPP v qStar pStar =
        g'' pStar * z qStar pStar + 2 * g' pStar * stripDerivP z qStar pStar +
          g pStar * stripDerivPP z qStar pStar := by
      have heq : EqOn (fun p' ↦ stripDerivP v qStar p')
          (fun p' ↦ g' p' * z qStar p' + g p' * stripDerivP z qStar p') (Icc (0 : ℝ) 1) :=
        fun p' hp' ↦ hv_dP qStar p' hp'
      rw [stripDerivPP_apply, derivWithin_congr heq (heq hmemStar.2)]
      have hd1 := hasDerivWithinAt_stripDerivP_of_contDiffOn_one (hz_cd.of_le one_le_two)
        (q := qStar) hpStar_mem
      rw [← stripDerivP_eq_fderivWithin_of_contDiffOn_one (hz_cd.of_le one_le_two) hpStar_mem]
        at hd1
      have hd2 := hasDerivWithinAt_stripDerivP_of_contDiffOn_one hZ_P1 (q := qStar) hpStar_mem
      rw [← stripDerivP_eq_fderivWithin_of_contDiffOn_one hZ_P1 hpStar_mem] at hd2
      have hpp_eq : stripDerivP (stripDerivP z) qStar pStar = stripDerivPP z qStar pStar := rfl
      exact ((((hdg' pStar hpStar_mem).mul hd1).add
        ((hdg pStar hpStar_mem).mul hd2)).congr_deriv (by rw [hpp_eq]; ring)).derivWithin
        (uniqueDiffOn_Icc zero_lt_one pStar hpStar_mem)
    have hdiff_v := stripDeriv_sub hu₁.memStripC2Holder.contDiffOn
      hh.memStripC2Holder.contDiffOn (q := qStar) hmemStar.2
    have hlin := dubreilJacotinOp_sub_eq_linear (ω := ω) (u₁ := u₁) (u₂ := h)
      (q := qStar) (p := pStar) (hu₁.stripDerivP_ne_zero hmemStar.2)
      (hh.stripDerivP_ne_zero hmemStar.2)
    have hzero : dubreilJacotinOp ω u₁ qStar pStar - dubreilJacotinOp ω h qStar pStar = 0 := by
      rw [hu₁.pde_open (z := (qStar, pStar)) ⟨mem_univ _, hpStar_open⟩,
        hh.pde_open (z := (qStar, pStar)) ⟨mem_univ _, hpStar_open⟩, sub_self]
    rw [hzero, ← hdiff_v.1, ← hdiff_v.2.1, ← hdiff_v.2.2.1, ← hdiff_v.2.2.2.1, ← hdiff_v.2.2.2.2,
      hv_dQ qStar pStar hmemStar.2, hv_dP qStar pStar hmemStar.2, hv_dQQ, hv_dQP, hv_dPP,
      hzq0, hzp0] at hlin
    have hterm_pos : 0 < z qStar pStar *
        ((1 + (stripDerivQ u₁ qStar pStar) ^ 2) / (stripDerivP u₁ qStar pStar) ^ 2 * g'' pStar +
          (-((1 + (stripDerivQ h qStar pStar) ^ 2) *
              (stripDerivP u₁ qStar pStar + stripDerivP h qStar pStar)) /
              ((stripDerivP u₁ qStar pStar) ^ 2 * (stripDerivP h qStar pStar) ^ 2) *
              stripDerivPP h qStar pStar +
            2 * stripDerivQ h qStar pStar /
              (stripDerivP u₁ qStar pStar * stripDerivP h qStar pStar) *
              stripDerivQP h qStar pStar - ω pStar) * g' pStar) :=
      mul_pos_of_neg_of_neg hzStar_neg hcoeff_star.1
    have hprin_nn : 0 ≤ g pStar *
        (stripDerivQQ z qStar pStar -
          2 * (stripDerivQ u₁ qStar pStar / stripDerivP u₁ qStar pStar) *
            stripDerivQP z qStar pStar +
          (1 + (stripDerivQ u₁ qStar pStar) ^ 2) / (stripDerivP u₁ qStar pStar) ^ 2 *
            stripDerivPP z qStar pStar) :=
      mul_nonneg (hg_pos pStar hmemStar.2).le hquad_ge
    linarith

end TailComparison

end WaterWave
