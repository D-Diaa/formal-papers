module

public import PaperLib.NumberTheory.HeckeAnalytic.SecB_5_3.UpperDensity
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import TauCeti.Analysis.Complex.Conformal.Vitali
import TauCeti.Analysis.Complex.HolomorphicFunctions.Lp.Estimates
import TauCeti.MeasureTheory.Measure.OpenPos

/-!
# Strong Recurrence Criteria on Half-Planes, Bounded Vertical Strips, and Closed Discs

This module develops three core tools for establishing strong recurrence of holomorphic functions
along vertical translations $s \mapsto s + it$:

1. **Half-plane disc covering**: every compact subset of a right or left open half-plane
   `verticalStrip (Set.Ioi a)` or `verticalStrip (Set.Iio b)` is contained in a single closed disc
   lying inside the same half-plane, reducing strong recurrence on arbitrary compact subsets of a
   half-plane to closed discs.
2. **Vitali extension on bounded vertical strips**: if $f$ is holomorphic on an open vertical strip
   `verticalStrip (Set.Ioo a b)` and bounded on every compactly contained closed substrip
   `verticalStrip (Set.Icc a' b')`, then recurrence on a single positive-radius closed disc inside
   the strip controls recurrence on every compact subset of the strip, propagating strong,
   positive strong, and negative strong recurrence across the entire strip.
3. **Bergman $L^2$-to-sup criterion**: a holomorphic function on `Metric.ball z₀ R` that is
   continuous on `Metric.closedBall z₀ R` satisfies a uniform pointwise bound on
   `Metric.closedBall z₀ r` ($r < R$) in terms of its $L^2$ norm over `Metric.ball z₀ R`,
   deduced from `TauCeti.HolomorphicFunctions.norm_le_Lp_norm`; consequently, positive upper
   density of small $L^2$-shift sets on `Metric.ball z₀ R` implies strong (and half-line strong)
   recurrence on `Metric.closedBall z₀ r`.

## Main declarations

- `TauCeti.LFunctions.exists_closedBall_subset_verticalStrip_Ioi`,
  `TauCeti.LFunctions.exists_closedBall_subset_verticalStrip_Iio`: every compact subset of a
  right or left open half-plane is contained in a closed disc inside that half-plane.
- `TauCeti.LFunctions.isStronglyRecurrentOn_of_closedBall_Ioi`,
  `TauCeti.LFunctions.isStronglyRecurrentOn_of_closedBall_Iio`: reduction of strong recurrence
  on compact subsets of a half-plane to closed discs.
- `TauCeti.LFunctions.exists_recurrenceSet_subset_of_bddOn_substrips`: Vitali/Montel inclusion of
  recurrence sets from a single closed disc to any compact subset of a vertical strip.
- `TauCeti.LFunctions.isStronglyRecurrentOn_of_closedBall_of_bddOn_substrips`,
  `TauCeti.LFunctions.isPosStronglyRecurrentOn_of_closedBall_of_bddOn_substrips`,
  `TauCeti.LFunctions.isNegStronglyRecurrentOn_of_closedBall_of_bddOn_substrips`: propagation of
  strong recurrence from one closed disc to every compact subset of a vertical strip.
- `TauCeti.LFunctions.norm_le_sqrt_integral_sq_of_differentiableOn`: Bergman $L^2$-to-sup bound
  on concentric closed discs.
- `TauCeti.LFunctions.isStronglyRecurrentOn_closedBall_of_l2_recurrence`,
  `TauCeti.LFunctions.isPosStronglyRecurrentOn_closedBall_of_l2_recurrence`,
  `TauCeti.LFunctions.isNegStronglyRecurrentOn_closedBall_of_l2_recurrence`: $L^2$ strong
  recurrence criteria on closed discs.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal Pointwise

namespace TauCeti.LFunctions

/-! ### Half-plane disc covering and reduction to closed discs -/

/-- Every compact subset of the right half-plane `verticalStrip (Set.Ioi a)` is contained in a
closed disc of positive radius lying inside `verticalStrip (Set.Ioi a)`. -/
theorem exists_closedBall_subset_verticalStrip_Ioi {a : ℝ} {K : Set ℂ} (hK : IsCompact K)
    (hKa : K ⊆ verticalStrip (Set.Ioi a)) :
    ∃ (z₀ : ℂ) (r : ℝ), 0 < r ∧ K ⊆ Metric.closedBall z₀ r ∧
      Metric.closedBall z₀ r ⊆ verticalStrip (Set.Ioi a) := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · refine ⟨((a + 2 : ℝ) : ℂ), 1, zero_lt_one, empty_subset _, fun z hz ↦ ?_⟩
    rw [mem_verticalStrip_iff, mem_Ioi]
    have hre : ((a + 2 : ℝ) : ℂ).re - z.re ≤ ‖((a + 2 : ℝ) : ℂ) - z‖ := by
      simpa using Complex.re_le_norm (((a + 2 : ℝ) : ℂ) - z)
    have hdist : ‖((a + 2 : ℝ) : ℂ) - z‖ ≤ 1 := by
      simpa [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] using hz
    simp only [Complex.ofReal_re] at hre
    linarith
  obtain ⟨s₀, hs₀K, hs₀min⟩ := hK.exists_isMinOn hKne Complex.continuous_re.continuousOn
  have ha_lt : a < s₀.re := by
    simpa [mem_verticalStrip_iff] using hKa hs₀K
  set δ : ℝ := (s₀.re - a) / 2
  have hδ : 0 < δ := by
    dsimp [δ]
    linarith
  obtain ⟨M, hM⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
  set X : ℝ := max (a + δ + 1) (M ^ 2 / (2 * δ))
  set r : ℝ := X - (a + δ)
  have hX_ge1 : a + δ + 1 ≤ X := le_max_left _ _
  have hX_ge2 : M ^ 2 / (2 * δ) ≤ X := le_max_right _ _
  have hr : 0 < r := by
    dsimp [r]
    linarith
  have hX_nonneg : 0 ≤ X := le_trans (div_nonneg (sq_nonneg M) (by linarith)) hX_ge2
  refine ⟨(X : ℂ), r, hr, ?_, ?_⟩
  · intro s hs
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hs_norm : ‖s‖ ≤ M := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hM hs
    have hs_re : a + 2 * δ ≤ s.re := by
      have : s₀.re ≤ s.re := hs₀min hs
      dsimp [δ]
      linarith
    have hsq_le : ‖s - (X : ℂ)‖ ^ 2 ≤ r ^ 2 := by
      have hnorm_s : ‖s‖ ^ 2 = s.re ^ 2 + s.im ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        ring
      have hnorm_sub : ‖s - (X : ℂ)‖ ^ 2 = (s.re - X) ^ 2 + s.im ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, sub_zero]
        ring
      have hM_sq : ‖s‖ ^ 2 ≤ M ^ 2 := by
        nlinarith [norm_nonneg s]
      have h2Xδ : M ^ 2 ≤ 2 * X * δ := by
        have h := (div_le_iff₀ (by linarith : (0 : ℝ) < 2 * δ)).mp hX_ge2
        linarith
      have hdiff : δ ≤ s.re - (a + δ) := by linarith
      have hprod : 2 * X * δ ≤ 2 * X * (s.re - (a + δ)) := by
        nlinarith
      rw [hnorm_sub]
      dsimp [r]
      nlinarith [sq_nonneg (a + δ)]
    nlinarith [norm_nonneg (s - (X : ℂ))]
  · intro z hz
    rw [mem_verticalStrip_iff, mem_Ioi]
    have hre : ((X : ℂ) - z).re ≤ ‖(X : ℂ) - z‖ := Complex.re_le_norm _
    have hdist : ‖(X : ℂ) - z‖ ≤ r := by
      simpa [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] using hz
    simp only [Complex.sub_re, Complex.ofReal_re] at hre
    dsimp [r] at hdist
    linarith

/-- Every compact subset of the left half-plane `verticalStrip (Set.Iio b)` is contained in a
closed disc of positive radius lying inside `verticalStrip (Set.Iio b)`. -/
theorem exists_closedBall_subset_verticalStrip_Iio {b : ℝ} {K : Set ℂ} (hK : IsCompact K)
    (hKb : K ⊆ verticalStrip (Set.Iio b)) :
    ∃ (z₀ : ℂ) (r : ℝ), 0 < r ∧ K ⊆ Metric.closedBall z₀ r ∧
      Metric.closedBall z₀ r ⊆ verticalStrip (Set.Iio b) := by
  have hKneg : IsCompact (-K) := hK.neg
  have hKneg_sub : -K ⊆ verticalStrip (Set.Ioi (-b)) := by
    intro w hw
    have hw' : -w ∈ K := Set.mem_neg.mp hw
    have hlt : (-w).re < b := by simpa [mem_verticalStrip_iff] using hKb hw'
    rw [mem_verticalStrip_iff, mem_Ioi]
    simp only [Complex.neg_re] at hlt
    linarith
  obtain ⟨z₀, r, hr, hsub1, hsub2⟩ :=
    exists_closedBall_subset_verticalStrip_Ioi hKneg hKneg_sub
  refine ⟨-z₀, r, hr, ?_, ?_⟩
  · intro s hs
    have hmem : -s ∈ Metric.closedBall z₀ r := hsub1 (by simpa using hs)
    rw [Metric.mem_closedBall, dist_eq_norm] at hmem ⊢
    calc
      ‖s - -z₀‖ = ‖-(-s - z₀)‖ := by congr 1; ring
      _ = ‖-s - z₀‖ := norm_neg _
      _ ≤ r := hmem
  · intro z hz
    have hmem : -z ∈ Metric.closedBall z₀ r := by
      rw [Metric.mem_closedBall, dist_eq_norm] at hz ⊢
      calc
        ‖-z - z₀‖ = ‖-(z - -z₀)‖ := by congr 1; ring
        _ = ‖z - -z₀‖ := norm_neg _
        _ ≤ r := hz
    have hgt : -b < (-z).re := by simpa [mem_verticalStrip_iff] using hsub2 hmem
    rw [mem_verticalStrip_iff, mem_Iio]
    simp only [Complex.neg_re] at hgt
    linarith

/-- Strong recurrence on every closed disc inside `verticalStrip (Set.Ioi a)` implies strong
recurrence on every compact subset of `verticalStrip (Set.Ioi a)`. -/
theorem isStronglyRecurrentOn_of_closedBall_Ioi {a : ℝ} {f : ℂ → ℂ}
    (hball : ∀ (z₀ : ℂ) (r : ℝ), 0 < r →
      Metric.closedBall z₀ r ⊆ verticalStrip (Set.Ioi a) →
      IsStronglyRecurrentOn f (Metric.closedBall z₀ r))
    {K : Set ℂ} (hK : IsCompact K) (hKa : K ⊆ verticalStrip (Set.Ioi a)) :
    IsStronglyRecurrentOn f K := by
  obtain ⟨z₀, r, hr, hKsub, hball_sub⟩ := exists_closedBall_subset_verticalStrip_Ioi hK hKa
  exact (hball z₀ r hr hball_sub).mono hKsub

/-- Strong recurrence on every closed disc inside `verticalStrip (Set.Iio b)` implies strong
recurrence on every compact subset of `verticalStrip (Set.Iio b)`. -/
theorem isStronglyRecurrentOn_of_closedBall_Iio {b : ℝ} {f : ℂ → ℂ}
    (hball : ∀ (z₀ : ℂ) (r : ℝ), 0 < r →
      Metric.closedBall z₀ r ⊆ verticalStrip (Set.Iio b) →
      IsStronglyRecurrentOn f (Metric.closedBall z₀ r))
    {K : Set ℂ} (hK : IsCompact K) (hKb : K ⊆ verticalStrip (Set.Iio b)) :
    IsStronglyRecurrentOn f K := by
  obtain ⟨z₀, r, hr, hKsub, hball_sub⟩ := exists_closedBall_subset_verticalStrip_Iio hK hKb
  exact (hball z₀ r hr hball_sub).mono hKsub

/-! ### Vitali extension on bounded vertical strips -/

/-- If `f` is holomorphic on `verticalStrip (Set.Ioo a b)` and bounded on every compactly
contained closed substrip `verticalStrip (Set.Icc a' b')`, then for every closed disc
`Metric.closedBall z₀ r ⊆ verticalStrip (Set.Ioo a b)` with `0 < r`, every compact
`K ⊆ verticalStrip (Set.Ioo a b)`, and every `ε > 0`, there exists `δ > 0` such that
`recurrenceSet f (Metric.closedBall z₀ r) δ ⊆ recurrenceSet f K ε`. -/
theorem exists_recurrenceSet_subset_of_bddOn_substrips {a b : ℝ} {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (verticalStrip (Set.Ioo a b)))
    (hbdd : ∀ a' b', a < a' → b' < b →
      BddAbove ((fun s ↦ ‖f s‖) '' verticalStrip (Set.Icc a' b')))
    {z₀ : ℂ} {r : ℝ} (hr : 0 < r)
    (hball : Metric.closedBall z₀ r ⊆ verticalStrip (Set.Ioo a b))
    {K : Set ℂ} (hK : IsCompact K) (hKI : K ⊆ verticalStrip (Set.Ioo a b))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, recurrenceSet f (Metric.closedBall z₀ r) δ ⊆ recurrenceSet f K ε := by
  by_contra h
  push Not at h
  have hex : ∀ n : ℕ, ∃ t : ℝ,
      t ∈ recurrenceSet f (Metric.closedBall z₀ r) (1 / ((n : ℝ) + 1)) ∧
      ∃ s ∈ K, ε ≤ ‖f (s + Complex.I * (t : ℂ)) - f s‖ := by
    intro n
    have hδ : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    obtain ⟨t, ht1, ht2⟩ := Set.not_subset.mp (h (1 / ((n : ℝ) + 1)) hδ)
    rw [mem_recurrenceSet_iff] at ht2
    push Not at ht2
    exact ⟨t, ht1, ht2⟩
  choose t ht_rec s hsK hge using hex
  let Ω : Set ℂ := verticalStrip (Set.Ioo a b)
  let F : ℕ → ℂ → ℂ := fun n z ↦ f (z + Complex.I * (t n : ℂ))
  have hΩ : IsOpen Ω := isOpen_verticalStrip isOpen_Ioo
  have hconn : IsPreconnected Ω := isPreconnected_verticalStrip (convex_Ioo a b)
  have hF : ∀ n, DifferentiableOn ℂ (F n) Ω := by
    intro n
    refine hf.comp (differentiableOn_id.add (differentiableOn_const _)) ?_
    intro z hz
    exact add_I_mul_real_mem_verticalStrip_iff.mpr hz
  have hb : TauCeti.IsLocallyBoundedOn F Ω := by
    refine TauCeti.isLocallyBoundedOn_def.mpr fun L hLΩ hL ↦ ?_
    rcases L.eq_empty_or_nonempty with rfl | hLne
    · exact ⟨0, fun _ _ hz ↦ False.elim hz⟩
    obtain ⟨w₁, hw₁L, hw₁min⟩ := hL.exists_isMinOn hLne Complex.continuous_re.continuousOn
    obtain ⟨w₂, hw₂L, hw₂max⟩ := hL.exists_isMaxOn hLne Complex.continuous_re.continuousOn
    have ha' : a < w₁.re := (mem_verticalStrip_iff.mp (hLΩ hw₁L)).1
    have hb' : w₂.re < b := (mem_verticalStrip_iff.mp (hLΩ hw₂L)).2
    obtain ⟨C, hC⟩ := hbdd w₁.re w₂.re ha' hb'
    refine ⟨C, fun n z hz ↦ hC ?_⟩
    refine ⟨z + Complex.I * (t n : ℂ), ?_, rfl⟩
    rw [add_I_mul_real_mem_verticalStrip_iff, mem_verticalStrip_iff]
    exact ⟨hw₁min hz, hw₂max hz⟩
  have hz₀ : z₀ ∈ Ω := hball (Metric.mem_closedBall_self hr.le)
  have hacc : AccPt z₀ (𝓟 (Metric.closedBall z₀ r)) := by
    rw [accPt_iff_frequently_nhdsNE]
    exact (eventually_nhdsWithin_of_eventually_nhds (Metric.closedBall_mem_nhds z₀ hr)).frequently
  have hpoint : ∀ z ∈ Metric.closedBall z₀ r, Tendsto (fun n ↦ F n z) atTop (𝓝 (f z)) := by
    intro z hz
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun n ↦ norm_nonneg _)
      (fun n ↦ (mem_recurrenceSet_iff.mp (ht_rec n) z hz).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨q, hq, hqf_ball, hconv⟩ :=
    TauCeti.vitali_of_tendsto hΩ hconn hF hb hball hz₀ hacc hpoint
  have hqf : Ω.EqOn q f :=
    (hq.analyticOnNhd hΩ).eqOn_of_preconnected_of_frequently_eq (hf.analyticOnNhd hΩ) hconn hz₀
      ((accPt_iff_frequently_nhdsNE.mp hacc).mono fun z hz ↦ hqf_ball hz)
  have hunif : TendstoUniformlyOn F f atTop K :=
    (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK).mp
      ((hconv.congr_right hqf).mono hKI)
  obtain ⟨N, hN⟩ := (Metric.tendstoUniformlyOn_iff.mp hunif ε hε).exists
  have hlt : ‖F N (s N) - f (s N)‖ < ε := by
    simpa [dist_eq_norm, norm_sub_rev] using hN (s N) (hsK N)
  exact not_lt_of_ge (hge N) hlt

/-- For a holomorphic function on `verticalStrip (Set.Ioo a b)` that is bounded on every compactly
contained closed substrip, strong recurrence on a single positive-radius closed disc inside the
strip propagates to every compact subset of the strip. -/
theorem isStronglyRecurrentOn_of_closedBall_of_bddOn_substrips {a b : ℝ} {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (verticalStrip (Set.Ioo a b)))
    (hbdd : ∀ a' b', a < a' → b' < b →
      BddAbove ((fun s ↦ ‖f s‖) '' verticalStrip (Set.Icc a' b')))
    {z₀ : ℂ} {r : ℝ} (hr : 0 < r)
    (hball : Metric.closedBall z₀ r ⊆ verticalStrip (Set.Ioo a b))
    (hrec : IsStronglyRecurrentOn f (Metric.closedBall z₀ r))
    {K : Set ℂ} (hK : IsCompact K) (hKI : K ⊆ verticalStrip (Set.Ioo a b)) :
    IsStronglyRecurrentOn f K := by
  rw [isStronglyRecurrentOn_def] at hrec ⊢
  intro ε hε
  obtain ⟨δ, hδ, hsub⟩ :=
    exists_recurrenceSet_subset_of_bddOn_substrips hf hbdd hr hball hK hKI hε
  exact (hrec δ hδ).trans_le (upperDensity_mono hsub)

/-- Positive half-line version of `isStronglyRecurrentOn_of_closedBall_of_bddOn_substrips`. -/
theorem isPosStronglyRecurrentOn_of_closedBall_of_bddOn_substrips {a b : ℝ} {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (verticalStrip (Set.Ioo a b)))
    (hbdd : ∀ a' b', a < a' → b' < b →
      BddAbove ((fun s ↦ ‖f s‖) '' verticalStrip (Set.Icc a' b')))
    {z₀ : ℂ} {r : ℝ} (hr : 0 < r)
    (hball : Metric.closedBall z₀ r ⊆ verticalStrip (Set.Ioo a b))
    (hrec : IsPosStronglyRecurrentOn f (Metric.closedBall z₀ r))
    {K : Set ℂ} (hK : IsCompact K) (hKI : K ⊆ verticalStrip (Set.Ioo a b)) :
    IsPosStronglyRecurrentOn f K := by
  rw [isPosStronglyRecurrentOn_def] at hrec ⊢
  intro ε hε
  obtain ⟨δ, hδ, hsub⟩ :=
    exists_recurrenceSet_subset_of_bddOn_substrips hf hbdd hr hball hK hKI hε
  exact (hrec δ hδ).trans_le (upperDensity_mono (inter_subset_inter_right _ hsub))

/-- Negative half-line version of `isStronglyRecurrentOn_of_closedBall_of_bddOn_substrips`. -/
theorem isNegStronglyRecurrentOn_of_closedBall_of_bddOn_substrips {a b : ℝ} {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (verticalStrip (Set.Ioo a b)))
    (hbdd : ∀ a' b', a < a' → b' < b →
      BddAbove ((fun s ↦ ‖f s‖) '' verticalStrip (Set.Icc a' b')))
    {z₀ : ℂ} {r : ℝ} (hr : 0 < r)
    (hball : Metric.closedBall z₀ r ⊆ verticalStrip (Set.Ioo a b))
    (hrec : IsNegStronglyRecurrentOn f (Metric.closedBall z₀ r))
    {K : Set ℂ} (hK : IsCompact K) (hKI : K ⊆ verticalStrip (Set.Ioo a b)) :
    IsNegStronglyRecurrentOn f K := by
  rw [isNegStronglyRecurrentOn_def] at hrec ⊢
  intro ε hε
  obtain ⟨δ, hδ, hsub⟩ :=
    exists_recurrenceSet_subset_of_bddOn_substrips hf hbdd hr hball hK hKI hε
  exact (hrec δ hδ).trans_le (upperDensity_mono (inter_subset_inter_right _ hsub))

/-! ### Bergman L²-to-sup strong recurrence criterion on closed discs -/

private lemma bergmanConst_pos {ρ : ℝ} (hρ : 0 < ρ) :
    0 < (volume.real (Metric.ball (0 : ℂ) ρ))⁻¹ *
      ((volume (Metric.ball (0 : ℂ) ρ)) ^ (1 / 2 : ℝ)).toReal := by
  have h1 : 0 < volume.real (Metric.ball (0 : ℂ) ρ) :=
    Metric.measureReal_ball_pos volume 0 hρ
  have hvol_pos : 0 < volume (Metric.ball (0 : ℂ) ρ) :=
    Metric.measure_ball_pos volume 0 hρ
  have hvol_ne_top : volume (Metric.ball (0 : ℂ) ρ) ≠ ⊤ :=
    measure_ball_lt_top.ne
  have h2 : 0 < ((volume (Metric.ball (0 : ℂ) ρ)) ^ (1 / 2 : ℝ)).toReal := by
    rw [ENNReal.toReal_pos_iff]
    exact ⟨ENNReal.rpow_pos hvol_pos hvol_ne_top,
      (ENNReal.rpow_ne_top_of_nonneg (by positivity) hvol_ne_top).lt_top⟩
  exact mul_pos (inv_pos.mpr h1) h2

private lemma continuousAt_bergmanConst {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀) :
    ContinuousAt
      (fun ρ : ℝ ↦ (volume.real (Metric.ball (0 : ℂ) ρ))⁻¹ *
        ((volume (Metric.ball (0 : ℂ) ρ)) ^ (1 / 2 : ℝ)).toReal)
      ρ₀ := by
  set V₁ : ℝ := volume.real (Metric.ball (0 : ℂ) 1)
  have hV₁_pos : 0 < V₁ := Metric.measureReal_ball_pos volume 0 zero_lt_one
  have hdim : Module.finrank ℝ ℂ = 2 := by
    rw [Complex.finrank_real_complex]
  have heq :
      (fun ρ : ℝ ↦ (volume.real (Metric.ball (0 : ℂ) ρ))⁻¹ *
        ((volume (Metric.ball (0 : ℂ) ρ)) ^ (1 / 2 : ℝ)).toReal) =ᶠ[𝓝 ρ₀]
      (fun ρ : ℝ ↦ (ρ ^ 2 * V₁)⁻¹ * (ρ ^ 2 * V₁) ^ (1 / 2 : ℝ)) := by
    filter_upwards [Ioi_mem_nhds hρ₀] with ρ hρ
    have hρ' : 0 < ρ := mem_Ioi.mp hρ
    have hvol : volume (Metric.ball (0 : ℂ) ρ) =
        ENNReal.ofReal (ρ ^ 2) * volume (Metric.ball (0 : ℂ) 1) := by
      simpa [hdim] using
        Measure.addHaar_ball (μ := (volume : Measure ℂ)) (0 : ℂ) hρ'.le
    have hreal : volume.real (Metric.ball (0 : ℂ) ρ) = ρ ^ 2 * V₁ := by
      rw [measureReal_def, hvol, ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg ρ)]
      rfl
    rw [hreal, ← ENNReal.toReal_rpow, ← measureReal_def, hreal]
  refine ContinuousAt.congr ?_ heq.symm
  have hbase : ContinuousAt (fun ρ : ℝ ↦ ρ ^ 2 * V₁) ρ₀ :=
    (continuous_pow 2 |>.mul continuous_const).continuousAt
  have hbase_ne : ρ₀ ^ 2 * V₁ ≠ 0 := (mul_pos (sq_pos_of_pos hρ₀) hV₁_pos).ne'
  exact (hbase.inv₀ hbase_ne).mul (hbase.rpow continuousAt_const (Or.inl hbase_ne))

/-- Pointwise Bergman $L^2$-to-sup estimate: a function holomorphic on `Metric.ball z₀ R` and
continuous on `Metric.closedBall z₀ R` is uniformly bounded on `Metric.closedBall z₀ r`
(`r < R`) by a constant depending only on `R - r` times the $L^2$ norm over
`Metric.ball z₀ R`. -/
theorem norm_le_sqrt_integral_sq_of_differentiableOn {f : ℂ → ℂ} {z₀ : ℂ} {r R : ℝ}
    (hrR : r < R)
    (hf : DifferentiableOn ℂ f (Metric.ball z₀ R))
    (hcont : ContinuousOn f (Metric.closedBall z₀ R))
    {z : ℂ} (hz : z ∈ Metric.closedBall z₀ r) :
    ‖f z‖ ≤ ((MeasureTheory.volume.real (Metric.ball (0 : ℂ) (R - r)))⁻¹ *
      ((MeasureTheory.volume (Metric.ball (0 : ℂ) (R - r))) ^ (1 / 2 : ℝ)).toReal) *
      Real.sqrt (∫ w in Metric.ball z₀ R, ‖f w‖ ^ 2) := by
  let U : TopologicalSpace.Opens ℂ := ⟨Metric.ball z₀ R, Metric.isOpen_ball⟩
  let μ : Measure ℂ := volume.restrict (U : Set ℂ)
  have hfin : IsFiniteMeasure μ := ⟨by simp [μ, U, measure_ball_lt_top]⟩
  have hmeas : AEStronglyMeasurable f μ :=
    (hcont.mono Metric.ball_subset_closedBall).aestronglyMeasurable measurableSet_ball
  obtain ⟨M, hM⟩ := (isCompact_closedBall z₀ R).exists_bound_of_continuousOn hcont
  have hmem : MemLp f 2 μ :=
    MemLp.of_bound hmeas M
      (ae_restrict_of_forall_mem measurableSet_ball fun w hw ↦
        hM w (Metric.ball_subset_closedBall hw))
  let u : Lp ℂ 2 μ := hmem.toLp f
  have hu : u =ᵐ[μ] f := hmem.coeFn_toLp
  have hnorm_u : ‖u‖ = Real.sqrt (∫ w in Metric.ball z₀ R, ‖f w‖ ^ 2) := by
    rw [Lp.norm_def, eLpNorm_congr_ae hu,
      eLpNorm_eq_eLpNorm' (by norm_num) ENNReal.ofNat_ne_top hmeas,
      eLpNorm'_eq_lintegral_eNorm]
    simp only [ENNReal.toReal_ofNat]
    rw [← ENNReal.toReal_rpow, ← Real.sqrt_eq_rpow]
    congr 1
    have hsq_eq :
        ∫⁻ w, ‖f w‖ₑ ^ (2 : ℝ) ∂μ = ∫⁻ w, ENNReal.ofReal (‖f w‖ ^ 2) ∂μ := by
      refine lintegral_congr fun w ↦ ?_
      rw [ENNReal.rpow_two, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    rw [hsq_eq, ← integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun w ↦ sq_nonneg ‖f w‖) (hmeas.norm.pow 2)]
    rfl
  have hbound : ∀ ρ ∈ Set.Ioo (0 : ℝ) (R - r),
      ‖f z‖ ≤ ((volume.real (Metric.ball (0 : ℂ) ρ))⁻¹ *
        ((volume (Metric.ball (0 : ℂ) ρ)) ^ (1 / 2 : ℝ)).toReal) *
        Real.sqrt (∫ w in Metric.ball z₀ R, ‖f w‖ ^ 2) := by
    intro ρ hρ
    have hsub : Metric.closedBall z ρ ⊆ (U : Set ℂ) := by
      intro w hw
      have h1 : dist w z ≤ ρ := Metric.mem_closedBall.mp hw
      have h2 : dist z z₀ ≤ r := Metric.mem_closedBall.mp hz
      have h3 : dist w z₀ < R := (dist_triangle w z z₀).trans_lt (by linarith [hρ.2])
      exact Metric.mem_ball.mpr h3
    simpa [hnorm_u] using
      TauCeti.HolomorphicFunctions.norm_le_Lp_norm (U := U) hf hu hρ.1 hsub
  have hcont_c :
      Tendsto
        (fun ρ : ℝ ↦ ((volume.real (Metric.ball (0 : ℂ) ρ))⁻¹ *
          ((volume (Metric.ball (0 : ℂ) ρ)) ^ (1 / 2 : ℝ)).toReal) *
          Real.sqrt (∫ w in Metric.ball z₀ R, ‖f w‖ ^ 2))
        (𝓝[<] (R - r))
        (𝓝 (((volume.real (Metric.ball (0 : ℂ) (R - r)))⁻¹ *
          ((volume (Metric.ball (0 : ℂ) (R - r))) ^ (1 / 2 : ℝ)).toReal) *
          Real.sqrt (∫ w in Metric.ball z₀ R, ‖f w‖ ^ 2))) :=
    ((continuousAt_bergmanConst (sub_pos.mpr hrR)).tendsto.mono_left nhdsWithin_le_nhds).mul_const _
  exact ge_of_tendsto hcont_c
    (mem_of_superset (Ioo_mem_nhdsLT (sub_pos.mpr hrR)) hbound)

private lemma l2_set_subset_recurrenceSet {I : Set ℝ} {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (verticalStrip I)) {z₀ : ℂ} {r R : ℝ}
    (hrR : r < R) (hball : Metric.closedBall z₀ R ⊆ verticalStrip I)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0,
      {t : ℝ | ∫ w in Metric.ball z₀ R, ‖f (w + Complex.I * (t : ℂ)) - f w‖ ^ 2 < δ} ⊆
        recurrenceSet f (Metric.closedBall z₀ r) ε := by
  let C : ℝ := (volume.real (Metric.ball (0 : ℂ) (R - r)))⁻¹ *
    ((volume (Metric.ball (0 : ℂ) (R - r))) ^ (1 / 2 : ℝ)).toReal
  have hC : 0 < C := bergmanConst_pos (sub_pos.mpr hrR)
  refine ⟨(ε / C) ^ 2, by positivity, fun t ht ↦ ?_⟩
  rw [mem_recurrenceSet_iff]
  intro s hs
  let g : ℂ → ℂ := fun w ↦ f (w + Complex.I * (t : ℂ)) - f w
  have hg_strip : DifferentiableOn ℂ g (verticalStrip I) :=
    (hf.comp (differentiableOn_id.add (differentiableOn_const _))
      fun w hw ↦ add_I_mul_real_mem_verticalStrip_iff.mpr hw).sub hf
  have hle := norm_le_sqrt_integral_sq_of_differentiableOn hrR
    (hg_strip.mono (Metric.ball_subset_closedBall.trans hball))
    (hg_strip.continuousOn.mono hball) hs
  have hsqrt_lt : Real.sqrt (∫ w in Metric.ball z₀ R, ‖g w‖ ^ 2) < ε / C :=
    (Real.sqrt_lt' (div_pos hε hC)).mpr ht
  calc
    ‖f (s + Complex.I * (t : ℂ)) - f s‖
      ≤ C * Real.sqrt (∫ w in Metric.ball z₀ R, ‖g w‖ ^ 2) := hle
    _ < C * (ε / C) := mul_lt_mul_of_pos_left hsqrt_lt hC
    _ = ε := mul_div_cancel₀ ε hC.ne'

/-- If `f` is holomorphic on `verticalStrip I` and the set of vertical shifts with arbitrarily
small $L^2$-deviation on `Metric.ball z₀ R` (`Metric.closedBall z₀ R ⊆ verticalStrip I`) has
positive upper Lebesgue density, then `f` is strongly recurrent on `Metric.closedBall z₀ r` for
every `r < R`. -/
theorem isStronglyRecurrentOn_closedBall_of_l2_recurrence {I : Set ℝ}
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (verticalStrip I)) {z₀ : ℂ} {r R : ℝ}
    (hrR : r < R) (hball : Metric.closedBall z₀ R ⊆ verticalStrip I)
    (hl2 : ∀ δ > 0, 0 < upperDensity
      {t : ℝ | ∫ w in Metric.ball z₀ R, ‖f (w + Complex.I * (t : ℂ)) - f w‖ ^ 2 < δ}) :
    IsStronglyRecurrentOn f (Metric.closedBall z₀ r) := by
  rw [isStronglyRecurrentOn_def]
  intro ε hε
  obtain ⟨δ, hδ, hsub⟩ := l2_set_subset_recurrenceSet hf hrR hball hε
  exact (hl2 δ hδ).trans_le (upperDensity_mono hsub)

/-- Positive half-line version of `isStronglyRecurrentOn_closedBall_of_l2_recurrence`. -/
theorem isPosStronglyRecurrentOn_closedBall_of_l2_recurrence {I : Set ℝ}
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (verticalStrip I)) {z₀ : ℂ} {r R : ℝ}
    (hrR : r < R) (hball : Metric.closedBall z₀ R ⊆ verticalStrip I)
    (hl2 : ∀ δ > 0, 0 < upperDensity (Set.Ici 0 ∩
      {t : ℝ | ∫ w in Metric.ball z₀ R, ‖f (w + Complex.I * (t : ℂ)) - f w‖ ^ 2 < δ})) :
    IsPosStronglyRecurrentOn f (Metric.closedBall z₀ r) := by
  rw [isPosStronglyRecurrentOn_def]
  intro ε hε
  obtain ⟨δ, hδ, hsub⟩ := l2_set_subset_recurrenceSet hf hrR hball hε
  exact (hl2 δ hδ).trans_le (upperDensity_mono (inter_subset_inter_right _ hsub))

/-- Negative half-line version of `isStronglyRecurrentOn_closedBall_of_l2_recurrence`. -/
theorem isNegStronglyRecurrentOn_closedBall_of_l2_recurrence {I : Set ℝ}
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (verticalStrip I)) {z₀ : ℂ} {r R : ℝ}
    (hrR : r < R) (hball : Metric.closedBall z₀ R ⊆ verticalStrip I)
    (hl2 : ∀ δ > 0, 0 < upperDensity (Set.Iic 0 ∩
      {t : ℝ | ∫ w in Metric.ball z₀ R, ‖f (w + Complex.I * (t : ℂ)) - f w‖ ^ 2 < δ})) :
    IsNegStronglyRecurrentOn f (Metric.closedBall z₀ r) := by
  rw [isNegStronglyRecurrentOn_def]
  intro ε hε
  obtain ⟨δ, hδ, hsub⟩ := l2_set_subset_recurrenceSet hf hrR hball hε
  exact (hl2 δ hδ).trans_le (upperDensity_mono (inter_subset_inter_right _ hsub))

end TauCeti.LFunctions
