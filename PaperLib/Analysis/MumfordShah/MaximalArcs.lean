/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.MumfordShah.UnitSpeedCurves

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Data.Fintype.Card

/-!
# Maximal Unit-Speed Arcs, Local Half-Arc Germs, and Periodic Jordan Loops

Standard Lean axioms geometric infrastructure supporting the compactness decomposition of planar
$C^1$
trichotomy sets (`MeasureTheory.isMSC1Network_of_isCompact_c1_trichotomy`).

## Main declarations

- `MeasureTheory.LocalHalfArc`: an embedded unit-speed $C^1$ half-arc leaving a singular vertex `v`
  into the regular locus `M`.
- `MeasureTheory.exists_localHalfArc_of_looseEnd`,
  `MeasureTheory.exists_localHalfArc_of_tripleJunction`: extraction of 1 (resp. 3 pairwise
  disjoint) unit-speed half-arcs at a $C^1$ loose end (resp. triple junction).
- `MeasureTheory.local_extension_limit_hits_V`: endpoint limit and local continuation across
  regular points for a unit-speed $C^1$ curve in `M` inside a compact set `K`.
- `MeasureTheory.exists_maximal_unitSpeed`: existence and uniqueness of the maximal unit-speed
  $C^1$ extension `(D, Φ)` in `M` with given initial point and unit tangent, tending to `K \ M`
  at any finite endpoint.
- `MeasureTheory.open_in_K_of_unitSpeed_image`: open-in-`K` chart around any interior image point
  of a unit-speed $C^1$ curve in `M`.
- `MeasureTheory.periodic_jordanCurve_of_noninj`: a non-injective maximal unit-speed $C^1$ curve
  is globally periodic on `ℝ` and traces an open-in-`K` $C^1$ Jordan curve.
- `MeasureTheory.exists_unitSpeed_compact_length_bound`: global finite arc-length bound for all
  injective unit-speed $C^1$ curves in the regular locus `M = K \ V` of a compact $C^1$ trichotomy
  set `K`.
-/

public section

namespace MeasureTheory

open Filter Metric Set Topology

/-! ### Local unit-speed half-arcs at singular vertices -/

/-- A local unit-speed $C^1$ half-arc of length `L > 0` leaving a vertex `v` into a regular locus
`M ⊆ ℂ`. -/
@[ext]
structure LocalHalfArc (M : Set ℂ) (v : ℂ) where
  /-- Arc length of the local half-arc. -/
  L : ℝ
  /-- Strict positivity of the arc length. -/
  hL : 0 < L
  /-- Global unit-speed $C^1$ parameterization `η : ℝ → ℂ`. -/
  η : ℝ → ℂ
  /-- $C^1$ regularity of `η`. -/
  hC1 : ContDiff ℝ 1 η
  /-- Unit-speed normalization `‖deriv η u‖ = 1`. -/
  hunit : ∀ u, ‖deriv η u‖ = 1
  /-- Injectivity on `[0, L]`. -/
  hinj : InjOn η (Icc 0 L)
  /-- Basepoint condition `η 0 = v`. -/
  h0 : η 0 = v
  /-- The punctured half-arc `η '' (0, L]` lies in the regular locus `M`. -/
  hM : η '' Ioc 0 L ⊆ M

/-- Every $C^1$ loose end `v ∈ K` with punctured neighborhood in `M` admits a local unit-speed
half-arc `h : LocalHalfArc M v` capturing `K ∩ ball v r` for small `r > 0`. -/
theorem exists_localHalfArc_of_looseEnd {K M : Set ℂ} {v : ℂ}
    (hloose : IsC1LooseEnd K v) (hM_punc : ∃ r₁ > 0, (K ∩ ball v r₁) \ {v} ⊆ M) :
    ∃ r > 0, ∃ h : LocalHalfArc M v, K ∩ ball v r ⊆ h.η '' Ico 0 h.L := by
  obtain ⟨_, r₀, hr₀, γ, hC1, hinj, hderiv, h0, _, hsub, hloc⟩ := isC1LooseEnd_def.1 hloose
  obtain ⟨r₁, hr₁, hMp⟩ := hM_punc
  have hcont0 : ContinuousWithinAt γ (Icc 0 1) 0 :=
    hC1.continuousOn.continuousWithinAt ⟨le_rfl, zero_le_one⟩
  obtain ⟨η₀, hη₀, hη₀ball⟩ := Metric.mem_nhdsWithin_iff.1 <|
    hcont0.eventually (by rw [h0]; exact ball_mem_nhds v (lt_min hr₀ hr₁))
  set ε : ℝ := min (1 / 2) (η₀ / 2)
  have hε : 0 < ε := lt_min (by norm_num) (half_pos hη₀)
  have hεlt1 : ε < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hγM : γ '' Ioc 0 ε ⊆ M := by
    rintro _ ⟨t, ht, rfl⟩
    have htb : γ t ∈ ball v (min r₀ r₁) := hη₀ball ⟨by
      rw [mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht.1]
      exact lt_of_le_of_lt ht.2 (lt_of_le_of_lt (min_le_right _ _) (half_lt_self hη₀)),
      ⟨ht.1.le, ht.2.trans hεlt1.le⟩⟩
    have hne : γ t ≠ v := fun hEq ↦
      ht.1.ne' (hinj ⟨ht.1.le, ht.2.trans hεlt1.le⟩ ⟨le_rfl, zero_le_one⟩ (hEq.trans h0.symm))
    exact hMp ⟨⟨hsub ⟨t, ⟨ht.1.le, ht.2.trans_lt hεlt1⟩, rfl⟩,
      ball_subset_ball (min_le_right _ _) htb⟩, hne⟩
  have hFcl : IsClosed (γ '' Icc ε 1) :=
    (isCompact_Icc.image_of_continuousOn
      (hC1.continuousOn.mono (Icc_subset_Icc hε.le le_rfl))).isClosed
  have hnotF : v ∉ γ '' Icc ε 1 := by
    rintro ⟨t, ht, hEq⟩
    have ht0 := hinj ⟨hε.le.trans ht.1, ht.2⟩ ⟨le_rfl, zero_le_one⟩ (hEq.trans h0.symm)
    linarith [ht.1]
  obtain ⟨r, hr, hrball⟩ := Metric.isOpen_iff.1 (isOpen_ball.sdiff hFcl) v
    ⟨mem_ball_self hr₀, hnotF⟩
  obtain ⟨L, hL, η, hηC1, hηu, hηinj, hη0, _, _, _, hIco, hIoc⟩ :=
    exists_unitSpeed_reparam (a := 0) (b := ε) hε
      (hC1.mono (Icc_subset_Icc le_rfl hεlt1.le))
      (hinj.mono (Icc_subset_Icc le_rfl hεlt1.le))
      fun t ht ↦ hderiv t ⟨ht.1, ht.2.trans hεlt1.le⟩
  refine ⟨r, hr, ⟨L, hL, η, hηC1, hηu, hηinj, hη0.trans h0, hIoc.symm ▸ hγM⟩, ?_⟩
  rintro z ⟨hzK, hzb⟩
  obtain ⟨hzr₀, hzF⟩ := hrball hzb
  obtain ⟨t, ht, rfl⟩ := hloc ⟨hzK, hzr₀⟩
  have htlt : t < ε := by by_contra hge; exact hzF ⟨t, ⟨not_lt.1 hge, ht.2.le⟩, rfl⟩
  exact hIco.symm ▸ ⟨t, ⟨ht.1, htlt⟩, rfl⟩

/-- Every $C^1$ triple junction `v ∈ K` with punctured neighborhood in `M` admits three pairwise
disjoint local unit-speed half-arcs `h : Fin 3 → LocalHalfArc M v` capturing `K ∩ ball v r`. -/
theorem exists_localHalfArc_of_tripleJunction {K M : Set ℂ} {v : ℂ}
    (htri : IsC1TripleJunction K v) (hM_punc : ∃ r₁ > 0, (K ∩ ball v r₁) \ {v} ⊆ M) :
    ∃ r > 0, ∃ h : Fin 3 → LocalHalfArc M v,
      (∀ i j, i ≠ j → Disjoint ((h i).η '' Ioc 0 (h i).L) ((h j).η '' Ioc 0 (h j).L)) ∧
      K ∩ ball v r ⊆ ⋃ i, (h i).η '' Ico 0 (h i).L := by
  obtain ⟨_, r₀, hr₀, γ, hC1, hinj, hderiv, h0, _, hdisj, _, hsub, hloc⟩ :=
    isC1TripleJunction_def.1 htri
  obtain ⟨r₁, hr₁, hMp⟩ := hM_punc
  have hε_each : ∀ i : Fin 3, ∃ ε > 0, ε < 1 ∧
      ∀ t ∈ Icc 0 ε, γ i t ∈ ball v (min r₀ r₁) := fun i ↦ by
    have hc : ContinuousWithinAt (γ i) (Icc 0 1) 0 :=
      (hC1 i).continuousOn.continuousWithinAt ⟨le_rfl, zero_le_one⟩
    obtain ⟨η₀, hη₀, hball⟩ := Metric.mem_nhdsWithin_iff.1 <|
      hc.eventually (by rw [h0 i]; exact ball_mem_nhds v (lt_min hr₀ hr₁))
    refine ⟨min (1 / 2) (η₀ / 2), lt_min (by norm_num) (half_pos hη₀),
      lt_of_le_of_lt (min_le_left _ _) (by norm_num), fun t ht ↦ hball ⟨?_, ht.1,
        ht.2.trans ((min_le_left _ _).trans (by norm_num))⟩⟩
    rw [mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
    exact lt_of_le_of_lt ht.2 (lt_of_le_of_lt (min_le_right _ _) (half_lt_self hη₀))
  choose εi hεi_pos hεi_lt1 hεi_ball using hε_each
  have hFcl : IsClosed (⋃ i : Fin 3, γ i '' Icc (εi i) 1) :=
    isClosed_iUnion_of_finite fun i ↦ (isCompact_Icc.image_of_continuousOn
      ((hC1 i).continuousOn.mono (Icc_subset_Icc (hεi_pos i).le le_rfl))).isClosed
  have hnotF : v ∉ ⋃ i : Fin 3, γ i '' Icc (εi i) 1 := by
    rintro ⟨_, ⟨i, rfl⟩, t, ht, hEq⟩
    have ht0 := hinj i ⟨(hεi_pos i).le.trans ht.1, ht.2⟩ ⟨le_rfl, zero_le_one⟩
      (hEq.trans (h0 i).symm)
    linarith [ht.1, hεi_pos i]
  obtain ⟨r, hr, hrball⟩ := Metric.isOpen_iff.1 (isOpen_ball.sdiff hFcl) v
    ⟨mem_ball_self hr₀, hnotF⟩
  have hrep : ∀ i : Fin 3, ∃ h : LocalHalfArc M v,
      h.η '' Ico 0 h.L = γ i '' Ico 0 (εi i) ∧ h.η '' Ioc 0 h.L = γ i '' Ioc 0 (εi i) := fun i ↦ by
    obtain ⟨L, hL, η, hηC1, hηu, hηinj, hη0, _, _, _, hIco, hIoc⟩ :=
      exists_unitSpeed_reparam (a := 0) (b := εi i) (hεi_pos i)
        ((hC1 i).mono (Icc_subset_Icc le_rfl (hεi_lt1 i).le))
        ((hinj i).mono (Icc_subset_Icc le_rfl (hεi_lt1 i).le))
        fun t ht ↦ hderiv i t ⟨ht.1, ht.2.trans (hεi_lt1 i).le⟩
    have hγM : γ i '' Ioc 0 (εi i) ⊆ M := by
      rintro _ ⟨t, ht, rfl⟩
      have hne : γ i t ≠ v := fun hEq ↦ ht.1.ne'
        (hinj i ⟨ht.1.le, ht.2.trans (hεi_lt1 i).le⟩ ⟨le_rfl, zero_le_one⟩ (hEq.trans (h0 i).symm))
      exact hMp ⟨⟨hsub (mem_iUnion.2 ⟨i, t, ⟨ht.1.le, ht.2.trans_lt (hεi_lt1 i)⟩, rfl⟩),
        ball_subset_ball (min_le_right _ _) (hεi_ball i t ⟨ht.1.le, ht.2⟩)⟩, hne⟩
    exact ⟨⟨L, hL, η, hηC1, hηu, hηinj, hη0.trans (h0 i), hIoc.symm ▸ hγM⟩, hIco, hIoc⟩
  choose h hIco hIoc using hrep
  refine ⟨r, hr, h, fun i j hij ↦ ?_, ?_⟩
  · rw [hIoc i, hIoc j]
    exact (hdisj i j hij).mono (image_mono (Ioc_subset_Ioc le_rfl (hεi_lt1 i).le))
      (image_mono (Ioc_subset_Ioc le_rfl (hεi_lt1 j).le))
  · rintro z ⟨hzK, hzb⟩
    obtain ⟨hzr₀, hzF⟩ := hrball hzb
    obtain ⟨_, ⟨i, rfl⟩, t, ht, rfl⟩ := hloc ⟨hzK, hzr₀⟩
    have htlt : t < εi i := by
      by_contra hge
      exact hzF (mem_iUnion.2 ⟨i, t, ⟨not_lt.1 hge, ht.2.le⟩, rfl⟩)
    exact mem_iUnion.2 ⟨i, (hIco i).symm ▸ ⟨t, ⟨ht.1, htlt⟩, rfl⟩⟩

/-! ### Maximal unit-speed extension and periodic Jordan curves -/

/-- A unit-speed $C^1$ curve `Φ` on `(a, b)` inside the regular locus `M` of a compact set `K`
admits a unique left-limit `w ∈ K` at `b`; if `w ∈ M`, `Φ` extends strictly past `b`. -/
theorem local_extension_limit_hits_V {K M : Set ℂ} {a b : ℝ} {Φ : ℝ → ℂ}
    (hKcomp : IsCompact K) (hMsub : M ⊆ K) (hregM : ∀ x ∈ M, IsC1RegularArcPoint K x)
    (hopenM : ∀ x ∈ M, ∃ r₁ > 0, K ∩ ball x r₁ ⊆ M)
    (hΦ : UnitSpeedIn M a b Φ) :
    ∃ w ∈ K, Tendsto Φ (𝓝[<] b) (𝓝 w) ∧
      (w ∈ M → ∃ δ > 0, ∃ Φ' : ℝ → ℂ, UnitSpeedIn M a (b + δ) Φ' ∧ EqOn Φ' Φ (Ioo a b)) := by
  let seq : ℕ → ℝ := fun n ↦ b - (b - a) / ((n : ℝ) + 2)
  have hseq_in : ∀ n, seq n ∈ Ioo a b := fun n ↦ by
    have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hlt : (b - a) / ((n : ℝ) + 2) < b - a :=
      div_lt_self (sub_pos.2 hΦ.1) (by linarith [Nat.cast_nonneg (α := ℝ) n])
    exact ⟨by dsimp [seq]; linarith, by dsimp [seq]; linarith [div_pos (sub_pos.2 hΦ.1) hpos]⟩
  have hseq_tend : Tendsto seq atTop (𝓝 b) := by
    have h0 : Tendsto (fun n : ℕ ↦ (b - a) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [seq] using tendsto_const_nhds.sub h0
  obtain ⟨w, hwK, ψ, hψ_mono, hw_tend⟩ :=
    hKcomp.isSeqCompact (x := fun n ↦ Φ (seq n)) fun n ↦ hMsub (hΦ.2.2.2 _ (hseq_in n))
  have hΦ_tend : Tendsto Φ (𝓝[<] b) (𝓝 w) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have h1 := (Metric.tendsto_nhds.1 hw_tend) (ε / 2) (half_pos hε)
    have h2 := (Metric.tendsto_nhds.1 (hseq_tend.comp hψ_mono.tendsto_atTop)) (ε / 2) (half_pos hε)
    obtain ⟨k, hk1, hk2⟩ := (h1.and h2).exists
    refine Metric.mem_nhdsWithin_iff.2 ⟨min (ε / 2) (b - a),
      lt_min (half_pos hε) (sub_pos.2 hΦ.1), fun t ⟨ht, htb⟩ ↦ ?_⟩
    have ht_in : t ∈ Ioo a b := by
      rw [mem_ball, Real.dist_eq, abs_lt] at ht
      exact ⟨by linarith [ht.1, min_le_right (ε / 2) (b - a)], htb⟩
    have hdist_ts : |t - seq (ψ k)| < ε / 2 := by
      have htb1 : b - t < ε / 2 := by
        rw [mem_ball, Real.dist_eq, abs_lt] at ht; linarith [ht.1, min_le_left (ε / 2) (b - a)]
      have hsb : b - seq (ψ k) < ε / 2 := by
        dsimp only [Function.comp_apply] at hk2
        rw [Real.dist_eq, abs_lt] at hk2; linarith [hk2.1]
      exact abs_lt.2 ⟨by linarith [htb1, (hseq_in (ψ k)).2], by linarith [hsb, mem_Iio.1 htb]⟩
    calc dist (Φ t) w
        ≤ dist (Φ t) (Φ (seq (ψ k))) + dist (Φ (seq (ψ k))) w := dist_triangle _ _ _
      _ = ‖Φ t - Φ (seq (ψ k))‖ + dist (Φ (seq (ψ k))) w := by rw [dist_eq_norm]
      _ ≤ |t - seq (ψ k)| + dist (Φ (seq (ψ k))) w := by
          gcongr; exact hΦ.dist_le ht_in (hseq_in (ψ k))
      _ < ε / 2 + ε / 2 := add_lt_add hdist_ts hk1
      _ = ε := add_halves ε
  refine ⟨w, hwK, hΦ_tend, fun hwM ↦ ?_⟩
  obtain ⟨δ, r, hδ, hr, α, hαC1, hαu, hαinj, hα0, hαM, hαloc⟩ :=
    exists_unitSpeed_chart_of_regular (hregM w hwM) (hopenM w hwM)
  obtain ⟨η, hη, hηball⟩ := Metric.mem_nhdsWithin_iff.1 (hΦ_tend.eventually (ball_mem_nhds w hr))
  set ε : ℝ := min ((b - a) / 2) (η / 2)
  have hε : 0 < ε := lt_min (half_pos (sub_pos.2 hΦ.1)) (half_pos hη)
  have hε_1 : ε ≤ (b - a) / 2 := min_le_left _ _
  have hε_2 : ε ≤ η / 2 := min_le_right _ _
  have hεsub : Ioo (b - ε) b ⊆ Ioo a b := fun t ht ↦ ⟨by linarith [ht.1], ht.2⟩
  obtain ⟨σ, c, hσ, htr⟩ := unitSpeed_transition_on_Ioo_symm hαC1 hαu hαinj
    (hΦ.2.1.mono hεsub) (fun t ht ↦ hΦ.2.2.1 t (hεsub ht)) fun t ht ↦
      hαloc ⟨hMsub (hΦ.2.2.2 t (hεsub ht)), hηball ⟨by
        rw [mem_ball, Real.dist_eq, abs_lt]
        exact ⟨by linarith [ht.1, hε_2], by linarith [ht.2, hη]⟩, ht.2⟩⟩
  have hσb : σ * b + c = 0 := by
    have hcont_t : Tendsto (fun t ↦ α (σ * t + c)) (𝓝[<] b) (𝓝 (α (σ * b + c))) :=
      (hαC1.continuous.comp ((continuous_const.mul continuous_id).add continuous_const)
        |>.continuousAt.tendsto).mono_left nhdsWithin_le_nhds
    have hΦ_eq : Φ =ᶠ[𝓝[<] b] fun t ↦ α (σ * t + c) := by
      filter_upwards [Ioo_mem_nhdsLT (sub_lt_self b hε)] with t ht
      exact (htr t ht).2.1
    have hw_eq : α (σ * b + c) = α 0 :=
      (tendsto_nhds_unique hcont_t (hΦ_tend.congr' hΦ_eq)).trans hα0.symm
    have hcl : σ * b + c ∈ Icc (-δ) δ := isClosed_Icc.mem_of_tendsto
      ((((continuous_const.mul continuous_id).add continuous_const).continuousAt.tendsto).mono_left
        nhdsWithin_le_nhds)
      (Filter.eventually_of_mem (Ioo_mem_nhdsLT (sub_lt_self b hε)) fun t ht ↦
        Ioo_subset_Icc_self (htr t ht).1)
    exact hαinj hcl ⟨by linarith, by linarith⟩ hw_eq
  have harg : ∀ t : ℝ, σ * t + c = σ * (t - b) := fun t ↦ by linarith [hσb]
  have hΦ_α : ∀ t ∈ Ioo (b - ε) b, Φ t = α (σ * (t - b)) := fun t ht ↦ by
    simpa [harg t] using (htr t ht).2.1
  let Φ' : ℝ → ℂ := fun t ↦ if t < b then Φ t else α (σ * (t - b))
  have hΦ'_eq : EqOn Φ' Φ (Ioo a b) := fun t ht ↦ by simp [Φ', ht.2]
  have hΦ'_right : EqOn Φ' (fun t ↦ α (σ * (t - b))) (Ioo (b - ε) (b + δ)) := fun t ht ↦ by
    dsimp [Φ']; split_ifs with hlt
    · exact hΦ_α t ⟨ht.1, hlt⟩
    · rfl
  have hright_C1 : ContDiff ℝ 1 (fun t : ℝ ↦ α (σ * (t - b))) :=
    hαC1.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))
  have hright_unit : ∀ t : ℝ, ‖deriv (fun u : ℝ ↦ α (σ * (u - b))) t‖ = 1 := fun t ↦ by
    have haff : HasDerivAt (fun u : ℝ ↦ σ * (u - b)) σ t := by
      simpa using ((hasDerivAt_id t).sub_const b).const_mul σ
    have hd : HasDerivAt (fun u : ℝ ↦ α (σ * (u - b))) (σ • deriv α (σ * (t - b))) t := by
      simpa [Function.comp_def] using
        (hαC1.differentiable one_ne_zero (σ * (t - b))).hasDerivAt.scomp t haff
    rw [hd.deriv, norm_smul, Real.norm_eq_abs, hαu, mul_one]
    rcases hσ with rfl | rfl <;> simp
  have hΦ'_C1 : ContDiffOn ℝ 1 Φ' (Ioo a (b + δ)) := fun t ht ↦ by
    by_cases hlt : t < b
    · exact ((hΦ.2.1.contDiffAt (Ioo_mem_nhds ht.1 hlt)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (Ioo_mem_nhds ht.1 hlt) fun u hu ↦ hΦ'_eq hu)).contDiffWithinAt
    · have hgt : b - ε < t := by linarith [not_lt.1 hlt]
      exact (hright_C1.contDiffAt.congr_of_eventuallyEq
        (Filter.eventually_of_mem (Ioo_mem_nhds hgt ht.2) fun u hu ↦ hΦ'_right hu)).contDiffWithinAt
  refine ⟨δ, hδ, Φ', ⟨by linarith [hΦ.1], hΦ'_C1, fun t ht ↦ ?_, fun t ht ↦ ?_⟩, hΦ'_eq⟩
  · by_cases hlt : t < b
    · rw [Filter.EventuallyEq.deriv_eq
        (Filter.eventually_of_mem (Ioo_mem_nhds ht.1 hlt) fun u hu ↦ hΦ'_eq hu)]
      exact hΦ.2.2.1 t ⟨ht.1, hlt⟩
    · have hgt : b - ε < t := by linarith [not_lt.1 hlt]
      rw [Filter.EventuallyEq.deriv_eq
        (Filter.eventually_of_mem (Ioo_mem_nhds hgt ht.2) fun u hu ↦ hΦ'_right hu)]
      exact hright_unit t
  · by_cases hlt : t < b
    · rw [hΦ'_eq ⟨ht.1, hlt⟩]; exact hΦ.2.2.2 t ⟨ht.1, hlt⟩
    · have hge : b ≤ t := not_lt.1 hlt
      simp only [Φ', hlt, ↓reduceIte]
      refine hαM ⟨σ * (t - b), ?_, rfl⟩
      rcases hσ with rfl | rfl <;> exact ⟨by linarith [ht.2], by linarith [ht.2]⟩

/-- Every local unit-speed seed through `(x, v)` in the regular locus `M` extends uniquely to a
maximal open-interval unit-speed $C^1$ curve `(D, Φ)` in `M` whose finite endpoints tend to
`K \ M`. -/
theorem exists_maximal_unitSpeed {K M : Set ℂ} {x v : ℂ}
    (hKcomp : IsCompact K) (hMsub : M ⊆ K) (hregM : ∀ z ∈ M, IsC1RegularArcPoint K z)
    (hopenM : ∀ z ∈ M, ∃ r₁ > 0, K ∩ ball z r₁ ⊆ M)
    (hseed : ∃ δ > 0, ∃ α : ℝ → ℂ, UnitSpeedIn M (-δ) δ α ∧ α 0 = x ∧ deriv α 0 = v) :
    ∃ (D : Set ℝ) (Φ : ℝ → ℂ),
      IsOpen D ∧ Convex ℝ D ∧ (0 : ℝ) ∈ D ∧
      ContDiffOn ℝ 1 Φ D ∧ (∀ t ∈ D, ‖deriv Φ t‖ = 1) ∧ (∀ t ∈ D, Φ t ∈ M) ∧
      Φ 0 = x ∧ deriv Φ 0 = v ∧
      (∀ a b β, a < 0 → 0 < b → UnitSpeedIn M a b β → β 0 = x → deriv β 0 = v →
        Ioo a b ⊆ D ∧ EqOn Φ β (Ioo a b)) ∧
      (BddAbove D → ∃ w ∈ K \ M, Tendsto Φ (𝓝[<] sSup D) (𝓝 w)) ∧
      (BddBelow D → ∃ w ∈ K \ M, Tendsto Φ (𝓝[>] sInf D) (𝓝 w)) := by
  classical
  let IsExt : ℝ → ℝ → (ℝ → ℂ) → Prop := fun a b β ↦
    a < 0 ∧ 0 < b ∧ UnitSpeedIn M a b β ∧ β 0 = x ∧ deriv β 0 = v
  let D : Set ℝ := {t : ℝ | ∃ a b β, IsExt a b β ∧ t ∈ Ioo a b}
  have hD_open : IsOpen D := by
    rw [isOpen_iff_forall_mem_open]
    rintro t ⟨a, b, β, hext, ht⟩
    exact ⟨Ioo a b, fun u hu ↦ ⟨a, b, β, hext, hu⟩, isOpen_Ioo, ht⟩
  have h0D : (0 : ℝ) ∈ D := by
    obtain ⟨δ, hδ, α, hα, h0, hd⟩ := hseed
    exact ⟨-δ, δ, α, ⟨neg_lt_zero.2 hδ, hδ, hα, h0, hd⟩, neg_lt_zero.2 hδ, hδ⟩
  have hD_conv : Convex ℝ D := by
    rw [convex_iff_ordConnected]
    refine ⟨fun t₁ ht₁ t₂ ht₂ t ht ↦ ?_⟩
    rcases le_total t 0 with ht0 | ht0
    · obtain ⟨a, b, β, hext, ht₁'⟩ := ht₁
      exact ⟨a, b, β, hext, lt_of_lt_of_le ht₁'.1 ht.1, lt_of_le_of_lt ht0 hext.2.1⟩
    · obtain ⟨a, b, β, hext, ht₂'⟩ := ht₂
      exact ⟨a, b, β, hext, lt_of_lt_of_le hext.1 ht0, lt_of_le_of_lt ht.2 ht₂'.2⟩
  let Φ : ℝ → ℂ := fun t ↦ if h : t ∈ D then h.choose_spec.choose_spec.choose t else x
  have hΦ_eq_ext : ∀ {a b β}, IsExt a b β → Ioo a b ⊆ D ∧ EqOn Φ β (Ioo a b) := by
    intro a b β hext
    refine ⟨fun t ht ↦ ⟨a, b, β, hext, ht⟩, fun t ht ↦ ?_⟩
    have htD : t ∈ D := ⟨a, b, β, hext, ht⟩
    have hΦt : Φ t = htD.choose_spec.choose_spec.choose t := by dsimp only [Φ]; split_ifs; rfl
    rw [hΦt]
    exact (unitSpeed_unique hMsub hregM hopenM htD.choose_spec.choose_spec.choose_spec.1.2.2.1
      hext.2.2.1
      ⟨htD.choose_spec.choose_spec.choose_spec.1.1, htD.choose_spec.choose_spec.choose_spec.1.2.1⟩
      ⟨hext.1, hext.2.1⟩
      (htD.choose_spec.choose_spec.choose_spec.1.2.2.2.1.trans hext.2.2.2.1.symm)
      (htD.choose_spec.choose_spec.choose_spec.1.2.2.2.2.trans hext.2.2.2.2.symm) t
      ⟨max_lt htD.choose_spec.choose_spec.choose_spec.2.1 ht.1,
        lt_min htD.choose_spec.choose_spec.choose_spec.2.2 ht.2⟩).1
  have hΦ_C1 : ContDiffOn ℝ 1 Φ D := fun t htD ↦ by
    obtain ⟨a, b, β, hext, ht⟩ := htD
    exact ((hext.2.2.1.2.1.contDiffAt (Ioo_mem_nhds ht.1 ht.2)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Ioo_mem_nhds ht.1 ht.2) fun u hu ↦
        (hΦ_eq_ext hext).2 hu)).contDiffWithinAt
  have hΦ_unit : ∀ t ∈ D, ‖deriv Φ t‖ = 1 := fun t htD ↦ by
    obtain ⟨a, b, β, hext, ht⟩ := htD
    rw [Filter.EventuallyEq.deriv_eq (Filter.eventually_of_mem (Ioo_mem_nhds ht.1 ht.2)
      fun u hu ↦ (hΦ_eq_ext hext).2 hu)]
    exact hext.2.2.1.2.2.1 t ht
  have hΦ_M : ∀ t ∈ D, Φ t ∈ M := fun t htD ↦ by
    obtain ⟨a, b, β, hext, ht⟩ := htD
    rw [(hΦ_eq_ext hext).2 ht]; exact hext.2.2.1.2.2.2 t ht
  have hΦ0 : Φ 0 = x ∧ deriv Φ 0 = v := by
    obtain ⟨δ, hδ, α, hα, h0, hd⟩ := hseed
    have hext : IsExt (-δ) δ α := ⟨neg_lt_zero.2 hδ, hδ, hα, h0, hd⟩
    refine ⟨((hΦ_eq_ext hext).2 ⟨neg_lt_zero.2 hδ, hδ⟩).trans h0, ?_⟩
    rw [Filter.EventuallyEq.deriv_eq (Filter.eventually_of_mem (Ioo_mem_nhds (neg_lt_zero.2 hδ) hδ)
      fun u hu ↦ (hΦ_eq_ext hext).2 hu), hd]
  have hright : BddAbove D → ∃ w ∈ K \ M, Tendsto Φ (𝓝[<] sSup D) (𝓝 w) := by
    intro hbdd
    have ⟨a₀, b₀, β₀, hext₀, _⟩ := h0D
    set B : ℝ := sSup D
    have hBpos : 0 < B := lt_of_lt_of_le (half_pos hext₀.2.1) (le_csSup hbdd
      ((hΦ_eq_ext hext₀).1 ⟨by linarith [hext₀.1, hext₀.2.1], half_lt_self hext₀.2.1⟩))
    have hIoo_sub : Ioo a₀ B ⊆ D := fun t ht ↦ by
      rcases lt_or_ge t 0 with hlt | hge
      · exact (hΦ_eq_ext hext₀).1 ⟨ht.1, hlt.trans hext₀.2.1⟩
      · obtain ⟨t', ht'D, htt'⟩ := exists_lt_of_lt_csSup ⟨0, h0D⟩ ht.2
        exact hD_conv.ordConnected.out h0D ht'D ⟨hge, htt'.le⟩
    have hΦ_ab : UnitSpeedIn M a₀ B Φ :=
      ⟨hext₀.1.trans hBpos, hΦ_C1.mono hIoo_sub, fun t ht ↦ hΦ_unit t (hIoo_sub ht),
        fun t ht ↦ hΦ_M t (hIoo_sub ht)⟩
    obtain ⟨w, hwK, hwtend, hwext⟩ :=
      local_extension_limit_hits_V hKcomp hMsub hregM hopenM hΦ_ab
    refine ⟨w, ⟨hwK, fun hwM ↦ ?_⟩, hwtend⟩
    obtain ⟨δ, hδ, Φ', hΦ', hΦ'eq⟩ := hwext hwM
    have hext' : IsExt a₀ (B + δ) Φ' :=
      ⟨hext₀.1, by linarith, hΦ', (hΦ'eq ⟨hext₀.1, hBpos⟩).trans hΦ0.1,
        (Filter.EventuallyEq.deriv_eq (Filter.eventually_of_mem
          (Ioo_mem_nhds hext₀.1 hBpos) fun u hu ↦ hΦ'eq hu)).trans hΦ0.2⟩
    have hB1 : B + δ / 2 ∈ D := (hΦ_eq_ext hext').1 ⟨by linarith [hext₀.1], by linarith⟩
    linarith [le_csSup hbdd hB1]
  have hleft : BddBelow D → ∃ w ∈ K \ M, Tendsto Φ (𝓝[>] sInf D) (𝓝 w) := by
    intro hbdd
    have ⟨a₀, b₀, β₀, hext₀, _⟩ := h0D
    set A : ℝ := sInf D
    have hAneg : A < 0 := lt_of_le_of_lt (csInf_le hbdd ((hΦ_eq_ext hext₀).1
      ⟨by linarith [hext₀.1], by linarith [hext₀.1, hext₀.2.1]⟩ : a₀ / 2 ∈ D))
      (by linarith [hext₀.1])
    have hIoo_sub : Ioo A b₀ ⊆ D := fun t ht ↦ by
      rcases le_or_gt t 0 with hle | hgt
      · obtain ⟨t', ht'D, ht't⟩ := exists_lt_of_csInf_lt ⟨0, h0D⟩ ht.1
        exact hD_conv.ordConnected.out ht'D h0D ⟨ht't.le, hle⟩
      · exact (hΦ_eq_ext hext₀).1 ⟨hext₀.1.trans hgt, ht.2⟩
    let Φrev : ℝ → ℂ := fun t ↦ Φ (-t)
    have hrev_maps : ∀ t ∈ Ioo (-b₀) (-A), -t ∈ Ioo A b₀ := fun t ht ↦
      ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have hΦrev : UnitSpeedIn M (-b₀) (-A) Φrev :=
      ⟨by linarith [hAneg, hext₀.2.1],
        (hΦ_C1.mono hIoo_sub).comp contDiff_neg.contDiffOn hrev_maps,
        fun t ht ↦ by
          have hd : HasDerivAt Φrev (-deriv Φ (-t)) t := by
            have hΦd := ((hΦ_C1.contDiffAt (hD_open.mem_nhds (hIoo_sub (hrev_maps t ht))))
              |>.differentiableAt one_ne_zero).hasDerivAt
            simpa [Φrev, Function.comp_def] using hΦd.scomp t (hasDerivAt_neg t)
          rw [hd.deriv, norm_neg]; exact hΦ_unit (-t) (hIoo_sub (hrev_maps t ht)),
        fun t ht ↦ hΦ_M (-t) (hIoo_sub (hrev_maps t ht))⟩
    obtain ⟨w, hwK, hwtend, hwext⟩ :=
      local_extension_limit_hits_V hKcomp hMsub hregM hopenM hΦrev
    have hΦ_tend : Tendsto Φ (𝓝[>] A) (𝓝 w) := by
      have hneg : Tendsto (fun t : ℝ ↦ -t) (𝓝[>] A) (𝓝[<] (-A)) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (continuous_neg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
          (eventually_nhdsWithin_of_forall fun t (ht : A < t) ↦ neg_lt_neg ht)
      simpa [Φrev, Function.comp_def] using hwtend.comp hneg
    refine ⟨w, ⟨hwK, fun hwM ↦ ?_⟩, hΦ_tend⟩
    obtain ⟨δ, hδ, Ψ, hΨ, hΨeq⟩ := hwext hwM
    let Ψrev : ℝ → ℂ := fun t ↦ Ψ (-t)
    have hΨrev_maps : ∀ t ∈ Ioo (A - δ) b₀, -t ∈ Ioo (-b₀) (-A + δ) := fun t ht ↦
      ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have hΨrev : UnitSpeedIn M (A - δ) b₀ Ψrev :=
      ⟨by linarith [hAneg, hext₀.2.1, hδ],
        hΨ.2.1.comp contDiff_neg.contDiffOn hΨrev_maps,
        fun t ht ↦ by
          have hd : HasDerivAt Ψrev (-deriv Ψ (-t)) t := by
            simpa [Ψrev, Function.comp_def] using
              (hΨ.hasDerivAt (hΨrev_maps t ht)).scomp t (hasDerivAt_neg t)
          rw [hd.deriv, norm_neg]; exact hΨ.2.2.1 (-t) (hΨrev_maps t ht),
        fun t ht ↦ hΨ.2.2.2 (-t) (hΨrev_maps t ht)⟩
    have hΨrev_eq : EqOn Ψrev Φ (Ioo A b₀) := fun t ht ↦ by
      have := hΨeq (⟨by linarith [ht.2], by linarith [ht.1]⟩ : -t ∈ Ioo (-b₀) (-A))
      simpa [Ψrev, Φrev] using this
    have hext' : IsExt (A - δ) b₀ Ψrev :=
      ⟨by linarith [hAneg, hδ], hext₀.2.1, hΨrev,
        (hΨrev_eq ⟨hAneg, hext₀.2.1⟩).trans hΦ0.1,
        (Filter.EventuallyEq.deriv_eq (Filter.eventually_of_mem
          (Ioo_mem_nhds hAneg hext₀.2.1) fun u hu ↦ hΨrev_eq hu)).trans hΦ0.2⟩
    have hA1 : A - δ / 2 ∈ D := (hΦ_eq_ext hext').1 ⟨by linarith, by linarith [hAneg, hext₀.2.1]⟩
    linarith [csInf_le hbdd hA1]
  exact ⟨D, Φ, hD_open, hD_conv, h0D, hΦ_C1, hΦ_unit, hΦ_M, hΦ0.1, hΦ0.2,
    fun a b β ha hb hβ h0 hd ↦ hΦ_eq_ext ⟨ha, hb, hβ, h0, hd⟩, hright, hleft⟩

/-- Every interior image point `β t₀` of a unit-speed $C^1$ curve `β` in `M` has an open ball
whose intersection with `K` is contained in `β '' Ioo a b`, and `β t₀` is a $C^1$ regular arc
point of `β '' Ioo a b`. -/
theorem open_in_K_of_unitSpeed_image {K M : Set ℂ} {a b t₀ : ℝ} {β : ℝ → ℂ}
    (hMsub : M ⊆ K) (hregM : ∀ x ∈ M, IsC1RegularArcPoint K x)
    (hopenM : ∀ x ∈ M, ∃ r₁ > 0, K ∩ ball x r₁ ⊆ M)
    (hβ : UnitSpeedIn M a b β) (ht₀ : t₀ ∈ Ioo a b) :
    ∃ r > 0, K ∩ ball (β t₀) r ⊆ β '' Ioo a b ∧ IsC1RegularArcPoint (β '' Ioo a b) (β t₀) := by
  obtain ⟨δ, r₀, hδ, hr₀, α, hαC1, hαu, hαinj, hα0, _, hαloc, η, hη, hηsub, σ, hσ, htr⟩ :=
    unitSpeed_local_match_at hMsub hregM hopenM hβ ht₀
  set η' : ℝ := min (η / 2) (δ / 2)
  have hη' : 0 < η' := lt_min (half_pos hη) (half_pos hδ)
  have hη'_η : η' < η := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hη)
  have hη'_δ : η' < δ := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ)
  have hFcl : IsClosed (α '' (Icc (-δ) (-η') ∪ Icc η' δ)) :=
    ((isCompact_Icc.union isCompact_Icc).image hαC1.continuous).isClosed
  have hnotF : β t₀ ∉ α '' (Icc (-δ) (-η') ∪ Icc η' δ) := by
    rintro ⟨u, hu, hEq⟩
    have hu_in : u ∈ Icc (-δ) δ := by
      rcases hu with h | h <;> exact ⟨by linarith [h.1], by linarith [h.2]⟩
    have hu0 : u = 0 := hαinj hu_in ⟨by linarith, by linarith⟩ (hEq.trans hα0.symm)
    rcases hu with h | h <;> linarith [h.1, h.2]
  obtain ⟨r', hr', hr'ball⟩ := Metric.isOpen_iff.1 (isOpen_ball.sdiff hFcl) (β t₀)
    ⟨mem_ball_self hr₀, hnotF⟩
  have hloc' : K ∩ ball (β t₀) r' ⊆ α '' Ioo (-η') η' := by
    rintro z ⟨hzK, hzb⟩
    obtain ⟨hzr₀, hzF⟩ := hr'ball hzb
    obtain ⟨u, hu, rfl⟩ := hαloc ⟨hzK, hzr₀⟩
    refine ⟨u, ⟨?_, ?_⟩, rfl⟩
    · by_contra hle; exact hzF ⟨u, Or.inl ⟨hu.1.le, not_lt.1 hle⟩, rfl⟩
    · by_contra hle; exact hzF ⟨u, Or.inr ⟨not_lt.1 hle, hu.2.le⟩, rfl⟩
  have himg_sub : α '' Ioo (-η') η' ⊆ β '' Ioo a b := by
    rintro _ ⟨u, hu, rfl⟩
    have ht_in : t₀ + σ * u ∈ Ioo (t₀ - η) (t₀ + η) := by
      rcases hσ with rfl | rfl <;> exact ⟨by linarith [hu.1, hu.2], by linarith [hu.1, hu.2]⟩
    have htr_t := htr (t₀ + σ * u) ht_in
    have hσ2 : σ * (t₀ + σ * u - t₀) = u := by rcases hσ with rfl | rfl <;> ring
    exact ⟨t₀ + σ * u, hηsub ht_in, by rw [htr_t.2.1, hσ2]⟩
  have hβsubK : β '' Ioo a b ⊆ K := by
    rintro _ ⟨t, ht, rfl⟩; exact hMsub (hβ.2.2.2 t ht)
  let γ : ℝ → ℂ := fun s ↦ α (η' * s)
  have hγ_d : ∀ s, deriv γ s = η' • deriv α (η' * s) := fun s ↦ by
    have hmul : HasDerivAt (fun u : ℝ ↦ η' * u) η' s := by
      simpa using (hasDerivAt_id s).const_mul η'
    exact (show HasDerivAt γ (η' • deriv α (η' * s)) s by
      simpa [γ, Function.comp_def] using
        (hαC1.differentiable one_ne_zero (η' * s)).hasDerivAt.scomp s hmul).deriv
  have hne_end : α (-η') ≠ β t₀ ∧ α η' ≠ β t₀ := by
    refine ⟨fun hEq ↦ ?_, fun hEq ↦ ?_⟩
    · linarith [hαinj ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (hEq.trans hα0.symm)]
    · linarith [hαinj ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (hEq.trans hα0.symm)]
  set r : ℝ := min r' (min (dist (α (-η')) (β t₀)) (dist (α η') (β t₀)))
  have hr : 0 < r := lt_min hr' (lt_min (dist_pos.2 hne_end.1) (dist_pos.2 hne_end.2))
  refine ⟨r, hr, (inter_subset_inter_right K (ball_subset_ball (min_le_left _ _))).trans
    (hloc'.trans himg_sub), isC1RegularArcPoint_def.2 ⟨⟨t₀, ht₀, rfl⟩, r, hr, γ,
      (hαC1.comp (contDiff_const.mul contDiff_id)).contDiffOn,
      fun s₁ hs₁ s₂ hs₂ h12 ↦ mul_left_cancel₀ hη'.ne' (hαinj
        ⟨by nlinarith [hs₁.1], by nlinarith [hs₁.2]⟩
        ⟨by nlinarith [hs₂.1], by nlinarith [hs₂.2]⟩ h12),
      fun s _ ↦ by
        rw [hγ_d]; intro h0
        have := congrArg norm h0
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hη', hαu, mul_one, norm_zero] at this
        linarith,
      by simp [γ, hα0],
      fun hb ↦ by
        have h1 : dist (α (-η')) (β t₀) < r := by simpa [γ, mem_ball] using hb
        exact absurd (lt_of_lt_of_le h1 ((min_le_right _ _).trans (min_le_left _ _)))
          (lt_irrefl _),
      fun hb ↦ by
        have h1 : dist (α η') (β t₀) < r := by simpa [γ, mem_ball] using hb
        exact absurd (lt_of_lt_of_le h1 ((min_le_right _ _).trans (min_le_right _ _)))
          (lt_irrefl _),
      fun _ ⟨s, hs, hEq⟩ ↦ himg_sub ⟨η' * s, ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩, hEq⟩,
      fun z ⟨hzβ, hzb⟩ ↦ ?_⟩⟩
  obtain ⟨u, hu, rfl⟩ := hloc' ⟨hβsubK hzβ, ball_subset_ball (min_le_left _ _) hzb⟩
  exact ⟨u / η',
    ⟨(lt_div_iff₀ hη').2 (by linarith [hu.1]), (div_lt_iff₀ hη').2 (by linarith [hu.2])⟩,
    by dsimp [γ]; rw [mul_div_cancel₀ _ hη'.ne']⟩

private theorem exists_global_periodic_of_noninj {K M : Set ℂ} {D : Set ℝ} {Φ : ℝ → ℂ}
    (hMsub : M ⊆ K) (hregM : ∀ z ∈ M, IsC1RegularArcPoint K z)
    (hopenM : ∀ z ∈ M, ∃ r₁ > 0, K ∩ ball z r₁ ⊆ M)
    (hD_open : IsOpen D) (hD_conv : Convex ℝ D) (h0D : (0 : ℝ) ∈ D)
    (hΦ_C1 : ContDiffOn ℝ 1 Φ D) (hΦ_unit : ∀ t ∈ D, ‖deriv Φ t‖ = 1)
    (hΦ_M : ∀ t ∈ D, Φ t ∈ M)
    (hmax : ∀ a b β, a < 0 → 0 < b → UnitSpeedIn M a b β → β 0 = Φ 0 → deriv β 0 = deriv Φ 0 →
      Ioo a b ⊆ D ∧ EqOn Φ β (Ioo a b))
    (hnotinj : ¬ InjOn Φ D) :
    D = univ ∧ ContDiff ℝ 1 Φ ∧ ∃ T > 0, ∀ t, Φ (t + T) = Φ t := by
  obtain ⟨s₁, hs₁, s₂, hs₂, hs12, hΦ12⟩ : ∃ s₁ ∈ D, ∃ s₂ ∈ D, s₁ < s₂ ∧ Φ s₁ = Φ s₂ := by
    by_contra h; push Not at h; refine hnotinj fun s₁ hs₁ s₂ hs₂ heq ↦ ?_
    rcases lt_trichotomy s₁ s₂ with hlt | rfl | hgt
    · exact absurd heq (h s₁ hs₁ s₂ hs₂ hlt)
    · rfl
    · exact absurd heq.symm (h s₂ hs₂ s₁ hs₁ hgt)
  obtain ⟨r₀, hr₀, hb₀⟩ := Metric.isOpen_iff.1 hD_open 0 h0D
  obtain ⟨r₁, hr₁, hb₁⟩ := Metric.isOpen_iff.1 hD_open s₁ hs₁
  obtain ⟨r₂, hr₂, hb₂⟩ := Metric.isOpen_iff.1 hD_open s₂ hs₂
  set A₀ : ℝ := min (s₁ - r₁ / 2) (-r₀ / 2)
  set B₀ : ℝ := max (s₂ + r₂ / 2) (r₀ / 2)
  have hA_in : A₀ ∈ D := by
    rcases le_total (s₁ - r₁ / 2) (-r₀ / 2) with h | h
    · rw [show A₀ = s₁ - r₁ / 2 from min_eq_left h]
      exact hb₁ (by rw [mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩)
    · rw [show A₀ = -r₀ / 2 from min_eq_right h]
      exact hb₀ (by rw [mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩)
  have hB_in : B₀ ∈ D := by
    rcases le_total (s₂ + r₂ / 2) (r₀ / 2) with h | h
    · rw [show B₀ = r₀ / 2 from max_eq_right h]
      exact hb₀ (by rw [mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hr₀)]; linarith)
    · rw [show B₀ = s₂ + r₂ / 2 from max_eq_left h]
      exact hb₂ (by rw [mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩)
  have hAB_sub : Icc A₀ B₀ ⊆ D := fun t ht ↦ hD_conv.ordConnected.out hA_in hB_in ht
  have hA_le1 : A₀ ≤ s₁ - r₁ / 2 := min_le_left _ _
  have hA_le0 : A₀ ≤ -r₀ / 2 := min_le_right _ _
  have hB_ge2 : s₂ + r₂ / 2 ≤ B₀ := le_max_left _ _
  have hB_ge0 : r₀ / 2 ≤ B₀ := le_max_right _ _
  have hΦ_AB : UnitSpeedIn M A₀ B₀ Φ :=
    ⟨by linarith, hΦ_C1.mono (Ioo_subset_Icc_self.trans hAB_sub),
      fun t ht ↦ hΦ_unit t (hAB_sub (Ioo_subset_Icc_self ht)),
      fun t ht ↦ hΦ_M t (hAB_sub (Ioo_subset_Icc_self ht))⟩
  have hs₁_AB : s₁ ∈ Ioo A₀ B₀ := ⟨by linarith, by linarith⟩
  have hs₂_AB : s₂ ∈ Ioo A₀ B₀ := ⟨by linarith, by linarith⟩
  have h0_AB : (0 : ℝ) ∈ Ioo A₀ B₀ := ⟨by linarith, by linarith⟩
  have hd12 : deriv Φ s₁ = deriv Φ s₂ :=
    unitSpeed_no_reverse_self_inter hMsub hregM hopenM hΦ_AB hs₁_AB hs₂_AB hΦ12
  set T : ℝ := s₂ - s₁
  have hTpos : 0 < T := sub_pos.2 hs12
  have hper_local : ∀ t ∈ Ioo (A₀ + T) B₀, Φ (t - T) = Φ t := by
    let Φsh : ℝ → ℂ := fun t ↦ Φ (t - T)
    have hsh_maps : ∀ t ∈ Ioo (A₀ + T) (B₀ + T), t - T ∈ Ioo A₀ B₀ := fun t ht ↦
      ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hsh_d : ∀ t ∈ Ioo (A₀ + T) (B₀ + T), deriv Φsh t = deriv Φ (t - T) := fun t ht ↦ by
      have hsub : HasDerivAt (fun u : ℝ ↦ u - T) 1 t := by simpa using (hasDerivAt_id t).sub_const T
      exact (show HasDerivAt Φsh (deriv Φ (t - T)) t by
        simpa [Φsh, Function.comp_def] using (hΦ_AB.hasDerivAt (hsh_maps t ht)).scomp t hsub).deriv
    have hΦsh : UnitSpeedIn M (A₀ + T) (B₀ + T) Φsh :=
      ⟨by linarith [hΦ_AB.1], hΦ_AB.2.1.comp (contDiffOn_id.sub contDiffOn_const) hsh_maps,
        fun t ht ↦ by rw [hsh_d t ht]; exact hΦ_AB.2.2.1 (t - T) (hsh_maps t ht),
        fun t ht ↦ hΦ_AB.2.2.2 (t - T) (hsh_maps t ht)⟩
    have hs₂_sh : s₂ ∈ Ioo (A₀ + T) (B₀ + T) := ⟨by linarith [hs₁_AB.1], by linarith [hs₁_AB.2]⟩
    have huniq := unitSpeed_unique hMsub hregM hopenM hΦsh hΦ_AB hs₂_sh hs₂_AB
      (by simp [Φsh, T, hΦ12]) (by rw [hsh_d s₂ hs₂_sh, show s₂ - T = s₁ by ring, hd12])
    exact fun t ht ↦
      (huniq t ⟨max_lt ht.1 (by linarith [ht.1]), lt_min (by linarith [ht.2]) ht.2⟩).1
  set ε : ℝ := min (min (r₁ / 4) (r₂ / 4)) (T / 2)
  have hε : 0 < ε := lt_min (lt_min (by positivity) (by positivity)) (half_pos hTpos)
  have hε1 : ε ≤ r₁ / 4 := (min_le_left _ _).trans (min_le_left _ _)
  have hε2 : ε ≤ r₂ / 4 := (min_le_left _ _).trans (min_le_right _ _)
  have hεT : ε ≤ T / 2 := min_le_right _ _
  have hper_near : ∀ t ∈ Ioo (s₂ - ε) (s₂ + ε), Φ (t - T) = Φ t := fun t ht ↦
    hper_local t ⟨by linarith [ht.1], by linarith [ht.2]⟩
  let Ψ : ℝ → ℂ := fun t ↦ Φ (s₁ + (t - s₁ - ⌊(t - s₁) / T⌋ * T))
  have hΨ_per : ∀ t : ℝ, Ψ (t + T) = Ψ t := fun t ↦ by
    dsimp [Ψ]
    rw [show (t + T - s₁) / T = (t - s₁) / T + 1 by field_simp [hTpos.ne']; ring, Int.floor_add_one]
    push_cast; congr 1; ring
  have hΨ_per_int : ∀ (k : ℤ) (t : ℝ), Ψ (t + k * T) = Ψ t := fun k ↦ by
    induction k using Int.induction_on with
    | zero => exact fun _ ↦ by simp
    | succ n ih =>
      exact fun t ↦ by rw [Int.cast_add, Int.cast_one, add_mul, one_mul, ← add_assoc, hΨ_per, ih]
    | pred n ih =>
      exact fun t ↦ (hΨ_per _).symm.trans <|
        (congrArg Ψ (by push_cast; ring : t + ↑(-↑n - 1 : ℤ) * T + T = t + ↑(-↑n : ℤ) * T)).trans
          (ih t)
  have hΨ_on_Ioo : ∀ t ∈ Ioo (s₁ - ε) (s₂ + ε), Ψ t = Φ t := fun t ht ↦ by
    rcases lt_or_ge t s₁ with hlt | hge
    · have hfl : ⌊(t - s₁) / T⌋ = -1 := Int.floor_eq_iff.2 ⟨by
        push_cast; rw [le_div_iff₀ hTpos]; linarith [ht.1, hεT],
        by push_cast; rw [div_lt_iff₀ hTpos]; linarith⟩
      dsimp [Ψ]; rw [hfl, show s₁ + (t - s₁ - ((-1 : ℤ) : ℝ) * T) = t + T by push_cast; ring]
      simpa [add_sub_cancel_right] using (hper_near (t + T) ⟨by linarith [ht.1], by linarith⟩).symm
    · rcases lt_or_ge t s₂ with hlt2 | hge2
      · have hfl : ⌊(t - s₁) / T⌋ = 0 := Int.floor_eq_iff.2 ⟨by
          push_cast; exact div_nonneg (sub_nonneg.2 hge) hTpos.le,
          by push_cast; rw [div_lt_iff₀ hTpos]; linarith⟩
        dsimp [Ψ]; rw [hfl]; simp
      · have hfl : ⌊(t - s₁) / T⌋ = 1 := Int.floor_eq_iff.2 ⟨by
          push_cast; rw [le_div_iff₀ hTpos]; linarith,
          by push_cast; rw [div_lt_iff₀ hTpos]; linarith [ht.2, hεT]⟩
        dsimp [Ψ]; rw [hfl, show s₁ + (t - s₁ - ((1 : ℤ) : ℝ) * T) = t - T by push_cast; ring]
        exact hper_near t ⟨by linarith [hge2], ht.2⟩
  have hΨ_loc : ∀ t : ℝ, ∃ k : ℤ, t - k * T ∈ Ioo (s₁ - ε) (s₂ + ε) ∧
      Ψ =ᶠ[𝓝 t] fun u ↦ Φ (u - k * T) := fun t ↦ by
    let k : ℤ := ⌊(t - s₁) / T⌋
    have h1' : (k : ℝ) * T ≤ t - s₁ := (le_div_iff₀ hTpos).1 (Int.floor_le _)
    have h2' : t - s₁ < ((k : ℝ) + 1) * T := (div_lt_iff₀ hTpos).1 (Int.lt_floor_add_one _)
    have hu_in : t - k * T ∈ Ioo (s₁ - ε) (s₂ + ε) := ⟨by linarith, by linarith⟩
    refine ⟨k, hu_in, ?_⟩
    filter_upwards [(continuous_id.sub continuous_const).continuousAt.preimage_mem_nhds
      (Ioo_mem_nhds hu_in.1 hu_in.2)] with u hu
    rw [← hΨ_per_int (-k) u, Int.cast_neg, neg_mul, ← sub_eq_add_neg]; exact hΨ_on_Ioo _ hu
  have hΨ_C1 : ContDiff ℝ 1 Ψ := contDiff_iff_contDiffAt.2 fun t ↦ by
    obtain ⟨k, hu_in, hev⟩ := hΨ_loc t
    exact ((hΦ_AB.2.1.contDiffAt (Ioo_mem_nhds (by dsimp only [id]; linarith [hu_in.1])
      (by dsimp only [id]; linarith [hu_in.2]))).comp t
      (contDiffAt_id.sub contDiffAt_const)).congr_of_eventuallyEq hev
  have hΨ_unit : ∀ t : ℝ, ‖deriv Ψ t‖ = 1 := fun t ↦ by
    obtain ⟨k, hu_in, hev⟩ := hΨ_loc t
    have hu_AB : t - k * T ∈ Ioo A₀ B₀ := ⟨by linarith [hu_in.1], by linarith [hu_in.2]⟩
    have hsub : HasDerivAt (fun u : ℝ ↦ u - k * T) 1 t := by
      simpa using (hasDerivAt_id t).sub_const ((k : ℝ) * T)
    rw [hev.deriv_eq, (show HasDerivAt (fun u ↦ Φ (u - k * T)) (deriv Φ (t - k * T)) t by
      simpa [Function.comp_def] using (hΦ_AB.hasDerivAt hu_AB).scomp t hsub).deriv]
    exact hΦ_AB.2.2.1 (t - k * T) hu_AB
  have hΨ_M : ∀ t : ℝ, Ψ t ∈ M := fun t ↦ by
    have h1' : (⌊(t - s₁) / T⌋ : ℝ) * T ≤ t - s₁ := (le_div_iff₀ hTpos).1 (Int.floor_le _)
    have h2' : t - s₁ < ((⌊(t - s₁) / T⌋ : ℝ) + 1) * T :=
      (div_lt_iff₀ hTpos).1 (Int.lt_floor_add_one _)
    exact hΦ_AB.2.2.2 _ ⟨by linarith [hs₁_AB.1], by linarith [hs₂_AB.2]⟩
  have hΨ_eq_AB : ∀ t ∈ Ioo A₀ B₀, Ψ t = Φ t ∧ deriv Ψ t = deriv Φ t := by
    have hev : Ψ =ᶠ[𝓝 s₁] Φ :=
      Filter.eventually_of_mem (Ioo_mem_nhds (by linarith) (by linarith)) hΨ_on_Ioo
    simpa using unitSpeed_unique hMsub hregM hopenM
      ⟨hΦ_AB.1, hΨ_C1.contDiffOn, fun t _ ↦ hΨ_unit t, fun t _ ↦ hΨ_M t⟩ hΦ_AB hs₁_AB hs₁_AB
      hev.eq_of_nhds hev.deriv_eq
  have hR : ∀ R > 0, Ioo (-R) R ⊆ D ∧ EqOn Φ Ψ (Ioo (-R) R) := fun R hR ↦
    hmax (-R) R Ψ (neg_lt_zero.2 hR) hR
      ⟨by linarith, hΨ_C1.contDiffOn, fun t _ ↦ hΨ_unit t, fun t _ ↦ hΨ_M t⟩
      (hΨ_eq_AB 0 h0_AB).1 (hΨ_eq_AB 0 h0_AB).2
  have hΦ_eq_Ψ : Φ = Ψ := funext fun t ↦ (hR (|t| + 1) (by positivity)).2
    ⟨by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩
  exact ⟨eq_univ_iff_forall.2 fun t ↦ (hR (|t| + 1) (by positivity)).1
      ⟨by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩,
    hΦ_eq_Ψ ▸ hΨ_C1, T, hTpos, hΦ_eq_Ψ ▸ hΨ_per⟩

/-- If a maximal unit-speed $C^1$ curve `(D, Φ)` in `M` fails to be injective on `D`, then
`D = univ` and `Φ` is globally periodic with minimal period `P > 0`, tracing an open-in-`K`
$C^1$ Jordan curve `Φ '' Icc 0 P`. -/
theorem periodic_jordanCurve_of_noninj {K M : Set ℂ} {D : Set ℝ} {Φ : ℝ → ℂ}
    (hMsub : M ⊆ K) (hregM : ∀ z ∈ M, IsC1RegularArcPoint K z)
    (hopenM : ∀ z ∈ M, ∃ r₁ > 0, K ∩ ball z r₁ ⊆ M)
    (hD_open : IsOpen D) (hD_conv : Convex ℝ D) (h0D : (0 : ℝ) ∈ D)
    (hΦ_C1 : ContDiffOn ℝ 1 Φ D) (hΦ_unit : ∀ t ∈ D, ‖deriv Φ t‖ = 1)
    (hΦ_M : ∀ t ∈ D, Φ t ∈ M)
    (hmax : ∀ a b β, a < 0 → 0 < b → UnitSpeedIn M a b β → β 0 = Φ 0 → deriv β 0 = deriv Φ 0 →
      Ioo a b ⊆ D ∧ EqOn Φ β (Ioo a b))
    (hnotinj : ¬ InjOn Φ D) :
    D = univ ∧ ∃ P > 0, (∀ t, Φ (t + P) = Φ t) ∧ InjOn Φ (Ico 0 P) ∧
      Φ '' Icc 0 P = Φ '' univ ∧
      TauCeti.IsJordanCurve (Φ '' Icc 0 P) ∧
      (∀ z ∈ Φ '' Icc 0 P, IsC1RegularArcPoint (Φ '' Icc 0 P) z) ∧
      (∀ z ∈ Φ '' Icc 0 P, ∃ r > 0, K ∩ ball z r ⊆ Φ '' Icc 0 P) := by
  obtain ⟨hDu, hΦ_C1g, T, hTpos, hΦ_perT⟩ := exists_global_periodic_of_noninj hMsub hregM hopenM
    hD_open hD_conv h0D hΦ_C1 hΦ_unit hΦ_M hmax hnotinj
  have hΦ_glob : ∀ a b, a < b → UnitSpeedIn M a b Φ := fun a b hab ↦
    ⟨hab, hΦ_C1.mono (hDu ▸ subset_univ _),
      fun t _ ↦ hΦ_unit t (hDu ▸ mem_univ t), fun t _ ↦ hΦ_M t (hDu ▸ mem_univ t)⟩
  obtain ⟨_, _, _, _, α₀, _, _, hα₀inj, _, _, _, η₀, hη₀, _, σ₀, hσ₀, htr₀⟩ :=
    unitSpeed_local_match_at hMsub hregM hopenM (hΦ_glob (-1) 1 (by norm_num))
      (show (0 : ℝ) ∈ Ioo (-1) 1 by norm_num)
  let Per : Set ℝ := {p : ℝ | 0 < p ∧ Φ p = Φ 0}
  have hPer_ge : ∀ p ∈ Per, η₀ ≤ p := fun p ⟨hp, hp0⟩ ↦ by
    by_contra hlt; push Not at hlt
    have hp_in : p ∈ Ioo (0 - η₀) (0 + η₀) := ⟨by linarith, by linarith⟩
    have h0_in : (0 : ℝ) ∈ Ioo (0 - η₀) (0 + η₀) := ⟨by linarith, by linarith⟩
    have heq := hα₀inj (Ioo_subset_Icc_self (htr₀ p hp_in).1)
      (Ioo_subset_Icc_self (htr₀ 0 h0_in).1)
      ((htr₀ p hp_in).2.1.symm.trans (hp0.trans (htr₀ 0 h0_in).2.1))
    rcases hσ₀ with rfl | rfl <;> linarith
  have hPer_ne : Per.Nonempty := ⟨T, hTpos, by simpa using hΦ_perT 0⟩
  have hPer_closed : IsClosed Per := by
    have heq : Per = Ici η₀ ∩ Φ ⁻¹' {Φ 0} := by
      ext p; simp only [Per, mem_inter_iff, mem_Ici, mem_preimage, mem_singleton_iff]
      exact ⟨fun h ↦ ⟨hPer_ge p h, h.2⟩, fun ⟨hle, h0⟩ ↦ ⟨lt_of_lt_of_le hη₀ hle, h0⟩⟩
    rw [heq]; exact isClosed_Ici.inter (isClosed_singleton.preimage hΦ_C1g.continuous)
  set P : ℝ := sInf Per
  have hP_mem : P ∈ Per := hPer_closed.csInf_mem hPer_ne ⟨η₀, fun p hp ↦ hPer_ge p hp⟩
  have hPpos : 0 < P := hP_mem.1
  have hΦ_perP : ∀ t : ℝ, Φ (t + P) = Φ t := by
    have hd0P : deriv Φ 0 = deriv Φ P := unitSpeed_no_reverse_self_inter hMsub hregM hopenM
      (hΦ_glob (-1) (P + 1) (by linarith)) ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
      hP_mem.2.symm
    intro t
    set R : ℝ := |t| + P + 1
    have hRpos : 0 < R := by linarith [abs_nonneg t, hPpos]
    let ΦP : ℝ → ℂ := fun u ↦ Φ (u + P)
    have hΦP_d : ∀ u, deriv ΦP u = deriv Φ (u + P) := fun u ↦ by
      have hadd : HasDerivAt (fun s : ℝ ↦ s + P) 1 u := by simpa using (hasDerivAt_id u).add_const P
      exact (show HasDerivAt ΦP (deriv Φ (u + P)) u by
        simpa [ΦP, Function.comp_def] using
          (hΦ_C1g.differentiable one_ne_zero (u + P)).hasDerivAt.scomp u hadd).deriv
    have hΦP : UnitSpeedIn M (-R) R ΦP :=
      ⟨by linarith, (hΦ_C1g.comp (contDiff_id.add contDiff_const)).contDiffOn,
        fun u _ ↦ by rw [hΦP_d]; exact hΦ_unit (u + P) (hDu ▸ mem_univ _),
        fun u _ ↦ hΦ_M (u + P) (hDu ▸ mem_univ _)⟩
    exact (unitSpeed_unique hMsub hregM hopenM hΦP (hΦ_glob (-R) R (by linarith))
      (show (0 : ℝ) ∈ Ioo (-R) R from ⟨by linarith, hRpos⟩)
      (show (0 : ℝ) ∈ Ioo (-R) R from ⟨by linarith, hRpos⟩)
      (by simp [ΦP, hP_mem.2]) (by rw [hΦP_d, zero_add, hd0P]) t
      ⟨max_lt (by linarith [neg_abs_le t, hPpos]) (by linarith [neg_abs_le t, hPpos]),
        lt_min (by linarith [le_abs_self t, hPpos]) (by linarith [le_abs_self t, hPpos])⟩).1
  have hΦ_perP_int : ∀ (k : ℤ) (t : ℝ), Φ (t + k * P) = Φ t := fun k ↦ by
    induction k using Int.induction_on with
    | zero => intro t; simp
    | succ n ih =>
      intro t; rw [Int.cast_add, Int.cast_one, add_mul, one_mul, ← add_assoc, hΦ_perP, ih]
    | pred n ih =>
      intro t
      calc Φ (t + ↑(-↑n - 1 : ℤ) * P)
          = Φ (t + ↑(-↑n - 1 : ℤ) * P + P) := (hΦ_perP _).symm
        _ = Φ (t + ↑(-↑n : ℤ) * P) := by congr 1; push_cast; ring
        _ = Φ t := ih t
  have hΦ_inj : InjOn Φ (Ico 0 P) := by
    have hlt_ne : ∀ x ∈ Ico 0 P, ∀ y ∈ Ico 0 P, x < y → Φ x ≠ Φ y := fun x hx y hy hxy hEq ↦ by
      have hdxy : deriv Φ x = deriv Φ y := unitSpeed_no_reverse_self_inter hMsub hregM hopenM
        (hΦ_glob (-1) (P + 1) (by linarith)) ⟨by linarith [hx.1], by linarith [hx.2]⟩
        ⟨by linarith [hy.1], by linarith [hy.2]⟩ hEq
      let Φsh : ℝ → ℂ := fun u ↦ Φ (u + (y - x))
      have hsh_d : ∀ u, deriv Φsh u = deriv Φ (u + (y - x)) := fun u ↦ by
        have hadd : HasDerivAt (fun s : ℝ ↦ s + (y - x)) 1 u := by
          simpa using (hasDerivAt_id u).add_const (y - x)
        exact (show HasDerivAt Φsh (deriv Φ (u + (y - x))) u by
          simpa [Φsh, Function.comp_def] using
            (hΦ_C1g.differentiable one_ne_zero _).hasDerivAt.scomp u hadd).deriv
      have hΦsh : UnitSpeedIn M (-1) (P + 1) Φsh :=
        ⟨by linarith, (hΦ_C1g.comp (contDiff_id.add contDiff_const)).contDiffOn,
          fun u _ ↦ by rw [hsh_d]; exact hΦ_unit _ (hDu ▸ mem_univ _),
          fun u _ ↦ hΦ_M _ (hDu ▸ mem_univ _)⟩
      have hx_in : x ∈ Ioo (-1) (P + 1) := ⟨by linarith [hx.1], by linarith [hx.2]⟩
      have h0eq : Φ (y - x) = Φ 0 := by
        simpa [Φsh] using (unitSpeed_unique hMsub hregM hopenM hΦsh
          (hΦ_glob (-1) (P + 1) (by linarith)) hx_in hx_in
          (by dsimp [Φsh]; rw [show x + (y - x) = y by ring]; exact hEq.symm)
          (by rw [hsh_d, show x + (y - x) = y by ring]; exact hdxy.symm) 0
          ⟨max_lt (by linarith) (by linarith), lt_min (by linarith) (by linarith)⟩).1
      have hmem : y - x ∈ Per := ⟨sub_pos.2 hxy, h0eq⟩
      linarith [csInf_le ⟨η₀, fun p hp ↦ hPer_ge p hp⟩ hmem, hx.1, hy.2]
    intro x hx y hy hEq
    rcases lt_trichotomy x y with hlt | rfl | hgt
    · exact absurd hEq (hlt_ne x hx y hy hlt)
    · rfl
    · exact absurd hEq.symm (hlt_ne y hy x hx hgt)
  have himg_eq : Φ '' Icc 0 P = Φ '' univ := by
    refine Subset.antisymm (image_mono (subset_univ _)) ?_
    rintro _ ⟨t, -, rfl⟩
    let k : ℤ := ⌊t / P⌋
    have h1 : (k : ℝ) * P ≤ t := (le_div_iff₀ hPpos).1 (Int.floor_le _)
    have h2 : t < ((k : ℝ) + 1) * P := (div_lt_iff₀ hPpos).1 (Int.lt_floor_add_one _)
    refine ⟨t - k * P, ⟨by linarith, by linarith⟩, ?_⟩
    simpa [sub_eq_add_neg, neg_mul] using hΦ_perP_int (-k) t
  have hJC : TauCeti.IsJordanCurve (Φ '' Icc 0 P) :=
    TauCeti.isJordanCurve_image_Icc hPpos hΦ_C1g.continuous.continuousOn
      (by simpa using hP_mem.2.symm) hΦ_inj
  have hpt_prop : ∀ z ∈ Φ '' Icc 0 P, IsC1RegularArcPoint (Φ '' Icc 0 P) z ∧
      ∃ r > 0, K ∩ ball z r ⊆ Φ '' Icc 0 P := fun z hz ↦ by
    obtain ⟨t₀, _, rfl⟩ := hz
    obtain ⟨r, hr, hloc, hreg_loc⟩ := open_in_K_of_unitSpeed_image hMsub hregM hopenM
      (hΦ_glob (t₀ - 1) (t₀ + 1) (by linarith))
      (show t₀ ∈ Ioo (t₀ - 1) (t₀ + 1) from ⟨by linarith, by linarith⟩)
    have hsub_img : Φ '' Ioo (t₀ - 1) (t₀ + 1) ⊆ Φ '' Icc 0 P :=
      himg_eq ▸ image_mono (subset_univ _)
    refine ⟨?_, r, hr, hloc.trans hsub_img⟩
    obtain ⟨_, r₁, hr₁, γ, hC1, hinj, hderiv, h0, hm1, h1, hsub, hloc₁⟩ :=
      isC1RegularArcPoint_def.1 hreg_loc
    refine isC1RegularArcPoint_def.2 ⟨hsub_img ⟨t₀, ⟨by linarith, by linarith⟩, rfl⟩,
      min r r₁, lt_min hr hr₁, γ, hC1, hinj, hderiv, h0,
      fun hb ↦ hm1 (ball_subset_ball (min_le_right _ _) hb),
      fun hb ↦ h1 (ball_subset_ball (min_le_right _ _) hb), hsub.trans hsub_img,
      fun w ⟨hwP, hwb⟩ ↦ ?_⟩
    have hwK : w ∈ K := by obtain ⟨s, _, rfl⟩ := hwP; exact hMsub (hΦ_M s (hDu ▸ mem_univ s))
    exact hloc₁ ⟨hloc ⟨hwK, ball_subset_ball (min_le_left _ _) hwb⟩,
      ball_subset_ball (min_le_right _ _) hwb⟩
  exact ⟨hDu, P, hPpos, hΦ_perP, hΦ_inj, himg_eq, hJC,
    fun z hz ↦ (hpt_prop z hz).1, fun z hz ↦ (hpt_prop z hz).2⟩

/-! ### Global finite arc-length bound on a compact $C^1$ trichotomy set -/

/-- Every compact planar set `K` satisfying the pointwise $C^1$ trichotomy admits a finite upper
bound `Ltot ≥ 0` on the parameter length of every injective unit-speed $C^1$ curve in the regular
locus `M = K \ {x ∈ K | ¬ IsC1RegularArcPoint K x}`. -/
theorem exists_unitSpeed_compact_length_bound {K M : Set ℂ} (hKcomp : IsCompact K)
    (htri : ∀ x ∈ K, IsC1RegularArcPoint K x ∨ IsC1LooseEnd K x ∨ IsC1TripleJunction K x)
    (hM_eq : M = K \ {x ∈ K | ¬ IsC1RegularArcPoint K x}) :
    ∃ Ltot : ℝ, ∀ {D : Set ℝ} {Φ : ℝ → ℂ}, IsOpen D → Convex ℝ D → (0 : ℝ) ∈ D →
      ContDiffOn ℝ 1 Φ D → (∀ t ∈ D, ‖deriv Φ t‖ = 1) → (∀ t ∈ D, Φ t ∈ M) →
      InjOn Φ D → ∀ t ∈ D, |t| ≤ Ltot := by
  classical
  subst hM_eq
  let Vset : Set ℂ := {x ∈ K | ¬ IsC1RegularArcPoint K x}
  let M : Set ℂ := K \ Vset
  have hMsub : M ⊆ K := sdiff_subset
  have hregM : ∀ x ∈ M, IsC1RegularArcPoint K x := fun x ⟨hxK, hxV⟩ ↦
    by_contra fun hnr ↦ hxV ⟨hxK, hnr⟩
  have hopenM : ∀ x ∈ M, ∃ r₁ > 0, K ∩ ball x r₁ ⊆ M := fun x hxM ↦ by
    obtain ⟨r₁, hr₁, hball⟩ := (hregM x hxM).exists_ball_isC1RegularArcPoint
    exact ⟨r₁, hr₁, fun z hz ↦ ⟨hz.1, fun hzV ↦ hzV.2 (hball z hz)⟩⟩
  have hVpunc : ∀ v ∈ Vset, ∃ r₁ > 0, (K ∩ ball v r₁) \ {v} ⊆ M := fun v ⟨hvK, hvnr⟩ ↦ by
    rcases (htri v hvK).resolve_left hvnr with hloose | htrip
    · obtain ⟨r₁, hr₁, hball⟩ := hloose.exists_punctured_ball_isC1RegularArcPoint
      exact ⟨r₁, hr₁, fun z hz ↦ ⟨hz.1.1, fun hzV ↦ hzV.2 (hball z hz)⟩⟩
    · obtain ⟨r₁, hr₁, hball⟩ := htrip.exists_punctured_ball_isC1RegularArcPoint
      exact ⟨r₁, hr₁, fun z hz ↦ ⟨hz.1.1, fun hzV ↦ hzV.2 (hball z hz)⟩⟩
  have hloc_cov : ∀ x ∈ K, ∃ r > 0, ∃ (α : Fin 3 → ℝ → ℂ) (L : Fin 3 → ℝ),
      (∀ i, 0 < L i) ∧ (∀ i, ContDiff ℝ 1 (α i)) ∧ (∀ i u, ‖deriv (α i) u‖ = 1) ∧
      (∀ i, InjOn (α i) (Icc 0 (L i))) ∧
      ∀ z ∈ M ∩ ball x r, ∃ i : Fin 3, ∃ ρ > 0, K ∩ ball z ρ ⊆ α i '' Ioo 0 (L i) := by
    intro x hxK
    by_cases hxM : x ∈ M
    · obtain ⟨δ, r, hδ, hr, α, hαC1, hαu, hαinj, _, _, hαloc⟩ :=
        exists_unitSpeed_chart_of_regular (hregM x hxM) (hopenM x hxM)
      let α' : ℝ → ℂ := fun u ↦ α (u - δ)
      have hα'C1 : ContDiff ℝ 1 α' := hαC1.comp (contDiff_id.sub contDiff_const)
      have hα'u : ∀ u, ‖deriv α' u‖ = 1 := fun u ↦ by
        have hsub : HasDerivAt (fun s : ℝ ↦ s - δ) 1 u := by
          simpa using (hasDerivAt_id u).sub_const δ
        rw [(show HasDerivAt α' (deriv α (u - δ)) u by
          simpa [α', Function.comp_def] using
            (hαC1.differentiable one_ne_zero (u - δ)).hasDerivAt.scomp u hsub).deriv]
        exact hαu (u - δ)
      have hα'inj : InjOn α' (Icc 0 (2 * δ)) := fun u₁ hu₁ u₂ hu₂ h12 ↦ by
        linarith [hαinj ⟨by linarith [hu₁.1], by linarith [hu₁.2]⟩
          ⟨by linarith [hu₂.1], by linarith [hu₂.2]⟩ h12]
      refine ⟨r, hr, fun _ ↦ α', fun _ ↦ 2 * δ, fun _ ↦ by positivity, fun _ ↦ hα'C1,
        fun _ ↦ hα'u, fun _ ↦ hα'inj, fun z ⟨_, hzb⟩ ↦ ?_⟩
      obtain ⟨ρ, hρ, hρsub⟩ := Metric.isOpen_iff.1 isOpen_ball z hzb
      refine ⟨0, ρ, hρ, fun w ⟨hwK, hwb⟩ ↦ ?_⟩
      obtain ⟨u, hu, rfl⟩ := hαloc ⟨hwK, hρsub hwb⟩
      exact ⟨u + δ, ⟨by linarith [hu.1], by linarith [hu.2]⟩, by simp [α']⟩
    · have hxV : x ∈ Vset := ⟨hxK, fun hreg ↦ hxM ⟨hxK, fun hxV' ↦ hxV'.2 hreg⟩⟩
      rcases (htri x hxK).resolve_left hxV.2 with hloose | htrip
      · obtain ⟨r, hr, h, hloc⟩ := exists_localHalfArc_of_looseEnd hloose (hVpunc x hxV)
        refine ⟨r, hr, fun _ ↦ h.η, fun _ ↦ h.L, fun _ ↦ h.hL, fun _ ↦ h.hC1, fun _ ↦ h.hunit,
          fun _ ↦ h.hinj, fun z ⟨hzM, hzb⟩ ↦ ?_⟩
        have hzx : z ≠ x := fun hEq ↦ hzM.2 (hEq ▸ hxV)
        obtain ⟨ρ, hρ, hρsub⟩ := Metric.isOpen_iff.1 (isOpen_ball.sdiff isClosed_singleton) z
          ⟨hzb, hzx⟩
        refine ⟨0, ρ, hρ, fun w ⟨hwK, hwb⟩ ↦ ?_⟩
        obtain ⟨hwx, hwxne⟩ := hρsub hwb
        obtain ⟨u, hu, rfl⟩ := hloc ⟨hwK, hwx⟩
        exact ⟨u, ⟨lt_of_le_of_ne hu.1 fun h0 ↦ hwxne (by rw [← h0, h.h0]; rfl), hu.2⟩, rfl⟩
      · obtain ⟨r, hr, h, hdisj, hloc⟩ := exists_localHalfArc_of_tripleJunction htrip (hVpunc x hxV)
        refine ⟨r, hr, fun i ↦ (h i).η, fun i ↦ (h i).L, fun i ↦ (h i).hL, fun i ↦ (h i).hC1,
          fun i ↦ (h i).hunit, fun i ↦ (h i).hinj, fun z ⟨hzM, hzb⟩ ↦ ?_⟩
        have hzx : z ≠ x := fun hEq ↦ hzM.2 (hEq ▸ hxV)
        obtain ⟨_, ⟨i, rfl⟩, u, hu, rfl⟩ := hloc ⟨hzM.1, hzb⟩
        have hupos : 0 < u := lt_of_le_of_ne hu.1 fun h0 ↦ hzx (by rw [← h0, (h i).h0])
        let Bad : Set ℂ := {x} ∪ ⋃ j : Fin 3, if j = i then ∅ else (h j).η '' Icc 0 (h j).L
        have hBad_cl : IsClosed Bad := isClosed_singleton.union <| isClosed_iUnion_of_finite
          fun j ↦ by
            split_ifs
            · exact isClosed_empty
            · exact (isCompact_Icc.image_of_continuousOn (h j).hC1.continuous.continuousOn).isClosed
        have hnotBad : (h i).η u ∉ Bad := by
          rintro (hEq | ⟨_, ⟨j, rfl⟩, hj⟩)
          · exact hzx hEq
          · dsimp only at hj
            split_ifs at hj with hji
            · exact hj
            · obtain ⟨s, hs, hsEq⟩ := hj
              rcases eq_or_lt_of_le hs.1 with rfl | hspos
              · exact hzx (hsEq.symm.trans (h j).h0)
              · exact disjoint_left.1 (hdisj j i hji) ⟨s, ⟨hspos, hs.2⟩, rfl⟩
                  ⟨u, ⟨hupos, hu.2.le⟩, hsEq.symm⟩
        obtain ⟨ρ, hρ, hρsub⟩ := Metric.isOpen_iff.1 (isOpen_ball.sdiff hBad_cl) ((h i).η u)
          ⟨hzb, hnotBad⟩
        refine ⟨i, ρ, hρ, fun w ⟨hwK, hwb⟩ ↦ ?_⟩
        obtain ⟨hwr, hwNB⟩ := hρsub hwb
        obtain ⟨_, ⟨j, rfl⟩, s, hs, rfl⟩ := hloc ⟨hwK, hwr⟩
        have hji : j = i := by
          by_contra hne
          exact hwNB (Or.inr (mem_iUnion.2 ⟨j, by
            simp only [hne, ↓reduceIte]; exact ⟨s, Ico_subset_Icc_self hs, rfl⟩⟩))
        subst hji
        exact ⟨s, ⟨lt_of_le_of_ne hs.1 fun h0 ↦ hwNB (Or.inl (by rw [← h0, (h j).h0]; rfl)), hs.2⟩,
          rfl⟩
  choose rcov hrcov αcov Lcov hLcov hαC1cov hαucov hαinjcov hcov_loc using
    fun x : K ↦ hloc_cov x.1 x.2
  obtain ⟨S, hScov⟩ := hKcomp.elim_finite_subcover (fun x : K ↦ ball x.1 (rcov x))
    (fun _ ↦ isOpen_ball) fun x hx ↦ mem_iUnion.2 ⟨⟨x, hx⟩, mem_ball_self (hrcov ⟨x, hx⟩)⟩
  let eCov : Fin (Fintype.card (S × Fin 3)) ≃ S × Fin 3 := (Fintype.equivFin (S × Fin 3)).symm
  let Ltot : ℝ := ∑ j : Fin (Fintype.card (S × Fin 3)), Lcov (eCov j).1.1 (eCov j).2
  refine ⟨Ltot, fun {D Φ} hDo hDc h0D hC1 hU hM hinj t htD ↦ ?_⟩
  rcases eq_or_ne t 0 with rfl | ht0
  · rw [abs_zero]; exact Finset.sum_nonneg fun j _ ↦ (hLcov _ _).le
  · have hminD : min 0 t ∈ D := by
      rcases le_total 0 t with h | h
      · rwa [min_eq_left h]
      · rwa [min_eq_right h]
    have hmaxD : max 0 t ∈ D := by
      rcases le_total 0 t with h | h
      · rwa [max_eq_right h]
      · rwa [max_eq_left h]
    obtain ⟨δ₁, hδ₁, hb₁⟩ := Metric.isOpen_iff.1 hDo (min 0 t) hminD
    obtain ⟨δ₂, hδ₂, hb₂⟩ := Metric.isOpen_iff.1 hDo (max 0 t) hmaxD
    have hsubD : Ioo (min 0 t - δ₁ / 2) (max 0 t + δ₂ / 2) ⊆ D := fun u hu ↦
      hDc.ordConnected.out
        (hb₁ (by
          rw [mem_ball, Real.dist_eq, show min 0 t - δ₁ / 2 - min 0 t = -(δ₁ / 2) by ring, abs_neg,
            abs_of_pos (half_pos hδ₁)]; linarith))
        (hb₂ (by
          rw [mem_ball, Real.dist_eq, show max 0 t + δ₂ / 2 - max 0 t = δ₂ / 2 by ring,
            abs_of_pos (half_pos hδ₂)]; linarith))
        ⟨hu.1.le, hu.2.le⟩
    have hΦ_us : UnitSpeedIn M (min 0 t - δ₁ / 2) (max 0 t + δ₂ / 2) Φ :=
      ⟨by linarith [min_le_max (a := (0 : ℝ)) (b := t)], hC1.mono hsubD,
        fun u hu ↦ hU u (hsubD hu), fun u hu ↦ hM u (hsubD hu)⟩
    have hcd : min 0 t < max 0 t := by
      rcases lt_or_gt_of_ne ht0 with h | h
      · rw [min_eq_right h.le, max_eq_left h.le]; exact h
      · rw [min_eq_left h.le, max_eq_right h.le]; exact h
    have hIcc_sub : Icc (min 0 t) (max 0 t) ⊆ Ioo (min 0 t - δ₁ / 2) (max 0 t + δ₂ / 2) :=
      fun u hu ↦ ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have hle : max 0 t - min 0 t ≤ Ltot :=
      unitSpeed_length_bound hMsub (fun j ↦ hLcov _ _) (fun j ↦ hαC1cov _ _) (fun j ↦ hαucov _ _)
        (fun j ↦ hαinjcov _ _) (fun z hzM ↦ by
          obtain ⟨_, ⟨x, rfl⟩, ⟨_, ⟨hxS, rfl⟩, hzb⟩⟩ := hScov (hMsub hzM)
          obtain ⟨i, ρ, hρ, hball⟩ := hcov_loc x z ⟨hzM, hzb⟩
          exact ⟨eCov.symm (⟨x, hxS⟩, i), ρ, hρ, by simpa using hball⟩)
        hΦ_us hcd hIcc_sub (hinj.mono (hIcc_sub.trans hsubD))
    rcases lt_or_gt_of_ne ht0 with h | h
    · rw [min_eq_right h.le, max_eq_left h.le, zero_sub] at hle
      rwa [abs_of_neg h]
    · rw [min_eq_left h.le, max_eq_right h.le, sub_zero] at hle
      rwa [abs_of_pos h]

end MeasureTheory
