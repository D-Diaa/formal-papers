/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauCeti.Geometry.Manifold.Morse.CriticalPoints
import PaperLib.KnotTheory.FloerHomology.MorseTube
import TauCeti.Geometry.Manifold.MFDeriv.ModelChart
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Morse Critical-Point Cancellation on Compact Connected Surfaces

Given a Morse function `f` on a compact connected smooth 2-manifold `S`, we cancel pairs of
index-`0` and index-`1` critical points inside the cancellation tube produced by
`TauCeti.exists_cancellation_tube`, without introducing new critical points or altering the
index-`2` critical count. Iterating on `f` and then on `-f` produces a Morse function on `S`
having exactly one index-`0` critical point and exactly one index-`2` critical point.

## Main result

* `TauCeti.exists_isMorse_criticalCount_zero_two_eq_one`: every compact connected smooth
  2-manifold carrying a Morse function admits a Morse function `g` with
  `criticalCount (𝓡 2) g 0 = 1` and `criticalCount (𝓡 2) g 2 = 1`.
-/

noncomputable section

open Set Metric Filter Topology Function MeasureTheory
open scoped ContDiff Manifold

namespace TauCeti

/-! ### Section 1: Smooth 1D plateau bump and cutoff functions -/

/-- Smooth bump on `ℝ` equal to `1` on `[c, d]` and `0` outside `(a, b)`. -/
private def intervalBump (a c d b x : ℝ) : ℝ :=
  Real.smoothTransition ((x - a) / (c - a)) * (1 - Real.smoothTransition ((x - d) / (b - d)))

private lemma contDiff_intervalBump (a c d b : ℝ) : ContDiff ℝ ∞ (intervalBump a c d b) :=
  (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)).mul
    (contDiff_const.sub (Real.smoothTransition.contDiff.comp
      ((contDiff_id.sub contDiff_const).div_const _)))

private lemma intervalBump_mem_Icc (a c d b x : ℝ) : intervalBump a c d b x ∈ Icc 0 1 := by
  have h10 := Real.smoothTransition.nonneg ((x - a) / (c - a))
  have h11 := Real.smoothTransition.le_one ((x - a) / (c - a))
  have h20 := Real.smoothTransition.nonneg ((x - d) / (b - d))
  have h21 := Real.smoothTransition.le_one ((x - d) / (b - d))
  refine ⟨mul_nonneg h10 (by linarith), ?_⟩
  dsimp only [intervalBump]
  nlinarith only [h10, h11, h20, h21]

private lemma intervalBump_eq_one {a c d b x : ℝ} (hac : a < c) (hdb : d < b) (hx : x ∈ Icc c d) :
    intervalBump a c d b x = 1 := by
  have h1 : 1 ≤ (x - a) / (c - a) := (one_le_div (by linarith)).2 (by linarith [hx.1])
  have h2 : (x - d) / (b - d) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith [hx.2]) (by linarith)
  simp [intervalBump, Real.smoothTransition.one_of_one_le h1,
    Real.smoothTransition.zero_of_nonpos h2]

private lemma intervalBump_eq_zero {a c d b x : ℝ} (hac : a < c) (hdb : d < b)
    (hx : x ≤ a ∨ b ≤ x) : intervalBump a c d b x = 0 := by
  rcases hx with hle | hge
  · have h1 : (x - a) / (c - a) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
    simp [intervalBump, Real.smoothTransition.zero_of_nonpos h1]
  · have h2 : 1 ≤ (x - d) / (b - d) := (one_le_div (by linarith)).2 (by linarith)
    simp [intervalBump, Real.smoothTransition.one_of_one_le h2]

/-- Even smooth cutoff on `ℝ` equal to `1` on `[-r / 4, r / 4]` and `0` for `|y| ≥ 3 r / 4`,
with `χ' y ≤ 0` for `y ≥ 0` and `χ' y ≥ 0` for `y ≤ 0`. -/
private def yCutoff (r y : ℝ) : ℝ :=
  1 - Real.smoothTransition (4 * y ^ 2 / r ^ 2 - 1 / 4)

private lemma contDiff_yCutoff (r : ℝ) : ContDiff ℝ ∞ (yCutoff r) :=
  contDiff_const.sub (Real.smoothTransition.contDiff.comp
    (((contDiff_const.mul (contDiff_id.pow 2)).div_const _).sub contDiff_const))

private lemma yCutoff_zero (r : ℝ) : yCutoff r 0 = 1 := by
  have h : 4 * (0 : ℝ) ^ 2 / r ^ 2 - 1 / 4 ≤ 0 := by norm_num
  dsimp only [yCutoff]
  rw [Real.smoothTransition.zero_of_nonpos h]
  ring

private lemma yCutoff_eq_zero {r y : ℝ} (hr : 0 < r) (hy : 3 * r / 4 ≤ |y|) :
    yCutoff r y = 0 := by
  have hsq : 9 * r ^ 2 / 16 ≤ y ^ 2 := by
    have := sq_abs y; nlinarith only [this, hy, hr]
  have hge : 1 ≤ 4 * y ^ 2 / r ^ 2 - 1 / 4 := by
    rw [le_sub_iff_add_le, le_div_iff₀ (sq_pos_of_pos hr)]; nlinarith only [hsq, hr]
  dsimp only [yCutoff]
  rw [Real.smoothTransition.one_of_one_le hge]
  ring

private lemma deriv_yCutoff_signs {r y : ℝ} (hr : 0 < r) :
    (0 < y → deriv (yCutoff r) y ≤ 0) ∧ (y < 0 → 0 ≤ deriv (yCutoff r) y) := by
  let u : ℝ → ℝ := fun t => 4 * t ^ 2 / r ^ 2 - 1 / 4
  have hu : HasDerivAt u (8 * y / r ^ 2) y := by
    have h1 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * y) y := by
      simpa using hasDerivAt_pow 2 y
    have h2 : HasDerivAt (fun t : ℝ => 4 * t ^ 2 / r ^ 2) (4 * (2 * y) / r ^ 2) y :=
      (h1.const_mul 4).div_const (r ^ 2)
    simpa [u, show 4 * (2 * y) / r ^ 2 = 8 * y / r ^ 2 by ring] using h2.sub_const (1 / 4)
  have hst_diff : DifferentiableAt ℝ Real.smoothTransition (u y) :=
    ((Real.smoothTransition.contDiff (n := ⊤)).differentiable (by simp)) (u y)
  have hcomp :
      HasDerivAt (yCutoff r) (-(deriv Real.smoothTransition (u y) * (8 * y / r ^ 2))) y := by
    unfold yCutoff
    exact (hst_diff.hasDerivAt.comp y hu).const_sub 1
  have hst_nn : 0 ≤ deriv Real.smoothTransition (u y) :=
    Real.smoothTransition.monotone.deriv_nonneg
  rw [hcomp.deriv]
  refine ⟨fun hy => ?_, fun hy => ?_⟩
  · have hpos : 0 ≤ 8 * y / r ^ 2 := by positivity
    nlinarith only [hst_nn, hpos]
  · have hneg : 8 * y / r ^ 2 ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg r)
    nlinarith only [hst_nn, hneg]

/-! ### Section 2: 1D cancellation primitive -/

/-- Given `g` smooth on an open neighbourhood `U_x` of `[a', b']` with `a' < 0 < t_q < b'`,
`g b' < g 0`, and `g' < 0` on `[a', 0) ∪ (t_q, b']`, `g' > 0` on `(0, t_q)`, produces a compactly
supported nonnegative smooth function `d : ℝ → ℝ` supported inside `[a₁, b₁] ⊂ (a', b')` such
that `deriv g x - deriv d x < 0` for every `x ∈ [a', b']`. -/
private theorem exists_1d_cancellation_primitive {g : ℝ → ℝ} {U_x : Set ℝ} {a' t_q b' : ℝ}
    (hUx_open : IsOpen U_x) (hIcc_sub : Icc a' b' ⊆ U_x) (hg_cd : ContDiffOn ℝ ∞ g U_x)
    (ha' : a' < 0) (htq : 0 < t_q) (hb' : t_q < b') (hg_b_lt : g b' < g 0)
    (hg_signs : ∀ x ∈ Icc a' b',
      (x < 0 → deriv g x < 0) ∧
      (0 < x → x < t_q → 0 < deriv g x) ∧
      (t_q < x → deriv g x < 0)) :
    ∃ (a₁ b₁ : ℝ) (d : ℝ → ℝ),
      a' < a₁ ∧ a₁ < 0 ∧ t_q < b₁ ∧ b₁ < b' ∧
      ContDiff ℝ ∞ d ∧
      (∀ x, 0 ≤ d x) ∧
      (∀ x, x ≤ a₁ ∨ b₁ ≤ x → d x = 0) ∧
      (∀ x ∈ Icc a' b', deriv g x - deriv d x < 0) := by
  have hg_cont : ContinuousOn g (Icc a' b') := hg_cd.continuousOn.mono hIcc_sub
  have hg'_cd : ContDiffOn ℝ ∞ (deriv g) U_x := hg_cd.deriv_of_isOpen hUx_open (by simp)
  have hg'_cont : ContinuousOn (deriv g) (Icc a' b') := hg'_cd.continuousOn.mono hIcc_sub
  have hg_diff : ∀ x ∈ Icc a' b', HasDerivAt g (deriv g x) x := fun x hx =>
    (hg_cd.contDiffAt (hUx_open.mem_nhds (hIcc_sub hx))).differentiableAt (by simp) |>.hasDerivAt
  -- Step 1: Choose `a₁ ∈ (a', 0)` and `b₁ ∈ (t_q, b')` with `g b₁ < g 0`, and `t₁ < t₂ < b₂ < b₁`.
  let a₁ : ℝ := a' / 2
  have ha'_lt_a₁ : a' < a₁ := by dsimp only [a₁]; linarith
  have ha₁_neg : a₁ < 0 := by dsimp only [a₁]; linarith
  have hgb_at : ContinuousAt g b' :=
    (hg_cd.contDiffAt (hUx_open.mem_nhds (hIcc_sub ⟨by linarith, le_rfl⟩))).continuousAt
  obtain ⟨δ_b, hδb_pos, hδb⟩ :=
    Metric.eventually_nhds_iff.1 (hgb_at.eventually (gt_mem_nhds hg_b_lt))
  let b₁ : ℝ := max ((t_q + b') / 2) (b' - δ_b / 2)
  have htq_lt_b₁ : t_q < b₁ := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hb₁_lt_b' : b₁ < b' := max_lt (by linarith) (by linarith)
  have hgb₁_lt : g b₁ < g 0 := hδb (by
    rw [Real.dist_eq, abs_lt]
    have hge : b' - δ_b / 2 ≤ b₁ := le_max_right _ _
    constructor <;> linarith)
  let Δ : ℝ := g 0 - g b₁
  have hΔ_pos : 0 < Δ := sub_pos.2 hgb₁_lt
  have hgtq_at : ContinuousAt g t_q :=
    (hg_cd.contDiffAt (hUx_open.mem_nhds (hIcc_sub ⟨by linarith, by linarith⟩))).continuousAt
  have hgb₁_at : ContinuousAt g b₁ :=
    (hg_cd.contDiffAt (hUx_open.mem_nhds (hIcc_sub ⟨by linarith, by linarith⟩))).continuousAt
  obtain ⟨δ₁_raw, hδ1r_pos, hδ1r⟩ := Metric.eventually_nhds_iff.1
    (hgtq_at.eventually (lt_mem_nhds (show g t_q - Δ / 4 < g t_q by linarith)))
  obtain ⟨δ₂_raw, hδ2r_pos, hδ2r⟩ := Metric.eventually_nhds_iff.1
    (hgb₁_at.eventually (gt_mem_nhds (show g b₁ < g b₁ + Δ / 4 by linarith)))
  let δ₁ : ℝ := min δ₁_raw ((b₁ - t_q) / 4)
  let δ₂ : ℝ := min δ₂_raw ((b₁ - t_q) / 4)
  have hδ1_pos : 0 < δ₁ := lt_min hδ1r_pos (by linarith)
  have hδ2_pos : 0 < δ₂ := lt_min hδ2r_pos (by linarith)
  let t₁ : ℝ := t_q + δ₁ / 3
  let t₂ : ℝ := t_q + 2 * δ₁ / 3
  let b₂ : ℝ := b₁ - δ₂ / 2
  have htq_lt_t₁ : t_q < t₁ := by dsimp only [t₁]; linarith
  have ht₁_lt_t₂ : t₁ < t₂ := by dsimp only [t₁, t₂]; linarith
  have ht₂_lt_b₂ : t₂ < b₂ := by
    have h1 : δ₁ ≤ (b₁ - t_q) / 4 := min_le_right _ _
    have h2 : δ₂ ≤ (b₁ - t_q) / 4 := min_le_right _ _
    dsimp only [t₂, b₂]; linarith
  have hb₂_lt_b₁ : b₂ < b₁ := by dsimp only [b₂]; linarith
  have hgt₂_gt : g t_q - Δ / 4 < g t₂ := hδ1r (by
    rw [Real.dist_eq, abs_lt]
    have h1 : δ₁ ≤ δ₁_raw := min_le_left _ _
    dsimp only [t₂]; constructor <;> linarith)
  have hgb₂_lt : g b₂ < g b₁ + Δ / 4 := hδ2r (by
    rw [Real.dist_eq, abs_lt]
    have h2 : δ₂ ≤ δ₂_raw := min_le_left _ _
    dsimp only [b₂]; constructor <;> linarith)
  -- Step 2: `deriv g 0 = 0` and `deriv g t_q = 0`, and choose `ε` and `δ`.
  have hg'_zero : deriv g 0 = 0 := by
    have hanti : StrictAntiOn g (Icc a' 0) :=
      strictAntiOn_of_deriv_neg (convex_Icc _ _) (hg_cont.mono (Icc_subset_Icc_right (by linarith)))
        fun x hx => by
          rw [interior_Icc] at hx
          exact (hg_signs x ⟨hx.1.le, by linarith [hx.2]⟩).1 hx.2
    have hmono : StrictMonoOn g (Icc 0 t_q) :=
      strictMonoOn_of_deriv_pos (convex_Icc _ _)
        (hg_cont.mono (Icc_subset_Icc (by linarith) (by linarith))) fun x hx => by
          rw [interior_Icc] at hx
          exact (hg_signs x ⟨by linarith [hx.1], by linarith [hx.2]⟩).2.1 hx.1 hx.2
    have hmin : IsLocalMin g 0 := by
      filter_upwards [Ioo_mem_nhds ha' htq] with x hx
      rcases le_or_gt x 0 with hle | hgt
      · exact hanti.antitoneOn ⟨hx.1.le, hle⟩ ⟨ha'.le, le_rfl⟩ hle
      · exact hmono.monotoneOn ⟨le_rfl, htq.le⟩ ⟨hgt.le, hx.2.le⟩ hgt.le
    exact hmin.deriv_eq_zero
  have hg'_tq : deriv g t_q = 0 := by
    have hmono : StrictMonoOn g (Icc 0 t_q) :=
      strictMonoOn_of_deriv_pos (convex_Icc _ _)
        (hg_cont.mono (Icc_subset_Icc (by linarith) (by linarith))) fun x hx => by
          rw [interior_Icc] at hx
          exact (hg_signs x ⟨by linarith [hx.1], by linarith [hx.2]⟩).2.1 hx.1 hx.2
    have hanti : StrictAntiOn g (Icc t_q b') :=
      strictAntiOn_of_deriv_neg (convex_Icc _ _) (hg_cont.mono (Icc_subset_Icc_left (by linarith)))
        fun x hx => by
          rw [interior_Icc] at hx; exact (hg_signs x ⟨by linarith [hx.1], hx.2.le⟩).2.2 hx.1
    have hmax : IsLocalMax g t_q := by
      filter_upwards [Ioo_mem_nhds htq hb'] with x hx
      rcases le_or_gt x t_q with hle | hgt
      · exact hmono.monotoneOn ⟨hx.1.le, hle⟩ ⟨htq.le, le_rfl⟩ hle
      · exact hanti.antitoneOn ⟨le_rfl, hb'.le⟩ ⟨hgt.le, hx.2.le⟩ hgt.le
    exact hmax.deriv_eq_zero
  let ε : ℝ := Δ / (8 * (t₁ - a₁))
  have hε_pos : 0 < ε := div_pos hΔ_pos (by linarith)
  have hε_bound : ε * (t₁ - a₁) < Δ / 4 := by
    have hne : t₁ - a₁ ≠ 0 := by linarith
    dsimp only [ε]; field_simp [hne]; linarith
  have hg'_at0 : ContinuousAt (deriv g) 0 :=
    (hg'_cd.contDiffAt (hUx_open.mem_nhds (hIcc_sub ⟨by linarith, by linarith⟩))).continuousAt
  have hg'_attq : ContinuousAt (deriv g) t_q :=
    (hg'_cd.contDiffAt (hUx_open.mem_nhds (hIcc_sub ⟨by linarith, by linarith⟩))).continuousAt
  obtain ⟨δ₀_raw, hδ0r_pos, hδ0r⟩ := Metric.eventually_nhds_iff.1
    (hg'_at0.eventually (Metric.ball_mem_nhds (deriv g 0) (by positivity : 0 < ε / 2)))
  obtain ⟨δq_raw, hδqr_pos, hδqr⟩ := Metric.eventually_nhds_iff.1
    (hg'_attq.eventually (Metric.ball_mem_nhds (deriv g t_q) (by positivity : 0 < ε / 2)))
  let δ : ℝ := min (min (δ₀_raw / 2) (δq_raw / 2)) (min (-a₁ / 2) ((t₁ - t_q) / 2))
  have hδ_pos : 0 < δ :=
    lt_min (lt_min (by positivity) (by positivity)) (lt_min (by linarith) (by linarith))
  have ha₁_lt_negδ : a₁ < -δ := by
    have : δ ≤ -a₁ / 2 := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have htq_add_δ_lt : t_q + δ < t₁ := by
    have : δ ≤ (t₁ - t_q) / 2 := (min_le_right _ _).trans (min_le_right _ _)
    linarith
  have hδ_lt_δ0 : δ < δ₀_raw := by
    have : δ ≤ δ₀_raw / 2 := (min_le_left _ _).trans (min_le_left _ _)
    linarith
  have hδ_lt_δq : δ < δq_raw := by
    have : δ ≤ δq_raw / 2 := (min_le_left _ _).trans (min_le_right _ _)
    linarith
  -- Step 3: Build smooth `w_+` supported in `(-δ, t_q + δ)` and `w_R` supported in `(t₁, b₁)`.
  let ρ_L : ℝ → ℝ := intervalBump (-δ) 0 t_q (t_q + δ)
  let ρ_R : ℝ → ℝ := intervalBump t₁ t₂ b₂ b₁
  let w_pos : ℝ → ℝ := fun t => ρ_L t * (deriv g t + ε)
  let w_R : ℝ → ℝ := fun t => ρ_R t * (-deriv g t)
  have hw_pos_cd : ContDiff ℝ ∞ w_pos := contDiff_iff_contDiffAt.2 fun x => by
    by_cases hx : x ∈ U_x
    · exact ((contDiff_intervalBump _ _ _ _).contDiffAt.mul
        ((hg'_cd.contDiffAt (hUx_open.mem_nhds hx)).add contDiffAt_const))
    · have hnot : x ∉ Icc (-δ) (t_q + δ) := fun h =>
        hx (hIcc_sub ⟨by linarith [h.1], by linarith [h.2]⟩)
      have hopen : IsOpen (Icc (-δ) (t_q + δ))ᶜ := isClosed_Icc.isOpen_compl
      refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [hopen.mem_nhds hnot] with y hy
      have hle_or : y ≤ -δ ∨ t_q + δ ≤ y := by
        simp only [mem_compl_iff, mem_Icc, not_and_or, not_le] at hy
        exact hy.imp le_of_lt le_of_lt
      simp [w_pos, ρ_L, intervalBump_eq_zero (by linarith : -δ < 0) (by linarith : t_q < t_q + δ)
        hle_or]
  have hw_R_cd : ContDiff ℝ ∞ w_R := contDiff_iff_contDiffAt.2 fun x => by
    by_cases hx : x ∈ U_x
    · exact ((contDiff_intervalBump _ _ _ _).contDiffAt.mul
        (hg'_cd.contDiffAt (hUx_open.mem_nhds hx)).neg)
    · have hnot : x ∉ Icc t₁ b₁ := fun h =>
        hx (hIcc_sub ⟨by linarith [h.1], by linarith [h.2]⟩)
      have hopen : IsOpen (Icc t₁ b₁)ᶜ := isClosed_Icc.isOpen_compl
      refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [hopen.mem_nhds hnot] with y hy
      have hle_or : y ≤ t₁ ∨ b₁ ≤ y := by
        simp only [mem_compl_iff, mem_Icc, not_and_or, not_le] at hy
        exact hy.imp le_of_lt le_of_lt
      simp [w_R, ρ_R, intervalBump_eq_zero ht₁_lt_t₂ hb₂_lt_b₁ hle_or]
  have hw_pos_nn : ∀ t, 0 ≤ w_pos t := fun t => by
    by_cases ht : t ∈ Icc (-δ) (t_q + δ)
    · have hρ := (intervalBump_mem_Icc (-δ) 0 t_q (t_q + δ) t).1
      have hge : 0 < deriv g t + ε := by
        by_cases h1 : t ≤ 0
        · have hb := hδ0r (show dist t 0 < δ₀_raw by
            rw [Real.dist_eq, sub_zero, abs_lt]; constructor <;> linarith [ht.1])
          rw [Real.dist_eq, hg'_zero, sub_zero, abs_lt] at hb
          linarith
        · push Not at h1
          by_cases h2 : t < t_q
          · linarith [(hg_signs t ⟨by linarith, by linarith⟩).2.1 h1 h2]
          · push Not at h2
            have hb := hδqr (show dist t t_q < δq_raw by
              rw [Real.dist_eq, abs_lt]; constructor <;> linarith [ht.2])
            rw [Real.dist_eq, hg'_tq, sub_zero, abs_lt] at hb
            linarith
      exact mul_nonneg hρ hge.le
    · have hle_or : t ≤ -δ ∨ t_q + δ ≤ t := by
        simp only [mem_Icc, not_and_or, not_le] at ht
        exact ht.imp le_of_lt le_of_lt
      simp [w_pos, ρ_L, intervalBump_eq_zero (by linarith : -δ < 0) (by linarith : t_q < t_q + δ)
        hle_or]
  have hw_pos_zero : ∀ t, t ≤ a₁ ∨ t₁ ≤ t → w_pos t = 0 := fun t ht => by
    have hle_or : t ≤ -δ ∨ t_q + δ ≤ t := ht.imp (fun h => by linarith) (fun h => by linarith)
    simp [w_pos, ρ_L, intervalBump_eq_zero (by linarith : -δ < 0) (by linarith : t_q < t_q + δ)
      hle_or]
  have hw_R_nn : ∀ t, 0 ≤ w_R t := fun t => by
    by_cases ht : t ∈ Icc t₁ b₁
    · refine mul_nonneg (intervalBump_mem_Icc t₁ t₂ b₂ b₁ t).1 ?_
      have hneg := (hg_signs t ⟨by linarith [ht.1], by linarith [ht.2]⟩).2.2 (by linarith [ht.1])
      linarith
    · have hle_or : t ≤ t₁ ∨ b₁ ≤ t := by
        simp only [mem_Icc, not_and_or, not_le] at ht
        exact ht.imp le_of_lt le_of_lt
      simp [w_R, ρ_R, intervalBump_eq_zero ht₁_lt_t₂ hb₂_lt_b₁ hle_or]
  have hw_R_zero : ∀ t, t ≤ t₁ ∨ b₁ ≤ t → w_R t = 0 := fun t ht => by
    simp [w_R, ρ_R, intervalBump_eq_zero ht₁_lt_t₂ hb₂_lt_b₁ ht]
  -- Step 4: Compare integrals `0 < I_+ < I_-`.
  let I_pos : ℝ := ∫ t in a₁..t₁, w_pos t
  let I_neg : ℝ := ∫ t in t₁..b₁, w_R t
  have hI_pos_gt : 0 < I_pos := by
    have hsub1 : ∫ t in (0 : ℝ)..t_q, w_pos t ≤ ∫ t in a₁..t₁, w_pos t := by
      have h1 : ∫ t in a₁..t₁, w_pos t =
          (∫ t in a₁..0, w_pos t) + (∫ t in (0 : ℝ)..t_q, w_pos t) + (∫ t in t_q..t₁, w_pos t) := by
        rw [intervalIntegral.integral_add_adjacent_intervals
              (hw_pos_cd.continuous.intervalIntegrable _ _)
              (hw_pos_cd.continuous.intervalIntegrable _ _),
            intervalIntegral.integral_add_adjacent_intervals
              (hw_pos_cd.continuous.intervalIntegrable _ _)
              (hw_pos_cd.continuous.intervalIntegrable _ _)]
      have hn1 : 0 ≤ ∫ t in a₁..0, w_pos t :=
        intervalIntegral.integral_nonneg ha₁_neg.le fun t _ => hw_pos_nn t
      have hn2 : 0 ≤ ∫ t in t_q..t₁, w_pos t :=
        intervalIntegral.integral_nonneg htq_lt_t₁.le fun t _ => hw_pos_nn t
      linarith
    have hge_ε : ε * t_q ≤ ∫ t in (0 : ℝ)..t_q, w_pos t := by
      have hconst : ∫ _ in (0 : ℝ)..t_q, ε = ε * t_q := by simp [mul_comm]
      rw [← hconst]
      refine intervalIntegral.integral_mono_on htq.le intervalIntegrable_const
        (hw_pos_cd.continuous.intervalIntegrable _ _) fun t ht => ?_
      have hρ1 : ρ_L t = 1 := intervalBump_eq_one (by linarith) (by linarith) ht
      have hdg_nn : 0 ≤ deriv g t := by
        rcases eq_or_lt_of_le ht.1 with rfl | hgt
        · rw [hg'_zero]
        · rcases eq_or_lt_of_le ht.2 with rfl | hlt
          · rw [hg'_tq]
          · exact ((hg_signs t ⟨by linarith, by linarith⟩).2.1 hgt hlt).le
      dsimp only [w_pos]; rw [hρ1, one_mul]; linarith
    have : 0 < ε * t_q := mul_pos hε_pos htq
    linarith
  have hI_pos_lt : I_pos < (g t_q - g 0) + Δ / 4 := by
    have hsplit : I_pos =
        (∫ t in a₁..0, w_pos t) + (∫ t in (0 : ℝ)..t_q, w_pos t) + (∫ t in t_q..t₁, w_pos t) := by
      dsimp only [I_pos]
      rw [intervalIntegral.integral_add_adjacent_intervals
            (hw_pos_cd.continuous.intervalIntegrable _ _)
            (hw_pos_cd.continuous.intervalIntegrable _ _),
          intervalIntegral.integral_add_adjacent_intervals
            (hw_pos_cd.continuous.intervalIntegrable _ _)
            (hw_pos_cd.continuous.intervalIntegrable _ _)]
    have hL : ∫ t in a₁..0, w_pos t ≤ ε * (0 - a₁) := by
      have hconst : ∫ _ in a₁..0, ε = ε * (0 - a₁) := by simp [mul_comm]
      rw [← hconst]
      refine intervalIntegral.integral_mono_on ha₁_neg.le
        (hw_pos_cd.continuous.intervalIntegrable _ _) intervalIntegrable_const fun t ht => ?_
      have hdg_np : deriv g t ≤ 0 := by
        rcases eq_or_lt_of_le ht.2 with rfl | hlt
        · rw [hg'_zero]
        · exact ((hg_signs t ⟨by linarith [ht.1], by linarith⟩).1 hlt).le
      have hρ := intervalBump_mem_Icc (-δ) 0 t_q (t_q + δ) t
      dsimp only [w_pos, ρ_L]; nlinarith only [hρ.1, hρ.2, hdg_np, hε_pos]
    have hR : ∫ t in t_q..t₁, w_pos t ≤ ε * (t₁ - t_q) := by
      have hconst : ∫ _ in t_q..t₁, ε = ε * (t₁ - t_q) := by simp [mul_comm]
      rw [← hconst]
      refine intervalIntegral.integral_mono_on htq_lt_t₁.le
        (hw_pos_cd.continuous.intervalIntegrable _ _) intervalIntegrable_const fun t ht => ?_
      have hdg_np : deriv g t ≤ 0 := by
        rcases eq_or_lt_of_le ht.1 with rfl | hgt
        · rw [hg'_tq]
        · exact ((hg_signs t ⟨by linarith, by linarith [ht.2]⟩).2.2 hgt).le
      have hρ := intervalBump_mem_Icc (-δ) 0 t_q (t_q + δ) t
      dsimp only [w_pos, ρ_L]; nlinarith only [hρ.1, hρ.2, hdg_np, hε_pos]
    have hM : ∫ t in (0 : ℝ)..t_q, w_pos t = (g t_q - g 0) + ε * t_q := by
      have heq : EqOn w_pos (fun t => deriv g t + ε) (uIcc 0 t_q) := fun t ht => by
        rw [uIcc_of_le htq.le] at ht
        dsimp only [w_pos, ρ_L]
        rw [intervalBump_eq_one (by linarith) (by linarith) ht, one_mul]
      have hsub_uIcc : uIcc 0 t_q ⊆ Icc a' b' := by
        rw [uIcc_of_le htq.le]; exact Icc_subset_Icc (by linarith) (by linarith)
      have hdg_int : IntervalIntegrable (deriv g) MeasureTheory.volume 0 t_q :=
        (hg'_cont.mono hsub_uIcc).intervalIntegrable
      rw [intervalIntegral.integral_congr heq,
        intervalIntegral.integral_add hdg_int intervalIntegrable_const,
        intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun t ht => hg_diff t (hsub_uIcc ht)) hdg_int]
      simp [mul_comm]
    linarith
  have hI_neg_gt : (g t_q - g 0) + Δ / 2 < I_neg := by
    have hsub : ∫ t in t₂..b₂, w_R t ≤ I_neg := by
      have h1 : I_neg =
          (∫ t in t₁..t₂, w_R t) + (∫ t in t₂..b₂, w_R t) + (∫ t in b₂..b₁, w_R t) := by
        dsimp only [I_neg]
        rw [intervalIntegral.integral_add_adjacent_intervals
              (hw_R_cd.continuous.intervalIntegrable _ _)
              (hw_R_cd.continuous.intervalIntegrable _ _),
            intervalIntegral.integral_add_adjacent_intervals
              (hw_R_cd.continuous.intervalIntegrable _ _)
              (hw_R_cd.continuous.intervalIntegrable _ _)]
      have hn1 : 0 ≤ ∫ t in t₁..t₂, w_R t :=
        intervalIntegral.integral_nonneg ht₁_lt_t₂.le fun t _ => hw_R_nn t
      have hn2 : 0 ≤ ∫ t in b₂..b₁, w_R t :=
        intervalIntegral.integral_nonneg hb₂_lt_b₁.le fun t _ => hw_R_nn t
      linarith
    have hM : ∫ t in t₂..b₂, w_R t = g t₂ - g b₂ := by
      have heq : EqOn w_R (fun t => -deriv g t) (uIcc t₂ b₂) := fun t ht => by
        rw [uIcc_of_le ht₂_lt_b₂.le] at ht
        dsimp only [w_R, ρ_R]; rw [intervalBump_eq_one ht₁_lt_t₂ hb₂_lt_b₁ ht, one_mul]
      have hsub2 : uIcc t₂ b₂ ⊆ Icc a' b' := by
        rw [uIcc_of_le ht₂_lt_b₂.le]; exact Icc_subset_Icc (by linarith) (by linarith)
      have hdg2 : IntervalIntegrable (deriv g) MeasureTheory.volume t₂ b₂ :=
        (hg'_cont.mono hsub2).intervalIntegrable
      rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_neg,
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht => hg_diff t (hsub2 ht)) hdg2]
      ring
    dsimp only [Δ] at hgt₂_gt hgb₂_lt ⊢
    linarith
  have hI_pos_lt_neg : I_pos < I_neg := by linarith
  have hI_neg_pos : 0 < I_neg := hI_pos_gt.trans hI_pos_lt_neg
  -- Step 5: Define `w := w_pos - μ • w_R` and primitive `d(x) := ∫_{a₁}^x w`.
  let μ : ℝ := I_pos / I_neg
  have hμ_pos : 0 < μ := div_pos hI_pos_gt hI_neg_pos
  have hμ_lt_one : μ < 1 := (div_lt_one hI_neg_pos).2 hI_pos_lt_neg
  let w : ℝ → ℝ := fun t => w_pos t - μ * w_R t
  have hw_cd : ContDiff ℝ ∞ w := hw_pos_cd.sub (contDiff_const.mul hw_R_cd)
  let d : ℝ → ℝ := fun x => ∫ t in a₁..x, w t
  have hd_deriv : ∀ x, HasDerivAt d (w x) x := fun x =>
    intervalIntegral.integral_hasDerivAt_right (hw_cd.continuous.intervalIntegrable _ _)
      (hw_cd.continuous.stronglyMeasurableAtFilter volume (𝓝 x)) hw_cd.continuous.continuousAt
  have hd_cd : ContDiff ℝ ∞ d :=
    contDiff_infty_iff_deriv.2 ⟨fun x => (hd_deriv x).differentiableAt,
      by rwa [show deriv d = w from funext fun x => (hd_deriv x).deriv]⟩
  have hd_b₁ : d b₁ = 0 := by
    have hsplit : d b₁ = (∫ t in a₁..t₁, w t) + (∫ t in t₁..b₁, w t) :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hw_cd.continuous.intervalIntegrable _ _)
        (hw_cd.continuous.intervalIntegrable _ _)).symm
    have hL : ∫ t in a₁..t₁, w t = I_pos := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [uIcc_of_le (by linarith)] at ht
      simp [w, hw_R_zero t (Or.inl ht.2)]
    have hR : ∫ t in t₁..b₁, w t = -(μ * I_neg) := by
      have heq : EqOn w (fun t => -(μ * w_R t)) (uIcc t₁ b₁) := fun t ht => by
        rw [uIcc_of_le (by linarith)] at ht
        simp [w, hw_pos_zero t (Or.inr ht.1)]
      rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_neg,
        intervalIntegral.integral_const_mul]
    rw [hsplit, hL, hR]
    dsimp only [μ]; rw [div_mul_cancel₀ _ hI_neg_pos.ne', add_neg_cancel]
  have hd_zero_off : ∀ x, x ≤ a₁ ∨ b₁ ≤ x → d x = 0 := by
    rintro x (hle | hge)
    · have h0 : EqOn w (fun _ => 0) (uIcc a₁ x) := fun t ht => by
        rw [uIcc_of_ge hle] at ht
        simp [w, hw_pos_zero t (Or.inl ht.2), hw_R_zero t (Or.inl (by linarith [ht.2]))]
      dsimp only [d]; rw [intervalIntegral.integral_congr h0, intervalIntegral.integral_zero]
    · have hsplit : d x = d b₁ + ∫ t in b₁..x, w t :=
        (intervalIntegral.integral_add_adjacent_intervals
          (hw_cd.continuous.intervalIntegrable _ _)
          (hw_cd.continuous.intervalIntegrable _ _)).symm
      have h0 : EqOn w (fun _ => 0) (uIcc b₁ x) := fun t ht => by
        rw [uIcc_of_le hge] at ht
        simp [w, hw_pos_zero t (Or.inr (by linarith [ht.1])), hw_R_zero t (Or.inr ht.1)]
      rw [hsplit, hd_b₁, intervalIntegral.integral_congr h0,
        intervalIntegral.integral_zero, add_zero]
  have hd_nn : ∀ x, 0 ≤ d x := fun x => by
    by_cases h1 : x ≤ a₁
    · rw [hd_zero_off x (Or.inl h1)]
    · push Not at h1
      by_cases h2 : x ≤ t₁
      · refine intervalIntegral.integral_nonneg h1.le fun t ht => ?_
        rw [show w t = w_pos t by simp [w, hw_R_zero t (Or.inl (ht.2.trans h2))]]
        exact hw_pos_nn t
      · push Not at h2
        by_cases h3 : x ≤ b₁
        · have hsplit : d b₁ = d x + ∫ t in x..b₁, w t :=
            (intervalIntegral.integral_add_adjacent_intervals
              (hw_cd.continuous.intervalIntegrable _ _)
              (hw_cd.continuous.intervalIntegrable _ _)).symm
          have htail : ∫ t in x..b₁, w t ≤ 0 := by
            have hneg : 0 ≤ ∫ t in x..b₁, (-w t) :=
              intervalIntegral.integral_nonneg h3 fun t ht => by
                have hp0 : w_pos t = 0 := hw_pos_zero t (Or.inr (by linarith [ht.1]))
                simp only [w, hp0, zero_sub, neg_neg]
                exact mul_nonneg hμ_pos.le (hw_R_nn t)
            rw [intervalIntegral.integral_neg] at hneg; linarith
          linarith [hd_b₁]
        · push Not at h3
          rw [hd_zero_off x (Or.inr h3.le)]
  refine ⟨a₁, b₁, d, ha'_lt_a₁, ha₁_neg, htq_lt_b₁, hb₁_lt_b', hd_cd, hd_nn, hd_zero_off, ?_⟩
  intro x hx
  rw [(hd_deriv x).deriv]
  by_cases h1 : x < 0
  · have hdg := (hg_signs x hx).1 h1
    have hwR0 : w_R x = 0 := hw_R_zero x (Or.inl (by linarith))
    dsimp only [w]; rw [hwR0, mul_zero, sub_zero]
    linarith [hw_pos_nn x]
  · push Not at h1
    by_cases h2 : x ≤ t_q
    · have hρ1 : ρ_L x = 1 := intervalBump_eq_one (by linarith) (by linarith) ⟨h1, h2⟩
      have hwR0 : w_R x = 0 := hw_R_zero x (Or.inl (by linarith))
      dsimp only [w, w_pos]; rw [hρ1, one_mul, hwR0, mul_zero, sub_zero]; linarith
    · push Not at h2
      have hdg := (hg_signs x hx).2.2 h2
      by_cases h3 : x ≤ t₁
      · have hwR0 : w_R x = 0 := hw_R_zero x (Or.inl h3)
        dsimp only [w]; rw [hwR0, mul_zero, sub_zero]; linarith [hw_pos_nn x]
      · push Not at h3
        have hw0 : w_pos x = 0 := hw_pos_zero x (Or.inr h3.le)
        have hρ := intervalBump_mem_Icc t₁ t₂ b₂ b₁ x
        have hfac : 0 < 1 - μ * ρ_R x := by nlinarith only [hμ_pos, hμ_lt_one, hρ.1, hρ.2]
        have heq : deriv g x - w x = (1 - μ * ρ_R x) * deriv g x := by
          dsimp only [w, w_R]; rw [hw0]; ring
        rw [heq]; exact mul_neg_of_pos_of_neg hfac hdg

/-! ### Section 3: Single-pair cancellation and iterated reduction -/

private theorem exists_isMorse_cancel_zero_one
    {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
    [IsManifold (𝓡 2) ∞ S] [T2Space S] [CompactSpace S] [ConnectedSpace S]
    {f : S → ℝ} (hf : IsMorse (𝓡 2) f)
    (h2 : 2 ≤ (criticalCount (𝓡 2) f 0).toNat) :
    ∃ g : S → ℝ, IsMorse (𝓡 2) g ∧
      (criticalCount (𝓡 2) g 0).toNat + 1 = (criticalCount (𝓡 2) f 0).toNat ∧
      criticalCount (𝓡 2) g 2 = criticalCount (𝓡 2) f 2 := by
  classical
  obtain ⟨f₁, m₁, q, a', t_q, b', r', Φ, hf₁, hcnt, _, hm₁_crit, hm₁_0, _, hq1,
    ha'_neg, htq_pos, htq_lt_b', hr'_pos, hbox_sub, hΦ_00, hΦ_tq0, hbox_crit,
    hgb'_lt, _, hg_signs, hy_signs⟩ := exists_cancellation_tube hf h2
  let h : ℝ × ℝ → ℝ := fun p => f₁ (Φ p)
  let g₁d : ℝ → ℝ := fun x => h (x, 0)
  have hh_cd : ContDiffOn ℝ ∞ h Φ.source :=
    contMDiffOn_iff_contDiffOn.1 (hf₁.contMDiff.comp_contMDiffOn Φ.contMDiffOn_toFun)
  let U_x : Set ℝ := (fun x : ℝ => (x, (0 : ℝ))) ⁻¹' Φ.source
  have hUx_open : IsOpen U_x := Φ.open_source.preimage (continuous_id.prodMk continuous_const)
  have hIcc_Ux : Icc a' b' ⊆ U_x := fun x hx =>
    hbox_sub ⟨hx, ⟨by linarith, by linarith⟩⟩
  have hg₁d_cd : ContDiffOn ℝ ∞ g₁d U_x :=
    hh_cd.comp (contDiff_id.prodMk contDiff_const).contDiffOn (fun _ hx => hx)
  obtain ⟨a₁, b₁, d, ha'_lt_a₁, ha₁_neg, htq_lt_b₁, hb₁_lt_b', hd_cd, hd_nn, hd_zero, hd_dec⟩ :=
    exists_1d_cancellation_primitive hUx_open hIcc_Ux hg₁d_cd ha'_neg htq_pos htq_lt_b' hgb'_lt
      hg_signs
  let χ : ℝ → ℝ := yCutoff r'
  have hχ_cd : ContDiff ℝ ∞ χ := contDiff_yCutoff r'
  -- Compact perturbation support `K_supp ⊆ (a', b') × (-r', r') ⊆ Φ.source`.
  let K_supp : Set (ℝ × ℝ) := Icc a₁ b₁ ×ˢ Icc (-(3 * r' / 4)) (3 * r' / 4)
  let U_box_coord : Set (ℝ × ℝ) := Ioo a' b' ×ˢ Ioo (-r') r'
  have hK_sub_box : K_supp ⊆ U_box_coord := fun p hp =>
    ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩,
      ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩⟩
  have hbox_open_sub : U_box_coord ⊆ Φ.source :=
    (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self).trans hbox_sub
  let K_S : Set S := Φ '' K_supp
  let U_box : Set S := Φ '' U_box_coord
  have hK_S_comp : IsCompact K_S :=
    (isCompact_Icc.prod isCompact_Icc).image_of_continuousOn
      (Φ.contMDiffOn_toFun.continuousOn.mono (hK_sub_box.trans hbox_open_sub))
  have hK_S_closed : IsClosed K_S := hK_S_comp.isClosed
  have hK_S_sub : K_S ⊆ U_box := image_mono hK_sub_box
  -- Define modified function `f2`.
  let f2 : S → ℝ := fun z =>
    if z ∈ Φ.target then f₁ z - χ (Φ.symm z).2 * d (Φ.symm z).1 else f₁ z
  have hf2_eq_off : ∀ z ∉ K_S, f2 z = f₁ z := fun z hz => by
    dsimp only [f2]
    split_ifs with ht
    · have hnot : Φ.symm z ∉ K_supp := fun hmem => hz ⟨Φ.symm z, hmem, Φ.right_inv ht⟩
      have h0 : χ (Φ.symm z).2 * d (Φ.symm z).1 = 0 := by
        dsimp only [χ]
        simp only [K_supp, mem_prod, mem_Icc, not_and_or, not_le] at hnot
        rcases hnot with (h1 | h2) | (h3 | h4)
        · rw [hd_zero _ (Or.inl h1.le), mul_zero]
        · rw [hd_zero _ (Or.inr h2.le), mul_zero]
        · rw [yCutoff_eq_zero hr'_pos (by rw [abs_of_neg (by linarith)]; linarith), zero_mul]
        · rw [yCutoff_eq_zero hr'_pos (by rw [abs_of_pos (by linarith)]; linarith), zero_mul]
      rw [h0, sub_zero]
    · rfl
  have hf2_ev_off : ∀ z ∉ K_S, f2 =ᶠ[𝓝 z] f₁ := fun z hz => by
    filter_upwards [hK_S_closed.isOpen_compl.mem_nhds hz] with w hw
    exact hf2_eq_off w hw
  have hf2_cd : ContMDiff (𝓡 2) 𝓘(ℝ) ∞ f2 := fun z => by
    by_cases hz : z ∈ Φ.target
    · have hev : f2 =ᶠ[𝓝 z] fun w => f₁ w - χ (Φ.symm w).2 * d (Φ.symm w).1 := by
        filter_upwards [Φ.open_target.mem_nhds hz] with w hw
        simp [f2, hw]
      have hsym : ContMDiffAt (𝓡 2) 𝓘(ℝ, ℝ × ℝ) ∞ Φ.symm z :=
        Φ.contMDiffOn_invFun.contMDiffAt (Φ.open_target.mem_nhds hz)
      have h1 : ContMDiffAt (𝓡 2) 𝓘(ℝ) ∞ (fun w => χ (Φ.symm w).2) z :=
        (hχ_cd.contDiffAt.contMDiffAt).comp z (contDiff_snd.contMDiff.contMDiffAt.comp z hsym)
      have h2 : ContMDiffAt (𝓡 2) 𝓘(ℝ) ∞ (fun w => d (Φ.symm w).1) z :=
        (hd_cd.contDiffAt.contMDiffAt).comp z (contDiff_fst.contMDiff.contMDiffAt.comp z hsym)
      have hprod : ContMDiffAt (𝓡 2) 𝓘(ℝ) ∞ (fun w => χ (Φ.symm w).2 * d (Φ.symm w).1) z :=
        (contDiff_fst.mul contDiff_snd).contMDiff.contMDiffAt.comp z (h1.prodMk_space h2)
      have hsub : ContMDiffAt (𝓡 2) 𝓘(ℝ) ∞ (fun w => f₁ w - χ (Φ.symm w).2 * d (Φ.symm w).1) z :=
        (contDiff_fst.sub contDiff_snd).contMDiff.contMDiffAt.comp z
          ((hf₁.contMDiff z).prodMk_space hprod)
      exact hsub.congr_of_eventuallyEq hev
    · refine (hf₁.contMDiff z).congr_of_eventuallyEq (hf2_ev_off z ?_)
      rintro ⟨p, hp, rfl⟩
      exact hz (Φ.map_source (hbox_open_sub (hK_sub_box hp)))
  have hf2_diff : MDifferentiable (𝓡 2) 𝓘(ℝ) f2 := hf2_cd.mdifferentiable (by simp)
  -- Step 1: `f2` has NO critical points inside `U_box`.
  have hno_crit_box : ∀ z ∈ U_box, mfderiv (𝓡 2) 𝓘(ℝ) f2 z ≠ 0 := by
    rintro z ⟨p, hp, rfl⟩ h0
    have hp_src : p ∈ Φ.source := hbox_open_sub hp
    have hp_Icc : p ∈ Icc a' b' ×ˢ Icc (-r') r' :=
      ⟨Ioo_subset_Icc_self hp.1, Ioo_subset_Icc_self hp.2⟩
    have hf2_Φ : ∀ q ∈ Φ.source, f2 (Φ q) = h q - χ q.2 * d q.1 := fun q hq => by
      simp [f2, h, Φ.map_source hq, Φ.left_inv hq]
    by_cases hy0 : p.2 = 0
    · let γ : ℝ → S := fun x => Φ (x, 0)
      have hγ_diff : MDifferentiableAt 𝓘(ℝ) (𝓡 2) γ p.1 := by
        have hsrc0 : (p.1, (0 : ℝ)) ∈ Φ.source := by rwa [← hy0]
        have h1 :=
          (Φ.contMDiffOn_toFun.contMDiffAt (Φ.open_source.mem_nhds hsrc0)).mdifferentiableAt
            (by simp)
        have h2 : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ, ℝ × ℝ) (fun x : ℝ => (x, (0 : ℝ))) p.1 :=
          ((contDiff_id (n := ∞)).prodMk contDiff_const).contMDiff.contMDiffAt.mdifferentiableAt
            (by simp)
        exact h1.comp p.1 h2
      have hcomp_deriv : deriv (f2 ∘ γ) p.1 = 0 := by
        have h0' : mfderiv (𝓡 2) 𝓘(ℝ) f2 (γ p.1) = 0 := by
          have : γ p.1 = Φ p := by dsimp only [γ]; rw [← hy0]
          rw [this]; exact h0
        have hcomp0 : mfderiv 𝓘(ℝ) 𝓘(ℝ) (f2 ∘ γ) p.1 = 0 := by
          rw [mfderiv_comp p.1 (hf2_diff (γ p.1)) hγ_diff, h0', ContinuousLinearMap.zero_comp]
        rw [mfderiv_eq_fderiv] at hcomp0
        have h1 := congrArg (fun L => L (1 : ℝ)) hcomp0
        change fderiv ℝ (f2 ∘ γ) p.1 1 = 0 at h1
        exact h1
      have hev : f2 ∘ γ =ᶠ[𝓝 p.1] fun x => g₁d x - d x := by
        filter_upwards [hUx_open.mem_nhds (hIcc_Ux hp_Icc.1)] with x hx
        dsimp only [comp_apply, γ, g₁d]
        rw [hf2_Φ (x, 0) hx, show χ 0 = 1 from yCutoff_zero r', one_mul]
      have hsub_deriv : deriv (fun x => g₁d x - d x) p.1 = deriv g₁d p.1 - deriv d p.1 := by
        have h1 : DifferentiableAt ℝ g₁d p.1 :=
          (hg₁d_cd.contDiffAt (hUx_open.mem_nhds (hIcc_Ux hp_Icc.1))).differentiableAt (by simp)
        have h2 : DifferentiableAt ℝ d p.1 := (hd_cd.differentiable (by simp)) p.1
        exact (h1.hasDerivAt.sub h2.hasDerivAt).deriv
      rw [hev.deriv_eq, hsub_deriv] at hcomp_deriv
      exact (hd_dec p.1 hp_Icc.1).ne hcomp_deriv
    · let γ : ℝ → S := fun y => Φ (p.1, y)
      have hγ_diff : MDifferentiableAt 𝓘(ℝ) (𝓡 2) γ p.2 := by
        have h1 :=
          (Φ.contMDiffOn_toFun.contMDiffAt (Φ.open_source.mem_nhds hp_src)).mdifferentiableAt
            (by simp)
        have h2 : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ, ℝ × ℝ) (fun y : ℝ => (p.1, y)) p.2 :=
          (contDiff_const.prodMk (contDiff_id (n := ∞))).contMDiff.contMDiffAt.mdifferentiableAt
            (by simp)
        exact h1.comp p.2 h2
      have hcomp_deriv : deriv (f2 ∘ γ) p.2 = 0 := by
        have h0' : mfderiv (𝓡 2) 𝓘(ℝ) f2 (γ p.2) = 0 := h0
        have hcomp0 : mfderiv 𝓘(ℝ) 𝓘(ℝ) (f2 ∘ γ) p.2 = 0 := by
          rw [mfderiv_comp p.2 (hf2_diff (γ p.2)) hγ_diff, h0', ContinuousLinearMap.zero_comp]
        rw [mfderiv_eq_fderiv] at hcomp0
        have h1 := congrArg (fun L => L (1 : ℝ)) hcomp0
        change fderiv ℝ (f2 ∘ γ) p.2 1 = 0 at h1
        exact h1
      let U_y : Set ℝ := (fun y : ℝ => (p.1, y)) ⁻¹' Φ.source
      have hUy_open : IsOpen U_y := Φ.open_source.preimage (continuous_const.prodMk continuous_id)
      have hev : f2 ∘ γ =ᶠ[𝓝 p.2] fun y => h (p.1, y) - χ y * d p.1 := by
        filter_upwards [hUy_open.mem_nhds hp_src] with y hy
        dsimp only [comp_apply, γ]; exact hf2_Φ (p.1, y) hy
      have h1 : DifferentiableAt ℝ (fun y => h (p.1, y)) p.2 :=
        ((hh_cd.contDiffAt (Φ.open_source.mem_nhds hp_src)).comp p.2
          (contDiff_const.prodMk contDiff_id).contDiffAt).differentiableAt (by simp)
      have hsub_deriv : deriv (fun y => h (p.1, y) - χ y * d p.1) p.2 =
          deriv (fun y => h (p.1, y)) p.2 - deriv χ p.2 * d p.1 := by
        have hprod : HasDerivAt (fun y => χ y * d p.1) (deriv χ p.2 * d p.1) p.2 :=
          ((hχ_cd.differentiable (by simp)) p.2).hasDerivAt.mul_const (d p.1)
        exact (h1.hasDerivAt.sub hprod).deriv
      rw [hev.deriv_eq, hsub_deriv] at hcomp_deriv
      rcases lt_or_gt_of_ne hy0 with hy_neg | hy_pos
      · have hhy := (hy_signs p.1 hp_Icc.1 p.2 hp_Icc.2).2 hy_neg
        have hχ' := (deriv_yCutoff_signs hr'_pos).2 hy_neg
        have hnn : 0 ≤ deriv χ p.2 * d p.1 := mul_nonneg hχ' (hd_nn p.1)
        linarith
      · have hhy := (hy_signs p.1 hp_Icc.1 p.2 hp_Icc.2).1 hy_pos
        have hχ' := (deriv_yCutoff_signs hr'_pos).1 hy_pos
        have hnp : deriv χ p.2 * d p.1 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hχ' (hd_nn p.1)
        linarith
  -- Step 2: `f2` is Morse, and its critical points / indices match `f₁` outside `{m₁, q}`.
  have hev_mfderiv_zero : ∀ {g₁ g₂ : S → ℝ} {z : S}, g₁ =ᶠ[𝓝 z] g₂ →
      (mfderiv (𝓡 2) 𝓘(ℝ) g₁ z = 0 ↔ mfderiv (𝓡 2) 𝓘(ℝ) g₂ z = 0) := by
    intro g₁ g₂ z h
    constructor <;> intro h0
    · have h' := h.symm.mfderiv_eq (I := 𝓡 2) (I' := 𝓘(ℝ))
      rw [h', h0, ContinuousLinearMap.comp_zero]
    · have h' := h.mfderiv_eq (I := 𝓡 2) (I' := 𝓘(ℝ))
      rw [h', h0, ContinuousLinearMap.comp_zero]
  have hf2_morse : IsMorse (𝓡 2) f2 := by
    rw [isMorse_iff]
    refine ⟨hf2_cd, fun z hz => ?_⟩
    have hmf0 : mfderiv (𝓡 2) 𝓘(ℝ) f2 z = 0 := mfderiv_eq_zero_iff_fderiv_comp_extChartAt_symm.2 hz
    have hnot_box : z ∉ U_box := fun h => hno_crit_box z h hmf0
    have hev : f2 =ᶠ[𝓝 z] f₁ := hf2_ev_off z fun h => hnot_box (hK_S_sub h)
    have hmf1 : mfderiv (𝓡 2) 𝓘(ℝ) f₁ z = 0 := (hev_mfderiv_zero hev).1 hmf0
    exact (hf₁.isManifoldNondegenerateCriticalPoint_of_mfderiv_eq_zero hmf1).congr_of_eventuallyEq
      hev.symm
  have hm₁_in_box : m₁ ∈ U_box := ⟨(0, 0), ⟨⟨ha'_neg, htq_pos.trans htq_lt_b'⟩,
    ⟨by linarith, hr'_pos⟩⟩, hΦ_00⟩
  have hcrit_box_eq : ∀ z ∈ U_box, z ∈ criticalPoints (𝓡 2) f₁ → z = m₁ ∨ z = q := by
    rintro z ⟨p, hp, rfl⟩ hcrit
    have hp_Icc : p ∈ Icc a' b' ×ˢ Icc (-r') r' :=
      ⟨Ioo_subset_Icc_self hp.1, Ioo_subset_Icc_self hp.2⟩
    rcases (hbox_crit p hp_Icc).1 (mem_criticalPoints_iff_mfderiv_eq_zero.1 hcrit) with rfl | rfl
    · exact Or.inl hΦ_00
    · exact Or.inr hΦ_tq0
  have hset0 : {z ∈ criticalPoints (𝓡 2) f₁ | manifoldMorseIndex (𝓡 2) f₁ z = 0} =
      insert m₁ {z ∈ criticalPoints (𝓡 2) f2 | manifoldMorseIndex (𝓡 2) f2 z = 0} := by
    ext z
    simp only [mem_ofPred_eq, mem_insert_iff]
    constructor
    · rintro ⟨hz_crit, hz_idx⟩
      by_cases hbox : z ∈ U_box
      · rcases hcrit_box_eq z hbox hz_crit with rfl | rfl
        · exact Or.inl rfl
        · rw [hq1] at hz_idx; omega
      · right
        have hev : f2 =ᶠ[𝓝 z] f₁ := hf2_ev_off z fun h => hbox (hK_S_sub h)
        refine ⟨mem_criticalPoints_iff_mfderiv_eq_zero.2 ?_, ?_⟩
        · exact (hev_mfderiv_zero hev).2 (mem_criticalPoints_iff_mfderiv_eq_zero.1 hz_crit)
        · rw [manifoldMorseIndex_congr_of_eventuallyEq hev]; exact hz_idx
    · rintro (rfl | ⟨hz_crit, hz_idx⟩)
      · exact ⟨mem_criticalPoints_iff_mfderiv_eq_zero.2 hm₁_crit, hm₁_0⟩
      · have hnot_box : z ∉ U_box := fun h =>
          hno_crit_box z h (mem_criticalPoints_iff_mfderiv_eq_zero.1 hz_crit)
        have hev : f2 =ᶠ[𝓝 z] f₁ := hf2_ev_off z fun h => hnot_box (hK_S_sub h)
        refine ⟨mem_criticalPoints_iff_mfderiv_eq_zero.2 ?_, ?_⟩
        · exact (hev_mfderiv_zero hev).1 (mem_criticalPoints_iff_mfderiv_eq_zero.1 hz_crit)
        · rw [← manifoldMorseIndex_congr_of_eventuallyEq hev]; exact hz_idx
  have hm₁_notMem : m₁ ∉ {z ∈ criticalPoints (𝓡 2) f2 | manifoldMorseIndex (𝓡 2) f2 z = 0} :=
    fun h => hno_crit_box m₁ hm₁_in_box (mem_criticalPoints_iff_mfderiv_eq_zero.1 h.1)
  have hcnt0 : criticalCount (𝓡 2) f₁ 0 = criticalCount (𝓡 2) f2 0 + 1 := by
    rw [criticalCount_def, criticalCount_def, hset0, encard_insert_of_notMem hm₁_notMem]
  have hcnt0_toNat : (criticalCount (𝓡 2) f2 0).toNat + 1 = (criticalCount (𝓡 2) f 0).toNat := by
    have h1 := hcnt 0
    rw [hcnt0] at h1
    have hne : criticalCount (𝓡 2) f2 0 ≠ ⊤ := hf2_morse.criticalCount_ne_top 0
    have h2 : (criticalCount (𝓡 2) f2 0 + 1).toNat = (criticalCount (𝓡 2) f2 0).toNat + 1 :=
      ENat.toNat_add hne (by simp)
    rw [← h2, h1]
  have hset2 : {z ∈ criticalPoints (𝓡 2) f2 | manifoldMorseIndex (𝓡 2) f2 z = 2} =
      {z ∈ criticalPoints (𝓡 2) f₁ | manifoldMorseIndex (𝓡 2) f₁ z = 2} := by
    ext z
    simp only [mem_ofPred_eq]
    constructor
    · rintro ⟨hz_crit, hz_idx⟩
      have hnot_box : z ∉ U_box := fun h =>
        hno_crit_box z h (mem_criticalPoints_iff_mfderiv_eq_zero.1 hz_crit)
      have hev : f2 =ᶠ[𝓝 z] f₁ := hf2_ev_off z fun h => hnot_box (hK_S_sub h)
      refine ⟨mem_criticalPoints_iff_mfderiv_eq_zero.2 ?_, ?_⟩
      · exact (hev_mfderiv_zero hev).1 (mem_criticalPoints_iff_mfderiv_eq_zero.1 hz_crit)
      · rw [← manifoldMorseIndex_congr_of_eventuallyEq hev]; exact hz_idx
    · rintro ⟨hz_crit, hz_idx⟩
      have hnot_box : z ∉ U_box := fun hbox => by
        rcases hcrit_box_eq z hbox hz_crit with rfl | rfl
        · rw [hm₁_0] at hz_idx; omega
        · rw [hq1] at hz_idx; omega
      have hev : f2 =ᶠ[𝓝 z] f₁ := hf2_ev_off z fun h => hnot_box (hK_S_sub h)
      refine ⟨mem_criticalPoints_iff_mfderiv_eq_zero.2 ?_, ?_⟩
      · exact (hev_mfderiv_zero hev).2 (mem_criticalPoints_iff_mfderiv_eq_zero.1 hz_crit)
      · rw [manifoldMorseIndex_congr_of_eventuallyEq hev]; exact hz_idx
  have hcnt2 : criticalCount (𝓡 2) f2 2 = criticalCount (𝓡 2) f 2 := by
    rw [← hcnt 2, criticalCount_def, criticalCount_def, hset2]
  exact ⟨f2, hf2_morse, hcnt0_toNat, hcnt2⟩

private theorem exists_isMorse_criticalCount_zero_eq_one
    {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
    [IsManifold (𝓡 2) ∞ S] [T2Space S] [CompactSpace S] [ConnectedSpace S]
    {f : S → ℝ} (hf : IsMorse (𝓡 2) f) :
    ∃ g : S → ℝ, IsMorse (𝓡 2) g ∧
      criticalCount (𝓡 2) g 0 = 1 ∧
      criticalCount (𝓡 2) g 2 = criticalCount (𝓡 2) f 2 := by
  have hind : ∀ n : ℕ, ∀ h : S → ℝ, IsMorse (𝓡 2) h → (criticalCount (𝓡 2) h 0).toNat ≤ n →
      ∃ g : S → ℝ, IsMorse (𝓡 2) g ∧
        criticalCount (𝓡 2) g 0 = 1 ∧
        criticalCount (𝓡 2) g 2 = criticalCount (𝓡 2) h 2 := by
    intro n
    induction n with
    | zero =>
      intro h hh hle
      have hne0 : criticalCount (𝓡 2) h 0 ≠ 0 :=
        criticalCount_zero_ne_zero (hh.contMDiff.of_le (by simp))
      have hnetop : criticalCount (𝓡 2) h 0 ≠ ⊤ := hh.criticalCount_ne_top 0
      have hpos : 0 < (criticalCount (𝓡 2) h 0).toNat :=
        Nat.pos_of_ne_zero fun h0 => hne0 (by rw [← ENat.natCast_toNat hnetop, h0]; rfl)
      omega
    | succ k ih =>
      intro h hh hle
      by_cases h2 : 2 ≤ (criticalCount (𝓡 2) h 0).toNat
      · obtain ⟨h', hh', hdrop, h2eq⟩ := exists_isMorse_cancel_zero_one hh h2
        obtain ⟨g, hg, hg0, hg2⟩ := ih h' hh' (by omega)
        exact ⟨g, hg, hg0, hg2.trans h2eq⟩
      · have hne0 : criticalCount (𝓡 2) h 0 ≠ 0 :=
          criticalCount_zero_ne_zero (hh.contMDiff.of_le (by simp))
        have hnetop : criticalCount (𝓡 2) h 0 ≠ ⊤ := hh.criticalCount_ne_top 0
        have hpos : 0 < (criticalCount (𝓡 2) h 0).toNat :=
          Nat.pos_of_ne_zero fun h0 => hne0 (by rw [← ENat.natCast_toNat hnetop, h0]; rfl)
        have h1 : (criticalCount (𝓡 2) h 0).toNat = 1 := by omega
        refine ⟨h, hh, ?_, rfl⟩
        rw [← ENat.natCast_toNat hnetop, h1]; rfl
  exact hind (criticalCount (𝓡 2) f 0).toNat f hf le_rfl

/-- Every compact connected smooth 2-manifold admitting a Morse function admits a Morse function
with exactly one local minimum (`index 0`) and exactly one local maximum (`index 2`). -/
public theorem exists_isMorse_criticalCount_zero_two_eq_one
    {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
    [IsManifold (𝓡 2) ∞ S] [T2Space S] [CompactSpace S] [ConnectedSpace S]
    {f : S → ℝ} (hf : IsMorse (𝓡 2) f) :
    ∃ g : S → ℝ, IsMorse (𝓡 2) g ∧
      criticalCount (𝓡 2) g 0 = 1 ∧ criticalCount (𝓡 2) g 2 = 1 := by
  obtain ⟨f₁, hf₁, hf₁_0, _⟩ := exists_isMorse_criticalCount_zero_eq_one hf
  obtain ⟨g, hg, hg0, hg2⟩ := exists_isMorse_criticalCount_zero_eq_one hf₁.neg
  have hneg2 : criticalCount (𝓡 2) (-f₁) 2 = 1 := by
    have hfr : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := finrank_euclideanSpace_fin
    have := hf₁.criticalCount_neg (j := 2) (by omega)
    simpa [hfr, hf₁_0] using this
  exact ⟨g, hg, hg0, hg2.trans hneg2⟩

end TauCeti
