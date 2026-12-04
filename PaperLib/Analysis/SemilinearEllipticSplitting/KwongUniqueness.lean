/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.SemilinearEllipticSplitting.KwongWronskian

/-!
# Morse-Index-One Radial Ground-State Uniqueness (Kwong's Theorem)

For all dimensions $N \ge 1$ and superlinear exponents $p > 2$, this module proves uniqueness of
positive decreasing radial ground states $u$ of
$$u''(r) + \frac{N - 1}{r} u'(r) = u(r) - u(r)^{p - 1}, \qquad u(0) = \alpha > 1,\quad u'(0) = 0,$$
among solutions whose linearized variation $\varphi = \partial_\alpha u$ has at most one zero on
$(0, \infty)$.

## Main declarations
* `TauCeti.local_shooting_of_morseOne_shootGround`: local shooting at any Morse-index-one
  ground-state parameter $\alpha \in \mathcal{G}$: $(\alpha - \varepsilon, \alpha) \subseteq$
  $\mathcal{P}$
  and $(\alpha, \alpha + \varepsilon) \subseteq \mathcal{N}_1$.
* `TauCeti.shootGround_unique_of_morseOne`: topological connectedness proof that any two
  Morse-index-one parameters $\alpha_1, \alpha_2 \in \mathcal{G}$ coincide.
* `TauCeti.radialGround_unique_of_morseOne`: uniqueness of $C^2$ positive strictly-decreasing
  Morse-index-one radial ground states on $[0, \infty)$.
-/

public section

open Filter MeasureTheory Set Topology

namespace TauCeti

section KwongUniqueness

/-- Product-rule simplification for `d/dr (r^(N - 1) f(r))` when `f' + ((N - 1)/r) f = rhs`. -/
private lemma hasDerivAt_pow_mul_of_radODE {N : ℕ} (hN : 1 ≤ N) {f : ℝ → ℝ} {r rhs : ℝ}
    (hr : 0 < r) (hf : HasDerivAt f (-(((N : ℝ) - 1) / r) * f r + rhs) r) :
    HasDerivAt (fun s : ℝ ↦ s ^ (N - 1) * f s) (r ^ (N - 1) * rhs) r := by
  have hpow : HasDerivAt (fun s : ℝ ↦ s ^ (N - 1))
      (((N - 1 : ℕ) : ℝ) * r ^ (N - 1 - 1)) r := by
    simpa using hasDerivAt_pow (N - 1) r
  convert hpow.mul hf using 1
  have hcast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by rw [Nat.cast_sub hN, Nat.cast_one]
  rw [hcast]
  rcases N with _ | _ | m
  · omega
  · simp
  · have hsub1 : m + 2 - 1 = m + 1 := rfl
    have hsub2 : m + 1 - 1 = m := rfl
    simp only [hsub1, hsub2]; field_simp [hr.ne']; ring

/-- Small-amplitude threshold `c_small = (1 / (2 (p - 1))) ^ (1 / (p - 2))` below which
`gExtDeriv p t ≥ 1 / 2`. -/
private noncomputable def smallThresh (p : ℝ) : ℝ :=
  (1 / (2 * (p - 1))) ^ (1 / (p - 2))

private lemma smallThresh_pos {p : ℝ} (hp : 2 < p) : 0 < smallThresh p :=
  Real.rpow_pos_of_pos (div_pos zero_lt_one (by linarith)) _

private lemma gExtDeriv_ge_half_of_le_smallThresh {p t : ℝ} (hp : 2 < p)
    (ht0 : 0 ≤ t) (ht : t ≤ smallThresh p) : (1 / 2 : ℝ) ≤ gExtDeriv p t := by
  rw [gExtDeriv_of_nonneg ht0]
  have h1 : t ^ (p - 2) ≤ (smallThresh p) ^ (p - 2) := Real.rpow_le_rpow ht0 ht (by linarith)
  have h2 : (smallThresh p) ^ (p - 2) = 1 / (2 * (p - 1)) := by
    unfold smallThresh
    rw [← Real.rpow_mul (div_nonneg zero_le_one (by linarith)),
      one_div_mul_cancel (by linarith : p - 2 ≠ 0), Real.rpow_one]
  rw [h2] at h1
  have h3 : (p - 1) * t ^ (p - 2) ≤ 1 / 2 := by
    have := mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ p - 1)
    have hmul : (p - 1) * (1 / (2 * (p - 1))) = 1 / 2 := by
      field_simp [show p - 1 ≠ 0 by linarith]
    linarith
  linarith

private lemma gExt_sub_ge_half_of_le_smallThresh {p a b : ℝ} (hp : 2 < p)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ smallThresh p) :
    (1 / 2) * (b - a) ≤ gExt p b - gExt p a := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  · have hmvt := exists_hasDerivAt_eq_slope (gExt p) (gExtDeriv p) hlt
      (continuous_gExt hp).continuousOn (fun x _ ↦ hasDerivAt_gExt hp x)
    obtain ⟨c, hc, hslope⟩ := hmvt
    have hge := gExtDeriv_ge_half_of_le_smallThresh hp (ha.trans hc.1.le) (hc.2.le.trans hb)
    have hne : b - a ≠ 0 := sub_ne_zero.mpr hlt.ne'
    have heq : gExt p b - gExt p a = gExtDeriv p c * (b - a) := by
      field_simp [hne] at hslope
      linarith
    nlinarith

/-- Comparison principle in the small-amplitude region `[0, smallThresh p]`: if `u₁ > u₂` and
`u₁' > u₂'` at `R > 0`, and `0 ≤ u₂ ≤ u₁ ≤ smallThresh p` on `[R, T]`,
then `u₁ - u₂` stays strictly increasing and `≥ u₁ R - u₂ R > 0` on all of `[R, T]`. -/
private lemma radU_sub_pos_on_Icc {N : ℕ} (hN : 1 ≤ N) {p α₁ α₂ R T : ℝ} (hp : 2 < p)
    (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂) (hR : 0 < R) (hRT : R ≤ T)
    (hinit_u : radU N hN hp α₂ R < radU N hN hp α₁ R)
    (hinit_v : radV N hN hp α₂ R < radV N hN hp α₁ R)
    (hbound : ∀ r ∈ Icc R T,
      0 ≤ radU N hN hp α₂ r ∧ radU N hN hp α₁ r ≤ smallThresh p) :
    ∀ r ∈ Icc R T, radU N hN hp α₁ R - radU N hN hp α₂ R ≤
      radU N hN hp α₁ r - radU N hN hp α₂ r ∧
        radV N hN hp α₂ r < radV N hN hp α₁ r := by
  have hu₁ := radU_spec hN hp hα₁
  have hu₂ := radU_spec hN hp hα₂
  set h : ℝ → ℝ := fun r ↦ radU N hN hp α₁ r - radU N hN hp α₂ r
  set h' : ℝ → ℝ := fun r ↦ radV N hN hp α₁ r - radV N hN hp α₂ r
  have hh_deriv : ∀ r : ℝ, 0 < r → HasDerivAt h (h' r) r := fun r hr ↦
    (hu₁.2.2.2.2.2.1 r hr).sub (hu₂.2.2.2.2.2.1 r hr)
  have hrN_deriv : ∀ r : ℝ, 0 < r →
      HasDerivAt (fun s : ℝ ↦ s ^ (N - 1) * h' s)
        (r ^ (N - 1) * (gExt p (radU N hN hp α₁ r) - gExt p (radU N hN hp α₂ r))) r :=
    fun r hr ↦
    hasDerivAt_pow_mul_of_radODE hN hr (by
      convert (hu₁.2.2.2.2.2.2 r hr).sub (hu₂.2.2.2.2.2.2 r hr) using 1; dsimp only [h']; ring)
  have hh'_pos : ∀ r ∈ Icc R T, 0 < h' r := by
    by_contra hnot; push Not at hnot
    obtain ⟨r₁, hr₁, hle1⟩ := hnot
    set S : Set ℝ := {r : ℝ | r ∈ Icc R T ∧ h' r ≤ 0}
    have hS_ne : S.Nonempty := ⟨r₁, hr₁, hle1⟩
    have hS_bdd : BddBelow S := ⟨R, fun r hr ↦ hr.1.1⟩
    have hS_closed : IsClosed S :=
      isClosed_Icc.inter (isClosed_le (hu₁.2.2.2.1.sub hu₂.2.2.2.1) continuous_const)
    set r₀ : ℝ := sInf S
    have hr₀_mem : r₀ ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
    have hr₀_gt : R < r₀ := by
      rcases eq_or_lt_of_le hr₀_mem.1.1 with h0 | hgt
      · have : 0 < h' R := sub_pos.mpr hinit_v
        linarith [hr₀_mem.2, h0 ▸ this]
      · exact hgt
    have hh'_before : ∀ r ∈ Ico R r₀, 0 < h' r := fun r hr ↦ by
      by_contra hle; push Not at hle
      have hle' : r₀ ≤ r := csInf_le hS_bdd ⟨⟨hr.1, hr.2.le.trans hr₀_mem.1.2⟩, hle⟩
      linarith [hr.2]
    have hh'_r₀ : h' r₀ = 0 := by
      have hge : 0 ≤ h' r₀ := by
        have hten : Tendsto h' (𝓝[<] r₀) (𝓝 (h' r₀)) :=
          (hu₁.2.2.2.1.sub hu₂.2.2.2.1).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        refine ge_of_tendsto hten ?_
        filter_upwards [Ioo_mem_nhdsLT hr₀_gt] with r hr
        exact (hh'_before r ⟨hr.1.le, hr.2⟩).le
      linarith [hr₀_mem.2]
    have hh_mono : MonotoneOn h (Icc R r₀) :=
      monotoneOn_of_deriv_nonneg (convex_Icc R r₀) (hu₁.2.2.1.sub hu₂.2.2.1).continuousOn
        (fun r hr ↦ by
          rw [interior_Icc] at hr
          exact (hh_deriv r (lt_trans hR hr.1)).differentiableAt.differentiableWithinAt)
        (fun r hr ↦ by
          rw [interior_Icc] at hr
          rw [(hh_deriv r (lt_trans hR hr.1)).deriv]
          exact (hh'_before r ⟨hr.1.le, hr.2⟩).le)
    have hrN_mono : MonotoneOn (fun s : ℝ ↦ s ^ (N - 1) * h' s) (Icc R r₀) :=
      monotoneOn_of_deriv_nonneg (convex_Icc R r₀)
        ((continuous_id.pow (N - 1)).mul (hu₁.2.2.2.1.sub hu₂.2.2.2.1)).continuousOn
        (fun r hr ↦ by
          rw [interior_Icc] at hr
          exact (hrN_deriv r (lt_trans hR hr.1)).differentiableAt.differentiableWithinAt)
        (fun r hr ↦ by
          rw [interior_Icc] at hr
          rw [(hrN_deriv r (lt_trans hR hr.1)).deriv]
          have hhr : h R ≤ h r := hh_mono ⟨le_rfl, hr₀_gt.le⟩ ⟨hr.1.le, hr.2.le⟩ hr.1.le
          have hb := hbound r ⟨hr.1.le, hr.2.le.trans hr₀_mem.1.2⟩
          have hg := gExt_sub_ge_half_of_le_smallThresh hp hb.1 (by dsimp only [h] at hhr; linarith)
            hb.2
          exact mul_nonneg (pow_nonneg (lt_trans hR hr.1).le _)
            (by dsimp only [h] at hhr; linarith))
    have hge := hrN_mono ⟨le_rfl, hr₀_gt.le⟩ ⟨hr₀_gt.le, le_rfl⟩ hr₀_gt.le
    dsimp only at hge
    rw [hh'_r₀, mul_zero] at hge
    have hpos_R : 0 < R ^ (N - 1) * h' R := mul_pos (pow_pos hR _) (sub_pos.mpr hinit_v)
    linarith
  have hh_mono : MonotoneOn h (Icc R T) :=
    monotoneOn_of_deriv_nonneg (convex_Icc R T) (hu₁.2.2.1.sub hu₂.2.2.1).continuousOn
      (fun r hr ↦ by
        rw [interior_Icc] at hr
        exact (hh_deriv r (lt_trans hR hr.1)).differentiableAt.differentiableWithinAt)
      (fun r hr ↦ by
        rw [interior_Icc] at hr
        rw [(hh_deriv r (lt_trans hR hr.1)).deriv]
        exact (hh'_pos r ⟨hr.1.le, hr.2.le⟩).le)
  intro r hr
  exact ⟨hh_mono ⟨le_rfl, hRT⟩ hr hr.1, sub_pos.mp (hh'_pos r hr)⟩

/-- Sign preservation for `radPhi β` in the small-amplitude region `[0, smallThresh p]`: if
`radPhi β R < 0`, `radPhi' β R < 0` at `R > 0`, and `0 ≤ radU β ≤ smallThresh p` on `[R, T]`,
then `radPhi β ≤ radPhi β R < 0` and `radPhi' β < 0` on all of `[R, T]`. -/
private lemma radPhi_neg_on_Icc_of_small_radU {N : ℕ} (hN : 1 ≤ N) {p β R T : ℝ} (hp : 2 < p)
    (hβ : 0 ≤ β) (hR : 0 < R) (hRT : R ≤ T)
    (hφR : radPhi N hN hp β R < 0) (hφ'R : radPhi' N hN hp β R < 0)
    (hbound : ∀ r ∈ Icc R T, 0 ≤ radU N hN hp β r ∧ radU N hN hp β r ≤ smallThresh p) :
    ∀ r ∈ Icc R T,
      radPhi N hN hp β r ≤ radPhi N hN hp β R ∧ radPhi' N hN hp β r < 0 := by
  have hφ := radPhi_spec hN hp hβ
  have hrN_deriv : ∀ r : ℝ, 0 < r →
      HasDerivAt (fun s : ℝ ↦ s ^ (N - 1) * radPhi' N hN hp β s)
        (r ^ (N - 1) * gExtDeriv p (radU N hN hp β r) * radPhi N hN hp β r) r := fun r hr ↦ by
    simpa only [mul_assoc] using hasDerivAt_pow_mul_of_radODE hN hr (hφ.2.2.2.2.2 r hr)
  have hφ'_neg : ∀ r ∈ Icc R T, radPhi' N hN hp β r < 0 := by
    by_contra hnot; push Not at hnot
    obtain ⟨r₁, hr₁, hge1⟩ := hnot
    set S : Set ℝ := {r : ℝ | r ∈ Icc R T ∧ 0 ≤ radPhi' N hN hp β r}
    have hS_ne : S.Nonempty := ⟨r₁, hr₁, hge1⟩
    have hS_bdd : BddBelow S := ⟨R, fun r hr ↦ hr.1.1⟩
    have hS_closed : IsClosed S := isClosed_Icc.inter (isClosed_le continuous_const hφ.2.2.2.1)
    set r₀ : ℝ := sInf S
    have hr₀_mem : r₀ ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
    have hr₀_gt : R < r₀ := by
      rcases eq_or_lt_of_le hr₀_mem.1.1 with h0 | hgt
      · linarith [hr₀_mem.2, h0 ▸ hφ'R]
      · exact hgt
    have hφ'_before : ∀ r ∈ Ico R r₀, radPhi' N hN hp β r < 0 := fun r hr ↦ by
      by_contra hge; push Not at hge
      have hle' : r₀ ≤ r := csInf_le hS_bdd ⟨⟨hr.1, hr.2.le.trans hr₀_mem.1.2⟩, hge⟩
      linarith [hr.2]
    have hφ'_r₀ : radPhi' N hN hp β r₀ = 0 := by
      have hle : radPhi' N hN hp β r₀ ≤ 0 := by
        have hten : Tendsto (radPhi' N hN hp β) (𝓝[<] r₀) (𝓝 (radPhi' N hN hp β r₀)) :=
          hφ.2.2.2.1.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        refine le_of_tendsto hten ?_
        filter_upwards [Ioo_mem_nhdsLT hr₀_gt] with r hr
        exact (hφ'_before r ⟨hr.1.le, hr.2⟩).le
      linarith [hr₀_mem.2]
    have hφ_anti : AntitoneOn (radPhi N hN hp β) (Icc R r₀) :=
      antitoneOn_of_deriv_nonpos (convex_Icc R r₀) hφ.2.2.1.continuousOn
        (fun r hr ↦ by
          rw [interior_Icc] at hr
          exact (hφ.2.2.2.2.1 r (lt_trans hR hr.1)).differentiableAt.differentiableWithinAt)
        (fun r hr ↦ by
          rw [interior_Icc] at hr
          rw [(hφ.2.2.2.2.1 r (lt_trans hR hr.1)).deriv]
          exact (hφ'_before r ⟨hr.1.le, hr.2⟩).le)
    have hrN_anti : AntitoneOn (fun s : ℝ ↦ s ^ (N - 1) * radPhi' N hN hp β s) (Icc R r₀) :=
      antitoneOn_of_deriv_nonpos (convex_Icc R r₀)
        ((continuous_id.pow (N - 1)).mul hφ.2.2.2.1).continuousOn
        (fun r hr ↦ by
          rw [interior_Icc] at hr
          exact (hrN_deriv r (lt_trans hR hr.1)).differentiableAt.differentiableWithinAt)
        (fun r hr ↦ by
          rw [interior_Icc] at hr
          rw [(hrN_deriv r (lt_trans hR hr.1)).deriv]
          have hφr : radPhi N hN hp β r ≤ radPhi N hN hp β R :=
            hφ_anti ⟨le_rfl, hr₀_gt.le⟩ ⟨hr.1.le, hr.2.le⟩ hr.1.le
          have hb := hbound r ⟨hr.1.le, hr.2.le.trans hr₀_mem.1.2⟩
          have hgd := gExtDeriv_ge_half_of_le_smallThresh hp hb.1 hb.2
          exact mul_nonpos_of_nonneg_of_nonpos
            (mul_nonneg (pow_nonneg (lt_trans hR hr.1).le _) (by linarith)) (by linarith))
    have hle := hrN_anti ⟨le_rfl, hr₀_gt.le⟩ ⟨hr₀_gt.le, le_rfl⟩ hr₀_gt.le
    dsimp only at hle
    rw [hφ'_r₀, mul_zero] at hle
    have hneg_R : R ^ (N - 1) * radPhi' N hN hp β R < 0 :=
      mul_neg_of_pos_of_neg (pow_pos hR _) hφ'R
    linarith
  have hφ_anti : AntitoneOn (radPhi N hN hp β) (Icc R T) :=
    antitoneOn_of_deriv_nonpos (convex_Icc R T) hφ.2.2.1.continuousOn
      (fun r hr ↦ by
        rw [interior_Icc] at hr
        exact (hφ.2.2.2.2.1 r (lt_trans hR hr.1)).differentiableAt.differentiableWithinAt)
      (fun r hr ↦ by
        rw [interior_Icc] at hr
        rw [(hφ.2.2.2.2.1 r (lt_trans hR hr.1)).deriv]
        exact (hφ'_neg r ⟨hr.1.le, hr.2.le⟩).le)
  intro r hr
  exact ⟨hφ_anti ⟨le_rfl, hRT⟩ hr hr.1, hφ'_neg r hr⟩

/-- Under the Morse-index-one assumption for `α ∈ 𝒢`, there exists an arbitrarily large `R ≥ R₀`
at which `radPhi' α R < 0`. -/
private lemma exists_large_R_radPhi'_neg_of_morseOne {N : ℕ} (hN : 1 ≤ N) {p α τ₁ R₀ : ℝ}
    (hp : 2 < p) (hα : α ∈ shootGround N hN hp) (hτ₁ : 0 < τ₁)
    (hφ_pos : ∀ r ∈ Ico 0 τ₁, 0 < radPhi N hN hp α r) (hφ_τ : radPhi N hN hp α τ₁ = 0)
    (hφ_neg_after : ∀ r : ℝ, τ₁ < r → radPhi N hN hp α r < 0)
    (hR₀_ge1 : 1 ≤ R₀) (hR₀_gtτ : τ₁ < R₀)
    (hu_small_R₀ : ∀ r : ℝ, R₀ ≤ r → 2 * radU N hN hp α r ≤ smallThresh p) :
    ∃ R : ℝ, R₀ ≤ R ∧ radPhi' N hN hp α R < 0 := by
  have hu := radU_spec hN hp (by linarith [hα.1] : 0 ≤ α)
  have hφ := radPhi_spec hN hp (by linarith [hα.1] : 0 ≤ α)
  obtain ⟨_, C_dec, hC_dec_pos, hdec⟩ := radU_exp_decay_of_mem_shootGround hN hp hα
  by_contra hnot; push Not at hnot
  set k₁ : ℝ := -(τ₁ * radV N hN hp α τ₁) / radU N hN hp α τ₁
  set Wk : ℝ → ℝ := radWronskian N (kwongV N hN hp α k₁) (kwongV' N hN hp α k₁)
    (radPhi N hN hp α) (radPhi' N hN hp α)
  have hWk_neg : ∀ r : ℝ, R₀ ≤ r → Wk r ≤ Wk R₀ ∧ Wk R₀ < 0 := fun r hr ↦ by
    have hst := kwong_wronskian_strictAnti hN hp hα.1 hτ₁ (by linarith : τ₁ < r + 1)
      (fun t ht ↦ by
        rcases eq_or_lt_of_le ht.1 with rfl | htp
        · rw [hu.1]; linarith [hα.1]
        · exact (hα.2 t htp).1)
      (hα.2 (r + 1) (by linarith)).1.le
      (fun t ht ↦ (hα.2 t ht.1).2) hφ_pos hφ_τ
      (fun t ht ↦ hφ_neg_after t ht.1)
    have h1 : Wk r ≤ Wk R₀ :=
      hst.2.antitoneOn ⟨hR₀_gtτ.le, by linarith⟩
        ⟨hR₀_gtτ.le.trans hr, by linarith⟩ hr
    have h2 : Wk R₀ < Wk τ₁ :=
      hst.2 ⟨le_rfl, by linarith⟩ ⟨hR₀_gtτ.le, by linarith⟩ hR₀_gtτ
    exact ⟨h1, by linarith [hst.1]⟩
  have hφ_mono : MonotoneOn (radPhi N hN hp α) (Ici R₀) :=
    monotoneOn_of_deriv_nonneg (convex_Ici R₀) hφ.2.2.1.continuousOn
      (fun r hr ↦ by
        rw [interior_Ici] at hr
        have hr_pos : 0 < r := by linarith [hR₀_ge1, hr.out]
        exact (hφ.2.2.2.2.1 r hr_pos).differentiableAt.differentiableWithinAt)
      (fun r hr ↦ by
        rw [interior_Ici] at hr
        rw [(hφ.2.2.2.2.1 r (by linarith [hR₀_ge1, hr.out])).deriv]
        exact hnot r hr.out.le)
  have hrN_φ'_deriv : ∀ r : ℝ, 0 < r →
      HasDerivAt (fun s : ℝ ↦ s ^ (N - 1) * radPhi' N hN hp α s)
        (r ^ (N - 1) * gExtDeriv p (radU N hN hp α r) * radPhi N hN hp α r) r := fun r hr ↦ by
    simpa only [mul_assoc] using hasDerivAt_pow_mul_of_radODE hN hr (hφ.2.2.2.2.2 r hr)
  have hrN_φ'_anti :
      AntitoneOn (fun s : ℝ ↦ s ^ (N - 1) * radPhi' N hN hp α s) (Ici R₀) :=
    antitoneOn_of_deriv_nonpos (convex_Ici R₀)
      ((continuous_id.pow (N - 1)).mul hφ.2.2.2.1).continuousOn
      (fun r hr ↦ by
        rw [interior_Ici] at hr
        exact (hrN_φ'_deriv r
          (by linarith [hR₀_ge1, hr.out])).differentiableAt.differentiableWithinAt)
      (fun r hr ↦ by
        rw [interior_Ici] at hr
        have hr_pos : 0 < r := by linarith [hR₀_ge1, hr.out]
        rw [(hrN_φ'_deriv r hr_pos).deriv]
        have hgd := gExtDeriv_ge_half_of_le_smallThresh hp (hα.2 r hr_pos).1.le
          (by linarith [hu_small_R₀ r hr.out.le, (hα.2 r hr_pos).1])
        exact mul_nonpos_of_nonneg_of_nonpos
          (mul_nonneg (pow_nonneg hr_pos.le _) (by linarith))
          (hφ_neg_after r (lt_trans hR₀_gtτ hr.out)).le)
  set B₁ : ℝ := -radPhi N hN hp α R₀
  set B₂ : ℝ := R₀ ^ (N - 1) * radPhi' N hN hp α R₀
  set A_k : ℝ := (|k₁ + 2 - (N : ℝ)| + 2) * C_dec * B₁ + (1 + |k₁|) * C_dec * B₂
  have hWk_bound : ∀ r : ℝ, R₀ ≤ r → |Wk r| ≤ A_k * r ^ N * Real.exp (-r / 2) :=
    fun r hr ↦ by
    have hr1 : 1 ≤ r := hR₀_ge1.trans hr
    have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one hr1
    have hdu := hdec r hr1
    have hu_nn : 0 ≤ radU N hN hp α r := (hα.2 r hr_pos).1.le
    have hE_nn : 0 ≤ C_dec * Real.exp (-r / 2) := by positivity
    have hg_le : |gExt p (radU N hN hp α r)| ≤ 2 * C_dec * Real.exp (-r / 2) := by
      rw [gExt_of_nonneg hu_nn]
      have hu_le1 : radU N hN hp α r ≤ 1 := by
        have hs : smallThresh p ≤ 1 := by
          unfold smallThresh
          exact Real.rpow_le_one (div_nonneg zero_le_one (by linarith))
            (by rw [div_le_one (by linarith)]; linarith) (by positivity)
        linarith [hu_small_R₀ r hr]
      have hup_le : (radU N hN hp α r) ^ (p - 1) ≤ radU N hN hp α r := by
        have h1 : (radU N hN hp α r) ^ (p - 1) ≤ (radU N hN hp α r) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge (hα.2 r hr_pos).1 hu_le1 (by linarith)
        simpa using h1
      have habs : |radU N hN hp α r - (radU N hN hp α r) ^ (p - 1)| ≤ radU N hN hp α r := by
        rw [abs_of_nonneg (by linarith)]; linarith [Real.rpow_nonneg hu_nn (p - 1)]
      linarith [hdu.1]
    have hvk_le :
        |kwongV N hN hp α k₁ r| ≤ (1 + |k₁|) * C_dec * r ^ N * Real.exp (-r / 2) := by
      rw [kwongV_def]
      have hr_le_rN : r ≤ r ^ N := le_self_pow₀ hr1 (by omega)
      have h1_le_rN : 1 ≤ r ^ N := one_le_pow₀ hr1
      calc |r * radV N hN hp α r + k₁ * radU N hN hp α r|
          ≤ r * |radV N hN hp α r| + |k₁| * |radU N hN hp α r| := by
            simpa [abs_mul, abs_of_pos hr_pos] using
              abs_add_le (r * radV N hN hp α r) (k₁ * radU N hN hp α r)
        _ ≤ r * (C_dec * Real.exp (-r / 2)) + |k₁| * (C_dec * Real.exp (-r / 2)) := by
            rw [abs_of_nonneg hu_nn]
            exact add_le_add (mul_le_mul_of_nonneg_left hdu.2 hr_pos.le)
              (mul_le_mul_of_nonneg_left hdu.1 (abs_nonneg k₁))
        _ ≤ r ^ N * (C_dec * Real.exp (-r / 2)) +
              |k₁| * r ^ N * (C_dec * Real.exp (-r / 2)) := by
            refine add_le_add (mul_le_mul_of_nonneg_right hr_le_rN hE_nn) ?_
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hE_nn h1_le_rN) (abs_nonneg k₁)
        _ = (1 + |k₁|) * C_dec * r ^ N * Real.exp (-r / 2) := by ring
    have hvk'_le : r ^ (N - 1) * |kwongV' N hN hp α k₁ r| ≤
        (|k₁ + 2 - (N : ℝ)| + 2) * C_dec * r ^ N * Real.exp (-r / 2) := by
      have hrN1_le : r ^ (N - 1) ≤ r ^ N := pow_le_pow_right₀ hr1 (Nat.sub_le N 1)
      have hrN1_mul : r ^ (N - 1) * r = r ^ N := by
        rw [← pow_succ, Nat.sub_add_cancel hN]
      have habs_v' : |kwongV' N hN hp α k₁ r| ≤
          |k₁ + 2 - (N : ℝ)| * |radV N hN hp α r| + r * |gExt p (radU N hN hp α r)| := by
        rw [kwongV'_def, show 2 - (N : ℝ) + k₁ = k₁ + 2 - (N : ℝ) by ring]
        simpa [abs_mul, abs_of_pos hr_pos] using
          abs_add_le ((k₁ + 2 - (N : ℝ)) * radV N hN hp α r) (r * gExt p (radU N hN hp α r))
      calc r ^ (N - 1) * |kwongV' N hN hp α k₁ r|
          ≤ r ^ (N - 1) * (|k₁ + 2 - (N : ℝ)| * (C_dec * Real.exp (-r / 2)) +
              r * (2 * C_dec * Real.exp (-r / 2))) :=
            mul_le_mul_of_nonneg_left
              (habs_v'.trans (add_le_add
                (mul_le_mul_of_nonneg_left hdu.2 (abs_nonneg _))
                (mul_le_mul_of_nonneg_left hg_le hr_pos.le))) (pow_nonneg hr_pos.le _)
        _ = |k₁ + 2 - (N : ℝ)| * r ^ (N - 1) * (C_dec * Real.exp (-r / 2)) +
              2 * (r ^ (N - 1) * r) * (C_dec * Real.exp (-r / 2)) := by ring
        _ ≤ |k₁ + 2 - (N : ℝ)| * r ^ N * (C_dec * Real.exp (-r / 2)) +
              2 * r ^ N * (C_dec * Real.exp (-r / 2)) := by
            rw [hrN1_mul]
            exact add_le_add
              (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hrN1_le (abs_nonneg _)) hE_nn) le_rfl
        _ = (|k₁ + 2 - (N : ℝ)| + 2) * C_dec * r ^ N * Real.exp (-r / 2) := by ring
    have hφ_abs : |radPhi N hN hp α r| ≤ B₁ := by
      rw [abs_of_neg (hφ_neg_after r (lt_of_lt_of_le hR₀_gtτ hr))]
      have := hφ_mono le_rfl hr hr
      dsimp only [B₁]; linarith
    have hrN_φ'_abs : |r ^ (N - 1) * radPhi' N hN hp α r| ≤ B₂ := by
      rw [abs_of_nonneg (mul_nonneg (pow_nonneg hr_pos.le _) (hnot r hr))]
      exact hrN_φ'_anti le_rfl hr hr
    have hWk_eq : Wk r =
        (r ^ (N - 1) * kwongV' N hN hp α k₁ r) * radPhi N hN hp α r -
        kwongV N hN hp α k₁ r * (r ^ (N - 1) * radPhi' N hN hp α r) := by
      dsimp only [Wk]; rw [radWronskian_def]; ring
    rw [hWk_eq]
    have hB₁_nn : 0 ≤ B₁ := by dsimp only [B₁]; linarith [hφ_neg_after R₀ hR₀_gtτ]
    have hB₂_nn : 0 ≤ B₂ := mul_nonneg (pow_nonneg (by linarith) _) (hnot R₀ le_rfl)
    calc |(r ^ (N - 1) * kwongV' N hN hp α k₁ r) * radPhi N hN hp α r -
            kwongV N hN hp α k₁ r * (r ^ (N - 1) * radPhi' N hN hp α r)|
        ≤ |(r ^ (N - 1) * kwongV' N hN hp α k₁ r) * radPhi N hN hp α r| +
            |kwongV N hN hp α k₁ r * (r ^ (N - 1) * radPhi' N hN hp α r)| := abs_sub _ _
      _ = (r ^ (N - 1) * |kwongV' N hN hp α k₁ r|) * |radPhi N hN hp α r| +
            |kwongV N hN hp α k₁ r| * |r ^ (N - 1) * radPhi' N hN hp α r| := by
          rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hr_pos.le _)]
      _ ≤ ((|k₁ + 2 - (N : ℝ)| + 2) * C_dec * r ^ N * Real.exp (-r / 2)) * B₁ +
            ((1 + |k₁|) * C_dec * r ^ N * Real.exp (-r / 2)) * B₂ :=
          add_le_add
            (mul_le_mul hvk'_le hφ_abs (abs_nonneg _) (by positivity))
            (mul_le_mul hvk_le hrN_φ'_abs (abs_nonneg _) (by positivity))
      _ = A_k * r ^ N * Real.exp (-r / 2) := by dsimp only [A_k]; ring
  have hten_0 : Tendsto (fun r : ℝ ↦ A_k * r ^ N * Real.exp (-r / 2)) atTop (𝓝 0) := by
    have hbase := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero N
    have hcomp := hbase.comp (tendsto_id.atTop_div_const zero_lt_two)
    have hmul := hcomp.const_mul (A_k * (2 : ℝ) ^ N)
    rw [mul_zero] at hmul
    refine hmul.congr fun r ↦ ?_
    simp only [Function.comp_apply, id_eq, div_pow, neg_div]
    have h2 : (2 : ℝ) ^ N ≠ 0 := by positivity
    field_simp [h2]
  have hWkR0_neg : Wk R₀ < 0 := (hWk_neg R₀ le_rfl).2
  have hev := hten_0.eventually (Iio_mem_nhds (show (0 : ℝ) < -Wk R₀ by linarith))
  rw [eventually_atTop] at hev
  obtain ⟨R₂, hR₂⟩ := hev
  set r : ℝ := max R₀ R₂
  have h1 := (hWk_neg r (le_max_left _ _)).1
  have h2 := hWk_bound r (le_max_left _ _)
  have h3 := hR₂ r (le_max_right _ _)
  have h4 := (abs_le.mp h2).1
  linarith

/-- If `α ∈ 𝒢`, `R ≥ 1`, and a shooting parameter `β > 1` satisfies
`u(α, R) < u(β, R) ≤ smallThresh p` and `v(α, R) < v(β, R)`, then `β ∉ 𝒢`. -/
private lemma not_mem_shootGround_of_above_at_R {N : ℕ} (hN : 1 ≤ N) {p α β R : ℝ} (hp : 2 < p)
    (hα : α ∈ shootGround N hN hp) (hβ_gt1 : 1 < β) (hR_ge1 : 1 ≤ R)
    (hdiff_u : radU N hN hp α R < radU N hN hp β R)
    (hdiff_v : radV N hN hp α R < radV N hN hp β R)
    (huβ_R_small : radU N hN hp β R ≤ smallThresh p) :
    β ∉ shootGround N hN hp := by
  intro hgr
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR_ge1
  have hu := radU_spec hN hp (by linarith [hα.1] : 0 ≤ α)
  have huβ := radU_spec hN hp (by linarith : 0 ≤ β)
  obtain ⟨_, C_dec, hC_dec_pos, hdec⟩ := radU_exp_decay_of_mem_shootGround hN hp hα
  have huβ_anti : AntitoneOn (radU N hN hp β) (Ici R) :=
    antitoneOn_of_deriv_nonpos (convex_Ici R) huβ.2.2.1.continuousOn
      (fun r hr ↦ by
        rw [interior_Ici] at hr
        exact (huβ.2.2.2.2.2.1 r
          (lt_trans hR_pos hr.out)).differentiableAt.differentiableWithinAt)
      (fun r hr ↦ by
        rw [interior_Ici] at hr
        rw [(huβ.2.2.2.2.2.1 r (lt_trans hR_pos hr.out)).deriv]
        exact (hgr.2 r (lt_trans hR_pos hr.out)).2.le)
  have hcomp_all : ∀ r : ℝ, R ≤ r →
      radU N hN hp β R - radU N hN hp α R ≤ radU N hN hp β r - radU N hN hp α r :=
    fun r hr ↦
    (radU_sub_pos_on_Icc hN hp (by linarith) (by linarith [hα.1]) hR_pos hr hdiff_u hdiff_v
      (fun t ht ↦ ⟨(hα.2 t (lt_of_lt_of_le hR_pos ht.1)).1.le,
        (huβ_anti le_rfl ht.1 ht.1).trans huβ_R_small⟩) r ⟨hr, le_rfl⟩).1
  set c₀ : ℝ := (radU N hN hp β R - radU N hN hp α R) / 2
  have hc₀ : 0 < c₀ := half_pos (sub_pos.mpr hdiff_u)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  set r_big : ℝ := max (2 * R) (4 * (N : ℝ) * C_dec / c₀ + 1)
  have hr_ge_2R : 2 * R ≤ r_big := le_max_left _ _
  have hr_ge_R : R ≤ r_big := by linarith
  have hr_pos : 0 < r_big := by linarith
  have hrN_deriv : ∀ t : ℝ, 0 < t →
      HasDerivAt (fun s : ℝ ↦ s ^ (N - 1) * (radV N hN hp β s - radV N hN hp α s))
        (t ^ (N - 1) * (gExt p (radU N hN hp β t) - gExt p (radU N hN hp α t))) t :=
    fun t ht ↦ hasDerivAt_pow_mul_of_radODE hN ht (by
      convert (huβ.2.2.2.2.2.2 t ht).sub (hu.2.2.2.2.2.2 t ht) using 1; ring)
  have hg_cont : Continuous
      (fun t : ℝ ↦ t ^ (N - 1) *
        (gExt p (radU N hN hp β t) - gExt p (radU N hN hp α t))) :=
    (continuous_id.pow (N - 1)).mul
      (((continuous_gExt hp).comp huβ.2.2.1).sub ((continuous_gExt hp).comp hu.2.2.1))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr_ge_R
    (((continuous_id.pow (N - 1)).mul (huβ.2.2.2.1.sub hu.2.2.2.1)).continuousOn)
    (fun t ht ↦ hrN_deriv t (lt_trans hR_pos ht.1))
    (hg_cont.continuousOn.intervalIntegrable_of_Icc hr_ge_R)
  have hint_ge : ∫ t in R..r_big, t ^ (N - 1) * c₀ ≤
      ∫ t in R..r_big, t ^ (N - 1) *
        (gExt p (radU N hN hp β t) - gExt p (radU N hN hp α t)) :=
    intervalIntegral.integral_mono_on hr_ge_R
      (((continuous_id.pow (N - 1)).mul continuous_const).intervalIntegrable _ _)
      (hg_cont.intervalIntegrable _ _) fun t ht ↦ by
        have hct := hcomp_all t ht.1
        have hg := gExt_sub_ge_half_of_le_smallThresh hp
          (hα.2 t (lt_of_lt_of_le hR_pos ht.1)).1.le (by linarith)
          ((huβ_anti le_rfl ht.1 ht.1).trans huβ_R_small)
        exact mul_le_mul_of_nonneg_left (by dsimp only [c₀]; linarith)
          (pow_nonneg (hR_pos.le.trans ht.1) _)
  have heval : ∫ t in R..r_big, t ^ (N - 1) * c₀ = c₀ * (r_big ^ N - R ^ N) / (N : ℝ) := by
    rw [intervalIntegral.integral_mul_const, integral_pow]
    have hN_eq : N - 1 + 1 = N := Nat.sub_add_cancel hN
    have hN_cast : ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ) := by
      rw [Nat.cast_sub hN, Nat.cast_one]; ring
    rw [hN_eq, hN_cast]; ring
  rw [heval, hftc] at hint_ge
  simp only [Pi.mul_apply, Pi.pow_apply, Pi.sub_apply, id_eq] at hint_ge
  have hR_pow_le : R ^ N ≤ r_big ^ N / 2 := by
    have h1 : R ^ N ≤ (r_big / 2) ^ N := pow_le_pow_left₀ hR_pos.le (by linarith) N
    rw [div_pow] at h1
    have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ N := by
      have : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ N := pow_le_pow_right₀ (by norm_num) hN
      simpa using this
    exact h1.trans (div_le_div_of_nonneg_left (pow_nonneg hr_pos.le N) zero_lt_two h2)
  have hv_diff_ge : c₀ * r_big / (2 * (N : ℝ)) ≤
      radV N hN hp β r_big - radV N hN hp α r_big := by
    have h1 : c₀ * r_big ^ N / (2 * (N : ℝ)) ≤
        r_big ^ (N - 1) * (radV N hN hp β r_big - radV N hN hp α r_big) := by
      have hinit_pos : 0 < R ^ (N - 1) * (radV N hN hp β R - radV N hN hp α R) :=
        mul_pos (pow_pos hR_pos _) (sub_pos.mpr hdiff_v)
      have h2 : c₀ * r_big ^ N / (2 * (N : ℝ)) ≤ c₀ * (r_big ^ N - R ^ N) / (N : ℝ) := by
        have hnum : c₀ * (r_big ^ N / 2) ≤ c₀ * (r_big ^ N - R ^ N) :=
          mul_le_mul_of_nonneg_left (by linarith) hc₀.le
        have h3 := div_le_div_of_nonneg_right hnum hN_pos.le
        have heq : c₀ * (r_big ^ N / 2) / (N : ℝ) = c₀ * r_big ^ N / (2 * (N : ℝ)) := by ring
        linarith
      linarith
    have hpow_split : r_big ^ N = r_big ^ (N - 1) * r_big := by
      rw [← pow_succ, Nat.sub_add_cancel hN]
    rw [hpow_split] at h1
    have hfactor : c₀ * (r_big ^ (N - 1) * r_big) / (2 * (N : ℝ)) =
        r_big ^ (N - 1) * (c₀ * r_big / (2 * (N : ℝ))) := by ring
    rw [hfactor] at h1
    exact le_of_mul_le_mul_left h1 (pow_pos hr_pos _)
  have hv_diff_le : radV N hN hp β r_big - radV N hN hp α r_big ≤ C_dec := by
    have hvβ_neg : radV N hN hp β r_big < 0 := (hgr.2 r_big hr_pos).2
    have hvα_bd := (hdec r_big (hR_ge1.trans hr_ge_R)).2
    have hexp_le1 : Real.exp (-r_big / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have h1 : -radV N hN hp α r_big ≤ C_dec := by
      have := (abs_le.mp hvα_bd).1
      nlinarith [hC_dec_pos]
    linarith
  have hrb_gt : 4 * (N : ℝ) * C_dec / c₀ < r_big :=
    lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hcontra : 2 * C_dec < c₀ * r_big / (2 * (N : ℝ)) := by
    have h1 : 4 * (N : ℝ) * C_dec < r_big * c₀ := (div_lt_iff₀ hc₀).mp hrb_gt
    exact (lt_div_iff₀ (by positivity : 0 < 2 * (N : ℝ))).mpr (by linarith)
  linarith

/-- If `β > 1` sits strictly below `α ∈ 𝒢` (in both `u` and `v`) at a large radius `R` while
`radPhi β` maintains the same sign pattern as `radPhi α` on `[0, R]`, then `β ∈ 𝒩₁`. -/
private lemma mem_shootNegOne_of_below_at_R {N : ℕ} (hN : 1 ≤ N) {p α β τ₁ η R : ℝ}
    (hp : 2 < p) (hα : α ∈ shootGround N hN hp) (hβ_gt1 : 1 < β)
    (hτ_sub_pos : 0 < τ₁ - η) (hη : 0 < η) (hτ_add_lt : τ₁ + η < R)
    (hten_u : Tendsto (radU N hN hp α) atTop (𝓝 0))
    (hu_small_R : ∀ r : ℝ, R ≤ r → 2 * radU N hN hp α r ≤ smallThresh p)
    (huβ_pos_R : ∀ r ∈ Icc 0 R, 0 < radU N hN hp β r)
    (huβ_R_lt : radU N hN hp β R < 2 * radU N hN hp α R)
    (hdiff_u : radU N hN hp β R < radU N hN hp α R)
    (hdiff_v : radV N hN hp β R < radV N hN hp α R)
    (hφβ_pos_left : ∀ r ∈ Icc 0 (τ₁ - η), 0 < radPhi N hN hp β r)
    (hφβ'_neg_mid : ∀ r ∈ Icc (τ₁ - η) (τ₁ + η), radPhi' N hN hp β r < 0)
    (hφβ_neg_right : ∀ r ∈ Icc (τ₁ + η) R, radPhi N hN hp β r < 0)
    (hφβ'_R_neg : radPhi' N hN hp β R < 0) :
    β ∈ shootNegOne N hN hp := by
  have hR_pos : 0 < R := by linarith
  -- First prove `β ∈ shootNeg`.
  have hβ_neg : β ∈ shootNeg N hN hp := by
    by_contra hnot_neg
    have huβ_pos_all : ∀ r : ℝ, 0 ≤ r → 0 < radU N hN hp β r := fun r hr ↦ by
      by_contra hle; push Not at hle
      exact hnot_neg (mem_shootNeg_of_exists_nonpos hN hp hβ_gt1 hr hle)
    have hev_small_u := hten_u.eventually (Iio_mem_nhds (sub_pos.mpr hdiff_u))
    rw [eventually_atTop] at hev_small_u
    obtain ⟨R₂, hR₂⟩ := hev_small_u
    set r : ℝ := max R R₂
    have hcomp := radU_sub_pos_on_Icc hN hp (by linarith [hα.1]) (by linarith) hR_pos
      (le_max_left R R₂) hdiff_u hdiff_v
      (fun t ht ↦ ⟨(huβ_pos_all t (hR_pos.le.trans ht.1)).le,
        by linarith [hu_small_R t ht.1, (hα.2 t (lt_of_lt_of_le hR_pos ht.1)).1]⟩)
      r ⟨le_max_left _ _, le_rfl⟩
    have hlt := hR₂ r (le_max_right R R₂)
    linarith [huβ_pos_all r (hR_pos.le.trans (le_max_left R R₂)), hcomp.1]
  obtain ⟨_, bβ, hbβ, hpos_β, hubβ⟩ := hβ_neg
  have hR_lt_bβ : R < bβ := by
    by_contra hle; push Not at hle
    linarith [huβ_pos_R bβ ⟨hbβ.le, hle⟩, hubβ]
  -- Unique zero `τ_β ∈ (τ₁ - η, τ₁ + η)` of `radPhi β` on `[0, R]`.
  have hφβ := radPhi_spec hN hp (by linarith : 0 ≤ β)
  have hφβ_anti : StrictAntiOn (radPhi N hN hp β) (Icc (τ₁ - η) (τ₁ + η)) :=
    strictAntiOn_of_deriv_neg (convex_Icc _ _) hφβ.2.2.1.continuousOn fun r hr ↦ by
      rw [interior_Icc] at hr
      rw [(hφβ.2.2.2.2.1 r (by linarith [hr.1])).deriv]
      exact hφβ'_neg_mid r ⟨hr.1.le, hr.2.le⟩
  obtain ⟨τβ, hτβ_mem, hφβ_τ⟩ :=
    intermediate_value_Icc' (by linarith : τ₁ - η ≤ τ₁ + η)
    hφβ.2.2.1.continuousOn ⟨(hφβ_neg_right (τ₁ + η) ⟨le_rfl, hτ_add_lt.le⟩).le,
      (hφβ_pos_left (τ₁ - η) ⟨hτ_sub_pos.le, le_rfl⟩).le⟩
  have hτβ_gt : τ₁ - η < τβ := by
    rcases eq_or_lt_of_le hτβ_mem.1 with hEq | hlt
    · linarith [hφβ_pos_left (τ₁ - η) ⟨hτ_sub_pos.le, le_rfl⟩, hEq ▸ hφβ_τ]
    · exact hlt
  have hτβ_lt : τβ < τ₁ + η := by
    rcases eq_or_lt_of_le hτβ_mem.2 with hEq | hlt
    · linarith [hφβ_neg_right (τ₁ + η) ⟨le_rfl, hτ_add_lt.le⟩, hEq ▸ hφβ_τ]
    · exact hlt
  -- Extend `radPhi β < 0` from `R` to `[R, b_β]`.
  have huβ_anti : AntitoneOn (radU N hN hp β) (Icc R bβ) :=
    antitoneOn_of_deriv_nonpos (convex_Icc R bβ)
      (radU_spec hN hp (by linarith)).2.2.1.continuousOn
      (fun r hr ↦ by
        rw [interior_Icc] at hr
        exact ((radU_spec hN hp (by linarith)).2.2.2.2.2.1 r
          (lt_trans hR_pos hr.1)).differentiableAt.differentiableWithinAt)
      (fun r hr ↦ by
        rw [interior_Icc] at hr
        rw [((radU_spec hN hp (by linarith)).2.2.2.2.2.1 r (lt_trans hR_pos hr.1)).deriv]
        exact (radV_neg_on_crossing hN hp hβ_gt1 hbβ hpos_β hubβ r
          ⟨lt_trans hR_pos hr.1, hr.2.le⟩).le)
  have hφβ_tail := radPhi_neg_on_Icc_of_small_radU hN hp (by linarith) hR_pos hR_lt_bβ.le
    (hφβ_neg_right R ⟨hτ_add_lt.le, le_rfl⟩) hφβ'_R_neg fun r hr ↦ by
      refine ⟨?_, (huβ_anti ⟨le_rfl, hR_lt_bβ.le⟩ hr hr.1).trans
        (le_trans huβ_R_lt.le (hu_small_R R le_rfl))⟩
      rcases eq_or_lt_of_le hr.2 with rfl | hlt
      · rw [hubβ]
      · exact (hpos_β r ⟨hR_pos.le.trans hr.1, hlt⟩).le
  refine ⟨hβ_gt1, bβ, hbβ, hpos_β, hubβ, τβ, ⟨by linarith, by linarith⟩, ?_, hφβ_τ, ?_⟩
  · intro r hr
    by_cases hle : r ≤ τ₁ - η
    · exact hφβ_pos_left r ⟨hr.1, hle⟩
    · push Not at hle
      have := hφβ_anti ⟨hle.le, hr.2.le.trans hτβ_mem.2⟩ hτβ_mem hr.2
      linarith
  · intro r hr
    by_cases hle : r ≤ τ₁ + η
    · have := hφβ_anti hτβ_mem ⟨hτβ_mem.1.trans hr.1.le, hle⟩ hr.1
      linarith
    · push Not at hle
      by_cases hleR : r ≤ R
      · exact hφβ_neg_right r ⟨hle.le, hleR⟩
      · push Not at hleR
        have := (hφβ_tail r ⟨hleR.le, hr.2⟩).1
        linarith [hφβ_neg_right R ⟨hτ_add_lt.le, le_rfl⟩]

/-- Local shooting at any ground-state parameter `α ∈ 𝒢` whose variation `radPhi α` has
at most one zero on `(0, ∞)`: `(α - ε, α) ⊆ 𝒫` and `(α, α + ε) ⊆ 𝒩₁`. -/
theorem local_shooting_of_morseOne_shootGround {N : ℕ} (hN : 1 ≤ N) {p α : ℝ} (hp : 2 < p)
    (hα : α ∈ shootGround N hN hp)
    (hmorse : ∀ r₁ r₂ : ℝ, 0 < r₁ → r₁ < r₂ →
      radPhi N hN hp α r₁ = 0 → radPhi N hN hp α r₂ ≠ 0) :
    ∃ ε : ℝ, 0 < ε ∧ Ioo (α - ε) α ⊆ shootPos N hN hp ∧
      Ioo α (α + ε) ⊆ shootNegOne N hN hp := by
  have hu := radU_spec hN hp (by linarith [hα.1] : 0 ≤ α)
  have hφ := radPhi_spec hN hp (by linarith [hα.1] : 0 ≤ α)
  obtain ⟨hten_u, _, _, _⟩ := radU_exp_decay_of_mem_shootGround hN hp hα
  obtain ⟨τ₁, hτ₁, hφ_pos, hφ_τ, hφ'τ⟩ :=
    exists_first_zero_radPhi_of_mem_shootGround hN hp hα
  -- `radPhi α < 0` on all of `(τ₁, ∞)`.
  have hφ_neg_after : ∀ r : ℝ, τ₁ < r → radPhi N hN hp α r < 0 := by
    have hev :=
      (hφ.2.2.2.2.1 τ₁ hτ₁).tendsto_slope_zero_right.eventually (Iio_mem_nhds hφ'τ)
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
    obtain ⟨δ₀, hδ₀, hball0⟩ := hev
    have hη_neg : radPhi N hN hp α (τ₁ + δ₀ / 2) < 0 := by
      have hdist0 : dist (δ₀ / 2) 0 < δ₀ := by
        rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ₀)]
        exact half_lt_self hδ₀
      have hs := hball0 hdist0 (half_pos hδ₀)
      simp only [hφ_τ, sub_zero, smul_eq_mul, inv_mul_eq_div] at hs
      have hmul := mul_neg_of_neg_of_pos hs (half_pos hδ₀)
      rwa [div_mul_cancel₀ _ (half_pos hδ₀).ne'] at hmul
    intro r hr
    by_contra hge; push Not at hge
    have hne : radPhi N hN hp α r ≠ 0 := hmorse τ₁ r hτ₁ hr hφ_τ
    have hpos_r : 0 < radPhi N hN hp α r := lt_of_le_of_ne hge hne.symm
    rcases le_total (τ₁ + δ₀ / 2) r with hle | hle
    · obtain ⟨c, hc, hφc⟩ := intermediate_value_Icc hle hφ.2.2.1.continuousOn
        ⟨hη_neg.le, hpos_r.le⟩
      exact hmorse τ₁ c hτ₁ (by linarith [hc.1, half_pos hδ₀]) hφ_τ hφc
    · obtain ⟨c, hc, hφc⟩ := intermediate_value_Icc' hle hφ.2.2.1.continuousOn
        ⟨hη_neg.le, hpos_r.le⟩
      exact hmorse τ₁ c hτ₁ (lt_of_lt_of_le hr hc.1) hφ_τ hφc
  -- Choose `R₀ ≥ max 1 (τ₁ + 1)` with `2 * u(α, r) ≤ smallThresh p` for all `r ≥ R₀`.
  have hev_small := hten_u.eventually (Iio_mem_nhds (half_pos (smallThresh_pos hp)))
  rw [eventually_atTop] at hev_small
  obtain ⟨R₁, hR₁⟩ := hev_small
  set R₀ : ℝ := max (max 1 (τ₁ + 1)) R₁
  have hR₀_ge1 : 1 ≤ R₀ := (le_max_left 1 (τ₁ + 1)).trans (le_max_left _ _)
  have hR₀_gtτ : τ₁ < R₀ :=
    lt_of_lt_of_le (by linarith) ((le_max_right 1 _).trans (le_max_left _ _))
  have hu_small_R₀ : ∀ r : ℝ, R₀ ≤ r → 2 * radU N hN hp α r ≤ smallThresh p :=
    fun r hr ↦ by linarith [hR₁ r ((le_max_right _ _).trans hr)]
  -- Step 1: Find `R ≥ R₀` with `radPhi' α R < 0`.
  obtain ⟨R, hR_ge, hφ'R_neg⟩ := exists_large_R_radPhi'_neg_of_morseOne hN hp hα hτ₁
    hφ_pos hφ_τ hφ_neg_after hR₀_ge1 hR₀_gtτ hu_small_R₀
  -- Step 2: Perturb `(radU, radV, radPhi, radPhi')` on `[0, R]` around `α`.
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (hR₀_ge1.trans hR_ge)
  have hR_gtτ : τ₁ < R := lt_of_lt_of_le hR₀_gtτ hR_ge
  have hφR_neg : radPhi N hN hp α R < 0 := hφ_neg_after R hR_gtτ
  have hu_pos_R : ∀ r ∈ Icc 0 R, 0 < radU N hN hp α r := fun r hr ↦ by
    rcases eq_or_lt_of_le hr.1 with rfl | htp
    · rw [hu.1]; linarith [hα.1]
    · exact (hα.2 r htp).1
  -- Perturb around `τ₁ ∈ (0, R)` so `radPhi β` has a unique zero `τ_β` and `φ'(β, R) < 0`.
  have hev_φ' := (hφ.2.2.2.1.continuousAt (x := τ₁)).tendsto.eventually (Iio_mem_nhds hφ'τ)
  rw [Metric.eventually_nhds_iff] at hev_φ'
  obtain ⟨δ₁, hδ₁, hball_φ'⟩ := hev_φ'
  set η : ℝ := min (min (τ₁ / 2) ((R - τ₁) / 2)) (δ₁ / 2)
  have hη : 0 < η := lt_min (lt_min (half_pos hτ₁) (by linarith)) (half_pos hδ₁)
  have hτ_sub_pos : 0 < τ₁ - η := by
    have : η ≤ τ₁ / 2 := (min_le_left _ _).trans (min_le_left _ _); linarith
  have hτ_add_lt : τ₁ + η < R := by
    have : η ≤ (R - τ₁) / 2 := (min_le_left _ _).trans (min_le_right _ _); linarith
  have hφ'_neg_on : ∀ r ∈ Icc (τ₁ - η) (τ₁ + η), radPhi' N hN hp α r < 0 :=
    fun r hr ↦ by
    have hη_le : η ≤ δ₁ / 2 := min_le_right _ _
    exact hball_φ' (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hr.1, hr.2])
  obtain ⟨r₁, hr₁_mem, hr₁_min⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr hτ_sub_pos.le) (hφ.2.2.1.continuousOn (s := Icc 0 (τ₁ - η)))
  obtain ⟨r₂, hr₂_mem, hr₂_max⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (by linarith : τ₁ - η ≤ τ₁ + η))
    (hφ.2.2.2.1.continuousOn (s := Icc (τ₁ - η) (τ₁ + η)))
  obtain ⟨r₃, hr₃_mem, hr₃_max⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr hτ_add_lt.le) (hφ.2.2.1.continuousOn (s := Icc (τ₁ + η) R))
  obtain ⟨r₄, hr₄_mem, hr₄_min⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr hR_pos.le) (hu.2.2.1.continuousOn (s := Icc 0 R))
  set m_φ : ℝ := min (min (radPhi N hN hp α r₁) (-radPhi' N hN hp α r₂))
    (min (-radPhi N hN hp α r₃) (-radPhi' N hN hp α R))
  have hm_φ : 0 < m_φ :=
    lt_min (lt_min (hφ_pos r₁ ⟨hr₁_mem.1, by linarith [hr₁_mem.2]⟩)
      (by linarith [hφ'_neg_on r₂ hr₂_mem]))
      (lt_min (by linarith [hφ_neg_after r₃ (by linarith [hr₃_mem.1])]) (by linarith))
  have hm_u : 0 < radU N hN hp α r₄ := hu_pos_R r₄ hr₄_mem
  obtain ⟨C_u, hCu_pos, hCu⟩ := radU_lipschitz_in_alpha hN hp (A := α + 1) hR_pos
  obtain ⟨δ_φ, hδ_φ, hCφ⟩ :=
    radPhi_uniform_continuous_in_alpha hN hp (by linarith [hα.1] : 0 ≤ α) hR_pos
      (half_pos hm_φ)
  obtain ⟨δ_T, C_T, hδ_T, hCT_pos, hT⟩ :=
    radU_taylor_in_alpha hN hp (by linarith [hα.1]) hR_pos hu_pos_R
  set m_T : ℝ := min (-radPhi N hN hp α R) (-radPhi' N hN hp α R)
  have hm_T : 0 < m_T := lt_min (by linarith) (by linarith)
  set ε : ℝ := min (min (min (α - 1) 1) (min (min (radU N hN hp α r₄) (radU N hN hp α R) /
    (2 * C_u)) δ_φ)) (min δ_T (m_T / (2 * C_T)))
  have hε : 0 < ε :=
    lt_min (lt_min (lt_min (by linarith [hα.1]) zero_lt_one)
      (lt_min (div_pos (lt_min hm_u (hu_pos_R R ⟨hR_pos.le, le_rfl⟩)) (by positivity)) hδ_φ))
      (lt_min hδ_T (by positivity))
  -- Common bounds for any `β` with `|β - α| < ε`.
  have hβ_props : ∀ β : ℝ, |β - α| < ε →
      1 < β ∧ (∀ r ∈ Icc 0 R, 0 < radU N hN hp β r) ∧
      radU N hN hp β R < 2 * radU N hN hp α R ∧
      |β - α| < δ_T ∧ C_T * |β - α| < m_T / 2 ∧ |β - α| < δ_φ := by
    intro β hβ
    have h1 : |β - α| < α - 1 :=
      lt_of_lt_of_le hβ (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _))
    have h2 : |β - α| < 1 :=
      lt_of_lt_of_le hβ (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _))
    have h3 : |β - α| < min (radU N hN hp α r₄) (radU N hN hp α R) / (2 * C_u) :=
      lt_of_lt_of_le hβ (((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_left _ _))
    have h4 : |β - α| < δ_φ :=
      lt_of_lt_of_le hβ (((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_right _ _))
    have h5 : |β - α| < δ_T :=
      lt_of_lt_of_le hβ ((min_le_right _ _).trans (min_le_left _ _))
    have h6 : |β - α| < m_T / (2 * C_T) :=
      lt_of_lt_of_le hβ ((min_le_right _ _).trans (min_le_right _ _))
    have hβ_Icc : β ∈ Icc (0 : ℝ) (α + 1) :=
      ⟨by linarith [(abs_lt.mp h1).1], by linarith [(abs_lt.mp h2).2]⟩
    have hCu_lt : C_u * |β - α| < min (radU N hN hp α r₄) (radU N hN hp α R) / 2 := by
      have := (lt_div_iff₀' (by positivity : 0 < 2 * C_u)).mp h3; linarith
    have hCT_lt : C_T * |β - α| < m_T / 2 := by
      have := (lt_div_iff₀' (by positivity : 0 < 2 * C_T)).mp h6; linarith
    refine ⟨by linarith [(abs_lt.mp h1).1], fun r hr ↦ ?_, ?_, h5, hCT_lt, h4⟩
    · have hd := (hCu β hβ_Icc α ⟨by linarith [hα.1], by linarith⟩ r hr).1
      have ha1 := (abs_le.mp hd).1
      have ha2 : min (radU N hN hp α r₄) (radU N hN hp α R) ≤ radU N hN hp α r :=
        (min_le_left _ _).trans (hr₄_min hr)
      linarith [hu_pos_R r hr]
    · have hd :=
        (hCu β hβ_Icc α ⟨by linarith [hα.1], by linarith⟩ R ⟨hR_pos.le, le_rfl⟩).1
      have ha1 := (abs_le.mp hd).2
      have ha2 : min (radU N hN hp α r₄) (radU N hN hp α R) ≤ radU N hN hp α R :=
        min_le_right _ _
      linarith [hu_pos_R R ⟨hR_pos.le, le_rfl⟩]
  refine ⟨ε, hε, ?_, ?_⟩
  -- Direction 1: `β ∈ (α - ε, α) ⟹ β ∈ shootPos`.
  · intro β hβ
    have hβ_abs : |β - α| < ε := by rw [abs_of_neg (by linarith [hβ.2])]; linarith [hβ.1]
    obtain ⟨hβ_gt1, huβ_pos_R, huβ_R_lt, hβ_dT, hCT_lt, _⟩ := hβ_props β hβ_abs
    have hT_R := hT β hβ_dT R ⟨hR_pos.le, le_rfl⟩
    have hβ_sub_neg : β - α < 0 := by linarith [hβ.2]
    have hαβ_pos : 0 < α - β := by linarith [hβ.2]
    have hCT_mul : C_T * (β - α) ^ 2 < (α - β) * m_T / 2 := by
      have hsq : C_T * (β - α) ^ 2 = (α - β) * (C_T * |β - α|) := by
        rw [abs_of_neg hβ_sub_neg]; ring
      rw [hsq, mul_div_assoc]
      exact mul_lt_mul_of_pos_left hCT_lt hαβ_pos
    have hm_pos : 0 < (α - β) * m_T := mul_pos hαβ_pos hm_T
    have hdiff_u : radU N hN hp α R < radU N hN hp β R := by
      have h1 := (abs_le.mp hT_R.1).1
      have h2 : (α - β) * m_T ≤ -(α - β) * radPhi N hN hp α R := by
        have hle : m_T ≤ -radPhi N hN hp α R := min_le_left _ _
        have := mul_le_mul_of_nonneg_left hle hαβ_pos.le
        linarith
      have h3 : (β - α) * radPhi N hN hp α R = -(α - β) * radPhi N hN hp α R := by ring
      linarith
    have hdiff_v : radV N hN hp α R < radV N hN hp β R := by
      have h1 := (abs_le.mp hT_R.2).1
      have h2 : (α - β) * m_T ≤ -(α - β) * radPhi' N hN hp α R := by
        have hle : m_T ≤ -radPhi' N hN hp α R := min_le_right _ _
        have := mul_le_mul_of_nonneg_left hle hαβ_pos.le
        linarith
      have h3 : (β - α) * radPhi' N hN hp α R = -(α - β) * radPhi' N hN hp α R := by ring
      linarith
    have huβ_R_small : radU N hN hp β R ≤ smallThresh p :=
      le_trans huβ_R_lt.le (hu_small_R₀ R hR_ge)
    rcases (shoot_trichotomy hN hp hβ_gt1).1 with hneg | hgr | hpos
    · -- Rule out `β ∈ shootNeg`: `u(β, b_β) ≥ u(α, b_β) + (u(β, R) - u(α, R)) > 0`.
      obtain ⟨_, bβ, hbβ, hpos_β, hubβ⟩ := hneg
      have hR_lt_bβ : R < bβ := by
        by_contra hle; push Not at hle
        linarith [huβ_pos_R bβ ⟨hbβ.le, hle⟩, hubβ]
      have huβ_anti : AntitoneOn (radU N hN hp β) (Icc R bβ) :=
        antitoneOn_of_deriv_nonpos (convex_Icc R bβ)
          (radU_spec hN hp (by linarith)).2.2.1.continuousOn
          (fun r hr ↦ by
            rw [interior_Icc] at hr
            exact ((radU_spec hN hp (by linarith)).2.2.2.2.2.1 r
              (lt_trans hR_pos hr.1)).differentiableAt.differentiableWithinAt)
          (fun r hr ↦ by
            rw [interior_Icc] at hr
            rw [((radU_spec hN hp (by linarith)).2.2.2.2.2.1 r (lt_trans hR_pos hr.1)).deriv]
            exact (radV_neg_on_crossing hN hp hβ_gt1 hbβ hpos_β hubβ r
              ⟨lt_trans hR_pos hr.1, hr.2.le⟩).le)
      have hcomp := radU_sub_pos_on_Icc hN hp (by linarith) (by linarith [hα.1])
        hR_pos hR_lt_bβ.le
        hdiff_u hdiff_v (fun r hr ↦ ⟨(hα.2 r (lt_of_lt_of_le hR_pos hr.1)).1.le,
          (huβ_anti ⟨le_rfl, hR_lt_bβ.le⟩ hr hr.1).trans huβ_R_small⟩)
        bβ ⟨hR_lt_bβ.le, le_rfl⟩
      linarith [(hα.2 bβ hbβ).1, hubβ, hcomp.1]
    · exact False.elim (not_mem_shootGround_of_above_at_R hN hp hα hβ_gt1 (hR₀_ge1.trans hR_ge)
        hdiff_u hdiff_v huβ_R_small hgr)
    · exact hpos
  -- Direction 2: `β ∈ (α, α + ε) ⟹ β ∈ shootNegOne`.
  · intro β hβ
    have hβ_abs : |β - α| < ε := by rw [abs_of_pos (by linarith [hβ.1])]; linarith [hβ.2]
    obtain ⟨hβ_gt1, huβ_pos_R, huβ_R_lt, hβ_dT, hCT_lt, hβ_dφ⟩ := hβ_props β hβ_abs
    have hT_R := hT β hβ_dT R ⟨hR_pos.le, le_rfl⟩
    have hβ_sub_pos : 0 < β - α := by linarith [hβ.1]
    have hCT_mul : C_T * (β - α) ^ 2 < (β - α) * m_T / 2 := by
      have hsq : C_T * (β - α) ^ 2 = (β - α) * (C_T * |β - α|) := by
        rw [abs_of_pos hβ_sub_pos]; ring
      rw [hsq, mul_div_assoc]
      exact mul_lt_mul_of_pos_left hCT_lt hβ_sub_pos
    have hm_pos : 0 < (β - α) * m_T := mul_pos hβ_sub_pos hm_T
    have hdiff_u : radU N hN hp β R < radU N hN hp α R := by
      have h1 := (abs_le.mp hT_R.1).2
      have h2 : (β - α) * m_T ≤ -((β - α) * radPhi N hN hp α R) := by
        have hle : m_T ≤ -radPhi N hN hp α R := min_le_left _ _
        have := mul_le_mul_of_nonneg_left hle hβ_sub_pos.le
        linarith
      linarith
    have hdiff_v : radV N hN hp β R < radV N hN hp α R := by
      have h1 := (abs_le.mp hT_R.2).2
      have h2 : (β - α) * m_T ≤ -((β - α) * radPhi' N hN hp α R) := by
        have hle : m_T ≤ -radPhi' N hN hp α R := min_le_right _ _
        have := mul_le_mul_of_nonneg_left hle hβ_sub_pos.le
        linarith
      linarith
    have hφβ_pos_left : ∀ r ∈ Icc 0 (τ₁ - η), 0 < radPhi N hN hp β r := fun r hr ↦ by
      have hd := (hCφ β (by linarith) hβ_dφ r ⟨hr.1, hr.2.trans (by linarith)⟩).1
      have h1 := (abs_lt.mp hd).1
      have h2 : m_φ ≤ radPhi N hN hp α r :=
        ((min_le_left _ _).trans (min_le_left _ _)).trans (hr₁_min hr)
      linarith
    have hφβ'_neg_mid : ∀ r ∈ Icc (τ₁ - η) (τ₁ + η), radPhi' N hN hp β r < 0 :=
      fun r hr ↦ by
      have hd :=
        (hCφ β (by linarith) hβ_dφ r ⟨by linarith [hr.1], hr.2.trans hτ_add_lt.le⟩).2
      have h1 := (abs_lt.mp hd).2
      have h2 : m_φ ≤ -radPhi' N hN hp α r :=
        ((min_le_left _ _).trans (min_le_right _ _)).trans (neg_le_neg (hr₂_max hr))
      linarith
    have hφβ_neg_right : ∀ r ∈ Icc (τ₁ + η) R, radPhi N hN hp β r < 0 := fun r hr ↦ by
      have hd := (hCφ β (by linarith) hβ_dφ r ⟨by linarith [hr.1], hr.2⟩).1
      have h1 := (abs_lt.mp hd).2
      have h2 : m_φ ≤ -radPhi N hN hp α r :=
        ((min_le_right _ _).trans (min_le_left _ _)).trans (neg_le_neg (hr₃_max hr))
      linarith
    have hφβ'_R_neg : radPhi' N hN hp β R < 0 := by
      have hd := (hCφ β (by linarith) hβ_dφ R ⟨hR_pos.le, le_rfl⟩).2
      have h1 := (abs_lt.mp hd).2
      have h2 : m_φ ≤ -radPhi' N hN hp α R := (min_le_right _ _).trans (min_le_right _ _)
      linarith
    exact mem_shootNegOne_of_below_at_R hN hp hα hβ_gt1 hτ_sub_pos hη hτ_add_lt
      hten_u (fun r hr ↦ hu_small_R₀ r (hR_ge.trans hr)) huβ_pos_R huβ_R_lt
      hdiff_u hdiff_v hφβ_pos_left hφβ'_neg_mid hφβ_neg_right hφβ'_R_neg

/-- Topological uniqueness of the ground-state shooting parameter among Morse-index-one solutions:
if `α₁, α₂ ∈ 𝒢` both have `radPhi α_i` vanishing at most once on `(0, ∞)`, then
`α₁ = α₂`. -/
theorem shootGround_unique_of_morseOne {N : ℕ} (hN : 1 ≤ N) {p α₁ α₂ : ℝ} (hp : 2 < p)
    (hα₁ : α₁ ∈ shootGround N hN hp) (hα₂ : α₂ ∈ shootGround N hN hp)
    (hm₁ : ∀ r₁ r₂ : ℝ, 0 < r₁ → r₁ < r₂ →
      radPhi N hN hp α₁ r₁ = 0 → radPhi N hN hp α₁ r₂ ≠ 0)
    (hm₂ : ∀ r₁ r₂ : ℝ, 0 < r₁ → r₁ < r₂ →
      radPhi N hN hp α₂ r₁ = 0 → radPhi N hN hp α₂ r₂ ≠ 0) :
    α₁ = α₂ := by
  have hnot_lt : ∀ a b : ℝ, a ∈ shootGround N hN hp → b ∈ shootGround N hN hp →
      (∀ r₁ r₂ : ℝ, 0 < r₁ → r₁ < r₂ →
        radPhi N hN hp a r₁ = 0 → radPhi N hN hp a r₂ ≠ 0) → ¬ a < b := by
    intro a b ha hb hma hab
    obtain ⟨εa, hεa, _, ha_neg1⟩ := local_shooting_of_morseOne_shootGround hN hp ha hma
    set S : Set ℝ := {t : ℝ | t ∈ Ioc a b ∧ Ioo a t ⊆ shootNeg N hN hp}
    have hm_mem : min (a + εa) b ∈ S := by
      refine ⟨⟨lt_min (by linarith) hab, min_le_right _ _⟩, fun t ht ↦ ?_⟩
      have ht1 : t ∈ shootNegOne N hN hp :=
        ha_neg1 ⟨ht.1, lt_of_lt_of_le ht.2 (min_le_left _ _)⟩
      exact ⟨ht1.1, let ⟨b0, hb0, hp0, hu0, _⟩ := ht1.2; ⟨b0, hb0, hp0, hu0⟩⟩
    have hS_ne : S.Nonempty := ⟨min (a + εa) b, hm_mem⟩
    have hS_bdd : BddAbove S := ⟨b, fun t ht ↦ ht.1.2⟩
    set β : ℝ := sSup S
    have ha_lt_β : a < β := lt_of_lt_of_le (lt_min (by linarith) hab) (le_csSup hS_bdd hm_mem)
    have hβ_le_b : β ≤ b := csSup_le hS_ne fun t ht ↦ ht.1.2
    have hIoo_neg : Ioo a β ⊆ shootNeg N hN hp := fun x hx ↦ by
      obtain ⟨t, htS, hxt⟩ := exists_lt_of_lt_csSup hS_ne hx.2
      exact htS.2 ⟨hx.1, hxt⟩
    have hβ_gt1 : 1 < β := lt_trans ha.1 ha_lt_β
    -- Show `β ∈ shootGround` by ruling out `shootNeg` and `shootPos`.
    have hβ_gr : β ∈ shootGround N hN hp := by
      rcases (shoot_trichotomy hN hp hβ_gt1).1 with hneg | hgr | hpos
      · have hβ_lt_b : β < b := lt_of_le_of_ne hβ_le_b fun hEq ↦
          Set.disjoint_left.mp (shoot_trichotomy hN hp hβ_gt1).2.2.1 hneg (hEq ▸ hb)
        obtain ⟨δ, hδ, hball⟩ :=
          Metric.isOpen_iff.mp (isOpen_shootNeg hN hp) β hneg
        set t' : ℝ := min (β + δ / 2) b
        have ht'_gt : β < t' := lt_min (by linarith) hβ_lt_b
        have ht'_mem : t' ∈ S := by
          refine ⟨⟨lt_trans ha_lt_β ht'_gt, min_le_right _ _⟩, fun x hx ↦ ?_⟩
          by_cases hlt : x < β
          · exact hIoo_neg ⟨hx.1, hlt⟩
          · push Not at hlt
            refine hball ?_
            rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (by linarith)]
            have : t' ≤ β + δ / 2 := min_le_left _ _
            linarith [hx.2]
        have hle : t' ≤ β := le_csSup hS_bdd ht'_mem
        linarith
      · exact hgr
      · obtain ⟨δ, hδ, hball⟩ :=
          Metric.isOpen_iff.mp (isOpen_shootPos hN hp) β hpos
        set x : ℝ := max ((a + β) / 2) (β - δ / 2)
        have hx_neg : x ∈ shootNeg N hN hp :=
          hIoo_neg ⟨lt_of_lt_of_le (by linarith) (le_max_left _ _),
            max_lt (by linarith) (by linarith)⟩
        have hx_pos : x ∈ shootPos N hN hp := by
          refine hball ?_
          rw [Metric.mem_ball, Real.dist_eq, abs_lt]
          have h1 : β - δ / 2 ≤ x := le_max_right _ _
          have h2 : x < β := max_lt (by linarith) (by linarith)
          exact ⟨by linarith, by linarith⟩
        exact False.elim (Set.disjoint_left.mp (shoot_trichotomy hN hp hx_neg.1).2.1 hx_neg hx_pos)
    -- Connectedness of `(a, β)` propagates `𝒩₁` from `(a, a + εa)` to all of `(a, β)`.
    have hIoo_neg1 : Ioo a β ⊆ shootNegOne N hN hp := by
      set U : Set ℝ := shootNegOne N hN hp
      set V : Set ℝ := (closure (shootNegOne N hN hp))ᶜ
      have hU_open : IsOpen U := isOpen_shootNegOne hN hp
      have hV_open : IsOpen V := isClosed_closure.isOpen_compl
      have hcov : Ioo a β ⊆ U ∪ V := fun x hx ↦ by
        by_cases hc : x ∈ closure (shootNegOne N hN hp)
        · exact Or.inl (isClosed_in_shootNeg_shootNegOne hN hp ⟨hIoo_neg hx, hc⟩)
        · exact Or.inr hc
      have hU_ne : (Ioo a β ∩ U).Nonempty := by
        set x₀ : ℝ := min (a + εa / 2) ((a + β) / 2)
        refine ⟨x₀, ⟨lt_min (by linarith) (by linarith),
          lt_of_le_of_lt (min_le_right _ _) (by linarith)⟩, ?_⟩
        exact ha_neg1 ⟨lt_min (by linarith) (by linarith),
          lt_of_le_of_lt (min_le_left _ _) (by linarith)⟩
      intro x hx
      by_contra hxU
      have hxV : x ∈ V := (hcov hx).resolve_left hxU
      obtain ⟨y, _, hyU, hyV⟩ :=
        isPreconnected_Ioo U V hU_open hV_open hcov hU_ne ⟨x, hx, hxV⟩
      exact hyV (subset_closure hyU)
    -- Pass Morse-index-1 property to `β` from `Ioo a β ⊆ shootNegOne`.
    have hmβ : ∀ r₁ r₂ : ℝ, 0 < r₁ → r₁ < r₂ →
        radPhi N hN hp β r₁ = 0 → radPhi N hN hp β r₂ ≠ 0 := by
      have huβ := radU_spec hN hp (by linarith [hβ_gr.1] : 0 ≤ β)
      have hφβ := radPhi_spec hN hp (by linarith [hβ_gr.1] : 0 ≤ β)
      obtain ⟨τβ, hτβ, hφβ_pos, hφβ_τ, hφβ'τ⟩ :=
        exists_first_zero_radPhi_of_mem_shootGround hN hp hβ_gr
      have hφβ_le_zero : ∀ r : ℝ, τβ < r → radPhi N hN hp β r ≤ 0 := by
        intro r₂ hr₂
        by_contra hpos2; push Not at hpos2
        have hev1 :=
          (hφβ.2.2.2.2.1 τβ hτβ).tendsto_slope_zero_right.eventually (Iio_mem_nhds hφβ'τ)
        rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev1
        obtain ⟨δ₁, hδ₁, hball1⟩ := hev1
        set η₁ : ℝ := min (δ₁ / 2) ((r₂ - τβ) / 2)
        have hη₁ : 0 < η₁ := lt_min (half_pos hδ₁) (by linarith)
        set r₁ : ℝ := τβ + η₁
        have hr₁_gt : τβ < r₁ := by dsimp only [r₁]; linarith
        have hr₁_lt : r₁ < r₂ := by
          have : η₁ ≤ (r₂ - τβ) / 2 := min_le_right _ _
          dsimp only [r₁]; linarith
        have hφβ_r₁_neg : radPhi N hN hp β r₁ < 0 := by
          have hdist1 : dist η₁ 0 < δ₁ := by
            rw [Real.dist_eq, sub_zero, abs_of_pos hη₁]
            exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ₁)
          have hs := hball1 hdist1 hη₁
          simp only [hφβ_τ, sub_zero, smul_eq_mul, inv_mul_eq_div] at hs
          have hmul := mul_neg_of_neg_of_pos hs hη₁
          rwa [div_mul_cancel₀ _ hη₁.ne'] at hmul
        have hr₂_pos : 0 < r₂ := lt_trans hτβ hr₂
        obtain ⟨ru, hru_mem, hru_min⟩ := isCompact_Icc.exists_isMinOn
          (nonempty_Icc.mpr hr₂_pos.le) (huβ.2.2.1.continuousOn (s := Icc 0 r₂))
        have hmu : 0 < radU N hN hp β ru := by
          rcases eq_or_lt_of_le hru_mem.1 with h0 | htp
          · rw [← h0, huβ.1]; linarith [hβ_gr.1]
          · exact (hβ_gr.2 ru htp).1
        set m_φ : ℝ := min (-radPhi N hN hp β r₁) (radPhi N hN hp β r₂)
        have hm_φ : 0 < m_φ := lt_min (by linarith) hpos2
        obtain ⟨C_u, hCu_pos, hCu⟩ := radU_lipschitz_in_alpha hN hp (A := β + 1) hr₂_pos
        obtain ⟨δ_φ, hδ_φ, hCφ⟩ :=
          radPhi_uniform_continuous_in_alpha hN hp (by linarith : 0 ≤ β) hr₂_pos
            (half_pos hm_φ)
        set δ : ℝ := min (min (β - a) 1) (min (radU N hN hp β ru / (2 * C_u)) δ_φ)
        have hδ : 0 < δ :=
          lt_min (lt_min (by linarith) zero_lt_one) (lt_min (by positivity) hδ_φ)
        set γ : ℝ := β - δ / 2
        have hγ_mem : γ ∈ Ioo a β := by
          have h1 : δ ≤ β - a := (min_le_left _ _).trans (min_le_left _ _)
          exact ⟨by dsimp only [γ]; linarith, by dsimp only [γ]; linarith⟩
        have hγ_dist : |γ - β| < δ := by
          have : γ - β = -(δ / 2) := by dsimp only [γ]; ring
          rw [this, abs_neg, abs_of_pos (half_pos hδ)]; exact half_lt_self hδ
        have hγ_Icc : γ ∈ Icc (0 : ℝ) (β + 1) :=
          ⟨by linarith [ha.1, hγ_mem.1], by linarith [hγ_mem.2]⟩
        have hCu_lt : C_u * |γ - β| < radU N hN hp β ru / 2 := by
          have hlt := lt_of_lt_of_le hγ_dist ((min_le_right _ _).trans (min_le_left _ _))
          have := (lt_div_iff₀' (by positivity : 0 < 2 * C_u)).mp hlt
          linarith
        have hγ_dφ : |γ - β| < δ_φ :=
          lt_of_lt_of_le hγ_dist ((min_le_right _ _).trans (min_le_right _ _))
        obtain ⟨_, bγ, hbγ_pos, hpos_γ, hubγ, τγ, hτγ,
          hφγ_pos, hφγ_τ, hφγ_neg⟩ :=
          hIoo_neg1 hγ_mem
        have hr₂_lt_bγ : r₂ < bγ := by
          by_contra hle; push Not at hle
          have hd := (hCu γ hγ_Icc β ⟨by linarith, by linarith⟩ bγ ⟨hbγ_pos.le, hle⟩).1
          have h1 := (abs_le.mp hd).1
          have h2 : radU N hN hp β ru ≤ radU N hN hp β bγ := hru_min ⟨hbγ_pos.le, hle⟩
          linarith [hubγ]
        have hφγ_r₁_neg : radPhi N hN hp γ r₁ < 0 := by
          have hd := (hCφ γ hγ_Icc.1 hγ_dφ r₁ ⟨by linarith, hr₁_lt.le⟩).1
          have h1 := (abs_lt.mp hd).2
          have h2 : m_φ ≤ -radPhi N hN hp β r₁ := min_le_left _ _
          linarith
        have hφγ_r₂_pos : 0 < radPhi N hN hp γ r₂ := by
          have hd := (hCφ γ hγ_Icc.1 hγ_dφ r₂ ⟨hr₂_pos.le, le_rfl⟩).1
          have h1 := (abs_lt.mp hd).1
          have h2 : m_φ ≤ radPhi N hN hp β r₂ := min_le_right _ _
          linarith
        have hτγ_lt_r₁ : τγ < r₁ := by
          by_contra hle; push Not at hle
          rcases eq_or_lt_of_le hle with hEq | hlt
          · linarith [hEq ▸ hφγ_τ, hφγ_r₁_neg]
          · linarith [hφγ_pos r₁ ⟨by linarith, hlt⟩, hφγ_r₁_neg]
        linarith [hφγ_neg r₂ ⟨lt_trans hτγ_lt_r₁ hr₁_lt, hr₂_lt_bγ.le⟩,
          hφγ_r₂_pos]
      have hφβ_neg : ∀ r : ℝ, τβ < r → radPhi N hN hp β r < 0 := fun r hr ↦ by
        refine lt_of_le_of_ne (hφβ_le_zero r hr) fun h0 ↦ ?_
        have hmax : IsLocalMax (radPhi N hN hp β) r := by
          filter_upwards [Ioi_mem_nhds hr] with t ht
          rw [h0]
          exact hφβ_le_zero t ht
        exact radPhi_deriv_ne_zero_of_zero hN hp (by linarith) (lt_trans hτβ hr) h0
          (hmax.hasDerivAt_eq_zero (hφβ.2.2.2.2.1 r (lt_trans hτβ hr)))
      intro r₁ r₂ hr₁ hr₁₂ hφ1
      have hr₁_eq : r₁ = τβ := by
        rcases lt_trichotomy r₁ τβ with hlt | hEq | hgt
        · linarith [hφβ_pos r₁ ⟨hr₁.le, hlt⟩, hφ1]
        · exact hEq
        · linarith [hφβ_neg r₁ hgt, hφ1]
      exact (hφβ_neg r₂ (hr₁_eq ▸ hr₁₂)).ne
    -- Local shooting at `β` yields `(β - εβ, β) ⊆ 𝒫`, contradicting `(a, β) ⊆ 𝒩`.
    obtain ⟨εβ, hεβ, hβ_pos, _⟩ := local_shooting_of_morseOne_shootGround hN hp hβ_gr hmβ
    set x : ℝ := max ((a + β) / 2) (β - εβ / 2)
    have hx_neg : x ∈ shootNeg N hN hp :=
      hIoo_neg ⟨lt_of_lt_of_le (by linarith) (le_max_left _ _),
        max_lt (by linarith) (by linarith)⟩
    have hx_pos : x ∈ shootPos N hN hp :=
      hβ_pos ⟨lt_of_lt_of_le (by linarith) (le_max_right _ _),
        max_lt (by linarith) (by linarith)⟩
    exact Set.disjoint_left.mp (shoot_trichotomy hN hp hx_neg.1).2.1 hx_neg hx_pos
  rcases lt_trichotomy α₁ α₂ with h | h | h
  · exact False.elim (hnot_lt α₁ α₂ hα₁ hα₂ hm₁ h)
  · exact h
  · exact False.elim (hnot_lt α₂ α₁ hα₂ hα₁ hm₂ h)

/-- Every positive strictly-decreasing `C²` radial ground state on `[0, ∞)` with `u'(0) = 0`
coincides with the canonical shooting solution `radU (u 0)` and satisfies `u 0 ∈ shootGround`. -/
lemma radialGround_eq_radU {N : ℕ} (hN : 1 ≤ N) {p : ℝ} (hp : 2 < p) {u : ℝ → ℝ}
    (hu_c2 : ContDiff ℝ 2 u) (hu_pos : ∀ r : ℝ, 0 ≤ r → 0 < u r)
    (hu_anti : StrictAntiOn u (Ici 0)) (hu_d0 : deriv u 0 = 0)
    (hu_ode : ∀ r : ℝ, 0 < r →
      -(deriv (deriv u) r) - ((N : ℝ) - 1) / r * deriv u r + u r = (u r) ^ (p - 1)) :
    u 0 ∈ shootGround N hN hp ∧
      (∀ r : ℝ, 0 ≤ r →
        u r = radU N hN hp (u 0) r ∧ deriv u r = radV N hN hp (u 0) r) := by
  have hu_cont : Continuous u := hu_c2.continuous
  have hv_c1 : ContDiff ℝ 1 (deriv u) := (contDiff_succ_iff_deriv.mp hu_c2).2.2
  have hv_cont : Continuous (deriv u) := hv_c1.continuous
  have hu_deriv : ∀ r : ℝ, HasDerivAt u (deriv u r) r := fun r ↦
    (hu_c2.differentiable (by norm_num) r).hasDerivAt
  have hv_deriv : ∀ r : ℝ, 0 < r →
      HasDerivAt (deriv u) (-(((N : ℝ) - 1) / r) * deriv u r + gExt p (u r)) r := fun r hr ↦ by
    have hd : HasDerivAt (deriv u) (deriv (deriv u) r) r :=
      (hv_c1.differentiable one_ne_zero r).hasDerivAt
    convert hd using 1
    rw [gExt_of_nonneg (hu_pos r hr.le).le]
    linarith [hu_ode r hr]
  have hv_nonpos : ∀ r : ℝ, 0 < r → deriv u r ≤ 0 := fun r hr ↦ by
    refine le_of_tendsto (hu_deriv r).tendsto_slope_zero_right ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht0 : 0 < t := ht
    have hlt : u (r + t) < u r := hu_anti hr.le (show (0 : ℝ) ≤ r + t by linarith) (by linarith)
    simp only [smul_eq_mul, inv_mul_eq_div]
    exact (div_neg_of_neg_of_pos (sub_neg.mpr hlt) ht0).le
  -- Step 1: `1 < u 0` (otherwise `r^(N - 1) u'(r)` strictly increases from `0` on `[0, 1]`).
  have h1_lt_u0 : 1 < u 0 := by
    by_contra hle; push Not at hle
    have hg_pos : ∀ r : ℝ, 0 < r → 0 < gExt p (u r) := fun r hr ↦ by
      rw [gExt_of_nonneg (hu_pos r hr.le).le]
      have hur_lt1 : u r < 1 := lt_of_lt_of_le (hu_anti le_rfl hr.le hr) hle
      have h1 : (u r) ^ (p - 1) < (u r) ^ (1 : ℝ) :=
        Real.rpow_lt_rpow_of_exponent_gt (hu_pos r hr.le) hur_lt1 (by linarith)
      simpa using sub_pos.mpr h1
    have hrN_mono : StrictMonoOn (fun s : ℝ ↦ s ^ (N - 1) * deriv u s) (Icc 0 1) :=
      strictMonoOn_of_deriv_pos (convex_Icc 0 1)
        ((continuous_pow (N - 1)).mul hv_cont).continuousOn fun r hr ↦ by
          rw [interior_Icc] at hr
          rw [(hasDerivAt_pow_mul_of_radODE hN hr.1 (hv_deriv r hr.1)).deriv]
          exact mul_pos (pow_pos hr.1 _) (hg_pos r hr.1)
    have h0_eq : (0 : ℝ) ^ (N - 1) * deriv u 0 = 0 := by rw [hu_d0, mul_zero]
    have hgt := hrN_mono ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_lt_one
    dsimp only at hgt
    rw [h0_eq, one_pow, one_mul] at hgt
    linarith [hv_nonpos 1 zero_lt_one]
  -- Step 2: A priori bound `u r < radBox p (max 1 ((u 0)^p / p))` from energy monotonicity.
  set M : ℝ := radBox p (max 1 ((u 0) ^ p / p))
  have hu_lt_M : ∀ r : ℝ, 0 ≤ r → u r < M := fun r hr ↦ by
    have hE_mono := radEnergy_antitone hN hp le_rfl hr hu_cont.continuousOn hv_cont.continuousOn
      (fun t _ ↦ hu_deriv t) (fun t ht ↦ hv_deriv t ht.1)
    have hE0 : radEnergy p (u 0) (deriv u 0) ≤ max 1 ((u 0) ^ p / p) := by
      rw [radEnergy_def, hu_d0, max_eq_right (hu_pos 0 le_rfl).le]
      have hsq : 0 ≤ (u 0) ^ 2 / 2 := by positivity
      linarith [le_max_right (1 : ℝ) ((u 0) ^ p / p)]
    have hle := le_radBox_sub_two_of_radEnergy_le hp (hE_mono.trans hE0)
    dsimp only [M]; linarith
  -- Step 3: Uniqueness of the singular ODE on `[0, T]` for every `T > 0`.
  have hu_spec := radU_spec hN hp (hu_pos 0 le_rfl).le
  have heq : ∀ r : ℝ, 0 ≤ r →
      u r = radU N hN hp (u 0) r ∧ deriv u r = radV N hN hp (u 0) r := by
    intro r hr
    set T : ℝ := r + 1
    have hT : 0 < T := by dsimp only [T]; linarith
    have hK := gLipConst_pos hp (M := M)
    have huniq := singularODE_unique_on hN hT hK (H := fun _ y ↦ gClamp p M y)
      hu_cont.continuousOn hv_cont.continuousOn
      hu_spec.2.2.1.continuousOn hu_spec.2.2.2.1.continuousOn
      hu_spec.1.symm hu_d0 hu_spec.2.1
      ((continuous_pow (N - 1)).mul
        (((continuous_gClamp hp (M := M)).comp hu_cont).sub
          ((continuous_gClamp hp (M := M)).comp hu_spec.2.2.1))).continuousOn
      (fun t _ ↦ abs_gClamp_sub_le hp (u t) (radU N hN hp (u 0) t))
      (fun t _ ↦ hu_deriv t)
      (fun t ht ↦ by
        rw [gClamp_eq_gExt (hu_lt_M t ht.1.le).le]
        exact hv_deriv t ht.1)
      (fun t ht ↦ hu_spec.2.2.2.2.2.1 t ht.1)
      (fun t ht ↦ by
        rw [gClamp_eq_gExt (hu_spec.2.2.2.2.1 t ht.1.le).le]
        exact hu_spec.2.2.2.2.2.2 t ht.1)
    exact huniq r ⟨hr, by dsimp only [T]; linarith⟩
  -- Step 4: Conclude `u 0 ∈ shootGround` by trichotomy.
  refine ⟨?_, heq⟩
  rcases (shoot_trichotomy hN hp h1_lt_u0).1 with hneg | hgr | hpos
  · obtain ⟨_, b, hb, _, hub⟩ := hneg
    linarith [hu_pos b hb.le, (heq b hb.le).1, hub]
  · exact hgr
  · obtain ⟨_, r₀, hr₀, _, hvr₀⟩ := hpos
    linarith [hv_nonpos r₀ hr₀, (heq r₀ hr₀.le).2, hvr₀]

/-- Uniqueness of Morse-index-one positive strictly-decreasing `C²` radial ground states:
any two such solutions `u₁, u₂` of `-u'' - ((N - 1)/r) u' + u = u^(p - 1)` on `[0, ∞)` whose
linearized variations `radPhi (u_i 0)` vanish at most once on `(0, ∞)` agree identically on
`[0, ∞)`. -/
theorem radialGround_unique_of_morseOne {N : ℕ} (hN : 1 ≤ N) {p : ℝ} (hp : 2 < p)
    {u₁ u₂ : ℝ → ℝ}
    (hu₁_c2 : ContDiff ℝ 2 u₁) (hu₁_pos : ∀ r : ℝ, 0 ≤ r → 0 < u₁ r)
    (hu₁_anti : StrictAntiOn u₁ (Ici 0)) (hu₁_d0 : deriv u₁ 0 = 0)
    (hu₁_ode : ∀ r : ℝ, 0 < r →
      -(deriv (deriv u₁) r) - ((N : ℝ) - 1) / r * deriv u₁ r + u₁ r = (u₁ r) ^ (p - 1))
    (hm₁ : ∀ r₁ r₂ : ℝ, 0 < r₁ → r₁ < r₂ →
      radPhi N hN hp (u₁ 0) r₁ = 0 → radPhi N hN hp (u₁ 0) r₂ ≠ 0)
    (hu₂_c2 : ContDiff ℝ 2 u₂) (hu₂_pos : ∀ r : ℝ, 0 ≤ r → 0 < u₂ r)
    (hu₂_anti : StrictAntiOn u₂ (Ici 0)) (hu₂_d0 : deriv u₂ 0 = 0)
    (hu₂_ode : ∀ r : ℝ, 0 < r →
      -(deriv (deriv u₂) r) - ((N : ℝ) - 1) / r * deriv u₂ r + u₂ r = (u₂ r) ^ (p - 1))
    (hm₂ : ∀ r₁ r₂ : ℝ, 0 < r₁ → r₁ < r₂ →
      radPhi N hN hp (u₂ 0) r₁ = 0 → radPhi N hN hp (u₂ 0) r₂ ≠ 0) :
    ∀ r : ℝ, 0 ≤ r → u₁ r = u₂ r := by
  obtain ⟨hα₁, heq₁⟩ :=
    radialGround_eq_radU hN hp hu₁_c2 hu₁_pos hu₁_anti hu₁_d0 hu₁_ode
  obtain ⟨hα₂, heq₂⟩ :=
    radialGround_eq_radU hN hp hu₂_c2 hu₂_pos hu₂_anti hu₂_d0 hu₂_ode
  have h0 : u₁ 0 = u₂ 0 := shootGround_unique_of_morseOne hN hp hα₁ hα₂ hm₁ hm₂
  intro r hr
  rw [(heq₁ r hr).1, (heq₂ r hr).1, h0]

end KwongUniqueness

end TauCeti
