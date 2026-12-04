module

public import PaperLib.Analysis.RotationalWaterWaves.CriticalContraction

/-!
# Difference-System Cubic, Quartic, and Kinetic Flow-Force Terms

This module establishes the slicewise difference bounds for the cubic-transverse, quartic, and
kinetic-cubic flow-force remainder integrals (Terms 6, 7, and 8) of two small-amplitude
supercritical Dubreil--Jacotin height solutions.

## Main declarations

- `WaterWave.diff_flowForce_cubic_quartic_slice`: slicewise difference bounds for Terms 6 and 7.
- `WaterWave.diff_flowForce_kinetic_slice`: slicewise difference bound for Term 8.
-/

@[expose] public section

namespace WaterWave

open Filter MeasureTheory Set intervalIntegral
open scoped Topology

section DifferenceFlowForceTerms

/-- Elementary cubic-sum inequality: $|a + b|^3 \le 8 (|a|^3 + |b|^3)$. -/
private lemma abs_add_cube_le (a b : ℝ) : |a + b| ^ 3 ≤ 8 * (|a| ^ 3 + |b| ^ 3) := by
  rcases le_total |a| |b| with h | h
  · have h1 : |a + b| ≤ 2 * |b| := by linarith only [abs_add_le a b, h]
    have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 3
    have h3 : (2 * |b|) ^ 3 = 8 * |b| ^ 3 := by ring
    have h4 : 0 ≤ |a| ^ 3 := pow_nonneg (abs_nonneg _) 3
    linarith only [h2, h3, h4]
  · have h1 : |a + b| ≤ 2 * |a| := by linarith only [abs_add_le a b, h]
    have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 3
    have h3 : (2 * |a|) ^ 3 = 8 * |a| ^ 3 := by ring
    have h4 : 0 ≤ |b| ^ 3 := pow_nonneg (abs_nonneg _) 3
    linarith only [h2, h3, h4]

/-- Elementary quartic-difference factor bound:
$|a^3 + a^2 b + a b^2 + b^3| \le 4 (|a|^3 + |b|^3)$. -/
private lemma abs_quartic_factor_le (a b : ℝ) :
    |a ^ 3 + a ^ 2 * b + a * b ^ 2 + b ^ 3| ≤ 4 * (|a| ^ 3 + |b| ^ 3) := by
  have htri : |a ^ 3 + a ^ 2 * b + a * b ^ 2 + b ^ 3| ≤
      |a| ^ 3 + |a| ^ 2 * |b| + |a| * |b| ^ 2 + |b| ^ 3 := by
    have h1 := abs_add_le (a ^ 3 + a ^ 2 * b + a * b ^ 2) (b ^ 3)
    have h2 := abs_add_le (a ^ 3 + a ^ 2 * b) (a * b ^ 2)
    have h3 := abs_add_le (a ^ 3) (a ^ 2 * b)
    rw [abs_pow] at h1
    rw [abs_mul, abs_pow] at h2
    rw [abs_pow, abs_mul, abs_pow] at h3
    linarith only [h1, h2, h3]
  have ha3 : 0 ≤ |a| ^ 3 := pow_nonneg (abs_nonneg _) 3
  have hb3 : 0 ≤ |b| ^ 3 := pow_nonneg (abs_nonneg _) 3
  rcases le_total |a| |b| with h | h
  · have h1 : |a| ^ 2 * |b| ≤ |b| ^ 3 := by
      have := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) h 2) (abs_nonneg b)
      linarith only [this, show |b| ^ 2 * |b| = |b| ^ 3 by ring]
    have h2 : |a| * |b| ^ 2 ≤ |b| ^ 3 := by
      have := mul_le_mul_of_nonneg_right h (sq_nonneg |b|)
      linarith only [this, show |b| * |b| ^ 2 = |b| ^ 3 by ring]
    linarith only [htri, h1, h2, ha3, hb3]
  · have h1 : |a| ^ 2 * |b| ≤ |a| ^ 3 := by
      have := mul_le_mul_of_nonneg_left h (sq_nonneg |a|)
      linarith only [this, show |a| ^ 2 * |a| = |a| ^ 3 by ring]
    have h2 : |a| * |b| ^ 2 ≤ |a| ^ 3 := by
      have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) h 2) (abs_nonneg a)
      linarith only [this, show |a| * |a| ^ 2 = |a| ^ 3 by ring]
    linarith only [htri, h1, h2, ha3, hb3]

/-- Subadditivity of `Real.sqrt` on nonnegative reals. -/
private lemma sqrt_add_le_add_sqrt {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b :=
  Real.sqrt_le_iff.mpr ⟨by positivity, by
    nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb, Real.sqrt_nonneg a, Real.sqrt_nonneg b]⟩

/-- Shared laminar-profile positivity, continuity, and mode-ratio bounds on `[0, 1]`. -/
private lemma diff_terms_slice_setup {mH MH s : ℝ} {ω : ℝ → ℝ}
    (hmH : 0 < mH) (hMH : mH ≤ MH) (hω : ContinuousOn ω (Icc (0 : ℝ) 1))
    (hs : IsAdmissibleLaminarSpeed (vorticityPrimitive ω) s)
    (hI_lo : (1 / 2 : ℝ) ≤ laminarDispersionIntegral (vorticityPrimitive ω) s)
    (hHp_b : ∀ p ∈ Icc (0 : ℝ) 1,
      mH ≤ laminarDerivProfile (vorticityPrimitive ω) s p ∧
        laminarDerivProfile (vorticityPrimitive ω) s p ≤ MH) :
    let Ω := vorticityPrimitive ω
    0 < MH ∧ ContinuousOn Ω (Icc (0 : ℝ) 1) ∧
      ContinuousOn (laminarDerivProfile Ω s) (Icc (0 : ℝ) 1) ∧
      0 < laminarDispersionIntegral Ω s ∧
      (∀ p ∈ Icc (0 : ℝ) 1, 0 < laminarDerivProfile Ω s p) ∧
      (∀ p ∈ Icc (0 : ℝ) 1, laminarDerivProfile Ω s p ≠ 0) ∧
      (∀ p ∈ Icc (0 : ℝ) 1,
        0 ≤ (laminarDerivProfile Ω s p) ^ 3 / laminarDispersionIntegral Ω s ∧
        (laminarDerivProfile Ω s p) ^ 3 / laminarDispersionIntegral Ω s ≤ 2 * MH ^ 3) := by
  intro Ω
  have hMH_pos : 0 < MH := hmH.trans_le hMH
  have hΩ := continuousOn_vorticityPrimitive_Icc hω
  have hcHp := continuousOn_laminarDerivProfile hΩ hs
  have hIpos : 0 < laminarDispersionIntegral Ω s := by linarith only [hI_lo]
  have hHp_pos : ∀ p ∈ Icc (0 : ℝ) 1, 0 < laminarDerivProfile Ω s p :=
    fun p hp ↦ hmH.trans_le (hHp_b p hp).1
  have hHp_ne : ∀ p ∈ Icc (0 : ℝ) 1, laminarDerivProfile Ω s p ≠ 0 :=
    fun p hp ↦ (hHp_pos p hp).ne'
  refine ⟨hMH_pos, hΩ, hcHp, hIpos, hHp_pos, hHp_ne, fun p hp ↦ ?_⟩
  refine ⟨div_nonneg (pow_nonneg (hHp_pos p hp).le 3) hIpos.le, ?_⟩
  rw [div_le_iff₀ hIpos]
  have h3 := pow_le_pow_left₀ (hHp_pos p hp).le (hHp_b p hp).2 3
  have hm := mul_le_mul_of_nonneg_left hI_lo (show (0 : ℝ) ≤ 2 * MH ^ 3 by positivity)
  linarith only [h3, hm]

/-- Slicewise difference bound on the cubic-transverse flow-force integral (Term 6). -/
private lemma diff_flowForce_cubic_slice {mH MH B_A γ s ε : ℝ} {ω : ℝ → ℝ}
    {u₁ u₂ : ℝ → ℝ → ℝ}
    (hmH : 0 < mH) (hMH : mH ≤ MH) (hBA : 0 < B_A)
    (hω : ContinuousOn ω (Icc (0 : ℝ) 1))
    (hs : IsAdmissibleLaminarSpeed (vorticityPrimitive ω) s)
    (hI_lo : (1 / 2 : ℝ) ≤ laminarDispersionIntegral (vorticityPrimitive ω) s)
    (hHp_b : ∀ p ∈ Icc (0 : ℝ) 1,
      mH ≤ laminarDerivProfile (vorticityPrimitive ω) s p ∧
        laminarDerivProfile (vorticityPrimitive ω) s p ≤ MH)
    (hμ_pos : 0 < criticalExcess (vorticityPrimitive ω) s)
    (hμ_le1 : criticalExcess (vorticityPrimitive ω) s ≤ 1)
    (hε_1 : ε ≤ 1)
    (hu₁ : IsDubreilJacotinHeightSolution γ ω (laminarBernoulli (vorticityPrimitive ω) s) u₁)
    (hu₂ : IsDubreilJacotinHeightSolution γ ω (laminarBernoulli (vorticityPrimitive ω) s) u₂)
    (hsmall₁ : ∀ q : ℝ, ∀ p ∈ Icc (0 : ℝ) 1,
      |u₁ q p - laminarHeightProfile (vorticityPrimitive ω) s p| + |stripDerivQ u₁ q p| +
        |stripDerivP u₁ q p - laminarDerivProfile (vorticityPrimitive ω) s p| < ε)
    (hsmall₂ : ∀ q : ℝ, ∀ p ∈ Icc (0 : ℝ) 1,
      |u₂ q p - laminarHeightProfile (vorticityPrimitive ω) s p| + |stripDerivQ u₂ q p| +
        |stripDerivP u₂ q p - laminarDerivProfile (vorticityPrimitive ω) s p| < ε)
    (q : ℝ)
    (hA₁_orb : |waveAmp (vorticityPrimitive ω) s u₁ q| ≤
      B_A * criticalExcess (vorticityPrimitive ω) s)
    (hA₂_orb : |waveAmp (vorticityPrimitive ω) s u₂ q| ≤
      B_A * criticalExcess (vorticityPrimitive ω) s)
    (hvp₁_sq : (∫ p in (0 : ℝ)..1, ((stripDerivP u₁ q p -
        laminarDerivProfile (vorticityPrimitive ω) s p) -
        waveAmp (vorticityPrimitive ω) s u₁ q *
          ((laminarDerivProfile (vorticityPrimitive ω) s p) ^ 3 /
            laminarDispersionIntegral (vorticityPrimitive ω) s)) ^ 2) ≤
      MH ^ 3 * waveTransverseEnergy (vorticityPrimitive ω) s u₁ q)
    (hvp₂_sq : (∫ p in (0 : ℝ)..1, ((stripDerivP u₂ q p -
        laminarDerivProfile (vorticityPrimitive ω) s p) -
        waveAmp (vorticityPrimitive ω) s u₂ q *
          ((laminarDerivProfile (vorticityPrimitive ω) s p) ^ 3 /
            laminarDispersionIntegral (vorticityPrimitive ω) s)) ^ 2) ≤
      MH ^ 3 * waveTransverseEnergy (vorticityPrimitive ω) s u₂ q) :
    let Ω := vorticityPrimitive ω
    let μ := criticalExcess Ω s
    let A₁ := waveAmp Ω s u₁ q
    let A₂ := waveAmp Ω s u₂ q
    let Ad := A₂ - A₁
    let Ev₁ := waveTransverseEnergy Ω s u₁ q
    let Ev₂ := waveTransverseEnergy Ω s u₂ q
    let Evd := waveDiffTransverseEnergy Ω s u₁ u₂ q
    let Mvp : ℝ := 1 + 2 * MH ^ 3 * B_A
    let Cc : ℝ := 2 * MH ^ 3 * B_A
    let K₆ : ℝ := (1 / mH ^ 4) * (3 * Cc ^ 2 * Real.sqrt (MH ^ 3) +
      12 * MH ^ 3 * Cc * Real.sqrt (MH ^ 3) +
      (6 * Cc + 2 * Mvp) * MH ^ 3 + 6 * MH ^ 6)
    |(∫ p in (0 : ℝ)..1, ((stripDerivP u₂ q p - laminarDerivProfile Ω s p) ^ 3 -
        (A₂ * ((laminarDerivProfile Ω s p) ^ 3 / laminarDispersionIntegral Ω s)) ^ 3) /
        (laminarDerivProfile Ω s p) ^ 4) -
      (∫ p in (0 : ℝ)..1, ((stripDerivP u₁ q p - laminarDerivProfile Ω s p) ^ 3 -
        (A₁ * ((laminarDerivProfile Ω s p) ^ 3 / laminarDispersionIntegral Ω s)) ^ 3) /
        (laminarDerivProfile Ω s p) ^ 4)| ≤
      K₆ * (μ * |Ad| * (Real.sqrt Ev₁ + Real.sqrt Ev₂) + |Ad| * (Ev₁ + Ev₂) +
        μ * Real.sqrt μ * Real.sqrt Evd +
        Real.sqrt Evd * (Real.sqrt Ev₁ + Real.sqrt Ev₂)) := by
  intro Ω μ A₁ A₂ Ad Ev₁ Ev₂ Evd Mvp Cc K₆
  obtain ⟨hMH_pos, _, hcHp, hIpos, hHp_pos, hHp_ne, hr_b⟩ :=
    diff_terms_slice_setup hmH hMH hω hs hI_lo hHp_b
  have hcP₁ := (hu₁.continuousOn_slice_jet q).2.2
  have hcP₂ := (hu₂.continuousOn_slice_jet q).2.2
  have hEv₁_nn : 0 ≤ Ev₁ := (slice_v1_sq_le_Ev hω hs hmH hHp_b hu₁ q).1
  have hEv₂_nn : 0 ≤ Ev₂ := (slice_v1_sq_le_Ev hω hs hmH hHp_b hu₂ q).1
  obtain ⟨hEvd_nn, _, _, hvpd_sq, _, hvpd_L1⟩ :=
    diff_slice_Ev_bounds hω hs hmH hMH hHp_b hu₁ hu₂ q
  set wp₁ : ℝ → ℝ := fun p ↦ stripDerivP u₁ q p - laminarDerivProfile Ω s p
  set wp₂ : ℝ → ℝ := fun p ↦ stripDerivP u₂ q p - laminarDerivProfile Ω s p
  set r : ℝ → ℝ := fun p ↦ (laminarDerivProfile Ω s p) ^ 3 / laminarDispersionIntegral Ω s
  set c₁ : ℝ → ℝ := fun p ↦ A₁ * r p
  set c₂ : ℝ → ℝ := fun p ↦ A₂ * r p
  set vp₁ : ℝ → ℝ := fun p ↦ wp₁ p - c₁ p
  set vp₂ : ℝ → ℝ := fun p ↦ wp₂ p - c₂ p
  set vpd : ℝ → ℝ := fun p ↦ vp₂ p - vp₁ p
  have hcwp₁ : ContinuousOn wp₁ (Icc (0 : ℝ) 1) := hcP₁.sub hcHp
  have hcwp₂ : ContinuousOn wp₂ (Icc (0 : ℝ) 1) := hcP₂.sub hcHp
  have hcr : ContinuousOn r (Icc (0 : ℝ) 1) := (hcHp.pow 3).div_const _
  have hcc₁ : ContinuousOn c₁ (Icc (0 : ℝ) 1) := continuousOn_const.mul hcr
  have hcc₂ : ContinuousOn c₂ (Icc (0 : ℝ) 1) := continuousOn_const.mul hcr
  have hcvp₁ : ContinuousOn vp₁ (Icc (0 : ℝ) 1) := hcwp₁.sub hcc₁
  have hcvp₂ : ContinuousOn vp₂ (Icc (0 : ℝ) 1) := hcwp₂.sub hcc₂
  have hcvpd : ContinuousOn vpd (Icc (0 : ℝ) 1) := hcvp₂.sub hcvp₁
  have hvpd_eq : ∀ p : ℝ,
      vpd p = (stripDerivP u₂ q p - stripDerivP u₁ q p) - Ad * r p := fun p ↦ by
    dsimp only [vpd, vp₁, vp₂, wp₁, wp₂, c₁, c₂, Ad]; ring
  have hc_b : ∀ p ∈ Icc (0 : ℝ) 1,
      |c₁ p| ≤ Cc * μ ∧ |c₂ p| ≤ Cc * μ := fun p hp ↦ by
    have ⟨hr0, hr2⟩ := hr_b p hp
    constructor
    · rw [show c₁ p = A₁ * r p from rfl, abs_mul, abs_of_nonneg hr0]
      have := mul_le_mul hA₁_orb hr2 hr0 (by positivity)
      linarith only [this, show B_A * μ * (2 * MH ^ 3) = Cc * μ by dsimp only [Cc]; ring]
    · rw [show c₂ p = A₂ * r p from rfl, abs_mul, abs_of_nonneg hr0]
      have := mul_le_mul hA₂_orb hr2 hr0 (by positivity)
      linarith only [this, show B_A * μ * (2 * MH ^ 3) = Cc * μ by dsimp only [Cc]; ring]
  have hwp_le1 : ∀ p ∈ Icc (0 : ℝ) 1, |wp₁ p| ≤ 1 ∧ |wp₂ p| ≤ 1 := fun p hp ↦ by
    have h1 := hsmall₁ q p hp; have h2 := hsmall₂ q p hp
    exact ⟨by linarith only [h1, hε_1, abs_nonneg (u₁ q p - laminarHeightProfile Ω s p),
        abs_nonneg (stripDerivQ u₁ q p)],
      by linarith only [h2, hε_1, abs_nonneg (u₂ q p - laminarHeightProfile Ω s p),
        abs_nonneg (stripDerivQ u₂ q p)]⟩
  have hvp_b : ∀ p ∈ Icc (0 : ℝ) 1, |vp₁ p| ≤ Mvp ∧ |vp₂ p| ≤ Mvp := fun p hp ↦ by
    have ⟨hw1, hw2⟩ := hwp_le1 p hp; have ⟨hc1, hc2⟩ := hc_b p hp
    have hCcμ : Cc * μ ≤ Cc := by
      have := mul_le_mul_of_nonneg_left hμ_le1 (show (0 : ℝ) ≤ Cc by positivity)
      linarith only [this]
    exact ⟨(abs_sub (wp₁ p) (c₁ p)).trans
        (by dsimp only [Mvp]; linarith only [hw1, hc1, hCcμ]),
      (abs_sub (wp₂ p) (c₂ p)).trans
        (by dsimp only [Mvp]; linarith only [hw2, hc2, hCcμ])⟩
  have hvp₁_L1 : (∫ p in (0 : ℝ)..1, |vp₁ p|) ≤ Real.sqrt (MH ^ 3) * Real.sqrt Ev₁ := by
    have hcs := abs_interval_mul_le_sqrt hcvp₁.abs (continuousOn_const (c := (1 : ℝ)))
    simp only [mul_one, sq_abs, one_pow, intervalIntegral.integral_const, sub_zero,
      smul_eq_mul, Real.sqrt_one] at hcs
    rw [abs_of_nonneg (integral_nonneg zero_le_one fun _ _ ↦ abs_nonneg _)] at hcs
    rw [← Real.sqrt_mul (pow_nonneg hMH_pos.le 3)]
    exact hcs.trans (Real.sqrt_le_sqrt hvp₁_sq)
  have hvpd_L1' : (∫ p in (0 : ℝ)..1, |vpd p|) ≤ Real.sqrt (MH ^ 3) * Real.sqrt Evd := by
    simpa only [hvpd_eq] using hvpd_L1
  have hvpd_sq' : (∫ p in (0 : ℝ)..1, vpd p ^ 2) ≤ MH ^ 3 * Evd := by
    simpa only [hvpd_eq] using hvpd_sq
  have hvpd_vp1 : (∫ p in (0 : ℝ)..1, |vpd p| * |vp₁ p|) ≤
      MH ^ 3 * (Real.sqrt Evd * Real.sqrt Ev₁) := by
    have hcs := abs_interval_mul_le_sqrt hcvpd.abs hcvp₁.abs
    simp only [sq_abs] at hcs
    rw [abs_of_nonneg
      (integral_nonneg zero_le_one fun _ _ ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _))] at hcs
    have h1 := (Real.sqrt_le_sqrt hvpd_sq').trans_eq (Real.sqrt_mul (pow_nonneg hMH_pos.le 3) Evd)
    have h2 := (Real.sqrt_le_sqrt hvp₁_sq).trans_eq
      (Real.sqrt_mul (pow_nonneg hMH_pos.le 3) Ev₁)
    have hm := mul_le_mul h1 h2 (Real.sqrt_nonneg _) (by positivity)
    have hsq : Real.sqrt (MH ^ 3) * Real.sqrt (MH ^ 3) = MH ^ 3 :=
      Real.mul_self_sqrt (pow_nonneg hMH_pos.le 3)
    have hmul : Real.sqrt (MH ^ 3) * Real.sqrt Evd * (Real.sqrt (MH ^ 3) * Real.sqrt Ev₁) =
        MH ^ 3 * (Real.sqrt Evd * Real.sqrt Ev₁) := by
      calc Real.sqrt (MH ^ 3) * Real.sqrt Evd * (Real.sqrt (MH ^ 3) * Real.sqrt Ev₁)
          = (Real.sqrt (MH ^ 3) * Real.sqrt (MH ^ 3)) * (Real.sqrt Evd * Real.sqrt Ev₁) := by ring
        _ = MH ^ 3 * (Real.sqrt Evd * Real.sqrt Ev₁) := by rw [hsq]
    linarith only [hcs, hm, hmul]
  have hvpd_vp2 : (∫ p in (0 : ℝ)..1, |vpd p| * |vp₂ p|) ≤
      MH ^ 3 * (Real.sqrt Evd * Real.sqrt Ev₂) := by
    have hcs := abs_interval_mul_le_sqrt hcvpd.abs hcvp₂.abs
    simp only [sq_abs] at hcs
    rw [abs_of_nonneg
      (integral_nonneg zero_le_one fun _ _ ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _))] at hcs
    have h1 := (Real.sqrt_le_sqrt hvpd_sq').trans_eq (Real.sqrt_mul (pow_nonneg hMH_pos.le 3) Evd)
    have h2 := (Real.sqrt_le_sqrt hvp₂_sq).trans_eq
      (Real.sqrt_mul (pow_nonneg hMH_pos.le 3) Ev₂)
    have hm := mul_le_mul h1 h2 (Real.sqrt_nonneg _) (by positivity)
    have hsq : Real.sqrt (MH ^ 3) * Real.sqrt (MH ^ 3) = MH ^ 3 :=
      Real.mul_self_sqrt (pow_nonneg hMH_pos.le 3)
    have hmul : Real.sqrt (MH ^ 3) * Real.sqrt Evd * (Real.sqrt (MH ^ 3) * Real.sqrt Ev₂) =
        MH ^ 3 * (Real.sqrt Evd * Real.sqrt Ev₂) := by
      calc Real.sqrt (MH ^ 3) * Real.sqrt Evd * (Real.sqrt (MH ^ 3) * Real.sqrt Ev₂)
          = (Real.sqrt (MH ^ 3) * Real.sqrt (MH ^ 3)) * (Real.sqrt Evd * Real.sqrt Ev₂) := by ring
        _ = MH ^ 3 * (Real.sqrt Evd * Real.sqrt Ev₂) := by rw [hsq]
    linarith only [hcs, hm, hmul]
  have hμ2_le : μ ^ 2 ≤ μ * Real.sqrt μ := by
    have hsq : Real.sqrt μ ≤ 1 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hμ_le1
    have h1 : μ ≤ Real.sqrt μ := by
      have hm := mul_le_mul_of_nonneg_left hsq (Real.sqrt_nonneg μ)
      rw [Real.mul_self_sqrt hμ_pos.le, mul_one] at hm; exact hm
    have := mul_le_mul_of_nonneg_left h1 hμ_pos.le
    linarith only [this, show μ * μ = μ ^ 2 by ring]
  change |(∫ p in (0 : ℝ)..1, (wp₂ p ^ 3 - c₂ p ^ 3) / (laminarDerivProfile Ω s p) ^ 4) -
      (∫ p in (0 : ℝ)..1, (wp₁ p ^ 3 - c₁ p ^ 3) / (laminarDerivProfile Ω s p) ^ 4)| ≤ _
  have hi2 : IntervalIntegrable
      (fun p ↦ (wp₂ p ^ 3 - c₂ p ^ 3) / (laminarDerivProfile Ω s p) ^ 4) volume 0 1 :=
    (((hcwp₂.pow 3).sub (hcc₂.pow 3)).div (hcHp.pow 4) fun p hp ↦
      pow_ne_zero 4 (hHp_ne p hp)).intervalIntegrable_of_Icc zero_le_one
  have hi1 : IntervalIntegrable
      (fun p ↦ (wp₁ p ^ 3 - c₁ p ^ 3) / (laminarDerivProfile Ω s p) ^ 4) volume 0 1 :=
    (((hcwp₁.pow 3).sub (hcc₁.pow 3)).div (hcHp.pow 4) fun p hp ↦
      pow_ne_zero 4 (hHp_ne p hp)).intervalIntegrable_of_Icc zero_le_one
  rw [← integral_sub hi2 hi1]
  have hdiff_c : ContinuousOn (fun p ↦
      (wp₂ p ^ 3 - c₂ p ^ 3) / (laminarDerivProfile Ω s p) ^ 4 -
      (wp₁ p ^ 3 - c₁ p ^ 3) / (laminarDerivProfile Ω s p) ^ 4) (Icc (0 : ℝ) 1) :=
    (((hcwp₂.pow 3).sub (hcc₂.pow 3)).div (hcHp.pow 4) fun p hp ↦
      pow_ne_zero 4 (hHp_ne p hp)).sub
    (((hcwp₁.pow 3).sub (hcc₁.pow 3)).div (hcHp.pow 4) fun p hp ↦
      pow_ne_zero 4 (hHp_ne p hp))
  have hmaj_c : ContinuousOn (fun p ↦ (1 / mH ^ 4) *
      (3 * Cc ^ 2 * μ ^ 2 * |vpd p| + 12 * MH ^ 3 * Cc * μ * |Ad| * |vp₁ p| +
        (3 * Cc + 2 * Mvp) * (|vpd p| * |vp₂ p| + |vpd p| * |vp₁ p|) +
        6 * MH ^ 3 * |Ad| * vp₁ p ^ 2)) (Icc (0 : ℝ) 1) :=
    continuousOn_const.mul ((((continuousOn_const.mul hcvpd.abs).add
      (continuousOn_const.mul hcvp₁.abs)).add
      (continuousOn_const.mul ((hcvpd.abs.mul hcvp₂.abs).add
        (hcvpd.abs.mul hcvp₁.abs)))).add (continuousOn_const.mul (hcvp₁.pow 2)))
  have hpt : ∀ p ∈ Icc (0 : ℝ) 1,
      |(wp₂ p ^ 3 - c₂ p ^ 3) / (laminarDerivProfile Ω s p) ^ 4 -
        (wp₁ p ^ 3 - c₁ p ^ 3) / (laminarDerivProfile Ω s p) ^ 4| ≤
      (1 / mH ^ 4) * (3 * Cc ^ 2 * μ ^ 2 * |vpd p| + 12 * MH ^ 3 * Cc * μ * |Ad| * |vp₁ p| +
        (3 * Cc + 2 * Mvp) * (|vpd p| * |vp₂ p| + |vpd p| * |vp₁ p|) +
        6 * MH ^ 3 * |Ad| * vp₁ p ^ 2) := fun p hp ↦ by
    have hnum_eq : (wp₂ p ^ 3 - c₂ p ^ 3) - (wp₁ p ^ 3 - c₁ p ^ 3) =
        3 * c₂ p ^ 2 * vpd p + 3 * (c₂ p - c₁ p) * (c₂ p + c₁ p) * vp₁ p +
        3 * c₂ p * vpd p * (vp₂ p + vp₁ p) + 3 * (c₂ p - c₁ p) * vp₁ p ^ 2 +
        vpd p * (vp₂ p ^ 2 + vp₂ p * vp₁ p + vp₁ p ^ 2) := by
      have h1 : wp₁ p = c₁ p + vp₁ p := by dsimp only [vp₁]; ring
      have h2 : wp₂ p = c₂ p + vp₂ p := by dsimp only [vp₂]; ring
      rw [h1, h2]; dsimp only [vpd]; ring
    have hsub_eq : (wp₂ p ^ 3 - c₂ p ^ 3) / (laminarDerivProfile Ω s p) ^ 4 -
        (wp₁ p ^ 3 - c₁ p ^ 3) / (laminarDerivProfile Ω s p) ^ 4 =
        ((wp₂ p ^ 3 - c₂ p ^ 3) - (wp₁ p ^ 3 - c₁ p ^ 3)) /
          (laminarDerivProfile Ω s p) ^ 4 := by
      ring
    rw [hsub_eq, abs_div, abs_of_pos (pow_pos (hHp_pos p hp) 4), hnum_eq]
    have ⟨hc1, hc2⟩ := hc_b p hp
    have ⟨hr0, hr2⟩ := hr_b p hp
    have ⟨hvp1, hvp2⟩ := hvp_b p hp
    have hcd : |c₂ p - c₁ p| ≤ 2 * MH ^ 3 * |Ad| := by
      rw [show c₂ p - c₁ p = Ad * r p by dsimp only [c₁, c₂, Ad]; ring, abs_mul,
        abs_of_nonneg hr0]
      have := mul_le_mul_of_nonneg_left hr2 (abs_nonneg Ad); linarith only [this]
    have ht1 : |3 * c₂ p ^ 2 * vpd p| ≤ 3 * Cc ^ 2 * μ ^ 2 * |vpd p| := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3), abs_pow]
      have hsq := pow_le_pow_left₀ (abs_nonneg _) hc2 2
      have hm := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hsq (by norm_num : (0 : ℝ) ≤ 3)) (abs_nonneg (vpd p))
      linarith only [hm, show 3 * (Cc * μ) ^ 2 * |vpd p| = 3 * Cc ^ 2 * μ ^ 2 * |vpd p| by ring]
    have ht2 : |3 * (c₂ p - c₁ p) * (c₂ p + c₁ p) * vp₁ p| ≤
        12 * MH ^ 3 * Cc * μ * |Ad| * |vp₁ p| := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
      have hsum : |c₂ p + c₁ p| ≤ 2 * Cc * μ :=
        (abs_add_le _ _).trans (by linarith only [hc1, hc2])
      have hprod := mul_le_mul hcd hsum (abs_nonneg _) (by positivity)
      have hm := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hprod (by norm_num : (0 : ℝ) ≤ 3)) (abs_nonneg (vp₁ p))
      linarith only [hm, show 3 * (2 * MH ^ 3 * |Ad| * (2 * Cc * μ)) * |vp₁ p| =
        12 * MH ^ 3 * Cc * μ * |Ad| * |vp₁ p| by ring]
    have ht3 : |3 * c₂ p * vpd p * (vp₂ p + vp₁ p)| ≤
        3 * Cc * (|vpd p| * |vp₂ p| + |vpd p| * |vp₁ p|) := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
      have hc2' : |c₂ p| ≤ Cc :=
        hc2.trans (by
          have := mul_le_mul_of_nonneg_left hμ_le1 (show (0 : ℝ) ≤ Cc by positivity)
          linarith only [this])
      have hm1 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hc2' (by norm_num : (0 : ℝ) ≤ 3)) (abs_nonneg (vpd p))
      have hm2 := mul_le_mul hm1 (abs_add_le (vp₂ p) (vp₁ p)) (abs_nonneg _) (by positivity)
      linarith only [hm2, show 3 * Cc * |vpd p| * (|vp₂ p| + |vp₁ p|) =
        3 * Cc * (|vpd p| * |vp₂ p| + |vpd p| * |vp₁ p|) by ring]
    have ht4 : |3 * (c₂ p - c₁ p) * vp₁ p ^ 2| ≤ 6 * MH ^ 3 * |Ad| * vp₁ p ^ 2 := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3),
        abs_of_nonneg (sq_nonneg (vp₁ p))]
      have hm := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hcd (by norm_num : (0 : ℝ) ≤ 3)) (sq_nonneg (vp₁ p))
      linarith only [hm, show 3 * (2 * MH ^ 3 * |Ad|) * vp₁ p ^ 2 =
        6 * MH ^ 3 * |Ad| * vp₁ p ^ 2 by ring]
    have ht5 : |vpd p * (vp₂ p ^ 2 + vp₂ p * vp₁ p + vp₁ p ^ 2)| ≤
        2 * Mvp * (|vpd p| * |vp₂ p| + |vpd p| * |vp₁ p|) := by
      rw [abs_mul]
      have hq : |vp₂ p ^ 2 + vp₂ p * vp₁ p + vp₁ p ^ 2| ≤
          2 * Mvp * (|vp₂ p| + |vp₁ p|) := by
        have h1 := abs_add_le (vp₂ p ^ 2 + vp₂ p * vp₁ p) (vp₁ p ^ 2)
        have h2 := abs_add_le (vp₂ p ^ 2) (vp₂ p * vp₁ p)
        rw [abs_pow] at h1
        rw [abs_pow, abs_mul] at h2
        have ha : |vp₂ p| ^ 2 ≤ Mvp * |vp₂ p| := by
          rw [sq]; exact mul_le_mul_of_nonneg_right hvp2 (abs_nonneg _)
        have hb : |vp₁ p| ^ 2 ≤ Mvp * |vp₁ p| := by
          rw [sq]; exact mul_le_mul_of_nonneg_right hvp1 (abs_nonneg _)
        have hab : |vp₂ p| * |vp₁ p| ≤ Mvp * |vp₁ p| :=
          mul_le_mul_of_nonneg_right hvp2 (abs_nonneg _)
        have hM1 : 0 ≤ Mvp * |vp₂ p| := by positivity
        linarith only [h1, h2, ha, hb, hab, hM1]
      have hm := mul_le_mul_of_nonneg_left hq (abs_nonneg (vpd p))
      linarith only [hm, show |vpd p| * (2 * Mvp * (|vp₂ p| + |vp₁ p|)) =
        2 * Mvp * (|vpd p| * |vp₂ p| + |vpd p| * |vp₁ p|) by ring]
    have hnum_le : |3 * c₂ p ^ 2 * vpd p + 3 * (c₂ p - c₁ p) * (c₂ p + c₁ p) * vp₁ p +
        3 * c₂ p * vpd p * (vp₂ p + vp₁ p) + 3 * (c₂ p - c₁ p) * vp₁ p ^ 2 +
        vpd p * (vp₂ p ^ 2 + vp₂ p * vp₁ p + vp₁ p ^ 2)| ≤
        3 * Cc ^ 2 * μ ^ 2 * |vpd p| + 12 * MH ^ 3 * Cc * μ * |Ad| * |vp₁ p| +
        (3 * Cc + 2 * Mvp) * (|vpd p| * |vp₂ p| + |vpd p| * |vp₁ p|) +
        6 * MH ^ 3 * |Ad| * vp₁ p ^ 2 := by
      have h1 := abs_add_le
        (3 * c₂ p ^ 2 * vpd p + 3 * (c₂ p - c₁ p) * (c₂ p + c₁ p) * vp₁ p +
          3 * c₂ p * vpd p * (vp₂ p + vp₁ p) + 3 * (c₂ p - c₁ p) * vp₁ p ^ 2)
        (vpd p * (vp₂ p ^ 2 + vp₂ p * vp₁ p + vp₁ p ^ 2))
      have h2 := abs_add_le
        (3 * c₂ p ^ 2 * vpd p + 3 * (c₂ p - c₁ p) * (c₂ p + c₁ p) * vp₁ p +
          3 * c₂ p * vpd p * (vp₂ p + vp₁ p)) (3 * (c₂ p - c₁ p) * vp₁ p ^ 2)
      have h3 := abs_add_le
        (3 * c₂ p ^ 2 * vpd p + 3 * (c₂ p - c₁ p) * (c₂ p + c₁ p) * vp₁ p)
        (3 * c₂ p * vpd p * (vp₂ p + vp₁ p))
      have h4 := abs_add_le
        (3 * c₂ p ^ 2 * vpd p) (3 * (c₂ p - c₁ p) * (c₂ p + c₁ p) * vp₁ p)
      linarith only [h1, h2, h3, h4, ht1, ht2, ht3, ht4, ht5]
    have hden : mH ^ 4 ≤ (laminarDerivProfile Ω s p) ^ 4 :=
      pow_le_pow_left₀ hmH.le (hHp_b p hp).1 4
    have hdiv := div_le_div₀ (by positivity) hnum_le (pow_pos hmH 4) hden
    have hr : (3 * Cc ^ 2 * μ ^ 2 * |vpd p| + 12 * MH ^ 3 * Cc * μ * |Ad| * |vp₁ p| +
        (3 * Cc + 2 * Mvp) * (|vpd p| * |vp₂ p| + |vpd p| * |vp₁ p|) +
        6 * MH ^ 3 * |Ad| * vp₁ p ^ 2) / mH ^ 4 =
        (1 / mH ^ 4) * (3 * Cc ^ 2 * μ ^ 2 * |vpd p| + 12 * MH ^ 3 * Cc * μ * |Ad| * |vp₁ p| +
          (3 * Cc + 2 * Mvp) * (|vpd p| * |vp₂ p| + |vpd p| * |vp₁ p|) +
          6 * MH ^ 3 * |Ad| * vp₁ p ^ 2) := by ring
    linarith only [hdiv, hr]
  have hint := (intervalIntegral.abs_integral_le_integral_abs (μ := volume) zero_le_one).trans
    (integral_mono_on zero_le_one (hdiff_c.abs.intervalIntegrable_of_Icc zero_le_one)
      (hmaj_c.intervalIntegrable_of_Icc zero_le_one) hpt)
  have i1 : IntervalIntegrable (fun p ↦ |vpd p|) volume 0 1 :=
    hcvpd.abs.intervalIntegrable_of_Icc zero_le_one
  have i2 : IntervalIntegrable (fun p ↦ |vp₁ p|) volume 0 1 :=
    hcvp₁.abs.intervalIntegrable_of_Icc zero_le_one
  have i3 : IntervalIntegrable (fun p ↦ |vpd p| * |vp₂ p|) volume 0 1 :=
    (hcvpd.abs.mul hcvp₂.abs).intervalIntegrable_of_Icc zero_le_one
  have i4 : IntervalIntegrable (fun p ↦ |vpd p| * |vp₁ p|) volume 0 1 :=
    (hcvpd.abs.mul hcvp₁.abs).intervalIntegrable_of_Icc zero_le_one
  have i5 : IntervalIntegrable (fun p ↦ vp₁ p ^ 2) volume 0 1 :=
    (hcvp₁.pow 2).intervalIntegrable_of_Icc zero_le_one
  rw [intervalIntegral.integral_const_mul,
    integral_add (((i1.const_mul _).add (i2.const_mul _)).add ((i3.add i4).const_mul _))
      (i5.const_mul _),
    integral_add ((i1.const_mul _).add (i2.const_mul _)) ((i3.add i4).const_mul _),
    integral_add (i1.const_mul _) (i2.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_add i3 i4,
    intervalIntegral.integral_const_mul] at hint
  have ha : 3 * Cc ^ 2 * μ ^ 2 * (∫ p in (0 : ℝ)..1, |vpd p|) ≤
      (3 * Cc ^ 2 * Real.sqrt (MH ^ 3)) * (μ * Real.sqrt μ * Real.sqrt Evd) := by
    have h1 := mul_le_mul_of_nonneg_left hvpd_L1'
      (show (0 : ℝ) ≤ 3 * Cc ^ 2 * μ ^ 2 by positivity)
    have h2 := mul_le_mul_of_nonneg_right hμ2_le
      (show (0 : ℝ) ≤ 3 * Cc ^ 2 * Real.sqrt (MH ^ 3) * Real.sqrt Evd by positivity)
    linarith only [h1, h2]
  have hb : 12 * MH ^ 3 * Cc * μ * |Ad| * (∫ p in (0 : ℝ)..1, |vp₁ p|) ≤
      (12 * MH ^ 3 * Cc * Real.sqrt (MH ^ 3)) *
        (μ * |Ad| * (Real.sqrt Ev₁ + Real.sqrt Ev₂)) := by
    have h1 := mul_le_mul_of_nonneg_left hvp₁_L1
      (show (0 : ℝ) ≤ 12 * MH ^ 3 * Cc * μ * |Ad| by positivity)
    have h2 : Real.sqrt Ev₁ ≤ Real.sqrt Ev₁ + Real.sqrt Ev₂ := by
      linarith only [Real.sqrt_nonneg Ev₂]
    have h3 := mul_le_mul_of_nonneg_left h2
      (show (0 : ℝ) ≤ 12 * MH ^ 3 * Cc * Real.sqrt (MH ^ 3) * (μ * |Ad|) by positivity)
    linarith only [h1, h3]
  have hc : (3 * Cc + 2 * Mvp) * ((∫ p in (0 : ℝ)..1, |vpd p| * |vp₂ p|) +
        (∫ p in (0 : ℝ)..1, |vpd p| * |vp₁ p|)) ≤
      ((6 * Cc + 2 * Mvp) * MH ^ 3) * (Real.sqrt Evd * (Real.sqrt Ev₁ + Real.sqrt Ev₂)) := by
    have h1 := mul_le_mul_of_nonneg_left (add_le_add hvpd_vp2 hvpd_vp1)
      (show (0 : ℝ) ≤ 3 * Cc + 2 * Mvp by positivity)
    have h2 : 0 ≤ 3 * Cc * MH ^ 3 * (Real.sqrt Evd * (Real.sqrt Ev₁ + Real.sqrt Ev₂)) := by
      positivity
    linarith only [h1, h2]
  have hd : 6 * MH ^ 3 * |Ad| * (∫ p in (0 : ℝ)..1, vp₁ p ^ 2) ≤
      (6 * MH ^ 6) * (|Ad| * (Ev₁ + Ev₂)) := by
    have h1 := mul_le_mul_of_nonneg_left hvp₁_sq
      (show (0 : ℝ) ≤ 6 * MH ^ 3 * |Ad| by positivity)
    have h2 : 0 ≤ 6 * MH ^ 6 * |Ad| * Ev₂ := by positivity
    linarith only [h1, h2]
  have hsum := mul_le_mul_of_nonneg_left (add_le_add (add_le_add (add_le_add ha hb) hc) hd)
    (show (0 : ℝ) ≤ 1 / mH ^ 4 by positivity)
  have hA_nn : 0 ≤ μ * |Ad| * (Real.sqrt Ev₁ + Real.sqrt Ev₂) := by positivity
  have hB_nn : 0 ≤ |Ad| * (Ev₁ + Ev₂) := by positivity
  have hC_nn : 0 ≤ μ * Real.sqrt μ * Real.sqrt Evd := by positivity
  have hD_nn : 0 ≤ Real.sqrt Evd * (Real.sqrt Ev₁ + Real.sqrt Ev₂) := by positivity
  set S₆ : ℝ := μ * |Ad| * (Real.sqrt Ev₁ + Real.sqrt Ev₂) + |Ad| * (Ev₁ + Ev₂) +
    μ * Real.sqrt μ * Real.sqrt Evd + Real.sqrt Evd * (Real.sqrt Ev₁ + Real.sqrt Ev₂)
  have hfin : (1 / mH ^ 4) *
      ((3 * Cc ^ 2 * Real.sqrt (MH ^ 3)) * (μ * Real.sqrt μ * Real.sqrt Evd) +
        (12 * MH ^ 3 * Cc * Real.sqrt (MH ^ 3)) *
          (μ * |Ad| * (Real.sqrt Ev₁ + Real.sqrt Ev₂)) +
        ((6 * Cc + 2 * Mvp) * MH ^ 3) * (Real.sqrt Evd * (Real.sqrt Ev₁ + Real.sqrt Ev₂)) +
        (6 * MH ^ 6) * (|Ad| * (Ev₁ + Ev₂))) ≤ K₆ * S₆ := by
    have hm1 := mul_le_mul_of_nonneg_left (show μ * Real.sqrt μ * Real.sqrt Evd ≤ S₆ by
      dsimp only [S₆]; linarith only [hA_nn, hB_nn, hD_nn])
      (show (0 : ℝ) ≤ 3 * Cc ^ 2 * Real.sqrt (MH ^ 3) by positivity)
    have hm2 := mul_le_mul_of_nonneg_left
      (show μ * |Ad| * (Real.sqrt Ev₁ + Real.sqrt Ev₂) ≤ S₆ by
        dsimp only [S₆]; linarith only [hB_nn, hC_nn, hD_nn])
      (show (0 : ℝ) ≤ 12 * MH ^ 3 * Cc * Real.sqrt (MH ^ 3) by positivity)
    have hm3 := mul_le_mul_of_nonneg_left
      (show Real.sqrt Evd * (Real.sqrt Ev₁ + Real.sqrt Ev₂) ≤ S₆ by
        dsimp only [S₆]; linarith only [hA_nn, hB_nn, hC_nn])
      (show (0 : ℝ) ≤ (6 * Cc + 2 * Mvp) * MH ^ 3 by positivity)
    have hm4 := mul_le_mul_of_nonneg_left (show |Ad| * (Ev₁ + Ev₂) ≤ S₆ by
      dsimp only [S₆]; linarith only [hA_nn, hC_nn, hD_nn])
      (show (0 : ℝ) ≤ 6 * MH ^ 6 by positivity)
    have htot := mul_le_mul_of_nonneg_left (add_le_add (add_le_add (add_le_add hm1 hm2) hm3) hm4)
      (show (0 : ℝ) ≤ 1 / mH ^ 4 by positivity)
    dsimp only [K₆]; linarith only [htot]
  exact (hint.trans hsum).trans hfin

/-- Slicewise difference bound on the quartic flow-force integral (Term 7). -/
private lemma diff_flowForce_quartic_slice {mH MH B_A γ s ε : ℝ} {ω : ℝ → ℝ}
    {u₁ u₂ : ℝ → ℝ → ℝ}
    (hmH : 0 < mH) (hMH : mH ≤ MH) (hBA : 0 < B_A)
    (hω : ContinuousOn ω (Icc (0 : ℝ) 1))
    (hs : IsAdmissibleLaminarSpeed (vorticityPrimitive ω) s)
    (hI_lo : (1 / 2 : ℝ) ≤ laminarDispersionIntegral (vorticityPrimitive ω) s)
    (hHp_b : ∀ p ∈ Icc (0 : ℝ) 1,
      mH ≤ laminarDerivProfile (vorticityPrimitive ω) s p ∧
        laminarDerivProfile (vorticityPrimitive ω) s p ≤ MH)
    (hμ_pos : 0 < criticalExcess (vorticityPrimitive ω) s)
    (hμ_le1 : criticalExcess (vorticityPrimitive ω) s ≤ 1)
    (hε_1 : ε ≤ 1)
    (hu₁ : IsDubreilJacotinHeightSolution γ ω (laminarBernoulli (vorticityPrimitive ω) s) u₁)
    (hu₂ : IsDubreilJacotinHeightSolution γ ω (laminarBernoulli (vorticityPrimitive ω) s) u₂)
    (hsmall₁ : ∀ q : ℝ, ∀ p ∈ Icc (0 : ℝ) 1,
      |u₁ q p - laminarHeightProfile (vorticityPrimitive ω) s p| + |stripDerivQ u₁ q p| +
        |stripDerivP u₁ q p - laminarDerivProfile (vorticityPrimitive ω) s p| < ε)
    (hsmall₂ : ∀ q : ℝ, ∀ p ∈ Icc (0 : ℝ) 1,
      |u₂ q p - laminarHeightProfile (vorticityPrimitive ω) s p| + |stripDerivQ u₂ q p| +
        |stripDerivP u₂ q p - laminarDerivProfile (vorticityPrimitive ω) s p| < ε)
    (q : ℝ)
    (hhp₁_lo : ∀ p ∈ Icc (0 : ℝ) 1, mH / 2 ≤ stripDerivP u₁ q p)
    (hhp₂_lo : ∀ p ∈ Icc (0 : ℝ) 1, mH / 2 ≤ stripDerivP u₂ q p)
    (hA₁_orb : |waveAmp (vorticityPrimitive ω) s u₁ q| ≤
      B_A * criticalExcess (vorticityPrimitive ω) s)
    (hA₂_orb : |waveAmp (vorticityPrimitive ω) s u₂ q| ≤
      B_A * criticalExcess (vorticityPrimitive ω) s)
    (hvp₁_sq : (∫ p in (0 : ℝ)..1, ((stripDerivP u₁ q p -
        laminarDerivProfile (vorticityPrimitive ω) s p) -
        waveAmp (vorticityPrimitive ω) s u₁ q *
          ((laminarDerivProfile (vorticityPrimitive ω) s p) ^ 3 /
            laminarDispersionIntegral (vorticityPrimitive ω) s)) ^ 2) ≤
      MH ^ 3 * waveTransverseEnergy (vorticityPrimitive ω) s u₁ q)
    (hvp₂_sq : (∫ p in (0 : ℝ)..1, ((stripDerivP u₂ q p -
        laminarDerivProfile (vorticityPrimitive ω) s p) -
        waveAmp (vorticityPrimitive ω) s u₂ q *
          ((laminarDerivProfile (vorticityPrimitive ω) s p) ^ 3 /
            laminarDispersionIntegral (vorticityPrimitive ω) s)) ^ 2) ≤
      MH ^ 3 * waveTransverseEnergy (vorticityPrimitive ω) s u₂ q) :
    |(∫ p in (0 : ℝ)..1,
        (stripDerivP u₂ q p - laminarDerivProfile (vorticityPrimitive ω) s p) ^ 4 /
          (stripDerivP u₂ q p * (laminarDerivProfile (vorticityPrimitive ω) s p) ^ 4)) -
      (∫ p in (0 : ℝ)..1,
        (stripDerivP u₁ q p - laminarDerivProfile (vorticityPrimitive ω) s p) ^ 4 /
          (stripDerivP u₁ q p * (laminarDerivProfile (vorticityPrimitive ω) s p) ^ 4))| ≤
      ((1 / mH ^ 4) * (8 / mH + 4 / mH ^ 2) *
        (16 * MH ^ 3 * (2 * (2 * MH ^ 3 * B_A) ^ 3 + (1 + 2 * MH ^ 3 * B_A) * MH ^ 3) +
          16 * (2 * MH ^ 3 * B_A) ^ 3 * Real.sqrt (MH ^ 3) +
          8 * (1 + 2 * MH ^ 3 * B_A) ^ 2 * MH ^ 3)) *
        (criticalExcess (vorticityPrimitive ω) s ^ 3 *
            |waveAmp (vorticityPrimitive ω) s u₂ q - waveAmp (vorticityPrimitive ω) s u₁ q| +
          |waveAmp (vorticityPrimitive ω) s u₂ q - waveAmp (vorticityPrimitive ω) s u₁ q| *
            (waveTransverseEnergy (vorticityPrimitive ω) s u₁ q +
              waveTransverseEnergy (vorticityPrimitive ω) s u₂ q) +
          criticalExcess (vorticityPrimitive ω) s *
            Real.sqrt (criticalExcess (vorticityPrimitive ω) s) *
            Real.sqrt (waveDiffTransverseEnergy (vorticityPrimitive ω) s u₁ u₂ q) +
          Real.sqrt (waveDiffTransverseEnergy (vorticityPrimitive ω) s u₁ u₂ q) *
            (Real.sqrt (waveTransverseEnergy (vorticityPrimitive ω) s u₁ q) +
              Real.sqrt (waveTransverseEnergy (vorticityPrimitive ω) s u₂ q))) := by
  set Ω := vorticityPrimitive ω
  set μ := criticalExcess Ω s
  set Ev₁ := waveTransverseEnergy Ω s u₁ q
  set Ev₂ := waveTransverseEnergy Ω s u₂ q
  set Evd := waveDiffTransverseEnergy Ω s u₁ u₂ q
  set A₁ := waveAmp Ω s u₁ q
  set A₂ := waveAmp Ω s u₂ q
  set Ad := A₂ - A₁
  set Cc : ℝ := 2 * MH ^ 3 * B_A
  set Mvp : ℝ := 1 + 2 * MH ^ 3 * B_A
  set K₇ : ℝ := (1 / mH ^ 4) * (8 / mH + 4 / mH ^ 2) *
    (16 * MH ^ 3 * (2 * Cc ^ 3 + Mvp * MH ^ 3) +
      16 * Cc ^ 3 * Real.sqrt (MH ^ 3) + 8 * Mvp ^ 2 * MH ^ 3)
  obtain ⟨hMH_pos, _, hcHp, hIpos, hHp_pos, hHp_ne, hr_b⟩ :=
    diff_terms_slice_setup hmH hMH hω hs hI_lo hHp_b
  have hcP₁ := (hu₁.continuousOn_slice_jet q).2.2
  have hcP₂ := (hu₂.continuousOn_slice_jet q).2.2
  have hEv₁_nn : 0 ≤ Ev₁ := (slice_v1_sq_le_Ev hω hs hmH hHp_b hu₁ q).1
  have hEv₂_nn : 0 ≤ Ev₂ := (slice_v1_sq_le_Ev hω hs hmH hHp_b hu₂ q).1
  obtain ⟨hEvd_nn, _, _, hvpd_sq, _, hvpd_L1⟩ :=
    diff_slice_Ev_bounds hω hs hmH hMH hHp_b hu₁ hu₂ q
  set wp₁ : ℝ → ℝ := fun p ↦ stripDerivP u₁ q p - laminarDerivProfile Ω s p
  set wp₂ : ℝ → ℝ := fun p ↦ stripDerivP u₂ q p - laminarDerivProfile Ω s p
  set r : ℝ → ℝ := fun p ↦ (laminarDerivProfile Ω s p) ^ 3 / laminarDispersionIntegral Ω s
  set c₁ : ℝ → ℝ := fun p ↦ A₁ * r p
  set c₂ : ℝ → ℝ := fun p ↦ A₂ * r p
  set vp₁ : ℝ → ℝ := fun p ↦ wp₁ p - c₁ p
  set vp₂ : ℝ → ℝ := fun p ↦ wp₂ p - c₂ p
  set vpd : ℝ → ℝ := fun p ↦ vp₂ p - vp₁ p
  have hcwp₁ : ContinuousOn wp₁ (Icc (0 : ℝ) 1) := hcP₁.sub hcHp
  have hcwp₂ : ContinuousOn wp₂ (Icc (0 : ℝ) 1) := hcP₂.sub hcHp
  have hcr : ContinuousOn r (Icc (0 : ℝ) 1) := (hcHp.pow 3).div_const _
  have hcc₁ : ContinuousOn c₁ (Icc (0 : ℝ) 1) := continuousOn_const.mul hcr
  have hcc₂ : ContinuousOn c₂ (Icc (0 : ℝ) 1) := continuousOn_const.mul hcr
  have hcvp₁ : ContinuousOn vp₁ (Icc (0 : ℝ) 1) := hcwp₁.sub hcc₁
  have hcvp₂ : ContinuousOn vp₂ (Icc (0 : ℝ) 1) := hcwp₂.sub hcc₂
  have hcvpd : ContinuousOn vpd (Icc (0 : ℝ) 1) := hcvp₂.sub hcvp₁
  have hvpd_eq : ∀ p : ℝ,
      vpd p = (stripDerivP u₂ q p - stripDerivP u₁ q p) - Ad * r p := fun p ↦ by
    dsimp only [vpd, vp₁, vp₂, wp₁, wp₂, c₁, c₂, Ad]; ring
  have hc_b : ∀ p ∈ Icc (0 : ℝ) 1,
      |c₁ p| ≤ Cc * μ ∧ |c₂ p| ≤ Cc * μ := fun p hp ↦ by
    have ⟨hr0, hr2⟩ := hr_b p hp
    constructor
    · rw [show c₁ p = A₁ * r p from rfl, abs_mul, abs_of_nonneg hr0]
      have := mul_le_mul hA₁_orb hr2 hr0 (by positivity)
      linarith only [this, show B_A * μ * (2 * MH ^ 3) = Cc * μ by dsimp only [Cc]; ring]
    · rw [show c₂ p = A₂ * r p from rfl, abs_mul, abs_of_nonneg hr0]
      have := mul_le_mul hA₂_orb hr2 hr0 (by positivity)
      linarith only [this, show B_A * μ * (2 * MH ^ 3) = Cc * μ by dsimp only [Cc]; ring]
  have hwp_le1 : ∀ p ∈ Icc (0 : ℝ) 1, |wp₁ p| ≤ 1 ∧ |wp₂ p| ≤ 1 := fun p hp ↦ by
    have h1 := hsmall₁ q p hp; have h2 := hsmall₂ q p hp
    exact ⟨by linarith only [h1, hε_1, abs_nonneg (u₁ q p - laminarHeightProfile Ω s p),
        abs_nonneg (stripDerivQ u₁ q p)],
      by linarith only [h2, hε_1, abs_nonneg (u₂ q p - laminarHeightProfile Ω s p),
        abs_nonneg (stripDerivQ u₂ q p)]⟩
  have hvp_b : ∀ p ∈ Icc (0 : ℝ) 1, |vp₁ p| ≤ Mvp ∧ |vp₂ p| ≤ Mvp := fun p hp ↦ by
    have ⟨hw1, hw2⟩ := hwp_le1 p hp; have ⟨hc1, hc2⟩ := hc_b p hp
    have hCcμ : Cc * μ ≤ Cc := by
      have := mul_le_mul_of_nonneg_left hμ_le1 (show (0 : ℝ) ≤ Cc by positivity)
      linarith only [this]
    exact ⟨(abs_sub (wp₁ p) (c₁ p)).trans
        (by dsimp only [Mvp]; linarith only [hw1, hc1, hCcμ]),
      (abs_sub (wp₂ p) (c₂ p)).trans
        (by dsimp only [Mvp]; linarith only [hw2, hc2, hCcμ])⟩
  have hvpd_L1' : (∫ p in (0 : ℝ)..1, |vpd p|) ≤ Real.sqrt (MH ^ 3) * Real.sqrt Evd := by
    simpa only [hvpd_eq] using hvpd_L1
  have hvpd_sq' : (∫ p in (0 : ℝ)..1, vpd p ^ 2) ≤ MH ^ 3 * Evd := by
    simpa only [hvpd_eq] using hvpd_sq
  have hvpd_vp1 : (∫ p in (0 : ℝ)..1, |vpd p| * |vp₁ p|) ≤
      MH ^ 3 * (Real.sqrt Evd * Real.sqrt Ev₁) := by
    have hcs := abs_interval_mul_le_sqrt hcvpd.abs hcvp₁.abs
    simp only [sq_abs] at hcs
    rw [abs_of_nonneg
      (integral_nonneg zero_le_one fun _ _ ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _))] at hcs
    have h1 := (Real.sqrt_le_sqrt hvpd_sq').trans_eq (Real.sqrt_mul (pow_nonneg hMH_pos.le 3) Evd)
    have h2 := (Real.sqrt_le_sqrt hvp₁_sq).trans_eq
      (Real.sqrt_mul (pow_nonneg hMH_pos.le 3) Ev₁)
    have hm := mul_le_mul h1 h2 (Real.sqrt_nonneg _) (by positivity)
    have hsq : Real.sqrt (MH ^ 3) * Real.sqrt (MH ^ 3) = MH ^ 3 :=
      Real.mul_self_sqrt (pow_nonneg hMH_pos.le 3)
    have hmul : Real.sqrt (MH ^ 3) * Real.sqrt Evd * (Real.sqrt (MH ^ 3) * Real.sqrt Ev₁) =
        MH ^ 3 * (Real.sqrt Evd * Real.sqrt Ev₁) := by
      calc Real.sqrt (MH ^ 3) * Real.sqrt Evd * (Real.sqrt (MH ^ 3) * Real.sqrt Ev₁)
          = (Real.sqrt (MH ^ 3) * Real.sqrt (MH ^ 3)) * (Real.sqrt Evd * Real.sqrt Ev₁) := by ring
        _ = MH ^ 3 * (Real.sqrt Evd * Real.sqrt Ev₁) := by rw [hsq]
    linarith only [hcs, hm, hmul]
  have hvpd_vp2 : (∫ p in (0 : ℝ)..1, |vpd p| * |vp₂ p|) ≤
      MH ^ 3 * (Real.sqrt Evd * Real.sqrt Ev₂) := by
    have hcs := abs_interval_mul_le_sqrt hcvpd.abs hcvp₂.abs
    simp only [sq_abs] at hcs
    rw [abs_of_nonneg
      (integral_nonneg zero_le_one fun _ _ ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _))] at hcs
    have h1 := (Real.sqrt_le_sqrt hvpd_sq').trans_eq (Real.sqrt_mul (pow_nonneg hMH_pos.le 3) Evd)
    have h2 := (Real.sqrt_le_sqrt hvp₂_sq).trans_eq
      (Real.sqrt_mul (pow_nonneg hMH_pos.le 3) Ev₂)
    have hm := mul_le_mul h1 h2 (Real.sqrt_nonneg _) (by positivity)
    have hsq : Real.sqrt (MH ^ 3) * Real.sqrt (MH ^ 3) = MH ^ 3 :=
      Real.mul_self_sqrt (pow_nonneg hMH_pos.le 3)
    have hmul : Real.sqrt (MH ^ 3) * Real.sqrt Evd * (Real.sqrt (MH ^ 3) * Real.sqrt Ev₂) =
        MH ^ 3 * (Real.sqrt Evd * Real.sqrt Ev₂) := by
      calc Real.sqrt (MH ^ 3) * Real.sqrt Evd * (Real.sqrt (MH ^ 3) * Real.sqrt Ev₂)
          = (Real.sqrt (MH ^ 3) * Real.sqrt (MH ^ 3)) * (Real.sqrt Evd * Real.sqrt Ev₂) := by ring
        _ = MH ^ 3 * (Real.sqrt Evd * Real.sqrt Ev₂) := by rw [hsq]
    linarith only [hcs, hm, hmul]
  have hμ2_le : μ ^ 2 ≤ μ * Real.sqrt μ := by
    have hsq : Real.sqrt μ ≤ 1 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hμ_le1
    have h1 : μ ≤ Real.sqrt μ := by
      have hm := mul_le_mul_of_nonneg_left hsq (Real.sqrt_nonneg μ)
      rw [Real.mul_self_sqrt hμ_pos.le, mul_one] at hm; exact hm
    have := mul_le_mul_of_nonneg_left h1 hμ_pos.le
    linarith only [this, show μ * μ = μ ^ 2 by ring]
  have hμ3_le : μ ^ 3 ≤ μ * Real.sqrt μ := by
    have h1 : μ ^ 3 ≤ μ ^ 2 := by
      have := mul_le_mul_of_nonneg_left hμ_le1 (sq_nonneg μ)
      linarith only [this, show μ ^ 2 * μ = μ ^ 3 by ring]
    exact h1.trans hμ2_le
  change |(∫ p in (0 : ℝ)..1, wp₂ p ^ 4 /
        (stripDerivP u₂ q p * (laminarDerivProfile Ω s p) ^ 4)) -
      (∫ p in (0 : ℝ)..1, wp₁ p ^ 4 /
        (stripDerivP u₁ q p * (laminarDerivProfile Ω s p) ^ 4))| ≤ _
  have hi2 : IntervalIntegrable
      (fun p ↦ wp₂ p ^ 4 / (stripDerivP u₂ q p * (laminarDerivProfile Ω s p) ^ 4))
      volume 0 1 :=
    ((hcwp₂.pow 4).div (hcP₂.mul (hcHp.pow 4)) fun p hp ↦
      mul_ne_zero (hu₂.stripDerivP_ne_zero hp) (pow_ne_zero 4 (hHp_ne p hp)))
      |>.intervalIntegrable_of_Icc zero_le_one
  have hi1 : IntervalIntegrable
      (fun p ↦ wp₁ p ^ 4 / (stripDerivP u₁ q p * (laminarDerivProfile Ω s p) ^ 4))
      volume 0 1 :=
    ((hcwp₁.pow 4).div (hcP₁.mul (hcHp.pow 4)) fun p hp ↦
      mul_ne_zero (hu₁.stripDerivP_ne_zero hp) (pow_ne_zero 4 (hHp_ne p hp)))
      |>.intervalIntegrable_of_Icc zero_le_one
  rw [← integral_sub hi2 hi1]
  have hdiff_c : ContinuousOn (fun p ↦
      wp₂ p ^ 4 / (stripDerivP u₂ q p * (laminarDerivProfile Ω s p) ^ 4) -
      wp₁ p ^ 4 / (stripDerivP u₁ q p * (laminarDerivProfile Ω s p) ^ 4)) (Icc (0 : ℝ) 1) :=
    ((hcwp₂.pow 4).div (hcP₂.mul (hcHp.pow 4)) fun p hp ↦
      mul_ne_zero (hu₂.stripDerivP_ne_zero hp) (pow_ne_zero 4 (hHp_ne p hp))).sub
    ((hcwp₁.pow 4).div (hcP₁.mul (hcHp.pow 4)) fun p hp ↦
      mul_ne_zero (hu₁.stripDerivP_ne_zero hp) (pow_ne_zero 4 (hHp_ne p hp)))
  let Kden : ℝ := (1 / mH ^ 4) * (8 / mH + 4 / mH ^ 2)
  have hmaj_c : ContinuousOn (fun p ↦ Kden *
      (2 * MH ^ 3 * |Ad| * (16 * Cc ^ 3 * μ ^ 3 + 8 * Mvp * (vp₂ p ^ 2 + vp₁ p ^ 2)) +
        16 * Cc ^ 3 * μ ^ 3 * |vpd p| +
        8 * Mvp ^ 2 * (|vpd p| * |vp₂ p| + |vpd p| * |vp₁ p|))) (Icc (0 : ℝ) 1) :=
    continuousOn_const.mul (((continuousOn_const.mul
      (continuousOn_const.add (continuousOn_const.mul ((hcvp₂.pow 2).add (hcvp₁.pow 2))))).add
      (continuousOn_const.mul hcvpd.abs)).add
      (continuousOn_const.mul ((hcvpd.abs.mul hcvp₂.abs).add (hcvpd.abs.mul hcvp₁.abs))))
  have hpt : ∀ p ∈ Icc (0 : ℝ) 1,
      |wp₂ p ^ 4 / (stripDerivP u₂ q p * (laminarDerivProfile Ω s p) ^ 4) -
        wp₁ p ^ 4 / (stripDerivP u₁ q p * (laminarDerivProfile Ω s p) ^ 4)| ≤
      Kden * (2 * MH ^ 3 * |Ad| * (16 * Cc ^ 3 * μ ^ 3 + 8 * Mvp * (vp₂ p ^ 2 + vp₁ p ^ 2)) +
        16 * Cc ^ 3 * μ ^ 3 * |vpd p| +
        8 * Mvp ^ 2 * (|vpd p| * |vp₂ p| + |vpd p| * |vp₁ p|)) := fun p hp ↦ by
    have hp1_pos : 0 < stripDerivP u₁ q p := by linarith only [hmH, hhp₁_lo p hp]
    have hp2_pos : 0 < stripDerivP u₂ q p := by linarith only [hmH, hhp₂_lo p hp]
    have hHp := hHp_pos p hp
    have hid : wp₂ p ^ 4 / (stripDerivP u₂ q p * (laminarDerivProfile Ω s p) ^ 4) -
        wp₁ p ^ 4 / (stripDerivP u₁ q p * (laminarDerivProfile Ω s p) ^ 4) =
        (wp₂ p - wp₁ p) *
          ((wp₂ p ^ 3 + wp₂ p ^ 2 * wp₁ p + wp₂ p * wp₁ p ^ 2 + wp₁ p ^ 3) /
            stripDerivP u₂ q p -
          wp₁ p ^ 4 / (stripDerivP u₁ q p * stripDerivP u₂ q p)) /
        (laminarDerivProfile Ω s p) ^ 4 := by
      have h1 : stripDerivP u₂ q p = stripDerivP u₁ q p + (wp₂ p - wp₁ p) := by
        dsimp only [wp₁, wp₂]; ring
      field_simp [hp1_pos.ne', hp2_pos.ne', hHp.ne']
      rw [h1]; ring
    rw [hid, abs_div, abs_mul, abs_of_pos (pow_pos hHp 4)]
    have ⟨hw1, _⟩ := hwp_le1 p hp
    have ⟨hc1, hc2⟩ := hc_b p hp
    have ⟨hvp1, hvp2⟩ := hvp_b p hp
    have ⟨hr0, hr2⟩ := hr_b p hp
    have hfac : |(wp₂ p ^ 3 + wp₂ p ^ 2 * wp₁ p + wp₂ p * wp₁ p ^ 2 + wp₁ p ^ 3) /
          stripDerivP u₂ q p - wp₁ p ^ 4 / (stripDerivP u₁ q p * stripDerivP u₂ q p)| ≤
        (8 / mH + 4 / mH ^ 2) * (|wp₂ p| ^ 3 + |wp₁ p| ^ 3) := by
      have htri := abs_sub
        ((wp₂ p ^ 3 + wp₂ p ^ 2 * wp₁ p + wp₂ p * wp₁ p ^ 2 + wp₁ p ^ 3) /
          stripDerivP u₂ q p)
        (wp₁ p ^ 4 / (stripDerivP u₁ q p * stripDerivP u₂ q p))
      have hq1 : |(wp₂ p ^ 3 + wp₂ p ^ 2 * wp₁ p + wp₂ p * wp₁ p ^ 2 + wp₁ p ^ 3) /
          stripDerivP u₂ q p| ≤ (8 / mH) * (|wp₂ p| ^ 3 + |wp₁ p| ^ 3) := by
        rw [abs_div, abs_of_pos hp2_pos]
        have hdiv := div_le_div₀ (by positivity) (abs_quartic_factor_le (wp₂ p) (wp₁ p))
          (by positivity) (hhp₂_lo p hp)
        have hr : 4 * (|wp₂ p| ^ 3 + |wp₁ p| ^ 3) / (mH / 2) =
            (8 / mH) * (|wp₂ p| ^ 3 + |wp₁ p| ^ 3) := by field_simp [hmH.ne']; ring
        linarith only [hdiv, hr]
      have hq2 : |wp₁ p ^ 4 / (stripDerivP u₁ q p * stripDerivP u₂ q p)| ≤
          (4 / mH ^ 2) * (|wp₂ p| ^ 3 + |wp₁ p| ^ 3) := by
        rw [abs_div, abs_pow, abs_of_pos (mul_pos hp1_pos hp2_pos)]
        have hnum : |wp₁ p| ^ 4 ≤ |wp₂ p| ^ 3 + |wp₁ p| ^ 3 := by
          have h1 : |wp₁ p| ^ 4 ≤ |wp₁ p| ^ 3 := by
            have := mul_le_mul_of_nonneg_left hw1 (pow_nonneg (abs_nonneg (wp₁ p)) 3)
            linarith only [this, show |wp₁ p| ^ 3 * |wp₁ p| = |wp₁ p| ^ 4 by ring]
          linarith only [h1, pow_nonneg (abs_nonneg (wp₂ p)) 3]
        have hden : mH ^ 2 / 4 ≤ stripDerivP u₁ q p * stripDerivP u₂ q p := by
          have := mul_le_mul (hhp₁_lo p hp) (hhp₂_lo p hp) (by positivity) hp1_pos.le
          linarith only [this, show (mH / 2) * (mH / 2) = mH ^ 2 / 4 by ring]
        have hdiv := div_le_div₀ (by positivity) hnum (by positivity) hden
        have hr : (|wp₂ p| ^ 3 + |wp₁ p| ^ 3) / (mH ^ 2 / 4) =
            (4 / mH ^ 2) * (|wp₂ p| ^ 3 + |wp₁ p| ^ 3) := by field_simp [hmH.ne']
        linarith only [hdiv, hr]
      linarith only [htri, hq1, hq2]
    have hwp_cube : |wp₂ p| ^ 3 + |wp₁ p| ^ 3 ≤
        16 * Cc ^ 3 * μ ^ 3 + 8 * Mvp * (vp₂ p ^ 2 + vp₁ p ^ 2) := by
      have h1 : |wp₁ p| ^ 3 ≤ 8 * Cc ^ 3 * μ ^ 3 + 8 * Mvp * vp₁ p ^ 2 := by
        have heq : wp₁ p = c₁ p + vp₁ p := by dsimp only [vp₁]; ring
        rw [heq]
        have hc := pow_le_pow_left₀ (abs_nonneg _) hc1 3
        have hv : |vp₁ p| ^ 3 ≤ Mvp * vp₁ p ^ 2 := by
          have := mul_le_mul_of_nonneg_right hvp1 (sq_nonneg |vp₁ p|)
          rw [sq_abs] at this
          linarith only [this,
            show |vp₁ p| * vp₁ p ^ 2 = |vp₁ p| ^ 3 by rw [← sq_abs]; ring]
        linarith only [abs_add_cube_le (c₁ p) (vp₁ p), hc, hv,
          show (Cc * μ) ^ 3 = Cc ^ 3 * μ ^ 3 by ring]
      have h2 : |wp₂ p| ^ 3 ≤ 8 * Cc ^ 3 * μ ^ 3 + 8 * Mvp * vp₂ p ^ 2 := by
        have heq : wp₂ p = c₂ p + vp₂ p := by dsimp only [vp₂]; ring
        rw [heq]
        have hc := pow_le_pow_left₀ (abs_nonneg _) hc2 3
        have hv : |vp₂ p| ^ 3 ≤ Mvp * vp₂ p ^ 2 := by
          have := mul_le_mul_of_nonneg_right hvp2 (sq_nonneg |vp₂ p|)
          rw [sq_abs] at this
          linarith only [this,
            show |vp₂ p| * vp₂ p ^ 2 = |vp₂ p| ^ 3 by rw [← sq_abs]; ring]
        linarith only [abs_add_cube_le (c₂ p) (vp₂ p), hc, hv,
          show (Cc * μ) ^ 3 = Cc ^ 3 * μ ^ 3 by ring]
      linarith only [h1, h2]
    have hwpd : |wp₂ p - wp₁ p| ≤ 2 * MH ^ 3 * |Ad| + |vpd p| := by
      have heq : wp₂ p - wp₁ p = Ad * r p + vpd p := by
        dsimp only [vpd, vp₁, vp₂, c₁, c₂, Ad]; ring
      rw [heq]
      have h1 := abs_add_le (Ad * r p) (vpd p)
      rw [abs_mul, abs_of_nonneg hr0] at h1
      have h2 := mul_le_mul_of_nonneg_left hr2 (abs_nonneg Ad)
      linarith only [h1, h2]
    have hv_lin : vp₂ p ^ 2 + vp₁ p ^ 2 ≤ Mvp * (|vp₂ p| + |vp₁ p|) := by
      have h1 : vp₂ p ^ 2 ≤ Mvp * |vp₂ p| := by
        rw [← sq_abs, sq]; exact mul_le_mul_of_nonneg_right hvp2 (abs_nonneg _)
      have h2 : vp₁ p ^ 2 ≤ Mvp * |vp₁ p| := by
        rw [← sq_abs, sq]; exact mul_le_mul_of_nonneg_right hvp1 (abs_nonneg _)
      linarith only [h1, h2]
    have hprod : |wp₂ p - wp₁ p| * (|wp₂ p| ^ 3 + |wp₁ p| ^ 3) ≤
        2 * MH ^ 3 * |Ad| * (16 * Cc ^ 3 * μ ^ 3 + 8 * Mvp * (vp₂ p ^ 2 + vp₁ p ^ 2)) +
        16 * Cc ^ 3 * μ ^ 3 * |vpd p| +
        8 * Mvp ^ 2 * (|vpd p| * |vp₂ p| + |vpd p| * |vp₁ p|) := by
      have h1 := mul_le_mul hwpd hwp_cube (by positivity) (by positivity)
      have h2 := mul_le_mul_of_nonneg_left hv_lin
        (show (0 : ℝ) ≤ |vpd p| * (8 * Mvp) by positivity)
      linarith only [h1, h2]
    have hnum_tot : |wp₂ p - wp₁ p| *
        |(wp₂ p ^ 3 + wp₂ p ^ 2 * wp₁ p + wp₂ p * wp₁ p ^ 2 + wp₁ p ^ 3) /
            stripDerivP u₂ q p -
          wp₁ p ^ 4 / (stripDerivP u₁ q p * stripDerivP u₂ q p)| ≤
        (8 / mH + 4 / mH ^ 2) *
          (2 * MH ^ 3 * |Ad| * (16 * Cc ^ 3 * μ ^ 3 + 8 * Mvp * (vp₂ p ^ 2 + vp₁ p ^ 2)) +
            16 * Cc ^ 3 * μ ^ 3 * |vpd p| +
            8 * Mvp ^ 2 * (|vpd p| * |vp₂ p| + |vpd p| * |vp₁ p|)) := by
      have h1 := mul_le_mul_of_nonneg_left hfac (abs_nonneg (wp₂ p - wp₁ p))
      have h2 := mul_le_mul_of_nonneg_left hprod
        (show (0 : ℝ) ≤ 8 / mH + 4 / mH ^ 2 by positivity)
      linarith only [h1, h2]
    have hden : mH ^ 4 ≤ (laminarDerivProfile Ω s p) ^ 4 :=
      pow_le_pow_left₀ hmH.le (hHp_b p hp).1 4
    have hdiv := div_le_div₀ (by positivity) hnum_tot (pow_pos hmH 4) hden
    have hr : (8 / mH + 4 / mH ^ 2) *
        (2 * MH ^ 3 * |Ad| * (16 * Cc ^ 3 * μ ^ 3 + 8 * Mvp * (vp₂ p ^ 2 + vp₁ p ^ 2)) +
          16 * Cc ^ 3 * μ ^ 3 * |vpd p| +
          8 * Mvp ^ 2 * (|vpd p| * |vp₂ p| + |vpd p| * |vp₁ p|)) / mH ^ 4 =
        Kden * (2 * MH ^ 3 * |Ad| * (16 * Cc ^ 3 * μ ^ 3 + 8 * Mvp * (vp₂ p ^ 2 + vp₁ p ^ 2)) +
          16 * Cc ^ 3 * μ ^ 3 * |vpd p| +
          8 * Mvp ^ 2 * (|vpd p| * |vp₂ p| + |vpd p| * |vp₁ p|)) := by dsimp only [Kden]; ring
    linarith only [hdiv, hr]
  have hint := (intervalIntegral.abs_integral_le_integral_abs (μ := volume) zero_le_one).trans
    (integral_mono_on zero_le_one (hdiff_c.abs.intervalIntegrable_of_Icc zero_le_one)
      (hmaj_c.intervalIntegrable_of_Icc zero_le_one) hpt)
  have ic : IntervalIntegrable (fun _ : ℝ ↦ 16 * Cc ^ 3 * μ ^ 3) volume 0 1 :=
    continuousOn_const.intervalIntegrable_of_Icc zero_le_one
  have iv2 : IntervalIntegrable (fun p ↦ vp₂ p ^ 2) volume 0 1 :=
    (hcvp₂.pow 2).intervalIntegrable_of_Icc zero_le_one
  have iv1 : IntervalIntegrable (fun p ↦ vp₁ p ^ 2) volume 0 1 :=
    (hcvp₁.pow 2).intervalIntegrable_of_Icc zero_le_one
  have ivd : IntervalIntegrable (fun p ↦ |vpd p|) volume 0 1 :=
    hcvpd.abs.intervalIntegrable_of_Icc zero_le_one
  have id2 : IntervalIntegrable (fun p ↦ |vpd p| * |vp₂ p|) volume 0 1 :=
    (hcvpd.abs.mul hcvp₂.abs).intervalIntegrable_of_Icc zero_le_one
  have id1 : IntervalIntegrable (fun p ↦ |vpd p| * |vp₁ p|) volume 0 1 :=
    (hcvpd.abs.mul hcvp₁.abs).intervalIntegrable_of_Icc zero_le_one
  rw [intervalIntegral.integral_const_mul,
    integral_add (((ic.add ((iv2.add iv1).const_mul _)).const_mul _).add (ivd.const_mul _))
      ((id2.add id1).const_mul _),
    integral_add ((ic.add ((iv2.add iv1).const_mul _)).const_mul _) (ivd.const_mul _),
    intervalIntegral.integral_const_mul, integral_add ic ((iv2.add iv1).const_mul _),
    intervalIntegral.integral_const, sub_zero, one_smul,
    intervalIntegral.integral_const_mul, integral_add iv2 iv1,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_add id2 id1] at hint
  have ha : 2 * MH ^ 3 * |Ad| * (16 * Cc ^ 3 * μ ^ 3 +
        8 * Mvp * ((∫ p in (0 : ℝ)..1, vp₂ p ^ 2) + ∫ p in (0 : ℝ)..1, vp₁ p ^ 2)) ≤
      (16 * MH ^ 3 * (2 * Cc ^ 3 + Mvp * MH ^ 3)) *
        (μ ^ 3 * |Ad| + |Ad| * (Ev₁ + Ev₂)) := by
    have h1 := mul_le_mul_of_nonneg_left (add_le_add hvp₂_sq hvp₁_sq)
      (show (0 : ℝ) ≤ 8 * Mvp by positivity)
    have h2 := mul_le_mul_of_nonneg_left (add_le_add_left h1 (16 * Cc ^ 3 * μ ^ 3))
      (show (0 : ℝ) ≤ 2 * MH ^ 3 * |Ad| by positivity)
    have hn1 : 0 ≤ μ ^ 3 * |Ad| := by positivity
    have hn2 : 0 ≤ |Ad| * (Ev₁ + Ev₂) := by positivity
    have hc1 : 0 ≤ 32 * MH ^ 3 * Cc ^ 3 := by positivity
    have hc2 : 0 ≤ 16 * MH ^ 3 * Mvp * MH ^ 3 := by positivity
    have hcr1 : 0 ≤ (32 * MH ^ 3 * Cc ^ 3) * (|Ad| * (Ev₁ + Ev₂)) := mul_nonneg hc1 hn2
    have hcr2 : 0 ≤ (16 * MH ^ 3 * Mvp * MH ^ 3) * (μ ^ 3 * |Ad|) := mul_nonneg hc2 hn1
    linarith only [h2, hcr1, hcr2]
  have hb : 16 * Cc ^ 3 * μ ^ 3 * (∫ p in (0 : ℝ)..1, |vpd p|) ≤
      (16 * Cc ^ 3 * Real.sqrt (MH ^ 3)) * (μ * Real.sqrt μ * Real.sqrt Evd) := by
    have h1 := mul_le_mul_of_nonneg_left hvpd_L1'
      (show (0 : ℝ) ≤ 16 * Cc ^ 3 * μ ^ 3 by positivity)
    have h2 := mul_le_mul_of_nonneg_right hμ3_le
      (show (0 : ℝ) ≤ 16 * Cc ^ 3 * Real.sqrt (MH ^ 3) * Real.sqrt Evd by positivity)
    linarith only [h1, h2]
  have hc : 8 * Mvp ^ 2 * ((∫ p in (0 : ℝ)..1, |vpd p| * |vp₂ p|) +
        (∫ p in (0 : ℝ)..1, |vpd p| * |vp₁ p|)) ≤
      (8 * Mvp ^ 2 * MH ^ 3) * (Real.sqrt Evd * (Real.sqrt Ev₁ + Real.sqrt Ev₂)) := by
    have h1 := mul_le_mul_of_nonneg_left (add_le_add hvpd_vp2 hvpd_vp1)
      (show (0 : ℝ) ≤ 8 * Mvp ^ 2 by positivity)
    linarith only [h1]
  have hsum := mul_le_mul_of_nonneg_left (add_le_add (add_le_add ha hb) hc)
    (show (0 : ℝ) ≤ Kden by positivity)
  have hKden_nn : 0 ≤ Kden := by positivity
  have hn1 : 0 ≤ μ ^ 3 * |Ad| + |Ad| * (Ev₁ + Ev₂) := by positivity
  have hn2 : 0 ≤ μ * Real.sqrt μ * Real.sqrt Evd := by positivity
  have hn3 : 0 ≤ Real.sqrt Evd * (Real.sqrt Ev₁ + Real.sqrt Ev₂) := by positivity
  set S₇ : ℝ := μ ^ 3 * |Ad| + |Ad| * (Ev₁ + Ev₂) + μ * Real.sqrt μ * Real.sqrt Evd +
    Real.sqrt Evd * (Real.sqrt Ev₁ + Real.sqrt Ev₂)
  have hfin : Kden * ((16 * MH ^ 3 * (2 * Cc ^ 3 + Mvp * MH ^ 3)) *
          (μ ^ 3 * |Ad| + |Ad| * (Ev₁ + Ev₂)) +
        (16 * Cc ^ 3 * Real.sqrt (MH ^ 3)) * (μ * Real.sqrt μ * Real.sqrt Evd) +
        (8 * Mvp ^ 2 * MH ^ 3) * (Real.sqrt Evd * (Real.sqrt Ev₁ + Real.sqrt Ev₂))) ≤
      K₇ * S₇ := by
    have hm1 := mul_le_mul_of_nonneg_left (show μ ^ 3 * |Ad| + |Ad| * (Ev₁ + Ev₂) ≤ S₇ by
      dsimp only [S₇]; linarith only [hn2, hn3])
      (show (0 : ℝ) ≤ 16 * MH ^ 3 * (2 * Cc ^ 3 + Mvp * MH ^ 3) by positivity)
    have hm2 := mul_le_mul_of_nonneg_left (show μ * Real.sqrt μ * Real.sqrt Evd ≤ S₇ by
      dsimp only [S₇]; linarith only [hn1, hn3])
      (show (0 : ℝ) ≤ 16 * Cc ^ 3 * Real.sqrt (MH ^ 3) by positivity)
    have hm3 := mul_le_mul_of_nonneg_left
      (show Real.sqrt Evd * (Real.sqrt Ev₁ + Real.sqrt Ev₂) ≤ S₇ by
        dsimp only [S₇]; linarith only [hn1, hn2])
      (show (0 : ℝ) ≤ 8 * Mvp ^ 2 * MH ^ 3 by positivity)
    have htot := mul_le_mul_of_nonneg_left (add_le_add (add_le_add hm1 hm2) hm3) hKden_nn
    dsimp only [K₇]; linarith only [htot]
  exact (hint.trans hsum).trans hfin

/-- Slicewise difference bound on the cubic-transverse and quartic flow-force integrals
(Terms 6 and 7). -/
theorem diff_flowForce_cubic_quartic_slice {mH MH B_A γ s ε : ℝ} {ω : ℝ → ℝ}
    {u₁ u₂ : ℝ → ℝ → ℝ}
    (hmH : 0 < mH) (hMH : mH ≤ MH) (hBA : 0 < B_A)
    (hω : ContinuousOn ω (Icc (0 : ℝ) 1))
    (hs : IsAdmissibleLaminarSpeed (vorticityPrimitive ω) s)
    (hI_lo : (1 / 2 : ℝ) ≤ laminarDispersionIntegral (vorticityPrimitive ω) s)
    (hHp_b : ∀ p ∈ Icc (0 : ℝ) 1,
      mH ≤ laminarDerivProfile (vorticityPrimitive ω) s p ∧
        laminarDerivProfile (vorticityPrimitive ω) s p ≤ MH)
    (hμ_pos : 0 < criticalExcess (vorticityPrimitive ω) s)
    (hμ_le1 : criticalExcess (vorticityPrimitive ω) s ≤ 1)
    (hε_1 : ε ≤ 1)
    (hu₁ : IsDubreilJacotinHeightSolution γ ω (laminarBernoulli (vorticityPrimitive ω) s) u₁)
    (hu₂ : IsDubreilJacotinHeightSolution γ ω (laminarBernoulli (vorticityPrimitive ω) s) u₂)
    (hsmall₁ : ∀ q : ℝ, ∀ p ∈ Icc (0 : ℝ) 1,
      |u₁ q p - laminarHeightProfile (vorticityPrimitive ω) s p| + |stripDerivQ u₁ q p| +
        |stripDerivP u₁ q p - laminarDerivProfile (vorticityPrimitive ω) s p| < ε)
    (hsmall₂ : ∀ q : ℝ, ∀ p ∈ Icc (0 : ℝ) 1,
      |u₂ q p - laminarHeightProfile (vorticityPrimitive ω) s p| + |stripDerivQ u₂ q p| +
        |stripDerivP u₂ q p - laminarDerivProfile (vorticityPrimitive ω) s p| < ε)
    (q : ℝ)
    (hhp₁_lo : ∀ p ∈ Icc (0 : ℝ) 1, mH / 2 ≤ stripDerivP u₁ q p)
    (hhp₂_lo : ∀ p ∈ Icc (0 : ℝ) 1, mH / 2 ≤ stripDerivP u₂ q p)
    (hA₁_orb : |waveAmp (vorticityPrimitive ω) s u₁ q| ≤
      B_A * criticalExcess (vorticityPrimitive ω) s)
    (hA₂_orb : |waveAmp (vorticityPrimitive ω) s u₂ q| ≤
      B_A * criticalExcess (vorticityPrimitive ω) s)
    (hvp₁_sq : (∫ p in (0 : ℝ)..1, ((stripDerivP u₁ q p -
        laminarDerivProfile (vorticityPrimitive ω) s p) -
        waveAmp (vorticityPrimitive ω) s u₁ q *
          ((laminarDerivProfile (vorticityPrimitive ω) s p) ^ 3 /
            laminarDispersionIntegral (vorticityPrimitive ω) s)) ^ 2) ≤
      MH ^ 3 * waveTransverseEnergy (vorticityPrimitive ω) s u₁ q)
    (hvp₂_sq : (∫ p in (0 : ℝ)..1, ((stripDerivP u₂ q p -
        laminarDerivProfile (vorticityPrimitive ω) s p) -
        waveAmp (vorticityPrimitive ω) s u₂ q *
          ((laminarDerivProfile (vorticityPrimitive ω) s p) ^ 3 /
            laminarDispersionIntegral (vorticityPrimitive ω) s)) ^ 2) ≤
      MH ^ 3 * waveTransverseEnergy (vorticityPrimitive ω) s u₂ q) :
    let Ω := vorticityPrimitive ω
    let μ := criticalExcess Ω s
    let A₁ := waveAmp Ω s u₁ q
    let A₂ := waveAmp Ω s u₂ q
    let Ad := A₂ - A₁
    let Ev₁ := waveTransverseEnergy Ω s u₁ q
    let Ev₂ := waveTransverseEnergy Ω s u₂ q
    let Evd := waveDiffTransverseEnergy Ω s u₁ u₂ q
    let Mvp : ℝ := 1 + 2 * MH ^ 3 * B_A
    let Cc : ℝ := 2 * MH ^ 3 * B_A
    let K₆ : ℝ := (1 / mH ^ 4) * (3 * Cc ^ 2 * Real.sqrt (MH ^ 3) +
      12 * MH ^ 3 * Cc * Real.sqrt (MH ^ 3) +
      (6 * Cc + 2 * Mvp) * MH ^ 3 + 6 * MH ^ 6)
    let K₇ : ℝ := (1 / mH ^ 4) * (8 / mH + 4 / mH ^ 2) *
      (16 * MH ^ 3 * (2 * Cc ^ 3 + Mvp * MH ^ 3) +
        16 * Cc ^ 3 * Real.sqrt (MH ^ 3) + 8 * Mvp ^ 2 * MH ^ 3)
    |(∫ p in (0 : ℝ)..1, ((stripDerivP u₂ q p - laminarDerivProfile Ω s p) ^ 3 -
        (A₂ * ((laminarDerivProfile Ω s p) ^ 3 / laminarDispersionIntegral Ω s)) ^ 3) /
        (laminarDerivProfile Ω s p) ^ 4) -
      (∫ p in (0 : ℝ)..1, ((stripDerivP u₁ q p - laminarDerivProfile Ω s p) ^ 3 -
        (A₁ * ((laminarDerivProfile Ω s p) ^ 3 / laminarDispersionIntegral Ω s)) ^ 3) /
        (laminarDerivProfile Ω s p) ^ 4)| ≤
      K₆ * (μ * |Ad| * (Real.sqrt Ev₁ + Real.sqrt Ev₂) + |Ad| * (Ev₁ + Ev₂) +
        μ * Real.sqrt μ * Real.sqrt Evd +
        Real.sqrt Evd * (Real.sqrt Ev₁ + Real.sqrt Ev₂)) ∧
    |(∫ p in (0 : ℝ)..1, (stripDerivP u₂ q p - laminarDerivProfile Ω s p) ^ 4 /
        (stripDerivP u₂ q p * (laminarDerivProfile Ω s p) ^ 4)) -
      (∫ p in (0 : ℝ)..1, (stripDerivP u₁ q p - laminarDerivProfile Ω s p) ^ 4 /
        (stripDerivP u₁ q p * (laminarDerivProfile Ω s p) ^ 4))| ≤
      K₇ * (μ ^ 3 * |Ad| + |Ad| * (Ev₁ + Ev₂) + μ * Real.sqrt μ * Real.sqrt Evd +
        Real.sqrt Evd * (Real.sqrt Ev₁ + Real.sqrt Ev₂)) :=
  ⟨diff_flowForce_cubic_slice hmH hMH hBA hω hs hI_lo hHp_b hμ_pos hμ_le1 hε_1
      hu₁ hu₂ hsmall₁ hsmall₂ q hA₁_orb hA₂_orb hvp₁_sq hvp₂_sq,
    diff_flowForce_quartic_slice hmH hMH hBA hω hs hI_lo hHp_b hμ_pos hμ_le1 hε_1
      hu₁ hu₂ hsmall₁ hsmall₂ q hhp₁_lo hhp₂_lo hA₁_orb hA₂_orb
      hvp₁_sq hvp₂_sq⟩

/-- Slicewise difference bound on the kinetic-cubic flow-force integral (Term 8). -/
theorem diff_flowForce_kinetic_slice {mH MH B_A C_b C₀ γ s ε : ℝ} {ω : ℝ → ℝ}
    {u₁ u₂ : ℝ → ℝ → ℝ}
    (hmH : 0 < mH) (hMH : mH ≤ MH) (hBA : 0 < B_A) (hCb : 0 < C_b) (hC₀ : 0 < C₀)
    (hω : ContinuousOn ω (Icc (0 : ℝ) 1))
    (hs : IsAdmissibleLaminarSpeed (vorticityPrimitive ω) s)
    (hI_lo : (1 / 2 : ℝ) ≤ laminarDispersionIntegral (vorticityPrimitive ω) s)
    (hHp_b : ∀ p ∈ Icc (0 : ℝ) 1,
      mH ≤ laminarDerivProfile (vorticityPrimitive ω) s p ∧
        laminarDerivProfile (vorticityPrimitive ω) s p ≤ MH)
    (hμ_pos : 0 < criticalExcess (vorticityPrimitive ω) s)
    (hμ_le1 : criticalExcess (vorticityPrimitive ω) s ≤ 1)
    (hε_1 : ε ≤ 1)
    (hu₁ : IsDubreilJacotinHeightSolution γ ω (laminarBernoulli (vorticityPrimitive ω) s) u₁)
    (hu₂ : IsDubreilJacotinHeightSolution γ ω (laminarBernoulli (vorticityPrimitive ω) s) u₂)
    (hsmall₁ : ∀ q : ℝ, ∀ p ∈ Icc (0 : ℝ) 1,
      |u₁ q p - laminarHeightProfile (vorticityPrimitive ω) s p| + |stripDerivQ u₁ q p| +
        |stripDerivP u₁ q p - laminarDerivProfile (vorticityPrimitive ω) s p| < ε)
    (hsmall₂ : ∀ q : ℝ, ∀ p ∈ Icc (0 : ℝ) 1,
      |u₂ q p - laminarHeightProfile (vorticityPrimitive ω) s p| + |stripDerivQ u₂ q p| +
        |stripDerivP u₂ q p - laminarDerivProfile (vorticityPrimitive ω) s p| < ε)
    (q : ℝ)
    (hhp₁_lo : ∀ p ∈ Icc (0 : ℝ) 1, mH / 2 ≤ stripDerivP u₁ q p)
    (hhp₂_lo : ∀ p ∈ Icc (0 : ℝ) 1, mH / 2 ≤ stripDerivP u₂ q p)
    (hA₂_orb : |waveAmp (vorticityPrimitive ω) s u₂ q| ≤
      B_A * criticalExcess (vorticityPrimitive ω) s)
    (hP₁_orb : |waveMomentum (vorticityPrimitive ω) s u₁ q| ≤
      C_b * criticalExcess (vorticityPrimitive ω) s *
        Real.sqrt (criticalExcess (vorticityPrimitive ω) s))
    (hP₂_orb : |waveMomentum (vorticityPrimitive ω) s u₂ q| ≤
      C_b * criticalExcess (vorticityPrimitive ω) s *
        Real.sqrt (criticalExcess (vorticityPrimitive ω) s))
    (hvp₂_sq : (∫ p in (0 : ℝ)..1, ((stripDerivP u₂ q p -
        laminarDerivProfile (vorticityPrimitive ω) s p) -
        waveAmp (vorticityPrimitive ω) s u₂ q *
          ((laminarDerivProfile (vorticityPrimitive ω) s p) ^ 3 /
            laminarDispersionIntegral (vorticityPrimitive ω) s)) ^ 2) ≤
      MH ^ 3 * waveTransverseEnergy (vorticityPrimitive ω) s u₂ q)
    (hhq₁_sq : (∫ p in (0 : ℝ)..1, (stripDerivQ u₁ q p) ^ 2) ≤
      C₀ * (waveMomentum (vorticityPrimitive ω) s u₁ q ^ 2 +
        waveTransverseEnergy (vorticityPrimitive ω) s u₁ q))
    (hhq₂_sq : (∫ p in (0 : ℝ)..1, (stripDerivQ u₂ q p) ^ 2) ≤
      C₀ * (waveMomentum (vorticityPrimitive ω) s u₂ q ^ 2 +
        waveTransverseEnergy (vorticityPrimitive ω) s u₂ q)) :
    let Ω := vorticityPrimitive ω
    let μ := criticalExcess Ω s
    let Ad := waveAmp Ω s u₂ q - waveAmp Ω s u₁ q
    let Aqd := centerAmp Ω s (stripDerivQ u₂) q - centerAmp Ω s (stripDerivQ u₁) q
    let Ev₁ := waveTransverseEnergy Ω s u₁ q
    let Ev₂ := waveTransverseEnergy Ω s u₂ q
    let Evd := waveDiffTransverseEnergy Ω s u₁ u₂ q
    let Cc : ℝ := 2 * MH ^ 3 * B_A
    let K₈ : ℝ := (4 / mH ^ 2) * (2 * MH ^ 3 * C₀ * (C_b ^ 2 + 1) +
      Real.sqrt C₀ * Real.sqrt (MH ^ 3) * (C_b + 1) +
      (Cc * Real.sqrt 2 * Real.sqrt C₀ * (2 * C_b + 1) +
        Real.sqrt 2 * Real.sqrt (MH ^ 3)) * (1 + Real.sqrt MH))
    |(∫ p in (0 : ℝ)..1, (stripDerivQ u₂ q p) ^ 2 *
        (stripDerivP u₂ q p - laminarDerivProfile Ω s p) /
        (stripDerivP u₂ q p * laminarDerivProfile Ω s p)) -
      (∫ p in (0 : ℝ)..1, (stripDerivQ u₁ q p) ^ 2 *
        (stripDerivP u₁ q p - laminarDerivProfile Ω s p) /
        (stripDerivP u₁ q p * laminarDerivProfile Ω s p))| ≤
      K₈ * (μ ^ 3 * |Ad| + |Ad| * (Ev₁ + Ev₂) +
        μ * Real.sqrt μ * (|Aqd| + Real.sqrt Evd) +
        (|Aqd| + Real.sqrt Evd) * (Real.sqrt Ev₁ + Real.sqrt Ev₂)) := by
  intro Ω μ Ad Aqd Ev₁ Ev₂ Evd Cc K₈
  obtain ⟨hMH_pos, hΩ, hcHp, hIpos, hHp_pos, hHp_ne, hr_b⟩ :=
    diff_terms_slice_setup hmH hMH hω hs hI_lo hHp_b
  have hcψ := continuousOn_criticalMode hΩ hs
  obtain ⟨_, hcQ₁, hcP₁⟩ := hu₁.continuousOn_slice_jet q
  obtain ⟨_, hcQ₂, hcP₂⟩ := hu₂.continuousOn_slice_jet q
  have hEv₁_nn : 0 ≤ Ev₁ := (slice_v1_sq_le_Ev hω hs hmH hHp_b hu₁ q).1
  have hEv₂_nn : 0 ≤ Ev₂ := (slice_v1_sq_le_Ev hω hs hmH hHp_b hu₂ q).1
  obtain ⟨hEvd_nn, _, hvqd_sq, hvpd_sq, _, _⟩ :=
    diff_slice_Ev_bounds hω hs hmH hMH hHp_b hu₁ hu₂ q
  set wp₁ : ℝ → ℝ := fun p ↦ stripDerivP u₁ q p - laminarDerivProfile Ω s p
  set wp₂ : ℝ → ℝ := fun p ↦ stripDerivP u₂ q p - laminarDerivProfile Ω s p
  set r : ℝ → ℝ := fun p ↦ (laminarDerivProfile Ω s p) ^ 3 / laminarDispersionIntegral Ω s
  set vp₂ : ℝ → ℝ := fun p ↦ wp₂ p - waveAmp Ω s u₂ q * r p
  set vpd : ℝ → ℝ := fun p ↦ (stripDerivP u₂ q p - stripDerivP u₁ q p) - Ad * r p
  set hqd : ℝ → ℝ := fun p ↦ stripDerivQ u₂ q p - stripDerivQ u₁ q p
  have hcwp₁ : ContinuousOn wp₁ (Icc (0 : ℝ) 1) := hcP₁.sub hcHp
  have hcwp₂ : ContinuousOn wp₂ (Icc (0 : ℝ) 1) := hcP₂.sub hcHp
  have hcr : ContinuousOn r (Icc (0 : ℝ) 1) := (hcHp.pow 3).div_const _
  have hcvp₂ : ContinuousOn vp₂ (Icc (0 : ℝ) 1) := hcwp₂.sub (continuousOn_const.mul hcr)
  have hcvpd : ContinuousOn vpd (Icc (0 : ℝ) 1) :=
    (hcP₂.sub hcP₁).sub (continuousOn_const.mul hcr)
  have hchqd : ContinuousOn hqd (Icc (0 : ℝ) 1) := hcQ₂.sub hcQ₁
  have hhq_le1 : ∀ p ∈ Icc (0 : ℝ) 1,
      |stripDerivQ u₁ q p| ≤ 1 ∧ |stripDerivQ u₂ q p| ≤ 1 := fun p hp ↦ by
      have h1 := hsmall₁ q p hp; have h2 := hsmall₂ q p hp
      exact ⟨by linarith only [h1, hε_1, abs_nonneg (u₁ q p - laminarHeightProfile Ω s p),
          abs_nonneg (stripDerivP u₁ q p - laminarDerivProfile Ω s p)],
        by linarith only [h2, hε_1, abs_nonneg (u₂ q p - laminarHeightProfile Ω s p),
          abs_nonneg (stripDerivP u₂ q p - laminarDerivProfile Ω s p)]⟩
  have hP1_sq : waveMomentum Ω s u₁ q ^ 2 ≤ C_b ^ 2 * μ ^ 3 := by
    have h := pow_le_pow_left₀ (abs_nonneg _) hP₁_orb 2
    rw [sq_abs, mul_pow, mul_pow, Real.sq_sqrt hμ_pos.le] at h
    linarith only [h, show C_b ^ 2 * μ ^ 2 * μ = C_b ^ 2 * μ ^ 3 by ring]
  have hP2_sq : waveMomentum Ω s u₂ q ^ 2 ≤ C_b ^ 2 * μ ^ 3 := by
    have h := pow_le_pow_left₀ (abs_nonneg _) hP₂_orb 2
    rw [sq_abs, mul_pow, mul_pow, Real.sq_sqrt hμ_pos.le] at h
    linarith only [h, show C_b ^ 2 * μ ^ 2 * μ = C_b ^ 2 * μ ^ 3 by ring]
  have hhqd_sq : (∫ p in (0 : ℝ)..1, hqd p ^ 2) ≤ 2 * Aqd ^ 2 + 2 * MH * Evd := by
    have hvq_c : ContinuousOn (fun p ↦ hqd p - Aqd * criticalMode Ω s p) (Icc (0 : ℝ) 1) :=
      hchqd.sub (continuousOn_const.mul hcψ)
    have hmaj_c : ContinuousOn (fun p ↦ 2 * Aqd ^ 2 + 2 * (hqd p - Aqd * criticalMode Ω s p) ^ 2)
        (Icc (0 : ℝ) 1) := continuousOn_const.add (continuousOn_const.mul (hvq_c.pow 2))
    have hmono := integral_mono_on (μ := volume) zero_le_one
      ((hchqd.pow 2).intervalIntegrable_of_Icc zero_le_one)
      (hmaj_c.intervalIntegrable_of_Icc zero_le_one) fun p hp ↦ by
        dsimp only [Pi.pow_apply]
        have hψb := criticalMode_mem_Icc hΩ hs hp
        have hψ2 : criticalMode Ω s p ^ 2 ≤ 1 :=
          (pow_le_pow_left₀ hψb.1 hψb.2 2).trans_eq (one_pow 2)
        have h0 := sq_nonneg (Aqd * criticalMode Ω s p - (hqd p - Aqd * criticalMode Ω s p))
        have hmul : (Aqd * criticalMode Ω s p) ^ 2 ≤ Aqd ^ 2 := by
          rw [mul_pow]; have := mul_le_mul_of_nonneg_left hψ2 (sq_nonneg Aqd); linarith only [this]
        nlinarith only [h0, hmul]
    dsimp only [Pi.pow_apply] at hmono
    have i_vq : IntervalIntegrable
        (fun p ↦ 2 * (hqd p - Aqd * criticalMode Ω s p) ^ 2) volume 0 1 :=
      (continuousOn_const.mul (hvq_c.pow 2)).intervalIntegrable_of_Icc zero_le_one
    rw [integral_add (continuousOn_const.intervalIntegrable_of_Icc zero_le_one) i_vq,
      intervalIntegral.integral_const, sub_zero, one_smul,
      intervalIntegral.integral_const_mul] at hmono
    linarith only [hmono, hvqd_sq]
  have hhqd_L2 : Real.sqrt (∫ p in (0 : ℝ)..1, hqd p ^ 2) ≤
      Real.sqrt 2 * (|Aqd| + Real.sqrt MH * Real.sqrt Evd) := by
    have h1 := (Real.sqrt_le_sqrt hhqd_sq).trans
      (sqrt_add_le_add_sqrt (by positivity) (by positivity))
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_sq_eq_abs,
      show 2 * MH * Evd = 2 * (MH * Evd) by ring, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2),
      Real.sqrt_mul hMH_pos.le] at h1
    linarith only [h1]
  have hhq₁_L2 : Real.sqrt (∫ p in (0 : ℝ)..1, (stripDerivQ u₁ q p) ^ 2) ≤
      Real.sqrt C₀ * (C_b * μ * Real.sqrt μ + Real.sqrt Ev₁) := by
    have h1 : (∫ p in (0 : ℝ)..1, (stripDerivQ u₁ q p) ^ 2) ≤
        C₀ * (C_b ^ 2 * μ ^ 3 + Ev₁) :=
      hhq₁_sq.trans (mul_le_mul_of_nonneg_left (add_le_add hP1_sq le_rfl) hC₀.le)
    have h2 := (Real.sqrt_le_sqrt h1).trans_eq (Real.sqrt_mul hC₀.le _)
    have h3 := sqrt_add_le_add_sqrt (a := C_b ^ 2 * μ ^ 3) (b := Ev₁) (by positivity) hEv₁_nn
    have hcb : Real.sqrt (C_b ^ 2 * μ ^ 3) = C_b * μ * Real.sqrt μ := by
      have heq : C_b ^ 2 * μ ^ 3 = (C_b * μ) ^ 2 * μ := by ring
      rw [heq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    rw [hcb] at h3
    have hm := mul_le_mul_of_nonneg_left h3 (Real.sqrt_nonneg C₀)
    linarith only [h2, hm]
  have hhq₂_L2 : Real.sqrt (∫ p in (0 : ℝ)..1, (stripDerivQ u₂ q p) ^ 2) ≤
      Real.sqrt C₀ * (C_b * μ * Real.sqrt μ + Real.sqrt Ev₂) := by
    have h1 : (∫ p in (0 : ℝ)..1, (stripDerivQ u₂ q p) ^ 2) ≤
        C₀ * (C_b ^ 2 * μ ^ 3 + Ev₂) :=
      hhq₂_sq.trans (mul_le_mul_of_nonneg_left (add_le_add hP2_sq le_rfl) hC₀.le)
    have h2 := (Real.sqrt_le_sqrt h1).trans_eq (Real.sqrt_mul hC₀.le _)
    have h3 := sqrt_add_le_add_sqrt (a := C_b ^ 2 * μ ^ 3) (b := Ev₂) (by positivity) hEv₂_nn
    have hcb : Real.sqrt (C_b ^ 2 * μ ^ 3) = C_b * μ * Real.sqrt μ := by
      have heq : C_b ^ 2 * μ ^ 3 = (C_b * μ) ^ 2 * μ := by ring
      rw [heq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    rw [hcb] at h3
    have hm := mul_le_mul_of_nonneg_left h3 (Real.sqrt_nonneg C₀)
    linarith only [h2, hm]
  have hi2 : IntervalIntegrable (fun p ↦ (stripDerivQ u₂ q p) ^ 2 * wp₂ p /
      (stripDerivP u₂ q p * laminarDerivProfile Ω s p)) volume 0 1 :=
    (((hcQ₂.pow 2).mul hcwp₂).div (hcP₂.mul hcHp) fun p hp ↦
      mul_ne_zero (hu₂.stripDerivP_ne_zero hp) (hHp_ne p hp))
      |>.intervalIntegrable_of_Icc zero_le_one
  have hi1 : IntervalIntegrable (fun p ↦ (stripDerivQ u₁ q p) ^ 2 * wp₁ p /
      (stripDerivP u₁ q p * laminarDerivProfile Ω s p)) volume 0 1 :=
    (((hcQ₁.pow 2).mul hcwp₁).div (hcP₁.mul hcHp) fun p hp ↦
      mul_ne_zero (hu₁.stripDerivP_ne_zero hp) (hHp_ne p hp))
      |>.intervalIntegrable_of_Icc zero_le_one
  rw [← integral_sub hi2 hi1]
  have hdiff_c : ContinuousOn (fun p ↦
      (stripDerivQ u₂ q p) ^ 2 * wp₂ p / (stripDerivP u₂ q p * laminarDerivProfile Ω s p) -
      (stripDerivQ u₁ q p) ^ 2 * wp₁ p / (stripDerivP u₁ q p * laminarDerivProfile Ω s p))
      (Icc (0 : ℝ) 1) :=
    (((hcQ₂.pow 2).mul hcwp₂).div (hcP₂.mul hcHp) fun p hp ↦
      mul_ne_zero (hu₂.stripDerivP_ne_zero hp) (hHp_ne p hp)).sub
    (((hcQ₁.pow 2).mul hcwp₁).div (hcP₁.mul hcHp) fun p hp ↦
      mul_ne_zero (hu₁.stripDerivP_ne_zero hp) (hHp_ne p hp))
  have hmaj_c : ContinuousOn (fun p ↦ (4 / mH ^ 2) *
      (Cc * μ * (|hqd p| * |stripDerivQ u₂ q p| + |hqd p| * |stripDerivQ u₁ q p|) +
        |hqd p| * |vp₂ p| + 2 * MH ^ 3 * |Ad| * (stripDerivQ u₁ q p) ^ 2 +
        |stripDerivQ u₁ q p| * |vpd p|)) (Icc (0 : ℝ) 1) :=
    continuousOn_const.mul ((((continuousOn_const.mul
      ((hchqd.abs.mul hcQ₂.abs).add (hchqd.abs.mul hcQ₁.abs))).add
      (hchqd.abs.mul hcvp₂.abs)).add (continuousOn_const.mul (hcQ₁.pow 2))).add
      (hcQ₁.abs.mul hcvpd.abs))
  have hpt : ∀ p ∈ Icc (0 : ℝ) 1,
      |(stripDerivQ u₂ q p) ^ 2 * wp₂ p / (stripDerivP u₂ q p * laminarDerivProfile Ω s p) -
        (stripDerivQ u₁ q p) ^ 2 * wp₁ p /
          (stripDerivP u₁ q p * laminarDerivProfile Ω s p)| ≤
      (4 / mH ^ 2) *
        (Cc * μ * (|hqd p| * |stripDerivQ u₂ q p| + |hqd p| * |stripDerivQ u₁ q p|) +
          |hqd p| * |vp₂ p| + 2 * MH ^ 3 * |Ad| * (stripDerivQ u₁ q p) ^ 2 +
          |stripDerivQ u₁ q p| * |vpd p|) := fun p hp ↦ by
    have hp1_pos : 0 < stripDerivP u₁ q p := by linarith only [hmH, hhp₁_lo p hp]
    have hp2_pos : 0 < stripDerivP u₂ q p := by linarith only [hmH, hhp₂_lo p hp]
    have hHp : 0 < laminarDerivProfile Ω s p := hHp_pos p hp
    have hid : (stripDerivQ u₂ q p) ^ 2 * wp₂ p /
          (stripDerivP u₂ q p * laminarDerivProfile Ω s p) -
        (stripDerivQ u₁ q p) ^ 2 * wp₁ p /
          (stripDerivP u₁ q p * laminarDerivProfile Ω s p) =
        hqd p * (stripDerivQ u₂ q p + stripDerivQ u₁ q p) * wp₂ p /
          (stripDerivP u₂ q p * laminarDerivProfile Ω s p) +
        (stripDerivQ u₁ q p) ^ 2 * (wp₂ p - wp₁ p) /
          (stripDerivP u₁ q p * stripDerivP u₂ q p) := by
      have h1 : stripDerivP u₁ q p = laminarDerivProfile Ω s p + wp₁ p := by
        dsimp only [wp₁]; ring
      have h2 : stripDerivP u₂ q p = laminarDerivProfile Ω s p + wp₂ p := by
        dsimp only [wp₂]; ring
      field_simp [hp1_pos.ne', hp2_pos.ne', hHp.ne']
      dsimp only [hqd]
      rw [h1, h2]; ring
    rw [hid]
    have htri := abs_add_le
      (hqd p * (stripDerivQ u₂ q p + stripDerivQ u₁ q p) * wp₂ p /
        (stripDerivP u₂ q p * laminarDerivProfile Ω s p))
      ((stripDerivQ u₁ q p) ^ 2 * (wp₂ p - wp₁ p) /
        (stripDerivP u₁ q p * stripDerivP u₂ q p))
    have ⟨hr0, hr2⟩ := hr_b p hp
    have ⟨hq1_1, hq2_1⟩ := hhq_le1 p hp
    have hwp2_tri : |wp₂ p| ≤ Cc * μ + |vp₂ p| := by
      have heq : wp₂ p = waveAmp Ω s u₂ q * r p + vp₂ p := by dsimp only [vp₂]; ring
      rw [heq]
      have h1 := abs_add_le (waveAmp Ω s u₂ q * r p) (vp₂ p)
      rw [abs_mul, abs_of_nonneg hr0] at h1
      have h2 := mul_le_mul hA₂_orb hr2 hr0 (by positivity)
      linarith only [h1, h2, show B_A * μ * (2 * MH ^ 3) = Cc * μ by dsimp only [Cc]; ring]
    have hwpd_tri : |wp₂ p - wp₁ p| ≤ 2 * MH ^ 3 * |Ad| + |vpd p| := by
      have heq : wp₂ p - wp₁ p = Ad * r p + vpd p := by dsimp only [wp₁, wp₂, vpd]; ring
      rw [heq]
      have h1 := abs_add_le (Ad * r p) (vpd p)
      rw [abs_mul, abs_of_nonneg hr0] at h1
      have h2 := mul_le_mul_of_nonneg_left hr2 (abs_nonneg Ad)
      linarith only [h1, h2]
    have hp1 : |hqd p * (stripDerivQ u₂ q p + stripDerivQ u₁ q p) * wp₂ p /
        (stripDerivP u₂ q p * laminarDerivProfile Ω s p)| ≤
        (4 / mH ^ 2) * (Cc * μ * (|hqd p| * |stripDerivQ u₂ q p| +
          |hqd p| * |stripDerivQ u₁ q p|) + |hqd p| * |vp₂ p|) := by
      rw [abs_div, abs_mul, abs_mul, abs_of_pos (mul_pos hp2_pos hHp)]
      have hsum : |stripDerivQ u₂ q p + stripDerivQ u₁ q p| ≤
          |stripDerivQ u₂ q p| + |stripDerivQ u₁ q p| := abs_add_le _ _
      have hsum2 : |stripDerivQ u₂ q p + stripDerivQ u₁ q p| ≤ 2 := by
        linarith only [hsum, hq1_1, hq2_1]
      have hnum : |hqd p| * |stripDerivQ u₂ q p + stripDerivQ u₁ q p| * |wp₂ p| ≤
          2 * (Cc * μ * (|hqd p| * |stripDerivQ u₂ q p| + |hqd p| * |stripDerivQ u₁ q p|) +
            |hqd p| * |vp₂ p|) := by
        have h1 := mul_le_mul_of_nonneg_left hwp2_tri
          (mul_nonneg (abs_nonneg (hqd p))
            (abs_nonneg (stripDerivQ u₂ q p + stripDerivQ u₁ q p)))
        have h2 := mul_le_mul_of_nonneg_left hsum
          (mul_nonneg (abs_nonneg (hqd p)) (show (0 : ℝ) ≤ Cc * μ by positivity))
        have h3 := mul_le_mul_of_nonneg_left hsum2
          (mul_nonneg (abs_nonneg (hqd p)) (abs_nonneg (vp₂ p)))
        have h4 : 0 ≤ Cc * μ *
            (|hqd p| * |stripDerivQ u₂ q p| + |hqd p| * |stripDerivQ u₁ q p|) := by
          positivity
        linarith only [h1, h2, h3, h4]
      have hden : mH ^ 2 / 2 ≤ stripDerivP u₂ q p * laminarDerivProfile Ω s p := by
        have := mul_le_mul (hhp₂_lo p hp) (hHp_b p hp).1 hmH.le hp2_pos.le
        linarith only [this, show mH / 2 * mH = mH ^ 2 / 2 by ring]
      have hdiv := div_le_div₀ (by positivity) hnum (by positivity) hden
      have hr : 2 * (Cc * μ *
            (|hqd p| * |stripDerivQ u₂ q p| + |hqd p| * |stripDerivQ u₁ q p|) +
            |hqd p| * |vp₂ p|) / (mH ^ 2 / 2) =
          (4 / mH ^ 2) * (Cc * μ * (|hqd p| * |stripDerivQ u₂ q p| +
            |hqd p| * |stripDerivQ u₁ q p|) + |hqd p| * |vp₂ p|) := by
        field_simp [hmH.ne']; ring
      linarith only [hdiv, hr]
    have hp2 : |(stripDerivQ u₁ q p) ^ 2 * (wp₂ p - wp₁ p) /
        (stripDerivP u₁ q p * stripDerivP u₂ q p)| ≤
        (4 / mH ^ 2) * (2 * MH ^ 3 * |Ad| * (stripDerivQ u₁ q p) ^ 2 +
          |stripDerivQ u₁ q p| * |vpd p|) := by
      rw [abs_div, abs_mul, abs_of_nonneg (sq_nonneg _), abs_of_pos (mul_pos hp1_pos hp2_pos)]
      have hq1_sq : (stripDerivQ u₁ q p) ^ 2 ≤ |stripDerivQ u₁ q p| := by
        rw [← sq_abs, sq]
        have := mul_le_mul_of_nonneg_left hq1_1 (abs_nonneg (stripDerivQ u₁ q p))
        linarith only [this]
      have hnum : (stripDerivQ u₁ q p) ^ 2 * |wp₂ p - wp₁ p| ≤
          2 * MH ^ 3 * |Ad| * (stripDerivQ u₁ q p) ^ 2 + |stripDerivQ u₁ q p| * |vpd p| := by
        have h1 := mul_le_mul_of_nonneg_left hwpd_tri (sq_nonneg (stripDerivQ u₁ q p))
        have h2 := mul_le_mul_of_nonneg_right hq1_sq (abs_nonneg (vpd p))
        linarith only [h1, h2]
      have hden : mH ^ 2 / 4 ≤ stripDerivP u₁ q p * stripDerivP u₂ q p := by
        have := mul_le_mul (hhp₁_lo p hp) (hhp₂_lo p hp) (by positivity) hp1_pos.le
        linarith only [this, show mH / 2 * (mH / 2) = mH ^ 2 / 4 by ring]
      have hdiv := div_le_div₀ (by positivity) hnum (by positivity) hden
      have hr : (2 * MH ^ 3 * |Ad| * (stripDerivQ u₁ q p) ^ 2 +
            |stripDerivQ u₁ q p| * |vpd p|) / (mH ^ 2 / 4) =
          (4 / mH ^ 2) * (2 * MH ^ 3 * |Ad| * (stripDerivQ u₁ q p) ^ 2 +
            |stripDerivQ u₁ q p| * |vpd p|) := by field_simp [hmH.ne']
      linarith only [hdiv, hr]
    linarith only [htri, hp1, hp2]
  have hint := (intervalIntegral.abs_integral_le_integral_abs (μ := volume) zero_le_one).trans
    (integral_mono_on zero_le_one (hdiff_c.abs.intervalIntegrable_of_Icc zero_le_one)
      (hmaj_c.intervalIntegrable_of_Icc zero_le_one) hpt)
  have i1 : IntervalIntegrable (fun p ↦ |hqd p| * |stripDerivQ u₂ q p|) volume 0 1 :=
    (hchqd.abs.mul hcQ₂.abs).intervalIntegrable_of_Icc zero_le_one
  have i2 : IntervalIntegrable (fun p ↦ |hqd p| * |stripDerivQ u₁ q p|) volume 0 1 :=
    (hchqd.abs.mul hcQ₁.abs).intervalIntegrable_of_Icc zero_le_one
  have i3 : IntervalIntegrable (fun p ↦ |hqd p| * |vp₂ p|) volume 0 1 :=
    (hchqd.abs.mul hcvp₂.abs).intervalIntegrable_of_Icc zero_le_one
  have i4 : IntervalIntegrable (fun p ↦ (stripDerivQ u₁ q p) ^ 2) volume 0 1 :=
    (hcQ₁.pow 2).intervalIntegrable_of_Icc zero_le_one
  have i5 : IntervalIntegrable (fun p ↦ |stripDerivQ u₁ q p| * |vpd p|) volume 0 1 :=
    (hcQ₁.abs.mul hcvpd.abs).intervalIntegrable_of_Icc zero_le_one
  rw [intervalIntegral.integral_const_mul,
    integral_add ((((i1.add i2).const_mul _).add i3).add (i4.const_mul _)) i5,
    integral_add (((i1.add i2).const_mul _).add i3) (i4.const_mul _),
    integral_add ((i1.add i2).const_mul _) i3,
    intervalIntegral.integral_const_mul, integral_add i1 i2,
    intervalIntegral.integral_const_mul] at hint
  have hcs_1 : (∫ p in (0 : ℝ)..1, |hqd p| * |stripDerivQ u₁ q p|) ≤
      Real.sqrt 2 * (|Aqd| + Real.sqrt MH * Real.sqrt Evd) *
        (Real.sqrt C₀ * (C_b * μ * Real.sqrt μ + Real.sqrt Ev₁)) := by
    have hcs := abs_interval_mul_le_sqrt hchqd.abs hcQ₁.abs
    simp only [sq_abs] at hcs
    rw [abs_of_nonneg
      (integral_nonneg zero_le_one fun _ _ ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _))] at hcs
    exact hcs.trans (mul_le_mul hhqd_L2 hhq₁_L2 (Real.sqrt_nonneg _) (by positivity))
  have hcs_2 : (∫ p in (0 : ℝ)..1, |hqd p| * |stripDerivQ u₂ q p|) ≤
      Real.sqrt 2 * (|Aqd| + Real.sqrt MH * Real.sqrt Evd) *
        (Real.sqrt C₀ * (C_b * μ * Real.sqrt μ + Real.sqrt Ev₂)) := by
    have hcs := abs_interval_mul_le_sqrt hchqd.abs hcQ₂.abs
    simp only [sq_abs] at hcs
    rw [abs_of_nonneg
      (integral_nonneg zero_le_one fun _ _ ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _))] at hcs
    exact hcs.trans (mul_le_mul hhqd_L2 hhq₂_L2 (Real.sqrt_nonneg _) (by positivity))
  have hcs_3 : (∫ p in (0 : ℝ)..1, |hqd p| * |vp₂ p|) ≤
      Real.sqrt 2 * (|Aqd| + Real.sqrt MH * Real.sqrt Evd) *
        (Real.sqrt (MH ^ 3) * Real.sqrt Ev₂) := by
    have hcs := abs_interval_mul_le_sqrt hchqd.abs hcvp₂.abs
    simp only [sq_abs] at hcs
    rw [abs_of_nonneg
      (integral_nonneg zero_le_one fun _ _ ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _))] at hcs
    have h2 := (Real.sqrt_le_sqrt hvp₂_sq).trans_eq
      (Real.sqrt_mul (pow_nonneg hMH_pos.le 3) Ev₂)
    exact hcs.trans (mul_le_mul hhqd_L2 h2 (Real.sqrt_nonneg _) (by positivity))
  have hcs_5 : (∫ p in (0 : ℝ)..1, |stripDerivQ u₁ q p| * |vpd p|) ≤
      Real.sqrt C₀ * (C_b * μ * Real.sqrt μ + Real.sqrt Ev₁) *
        (Real.sqrt (MH ^ 3) * Real.sqrt Evd) := by
    have hcs := abs_interval_mul_le_sqrt hcQ₁.abs hcvpd.abs
    simp only [sq_abs] at hcs
    rw [abs_of_nonneg
      (integral_nonneg zero_le_one fun _ _ ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _))] at hcs
    have h2 := (Real.sqrt_le_sqrt hvpd_sq).trans_eq (Real.sqrt_mul (pow_nonneg hMH_pos.le 3) Evd)
    exact hcs.trans (mul_le_mul hhq₁_L2 h2 (Real.sqrt_nonneg _) (by positivity))
  have hS_bd : |Aqd| + Real.sqrt MH * Real.sqrt Evd ≤
      (1 + Real.sqrt MH) * (|Aqd| + Real.sqrt Evd) := by
    have h1 : 0 ≤ Real.sqrt MH * |Aqd| := by positivity
    have h2 : 0 ≤ Real.sqrt Evd := Real.sqrt_nonneg _
    linarith only [h1, h2]
  have hA1 : Cc * μ * ((∫ p in (0 : ℝ)..1, |hqd p| * |stripDerivQ u₂ q p|) +
        ∫ p in (0 : ℝ)..1, |hqd p| * |stripDerivQ u₁ q p|) ≤
      (Cc * Real.sqrt 2 * Real.sqrt C₀ * (2 * C_b + 1) * (1 + Real.sqrt MH)) *
        (μ * Real.sqrt μ * (|Aqd| + Real.sqrt Evd) +
          (|Aqd| + Real.sqrt Evd) * (Real.sqrt Ev₁ + Real.sqrt Ev₂)) := by
    have hadd := add_le_add hcs_2 hcs_1
    have hfac : Real.sqrt 2 * (|Aqd| + Real.sqrt MH * Real.sqrt Evd) *
          (Real.sqrt C₀ * (C_b * μ * Real.sqrt μ + Real.sqrt Ev₂)) +
        Real.sqrt 2 * (|Aqd| + Real.sqrt MH * Real.sqrt Evd) *
          (Real.sqrt C₀ * (C_b * μ * Real.sqrt μ + Real.sqrt Ev₁)) =
        Real.sqrt 2 * Real.sqrt C₀ * (|Aqd| + Real.sqrt MH * Real.sqrt Evd) *
          (2 * C_b * (μ * Real.sqrt μ) + (Real.sqrt Ev₁ + Real.sqrt Ev₂)) := by ring
    rw [hfac] at hadd
    have h1 := mul_le_mul_of_nonneg_left hadd (show (0 : ℝ) ≤ Cc * μ by positivity)
    have h2 := mul_le_mul_of_nonneg_right hμ_le1
      (show (0 : ℝ) ≤ Cc * (Real.sqrt 2 * Real.sqrt C₀ *
        (|Aqd| + Real.sqrt MH * Real.sqrt Evd) *
        (2 * C_b * (μ * Real.sqrt μ) + (Real.sqrt Ev₁ + Real.sqrt Ev₂))) by positivity)
    have h3 : (|Aqd| + Real.sqrt MH * Real.sqrt Evd) *
        (2 * C_b * (μ * Real.sqrt μ) + (Real.sqrt Ev₁ + Real.sqrt Ev₂)) ≤
        (1 + Real.sqrt MH) * (2 * C_b + 1) *
          (μ * Real.sqrt μ * (|Aqd| + Real.sqrt Evd) +
            (|Aqd| + Real.sqrt Evd) * (Real.sqrt Ev₁ + Real.sqrt Ev₂)) := by
      have hm := mul_le_mul_of_nonneg_right hS_bd
        (show (0 : ℝ) ≤ 2 * C_b * (μ * Real.sqrt μ) + (Real.sqrt Ev₁ + Real.sqrt Ev₂) by
          positivity)
      have ha : 0 ≤ (1 + Real.sqrt MH) * (|Aqd| + Real.sqrt Evd) * (μ * Real.sqrt μ) := by
        positivity
      have hb : 0 ≤ 2 * C_b * (1 + Real.sqrt MH) *
          ((|Aqd| + Real.sqrt Evd) * (Real.sqrt Ev₁ + Real.sqrt Ev₂)) := by positivity
      linarith only [hm, ha, hb]
    have h4 := mul_le_mul_of_nonneg_left h3
      (show (0 : ℝ) ≤ Cc * Real.sqrt 2 * Real.sqrt C₀ by positivity)
    linarith only [h1, h2, h4]
  have hA3 : (∫ p in (0 : ℝ)..1, |hqd p| * |vp₂ p|) ≤
      (Real.sqrt 2 * Real.sqrt (MH ^ 3) * (1 + Real.sqrt MH)) *
        ((|Aqd| + Real.sqrt Evd) * (Real.sqrt Ev₁ + Real.sqrt Ev₂)) := by
    have h1 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hS_bd (Real.sqrt_nonneg 2))
      (show (0 : ℝ) ≤ Real.sqrt (MH ^ 3) * Real.sqrt Ev₂ by positivity)
    have h2 : Real.sqrt Ev₂ ≤ Real.sqrt Ev₁ + Real.sqrt Ev₂ := by
      linarith only [Real.sqrt_nonneg Ev₁]
    have h3 := mul_le_mul_of_nonneg_left h2
      (show (0 : ℝ) ≤ Real.sqrt 2 * ((1 + Real.sqrt MH) * (|Aqd| + Real.sqrt Evd)) *
        Real.sqrt (MH ^ 3) by positivity)
    linarith only [hcs_3, h1, h3]
  have hA4 : 2 * MH ^ 3 * |Ad| * (∫ p in (0 : ℝ)..1, (stripDerivQ u₁ q p) ^ 2) ≤
      (2 * MH ^ 3 * C₀ * (C_b ^ 2 + 1)) * (μ ^ 3 * |Ad| + |Ad| * (Ev₁ + Ev₂)) := by
    have h1 : (∫ p in (0 : ℝ)..1, (stripDerivQ u₁ q p) ^ 2) ≤
        C₀ * (C_b ^ 2 * μ ^ 3 + (Ev₁ + Ev₂)) :=
      hhq₁_sq.trans (mul_le_mul_of_nonneg_left
        (add_le_add hP1_sq (by linarith only [hEv₂_nn])) hC₀.le)
    have h2 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 2 * MH ^ 3 * |Ad| by positivity)
    have hn1 : 0 ≤ 2 * MH ^ 3 * C₀ * (μ ^ 3 * |Ad|) := by positivity
    have hn2 : 0 ≤ 2 * MH ^ 3 * C₀ * C_b ^ 2 * (|Ad| * (Ev₁ + Ev₂)) := by positivity
    linarith only [h2, hn1, hn2]
  have hA5 : (∫ p in (0 : ℝ)..1, |stripDerivQ u₁ q p| * |vpd p|) ≤
      (Real.sqrt C₀ * Real.sqrt (MH ^ 3) * (C_b + 1)) *
        (μ * Real.sqrt μ * (|Aqd| + Real.sqrt Evd) +
          (|Aqd| + Real.sqrt Evd) * (Real.sqrt Ev₁ + Real.sqrt Ev₂)) := by
    have h1 : Real.sqrt Evd ≤ |Aqd| + Real.sqrt Evd := by linarith only [abs_nonneg Aqd]
    have h2 : Real.sqrt Ev₁ ≤ Real.sqrt Ev₁ + Real.sqrt Ev₂ := by
      linarith only [Real.sqrt_nonneg Ev₂]
    have h3 : (C_b * μ * Real.sqrt μ + Real.sqrt Ev₁) * Real.sqrt Evd ≤
        (C_b + 1) * (μ * Real.sqrt μ * (|Aqd| + Real.sqrt Evd) +
          (|Aqd| + Real.sqrt Evd) * (Real.sqrt Ev₁ + Real.sqrt Ev₂)) := by
      have ha := mul_le_mul_of_nonneg_left h1
        (show (0 : ℝ) ≤ C_b * μ * Real.sqrt μ by positivity)
      have hb := mul_le_mul h2 h1 (Real.sqrt_nonneg _) (by positivity)
      have hc : 0 ≤ μ * Real.sqrt μ * (|Aqd| + Real.sqrt Evd) := by positivity
      have hd : 0 ≤ C_b * ((|Aqd| + Real.sqrt Evd) * (Real.sqrt Ev₁ + Real.sqrt Ev₂)) := by
        positivity
      linarith only [ha, hb, hc, hd]
    have h4 := mul_le_mul_of_nonneg_left h3
      (show (0 : ℝ) ≤ Real.sqrt C₀ * Real.sqrt (MH ^ 3) by positivity)
    linarith only [hcs_5, h4]
  have hsum := mul_le_mul_of_nonneg_left (add_le_add (add_le_add (add_le_add hA1 hA3) hA4) hA5)
    (show (0 : ℝ) ≤ 4 / mH ^ 2 by positivity)
  have hn1 : 0 ≤ μ ^ 3 * |Ad| + |Ad| * (Ev₁ + Ev₂) := by positivity
  have hn2 : 0 ≤ μ * Real.sqrt μ * (|Aqd| + Real.sqrt Evd) := by positivity
  have hn3 : 0 ≤ (|Aqd| + Real.sqrt Evd) * (Real.sqrt Ev₁ + Real.sqrt Ev₂) := by positivity
  have h4mH : 0 ≤ 4 / mH ^ 2 := by positivity
  set S₈ : ℝ := μ ^ 3 * |Ad| + |Ad| * (Ev₁ + Ev₂) +
    μ * Real.sqrt μ * (|Aqd| + Real.sqrt Evd) +
    (|Aqd| + Real.sqrt Evd) * (Real.sqrt Ev₁ + Real.sqrt Ev₂)
  have hfin : (4 / mH ^ 2) *
      ((Cc * Real.sqrt 2 * Real.sqrt C₀ * (2 * C_b + 1) * (1 + Real.sqrt MH)) *
          (μ * Real.sqrt μ * (|Aqd| + Real.sqrt Evd) +
            (|Aqd| + Real.sqrt Evd) * (Real.sqrt Ev₁ + Real.sqrt Ev₂)) +
        (Real.sqrt 2 * Real.sqrt (MH ^ 3) * (1 + Real.sqrt MH)) *
          ((|Aqd| + Real.sqrt Evd) * (Real.sqrt Ev₁ + Real.sqrt Ev₂)) +
        (2 * MH ^ 3 * C₀ * (C_b ^ 2 + 1)) * (μ ^ 3 * |Ad| + |Ad| * (Ev₁ + Ev₂)) +
        (Real.sqrt C₀ * Real.sqrt (MH ^ 3) * (C_b + 1)) *
          (μ * Real.sqrt μ * (|Aqd| + Real.sqrt Evd) +
            (|Aqd| + Real.sqrt Evd) * (Real.sqrt Ev₁ + Real.sqrt Ev₂))) ≤ K₈ * S₈ := by
    have hm1 := mul_le_mul_of_nonneg_left
      (show μ * Real.sqrt μ * (|Aqd| + Real.sqrt Evd) +
          (|Aqd| + Real.sqrt Evd) * (Real.sqrt Ev₁ + Real.sqrt Ev₂) ≤ S₈ by
        dsimp only [S₈]; linarith only [hn1])
      (show (0 : ℝ) ≤ Cc * Real.sqrt 2 * Real.sqrt C₀ * (2 * C_b + 1) * (1 + Real.sqrt MH) by
        positivity)
    have hm2 := mul_le_mul_of_nonneg_left
      (show (|Aqd| + Real.sqrt Evd) * (Real.sqrt Ev₁ + Real.sqrt Ev₂) ≤ S₈ by
        dsimp only [S₈]; linarith only [hn1, hn2])
      (show (0 : ℝ) ≤ Real.sqrt 2 * Real.sqrt (MH ^ 3) * (1 + Real.sqrt MH) by positivity)
    have hm3 := mul_le_mul_of_nonneg_left (show μ ^ 3 * |Ad| + |Ad| * (Ev₁ + Ev₂) ≤ S₈ by
      dsimp only [S₈]; linarith only [hn2, hn3])
      (show (0 : ℝ) ≤ 2 * MH ^ 3 * C₀ * (C_b ^ 2 + 1) by positivity)
    have hm4 := mul_le_mul_of_nonneg_left
      (show μ * Real.sqrt μ * (|Aqd| + Real.sqrt Evd) +
          (|Aqd| + Real.sqrt Evd) * (Real.sqrt Ev₁ + Real.sqrt Ev₂) ≤ S₈ by
        dsimp only [S₈]; linarith only [hn1])
      (show (0 : ℝ) ≤ Real.sqrt C₀ * Real.sqrt (MH ^ 3) * (C_b + 1) by positivity)
    have htot := mul_le_mul_of_nonneg_left (add_le_add (add_le_add (add_le_add hm1 hm2) hm3) hm4)
      h4mH
    dsimp only [K₈]; linarith only [htot]
  exact (hint.trans hsum).trans hfin


end DifferenceFlowForceTerms

end WaterWave
