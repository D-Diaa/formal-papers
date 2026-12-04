/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.NumberTheory.LanglandsTrace.ScatteringAsymptotics

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Zero-Integral Midpoint Spectral Sequence for the Selberg Main Term

Given a congruence level factorization $(h, Q)$ and a genus-$0$ one-cusp signature
`(0, ell)`, this module constructs a strictly increasing sequence of spectral parameters
`t : ℕ → ℝ` (with `t 0 = 0`, `lam k = 1 / 4 + (t k)^2` for `k ≥ 1`) whose counting remainder
`R₁ T = spectralCount lam T - scatteringMainTerm h Q ell T` has identically zero integral over
each consecutive level-set block $[a_n, a_{n+1}]$ of `scatteringMainTerm h Q ell`.

Consequently:
- `IsLaplaceEigenvalueSeq lam`, `1 / 4 < lam 1`, `smallEigenvalueCount lam = 1`,
  `quarterMultiplicity lam = 0`,
- `Summable (fun k ↦ 1 / (t (k + 1)) ^ 4)` (guaranteeing genus-$1$ canonical product convergence),
- `|R₁ T| ≤ 1` for large $T$, giving `R₁ =O[atTop] (T / log T)`,
- `|∫_0^T R₁| = O(1)` for large $T$, giving `(∫_0^T R₁) =O[atTop] (T / (log T)^2)`.

## Main Results
- `AutomorphicForm.exists_spectral_sequence_for_mainTerm`
-/

@[expose] public section

namespace AutomorphicForm

open PaperLib.AutomorphicForm

open Asymptotics Filter MeasureTheory Set Topology

section SpectralSequenceHelpers

private lemma isBigO_const_div_log_pow {f : ℝ → ℝ} {C M : ℝ} (hC : 0 ≤ C)
    (hf : ∀ T : ℝ, M ≤ T → ‖f T‖ ≤ C) (k : ℕ) :
    f =O[atTop] (fun T : ℝ ↦ T / (Real.log T) ^ k) := by
  have hlo : (fun T : ℝ ↦ (Real.log T) ^ k) =o[atTop] id := Real.isLittleO_pow_log_id_atTop
  have hev_log : ∀ᶠ T : ℝ in atTop, (Real.log T) ^ k ≤ T := by
    have hb := hlo.bound (show (0 : ℝ) < 1 by norm_num)
    filter_upwards [hb, eventually_ge_atTop (1 : ℝ)] with T hT hT1
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (Real.log_nonneg hT1) k), id,
      Real.norm_eq_abs, abs_of_pos (by linarith), one_mul] at hT
    exact hT
  refine IsBigO.of_bound C ?_
  filter_upwards [eventually_ge_atTop M, eventually_ge_atTop (2 : ℝ), hev_log] with T hTM hT2 hlog
  have hlog_pos : 0 < Real.log T := Real.log_pos (by linarith)
  have hpow_pos : 0 < (Real.log T) ^ k := pow_pos hlog_pos k
  have hge1 : 1 ≤ T / (Real.log T) ^ k := (one_le_div hpow_pos).mpr hlog
  have hnorm : ‖T / (Real.log T) ^ k‖ = T / (Real.log T) ^ k := by
    rw [Real.norm_eq_abs, abs_of_pos (by linarith)]
  rw [hnorm]
  calc ‖f T‖ ≤ C := hf T hTM
    _ = C * 1 := (mul_one C).symm
    _ ≤ C * (T / (Real.log T) ^ k) := mul_le_mul_of_nonneg_left hge1 hC

private lemma spectralCount_eq_index_of_strictMono {t : ℕ → ℝ} (ht0 : t 0 = 0)
    (ht_mono : StrictMono t) (n : ℕ) {u : ℝ} (hlo : t n ≤ u) (hhi : u < t (n + 1)) :
    spectralCount (fun k : ℕ ↦ if k = 0 then 0 else 1 / 4 + (t k) ^ 2) u = n := by
  set lam : ℕ → ℝ := fun k ↦ if k = 0 then 0 else 1 / 4 + (t k) ^ 2
  have ht_pos : ∀ {k : ℕ}, 1 ≤ k → 0 < t k := fun hk ↦ by
    rw [← ht0]; exact ht_mono hk
  have hu_nonneg : 0 ≤ u := by
    have : 0 ≤ t n := by rw [← ht0]; exact ht_mono.monotone (Nat.zero_le n)
    linarith
  have hiff (k : ℕ) :
      (1 / 4 < lam k ∧ Real.sqrt (lam k - 1 / 4) ≤ u) ↔ (1 ≤ k ∧ k ≤ n) := by
    cases k with
    | zero =>
      simp only [lam, ↓reduceIte]
      constructor <;> rintro ⟨h, _⟩
      · norm_num at h
      · omega
    | succ m =>
      have hpos : 0 < t (m + 1) := ht_pos (Nat.succ_pos m)
      have hlam : lam (m + 1) = 1 / 4 + (t (m + 1)) ^ 2 := by simp [lam]
      have hgt : 1 / 4 < lam (m + 1) := by rw [hlam]; nlinarith
      have hsqrt : Real.sqrt (lam (m + 1) - 1 / 4) = t (m + 1) := by
        rw [hlam, add_sub_cancel_left, Real.sqrt_sq hpos.le]
      rw [hsqrt]
      refine ⟨fun ⟨_, hle⟩ ↦ ⟨Nat.succ_pos m, ?_⟩, fun ⟨_, hle⟩ ↦ ⟨hgt, ?_⟩⟩
      · by_contra hgt_n
        have hlt : n + 1 ≤ m + 1 := by omega
        have : t (n + 1) ≤ t (m + 1) := ht_mono.monotone hlt
        linarith
      · exact (ht_mono.monotone hle).trans hlo
  rw [spectralCount_def]
  have e1 : {k : ℕ // 1 / 4 < lam k ∧ Real.sqrt (lam k - 1 / 4) ≤ u} ≃
      {k : ℕ // 1 ≤ k ∧ k ≤ n} := Equiv.subtypeEquivRight hiff
  have e2 : {k : ℕ // 1 ≤ k ∧ k ≤ n} ≃ Fin n :=
    { toFun := fun ⟨k, hk1, hkn⟩ ↦ ⟨k - 1, by omega⟩
      invFun := fun ⟨j, hj⟩ ↦ ⟨j + 1, by omega, by omega⟩
      left_inv := fun ⟨k, hk1, hkn⟩ ↦ by ext; dsimp; omega
      right_inv := fun ⟨j, hj⟩ ↦ by ext; dsimp }
  rw [Nat.card_congr (e1.trans e2), Nat.card_eq_fintype_card, Fintype.card_fin]

private lemma intervalIntegral_strict_between_zero_one {g : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hcont : ContinuousOn g (Set.Icc a b))
    (hge : ∀ u ∈ Set.Icc a b, 0 ≤ g u) (hle : ∀ u ∈ Set.Icc a b, g u ≤ 1)
    (hmid_pos : 0 < g ((a + b) / 2)) (hmid_lt : g ((a + b) / 2) < 1) :
    0 < (∫ u : ℝ in a..b, g u) ∧ (∫ u : ℝ in a..b, g u) < b - a := by
  have hmid_mem : (a + b) / 2 ∈ Set.Icc a b := ⟨by linarith, by linarith⟩
  have hpos1 : 0 < ∫ u : ℝ in a..b, g u :=
    intervalIntegral.integral_pos hab hcont (fun u hu ↦ hge u ⟨hu.1.le, hu.2⟩)
      ⟨(a + b) / 2, hmid_mem, hmid_pos⟩
  have hpos2 : 0 < ∫ u : ℝ in a..b, (1 - g u) :=
    intervalIntegral.integral_pos hab (continuousOn_const.sub hcont)
      (fun u hu ↦ by linarith [hle u ⟨hu.1.le, hu.2⟩]) ⟨(a + b) / 2, hmid_mem, by linarith⟩
  have hsub : (∫ u : ℝ in a..b, (1 - g u)) = (b - a) - ∫ u : ℝ in a..b, g u := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const
      (hcont.intervalIntegrable_of_Icc hab.le), intervalIntegral.integral_const, smul_eq_mul,
      mul_one]
  exact ⟨hpos1, by linarith⟩

end SpectralSequenceHelpers

/-- Existence of an ordered Laplace eigenvalue sequence `lam` with spectral parameters `t` whose
Selberg remainder `R₁ T = spectralCount lam T - scatteringMainTerm h Q ell T` has identically
vanishing integral over every large level-set block of `scatteringMainTerm h Q ell`, hence
satisfies both Hejhal remainder bounds and `Summable (fun k ↦ 1 / (t (k + 1)) ^ 4)`. -/
theorem exists_spectral_sequence_for_mainTerm {h Q : ℕ} (hh : 0 < h) {ell : List ℕ}
    (hsig : IsOneCuspSignature 0 ell) :
    ∃ (t : ℕ → ℝ) (lam : ℕ → ℝ),
      t 0 = 0 ∧
      StrictMono t ∧
      Tendsto t atTop atTop ∧
      (∀ k : ℕ, lam k = if k = 0 then 0 else 1 / 4 + (t k) ^ 2) ∧
      IsLaplaceEigenvalueSeq lam ∧
      1 / 4 < lam 1 ∧
      smallEigenvalueCount lam = 1 ∧
      quarterMultiplicity lam = 0 ∧
      Summable (fun k : ℕ ↦ 1 / (t (k + 1)) ^ 4) ∧
      (∀ T : ℝ, 0 < T → ContinuousWithinAt
        (fun u : ℝ ↦ (spectralCount lam u : ℝ) - scatteringMainTerm h Q ell u) (Ioi T) T) ∧
      (∀ T : ℝ, IntervalIntegrable
        (fun u : ℝ ↦ (spectralCount lam u : ℝ) - scatteringMainTerm h Q ell u) volume 0 T) ∧
      (fun u : ℝ ↦ (spectralCount lam u : ℝ) - scatteringMainTerm h Q ell u)
        =O[atTop] (fun T : ℝ ↦ T / Real.log T) ∧
      (fun T : ℝ ↦ ∫ u : ℝ in (0 : ℝ)..T,
        ((spectralCount lam u : ℝ) - scatteringMainTerm h Q ell u))
        =O[atTop] (fun T : ℝ ↦ T / (Real.log T) ^ 2) := by
  let F : ℝ → ℝ := scatteringMainTerm h Q ell
  have hF_diff : Differentiable ℝ F := fun u ↦
    (hasDerivAt_scatteringMainTerm hh ell u).differentiableAt
  have hF_cont : Continuous F := continuous_scatteringMainTerm hh ell
  obtain ⟨T₀, hT₀4, hF'_bd⟩ := exists_scatteringMainTerm_deriv_bounds (Q := Q) hh hsig
  have hT₀_pos : 0 < T₀ := by linarith
  set V : ℝ := oneCuspGaussBonnetVolume 0 ell
  have hV_pos : 0 < V := hsig.vol_pos
  set c₁ : ℝ := V / (4 * Real.pi)
  set c₂ : ℝ := 3 * V / (4 * Real.pi)
  have hc₁_pos : 0 < c₁ := by positivity
  have hc₂_pos : 0 < c₂ := by positivity
  have hF_strictMono : StrictMonoOn F (Set.Ici T₀) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici T₀) hF_cont.continuousOn fun u hu ↦ ?_
    rw [interior_Ici] at hu
    have h1 := (hF'_bd u hu.le).1
    have : 0 < c₁ * u := mul_pos hc₁_pos (hT₀_pos.trans hu)
    dsimp only [F]
    linarith
  have hF_quad_lo : ∀ u : ℝ, T₀ ≤ u → F T₀ + (c₁ / 2) * (u ^ 2 - T₀ ^ 2) ≤ F u := by
    intro u hu
    let g₁ : ℝ → ℝ := fun x ↦ F x - (c₁ / 2) * x ^ 2
    have hg₁_mono : MonotoneOn g₁ (Set.Ici T₀) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici T₀)
        (hF_cont.sub (continuous_const.mul (continuous_pow 2))).continuousOn
        (fun x _ ↦ (hF_diff x).sub
          ((differentiableAt_const _).mul (differentiableAt_id.pow 2)) |>.differentiableWithinAt)
        fun x hx ↦ ?_
      rw [interior_Ici] at hx
      have hd : HasDerivAt g₁ (deriv F x - c₁ * x) x := by
        have h1 : HasDerivAt F (deriv F x) x := (hF_diff x).hasDerivAt
        have h2 : HasDerivAt (fun y : ℝ ↦ (c₁ / 2) * y ^ 2) (c₁ * x) x := by
          have hp : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
          convert hp.const_mul (c₁ / 2) using 1; ring
        exact h1.sub h2
      rw [hd.deriv]
      linarith [(hF'_bd x hx.le).1]
    have hle := hg₁_mono Set.self_mem_Ici hu hu
    dsimp only [g₁] at hle
    linarith
  have hF_quad_hi : ∀ u : ℝ, T₀ ≤ u → F u ≤ F T₀ + (c₂ / 2) * (u ^ 2 - T₀ ^ 2) := by
    intro u hu
    let g₂ : ℝ → ℝ := fun x ↦ (c₂ / 2) * x ^ 2 - F x
    have hg₂_mono : MonotoneOn g₂ (Set.Ici T₀) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici T₀)
        ((continuous_const.mul (continuous_pow 2)).sub hF_cont).continuousOn
        (fun x _ ↦ (((differentiableAt_const _).mul (differentiableAt_id.pow 2)).sub
          (hF_diff x)).differentiableWithinAt)
        fun x hx ↦ ?_
      rw [interior_Ici] at hx
      have hd : HasDerivAt g₂ (c₂ * x - deriv F x) x := by
        have h1 : HasDerivAt F (deriv F x) x := (hF_diff x).hasDerivAt
        have h2 : HasDerivAt (fun y : ℝ ↦ (c₂ / 2) * y ^ 2) (c₂ * x) x := by
          have hp : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
          convert hp.const_mul (c₂ / 2) using 1; ring
        exact h2.sub h1
      rw [hd.deriv]
      linarith [(hF'_bd x hx.le).2]
    have hle := hg₂_mono Set.self_mem_Ici hu hu
    dsimp only [g₂] at hle
    linarith
  have hF_lin_lo : ∀ x y : ℝ, T₀ ≤ x → x ≤ y → c₁ * T₀ * (y - x) ≤ F y - F x := by
    intro x y hx hxy
    rcases hxy.eq_or_lt with rfl | hlt
    · simp
    · obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope F (deriv F) hlt
        hF_cont.continuousOn fun u _ ↦ (hF_diff u).hasDerivAt
      have hsub_pos : 0 < y - x := sub_pos.mpr hlt
      have hderiv_ge : c₁ * T₀ ≤ deriv F ξ := by
        have h1 := (hF'_bd ξ (hx.trans hξ.1.le)).1
        have h2 : c₁ * T₀ ≤ c₁ * ξ := mul_le_mul_of_nonneg_left (hx.trans hξ.1.le) hc₁_pos.le
        linarith
      have heq : F y - F x = deriv F ξ * (y - x) := by
        have := congr_arg (· * (y - x)) hslope
        rw [div_mul_cancel₀ _ hsub_pos.ne'] at this
        exact this.symm
      rw [heq]
      exact mul_le_mul_of_nonneg_right hderiv_ge hsub_pos.le
  have hF_tendsto : Tendsto F atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_
      (show Tendsto (fun u : ℝ ↦ F T₀ + (c₁ / 2) * (u ^ 2 - T₀ ^ 2)) atTop atTop from ?_)
    · filter_upwards [eventually_ge_atTop T₀] with u hu using hF_quad_lo u hu
    · have hsq : Tendsto (fun u : ℝ ↦ u ^ 2) atTop atTop :=
        (tendsto_pow_atTop (by norm_num : 2 ≠ 0))
      have hsub : Tendsto (fun u : ℝ ↦ u ^ 2 - T₀ ^ 2) atTop atTop :=
        hsq.atTop_add tendsto_const_nhds
      exact tendsto_const_nhds.add_atTop (hsub.const_mul_atTop (by positivity))
  set K₀ : ℕ := ⌊max 0 (F T₀)⌋₊ + 1
  have hK₀_pos : 1 ≤ K₀ := Nat.succ_pos _
  have hFT₀_lt_K₀ : F T₀ < (K₀ : ℝ) := by
    have h1 : max 0 (F T₀) < (K₀ : ℝ) := by
      push_cast [K₀]; exact Nat.lt_floor_add_one (max 0 (F T₀))
    exact (le_max_right 0 (F T₀)).trans_lt h1
  have hexists_a : ∀ n : ℕ, K₀ ≤ n → ∃ x : ℝ, T₀ < x ∧ F x = (n : ℝ) := by
    intro n hn
    have hFT₀_lt : F T₀ < (n : ℝ) := hFT₀_lt_K₀.trans_le (Nat.cast_le.mpr hn)
    have hsurj : Set.Ici (F T₀) ⊆ F '' Set.Ici T₀ :=
      intermediate_value_Ici hF_cont.continuousOn hF_tendsto
    obtain ⟨x, hx_ge, hFx⟩ := hsurj hFT₀_lt.le
    have hx_gt : T₀ < x := lt_of_le_of_ne hx_ge fun h0 ↦ by
      rw [h0, hFx] at hFT₀_lt; exact lt_irrefl _ hFT₀_lt
    exact ⟨x, hx_gt, hFx⟩
  let a : ℕ → ℝ := fun n ↦ if h : K₀ ≤ n then Classical.choose (hexists_a n h) else 0
  have ha_gt : ∀ {n : ℕ}, K₀ ≤ n → T₀ < a n := fun {n} hn ↦ by
    simp only [a, hn, ↓reduceDIte]; exact (Classical.choose_spec (hexists_a n hn)).1
  have ha_eq : ∀ {n : ℕ}, K₀ ≤ n → F (a n) = (n : ℝ) := fun {n} hn ↦ by
    simp only [a, hn, ↓reduceDIte]; exact (Classical.choose_spec (hexists_a n hn)).2
  have ha_strict : ∀ {m n : ℕ}, K₀ ≤ m → m < n → a m < a n := by
    intro m n hm hmn
    by_contra hle
    push Not at hle
    have hge : F (a n) ≤ F (a m) :=
      hF_strictMono.monotoneOn (ha_gt (hm.trans hmn.le)).le (ha_gt hm).le hle
    rw [ha_eq (hm.trans hmn.le), ha_eq hm] at hge
    have : (m : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hmn
    linarith
  have ha_gap : ∀ {n : ℕ}, K₀ ≤ n → a (n + 1) - a n ≤ 1 / (c₁ * T₀) := by
    intro n hn
    have hlin := hF_lin_lo (a n) (a (n + 1)) (ha_gt hn).le (ha_strict hn (Nat.lt_succ_self n)).le
    rw [ha_eq (n := n + 1) (by omega), ha_eq hn, Nat.cast_add, Nat.cast_one, add_sub_cancel_left]
      at hlin
    rw [le_div_iff₀ (mul_pos hc₁_pos hT₀_pos)]
    linarith
  have ha_sq_ge : ∀ {n : ℕ}, 2 * K₀ ≤ n → (n : ℝ) / c₂ ≤ (a n) ^ 2 := by
    intro n hn
    have hnK : K₀ ≤ n := by omega
    have hhi := hF_quad_hi (a n) (ha_gt hnK).le
    rw [ha_eq hnK] at hhi
    have hn_half : (n : ℝ) / 2 ≤ (n : ℝ) - F T₀ := by
      have h2K : (2 * K₀ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have hsq_ge : (n : ℝ) / 2 ≤ (c₂ / 2) * (a n) ^ 2 := by
      have hT₀_sq : 0 ≤ (c₂ / 2) * T₀ ^ 2 := by positivity
      linarith
    rw [div_le_iff₀ hc₂_pos]
    linarith
  have ha_tendsto : Tendsto a atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro B
    refine ⟨max (2 * K₀) (⌈c₂ * (max B 0) ^ 2⌉₊ + 1), fun n hn ↦ ?_⟩
    have hn2K : 2 * K₀ ≤ n := (le_max_left _ _).trans hn
    have hnB : c₂ * (max B 0) ^ 2 ≤ (n : ℝ) := by
      have h1 : (⌈c₂ * (max B 0) ^ 2⌉₊ : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast ((le_max_right _ _).trans hn |> le_trans (Nat.le_succ _))
      exact (Nat.le_ceil _).trans h1
    have hsq : (max B 0) ^ 2 ≤ (a n) ^ 2 := by
      have h1 := ha_sq_ge hn2K
      have h2 : (max B 0) ^ 2 ≤ (n : ℝ) / c₂ := (le_div_iff₀ hc₂_pos).mpr (by linarith)
      linarith
    have ha_pos : 0 ≤ a n := (hT₀_pos.trans (ha_gt (by omega))).le
    have hmax_le : max B 0 ≤ a n := by nlinarith [le_max_right B 0]
    exact (le_max_left B 0).trans hmax_le
  let t : ℕ → ℝ := fun j ↦
    if j = 0 then 0
    else if j ≤ K₀ then (j : ℝ) * T₀ / ((K₀ : ℝ) + 1)
    else a j - ∫ u : ℝ in (a (j - 1))..(a j), (F u - ((j - 1 : ℕ) : ℝ))
  have ht0 : t 0 = 0 := by simp [t]
  have ht_low : ∀ {j : ℕ}, 1 ≤ j → j ≤ K₀ → t j = (j : ℝ) * T₀ / ((K₀ : ℝ) + 1) := by
    intro j hj1 hjK
    have hj0 : j ≠ 0 := by omega
    simp [t, hj0, hjK]
  have ht_high : ∀ {n : ℕ}, K₀ ≤ n →
      t (n + 1) = a (n + 1) - ∫ u : ℝ in (a n)..(a (n + 1)), (F u - (n : ℝ)) := by
    intro n hn
    have hle : ¬ n + 1 ≤ K₀ := by omega
    simp [t, hle]
  have ht_between : ∀ {n : ℕ}, K₀ ≤ n → a n < t (n + 1) ∧ t (n + 1) < a (n + 1) := by
    intro n hn
    rw [ht_high hn]
    have hab : a n < a (n + 1) := ha_strict hn (Nat.lt_succ_self n)
    have hge : ∀ u ∈ Set.Icc (a n) (a (n + 1)), 0 ≤ F u - (n : ℝ) := by
      intro u hu
      have h1 := hF_strictMono.monotoneOn (ha_gt hn).le ((ha_gt hn).le.trans hu.1) hu.1
      rw [ha_eq hn] at h1; linarith
    have hle : ∀ u ∈ Set.Icc (a n) (a (n + 1)), F u - (n : ℝ) ≤ 1 := by
      intro u hu
      have h1 := hF_strictMono.monotoneOn ((ha_gt hn).le.trans hu.1)
        (ha_gt (n := n + 1) (by omega)).le hu.2
      rw [ha_eq (n := n + 1) (by omega), Nat.cast_add, Nat.cast_one] at h1; linarith
    have hmid_lo : a n < (a n + a (n + 1)) / 2 := by linarith
    have hmid_hi : (a n + a (n + 1)) / 2 < a (n + 1) := by linarith
    have hmid_pos : 0 < F ((a n + a (n + 1)) / 2) - (n : ℝ) := by
      have h1 := hF_strictMono (ha_gt hn).le ((ha_gt hn).le.trans hmid_lo.le) hmid_lo
      rw [ha_eq hn] at h1; linarith
    have hmid_lt : F ((a n + a (n + 1)) / 2) - (n : ℝ) < 1 := by
      have h1 := hF_strictMono ((ha_gt hn).le.trans hmid_lo.le)
        (ha_gt (n := n + 1) (by omega)).le hmid_hi
      rw [ha_eq (n := n + 1) (by omega), Nat.cast_add, Nat.cast_one] at h1; linarith
    have hcont_fn : ContinuousOn (fun u : ℝ ↦ F u - (n : ℝ)) (Set.Icc (a n) (a (n + 1))) :=
      hF_cont.continuousOn.sub continuousOn_const
    have hint := intervalIntegral_strict_between_zero_one hab hcont_fn hge hle hmid_pos hmid_lt
    exact ⟨by linarith, by linarith⟩
  have ht_mono : StrictMono t := by
    refine strictMono_nat_of_lt_succ fun j ↦ ?_
    by_cases hj0 : j = 0
    · subst hj0
      rw [ht0, ht_low le_rfl hK₀_pos]
      positivity
    · by_cases hjK : j < K₀
      · rw [ht_low (by omega) hjK.le, ht_low (by omega) hjK]
        have hden : (0 : ℝ) < (K₀ : ℝ) + 1 := by positivity
        rw [div_lt_div_iff_of_pos_right hden]
        have hlt : (j : ℝ) < ((j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self j
        exact mul_lt_mul_of_pos_right hlt hT₀_pos
      · by_cases hjeq : j = K₀
        · subst hjeq
          rw [ht_low hK₀_pos le_rfl]
          have h1 : (K₀ : ℝ) * T₀ / ((K₀ : ℝ) + 1) < T₀ := by
            rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (K₀ : ℝ) + 1)]
            nlinarith
          exact h1.trans ((ha_gt le_rfl).trans (ht_between le_rfl).1)
        · have hj_gt : K₀ < j := by omega
          have hprev := (ht_between (n := j - 1) (by omega)).2
          have hnext := (ht_between (n := j) hj_gt.le).1
          rw [show j - 1 + 1 = j by omega] at hprev
          exact hprev.trans hnext
  have ht_tendsto : Tendsto t atTop atTop := by
    have hshift : Tendsto (fun n : ℕ ↦ t (n + 1)) atTop atTop := by
      refine tendsto_atTop_mono' atTop ?_ ha_tendsto
      filter_upwards [eventually_ge_atTop K₀] with n hn using (ht_between hn).1.le
    rw [tendsto_atTop_atTop] at hshift ⊢
    intro b
    obtain ⟨N, hN⟩ := hshift b
    exact ⟨N + 1, fun m hm ↦ by
      have := hN (m - 1) (by omega)
      rwa [show m - 1 + 1 = m by omega] at this⟩
  let lam : ℕ → ℝ := fun k ↦ if k = 0 then 0 else 1 / 4 + (t k) ^ 2
  have hlam_eq : ∀ k : ℕ, lam k = if k = 0 then 0 else 1 / 4 + (t k) ^ 2 := fun _ ↦ rfl
  have hlam0 : lam 0 = 0 := by simp [lam]
  have ht1_pos : 0 < t 1 := by rw [← ht0]; exact ht_mono (Nat.succ_pos 0)
  have hlam1_gt : 1 / 4 < lam 1 := by simp only [lam, one_ne_zero, ↓reduceIte]; nlinarith
  have hlam_mono : Monotone lam := by
    intro i j hij
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · rcases Nat.eq_zero_or_pos j with rfl | hj
      · exact le_rfl
      · simp only [lam, ↓reduceIte, hj.ne']
        nlinarith
    · have hj : j ≠ 0 := by omega
      simp only [lam, hi.ne', hj, ↓reduceIte]
      have hti_pos : 0 ≤ t i := by rw [← ht0]; exact ht_mono.monotone (Nat.zero_le i)
      have hle : t i ≤ t j := ht_mono.monotone hij
      nlinarith
  have hlam_tendsto : Tendsto lam atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro B
    obtain ⟨N, hN⟩ := (tendsto_atTop_atTop.mp ht_tendsto) (max (Real.sqrt (max B 0)) 0 + 1)
    refine ⟨max N 1, fun k hk ↦ ?_⟩
    have hk0 : k ≠ 0 := by omega
    simp only [lam, hk0, ↓reduceIte]
    have htk : Real.sqrt (max B 0) + 1 ≤ t k := by
      have := hN k ((le_max_left N 1).trans hk)
      linarith [le_max_left (Real.sqrt (max B 0)) 0]
    have hsq : max B 0 ≤ (t k) ^ 2 := by
      have hsqrt_nn : 0 ≤ Real.sqrt (max B 0) := Real.sqrt_nonneg _
      have : (Real.sqrt (max B 0)) ^ 2 ≤ (t k) ^ 2 := by nlinarith
      rwa [Real.sq_sqrt (le_max_right B 0)] at this
    linarith [le_max_left B 0]
  have hlam_seq : IsLaplaceEigenvalueSeq lam :=
    (isLaplaceEigenvalueSeq_iff lam).mpr ⟨hlam0, by linarith, hlam_mono, hlam_tendsto⟩
  have ⟨hsmall, hquart⟩ :=
    hlam_seq.smallEigenvalueCount_eq_one_and_quarter_eq_zero_iff.mpr hlam1_gt
  have hsum_t4 : Summable (fun k : ℕ ↦ 1 / (t (k + 1)) ^ 4) := by
    have hsq_sum : Summable (fun k : ℕ ↦ c₂ ^ 2 / (k : ℝ) ^ 2) := by
      have h1 := (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)).mul_left (c₂ ^ 2)
      simpa only [div_eq_mul_inv, one_mul] using h1
    refine Summable.of_norm_bounded_eventually (g := fun k : ℕ ↦ c₂ ^ 2 / (k : ℝ) ^ 2) hsq_sum ?_
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [eventually_ge_atTop (2 * K₀)] with k hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have ha_pos : 0 < a k := hT₀_pos.trans (ha_gt (by omega))
    have htk_gt : a k < t (k + 1) := (ht_between (by omega)).1
    have htk_pos : 0 < t (k + 1) := ha_pos.trans htk_gt
    have hsq : (k : ℝ) / c₂ ≤ (t (k + 1)) ^ 2 :=
      (ha_sq_ge hk).trans (by nlinarith)
    have h4 : (k : ℝ) ^ 2 / c₂ ^ 2 ≤ (t (k + 1)) ^ 4 := by
      have h1 : ((k : ℝ) / c₂) ^ 2 ≤ ((t (k + 1)) ^ 2) ^ 2 := by
        nlinarith [div_nonneg hk_pos.le hc₂_pos.le]
      convert h1 using 1 <;> ring
    rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
    have hinv : 1 / (t (k + 1)) ^ 4 ≤ 1 / ((k : ℝ) ^ 2 / c₂ ^ 2) :=
      one_div_le_one_div_of_le (by positivity) h4
    rwa [one_div_div] at hinv
  let R₁ : ℝ → ℝ := fun u ↦ (spectralCount lam u : ℝ) - F u
  have hR₁_rcont : ∀ T : ℝ, 0 < T → ContinuousWithinAt R₁ (Ioi T) T := by
    intro T hT
    have h1 := hlam_seq.tendsto_spectralCount_nhdsGT hT
    have h1_re : Tendsto (fun u : ℝ ↦ (spectralCount lam u : ℝ)) (𝓝[>] T)
        (𝓝 (spectralCount lam T : ℝ)) := by
      have := (Complex.continuous_re.tendsto _).comp h1
      simpa only [Function.comp_def, Complex.natCast_re] using this
    have h2 : ContinuousWithinAt F (Ioi T) T := hF_cont.continuousAt.continuousWithinAt
    exact h1_re.sub h2
  have hspec_mono : Monotone (fun u : ℝ ↦ (spectralCount lam u : ℝ)) := by
    intro x y hxy
    dsimp only
    exact_mod_cast by
      by_cases hy : y ≤ 0
      · rw [spectralCount_of_nonpos lam (hxy.trans hy), spectralCount_of_nonpos lam hy]
      · push Not at hy
        by_cases hx : x ≤ 0
        · rw [spectralCount_of_nonpos lam hx]; exact Nat.zero_le _
        · push Not at hx
          rw [spectralCount_eq_card_Ioc lam hx, spectralCount_eq_card_Ioc lam hy]
          have hfin : {k : ℕ | 1 / 4 < lam k ∧ lam k ≤ 1 / 4 + y ^ 2}.Finite :=
            (hlam_seq.finite_le (1 / 4 + y ^ 2)).subset fun _ hk ↦ hk.2
          have : Finite {k : ℕ // 1 / 4 < lam k ∧ lam k ≤ 1 / 4 + y ^ 2} := hfin.to_subtype
          refine Nat.card_le_card_of_injective
            (fun ⟨k, hk1, hk2⟩ ↦ ⟨k, hk1, hk2.trans (by nlinarith)⟩)
            fun ⟨a, _, _⟩ ⟨b, _, _⟩ hab ↦ ?_
          dsimp only at hab; exact Subtype.ext (Subtype.mk.inj hab)
  have hR₁_int : ∀ T : ℝ, IntervalIntegrable R₁ volume 0 T := fun T ↦
    (hspec_mono.intervalIntegrable).sub (hF_cont.intervalIntegrable 0 T)
  have ht_lt_a : ∀ {n : ℕ}, K₀ ≤ n → t n < a n := by
    intro n hn
    by_cases hne : n = K₀
    · subst hne
      rw [ht_low hK₀_pos le_rfl]
      have h1 : (K₀ : ℝ) * T₀ / ((K₀ : ℝ) + 1) < T₀ := by
        rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (K₀ : ℝ) + 1)]; nlinarith
      exact h1.trans (ha_gt le_rfl)
    · have hprev := (ht_between (n := n - 1) (by omega)).2
      rwa [show n - 1 + 1 = n by omega] at hprev
  have hR₁_block_abs : ∀ {n : ℕ}, K₀ ≤ n → ∀ u ∈ Set.Icc (a n) (a (n + 1)), |R₁ u| ≤ 1 := by
    intro n hn u hu
    have hFu_lo : (n : ℝ) ≤ F u := by
      have := hF_strictMono.monotoneOn (ha_gt hn).le ((ha_gt hn).le.trans hu.1) hu.1
      rwa [ha_eq hn] at this
    have hFu_hi : F u ≤ (n : ℝ) + 1 := by
      have := hF_strictMono.monotoneOn ((ha_gt hn).le.trans hu.1)
        (ha_gt (n := n + 1) (by omega)).le hu.2
      rwa [ha_eq (n := n + 1) (by omega), Nat.cast_add, Nat.cast_one] at this
    have ht_n_lt : t n < a n := ht_lt_a hn
    have hspec_val : spectralCount lam u = n ∨ spectralCount lam u = n + 1 := by
      by_cases hlt : u < t (n + 1)
      · left; exact spectralCount_eq_index_of_strictMono ht0 ht_mono n (ht_n_lt.le.trans hu.1) hlt
      · push Not at hlt
        right
        exact spectralCount_eq_index_of_strictMono ht0 ht_mono (n + 1) hlt
          (hu.2.trans_lt (ht_between (n := n + 1) (by omega)).1)
    dsimp only [R₁]
    rcases hspec_val with hval | hval
    · rw [hval, abs_le]; constructor <;> linarith
    · rw [hval, Nat.cast_add, Nat.cast_one, abs_le]; constructor <;> linarith
  have hR₁_block_zero : ∀ {n : ℕ}, K₀ ≤ n → (∫ u : ℝ in (a n)..(a (n + 1)), R₁ u) = 0 := by
    intro n hn
    have hbet := ht_between hn
    have ht_n_lt : t n < a n := ht_lt_a hn
    have hleft_int : IntervalIntegrable R₁ volume (a n) (t (n + 1)) :=
      (hspec_mono.intervalIntegrable).sub (hF_cont.intervalIntegrable _ _)
    have hright_int : IntervalIntegrable R₁ volume (t (n + 1)) (a (n + 1)) :=
      (hspec_mono.intervalIntegrable).sub (hF_cont.intervalIntegrable _ _)
    rw [← intervalIntegral.integral_add_adjacent_intervals hleft_int hright_int]
    have hleft_eq : (∫ u : ℝ in (a n)..(t (n + 1)), R₁ u) =
        ∫ u : ℝ in (a n)..(t (n + 1)), ((n : ℝ) - F u) := by
      refine intervalIntegral.integral_congr_ae ?_
      have hne_ae : ∀ᵐ u ∂volume, u ≠ t (n + 1) :=
        ae_iff.mpr (by simp)
      filter_upwards [hne_ae] with u hu_ne hu_mem
      rw [Set.uIoc_of_le hbet.1.le] at hu_mem
      have hlt : u < t (n + 1) := lt_of_le_of_ne hu_mem.2 hu_ne
      have hsc := spectralCount_eq_index_of_strictMono ht0 ht_mono n
        (ht_n_lt.le.trans hu_mem.1.le) hlt
      dsimp only [R₁, lam]; rw [hsc]
    have hright_eq : (∫ u : ℝ in (t (n + 1))..(a (n + 1)), R₁ u) =
        ∫ u : ℝ in (t (n + 1))..(a (n + 1)), ((n : ℝ) + 1 - F u) := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards with u hu_mem
      rw [Set.uIoc_of_le hbet.2.le] at hu_mem
      have hsc := spectralCount_eq_index_of_strictMono ht0 ht_mono (n + 1)
        hu_mem.1.le (hu_mem.2.trans_lt (ht_between (n := n + 1) (by omega)).1)
      dsimp only [R₁, lam]; rw [hsc]; push_cast; ring
    rw [hleft_eq, hright_eq]
    have hint_sub : ∀ c d : ℝ, IntervalIntegrable (fun u : ℝ ↦ (n : ℝ) - F u) volume c d :=
      fun c d ↦ (continuous_const.sub hF_cont).intervalIntegrable c d
    have hsplit_right : (∫ u : ℝ in (t (n + 1))..(a (n + 1)), ((n : ℝ) + 1 - F u)) =
        (a (n + 1) - t (n + 1)) + ∫ u : ℝ in (t (n + 1))..(a (n + 1)), ((n : ℝ) - F u) := by
      have hfn : (fun u : ℝ ↦ (n : ℝ) + 1 - F u) = fun u : ℝ ↦ 1 + ((n : ℝ) - F u) :=
        funext fun u ↦ by ring
      rw [hfn, intervalIntegral.integral_add intervalIntegrable_const (hint_sub _ _),
        intervalIntegral.integral_const, smul_eq_mul, mul_one]
    rw [hsplit_right, add_left_comm,
      intervalIntegral.integral_add_adjacent_intervals (hint_sub _ _) (hint_sub _ _)]
    have hneg : (∫ u : ℝ in (a n)..(a (n + 1)), ((n : ℝ) - F u)) =
        -(∫ u : ℝ in (a n)..(a (n + 1)), (F u - (n : ℝ))) := by
      rw [← intervalIntegral.integral_neg]
      exact intervalIntegral.integral_congr fun u _ ↦ by ring
    rw [hneg, ht_high hn]
    ring
  have hR₁_prefix_zero : ∀ m : ℕ, (∫ u : ℝ in (a K₀)..(a (K₀ + m)), R₁ u) = 0 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have h1 : IntervalIntegrable R₁ volume (a K₀) (a (K₀ + m)) :=
        (hspec_mono.intervalIntegrable).sub (hF_cont.intervalIntegrable _ _)
      have h2 : IntervalIntegrable R₁ volume (a (K₀ + m)) (a (K₀ + m + 1)) :=
        (hspec_mono.intervalIntegrable).sub (hF_cont.intervalIntegrable _ _)
      rw [show K₀ + (m + 1) = K₀ + m + 1 by omega,
        ← intervalIntegral.integral_add_adjacent_intervals h1 h2, ih,
        hR₁_block_zero (Nat.le_add_right K₀ m), add_zero]
  have hloc_block : ∀ T : ℝ, a K₀ ≤ T → ∃ m : ℕ, a (K₀ + m) ≤ T ∧ T ≤ a (K₀ + m + 1) := by
    intro T hT
    have hex : ∃ m : ℕ, T < a (K₀ + m) := by
      obtain ⟨N, hN⟩ := (tendsto_atTop_atTop.mp ha_tendsto) (T + 1)
      exact ⟨N, by linarith [hN (K₀ + N) (Nat.le_add_left N K₀)]⟩
    let m₁ := Nat.find hex
    have hm₁_gt : T < a (K₀ + m₁) := Nat.find_spec hex
    have hm₁_pos : 0 < m₁ := by
      by_contra h0
      have hm0 : m₁ = 0 := by omega
      rw [hm0, add_zero] at hm₁_gt
      linarith
    have hprev : ¬ T < a (K₀ + (m₁ - 1)) := Nat.find_min hex (by omega)
    push Not at hprev
    exact ⟨m₁ - 1, hprev, by rw [show K₀ + (m₁ - 1) + 1 = K₀ + m₁ by omega]; exact hm₁_gt.le⟩
  have hR₁_bd : ∀ T : ℝ, a K₀ ≤ T → ‖R₁ T‖ ≤ 1 := by
    intro T hT
    obtain ⟨m, hlo, hhi⟩ := hloc_block T hT
    rw [Real.norm_eq_abs]
    exact hR₁_block_abs (Nat.le_add_right K₀ m) T ⟨hlo, hhi⟩
  have hR₁_int_bd : ∀ T : ℝ, a K₀ ≤ T →
      ‖∫ u : ℝ in (0 : ℝ)..T, R₁ u‖ ≤ |∫ u : ℝ in (0 : ℝ)..(a K₀), R₁ u| + 1 / (c₁ * T₀) := by
    intro T hT
    obtain ⟨m, hlo, hhi⟩ := hloc_block T hT
    have hsplit1 := (intervalIntegral.integral_add_adjacent_intervals
      (hR₁_int (a K₀))
      ((hspec_mono.intervalIntegrable).sub (hF_cont.intervalIntegrable (a K₀) T))).symm
    have hsplit2 := (intervalIntegral.integral_add_adjacent_intervals
      ((hspec_mono.intervalIntegrable (μ := volume)).sub
        (hF_cont.intervalIntegrable (a K₀) (a (K₀ + m))))
      ((hspec_mono.intervalIntegrable (μ := volume)).sub
        (hF_cont.intervalIntegrable (a (K₀ + m)) T))).symm
    rw [hsplit1, hsplit2, hR₁_prefix_zero m, zero_add]
    have htail : ‖∫ u : ℝ in (a (K₀ + m))..T, R₁ u‖ ≤ 1 / (c₁ * T₀) := by
      have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (C := (1 : ℝ))
        (a := a (K₀ + m)) (b := T) (f := R₁) fun u hu ↦ by
        rw [Set.uIoc_of_le hlo] at hu
        rw [Real.norm_eq_abs]
        exact hR₁_block_abs (Nat.le_add_right K₀ m) u ⟨hu.1.le, hu.2.trans hhi⟩
      rw [one_mul, abs_of_nonneg (sub_nonneg.mpr hlo)] at h1
      have hgap := ha_gap (Nat.le_add_right K₀ m)
      linarith
    calc ‖(∫ u : ℝ in (0 : ℝ)..(a K₀), R₁ u) + ∫ u : ℝ in (a (K₀ + m))..T, R₁ u‖
        ≤ ‖∫ u : ℝ in (0 : ℝ)..(a K₀), R₁ u‖ + ‖∫ u : ℝ in (a (K₀ + m))..T, R₁ u‖ :=
          norm_add_le _ _
      _ ≤ |∫ u : ℝ in (0 : ℝ)..(a K₀), R₁ u| + 1 / (c₁ * T₀) := by
          rw [Real.norm_eq_abs]; linarith
  have hO1 : R₁ =O[atTop] (fun T : ℝ ↦ T / Real.log T) := by
    simpa only [pow_one] using isBigO_const_div_log_pow (by norm_num) hR₁_bd 1
  have hO2 : (fun T : ℝ ↦ ∫ u : ℝ in (0 : ℝ)..T, R₁ u) =O[atTop]
      (fun T : ℝ ↦ T / (Real.log T) ^ 2) :=
    isBigO_const_div_log_pow (by positivity) hR₁_int_bd 2
  exact ⟨t, lam, ht0, ht_mono, ht_tendsto, hlam_eq, hlam_seq, hlam1_gt, hsmall, hquart,
    hsum_t4, hR₁_rcont, hR₁_int, hO1, hO2⟩

end AutomorphicForm
