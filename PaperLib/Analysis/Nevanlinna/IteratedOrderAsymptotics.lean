module

public import PaperLib.Analysis.Nevanlinna.IteratedOrder

import PaperLib.Analysis.MeromorphicDifference.CharacteristicShift
import Mathlib.Analysis.Complex.ValueDistribution.FirstMainTheorem

/-!
# Asymptotic Characterizations and Invariances of $(p, q)$-Order

This module develops the asymptotic `iteratedExp` threshold characterizations for the Nevanlinna
and maximum-modulus $(p, q)$-orders, lower orders, types, lower types, and pole convergence
exponents, establishes quotient-scaling and additive-shift `limsup`/`liminf` transfer lemmas for
`Real.iteratedPosLog`, and proves the classical Nevanlinna order bridge (`p = 1, q = 1`) together
with inversion, nonzero scalar multiplication, addition, multiplication, division, and argument
translation invariances for `pqOrder` and `pqLowerOrder`.

## Main declarations

* `ValueDistribution.pqOrder_lt_ofReal_iff`, `ValueDistribution.pqOrder_le_ofReal_iff`,
  `ValueDistribution.eventually_characteristic_le_iteratedExp_of_pqOrder_lt`,
  `ValueDistribution.eventually_characteristic_le_iteratedExp_rpow_of_pqOrder_lt`,
  `ValueDistribution.lt_pqLowerOrder_ofReal_iff`,
  `ValueDistribution.eventually_iteratedExp_le_characteristic_of_lt_pqLowerOrder`,
  `ValueDistribution.eventually_iteratedExp_rpow_le_characteristic_of_lt_pqLowerOrder`,
  `ValueDistribution.eventually_characteristic_le_iteratedExp_of_pqType_lt`,
  `ValueDistribution.eventually_iteratedExp_le_characteristic_of_lt_pqLowerType`,
  `ValueDistribution.pqPoleExponent_lt_ofReal_iff`,
  `ValueDistribution.eventually_logCounting_le_iteratedExp_of_pqPoleExponent_lt`,
  `ValueDistribution.eventually_logCounting_le_iteratedExp_rpow_of_pqPoleExponent_lt`,
  `ValueDistribution.entirePQOrder_lt_ofReal_iff`,
  `ValueDistribution.eventually_circleMaxNorm_le_iteratedExp_of_entirePQOrder_lt`,
  `ValueDistribution.eventually_circleMaxNorm_le_iteratedExp_rpow_of_entirePQOrder_lt`,
  `ValueDistribution.eventually_iteratedExp_le_circleMaxNorm_of_lt_entirePQLowerOrder`,
  `ValueDistribution.eventually_iteratedExp_rpow_le_circleMaxNorm_of_lt_entirePQLowerOrder`,
  `ValueDistribution.eventually_circleMaxNorm_le_iteratedExp_of_entirePQType_lt`,
  `ValueDistribution.eventually_iteratedExp_le_circleMaxNorm_of_lt_entirePQLowerType`:
  asymptotic upper and lower growth bounds from $(p, q)$-orders and types.
* `Real.limsup_iteratedPosLog_div_iteratedLog_le_of_add_const`,
  `Real.liminf_iteratedPosLog_div_iteratedLog_le_of_add_const`,
  `Real.limsup_iteratedPosLog_div_iteratedLog_const_mul_le`,
  `Real.liminf_iteratedPosLog_div_iteratedLog_const_mul_le`,
  `Real.le_liminf_iteratedPosLog_div_iteratedLog_const_mul`,
  `Real.limsup_iteratedPosLog_div_iteratedLog_const_mul_left_le`,
  `Real.liminf_iteratedPosLog_div_iteratedLog_const_mul_left_le`,
  `Real.limsup_iteratedPosLog_div_iteratedLog_rpow_const_mul_le`,
  `Real.liminf_iteratedPosLog_div_iteratedLog_rpow_const_mul_le`,
  `Real.limsup_iteratedPosLog_div_iteratedLog_rpow_const_mul_left_le`,
  `Real.liminf_iteratedPosLog_div_iteratedLog_rpow_const_mul_left_le`: asymptotic scaling and
  shift transfer inequalities for `iteratedPosLog` quotients.
* `ValueDistribution.pqOrder_one_one_eq_nevanlinnaOrder`,
  `ValueDistribution.pqOrder_neg`, `ValueDistribution.pqLowerOrder_neg`,
  `ValueDistribution.pqOrder_inv`, `ValueDistribution.pqLowerOrder_inv`,
  `ValueDistribution.pqOrder_const_mul`, `ValueDistribution.pqLowerOrder_const_mul`,
  `ValueDistribution.pqOrder_add_le`, `ValueDistribution.pqOrder_mul_le`,
  `ValueDistribution.pqOrder_div_le`, `ValueDistribution.pqOrder_shift`,
  `ValueDistribution.pqLowerOrder_shift`: classical order bridge, arithmetic bounds, and
  inversion, scaling, and translation invariances.
-/

public section

open Filter Set Topology
open scoped ENNReal NNReal

namespace Real

/-! ### Asymptotic Thresholds and Scaling Transfer for `iteratedPosLog` -/

private lemma limsup_ofReal_lt_iff {u : ℝ → ℝ} {a : ℝ} (ha : 0 < a) :
    limsup (fun r : ℝ ↦ ENNReal.ofReal (u r)) atTop < ENNReal.ofReal a ↔
      ∃ b < a, 0 < b ∧ ∀ᶠ r in atTop, u r ≤ b := by
  constructor
  · intro h
    have hL_lt : (limsup (fun r : ℝ ↦ ENNReal.ofReal (u r)) atTop).toReal < a :=
      ENNReal.toReal_lt_of_lt_ofReal h
    let b : ℝ := max (a / 2)
      (((limsup (fun r : ℝ ↦ ENNReal.ofReal (u r)) atTop).toReal + a) / 2)
    have hb_pos : 0 < b := lt_of_lt_of_le (half_pos ha) (le_max_left _ _)
    have hba : b < a := max_lt (half_lt_self ha) (by linarith)
    have hlt : limsup (fun r : ℝ ↦ ENNReal.ofReal (u r)) atTop < ENNReal.ofReal b :=
      (ENNReal.lt_ofReal_iff_toReal_lt
        (lt_of_lt_of_le h ENNReal.ofReal_lt_top.le).ne).mpr
        (lt_of_lt_of_le (by linarith) (le_max_right _ _))
    refine ⟨b, hba, hb_pos, ?_⟩
    filter_upwards [eventually_lt_of_limsup_lt hlt] with r hr
    by_contra! hgt
    exact hr.not_ge (ENNReal.ofReal_le_ofReal hgt.le)
  · rintro ⟨b, hba, _, hev⟩
    have hle : limsup (fun r : ℝ ↦ ENNReal.ofReal (u r)) atTop ≤ ENNReal.ofReal b :=
      sInf_le (eventually_map.mpr (hev.mono fun _ h ↦ ENNReal.ofReal_le_ofReal h))
    exact hle.trans_lt ((ENNReal.ofReal_lt_ofReal_iff ha).mpr hba)

private lemma limsup_ofReal_le_iff {u : ℝ → ℝ} {a : ℝ} (ha : 0 ≤ a) :
    limsup (fun r : ℝ ↦ ENNReal.ofReal (u r)) atTop ≤ ENNReal.ofReal a ↔
      ∀ b > a, ∀ᶠ r in atTop, u r ≤ b := by
  constructor
  · intro h b hba
    have hlt : limsup (fun r : ℝ ↦ ENNReal.ofReal (u r)) atTop < ENNReal.ofReal b :=
      h.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (ha.trans_lt hba)).mpr hba)
    filter_upwards [eventually_lt_of_limsup_lt hlt] with r hr
    by_contra! hgt
    exact hr.not_ge (ENNReal.ofReal_le_ofReal hgt.le)
  · intro h
    by_contra! hlt
    let L := limsup (fun r : ℝ ↦ ENNReal.ofReal (u r)) atTop
    let b : ℝ := if L = ⊤ then a + 1 else (a + L.toReal) / 2
    have hb_gt : a < b := by
      by_cases hL : L = ⊤
      · dsimp [b]; simp [hL]
      · have hL_pos : 0 < L.toReal :=
          ENNReal.toReal_pos (lt_of_le_of_lt bot_le hlt).ne' hL
        have ha_lt : a < L.toReal := by
          have hlt' : ENNReal.ofReal a < ENNReal.ofReal L.toReal := by
            rwa [ENNReal.ofReal_toReal hL]
          exact (ENNReal.ofReal_lt_ofReal_iff hL_pos).mp hlt'
        dsimp [b]; rw [ite_eq_right_iff.mpr (fun h' ↦ absurd h' hL)]; linarith
    have hb_lt_L : ENNReal.ofReal b < L := by
      by_cases hL : L = ⊤
      · dsimp [b]; simp [hL]
      · have hL_pos : 0 < L.toReal :=
          ENNReal.toReal_pos (lt_of_le_of_lt bot_le hlt).ne' hL
        have ha_lt : a < L.toReal := by
          have hlt' : ENNReal.ofReal a < ENNReal.ofReal L.toReal := by
            rwa [ENNReal.ofReal_toReal hL]
          exact (ENNReal.ofReal_lt_ofReal_iff hL_pos).mp hlt'
        have hb_lt : b < L.toReal := by
          dsimp [b]; rw [ite_eq_right_iff.mpr (fun h' ↦ absurd h' hL)]; linarith
        rw [← ENNReal.ofReal_toReal hL]
        exact (ENNReal.ofReal_lt_ofReal_iff hL_pos).mpr hb_lt
    have hle : L ≤ ENNReal.ofReal b :=
      sInf_le (eventually_map.mpr ((h b hb_gt).mono fun _ hr ↦ ENNReal.ofReal_le_ofReal hr))
    exact hle.not_gt hb_lt_L

private lemma lt_liminf_ofReal_iff {u : ℝ → ℝ} {a : ℝ} (ha : 0 ≤ a) :
    ENNReal.ofReal a < liminf (fun r : ℝ ↦ ENNReal.ofReal (u r)) atTop ↔
      ∃ b > a, ∀ᶠ r in atTop, b ≤ u r := by
  constructor
  · intro h
    rcases eq_or_ne (liminf (fun r : ℝ ↦ ENNReal.ofReal (u r)) atTop) ⊤ with htop | hne
    · refine ⟨a + 1, by linarith, ?_⟩
      have hlt : ENNReal.ofReal (a + 1) <
          liminf (fun r : ℝ ↦ ENNReal.ofReal (u r)) atTop := by
        rw [htop]; exact ENNReal.ofReal_lt_top
      filter_upwards [eventually_lt_of_lt_liminf hlt] with r hr
      by_contra! hlt'
      exact hr.not_ge (ENNReal.ofReal_le_ofReal hlt'.le)
    · have hL_pos : 0 < (liminf (fun r : ℝ ↦ ENNReal.ofReal (u r)) atTop).toReal :=
        ENNReal.toReal_pos (pos_of_gt h).ne' hne
      have ha_to : a < (liminf (fun r : ℝ ↦ ENNReal.ofReal (u r)) atTop).toReal := by
        rw [← ENNReal.ofReal_toReal hne] at h
        exact (ENNReal.ofReal_lt_ofReal_iff hL_pos).mp h
      let b : ℝ := (a + (liminf (fun r : ℝ ↦ ENNReal.ofReal (u r)) atTop).toReal) / 2
      have hb_gt : a < b := by dsimp [b]; linarith
      have hb_lt : ENNReal.ofReal b < liminf (fun r : ℝ ↦ ENNReal.ofReal (u r)) atTop := by
        rw [← ENNReal.ofReal_toReal hne]
        exact (ENNReal.ofReal_lt_ofReal_iff hL_pos).mpr (by dsimp [b]; linarith)
      refine ⟨b, hb_gt, ?_⟩
      filter_upwards [eventually_lt_of_lt_liminf hb_lt] with r hr
      by_contra! hlt'
      exact hr.not_ge (ENNReal.ofReal_le_ofReal hlt'.le)
  · rintro ⟨b, hba, hev⟩
    have hle : ENNReal.ofReal b ≤ liminf (fun r : ℝ ↦ ENNReal.ofReal (u r)) atTop :=
      le_sSup (eventually_map.mpr (hev.mono fun _ h ↦ ENNReal.ofReal_le_ofReal h))
    exact ((ENNReal.ofReal_lt_ofReal_iff (ha.trans_lt hba)).mpr hba).trans_le hle

private lemma limsup_ofReal_div_iteratedLog_lt_iff {g : ℝ → ℝ}
    (hg : ∀ᶠ r in atTop, 0 ≤ g r) {p q : ℕ} {a : ℝ} (ha : 0 < a) :
    limsup (fun r : ℝ ↦ ENNReal.ofReal (iteratedPosLog p (g r) / iteratedLog q r)) atTop <
        ENNReal.ofReal a ↔
      ∃ b < a, 0 < b ∧ ∀ᶠ r in atTop, g r ≤ iteratedExp p (b * iteratedLog q r) := by
  rw [limsup_ofReal_lt_iff ha]
  constructor
  · rintro ⟨b, hba, hb0, hev⟩
    refine ⟨b, hba, hb0, ?_⟩
    filter_upwards [hg, (tendsto_iteratedLog_atTop q).eventually_gt_atTop 0, hev] with r hr0 hqr hle
    rw [← iteratedPosLog_le_iff_le_iteratedExp p hr0 (mul_nonneg hb0.le hqr.le)]
    exact (div_le_iff₀ hqr).mp hle
  · rintro ⟨b, hba, hb0, hev⟩
    refine ⟨b, hba, hb0, ?_⟩
    filter_upwards [hg, (tendsto_iteratedLog_atTop q).eventually_gt_atTop 0, hev] with r hr0 hqr hle
    rw [div_le_iff₀ hqr, iteratedPosLog_le_iff_le_iteratedExp p hr0 (mul_nonneg hb0.le hqr.le)]
    exact hle

private lemma limsup_ofReal_div_iteratedLog_le_iff {g : ℝ → ℝ}
    (hg : ∀ᶠ r in atTop, 0 ≤ g r) {p q : ℕ} {a : ℝ} (ha : 0 ≤ a) :
    limsup (fun r : ℝ ↦ ENNReal.ofReal (iteratedPosLog p (g r) / iteratedLog q r)) atTop ≤
        ENNReal.ofReal a ↔
      ∀ b > a, ∀ᶠ r in atTop, g r ≤ iteratedExp p (b * iteratedLog q r) := by
  rw [limsup_ofReal_le_iff ha]
  constructor
  · intro h b hba
    filter_upwards [hg, (tendsto_iteratedLog_atTop q).eventually_gt_atTop 0, h b hba] with
      r hr0 hqr hle
    rw [← iteratedPosLog_le_iff_le_iteratedExp p hr0
      (mul_nonneg (ha.trans_lt hba).le hqr.le)]
    exact (div_le_iff₀ hqr).mp hle
  · intro h b hba
    filter_upwards [hg, (tendsto_iteratedLog_atTop q).eventually_gt_atTop 0, h b hba] with
      r hr0 hqr hle
    rw [div_le_iff₀ hqr,
      iteratedPosLog_le_iff_le_iteratedExp p hr0 (mul_nonneg (ha.trans_lt hba).le hqr.le)]
    exact hle

private lemma lt_liminf_ofReal_div_iteratedLog_iff {g : ℝ → ℝ}
    (hg : ∀ᶠ r in atTop, 0 ≤ g r) {p q : ℕ} {a : ℝ} (ha : 0 ≤ a) :
    ENNReal.ofReal a <
        liminf (fun r : ℝ ↦ ENNReal.ofReal (iteratedPosLog p (g r) / iteratedLog q r)) atTop ↔
      ∃ b > a, ∀ᶠ r in atTop, iteratedExp p (b * iteratedLog q r) ≤ g r := by
  rw [lt_liminf_ofReal_iff ha]
  constructor
  · rintro ⟨b, hba, hev⟩
    refine ⟨b, hba, ?_⟩
    have hb_pos : 0 < b := ha.trans_lt hba
    filter_upwards [hg, (tendsto_iteratedLog_atTop q).eventually_gt_atTop 0, hev] with r hr0 hqr hle
    by_contra! hlt
    have hlt' := (iteratedPosLog_lt_iff_lt_iteratedExp hr0
      (Or.inr (mul_pos hb_pos hqr))).mpr hlt
    linarith [(le_div_iff₀ hqr).mp hle]
  · rintro ⟨b, hba, hev⟩
    refine ⟨b, hba, ?_⟩
    have hb_pos : 0 < b := ha.trans_lt hba
    filter_upwards [hg, (tendsto_iteratedLog_atTop q).eventually_gt_atTop 0, hev] with r hr0 hqr hle
    rw [le_div_iff₀ hqr, ← not_lt]
    intro hlt
    have hlt' := (iteratedPosLog_lt_iff_lt_iteratedExp hr0 (Or.inr (mul_pos hb_pos hqr))).mp hlt
    exact hlt'.not_ge hle

private lemma eventually_le_iteratedExp_of_limsup_lt {g : ℝ → ℝ}
    (hg : ∀ᶠ r in atTop, 0 ≤ g r) {p q : ℕ} {σ : ℝ}
    (h : limsup (fun r : ℝ ↦ ENNReal.ofReal (iteratedPosLog p (g r) / iteratedLog q r)) atTop <
      ENNReal.ofReal σ) :
    ∀ᶠ r in atTop, g r ≤ iteratedExp p (σ * iteratedLog q r) := by
  have hσ : 0 < σ := by
    by_contra! hle
    rw [ENNReal.ofReal_of_nonpos hle] at h
    exact not_lt_bot h
  obtain ⟨σ', hσ', _, hev⟩ := (limsup_ofReal_div_iteratedLog_lt_iff hg hσ).mp h
  filter_upwards [(tendsto_iteratedLog_atTop q).eventually_gt_atTop 0, hev] with r _ hle
  exact hle.trans ((strictMono_iteratedExp p).monotone (mul_le_mul_of_nonneg_right hσ'.le (by
    linarith [‹0 < iteratedLog q r›])))

private lemma eventually_iteratedExp_le_of_lt_liminf {g : ℝ → ℝ}
    (hg : ∀ᶠ r in atTop, 0 ≤ g r) {p q : ℕ} {σ : ℝ} (hσ : 0 ≤ σ)
    (h : ENNReal.ofReal σ <
      liminf (fun r : ℝ ↦ ENNReal.ofReal (iteratedPosLog p (g r) / iteratedLog q r)) atTop) :
    ∀ᶠ r in atTop, iteratedExp p (σ * iteratedLog q r) ≤ g r := by
  obtain ⟨σ', hσ', hev⟩ := (lt_liminf_ofReal_div_iteratedLog_iff hg hσ).mp h
  filter_upwards [(tendsto_iteratedLog_atTop q).eventually_gt_atTop 0, hev] with r hqr hle
  exact ((strictMono_iteratedExp p).monotone (mul_le_mul_of_nonneg_right hσ'.le hqr.le)).trans hle

private lemma eventually_le_iteratedExp_rpow_of_limsup_lt {g : ℝ → ℝ}
    (hg : ∀ᶠ r in atTop, 0 ≤ g r) {p q : ℕ} {ρ τ : ℝ}
    (h : limsup (fun r : ℝ ↦ ENNReal.ofReal (iteratedPosLog p (g r) /
      (iteratedLog q r) ^ ρ)) atTop < ENNReal.ofReal τ) :
    ∀ᶠ r in atTop, g r ≤ iteratedExp p (τ * (iteratedLog q r) ^ ρ) := by
  have hτ : 0 < τ := by
    by_contra! hle
    rw [ENNReal.ofReal_of_nonpos hle] at h
    exact not_lt_bot h
  obtain ⟨τ', hτ', _, hev⟩ := (limsup_ofReal_lt_iff hτ).mp h
  filter_upwards [hg, (tendsto_iteratedLog_atTop q).eventually_gt_atTop 0, hev] with r hr0 hqr hle
  have hpow_pos : 0 < (iteratedLog q r) ^ ρ := Real.rpow_pos_of_pos hqr ρ
  rw [← iteratedPosLog_le_iff_le_iteratedExp p hr0 (mul_nonneg hτ.le hpow_pos.le)]
  exact ((div_le_iff₀ hpow_pos).mp hle).trans (mul_le_mul_of_nonneg_right hτ'.le hpow_pos.le)

private lemma eventually_iteratedExp_rpow_le_of_lt_liminf {g : ℝ → ℝ}
    (hg : ∀ᶠ r in atTop, 0 ≤ g r) {p q : ℕ} {ρ τ : ℝ} (hτ : 0 ≤ τ)
    (h : ENNReal.ofReal τ < liminf (fun r : ℝ ↦ ENNReal.ofReal (iteratedPosLog p (g r) /
      (iteratedLog q r) ^ ρ)) atTop) :
    ∀ᶠ r in atTop, iteratedExp p (τ * (iteratedLog q r) ^ ρ) ≤ g r := by
  obtain ⟨τ', hτ', hev⟩ := (lt_liminf_ofReal_iff hτ).mp h
  filter_upwards [hg, (tendsto_iteratedLog_atTop q).eventually_gt_atTop 0, hev] with r hr0 hqr hle
  have hpow_pos : 0 < (iteratedLog q r) ^ ρ := Real.rpow_pos_of_pos hqr ρ
  have hτ'_pos : 0 < τ' := hτ.trans_lt hτ'
  by_contra! hlt
  have h1 : iteratedPosLog p (g r) < τ' * (iteratedLog q r) ^ ρ := by
    rcases eq_or_lt_of_le hτ with rfl | hτ_pos
    · refine ((iteratedPosLog_lt_iff_lt_iteratedExp hr0 (Or.inr (mul_pos hτ'_pos hpow_pos))).mpr
        (hlt.trans_le ((strictMono_iteratedExp p).monotone ?_)))
      simpa using mul_nonneg hτ'_pos.le hpow_pos.le
    · have h2 :=
        (iteratedPosLog_lt_iff_lt_iteratedExp hr0 (Or.inr (mul_pos hτ_pos hpow_pos))).mpr hlt
      exact h2.trans_le (mul_le_mul_of_nonneg_right hτ'.le hpow_pos.le)
  linarith [(le_div_iff₀ hpow_pos).mp hle]

private lemma eventually_iteratedPosLog_add_const_le {u v : ℝ → ℝ}
    (hu : ∀ᶠ r in atTop, 0 ≤ u r) (hv : ∀ᶠ r in atTop, 0 ≤ v r)
    {C : ℝ} (hC : 0 ≤ C) (huv : ∀ᶠ r in atTop, u r ≤ v r + C) {p : ℕ} (hp : 1 ≤ p) :
    ∃ K ≥ 0, ∀ᶠ r in atTop, iteratedPosLog p (u r) ≤ K + iteratedPosLog p (v r) := by
  obtain ⟨K₁, hK₁_nn, hK₁⟩ := iteratedPosLog_add_le hp
  refine ⟨K₁ + iteratedPosLog p C, add_nonneg hK₁_nn (iteratedPosLog_nonneg hp C), ?_⟩
  filter_upwards [hu, hv, huv] with r hur hvr hle1
  have hle2 : iteratedPosLog p (u r) ≤ iteratedPosLog p (v r + C) :=
    iteratedPosLog_le_iteratedPosLog hur hle1
  have hle3 : iteratedPosLog p (v r + C) ≤
      K₁ + max (iteratedPosLog p (v r)) (iteratedPosLog p C) := hK₁ (v r) hvr C hC
  have hv_nn : 0 ≤ iteratedPosLog p (v r) := iteratedPosLog_nonneg hp (v r)
  have hC_nn : 0 ≤ iteratedPosLog p C := iteratedPosLog_nonneg hp C
  have hmax : max (iteratedPosLog p (v r)) (iteratedPosLog p C) ≤
      iteratedPosLog p C + iteratedPosLog p (v r) :=
    max_le (le_add_of_nonneg_of_le hC_nn le_rfl) (le_add_of_le_of_nonneg le_rfl hv_nn)
  linarith

/-- If `0 ≤ u r ≤ v r + C` eventually for `C ≥ 0` and `p ≥ 1`, then the `limsup` of
`iteratedPosLog p (u r) / iteratedLog q r` is at most that for `v`. -/
theorem limsup_iteratedPosLog_div_iteratedLog_le_of_add_const {u v : ℝ → ℝ}
    (hu : ∀ᶠ r in atTop, 0 ≤ u r) (hv : ∀ᶠ r in atTop, 0 ≤ v r)
    {C : ℝ} (hC : 0 ≤ C) (huv : ∀ᶠ r in atTop, u r ≤ v r + C) {p : ℕ} (hp : 1 ≤ p) (q : ℕ) :
    limsup (fun r : ℝ ↦ ENNReal.ofReal (iteratedPosLog p (u r) / iteratedLog q r)) atTop ≤
      limsup (fun r : ℝ ↦ ENNReal.ofReal (iteratedPosLog p (v r) / iteratedLog q r)) atTop := by
  obtain ⟨K, hK_nn, hK⟩ := eventually_iteratedPosLog_add_const_le hu hv hC huv hp
  have hK_tend : Tendsto (fun r : ℝ ↦ ENNReal.ofReal (K / iteratedLog q r)) atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    exact ENNReal.tendsto_ofReal (tendsto_const_nhds.div_atTop (tendsto_iteratedLog_atTop q))
  have hbound : (fun r : ℝ ↦ ENNReal.ofReal (iteratedPosLog p (u r) / iteratedLog q r)) ≤ᶠ[atTop]
      (fun r : ℝ ↦ ENNReal.ofReal (K / iteratedLog q r)) +
        (fun r : ℝ ↦ ENNReal.ofReal (iteratedPosLog p (v r) / iteratedLog q r)) := by
    filter_upwards [hv, (tendsto_iteratedLog_atTop q).eventually_gt_atTop 0, hK] with
      r _ hqr hKle
    have hv_nn : 0 ≤ iteratedPosLog p (v r) := iteratedPosLog_nonneg hp (v r)
    have hdiv : iteratedPosLog p (u r) / iteratedLog q r ≤
        K / iteratedLog q r + iteratedPosLog p (v r) / iteratedLog q r := by
      rw [← add_div]
      exact div_le_div_of_nonneg_right hKle hqr.le
    dsimp only [Pi.add_apply]
    rw [← ENNReal.ofReal_add (div_nonneg hK_nn hqr.le) (div_nonneg hv_nn hqr.le)]
    exact ENNReal.ofReal_le_ofReal hdiv
  calc limsup (fun r : ℝ ↦ ENNReal.ofReal (iteratedPosLog p (u r) / iteratedLog q r)) atTop
      ≤ limsup ((fun r : ℝ ↦ ENNReal.ofReal (K / iteratedLog q r)) +
          fun r : ℝ ↦ ENNReal.ofReal (iteratedPosLog p (v r) / iteratedLog q r)) atTop :=
        limsup_le_limsup hbound
    _ = limsup (fun r : ℝ ↦ ENNReal.ofReal (iteratedPosLog p (v r) / iteratedLog q r)) atTop :=
        ENNReal.limsup_add_of_left_tendsto_zero hK_tend _

/-- If `0 ≤ u r ≤ v r + C` eventually for `C ≥ 0` and `p ≥ 1`, then the `liminf` of
`iteratedPosLog p (u r) / iteratedLog q r` is at most that for `v`. -/
theorem liminf_iteratedPosLog_div_iteratedLog_le_of_add_const {u v : ℝ → ℝ}
    (hu : ∀ᶠ r in atTop, 0 ≤ u r) (hv : ∀ᶠ r in atTop, 0 ≤ v r)
    {C : ℝ} (hC : 0 ≤ C) (huv : ∀ᶠ r in atTop, u r ≤ v r + C) {p : ℕ} (hp : 1 ≤ p) (q : ℕ) :
    liminf (fun r : ℝ ↦ ENNReal.ofReal (iteratedPosLog p (u r) / iteratedLog q r)) atTop ≤
      liminf (fun r : ℝ ↦ ENNReal.ofReal (iteratedPosLog p (v r) / iteratedLog q r)) atTop := by
  obtain ⟨K, _, hK⟩ := eventually_iteratedPosLog_add_const_le hu hv hC huv hp
  refine le_of_forall_lt fun c hc ↦ ?_
  have hc_top : c ≠ ⊤ := (hc.trans_le le_top).ne
  have hc_eq : c = ENNReal.ofReal c.toReal := (ENNReal.ofReal_toReal hc_top).symm
  obtain ⟨b, hbc, hev⟩ := (lt_liminf_ofReal_iff (a := c.toReal) ENNReal.toReal_nonneg).mp
    (by rwa [← hc_eq])
  let ε : ℝ := (b - c.toReal) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  have hK_ev : ∀ᶠ r : ℝ in atTop, K / iteratedLog q r ≤ ε :=
    (tendsto_const_nhds.div_atTop (tendsto_iteratedLog_atTop q)).eventually
      (Iic_mem_nhds hε)
  have hlow : ∀ᶠ r : ℝ in atTop,
      ENNReal.ofReal (c.toReal + ε) ≤
        ENNReal.ofReal (iteratedPosLog p (v r) / iteratedLog q r) := by
    filter_upwards [hv, (tendsto_iteratedLog_atTop q).eventually_gt_atTop 0, hev, hK, hK_ev] with
      r _ hqr hbu hKle hKe
    have hdiv : iteratedPosLog p (u r) / iteratedLog q r ≤
        K / iteratedLog q r + iteratedPosLog p (v r) / iteratedLog q r := by
      rw [← add_div]; exact div_le_div_of_nonneg_right hKle hqr.le
    refine ENNReal.ofReal_le_ofReal ?_
    dsimp [ε] at *; linarith
  have hle_lim : ENNReal.ofReal (c.toReal + ε) ≤
      liminf (fun r : ℝ ↦ ENNReal.ofReal (iteratedPosLog p (v r) / iteratedLog q r)) atTop :=
    le_sSup (eventually_map.mpr hlow)
  have hc_lt : c < ENNReal.ofReal (c.toReal + ε) := by
    calc c = ENNReal.ofReal c.toReal := hc_eq
      _ < ENNReal.ofReal (c.toReal + ε) :=
          (ENNReal.ofReal_lt_ofReal_iff (add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg hε)).mpr
            (by linarith)
  exact hc_lt.trans_le hle_lim

private lemma limsup_comp_le_of_tendsto (u : ℝ → ℝ≥0∞) {f : ℝ → ℝ}
    (hf : Tendsto f atTop atTop) :
    limsup (fun r ↦ u (f r)) atTop ≤ limsup u atTop := by
  refine le_of_forall_gt fun c hc ↦ ?_
  obtain ⟨d, hd₁, hd₂⟩ := exists_between hc
  exact (Filter.limsup_le_of_le (by isBoundedDefault)
    ((hf.eventually (eventually_lt_of_limsup_lt hd₁)).mono fun _ h ↦ h.le)).trans_lt hd₂

private lemma le_liminf_comp_of_tendsto (u : ℝ → ℝ≥0∞) {f : ℝ → ℝ}
    (hf : Tendsto f atTop atTop) :
    liminf u atTop ≤ liminf (fun r ↦ u (f r)) atTop := by
  refine le_of_forall_lt fun c hc ↦ ?_
  obtain ⟨d, hd₁, hd₂⟩ := exists_between hc
  exact hd₁.trans_le (Filter.le_liminf_of_le (by isBoundedDefault)
    ((hf.eventually (eventually_lt_of_lt_liminf hd₂)).mono fun _ h ↦ h.le))

/-- Radial dilation `r ↦ a * r` (`a > 0`) preserves the `limsup` growth order for `q ≥ 1`. -/
theorem limsup_iteratedPosLog_div_iteratedLog_const_mul_le {g : ℝ → ℝ}
    (hg : ∀ᶠ r in atTop, 0 ≤ g r) {p q : ℕ} (hq : 1 ≤ q) {a : ℝ} (ha : 0 < a) :
    limsup (fun r : ℝ ↦ ENNReal.ofReal (iteratedPosLog p (g (a * r)) / iteratedLog q r)) atTop ≤
      limsup (fun r : ℝ ↦ ENNReal.ofReal (iteratedPosLog p (g r) / iteratedLog q r)) atTop := by
  have hmul : Tendsto (fun r : ℝ ↦ a * r) atTop atTop := tendsto_id.const_mul_atTop ha
  have hratio : Tendsto (fun r : ℝ ↦ ENNReal.ofReal (iteratedLog q (a * r) / iteratedLog q r))
      atTop (𝓝 1) := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.tendsto_ofReal (tendsto_iteratedLog_const_mul_div q hq ha)
  have hle_prod :
      limsup (fun r : ℝ ↦ ENNReal.ofReal (iteratedPosLog p (g (a * r)) / iteratedLog q r)) atTop ≤
        limsup (fun r : ℝ ↦
            ENNReal.ofReal (iteratedPosLog p (g (a * r)) / iteratedLog q (a * r)) *
              ENNReal.ofReal (iteratedLog q (a * r) / iteratedLog q r)) atTop := by
    refine limsup_le_limsup ?_
    filter_upwards [hmul.eventually hg, (tendsto_iteratedLog_atTop q).eventually_gt_atTop 0,
      hmul.eventually ((tendsto_iteratedLog_atTop q).eventually_gt_atTop 0)] with r hgr hqr hqar
    have hdiv : iteratedPosLog p (g (a * r)) / iteratedLog q r =
        (iteratedPosLog p (g (a * r)) / iteratedLog q (a * r)) *
          (iteratedLog q (a * r) / iteratedLog q r) := by
      field_simp [hqr.ne', hqar.ne']
    have hnn : 0 ≤ iteratedPosLog p (g (a * r)) := by
      cases p with
      | zero => simpa using hgr
      | succ m => exact iteratedPosLog_nonneg (by omega) _
    rw [hdiv, ENNReal.ofReal_mul (div_nonneg hnn hqar.le)]
  refine hle_prod.trans ?_
  by_cases htop :
      limsup (fun r : ℝ ↦ ENNReal.ofReal (iteratedPosLog p (g (a * r)) / iteratedLog q (a * r)))
        atTop = ⊤
  · have hcomp : limsup (fun r : ℝ ↦
        ENNReal.ofReal (iteratedPosLog p (g (a * r)) / iteratedLog q (a * r))) atTop ≤
        limsup (fun r : ℝ ↦ ENNReal.ofReal (iteratedPosLog p (g r) / iteratedLog q r)) atTop :=
      limsup_comp_le_of_tendsto
        (fun r ↦ ENNReal.ofReal (iteratedPosLog p (g r) / iteratedLog q r)) hmul
    rw [htop] at hcomp
    rw [top_le_iff.mp hcomp]
    exact le_top
  · have hmul_le : limsup (fun r : ℝ ↦
        ENNReal.ofReal (iteratedPosLog p (g (a * r)) / iteratedLog q (a * r)) *
          ENNReal.ofReal (iteratedLog q (a * r) / iteratedLog q r)) atTop ≤
        limsup (fun r : ℝ ↦ ENNReal.ofReal (iteratedPosLog p (g (a * r)) / iteratedLog q (a * r)))
          atTop *
          limsup (fun r : ℝ ↦ ENNReal.ofReal (iteratedLog q (a * r) / iteratedLog q r)) atTop :=
      ENNReal.limsup_mul_le' (Or.inr (by rw [hratio.limsup_eq]; exact ENNReal.one_ne_top))
        (Or.inl htop)
    rw [hratio.limsup_eq, mul_one] at hmul_le
    exact hmul_le.trans (limsup_comp_le_of_tendsto
      (fun r ↦ ENNReal.ofReal (iteratedPosLog p (g r) / iteratedLog q r)) hmul)

private lemma liminf_comp_const_mul_eq {u : ℝ → ℝ≥0∞} {a : ℝ} (ha : 0 < a) :
    liminf (fun r : ℝ ↦ u (a * r)) atTop = liminf u atTop := by
  have hmul : Tendsto (fun r : ℝ ↦ a * r) atTop atTop := tendsto_id.const_mul_atTop ha
  have hinv : Tendsto (fun r : ℝ ↦ a⁻¹ * r) atTop atTop :=
    tendsto_id.const_mul_atTop (inv_pos.mpr ha)
  have hle1 : liminf u atTop ≤ liminf (fun r : ℝ ↦ u (a * r)) atTop :=
    le_liminf_comp_of_tendsto u hmul
  have hle2 : liminf (fun r : ℝ ↦ u (a * r)) atTop ≤ liminf u atTop := by
    have hcomp := le_liminf_comp_of_tendsto (fun r ↦ u (a * r)) hinv
    have hcongr : (fun r ↦ u (a * (a⁻¹ * r))) = u := by
      ext r; congr 1; field_simp [ha.ne']
    rwa [hcongr] at hcomp
  exact le_antisymm hle2 hle1

/-- Radial dilation `r ↦ a * r` (`a > 0`) preserves the `liminf` lower bound for `q ≥ 1`. -/
theorem le_liminf_iteratedPosLog_div_iteratedLog_const_mul {g : ℝ → ℝ}
    (hg : ∀ᶠ r in atTop, 0 ≤ g r) {p q : ℕ} (hq : 1 ≤ q) {a : ℝ} (ha : 0 < a) :
    liminf (fun r : ℝ ↦ ENNReal.ofReal (iteratedPosLog p (g r) / iteratedLog q r)) atTop ≤
      liminf (fun r : ℝ ↦ ENNReal.ofReal (iteratedPosLog p (g (a * r)) / iteratedLog q r))
        atTop := by
  have hmul : Tendsto (fun r : ℝ ↦ a * r) atTop atTop := tendsto_id.const_mul_atTop ha
  have hratio : Tendsto (fun r : ℝ ↦ ENNReal.ofReal (iteratedLog q (a * r) / iteratedLog q r))
      atTop (𝓝 1) := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.tendsto_ofReal (tendsto_iteratedLog_const_mul_div q hq ha)
  have hcomp_le : liminf (fun r : ℝ ↦ ENNReal.ofReal (iteratedPosLog p (g r) / iteratedLog q r))
      atTop ≤
      liminf (fun r : ℝ ↦
        ENNReal.ofReal (iteratedPosLog p (g (a * r)) / iteratedLog q (a * r))) atTop :=
    le_liminf_comp_of_tendsto
      (fun r ↦ ENNReal.ofReal (iteratedPosLog p (g r) / iteratedLog q r)) hmul
  have hprod_le :
      liminf (fun r : ℝ ↦
          ENNReal.ofReal (iteratedPosLog p (g (a * r)) / iteratedLog q (a * r))) atTop *
        liminf (fun r : ℝ ↦ ENNReal.ofReal (iteratedLog q (a * r) / iteratedLog q r)) atTop ≤
      liminf (fun r : ℝ ↦
        ENNReal.ofReal (iteratedPosLog p (g (a * r)) / iteratedLog q (a * r)) *
          ENNReal.ofReal (iteratedLog q (a * r) / iteratedLog q r)) atTop :=
    ENNReal.le_liminf_mul
  rw [hratio.liminf_eq, mul_one] at hprod_le
  refine hcomp_le.trans (hprod_le.trans (liminf_le_liminf ?_))
  filter_upwards [hmul.eventually hg, (tendsto_iteratedLog_atTop q).eventually_gt_atTop 0,
    hmul.eventually ((tendsto_iteratedLog_atTop q).eventually_gt_atTop 0)] with r hgr hqr hqar
  have hdiv : iteratedPosLog p (g (a * r)) / iteratedLog q r =
      (iteratedPosLog p (g (a * r)) / iteratedLog q (a * r)) *
        (iteratedLog q (a * r) / iteratedLog q r) := by
    field_simp [hqr.ne', hqar.ne']
  have hnn : 0 ≤ iteratedPosLog p (g (a * r)) := by
    cases p with
    | zero => simpa using hgr
    | succ m => exact iteratedPosLog_nonneg (by omega) _
  rw [hdiv, ENNReal.ofReal_mul (div_nonneg hnn hqar.le)]

/-- Radial dilation `r ↦ a * r` (`a > 0`) preserves the `liminf` upper bound for `q ≥ 1`. -/
theorem liminf_iteratedPosLog_div_iteratedLog_const_mul_le {g : ℝ → ℝ}
    (hg : ∀ᶠ r in atTop, 0 ≤ g r) {p q : ℕ} (hq : 1 ≤ q) {a : ℝ} (ha : 0 < a) :
    liminf (fun r : ℝ ↦ ENNReal.ofReal (iteratedPosLog p (g (a * r)) / iteratedLog q r))
      atTop ≤
      liminf (fun r : ℝ ↦ ENNReal.ofReal (iteratedPosLog p (g r) / iteratedLog q r)) atTop := by
  have hmul : Tendsto (fun r : ℝ ↦ a * r) atTop atTop := tendsto_id.const_mul_atTop ha
  have hinv_ratio : Tendsto (fun r : ℝ ↦ ENNReal.ofReal (iteratedLog q r / iteratedLog q (a * r)))
      atTop (𝓝 1) := by
    rw [← ENNReal.ofReal_one]
    have h1 := (tendsto_iteratedLog_const_mul_div q hq ha).inv₀ one_ne_zero
    exact ENNReal.tendsto_ofReal (by simpa [inv_div, inv_one] using h1)
  have hprod_le :
      liminf (fun r : ℝ ↦ ENNReal.ofReal (iteratedPosLog p (g (a * r)) / iteratedLog q r))
          atTop *
        liminf (fun r : ℝ ↦ ENNReal.ofReal (iteratedLog q r / iteratedLog q (a * r))) atTop ≤
      liminf (fun r : ℝ ↦
        ENNReal.ofReal (iteratedPosLog p (g (a * r)) / iteratedLog q r) *
          ENNReal.ofReal (iteratedLog q r / iteratedLog q (a * r))) atTop :=
    ENNReal.le_liminf_mul
  rw [hinv_ratio.liminf_eq, mul_one] at hprod_le
  have hcongr_le :
      liminf (fun r : ℝ ↦
        ENNReal.ofReal (iteratedPosLog p (g (a * r)) / iteratedLog q r) *
          ENNReal.ofReal (iteratedLog q r / iteratedLog q (a * r))) atTop ≤
      liminf (fun r : ℝ ↦
        ENNReal.ofReal (iteratedPosLog p (g (a * r)) / iteratedLog q (a * r))) atTop := by
    refine liminf_le_liminf ?_
    filter_upwards [hmul.eventually hg, (tendsto_iteratedLog_atTop q).eventually_gt_atTop 0,
      hmul.eventually ((tendsto_iteratedLog_atTop q).eventually_gt_atTop 0)] with r hgr hqr hqar
    have hnn : 0 ≤ iteratedPosLog p (g (a * r)) := by
      cases p with
      | zero => simpa using hgr
      | succ m => exact iteratedPosLog_nonneg (by omega) _
    rw [← ENNReal.ofReal_mul (div_nonneg hnn hqr.le)]
    have hdiv : (iteratedPosLog p (g (a * r)) / iteratedLog q r) *
        (iteratedLog q r / iteratedLog q (a * r)) =
        iteratedPosLog p (g (a * r)) / iteratedLog q (a * r) := by
      field_simp [hqr.ne', hqar.ne']
    rw [hdiv]
  refine hprod_le.trans (hcongr_le.trans ?_)
  exact (liminf_comp_const_mul_eq (u := fun r ↦
    ENNReal.ofReal (iteratedPosLog p (g r) / iteratedLog q r)) ha).le

/-- Left scaling by `C ≥ 1` inside `iteratedPosLog p` (`p ≥ 1`) preserves the `limsup` growth
order. -/
theorem limsup_iteratedPosLog_div_iteratedLog_const_mul_left_le {g : ℝ → ℝ}
    (hg : ∀ᶠ r in atTop, 0 ≤ g r) {p : ℕ} (hp : 1 ≤ p) (q : ℕ) {C : ℝ} (hC : 1 ≤ C) :
    limsup (fun r : ℝ ↦ ENNReal.ofReal (iteratedPosLog p (C * g r) / iteratedLog q r)) atTop ≤
      limsup (fun r : ℝ ↦ ENNReal.ofReal (iteratedPosLog p (g r) / iteratedLog q r)) atTop := by
  obtain ⟨K, hK_nn, hK⟩ := iteratedPosLog_const_mul_le hp hC
  have hK_tend : Tendsto (fun r : ℝ ↦ ENNReal.ofReal (K / iteratedLog q r)) atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    exact ENNReal.tendsto_ofReal (tendsto_const_nhds.div_atTop (tendsto_iteratedLog_atTop q))
  have hbound :
      (fun r : ℝ ↦ ENNReal.ofReal (iteratedPosLog p (C * g r) / iteratedLog q r)) ≤ᶠ[atTop]
      (fun r : ℝ ↦ ENNReal.ofReal (K / iteratedLog q r)) +
        (fun r : ℝ ↦ ENNReal.ofReal (iteratedPosLog p (g r) / iteratedLog q r)) := by
    filter_upwards [hg, (tendsto_iteratedLog_atTop q).eventually_gt_atTop 0] with r hgr hqr
    have hdiv : iteratedPosLog p (C * g r) / iteratedLog q r ≤
        K / iteratedLog q r + iteratedPosLog p (g r) / iteratedLog q r := by
      rw [← add_div]
      exact div_le_div_of_nonneg_right (hK (g r) hgr) hqr.le
    dsimp only [Pi.add_apply]
    rw [← ENNReal.ofReal_add (div_nonneg hK_nn hqr.le)
      (div_nonneg (iteratedPosLog_nonneg hp (g r)) hqr.le)]
    exact ENNReal.ofReal_le_ofReal hdiv
  calc limsup (fun r : ℝ ↦ ENNReal.ofReal (iteratedPosLog p (C * g r) / iteratedLog q r)) atTop
      ≤ limsup ((fun r : ℝ ↦ ENNReal.ofReal (K / iteratedLog q r)) +
          fun r : ℝ ↦ ENNReal.ofReal (iteratedPosLog p (g r) / iteratedLog q r)) atTop :=
        limsup_le_limsup hbound
    _ = limsup (fun r : ℝ ↦ ENNReal.ofReal (iteratedPosLog p (g r) / iteratedLog q r)) atTop :=
        ENNReal.limsup_add_of_left_tendsto_zero hK_tend _

/-- Left scaling by `C ≥ 1` inside `iteratedPosLog p` (`p ≥ 1`) preserves the `liminf` growth
order. -/
theorem liminf_iteratedPosLog_div_iteratedLog_const_mul_left_le {g : ℝ → ℝ}
    (hg : ∀ᶠ r in atTop, 0 ≤ g r) {p : ℕ} (hp : 1 ≤ p) (q : ℕ) {C : ℝ} (hC : 1 ≤ C) :
    liminf (fun r : ℝ ↦ ENNReal.ofReal (iteratedPosLog p (C * g r) / iteratedLog q r)) atTop ≤
      liminf (fun r : ℝ ↦ ENNReal.ofReal (iteratedPosLog p (g r) / iteratedLog q r)) atTop := by
  obtain ⟨K, hK_nn, hK⟩ := iteratedPosLog_const_mul_le hp hC
  have hK_tend : Tendsto (fun r : ℝ ↦ ENNReal.ofReal (K / iteratedLog q r)) atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    exact ENNReal.tendsto_ofReal (tendsto_const_nhds.div_atTop (tendsto_iteratedLog_atTop q))
  have hbound :
      (fun r : ℝ ↦ ENNReal.ofReal (iteratedPosLog p (C * g r) / iteratedLog q r)) ≤ᶠ[atTop]
      (fun r : ℝ ↦ ENNReal.ofReal (iteratedPosLog p (g r) / iteratedLog q r)) +
        (fun r : ℝ ↦ ENNReal.ofReal (K / iteratedLog q r)) := by
    filter_upwards [hg, (tendsto_iteratedLog_atTop q).eventually_gt_atTop 0] with r hgr hqr
    have hdiv : iteratedPosLog p (C * g r) / iteratedLog q r ≤
        iteratedPosLog p (g r) / iteratedLog q r + K / iteratedLog q r := by
      rw [← add_div, add_comm _ K]
      exact div_le_div_of_nonneg_right (hK (g r) hgr) hqr.le
    dsimp only [Pi.add_apply]
    rw [← ENNReal.ofReal_add (div_nonneg (iteratedPosLog_nonneg hp (g r)) hqr.le)
      (div_nonneg hK_nn hqr.le)]
    exact ENNReal.ofReal_le_ofReal hdiv
  calc liminf (fun r : ℝ ↦ ENNReal.ofReal (iteratedPosLog p (C * g r) / iteratedLog q r)) atTop
      ≤ liminf ((fun r : ℝ ↦ ENNReal.ofReal (iteratedPosLog p (g r) / iteratedLog q r)) +
          fun r : ℝ ↦ ENNReal.ofReal (K / iteratedLog q r)) atTop :=
        liminf_le_liminf hbound
    _ = liminf (fun r : ℝ ↦ ENNReal.ofReal (iteratedPosLog p (g r) / iteratedLog q r)) atTop :=
        ENNReal.liminf_add_of_right_tendsto_zero hK_tend _

/-- Radial dilation `r ↦ (1 + δ) * r` (`δ > 0`) scales the `limsup` type quotient by at most
`(1 + δ) ^ ρ`. -/
theorem limsup_iteratedPosLog_div_iteratedLog_rpow_const_mul_le {g : ℝ → ℝ}
    (hg : ∀ᶠ r in atTop, 0 ≤ g r) {p q : ℕ} (hp : 1 ≤ p)
    {ρ : ℝ} (hρ : 0 < ρ) {δ : ℝ} (hδ : 0 < δ) :
    limsup (fun r : ℝ ↦ ENNReal.ofReal (iteratedPosLog p (g ((1 + δ) * r)) /
      (iteratedLog (q - 1) r) ^ ρ)) atTop ≤
      ENNReal.ofReal ((1 + δ) ^ ρ) *
        limsup (fun r : ℝ ↦ ENNReal.ofReal (iteratedPosLog p (g r) /
          (iteratedLog (q - 1) r) ^ ρ)) atTop := by
  have ha : 0 < 1 + δ := by linarith
  have hmul : Tendsto (fun r : ℝ ↦ (1 + δ) * r) atTop atTop := tendsto_id.const_mul_atTop ha
  have hratio_lim :
      Tendsto (fun r : ℝ ↦ (iteratedLog (q - 1) ((1 + δ) * r) / iteratedLog (q - 1) r) ^ ρ)
        atTop (𝓝 ((if q ≤ 1 then 1 + δ else 1) ^ ρ)) := by
    by_cases hq1 : q ≤ 1
    · have hq0 : q - 1 = 0 := Nat.sub_eq_zero_of_le hq1
      have hconst :
          (fun r : ℝ ↦ (iteratedLog (q - 1) ((1 + δ) * r) / iteratedLog (q - 1) r) ^ ρ) =ᶠ[atTop]
            fun _ : ℝ ↦ (1 + δ) ^ ρ := by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
        rw [hq0, iteratedLog_zero, iteratedLog_zero, mul_div_cancel_right₀ _ hr.ne']
      simpa [hq1] using tendsto_const_nhds.congr' hconst.symm
    · have hq2 : 1 ≤ q - 1 := by omega
      have ht := (tendsto_iteratedLog_const_mul_div (q - 1) hq2 ha).rpow
        (tendsto_const_nhds (x := ρ)) (Or.inl one_ne_zero)
      simpa [hq1, Real.one_rpow] using ht
  have hratio_bdd :
      Tendsto (fun r : ℝ ↦ ENNReal.ofReal
          ((iteratedLog (q - 1) ((1 + δ) * r) / iteratedLog (q - 1) r) ^ ρ))
        atTop (𝓝 (ENNReal.ofReal ((if q ≤ 1 then 1 + δ else 1) ^ ρ))) :=
    ENNReal.tendsto_ofReal hratio_lim
  have hlim_le :
      ENNReal.ofReal ((if q ≤ 1 then 1 + δ else 1) ^ ρ) ≤ ENNReal.ofReal ((1 + δ) ^ ρ) := by
    by_cases hq1 : q ≤ 1
    · simp [hq1]
    · simp only [hq1, ↓reduceIte, Real.one_rpow]
      exact ENNReal.ofReal_le_ofReal (Real.one_le_rpow (by linarith) hρ.le)
  have hle_prod :
      limsup (fun r : ℝ ↦ ENNReal.ofReal (iteratedPosLog p (g ((1 + δ) * r)) /
        (iteratedLog (q - 1) r) ^ ρ)) atTop ≤
      limsup (fun r : ℝ ↦
        ENNReal.ofReal (iteratedPosLog p (g ((1 + δ) * r)) /
          (iteratedLog (q - 1) ((1 + δ) * r)) ^ ρ) *
        ENNReal.ofReal
          ((iteratedLog (q - 1) ((1 + δ) * r) / iteratedLog (q - 1) r) ^ ρ)) atTop := by
    refine limsup_le_limsup ?_
    filter_upwards [hmul.eventually hg,
      (tendsto_iteratedLog_atTop (q - 1)).eventually_gt_atTop 0,
      hmul.eventually ((tendsto_iteratedLog_atTop (q - 1)).eventually_gt_atTop 0)] with
      r _ hqr hqar
    have hpow1 : 0 < (iteratedLog (q - 1) r) ^ ρ := Real.rpow_pos_of_pos hqr ρ
    have hpow2 : 0 < (iteratedLog (q - 1) ((1 + δ) * r)) ^ ρ := Real.rpow_pos_of_pos hqar ρ
    have hpow_div :
        (iteratedLog (q - 1) ((1 + δ) * r) / iteratedLog (q - 1) r) ^ ρ =
          (iteratedLog (q - 1) ((1 + δ) * r)) ^ ρ / (iteratedLog (q - 1) r) ^ ρ :=
      Real.div_rpow hqar.le hqr.le ρ
    have hdiv :
        iteratedPosLog p (g ((1 + δ) * r)) / (iteratedLog (q - 1) r) ^ ρ =
          (iteratedPosLog p (g ((1 + δ) * r)) / (iteratedLog (q - 1) ((1 + δ) * r)) ^ ρ) *
            ((iteratedLog (q - 1) ((1 + δ) * r) / iteratedLog (q - 1) r) ^ ρ) := by
      rw [hpow_div]
      field_simp [hpow1.ne', hpow2.ne']
    rw [hdiv, ENNReal.ofReal_mul (div_nonneg (iteratedPosLog_nonneg hp _) hpow2.le)]
  refine hle_prod.trans ?_
  by_cases htop :
      limsup (fun r : ℝ ↦ ENNReal.ofReal (iteratedPosLog p (g ((1 + δ) * r)) /
        (iteratedLog (q - 1) ((1 + δ) * r)) ^ ρ)) atTop = ⊤
  · have hcomp : limsup (fun r : ℝ ↦ ENNReal.ofReal (iteratedPosLog p (g ((1 + δ) * r)) /
        (iteratedLog (q - 1) ((1 + δ) * r)) ^ ρ)) atTop ≤
      limsup (fun r : ℝ ↦ ENNReal.ofReal (iteratedPosLog p (g r) /
        (iteratedLog (q - 1) r) ^ ρ)) atTop :=
      limsup_comp_le_of_tendsto
        (fun r ↦ ENNReal.ofReal (iteratedPosLog p (g r) / (iteratedLog (q - 1) r) ^ ρ))
        hmul
    rw [htop] at hcomp
    rw [top_le_iff.mp hcomp]
    have hpos : ENNReal.ofReal ((1 + δ) ^ ρ) ≠ 0 := by
      rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]
      exact Real.rpow_pos_of_pos ha ρ
    rw [ENNReal.mul_top hpos]
    exact le_top
  · have hmul_le := ENNReal.limsup_mul_le'
      (u := fun r : ℝ ↦ ENNReal.ofReal (iteratedPosLog p (g ((1 + δ) * r)) /
        (iteratedLog (q - 1) ((1 + δ) * r)) ^ ρ))
      (v := fun r : ℝ ↦ ENNReal.ofReal
        ((iteratedLog (q - 1) ((1 + δ) * r) / iteratedLog (q - 1) r) ^ ρ))
      (Or.inr (by rw [hratio_bdd.limsup_eq]; exact ENNReal.ofReal_ne_top)) (Or.inl htop)
    rw [hratio_bdd.limsup_eq] at hmul_le
    calc limsup (fun r : ℝ ↦
            ENNReal.ofReal (iteratedPosLog p (g ((1 + δ) * r)) /
              (iteratedLog (q - 1) ((1 + δ) * r)) ^ ρ) *
            ENNReal.ofReal
              ((iteratedLog (q - 1) ((1 + δ) * r) / iteratedLog (q - 1) r) ^ ρ)) atTop
        ≤ limsup (fun r : ℝ ↦ ENNReal.ofReal (iteratedPosLog p (g ((1 + δ) * r)) /
              (iteratedLog (q - 1) ((1 + δ) * r)) ^ ρ)) atTop *
            ENNReal.ofReal ((if q ≤ 1 then 1 + δ else 1) ^ ρ) := hmul_le
      _ ≤ limsup (fun r : ℝ ↦ ENNReal.ofReal (iteratedPosLog p (g r) /
              (iteratedLog (q - 1) r) ^ ρ)) atTop *
            ENNReal.ofReal ((1 + δ) ^ ρ) := by
          gcongr
          exact limsup_comp_le_of_tendsto
            (fun r ↦ ENNReal.ofReal (iteratedPosLog p (g r) / (iteratedLog (q - 1) r) ^ ρ))
            hmul
      _ = ENNReal.ofReal ((1 + δ) ^ ρ) *
            limsup (fun r : ℝ ↦ ENNReal.ofReal (iteratedPosLog p (g r) /
              (iteratedLog (q - 1) r) ^ ρ)) atTop := mul_comm _ _

/-- Left scaling by `C ≥ 1` inside `iteratedPosLog p` (`p ≥ 1`) preserves the `limsup` type
quotient. -/
theorem limsup_iteratedPosLog_div_iteratedLog_rpow_const_mul_left_le {g : ℝ → ℝ}
    (hg : ∀ᶠ r in atTop, 0 ≤ g r) {p q : ℕ} (hp : 1 ≤ p)
    {ρ : ℝ} (hρ : 0 < ρ) {C : ℝ} (hC : 1 ≤ C) :
    limsup (fun r : ℝ ↦ ENNReal.ofReal (iteratedPosLog p (C * g r) /
      (iteratedLog (q - 1) r) ^ ρ)) atTop ≤
      limsup (fun r : ℝ ↦ ENNReal.ofReal (iteratedPosLog p (g r) /
        (iteratedLog (q - 1) r) ^ ρ)) atTop := by
  obtain ⟨K, hK_nn, hK⟩ := iteratedPosLog_const_mul_le hp hC
  have hden_tend : Tendsto (fun r : ℝ ↦ (iteratedLog (q - 1) r) ^ ρ) atTop atTop :=
    (tendsto_rpow_atTop hρ).comp (tendsto_iteratedLog_atTop (q - 1))
  have hK_tend :
      Tendsto (fun r : ℝ ↦ ENNReal.ofReal (K / (iteratedLog (q - 1) r) ^ ρ)) atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    exact ENNReal.tendsto_ofReal (tendsto_const_nhds.div_atTop hden_tend)
  have hbound : (fun r : ℝ ↦ ENNReal.ofReal (iteratedPosLog p (C * g r) /
        (iteratedLog (q - 1) r) ^ ρ)) ≤ᶠ[atTop]
      (fun r : ℝ ↦ ENNReal.ofReal (K / (iteratedLog (q - 1) r) ^ ρ)) +
        (fun r : ℝ ↦ ENNReal.ofReal (iteratedPosLog p (g r) /
          (iteratedLog (q - 1) r) ^ ρ)) := by
    filter_upwards [hg, (tendsto_iteratedLog_atTop (q - 1)).eventually_gt_atTop 0] with r hgr hqr
    have hpow : 0 < (iteratedLog (q - 1) r) ^ ρ := Real.rpow_pos_of_pos hqr ρ
    have hdiv : iteratedPosLog p (C * g r) / (iteratedLog (q - 1) r) ^ ρ ≤
        K / (iteratedLog (q - 1) r) ^ ρ +
          iteratedPosLog p (g r) / (iteratedLog (q - 1) r) ^ ρ := by
      rw [← add_div]
      exact div_le_div_of_nonneg_right (hK (g r) hgr) hpow.le
    dsimp only [Pi.add_apply]
    rw [← ENNReal.ofReal_add (div_nonneg hK_nn hpow.le)
      (div_nonneg (iteratedPosLog_nonneg hp (g r)) hpow.le)]
    exact ENNReal.ofReal_le_ofReal hdiv
  calc limsup (fun r : ℝ ↦ ENNReal.ofReal (iteratedPosLog p (C * g r) /
          (iteratedLog (q - 1) r) ^ ρ)) atTop
      ≤ limsup ((fun r : ℝ ↦ ENNReal.ofReal (K / (iteratedLog (q - 1) r) ^ ρ)) +
          fun r : ℝ ↦ ENNReal.ofReal (iteratedPosLog p (g r) /
            (iteratedLog (q - 1) r) ^ ρ)) atTop := limsup_le_limsup hbound
    _ = limsup (fun r : ℝ ↦ ENNReal.ofReal (iteratedPosLog p (g r) /
          (iteratedLog (q - 1) r) ^ ρ)) atTop := ENNReal.limsup_add_of_left_tendsto_zero hK_tend _

/-- Left scaling by `C ≥ 1` inside `iteratedPosLog p` (`p ≥ 1`) preserves the `liminf` type
quotient. -/
theorem liminf_iteratedPosLog_div_iteratedLog_rpow_const_mul_left_le {g : ℝ → ℝ}
    (hg : ∀ᶠ r in atTop, 0 ≤ g r) {p q : ℕ} (hp : 1 ≤ p)
    {ρ : ℝ} (hρ : 0 < ρ) {C : ℝ} (hC : 1 ≤ C) :
    liminf (fun r : ℝ ↦ ENNReal.ofReal (iteratedPosLog p (C * g r) /
      (iteratedLog (q - 1) r) ^ ρ)) atTop ≤
      liminf (fun r : ℝ ↦ ENNReal.ofReal (iteratedPosLog p (g r) /
        (iteratedLog (q - 1) r) ^ ρ)) atTop := by
  obtain ⟨K, hK_nn, hK⟩ := iteratedPosLog_const_mul_le hp hC
  have hden_tend : Tendsto (fun r : ℝ ↦ (iteratedLog (q - 1) r) ^ ρ) atTop atTop :=
    (tendsto_rpow_atTop hρ).comp (tendsto_iteratedLog_atTop (q - 1))
  have hK_tend :
      Tendsto (fun r : ℝ ↦ ENNReal.ofReal (K / (iteratedLog (q - 1) r) ^ ρ)) atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    exact ENNReal.tendsto_ofReal (tendsto_const_nhds.div_atTop hden_tend)
  have hbound : (fun r : ℝ ↦ ENNReal.ofReal (iteratedPosLog p (C * g r) /
        (iteratedLog (q - 1) r) ^ ρ)) ≤ᶠ[atTop]
      (fun r : ℝ ↦ ENNReal.ofReal (iteratedPosLog p (g r) /
        (iteratedLog (q - 1) r) ^ ρ)) +
        (fun r : ℝ ↦ ENNReal.ofReal (K / (iteratedLog (q - 1) r) ^ ρ)) := by
    filter_upwards [hg, (tendsto_iteratedLog_atTop (q - 1)).eventually_gt_atTop 0] with r hgr hqr
    have hpow : 0 < (iteratedLog (q - 1) r) ^ ρ := Real.rpow_pos_of_pos hqr ρ
    have hdiv : iteratedPosLog p (C * g r) / (iteratedLog (q - 1) r) ^ ρ ≤
        iteratedPosLog p (g r) / (iteratedLog (q - 1) r) ^ ρ +
          K / (iteratedLog (q - 1) r) ^ ρ := by
      rw [← add_div, add_comm _ K]
      exact div_le_div_of_nonneg_right (hK (g r) hgr) hpow.le
    dsimp only [Pi.add_apply]
    rw [← ENNReal.ofReal_add (div_nonneg (iteratedPosLog_nonneg hp (g r)) hpow.le)
      (div_nonneg hK_nn hpow.le)]
    exact ENNReal.ofReal_le_ofReal hdiv
  calc liminf (fun r : ℝ ↦ ENNReal.ofReal (iteratedPosLog p (C * g r) /
          (iteratedLog (q - 1) r) ^ ρ)) atTop
      ≤ liminf ((fun r : ℝ ↦ ENNReal.ofReal (iteratedPosLog p (g r) /
          (iteratedLog (q - 1) r) ^ ρ)) +
          fun r : ℝ ↦ ENNReal.ofReal (K / (iteratedLog (q - 1) r) ^ ρ)) atTop :=
        liminf_le_liminf hbound
    _ = liminf (fun r : ℝ ↦ ENNReal.ofReal (iteratedPosLog p (g r) /
          (iteratedLog (q - 1) r) ^ ρ)) atTop := ENNReal.liminf_add_of_right_tendsto_zero hK_tend _

private lemma le_mul_of_mul_le_of_pos_ne_top {a b c : ℝ≥0∞} (h : a * c ≤ b)
    (hc0 : c ≠ 0) (hctop : c ≠ ⊤) : a ≤ c⁻¹ * b := by
  calc a = (a * c) * c⁻¹ := by rw [mul_assoc, ENNReal.mul_inv_cancel hc0 hctop, mul_one]
    _ ≤ b * c⁻¹ := by gcongr
    _ = c⁻¹ * b := mul_comm _ _

/-- Radial dilation `r ↦ (1 + δ) * r` (`δ > 0`) scales the `liminf` type quotient by at most
`(1 + δ) ^ ρ`. -/
theorem liminf_iteratedPosLog_div_iteratedLog_rpow_const_mul_le {g : ℝ → ℝ}
    (hg : ∀ᶠ r in atTop, 0 ≤ g r) {p q : ℕ} (hp : 1 ≤ p)
    {ρ : ℝ} (hρ : 0 < ρ) {δ : ℝ} (hδ : 0 < δ) :
    liminf (fun r : ℝ ↦ ENNReal.ofReal (iteratedPosLog p (g ((1 + δ) * r)) /
      (iteratedLog (q - 1) r) ^ ρ)) atTop ≤
      ENNReal.ofReal ((1 + δ) ^ ρ) *
        liminf (fun r : ℝ ↦ ENNReal.ofReal (iteratedPosLog p (g r) /
          (iteratedLog (q - 1) r) ^ ρ)) atTop := by
  have ha : 0 < 1 + δ := by linarith
  have hmul : Tendsto (fun r : ℝ ↦ (1 + δ) * r) atTop atTop := tendsto_id.const_mul_atTop ha
  have hinv_lim :
      Tendsto (fun r : ℝ ↦ (iteratedLog (q - 1) r / iteratedLog (q - 1) ((1 + δ) * r)) ^ ρ)
        atTop (𝓝 ((if q ≤ 1 then (1 + δ)⁻¹ else 1) ^ ρ)) := by
    by_cases hq1 : q ≤ 1
    · have hq0 : q - 1 = 0 := Nat.sub_eq_zero_of_le hq1
      have hconst :
          (fun r : ℝ ↦ (iteratedLog (q - 1) r / iteratedLog (q - 1) ((1 + δ) * r)) ^ ρ) =ᶠ[atTop]
            fun _ : ℝ ↦ (1 + δ)⁻¹ ^ ρ := by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
        have hdiv : r / ((1 + δ) * r) = (1 + δ)⁻¹ := by field_simp [hr.ne', ha.ne']
        rw [hq0, iteratedLog_zero, iteratedLog_zero, hdiv]
      simpa [hq1] using tendsto_const_nhds.congr' hconst.symm
    · have hq2 : 1 ≤ q - 1 := by omega
      have hdiv1 : Tendsto (fun r : ℝ ↦ iteratedLog (q - 1) r / iteratedLog (q - 1) ((1 + δ) * r))
          atTop (𝓝 1) := by
        have h1 := (tendsto_iteratedLog_const_mul_div (q - 1) hq2 ha).inv₀ one_ne_zero
        simpa [inv_div, inv_one] using h1
      have ht := hdiv1.rpow (tendsto_const_nhds (x := ρ)) (Or.inl one_ne_zero)
      simpa [hq1, Real.one_rpow] using ht
  have hinv_bdd :
      Tendsto (fun r : ℝ ↦ ENNReal.ofReal
          ((iteratedLog (q - 1) r / iteratedLog (q - 1) ((1 + δ) * r)) ^ ρ))
        atTop (𝓝 (ENNReal.ofReal ((if q ≤ 1 then (1 + δ)⁻¹ else 1) ^ ρ))) :=
    ENNReal.tendsto_ofReal hinv_lim
  have hprod_le :
      liminf (fun r : ℝ ↦ ENNReal.ofReal (iteratedPosLog p (g ((1 + δ) * r)) /
        (iteratedLog (q - 1) r) ^ ρ)) atTop *
      liminf (fun r : ℝ ↦ ENNReal.ofReal
        ((iteratedLog (q - 1) r / iteratedLog (q - 1) ((1 + δ) * r)) ^ ρ)) atTop ≤
      liminf (fun r : ℝ ↦
        ENNReal.ofReal (iteratedPosLog p (g ((1 + δ) * r)) / (iteratedLog (q - 1) r) ^ ρ) *
        ENNReal.ofReal
          ((iteratedLog (q - 1) r / iteratedLog (q - 1) ((1 + δ) * r)) ^ ρ)) atTop :=
    ENNReal.le_liminf_mul
  rw [hinv_bdd.liminf_eq] at hprod_le
  have hcongr_le :
      liminf (fun r : ℝ ↦
        ENNReal.ofReal (iteratedPosLog p (g ((1 + δ) * r)) / (iteratedLog (q - 1) r) ^ ρ) *
        ENNReal.ofReal
          ((iteratedLog (q - 1) r / iteratedLog (q - 1) ((1 + δ) * r)) ^ ρ)) atTop ≤
      liminf (fun r : ℝ ↦ ENNReal.ofReal (iteratedPosLog p (g ((1 + δ) * r)) /
        (iteratedLog (q - 1) ((1 + δ) * r)) ^ ρ)) atTop := by
    refine liminf_le_liminf ?_
    filter_upwards [hmul.eventually hg,
      (tendsto_iteratedLog_atTop (q - 1)).eventually_gt_atTop 0,
      hmul.eventually ((tendsto_iteratedLog_atTop (q - 1)).eventually_gt_atTop 0)] with
      r _ hqr hqar
    have hpow1 : 0 < (iteratedLog (q - 1) r) ^ ρ := Real.rpow_pos_of_pos hqr ρ
    have hpow2 : 0 < (iteratedLog (q - 1) ((1 + δ) * r)) ^ ρ := Real.rpow_pos_of_pos hqar ρ
    have hpow_div :
        (iteratedLog (q - 1) r / iteratedLog (q - 1) ((1 + δ) * r)) ^ ρ =
          (iteratedLog (q - 1) r) ^ ρ / (iteratedLog (q - 1) ((1 + δ) * r)) ^ ρ :=
      Real.div_rpow hqr.le hqar.le ρ
    rw [← ENNReal.ofReal_mul (div_nonneg (iteratedPosLog_nonneg hp _) hpow1.le)]
    have hdiv :
        (iteratedPosLog p (g ((1 + δ) * r)) / (iteratedLog (q - 1) r) ^ ρ) *
          ((iteratedLog (q - 1) r / iteratedLog (q - 1) ((1 + δ) * r)) ^ ρ) =
        iteratedPosLog p (g ((1 + δ) * r)) / (iteratedLog (q - 1) ((1 + δ) * r)) ^ ρ := by
      rw [hpow_div]
      field_simp [hpow1.ne', hpow2.ne']
    rw [hdiv]
  have hcomp_eq :
      liminf (fun r : ℝ ↦ ENNReal.ofReal (iteratedPosLog p (g ((1 + δ) * r)) /
        (iteratedLog (q - 1) ((1 + δ) * r)) ^ ρ)) atTop =
      liminf (fun r : ℝ ↦ ENNReal.ofReal (iteratedPosLog p (g r) /
        (iteratedLog (q - 1) r) ^ ρ)) atTop :=
    liminf_comp_const_mul_eq
      (u := fun r ↦ ENNReal.ofReal (iteratedPosLog p (g r) / (iteratedLog (q - 1) r) ^ ρ)) ha
  have hcomb :
      liminf (fun r : ℝ ↦ ENNReal.ofReal (iteratedPosLog p (g ((1 + δ) * r)) /
        (iteratedLog (q - 1) r) ^ ρ)) atTop *
      ENNReal.ofReal ((if q ≤ 1 then (1 + δ)⁻¹ else 1) ^ ρ) ≤
      liminf (fun r : ℝ ↦ ENNReal.ofReal (iteratedPosLog p (g r) /
        (iteratedLog (q - 1) r) ^ ρ)) atTop :=
    hprod_le.trans (hcongr_le.trans_eq hcomp_eq)
  have hpos_c : 0 < (if q ≤ 1 then (1 + δ)⁻¹ else 1) ^ ρ := by
    by_cases hq1 : q ≤ 1
    · simp only [hq1, ↓reduceIte]; positivity
    · simp only [hq1, ↓reduceIte, Real.one_rpow]; norm_num
  have hne0 : ENNReal.ofReal ((if q ≤ 1 then (1 + δ)⁻¹ else 1) ^ ρ) ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]; exact hpos_c
  have hne_top : ENNReal.ofReal ((if q ≤ 1 then (1 + δ)⁻¹ else 1) ^ ρ) ≠ ⊤ :=
    ENNReal.ofReal_ne_top
  have hinv_eq :
      (ENNReal.ofReal ((if q ≤ 1 then (1 + δ)⁻¹ else 1) ^ ρ))⁻¹ =
        ENNReal.ofReal ((if q ≤ 1 then 1 + δ else 1) ^ ρ) := by
    rw [← ENNReal.ofReal_inv_of_pos hpos_c, ← Real.inv_rpow (by
      by_cases hq1 : q ≤ 1
      · simp only [hq1, ↓reduceIte]; positivity
      · simp only [hq1, ↓reduceIte]; norm_num)]
    by_cases hq1 : q ≤ 1
    · simp [hq1]
    · simp [hq1]
  have hle_mul := le_mul_of_mul_le_of_pos_ne_top hcomb hne0 hne_top
  rw [hinv_eq] at hle_mul
  have hlim_le :
      ENNReal.ofReal ((if q ≤ 1 then 1 + δ else 1) ^ ρ) ≤ ENNReal.ofReal ((1 + δ) ^ ρ) := by
    by_cases hq1 : q ≤ 1
    · simp [hq1]
    · simp only [hq1, ↓reduceIte, Real.one_rpow]
      exact ENNReal.ofReal_le_ofReal (Real.one_le_rpow (by linarith) hρ.le)
  exact hle_mul.trans (by gcongr)

end Real

namespace ValueDistribution

open Real

/-! ### Asymptotic Characterizations of $(p, q)$-Growth Invariants -/

section AsymptoticCharacterizations

/-- Strict upper bound characterization of `pqOrder p q f` in terms of `iteratedExp`. -/
theorem pqOrder_lt_ofReal_iff {p q : ℕ} {f : ℂ → ℂ} {σ : ℝ} (hσ : 0 < σ) :
    pqOrder p q f < ENNReal.ofReal σ ↔
      ∃ σ' < σ, 0 < σ' ∧
        ∀ᶠ r in atTop, characteristic f ⊤ r ≤ iteratedExp p (σ' * iteratedLog q r) := by
  rw [pqOrder_def]
  exact Real.limsup_ofReal_div_iteratedLog_lt_iff
    (characteristic_eventually_nonneg (f := f) (a := ⊤)) hσ

/-- Non-strict upper bound characterization of `pqOrder p q f` in terms of `iteratedExp`. -/
theorem pqOrder_le_ofReal_iff {p q : ℕ} {f : ℂ → ℂ} {σ : ℝ} (hσ : 0 ≤ σ) :
    pqOrder p q f ≤ ENNReal.ofReal σ ↔
      ∀ σ' > σ, ∀ᶠ r in atTop, characteristic f ⊤ r ≤ iteratedExp p (σ' * iteratedLog q r) := by
  rw [pqOrder_def]
  exact Real.limsup_ofReal_div_iteratedLog_le_iff
    (characteristic_eventually_nonneg (f := f) (a := ⊤)) hσ

/-- Asymptotic characteristic upper bound extracted from `pqOrder p q f < ENNReal.ofReal σ`. -/
theorem eventually_characteristic_le_iteratedExp_of_pqOrder_lt {p q : ℕ} {f : ℂ → ℂ} {σ : ℝ}
    (h : pqOrder p q f < ENNReal.ofReal σ) :
    ∀ᶠ r in atTop, characteristic f ⊤ r ≤ iteratedExp p (σ * iteratedLog q r) := by
  rw [pqOrder_def] at h
  exact Real.eventually_le_iteratedExp_of_limsup_lt
    (characteristic_eventually_nonneg (f := f) (a := ⊤)) h

/-- Power-form characteristic upper bound for `p ≥ 1`, `q ≥ 1` from
`pqOrder p q f < ENNReal.ofReal σ`. -/
theorem eventually_characteristic_le_iteratedExp_rpow_of_pqOrder_lt {p q : ℕ}
    (hp : 1 ≤ p) (hq : 1 ≤ q) {f : ℂ → ℂ} {σ : ℝ} (h : pqOrder p q f < ENNReal.ofReal σ) :
    ∀ᶠ r in atTop,
      characteristic f ⊤ r ≤ iteratedExp (p - 1) ((iteratedLog (q - 1) r) ^ σ) := by
  filter_upwards [eventually_gt_atTop (iteratedExp (q - 1) 0),
    eventually_characteristic_le_iteratedExp_of_pqOrder_lt h] with r hr hle
  rwa [← iteratedExp_mul_iteratedLog_eq hp hq σ hr]

/-- Strict lower bound characterization of `pqLowerOrder p q f` in terms of `iteratedExp`. -/
theorem lt_pqLowerOrder_ofReal_iff {p q : ℕ} {f : ℂ → ℂ} {σ : ℝ} (hσ : 0 ≤ σ) :
    ENNReal.ofReal σ < pqLowerOrder p q f ↔
      ∃ σ' > σ, ∀ᶠ r in atTop, iteratedExp p (σ' * iteratedLog q r) ≤ characteristic f ⊤ r := by
  rw [pqLowerOrder_def]
  exact Real.lt_liminf_ofReal_div_iteratedLog_iff
    (characteristic_eventually_nonneg (f := f) (a := ⊤)) hσ

/-- Asymptotic characteristic lower bound extracted from
`ENNReal.ofReal σ < pqLowerOrder p q f`. -/
theorem eventually_iteratedExp_le_characteristic_of_lt_pqLowerOrder {p q : ℕ} {f : ℂ → ℂ} {σ : ℝ}
    (hσ : 0 ≤ σ) (h : ENNReal.ofReal σ < pqLowerOrder p q f) :
    ∀ᶠ r in atTop, iteratedExp p (σ * iteratedLog q r) ≤ characteristic f ⊤ r := by
  rw [pqLowerOrder_def] at h
  exact Real.eventually_iteratedExp_le_of_lt_liminf
    (characteristic_eventually_nonneg (f := f) (a := ⊤)) hσ h

/-- Power-form characteristic lower bound for `p ≥ 1`, `q ≥ 1` from
`ENNReal.ofReal σ < pqLowerOrder p q f`. -/
theorem eventually_iteratedExp_rpow_le_characteristic_of_lt_pqLowerOrder {p q : ℕ}
    (hp : 1 ≤ p) (hq : 1 ≤ q) {f : ℂ → ℂ} {σ : ℝ} (hσ : 0 ≤ σ)
    (h : ENNReal.ofReal σ < pqLowerOrder p q f) :
    ∀ᶠ r in atTop,
      iteratedExp (p - 1) ((iteratedLog (q - 1) r) ^ σ) ≤ characteristic f ⊤ r := by
  filter_upwards [eventually_gt_atTop (iteratedExp (q - 1) 0),
    eventually_iteratedExp_le_characteristic_of_lt_pqLowerOrder hσ h] with r hr hle
  rwa [← iteratedExp_mul_iteratedLog_eq hp hq σ hr]

/-- Asymptotic characteristic upper bound extracted from `pqType p q f < ENNReal.ofReal τ`. -/
theorem eventually_characteristic_le_iteratedExp_of_pqType_lt {p q : ℕ} {f : ℂ → ℂ} {τ : ℝ}
    (h : pqType p q f < ENNReal.ofReal τ) :
    ∀ᶠ r in atTop,
      characteristic f ⊤ r ≤
        iteratedExp (p - 1) (τ * (iteratedLog (q - 1) r) ^ (pqOrder p q f).toReal) := by
  rw [pqType_def] at h
  exact Real.eventually_le_iteratedExp_rpow_of_limsup_lt
    (characteristic_eventually_nonneg (f := f) (a := ⊤)) h

/-- Asymptotic characteristic lower bound extracted from `ENNReal.ofReal τ < pqLowerType p q f`. -/
theorem eventually_iteratedExp_le_characteristic_of_lt_pqLowerType {p q : ℕ} {f : ℂ → ℂ} {τ : ℝ}
    (hτ : 0 ≤ τ) (h : ENNReal.ofReal τ < pqLowerType p q f) :
    ∀ᶠ r in atTop,
      iteratedExp (p - 1) (τ * (iteratedLog (q - 1) r) ^ (pqLowerOrder p q f).toReal) ≤
        characteristic f ⊤ r := by
  rw [pqLowerType_def] at h
  exact Real.eventually_iteratedExp_rpow_le_of_lt_liminf
    (characteristic_eventually_nonneg (f := f) (a := ⊤)) hτ h

/-- Strict upper bound characterization of `pqPoleExponent p q f` in terms of `iteratedExp`. -/
theorem pqPoleExponent_lt_ofReal_iff {p q : ℕ} {f : ℂ → ℂ} {σ : ℝ} (hσ : 0 < σ) :
    pqPoleExponent p q f < ENNReal.ofReal σ ↔
      ∃ σ' < σ, 0 < σ' ∧
        ∀ᶠ r in atTop, logCounting f ⊤ r ≤ iteratedExp p (σ' * iteratedLog q r) := by
  rw [pqPoleExponent_def]
  exact Real.limsup_ofReal_div_iteratedLog_lt_iff
    (logCounting_eventually_nonneg (f := f) (e := ⊤)) hσ

/-- Asymptotic pole-counting upper bound extracted from `pqPoleExponent p q f < ENNReal.ofReal σ`.
-/
theorem eventually_logCounting_le_iteratedExp_of_pqPoleExponent_lt {p q : ℕ} {f : ℂ → ℂ} {σ : ℝ}
    (h : pqPoleExponent p q f < ENNReal.ofReal σ) :
    ∀ᶠ r in atTop, logCounting f ⊤ r ≤ iteratedExp p (σ * iteratedLog q r) := by
  rw [pqPoleExponent_def] at h
  exact Real.eventually_le_iteratedExp_of_limsup_lt
    (logCounting_eventually_nonneg (f := f) (e := ⊤)) h

/-- Power-form pole-counting upper bound for `p ≥ 1`, `q ≥ 1` from
`pqPoleExponent p q f < ENNReal.ofReal σ`. -/
theorem eventually_logCounting_le_iteratedExp_rpow_of_pqPoleExponent_lt {p q : ℕ}
    (hp : 1 ≤ p) (hq : 1 ≤ q) {f : ℂ → ℂ} {σ : ℝ} (h : pqPoleExponent p q f < ENNReal.ofReal σ) :
    ∀ᶠ r in atTop,
      logCounting f ⊤ r ≤ iteratedExp (p - 1) ((iteratedLog (q - 1) r) ^ σ) := by
  filter_upwards [eventually_gt_atTop (iteratedExp (q - 1) 0),
    eventually_logCounting_le_iteratedExp_of_pqPoleExponent_lt h] with r hr hle
  rwa [← iteratedExp_mul_iteratedLog_eq hp hq σ hr]

private lemma circleMaxNorm_eventually_nonneg {f : ℂ → ℂ} (hf : Continuous f) :
    ∀ᶠ r : ℝ in atTop, 0 ≤ Complex.circleMaxNorm f 0 r :=
  (eventually_ge_atTop (0 : ℝ)).mono fun _ hr ↦
    Complex.circleMaxNorm_nonneg hr hf.continuousOn

/-- Strict upper bound characterization of `entirePQOrder p q f` for continuous `f`. -/
theorem entirePQOrder_lt_ofReal_iff {p q : ℕ} {f : ℂ → ℂ} (hf : Continuous f) {σ : ℝ}
    (hσ : 0 < σ) :
    entirePQOrder p q f < ENNReal.ofReal σ ↔
      ∃ σ' < σ, 0 < σ' ∧
        ∀ᶠ r in atTop,
          Complex.circleMaxNorm f 0 r ≤ iteratedExp (p + 1) (σ' * iteratedLog q r) := by
  rw [entirePQOrder_def]
  exact Real.limsup_ofReal_div_iteratedLog_lt_iff (circleMaxNorm_eventually_nonneg hf) hσ

/-- Asymptotic maximum-modulus upper bound extracted from `entirePQOrder p q f < ENNReal.ofReal σ`.
-/
theorem eventually_circleMaxNorm_le_iteratedExp_of_entirePQOrder_lt {p q : ℕ} {f : ℂ → ℂ}
    (hf : Continuous f) {σ : ℝ} (h : entirePQOrder p q f < ENNReal.ofReal σ) :
    ∀ᶠ r in atTop,
      Complex.circleMaxNorm f 0 r ≤ iteratedExp (p + 1) (σ * iteratedLog q r) := by
  rw [entirePQOrder_def] at h
  exact Real.eventually_le_iteratedExp_of_limsup_lt (circleMaxNorm_eventually_nonneg hf) h

/-- Power-form maximum-modulus upper bound for `q ≥ 1` from
`entirePQOrder p q f < ENNReal.ofReal σ`. -/
theorem eventually_circleMaxNorm_le_iteratedExp_rpow_of_entirePQOrder_lt {p q : ℕ}
    (hq : 1 ≤ q) {f : ℂ → ℂ} (hf : Continuous f) {σ : ℝ}
    (h : entirePQOrder p q f < ENNReal.ofReal σ) :
    ∀ᶠ r in atTop,
      Complex.circleMaxNorm f 0 r ≤ iteratedExp p ((iteratedLog (q - 1) r) ^ σ) := by
  filter_upwards [eventually_gt_atTop (iteratedExp (q - 1) 0),
    eventually_circleMaxNorm_le_iteratedExp_of_entirePQOrder_lt hf h] with r hr hle
  have hid := iteratedExp_mul_iteratedLog_eq (p := p + 1) (q := q) (Nat.le_add_left 1 p) hq σ hr
  simpa using hid ▸ hle

/-- Asymptotic maximum-modulus lower bound extracted from
`ENNReal.ofReal σ < entirePQLowerOrder p q f`. -/
theorem eventually_iteratedExp_le_circleMaxNorm_of_lt_entirePQLowerOrder {p q : ℕ} {f : ℂ → ℂ}
    (hf : Continuous f) {σ : ℝ} (hσ : 0 ≤ σ)
    (h : ENNReal.ofReal σ < entirePQLowerOrder p q f) :
    ∀ᶠ r in atTop,
      iteratedExp (p + 1) (σ * iteratedLog q r) ≤ Complex.circleMaxNorm f 0 r := by
  rw [entirePQLowerOrder_def] at h
  exact Real.eventually_iteratedExp_le_of_lt_liminf (circleMaxNorm_eventually_nonneg hf) hσ h

/-- Power-form maximum-modulus lower bound for `q ≥ 1` from
`ENNReal.ofReal σ < entirePQLowerOrder p q f`. -/
theorem eventually_iteratedExp_rpow_le_circleMaxNorm_of_lt_entirePQLowerOrder {p q : ℕ}
    (hq : 1 ≤ q) {f : ℂ → ℂ} (hf : Continuous f) {σ : ℝ} (hσ : 0 ≤ σ)
    (h : ENNReal.ofReal σ < entirePQLowerOrder p q f) :
    ∀ᶠ r in atTop,
      iteratedExp p ((iteratedLog (q - 1) r) ^ σ) ≤ Complex.circleMaxNorm f 0 r := by
  filter_upwards [eventually_gt_atTop (iteratedExp (q - 1) 0),
    eventually_iteratedExp_le_circleMaxNorm_of_lt_entirePQLowerOrder hf hσ h] with r hr hle
  have hid := iteratedExp_mul_iteratedLog_eq (p := p + 1) (q := q) (Nat.le_add_left 1 p) hq σ hr
  simpa using hid ▸ hle

/-- Asymptotic maximum-modulus upper bound extracted from `entirePQType p q f < ENNReal.ofReal τ`.
-/
theorem eventually_circleMaxNorm_le_iteratedExp_of_entirePQType_lt {p q : ℕ} {f : ℂ → ℂ}
    (hf : Continuous f) {τ : ℝ} (h : entirePQType p q f < ENNReal.ofReal τ) :
    ∀ᶠ r in atTop,
      Complex.circleMaxNorm f 0 r ≤
        iteratedExp p (τ * (iteratedLog (q - 1) r) ^ (entirePQOrder p q f).toReal) := by
  rw [entirePQType_def] at h
  exact Real.eventually_le_iteratedExp_rpow_of_limsup_lt (circleMaxNorm_eventually_nonneg hf) h

/-- Asymptotic maximum-modulus lower bound extracted from
`ENNReal.ofReal τ < entirePQLowerType p q f`. -/
theorem eventually_iteratedExp_le_circleMaxNorm_of_lt_entirePQLowerType {p q : ℕ} {f : ℂ → ℂ}
    (hf : Continuous f) {τ : ℝ} (hτ : 0 ≤ τ)
    (h : ENNReal.ofReal τ < entirePQLowerType p q f) :
    ∀ᶠ r in atTop,
      iteratedExp p (τ * (iteratedLog (q - 1) r) ^ (entirePQLowerOrder p q f).toReal) ≤
        Complex.circleMaxNorm f 0 r := by
  rw [entirePQLowerType_def] at h
  exact Real.eventually_iteratedExp_rpow_le_of_lt_liminf
    (circleMaxNorm_eventually_nonneg hf) hτ h

end AsymptoticCharacterizations

/-! ### Classical Bridges, Arithmetic Bounds, and Shift Invariances -/

section BridgesAndInvariances

private lemma characteristic_top_isBigO_iff_exists_le {f : ℂ → ℂ} {σ' : ℝ} :
    (characteristic f ⊤ =O[atTop] fun r : ℝ ↦ r ^ σ') ↔
      ∃ C : ℝ, 0 < C ∧ ∀ᶠ r in atTop, characteristic f ⊤ r ≤ C * r ^ σ' := by
  rw [Asymptotics.isBigO_iff']
  constructor
  · rintro ⟨C, hC, hev⟩
    refine ⟨C, hC, ?_⟩
    filter_upwards [characteristic_eventually_nonneg (f := f) (a := ⊤),
      eventually_gt_atTop (0 : ℝ), hev] with r hr0 hrpos hnorm
    rwa [Real.norm_of_nonneg hr0, Real.norm_of_nonneg (Real.rpow_nonneg hrpos.le σ')] at hnorm
  · rintro ⟨C, hC, hev⟩
    refine ⟨C, hC, ?_⟩
    filter_upwards [characteristic_eventually_nonneg (f := f) (a := ⊤),
      eventually_gt_atTop (0 : ℝ), hev] with r hr0 hrpos hle
    rwa [Real.norm_of_nonneg hr0, Real.norm_of_nonneg (Real.rpow_nonneg hrpos.le σ')]

/-- `(1, 1)`-order coincides with the classical Nevanlinna order
`ValueDistribution.nevanlinnaOrder`. -/
theorem pqOrder_one_one_eq_nevanlinnaOrder (f : ℂ → ℂ) :
    pqOrder 1 1 f = nevanlinnaOrder f := by
  refine ENNReal.eq_of_forall_le_nnreal_iff fun σ ↦ ?_
  rw [← ENNReal.ofReal_coe_nnreal, pqOrder_le_ofReal_iff σ.coe_nonneg,
    ENNReal.ofReal_coe_nnreal, nevanlinnaOrder_le_coe_iff, hasOrderLE_iff]
  simp_rw [characteristic_top_isBigO_iff_exists_le]
  constructor
  · intro h σ' hσ'
    let σ'' : ℝ := ((σ : ℝ) + σ') / 2
    have hσσ'' : (σ : ℝ) < σ'' := by dsimp [σ'']; linarith
    have hσ''σ' : σ'' < σ' := by dsimp [σ'']; linarith
    refine ⟨1, zero_lt_one, ?_⟩
    filter_upwards [eventually_gt_atTop (1 : ℝ), h σ'' hσσ''] with r hr1 hle
    rw [iteratedExp_one, iteratedLog_one, mul_comm,
      ← Real.rpow_def_of_pos (zero_lt_one.trans hr1)] at hle
    rw [one_mul]
    exact hle.trans (Real.rpow_le_rpow_of_exponent_le hr1.le hσ''σ'.le)
  · intro h σ' hσ'
    let σ'' : ℝ := ((σ : ℝ) + σ') / 2
    have hσσ'' : (σ : ℝ) < σ'' := by dsimp [σ'']; linarith
    have hσ''σ' : σ'' < σ' := by dsimp [σ'']; linarith
    obtain ⟨C, _, hev⟩ := h σ'' hσσ''
    have hCpow : ∀ᶠ r : ℝ in atTop, C * r ^ σ'' ≤ r ^ σ' := by
      have hdiv : Tendsto (fun r : ℝ ↦ C * r ^ (σ'' - σ')) atTop (𝓝 0) := by
        simpa using (tendsto_rpow_neg_atTop (sub_pos.mpr hσ''σ')).const_mul C
      filter_upwards [eventually_gt_atTop (0 : ℝ),
        hdiv.eventually (Iic_mem_nhds (zero_lt_one (α := ℝ)))] with r hr0 hrle
      have hrpow_pos : 0 < r ^ σ' := Real.rpow_pos_of_pos hr0 σ'
      have h1 : C * r ^ σ'' = (C * r ^ (σ'' - σ')) * r ^ σ' := by
        rw [mul_assoc, ← Real.rpow_add hr0, sub_add_cancel]
      rw [h1]
      exact mul_le_of_le_one_left hrpow_pos.le hrle
    filter_upwards [eventually_gt_atTop (0 : ℝ), hev, hCpow] with r hr0 hle1 hle2
    rw [iteratedExp_one, iteratedLog_one, mul_comm, ← Real.rpow_def_of_pos hr0]
    exact hle1.trans hle2

/-- Negation invariance of the `(p, q)`-order. -/
@[simp]
theorem pqOrder_neg (p q : ℕ) (f : ℂ → ℂ) : pqOrder p q (-f) = pqOrder p q f := by
  simp_rw [pqOrder_def, characteristic_neg]

/-- Negation invariance of the `(p, q)`-lower order. -/
@[simp]
theorem pqLowerOrder_neg (p q : ℕ) (f : ℂ → ℂ) : pqLowerOrder p q (-f) = pqLowerOrder p q f := by
  simp_rw [pqLowerOrder_def, characteristic_neg]

/-- Inversion invariance of the `(p, q)`-order for `p ≥ 1` and meromorphic `f`. -/
theorem pqOrder_inv (p q : ℕ) {f : ℂ → ℂ} (hf : Meromorphic f) (hp : 1 ≤ p) :
    pqOrder p q f⁻¹ = pqOrder p q f := by
  let C : ℝ := max |log ‖f 0‖| |log ‖meromorphicTrailingCoeffAt f 0‖|
  have hC : 0 ≤ C := le_max_of_le_left (abs_nonneg _)
  have hdiff : ∀ᶠ r : ℝ in atTop, characteristic f⁻¹ ⊤ r ≤ characteristic f ⊤ r + C :=
    Eventually.of_forall fun r ↦ by
      linarith [(abs_le.mp (characteristic_sub_characteristic_inv_le hf (R := r))).1]
  have hdiff' : ∀ᶠ r : ℝ in atTop, characteristic f ⊤ r ≤ characteristic f⁻¹ ⊤ r + C :=
    Eventually.of_forall fun r ↦ by
      linarith [(abs_le.mp (characteristic_sub_characteristic_inv_le hf (R := r))).2]
  rw [pqOrder_def, pqOrder_def]
  exact le_antisymm
    (Real.limsup_iteratedPosLog_div_iteratedLog_le_of_add_const
      (characteristic_eventually_nonneg (f := f⁻¹) (a := ⊤))
      (characteristic_eventually_nonneg (f := f) (a := ⊤)) hC hdiff hp q)
    (Real.limsup_iteratedPosLog_div_iteratedLog_le_of_add_const
      (characteristic_eventually_nonneg (f := f) (a := ⊤))
      (characteristic_eventually_nonneg (f := f⁻¹) (a := ⊤)) hC hdiff' hp q)

/-- Inversion invariance of the `(p, q)`-lower order for `p ≥ 1` and meromorphic `f`. -/
theorem pqLowerOrder_inv (p q : ℕ) {f : ℂ → ℂ} (hf : Meromorphic f) (hp : 1 ≤ p) :
    pqLowerOrder p q f⁻¹ = pqLowerOrder p q f := by
  let C : ℝ := max |log ‖f 0‖| |log ‖meromorphicTrailingCoeffAt f 0‖|
  have hC : 0 ≤ C := le_max_of_le_left (abs_nonneg _)
  have hdiff : ∀ᶠ r : ℝ in atTop, characteristic f⁻¹ ⊤ r ≤ characteristic f ⊤ r + C :=
    Eventually.of_forall fun r ↦ by
      linarith [(abs_le.mp (characteristic_sub_characteristic_inv_le hf (R := r))).1]
  have hdiff' : ∀ᶠ r : ℝ in atTop, characteristic f ⊤ r ≤ characteristic f⁻¹ ⊤ r + C :=
    Eventually.of_forall fun r ↦ by
      linarith [(abs_le.mp (characteristic_sub_characteristic_inv_le hf (R := r))).2]
  rw [pqLowerOrder_def, pqLowerOrder_def]
  exact le_antisymm
    (Real.liminf_iteratedPosLog_div_iteratedLog_le_of_add_const
      (characteristic_eventually_nonneg (f := f⁻¹) (a := ⊤))
      (characteristic_eventually_nonneg (f := f) (a := ⊤)) hC hdiff hp q)
    (Real.liminf_iteratedPosLog_div_iteratedLog_le_of_add_const
      (characteristic_eventually_nonneg (f := f) (a := ⊤))
      (characteristic_eventually_nonneg (f := f⁻¹) (a := ⊤)) hC hdiff' hp q)

/-- Multiplying a meromorphic function by a nonzero complex constant preserves `pqOrder p q` for
`p ≥ 1`. -/
theorem pqOrder_const_mul (p q : ℕ) {f : ℂ → ℂ} (hf : Meromorphic f) (hp : 1 ≤ p)
    {c : ℂ} (hc : c ≠ 0) :
    pqOrder p q (fun z ↦ c * f z) = pqOrder p q f := by
  obtain ⟨C, hC⟩ := (isBigO_characteristic_sub_characteristic_const_mul hf hc).exists_nonneg
  have hC_nn : 0 ≤ C := hC.1
  have hcf : (c • f) = fun z ↦ c * f z := rfl
  have hbd := hC.2.bound
  have h1 : ∀ᶠ r : ℝ in atTop, characteristic (fun z ↦ c * f z) ⊤ r ≤ characteristic f ⊤ r + C := by
    filter_upwards [hbd] with r hr
    have hr' : |characteristic f ⊤ r - characteristic (fun z ↦ c * f z) ⊤ r| ≤ C := by
      simpa [Real.norm_eq_abs, hcf] using hr
    linarith [(abs_le.mp hr').1]
  have h2 : ∀ᶠ r : ℝ in atTop, characteristic f ⊤ r ≤ characteristic (fun z ↦ c * f z) ⊤ r + C := by
    filter_upwards [hbd] with r hr
    have hr' : |characteristic f ⊤ r - characteristic (fun z ↦ c * f z) ⊤ r| ≤ C := by
      simpa [Real.norm_eq_abs, hcf] using hr
    linarith [(abs_le.mp hr').2]
  rw [pqOrder_def, pqOrder_def]
  exact le_antisymm
    (Real.limsup_iteratedPosLog_div_iteratedLog_le_of_add_const
      (characteristic_eventually_nonneg (f := fun z ↦ c * f z) (a := ⊤))
      (characteristic_eventually_nonneg (f := f) (a := ⊤)) hC_nn h1 hp q)
    (Real.limsup_iteratedPosLog_div_iteratedLog_le_of_add_const
      (characteristic_eventually_nonneg (f := f) (a := ⊤))
      (characteristic_eventually_nonneg (f := fun z ↦ c * f z) (a := ⊤)) hC_nn h2 hp q)

/-- Multiplying a meromorphic function by a nonzero complex constant preserves `pqLowerOrder p q`
for `p ≥ 1`. -/
theorem pqLowerOrder_const_mul (p q : ℕ) {f : ℂ → ℂ} (hf : Meromorphic f) (hp : 1 ≤ p)
    {c : ℂ} (hc : c ≠ 0) :
    pqLowerOrder p q (fun z ↦ c * f z) = pqLowerOrder p q f := by
  obtain ⟨C, hC⟩ := (isBigO_characteristic_sub_characteristic_const_mul hf hc).exists_nonneg
  have hC_nn : 0 ≤ C := hC.1
  have hcf : (c • f) = fun z ↦ c * f z := rfl
  have hbd := hC.2.bound
  have h1 : ∀ᶠ r : ℝ in atTop, characteristic (fun z ↦ c * f z) ⊤ r ≤ characteristic f ⊤ r + C := by
    filter_upwards [hbd] with r hr
    have hr' : |characteristic f ⊤ r - characteristic (fun z ↦ c * f z) ⊤ r| ≤ C := by
      simpa [Real.norm_eq_abs, hcf] using hr
    linarith [(abs_le.mp hr').1]
  have h2 : ∀ᶠ r : ℝ in atTop, characteristic f ⊤ r ≤ characteristic (fun z ↦ c * f z) ⊤ r + C := by
    filter_upwards [hbd] with r hr
    have hr' : |characteristic f ⊤ r - characteristic (fun z ↦ c * f z) ⊤ r| ≤ C := by
      simpa [Real.norm_eq_abs, hcf] using hr
    linarith [(abs_le.mp hr').2]
  rw [pqLowerOrder_def, pqLowerOrder_def]
  exact le_antisymm
    (Real.liminf_iteratedPosLog_div_iteratedLog_le_of_add_const
      (characteristic_eventually_nonneg (f := fun z ↦ c * f z) (a := ⊤))
      (characteristic_eventually_nonneg (f := f) (a := ⊤)) hC_nn h1 hp q)
    (Real.liminf_iteratedPosLog_div_iteratedLog_le_of_add_const
      (characteristic_eventually_nonneg (f := f) (a := ⊤))
      (characteristic_eventually_nonneg (f := fun z ↦ c * f z) (a := ⊤)) hC_nn h2 hp q)

private lemma limsup_max_le {F G : ℝ → ℝ≥0∞} :
    limsup (fun r ↦ max (F r) (G r)) atTop ≤ max (limsup F atTop) (limsup G atTop) := by
  by_cases htop : max (limsup F atTop) (limsup G atTop) = ⊤
  · rw [htop]; exact le_top
  · refine le_of_forall_gt fun c hc ↦ ?_
    obtain ⟨d, hd₁, hd₂⟩ := exists_between hc
    have hc1 : limsup F atTop < d := (le_max_left _ _).trans_lt hd₁
    have hc2 : limsup G atTop < d := (le_max_right _ _).trans_lt hd₁
    have hev : ∀ᶠ r in atTop, max (F r) (G r) ≤ d := by
      filter_upwards [eventually_lt_of_limsup_lt hc1, eventually_lt_of_limsup_lt hc2] with r h1 h2
      exact (max_lt h1 h2).le
    exact (Filter.limsup_le_of_le (by isBoundedDefault) hev).trans_lt hd₂

private lemma pqOrder_le_max_of_eventually_add {u v₁ v₂ : ℝ → ℝ}
    (hu : ∀ᶠ r in atTop, 0 ≤ u r) (hv₁ : ∀ᶠ r in atTop, 0 ≤ v₁ r)
    (hv₂ : ∀ᶠ r in atTop, 0 ≤ v₂ r) {C : ℝ} (hC : 0 ≤ C)
    (hle : ∀ᶠ r in atTop, u r ≤ v₁ r + v₂ r + C) {p : ℕ} (hp : 1 ≤ p) (q : ℕ) :
    limsup (fun r : ℝ ↦ ENNReal.ofReal (iteratedPosLog p (u r) / iteratedLog q r)) atTop ≤
      max (limsup (fun r : ℝ ↦ ENNReal.ofReal (iteratedPosLog p (v₁ r) / iteratedLog q r)) atTop)
        (limsup (fun r : ℝ ↦ ENNReal.ofReal (iteratedPosLog p (v₂ r) / iteratedLog q r))
          atTop) := by
  obtain ⟨K₁, hK₁_nn, hK₁⟩ := iteratedPosLog_add_le hp
  let w : ℝ → ℝ := fun r ↦ v₁ r + v₂ r
  have hw : ∀ᶠ r in atTop, 0 ≤ w r := by
    filter_upwards [hv₁, hv₂] with r h1 h2; exact add_nonneg h1 h2
  have hstep1 := Real.limsup_iteratedPosLog_div_iteratedLog_le_of_add_const hu hw hC hle hp q
  have hK₁_tend : Tendsto (fun r : ℝ ↦ ENNReal.ofReal (K₁ / iteratedLog q r)) atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    exact ENNReal.tendsto_ofReal (tendsto_const_nhds.div_atTop (tendsto_iteratedLog_atTop q))
  have hbound : (fun r : ℝ ↦ ENNReal.ofReal (iteratedPosLog p (w r) / iteratedLog q r)) ≤ᶠ[atTop]
      (fun r : ℝ ↦ ENNReal.ofReal (K₁ / iteratedLog q r)) +
        fun r : ℝ ↦
          max (ENNReal.ofReal (iteratedPosLog p (v₁ r) / iteratedLog q r))
            (ENNReal.ofReal (iteratedPosLog p (v₂ r) / iteratedLog q r)) := by
    filter_upwards [hv₁, hv₂, (tendsto_iteratedLog_atTop q).eventually_gt_atTop 0] with
      r h1 h2 hqr
    have hnn1 : 0 ≤ iteratedPosLog p (v₁ r) := iteratedPosLog_nonneg hp _
    have hmax_div :
        max (iteratedPosLog p (v₁ r)) (iteratedPosLog p (v₂ r)) / iteratedLog q r =
          max (iteratedPosLog p (v₁ r) / iteratedLog q r)
            (iteratedPosLog p (v₂ r) / iteratedLog q r) := by
      rcases le_total (iteratedPosLog p (v₁ r)) (iteratedPosLog p (v₂ r)) with hle | hle
      · rw [max_eq_right hle, max_eq_right (div_le_div_of_nonneg_right hle hqr.le)]
      · rw [max_eq_left hle, max_eq_left (div_le_div_of_nonneg_right hle hqr.le)]
    have hdiv : iteratedPosLog p (w r) / iteratedLog q r ≤
        K₁ / iteratedLog q r +
          max (iteratedPosLog p (v₁ r) / iteratedLog q r)
            (iteratedPosLog p (v₂ r) / iteratedLog q r) := by
      rw [← hmax_div, ← add_div]
      exact div_le_div_of_nonneg_right (hK₁ (v₁ r) h1 (v₂ r) h2) hqr.le
    have hof_max :
        ENNReal.ofReal (max (iteratedPosLog p (v₁ r) / iteratedLog q r)
          (iteratedPosLog p (v₂ r) / iteratedLog q r)) =
          max (ENNReal.ofReal (iteratedPosLog p (v₁ r) / iteratedLog q r))
            (ENNReal.ofReal (iteratedPosLog p (v₂ r) / iteratedLog q r)) :=
      Monotone.map_max (fun _ _ h ↦ ENNReal.ofReal_le_ofReal h)
    dsimp only [Pi.add_apply]
    rw [← hof_max, ← ENNReal.ofReal_add (div_nonneg hK₁_nn hqr.le)
      (le_max_of_le_left (div_nonneg hnn1 hqr.le))]
    exact ENNReal.ofReal_le_ofReal hdiv
  calc limsup (fun r : ℝ ↦ ENNReal.ofReal (iteratedPosLog p (u r) / iteratedLog q r)) atTop
      ≤ limsup (fun r : ℝ ↦ ENNReal.ofReal (iteratedPosLog p (w r) / iteratedLog q r)) atTop :=
        hstep1
    _ ≤ limsup ((fun r : ℝ ↦ ENNReal.ofReal (K₁ / iteratedLog q r)) +
          fun r : ℝ ↦
            max (ENNReal.ofReal (iteratedPosLog p (v₁ r) / iteratedLog q r))
              (ENNReal.ofReal (iteratedPosLog p (v₂ r) / iteratedLog q r))) atTop :=
        limsup_le_limsup hbound
    _ = limsup (fun r : ℝ ↦
          max (ENNReal.ofReal (iteratedPosLog p (v₁ r) / iteratedLog q r))
            (ENNReal.ofReal (iteratedPosLog p (v₂ r) / iteratedLog q r))) atTop :=
        ENNReal.limsup_add_of_left_tendsto_zero hK₁_tend _
    _ ≤ max (limsup (fun r : ℝ ↦ ENNReal.ofReal (iteratedPosLog p (v₁ r) / iteratedLog q r)) atTop)
          (limsup (fun r : ℝ ↦ ENNReal.ofReal (iteratedPosLog p (v₂ r) / iteratedLog q r))
            atTop) := limsup_max_le

/-- Sum upper bound for `(p, q)`-order (`p ≥ 1`). -/
theorem pqOrder_add_le (p q : ℕ) {f g : ℂ → ℂ} (hf : Meromorphic f) (hg : Meromorphic g)
    (hp : 1 ≤ p) :
    pqOrder p q (f + g) ≤ max (pqOrder p q f) (pqOrder p q g) := by
  rw [pqOrder_def, pqOrder_def, pqOrder_def]
  have hle : ∀ᶠ r : ℝ in atTop,
      characteristic (f + g) ⊤ r ≤ characteristic f ⊤ r + characteristic g ⊤ r + max 0 (log 2) := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
    linarith [characteristic_add_top_le hf hg hr, le_max_right (0 : ℝ) (log 2)]
  exact pqOrder_le_max_of_eventually_add
    (characteristic_eventually_nonneg (f := f + g) (a := ⊤))
    (characteristic_eventually_nonneg (f := f) (a := ⊤))
    (characteristic_eventually_nonneg (f := g) (a := ⊤))
    (le_max_left 0 _) hle hp q

/-- Difference upper bound for `(p, q)`-order (`p ≥ 1`). -/
theorem pqOrder_sub_le (p q : ℕ) {f g : ℂ → ℂ} (hf : Meromorphic f) (hg : Meromorphic g)
    (hp : 1 ≤ p) :
    pqOrder p q (f - g) ≤ max (pqOrder p q f) (pqOrder p q g) := by
  rw [sub_eq_add_neg]
  exact (pqOrder_add_le p q hf hg.neg hp).trans_eq (by rw [pqOrder_neg])

/-- Product upper bound for `(p, q)`-order (`p ≥ 1`). -/
theorem pqOrder_mul_le (p q : ℕ) {f g : ℂ → ℂ} (hf : Meromorphic f) (hg : Meromorphic g)
    (hp : 1 ≤ p) :
    pqOrder p q (f * g) ≤ max (pqOrder p q f) (pqOrder p q g) := by
  rw [pqOrder_def, pqOrder_def, pqOrder_def]
  have hle : ∀ᶠ r : ℝ in atTop,
      characteristic (f * g) ⊤ r ≤ characteristic f ⊤ r + characteristic g ⊤ r + 0 := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
    simpa [add_zero] using characteristic_mul_top_le_add hf hg hr
  exact pqOrder_le_max_of_eventually_add
    (characteristic_eventually_nonneg (f := f * g) (a := ⊤))
    (characteristic_eventually_nonneg (f := f) (a := ⊤))
    (characteristic_eventually_nonneg (f := g) (a := ⊤))
    le_rfl hle hp q

/-- Quotient upper bound for `(p, q)`-order (`p ≥ 1`). -/
theorem pqOrder_div_le (p q : ℕ) {f g : ℂ → ℂ} (hf : Meromorphic f) (hg : Meromorphic g)
    (hp : 1 ≤ p) :
    pqOrder p q (f / g) ≤ max (pqOrder p q f) (pqOrder p q g) := by
  rw [div_eq_mul_inv]
  exact (pqOrder_mul_le p q hf hg.inv hp).trans_eq (by rw [pqOrder_inv p q hg hp])

/-- Translation invariance of the `(p, q)`-order for `p ≥ 1`, `q ≥ 1`, and meromorphic `f`. -/
theorem pqOrder_shift (p q : ℕ) (hp : 1 ≤ p) (hq : 1 ≤ q) {f : ℂ → ℂ} (hf : Meromorphic f)
    (c : ℂ) :
    pqOrder p q (fun z ↦ f (z + c)) = pqOrder p q f := by
  obtain ⟨K₁, hK₁_nn, hK₁⟩ := exists_characteristic_shift_top_eventuallyLE hf c
    (lam := 2) (by norm_num)
  obtain ⟨K₂, hK₂_nn, hK₂⟩ := exists_characteristic_top_le_shift_eventually hf c
    (lam := 2) (by norm_num)
  have hcf : ∀ᶠ r in atTop, 0 ≤ characteristic (fun z ↦ f (z + c)) ⊤ r :=
    characteristic_eventually_nonneg (f := fun z ↦ f (z + c)) (a := ⊤)
  have hf_nn : ∀ᶠ r in atTop, 0 ≤ characteristic f ⊤ r :=
    characteristic_eventually_nonneg (f := f) (a := ⊤)
  have h2f_nn : ∀ᶠ r in atTop, 0 ≤ characteristic f ⊤ (2 * r) :=
    (tendsto_id.const_mul_atTop two_pos).eventually hf_nn
  have h2cf_nn : ∀ᶠ r in atTop, 0 ≤ characteristic (fun z ↦ f (z + c)) ⊤ (2 * r) :=
    (tendsto_id.const_mul_atTop two_pos).eventually hcf
  rw [pqOrder_def, pqOrder_def]
  refine le_antisymm ?_ ?_
  · exact (Real.limsup_iteratedPosLog_div_iteratedLog_le_of_add_const
      hcf h2f_nn hK₁_nn hK₁ hp q).trans
      (Real.limsup_iteratedPosLog_div_iteratedLog_const_mul_le hf_nn hq two_pos)
  · exact (Real.limsup_iteratedPosLog_div_iteratedLog_le_of_add_const
      hf_nn h2cf_nn hK₂_nn hK₂ hp q).trans
      (Real.limsup_iteratedPosLog_div_iteratedLog_const_mul_le hcf hq two_pos)

/-- Translation invariance of the `(p, q)`-lower order for `p ≥ 1`, `q ≥ 1`, and meromorphic `f`.
-/
theorem pqLowerOrder_shift (p q : ℕ) (hp : 1 ≤ p) (hq : 1 ≤ q) {f : ℂ → ℂ} (hf : Meromorphic f)
    (c : ℂ) :
    pqLowerOrder p q (fun z ↦ f (z + c)) = pqLowerOrder p q f := by
  obtain ⟨K₁, hK₁_nn, hK₁⟩ := exists_characteristic_shift_top_eventuallyLE hf c
    (lam := 2) (by norm_num)
  obtain ⟨K₂, hK₂_nn, hK₂⟩ := exists_characteristic_top_le_shift_eventually hf c
    (lam := 2) (by norm_num)
  have hcf : ∀ᶠ r in atTop, 0 ≤ characteristic (fun z ↦ f (z + c)) ⊤ r :=
    characteristic_eventually_nonneg (f := fun z ↦ f (z + c)) (a := ⊤)
  have hf_nn : ∀ᶠ r in atTop, 0 ≤ characteristic f ⊤ r :=
    characteristic_eventually_nonneg (f := f) (a := ⊤)
  have h2f_nn : ∀ᶠ r in atTop, 0 ≤ characteristic f ⊤ (2 * r) :=
    (tendsto_id.const_mul_atTop two_pos).eventually hf_nn
  have h2cf_nn : ∀ᶠ r in atTop, 0 ≤ characteristic (fun z ↦ f (z + c)) ⊤ (2 * r) :=
    (tendsto_id.const_mul_atTop two_pos).eventually hcf
  rw [pqLowerOrder_def, pqLowerOrder_def]
  refine le_antisymm ?_ ?_
  · exact (Real.liminf_iteratedPosLog_div_iteratedLog_le_of_add_const
      hcf h2f_nn hK₁_nn hK₁ hp q).trans
      (Real.liminf_iteratedPosLog_div_iteratedLog_const_mul_le hf_nn hq two_pos)
  · exact (Real.liminf_iteratedPosLog_div_iteratedLog_le_of_add_const
      hf_nn h2cf_nn hK₂_nn hK₂ hp q).trans
      (Real.liminf_iteratedPosLog_div_iteratedLog_const_mul_le hcf hq two_pos)

end BridgesAndInvariances

end ValueDistribution
