module

public import PaperLib.InformationTheory.Coding.CoveringRate
public import PaperLib.InformationTheory.Coding.JohnsonElias

import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Asymptotic Hamming Coding Rate and the Asymptotic Elias Bound

This module defines the asymptotic rate function $R_q^{\mathrm{H}}(\delta)$ for $q$-ary block codes
in the Hamming metric and proves basic monotonicity and boundary properties together with the
asymptotic Elias upper bound and the Plotkin zero-rate threshold $\delta \ge 1 - q^{-1}$ under
standard Lean axioms.

## Main declarations

* `InformationTheory.maxHammingCodeCard_le_pow`, `InformationTheory.maxHammingCodeCard_anti`,
  `InformationTheory.maxHammingCodeCard_zero_right`, `InformationTheory.asymptoticHammingRate`,
  `InformationTheory.asymptoticHammingRate_def`, `InformationTheory.asymptoticHammingRate_nonneg`,
  `InformationTheory.asymptoticHammingRate_le_one`, `InformationTheory.asymptoticHammingRate_anti`,
  `InformationTheory.asymptoticHammingRate_zero`.
* `InformationTheory.eliasWeight`, `InformationTheory.eliasWeight_def`,
  `InformationTheory.eliasRateBound`, `InformationTheory.eliasRateBound_def`,
  `InformationTheory.eliasWeight_zero`, `InformationTheory.eliasWeight_one_sub_inv`,
  `InformationTheory.eliasRateBound_zero`, `InformationTheory.eliasRateBound_one_sub_inv`,
  `InformationTheory.asymptoticHammingRate_le_elias`,
  `InformationTheory.asymptoticHammingRate_eq_zero_of_ge`.
-/

@[expose] public section

namespace InformationTheory

open Filter Finset Set TauCeti
open scoped Topology

/-! ### 1. Extremal Hamming code size bounds and asymptotic rate -/

section AsymptoticHammingRate

/-- The extremal Hamming code cardinality `maxHammingCodeCard q n d` never exceeds `q ^ n`. -/
theorem maxHammingCodeCard_le_pow (q n d : ℕ) : maxHammingCodeCard q n d ≤ q ^ n := by
  obtain ⟨C, -, hcard⟩ := exists_hammingCode_card_eq_maxHammingCodeCard q n d
  rw [← hcard]; simpa [Fintype.card_fin] using C.card_le_univ

/-- The extremal Hamming code cardinality `maxHammingCodeCard q n d` is antitone in the minimum
distance `d`. -/
theorem maxHammingCodeCard_anti (q n : ℕ) {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂) :
    maxHammingCodeCard q n d₂ ≤ maxHammingCodeCard q n d₁ := by
  obtain ⟨C, hsep, hcard⟩ := exists_hammingCode_card_eq_maxHammingCodeCard q n d₂
  rw [← hcard]
  exact card_le_maxHammingCodeCard (fun x hx y hy hne ↦ hd.trans (hsep x hx y hy hne))
    (Fintype.card_fin n) (Fintype.card_fin q)

/-- At minimum distance `d = 0`, the extremal Hamming code size is `q ^ n`. -/
@[simp]
theorem maxHammingCodeCard_zero_right (q n : ℕ) : maxHammingCodeCard q n 0 = q ^ n := by
  refine le_antisymm (maxHammingCodeCard_le_pow q n 0) ?_
  have h := card_le_maxHammingCodeCard (C := (Finset.univ : Finset (Fin n → Fin q)))
    (d := 0) (fun _ _ _ _ _ ↦ Nat.zero_le _) (Fintype.card_fin n) (Fintype.card_fin q)
  simpa [Fintype.card_fin] using h

/-- The asymptotic $q$-ary Hamming coding rate
$R_q^{\mathrm{H}}(\delta) = \liminf_{n \to \infty}
\frac{1}{n} \log_q A_q(n, \lfloor \delta n \rfloor)$. -/
noncomputable def asymptoticHammingRate (q : ℕ) (δ : ℝ) : ℝ :=
  liminf (fun n : ℕ ↦ Real.logb q (maxHammingCodeCard q n ⌊δ * n⌋₊) / n) atTop

/-- Definitional expansion of `InformationTheory.asymptoticHammingRate`. -/
theorem asymptoticHammingRate_def (q : ℕ) (δ : ℝ) :
    asymptoticHammingRate q δ =
      liminf (fun n : ℕ ↦ Real.logb q (maxHammingCodeCard q n ⌊δ * n⌋₊) / n) atTop := rfl

private lemma logb_maxHammingCodeCard_div_nonneg {q : ℕ} (hq : 2 ≤ q) (n d : ℕ) :
    0 ≤ Real.logb q (maxHammingCodeCard q n d) / (n : ℝ) := by
  have hq1 : (1 : ℝ) < q := by exact_mod_cast (by omega : 1 < q)
  have hA1 : (1 : ℝ) ≤ maxHammingCodeCard q n d := by
    exact_mod_cast maxHammingCodeCard_pos (by omega) n d
  exact div_nonneg (Real.logb_nonneg hq1 hA1) (Nat.cast_nonneg n)

private lemma logb_maxHammingCodeCard_div_le_one {q : ℕ} (hq : 2 ≤ q) (n d : ℕ) :
    Real.logb q (maxHammingCodeCard q n d) / (n : ℝ) ≤ 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hq1 : (1 : ℝ) < q := by exact_mod_cast (by omega : 1 < q)
    have hn0 : (0 : ℝ) < n := by positivity
    have hA_pos : (0 : ℝ) < maxHammingCodeCard q n d := by
      exact_mod_cast maxHammingCodeCard_pos (by omega) n d
    have hlog := Real.logb_le_logb_of_le hq1 hA_pos
      (by exact_mod_cast maxHammingCodeCard_le_pow q n d :
        (maxHammingCodeCard q n d : ℝ) ≤ (q : ℝ) ^ n)
    rw [Real.logb_pow, Real.logb_self_eq_one hq1, mul_one] at hlog
    exact (div_le_one hn0).mpr hlog

private lemma isBoundedUnder_ge_hammingRateSeq {q : ℕ} (hq : 2 ≤ q) (δ : ℝ) :
    IsBoundedUnder (· ≥ ·) atTop
      (fun n : ℕ ↦ Real.logb q (maxHammingCodeCard q n ⌊δ * n⌋₊) / (n : ℝ)) :=
  ⟨0, eventually_map.mpr (Eventually.of_forall fun n ↦
    logb_maxHammingCodeCard_div_nonneg hq n ⌊δ * n⌋₊)⟩

private lemma isCoboundedUnder_ge_hammingRateSeq {q : ℕ} (hq : 2 ≤ q) (δ : ℝ) :
    IsCoboundedUnder (· ≥ ·) atTop
      (fun n : ℕ ↦ Real.logb q (maxHammingCodeCard q n ⌊δ * n⌋₊) / (n : ℝ)) :=
  isCoboundedUnder_ge_of_le atTop (fun n ↦ logb_maxHammingCodeCard_div_le_one hq n ⌊δ * n⌋₊)

/-- For `2 ≤ q`, the asymptotic Hamming rate `asymptoticHammingRate q δ` is nonnegative. -/
theorem asymptoticHammingRate_nonneg {q : ℕ} (hq : 2 ≤ q) (δ : ℝ) :
    0 ≤ asymptoticHammingRate q δ := by
  rw [asymptoticHammingRate_def]
  exact le_liminf_of_le (isCoboundedUnder_ge_hammingRateSeq hq δ)
    (Eventually.of_forall fun n ↦ logb_maxHammingCodeCard_div_nonneg hq n ⌊δ * n⌋₊)

/-- For `2 ≤ q`, the asymptotic Hamming rate `asymptoticHammingRate q δ` is at most `1`. -/
theorem asymptoticHammingRate_le_one {q : ℕ} (hq : 2 ≤ q) (δ : ℝ) :
    asymptoticHammingRate q δ ≤ 1 := by
  rw [asymptoticHammingRate_def]
  calc liminf (fun n : ℕ ↦ Real.logb q (maxHammingCodeCard q n ⌊δ * n⌋₊) / (n : ℝ)) atTop
      ≤ liminf (fun _ : ℕ ↦ (1 : ℝ)) atTop :=
        liminf_le_liminf
          (Eventually.of_forall fun n ↦ logb_maxHammingCodeCard_div_le_one hq n ⌊δ * n⌋₊)
          (isBoundedUnder_ge_hammingRateSeq hq δ)
          ((tendsto_const_nhds (x := (1 : ℝ))).isCoboundedUnder_ge)
    _ = 1 := (tendsto_const_nhds (x := (1 : ℝ))).liminf_eq

/-- The asymptotic Hamming rate `asymptoticHammingRate q δ` is antitone in `δ`. -/
theorem asymptoticHammingRate_anti {q : ℕ} (hq : 2 ≤ q) {δ₁ δ₂ : ℝ} (hδ : δ₁ ≤ δ₂) :
    asymptoticHammingRate q δ₂ ≤ asymptoticHammingRate q δ₁ := by
  rw [asymptoticHammingRate_def, asymptoticHammingRate_def]
  have hq1 : (1 : ℝ) < q := by exact_mod_cast (by omega : 1 < q)
  refine liminf_le_liminf (Eventually.of_forall fun n ↦ ?_)
    (isBoundedUnder_ge_hammingRateSeq hq δ₂) (isCoboundedUnder_ge_hammingRateSeq hq δ₁)
  have hfloor : ⌊δ₁ * (n : ℝ)⌋₊ ≤ ⌊δ₂ * (n : ℝ)⌋₊ :=
    Nat.floor_mono (mul_le_mul_of_nonneg_right hδ (Nat.cast_nonneg n))
  have hA : (maxHammingCodeCard q n ⌊δ₂ * (n : ℝ)⌋₊ : ℝ) ≤
      maxHammingCodeCard q n ⌊δ₁ * (n : ℝ)⌋₊ :=
    Nat.cast_le.mpr (maxHammingCodeCard_anti q n hfloor)
  have hpos : (0 : ℝ) < maxHammingCodeCard q n ⌊δ₂ * (n : ℝ)⌋₊ :=
    Nat.cast_pos.mpr (maxHammingCodeCard_pos (by omega) n _)
  exact div_le_div_of_nonneg_right (Real.logb_le_logb_of_le hq1 hpos hA) (Nat.cast_nonneg n)

/-- At `δ = 0`, the asymptotic Hamming rate equals `1` for every `2 ≤ q`. -/
@[simp]
theorem asymptoticHammingRate_zero {q : ℕ} (hq : 2 ≤ q) :
    asymptoticHammingRate q 0 = 1 := by
  rw [asymptoticHammingRate_def]
  have hq1 : (1 : ℝ) < q := by exact_mod_cast (by omega : 1 < q)
  have ht : Tendsto (fun n : ℕ ↦ Real.logb q (maxHammingCodeCard q n ⌊(0 : ℝ) * n⌋₊) / (n : ℝ))
      atTop (nhds 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp [Real.logb_pow, Real.logb_self_eq_one hq1, hn0]
  exact ht.liminf_eq

end AsymptoticHammingRate

/-! ### 2. Asymptotic Elias bound and Plotkin zero-rate threshold -/

section AsymptoticEliasBound

/-- The normalized Elias radius parameter
$\omega_{\mathrm{Elias}}(q, \delta) = \theta - \sqrt{\theta(\theta - \delta)}$ where
$\theta = 1 - q^{-1}$. -/
noncomputable def eliasWeight (q : ℕ) (δ : ℝ) : ℝ :=
  (1 - (q : ℝ)⁻¹) - Real.sqrt ((1 - (q : ℝ)⁻¹) * ((1 - (q : ℝ)⁻¹) - δ))

/-- Definitional expansion of `InformationTheory.eliasWeight`. -/
theorem eliasWeight_def (q : ℕ) (δ : ℝ) :
    eliasWeight q δ =
      (1 - (q : ℝ)⁻¹) - Real.sqrt ((1 - (q : ℝ)⁻¹) * ((1 - (q : ℝ)⁻¹) - δ)) := rfl

/-- The asymptotic Elias rate upper bound
$R_{\mathrm{Elias}}(q, \delta) = 1 - H_q\bigl(\theta - \sqrt{\theta(\theta - \delta)}\bigr)$ where
$\theta = 1 - q^{-1}$. -/
noncomputable def eliasRateBound (q : ℕ) (δ : ℝ) : ℝ :=
  1 - Real.qaryEntropyBase q (eliasWeight q δ)

/-- Definitional expansion of `InformationTheory.eliasRateBound`. -/
theorem eliasRateBound_def (q : ℕ) (δ : ℝ) :
    eliasRateBound q δ = 1 - Real.qaryEntropyBase q (eliasWeight q δ) := rfl

/-- At `δ = 0`, `eliasWeight q 0 = 0` for `1 ≤ q`. -/
@[simp]
theorem eliasWeight_zero {q : ℕ} (hq : 1 ≤ q) : eliasWeight q 0 = 0 := by
  have hθ : 0 ≤ 1 - (q : ℝ)⁻¹ := by
    rw [sub_nonneg, inv_le_one_iff₀]; exact Or.inr (by exact_mod_cast hq)
  rw [eliasWeight_def, sub_zero, ← sq, Real.sqrt_sq hθ, sub_self]

/-- At `δ = 1 - q⁻¹`, `eliasWeight q (1 - q⁻¹) = 1 - q⁻¹`. -/
@[simp]
theorem eliasWeight_one_sub_inv (q : ℕ) : eliasWeight q (1 - (q : ℝ)⁻¹) = 1 - (q : ℝ)⁻¹ := by
  simp [eliasWeight_def]

/-- At `δ = 0`, `eliasRateBound q 0 = 1` for `1 ≤ q`. -/
@[simp]
theorem eliasRateBound_zero {q : ℕ} (hq : 1 ≤ q) : eliasRateBound q 0 = 1 := by
  simp [eliasRateBound_def, eliasWeight_zero hq]

/-- At `δ = 1 - q⁻¹`, `eliasRateBound q (1 - q⁻¹) = 0` for `2 ≤ q`. -/
@[simp]
theorem eliasRateBound_one_sub_inv {q : ℕ} (hq : 2 ≤ q) :
    eliasRateBound q (1 - (q : ℝ)⁻¹) = 0 := by
  have h1 : Real.qaryEntropyBase q (1 - (q : ℝ)⁻¹) = 1 := by
    simpa [one_div] using Real.qaryEntropyBase_one_sub_inv hq
  rw [eliasRateBound_def, eliasWeight_one_sub_inv, h1, sub_self]

private lemma tendsto_floor_mul_div_aux {ρ : ℝ} (hρ : 0 ≤ ρ) :
    Tendsto (fun n : ℕ ↦ ((⌊ρ * (n : ℝ)⌋₊ : ℕ) : ℝ) / (n : ℝ)) atTop (nhds ρ) := by
  have hlo : Tendsto (fun n : ℕ ↦ ρ - 1 / (n : ℝ)) atTop (nhds ρ) := by
    simpa using (tendsto_const_nhds (x := ρ)).sub
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop (tendsto_natCast_atTop_atTop (R := ℝ)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (0 : ℝ) < n := by positivity
    rw [le_div_iff₀ hn0, show (ρ - 1 / (n : ℝ)) * (n : ℝ) = ρ * (n : ℝ) - 1 by
      field_simp [hn0.ne']]
    linarith [Nat.lt_floor_add_one (ρ * (n : ℝ))]
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (0 : ℝ) < n := by positivity
    exact (div_le_iff₀ hn0).mpr (Nat.floor_le (mul_nonneg hρ hn0.le))

private lemma asymptoticHammingRate_le_one_sub_qaryEntropyBase_of_lt_eliasWeight {q : ℕ}
    {δ ω : ℝ} (hq : 2 ≤ q) (hδ0 : 0 < δ) (hδ1 : δ < 1 - (q : ℝ)⁻¹)
    (hω0 : 0 ≤ ω) (hω : ω < eliasWeight q δ) :
    asymptoticHammingRate q δ ≤ 1 - Real.qaryEntropyBase q ω := by
  set θ : ℝ := 1 - (q : ℝ)⁻¹
  have hq1 : (1 : ℝ) < q := by exact_mod_cast (by omega : 1 < q)
  have hθ_pos : 0 < θ := by linarith
  have hθ_sub : 0 < θ - δ := sub_pos.mpr hδ1
  have hsqrt_pos : 0 < Real.sqrt (θ * (θ - δ)) := Real.sqrt_pos.mpr (mul_pos hθ_pos hθ_sub)
  have hsqrt_lt : Real.sqrt (θ * (θ - δ)) < θ - ω := by rw [eliasWeight_def] at hω; linarith
  have hω_lt_θ : ω < θ := by linarith
  set Δ : ℝ := ω ^ 2 - 2 * θ * ω + θ * δ
  have hΔ_pos : 0 < Δ := by
    have hsq : θ * (θ - δ) < (θ - ω) ^ 2 := by
      have h1 := mul_lt_mul'' hsqrt_lt hsqrt_lt hsqrt_pos.le hsqrt_pos.le
      rwa [Real.mul_self_sqrt (mul_pos hθ_pos hθ_sub).le, ← sq] at h1
    dsimp [Δ]; linarith [show (θ - ω) ^ 2 = ω ^ 2 - 2 * θ * ω + θ ^ 2 by ring]
  let wn : ℕ → ℕ := fun n ↦ ⌊ω * (n : ℝ)⌋₊
  let dn : ℕ → ℕ := fun n ↦ ⌊δ * (n : ℝ)⌋₊
  let Dn : ℕ → ℝ := fun n ↦
    (wn n : ℝ) ^ 2 - 2 * θ * (n : ℝ) * (wn n : ℝ) + θ * (n : ℝ) * (dn n : ℝ)
  have hwn_tendsto : Tendsto (fun n : ℕ ↦ (wn n : ℝ) / (n : ℝ)) atTop (nhds ω) :=
    tendsto_floor_mul_div_aux hω0
  have hdn_tendsto : Tendsto (fun n : ℕ ↦ (dn n : ℝ) / (n : ℝ)) atTop (nhds δ) :=
    tendsto_floor_mul_div_aux hδ0.le
  have hDn_tendsto : Tendsto (fun n : ℕ ↦ ((wn n : ℝ) / n) ^ 2 -
      2 * θ * ((wn n : ℝ) / n) + θ * ((dn n : ℝ) / n)) atTop (nhds Δ) := by
    dsimp [Δ]
    exact ((hwn_tendsto.pow 2).sub (tendsto_const_nhds.mul hwn_tendsto)).add
      (tendsto_const_nhds.mul hdn_tendsto)
  have hP_tendsto : Tendsto (fun n : ℕ ↦ (θ * ((dn n : ℝ) / n)) /
      (((wn n : ℝ) / n) ^ 2 - 2 * θ * ((wn n : ℝ) / n) + θ * ((dn n : ℝ) / n)))
      atTop (nhds (θ * δ / Δ)) :=
    (tendsto_const_nhds.mul hdn_tendsto).div hDn_tendsto hΔ_pos.ne'
  have hP_pos_lim : 0 < θ * δ / Δ := div_pos (mul_pos hθ_pos hδ0) hΔ_pos
  have hlogP_tendsto : Tendsto (fun n : ℕ ↦ Real.logb q ((θ * ((dn n : ℝ) / n)) /
      (((wn n : ℝ) / n) ^ 2 - 2 * θ * ((wn n : ℝ) / n) + θ * ((dn n : ℝ) / n))) / (n : ℝ))
      atTop (nhds 0) := by
    have hlog := (Real.continuousAt_logb (b := (q : ℝ)) hP_pos_lim.ne').tendsto.comp hP_tendsto
    simpa using hlog.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ))
  have hV_tendsto : Tendsto (fun n : ℕ ↦ Real.logb q (hammingBallVolume q n (wn n)) / (n : ℝ))
      atTop (nhds (Real.qaryEntropyBase q ω)) := by
    simpa [wn, one_div] using tendsto_logb_hammingBallVolume_div hq ⟨hω0, by
      rw [one_div]; exact hω_lt_θ.le⟩
  have hRHS_tendsto : Tendsto (fun n : ℕ ↦
      Real.logb q ((θ * ((dn n : ℝ) / n)) /
        (((wn n : ℝ) / n) ^ 2 - 2 * θ * ((wn n : ℝ) / n) + θ * ((dn n : ℝ) / n))) / (n : ℝ) +
      (1 - Real.logb q (hammingBallVolume q n (wn n)) / (n : ℝ)))
      atTop (nhds (1 - Real.qaryEntropyBase q ω)) := by
    simpa [zero_add] using hlogP_tendsto.add (tendsto_const_nhds.sub hV_tendsto)
  have hDn_ev : ∀ᶠ n : ℕ in atTop, 0 < ((wn n : ℝ) / n) ^ 2 -
      2 * θ * ((wn n : ℝ) / n) + θ * ((dn n : ℝ) / n) :=
    hDn_tendsto.eventually (lt_mem_nhds hΔ_pos)
  have hdn_ev : ∀ᶠ n : ℕ in atTop, 0 < (dn n : ℝ) / n :=
    hdn_tendsto.eventually (lt_mem_nhds hδ0)
  have hle_ev : ∀ᶠ n : ℕ in atTop,
      Real.logb q (maxHammingCodeCard q n (dn n)) / (n : ℝ) ≤
        Real.logb q ((θ * ((dn n : ℝ) / n)) /
          (((wn n : ℝ) / n) ^ 2 - 2 * θ * ((wn n : ℝ) / n) + θ * ((dn n : ℝ) / n))) / (n : ℝ) +
        (1 - Real.logb q (hammingBallVolume q n (wn n)) / (n : ℝ)) := by
    filter_upwards [eventually_ge_atTop 1, hDn_ev, hdn_ev] with n hn hD_pos hd_pos
    have hn0 : (0 : ℝ) < n := by positivity
    have hwr : (wn n : ℝ) ≤ θ * (n : ℝ) :=
      (Nat.floor_le (mul_nonneg hω0 hn0.le)).trans (mul_le_mul_of_nonneg_right hω_lt_θ.le hn0.le)
    have hDn_eq : Dn n = (n : ℝ) ^ 2 *
        (((wn n : ℝ) / n) ^ 2 - 2 * θ * ((wn n : ℝ) / n) + θ * ((dn n : ℝ) / n)) := by
      dsimp [Dn]; field_simp [hn0.ne']
    have hDn_pos : 0 < Dn n := by rw [hDn_eq]; exact mul_pos (by positivity) hD_pos
    have helias := maxHammingCodeCard_elias_le (q := q) (n := n) (d := dn n) (w := wn n)
      (by omega) (by omega) hwr hDn_pos
    have hP_eq : (θ * (n : ℝ) * (dn n : ℝ)) / Dn n =
        (θ * ((dn n : ℝ) / n)) /
          (((wn n : ℝ) / n) ^ 2 - 2 * θ * ((wn n : ℝ) / n) + θ * ((dn n : ℝ) / n)) := by
      rw [hDn_eq, show θ * (n : ℝ) * (dn n : ℝ) = (n : ℝ) ^ 2 * (θ * ((dn n : ℝ) / n)) by
        field_simp [hn0.ne']]
      exact mul_div_mul_left _ _ (by positivity)
    rw [hP_eq] at helias
    have hP_pos : 0 < (θ * ((dn n : ℝ) / n)) /
        (((wn n : ℝ) / n) ^ 2 - 2 * θ * ((wn n : ℝ) / n) + θ * ((dn n : ℝ) / n)) :=
      div_pos (mul_pos hθ_pos hd_pos) hD_pos
    have hV_pos : (0 : ℝ) < hammingBallVolume q n (wn n) :=
      Nat.cast_pos.mpr (hammingBallVolume_pos q n (wn n))
    have hA_pos : (0 : ℝ) < maxHammingCodeCard q n (dn n) :=
      Nat.cast_pos.mpr (maxHammingCodeCard_pos (by omega) n (dn n))
    have hlog := Real.logb_le_logb_of_le hq1 hA_pos helias
    rw [Real.logb_mul hP_pos.ne' (div_pos (by positivity) hV_pos).ne',
      Real.logb_div (by positivity) hV_pos.ne', Real.logb_pow,
      Real.logb_self_eq_one hq1, mul_one] at hlog
    rw [div_le_iff₀ hn0]
    nlinarith [div_mul_cancel₀ (Real.logb q ((θ * ((dn n : ℝ) / n)) /
      (((wn n : ℝ) / n) ^ 2 - 2 * θ * ((wn n : ℝ) / n) + θ * ((dn n : ℝ) / n)))) hn0.ne',
      div_mul_cancel₀ (Real.logb q (hammingBallVolume q n (wn n))) hn0.ne']
  rw [asymptoticHammingRate_def]
  calc liminf (fun n : ℕ ↦ Real.logb q (maxHammingCodeCard q n (dn n)) / (n : ℝ)) atTop
      ≤ liminf (fun n : ℕ ↦
          Real.logb q ((θ * ((dn n : ℝ) / n)) /
            (((wn n : ℝ) / n) ^ 2 - 2 * θ * ((wn n : ℝ) / n) + θ * ((dn n : ℝ) / n))) / (n : ℝ) +
          (1 - Real.logb q (hammingBallVolume q n (wn n)) / (n : ℝ))) atTop :=
        liminf_le_liminf hle_ev (isBoundedUnder_ge_hammingRateSeq hq δ)
          hRHS_tendsto.isCoboundedUnder_ge
    _ = 1 - Real.qaryEntropyBase q ω := hRHS_tendsto.liminf_eq

/-- **Asymptotic Elias Bound**: for every alphabet size `2 ≤ q` and normalized distance
`0 ≤ δ < 1 - q⁻¹`,
`asymptoticHammingRate q δ ≤ 1 - H_q(θ - √(θ(θ - δ)))` where `θ = 1 - q⁻¹`. -/
theorem asymptoticHammingRate_le_elias {q : ℕ} {δ : ℝ} (hq : 2 ≤ q) (hδ0 : 0 ≤ δ)
    (hδ1 : δ < 1 - (q : ℝ)⁻¹) :
    asymptoticHammingRate q δ ≤ eliasRateBound q δ := by
  rcases eq_or_lt_of_le hδ0 with rfl | hδ_pos
  · rw [eliasRateBound_zero (by omega)]; exact asymptoticHammingRate_le_one hq 0
  · set ω₀ : ℝ := eliasWeight q δ
    have hθ_pos : 0 < 1 - (q : ℝ)⁻¹ := by linarith
    have hω₀_pos : 0 < ω₀ := by
      dsimp [ω₀]; rw [eliasWeight_def, sub_pos, Real.sqrt_lt' hθ_pos]; nlinarith
    have hseq : Tendsto (fun k : ℕ ↦ ω₀ * (1 - 1 / ((k : ℝ) + 2))) atTop (nhds ω₀) := by
      have h1 : Tendsto (fun k : ℕ ↦ 1 - 1 / ((k : ℝ) + 2)) atTop (nhds (1 - 0)) :=
        tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop
          ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds))
      simpa using (tendsto_const_nhds (x := ω₀)).mul h1
    have hH_seq : Tendsto (fun k : ℕ ↦ 1 - Real.qaryEntropyBase q (ω₀ * (1 - 1 / ((k : ℝ) + 2))))
        atTop (nhds (eliasRateBound q δ)) :=
      tendsto_const_nhds.sub (((Real.qaryEntropyBase_continuous q).continuousAt.tendsto).comp hseq)
    refine ge_of_tendsto hH_seq (Eventually.of_forall fun k ↦ ?_)
    have hk_pos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    have hfrac_pos : 0 < 1 / ((k : ℝ) + 2) := by positivity
    have hfrac_lt : 1 / ((k : ℝ) + 2) < 1 := (div_lt_one hk_pos).mpr (by linarith)
    exact asymptoticHammingRate_le_one_sub_qaryEntropyBase_of_lt_eliasWeight hq hδ_pos hδ1
      (mul_nonneg hω₀_pos.le (by linarith)) (mul_lt_of_lt_one_right hω₀_pos (by linarith))

/-- **Plotkin Zero-Rate Regime**: for every `2 ≤ q` and `1 - q⁻¹ ≤ δ`, the asymptotic Hamming
coding rate vanishes: `asymptoticHammingRate q δ = 0`. -/
theorem asymptoticHammingRate_eq_zero_of_ge {q : ℕ} {δ : ℝ} (hq : 2 ≤ q)
    (hδ : 1 - (q : ℝ)⁻¹ ≤ δ) :
    asymptoticHammingRate q δ = 0 := by
  refine le_antisymm ?_ (asymptoticHammingRate_nonneg hq δ)
  set θ : ℝ := 1 - (q : ℝ)⁻¹
  have hq0 : (0 : ℝ) < q := by positivity
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hinv_le : (q : ℝ)⁻¹ ≤ 1 / 2 := by rw [inv_le_iff_one_le_mul₀ hq0]; linarith
  have hθ_pos : 0 < θ := by dsimp [θ]; linarith
  have hseq : Tendsto (fun k : ℕ ↦ θ * (1 - 1 / ((k : ℝ) + 2))) atTop (nhds θ) := by
    have h1 : Tendsto (fun k : ℕ ↦ 1 - 1 / ((k : ℝ) + 2)) atTop (nhds (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop
        ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds))
    simpa using (tendsto_const_nhds (x := θ)).mul h1
  have hcont_elias : Continuous (eliasRateBound q) := by
    unfold eliasRateBound eliasWeight; fun_prop
  have hlim : Tendsto (fun k : ℕ ↦ eliasRateBound q (θ * (1 - 1 / ((k : ℝ) + 2))))
      atTop (nhds 0) := by
    have hlim' : Tendsto ((eliasRateBound q) ∘ (fun k : ℕ ↦ θ * (1 - 1 / ((k : ℝ) + 2))))
        atTop (nhds (eliasRateBound q θ)) := (hcont_elias.tendsto θ).comp hseq
    dsimp [θ] at hlim'; rwa [eliasRateBound_one_sub_inv hq] at hlim'
  refine ge_of_tendsto hlim (Eventually.of_forall fun k ↦ ?_)
  have hk_pos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
  have hfrac_pos : 0 < 1 / ((k : ℝ) + 2) := by positivity
  have hfrac_lt : 1 / ((k : ℝ) + 2) < 1 := (div_lt_one hk_pos).mpr (by linarith)
  have hδk_nonneg : 0 ≤ θ * (1 - 1 / ((k : ℝ) + 2)) := mul_nonneg hθ_pos.le (by linarith)
  have hδk_lt : θ * (1 - 1 / ((k : ℝ) + 2)) < θ := mul_lt_of_lt_one_right hθ_pos (by linarith)
  exact (asymptoticHammingRate_anti hq (hδk_lt.le.trans hδ)).trans
    (asymptoticHammingRate_le_elias hq hδk_nonneg hδk_lt)

end AsymptoticEliasBound

end InformationTheory
