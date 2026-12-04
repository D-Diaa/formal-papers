/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.SemigroupMultiplier.WhitneyPartition

/-!
# Stein's Atomic Decomposition from the Grand Maximal Function

This module constructs the constructive atomic decomposition of functions `g ∈ L¹(μ)` whose
grand maximal function `grandMaximalOp μ α g` lies in `L¹(μ)`, on any Borel-regular polynomial
doubling metric measure space `(Y, dist, μ)` of infinite total measure `μ univ = ⊤`.

Following Stein's Whitney level-set construction (Stein 1993, Ch. III §2.2; Dziubański–Preisner
2017, §5), for each integer level `k : ℤ` we take the Whitney partition of unity `W k` on the open
level set `Ω_k = {x | 2^k < grandMaximalOp μ α g x}` and form the cross-level Calderón–Zygmund
building blocks `A_{k, i}` supported in `ball x_{k, i} (15 * r_{k, i})`. These satisfy:
* exact cancellation `∫ A_{k, i} ∂μ = 0`,
* uniform `L^∞` bound `‖A_{k, i}‖_∞ ≤ C_blk * 2^k`,
* pointwise a.e. absolute domination `∑' (k, i), ‖A_{k, i} y‖ₑ ≤ C_dom * grandMaximalOp μ α g y`,
* exact telescoping `∑' (k, i), A_{k, i} y = g y` for `μ`-a.e. `y`,
* simultaneous convergence in `L¹(μ)`, and in `L²(μ)` whenever `grandMaximalOp μ α g ∈ L²(μ)`.

## Main results

* `MeasureTheory.exists_atomicDecomp_of_grandMaximal`: constructive `(μ, 1)`-atomic decomposition
  of any `g ∈ L¹(μ)` with `∫⁻ grandMaximalOp μ α g ∂μ < ⊤`, with simultaneous `μ`-a.e., `L¹(μ)`,
  and (when `grandMaximalOp μ α g ∈ L²(μ)`) `L²(μ)` convergence.

## References

* E. M. Stein, *Harmonic Analysis*, Ch. III §2.2.
* J. Dziubański and M. Preisner (2017), *Hardy spaces for semigroups with Gaussian bounds*, §5.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace MeasureTheory

section DyadicHelpers

/-- Dyadic geometric series bound in `ℝ≥0∞`:
`∑' k : ℤ, (if ofReal (2^k) < t then ofReal (2^k) else 0) ≤ 2 * t`. -/
private lemma tsum_zpow_two_lt_le (t : ℝ≥0∞) :
    (∑' k : ℤ, if ENNReal.ofReal ((2 : ℝ) ^ k) < t then ENNReal.ofReal ((2 : ℝ) ^ k) else 0) ≤
      2 * t := by
  rcases eq_or_ne t 0 with rfl | ht0
  · simp
  rcases eq_or_ne t ⊤ with rfl | htt
  · rw [ENNReal.mul_top (by norm_num)]; exact le_top
  set x : ℝ := t.toReal
  have hx_pos : 0 < x := ENNReal.toReal_pos ht0 htt
  have htx : ENNReal.ofReal x = t := ENNReal.ofReal_toReal htt
  set K : ℤ := ⌊Real.log x / Real.log 2⌋
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hK_le : (2 : ℝ) ^ K ≤ x := by
    have h1 : (K : ℝ) ≤ Real.log x / Real.log 2 := Int.floor_le _
    have h2 : (K : ℝ) * Real.log 2 ≤ Real.log x := (le_div_iff₀ hlog2).mp h1
    calc (2 : ℝ) ^ K = (2 : ℝ) ^ (K : ℝ) := (Real.rpow_intCast 2 K).symm
      _ = Real.exp (Real.log 2 * (K : ℝ)) := Real.rpow_def_of_pos two_pos _
      _ ≤ Real.exp (Real.log x) := Real.exp_le_exp.mpr (by linarith)
      _ = x := Real.exp_log hx_pos
  have hx_lt : x < (2 : ℝ) ^ (K + 1) := by
    have h1 : Real.log x / Real.log 2 < (K : ℝ) + 1 := Int.lt_floor_add_one _
    have h2 : Real.log x < ((K : ℝ) + 1) * Real.log 2 := (div_lt_iff₀ hlog2).mp h1
    calc x = Real.exp (Real.log x) := (Real.exp_log hx_pos).symm
      _ < Real.exp (Real.log 2 * ((K : ℝ) + 1)) := Real.exp_lt_exp.mpr (by linarith)
      _ = (2 : ℝ) ^ ((K : ℝ) + 1) := (Real.rpow_def_of_pos two_pos _).symm
      _ = (2 : ℝ) ^ (K + 1) := by rw [← Int.cast_one, ← Int.cast_add, Real.rpow_intCast]
  have hle : ∀ k : ℤ,
      (if ENNReal.ofReal ((2 : ℝ) ^ k) < t then ENNReal.ofReal ((2 : ℝ) ^ k) else 0) ≤
        if k ≤ K then ENNReal.ofReal ((2 : ℝ) ^ k) else 0 := fun k ↦ by
    split_ifs with h1 h2
    · exact le_rfl
    · exfalso
      push Not at h2
      have hk_ge : K + 1 ≤ k := by omega
      have hpow : (2 : ℝ) ^ (K + 1) ≤ (2 : ℝ) ^ k :=
        zpow_le_zpow_right₀ (by norm_num) hk_ge
      have h2' : t ≤ ENNReal.ofReal ((2 : ℝ) ^ k) := by
        rw [← htx]; exact ENNReal.ofReal_le_ofReal (hx_lt.le.trans hpow)
      exact not_lt.mpr h2' h1
    · exact zero_le
    · exact le_rfl
  have hgeom : (∑' k : ℤ, if k ≤ K then ENNReal.ofReal ((2 : ℝ) ^ k) else 0) =
      ENNReal.ofReal (2 * (2 : ℝ) ^ K) := by
    let e : ℕ → ℤ := fun m ↦ K - (m : ℤ)
    have he_inj : Function.Injective e := fun m n hmn ↦ by dsimp only [e] at hmn; omega
    have hbij : (∑' k : ℤ, if k ≤ K then ENNReal.ofReal ((2 : ℝ) ^ k) else 0) =
        ∑' m : ℕ, ENNReal.ofReal ((2 : ℝ) ^ K * (1 / 2 : ℝ) ^ m) := by
      rw [← he_inj.tsum_eq (f := fun k : ℤ ↦ if k ≤ K then ENNReal.ofReal ((2 : ℝ) ^ k) else 0)]
      · refine tsum_congr fun m ↦ ?_
        have hle' : e m ≤ K := by dsimp only [e]; omega
        simp only [hle', ↓reduceIte]
        congr 1
        dsimp only [e]
        rw [zpow_sub₀ two_ne_zero, zpow_natCast, one_div, inv_pow, div_eq_mul_inv]
      · intro k hk
        by_contra hnot
        have hle' : k ≤ K := by
          by_contra hgt; exact hk (by simp only [hgt, ↓reduceIte])
        refine hnot ⟨(K - k).toNat, ?_⟩
        dsimp only [e]; omega
    rw [hbij]
    have hsumm : Summable fun m : ℕ ↦ (1 / 2 : ℝ) ^ m :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    have hsum_r : ∑' m : ℕ, (2 : ℝ) ^ K * (1 / 2 : ℝ) ^ m = 2 * (2 : ℝ) ^ K := by
      rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      norm_num; ring
    rw [← hsum_r, ENNReal.ofReal_tsum_of_nonneg (fun m ↦ by positivity) (hsumm.mul_left _)]
  calc (∑' k : ℤ, if ENNReal.ofReal ((2 : ℝ) ^ k) < t then ENNReal.ofReal ((2 : ℝ) ^ k) else 0)
    _ ≤ ∑' k : ℤ, if k ≤ K then ENNReal.ofReal ((2 : ℝ) ^ k) else 0 := tsum_le_tsum hle
    _ = ENNReal.ofReal (2 * (2 : ℝ) ^ K) := hgeom
    _ ≤ ENNReal.ofReal (2 * x) := ENNReal.ofReal_le_ofReal (by linarith)
    _ = 2 * t := by rw [ENNReal.ofReal_mul two_pos.le, ENNReal.ofReal_ofNat, htx]

/-- If `f : ℤ → ℂ` is summable, then `∑' k : ℤ, f k` is the limit of symmetric partial sums
`∑ k ∈ Finset.Ico (-(M : ℤ)) (N : ℤ), f k` as `M, N → ∞`. Here we state the special case with
a fixed upper cutoff `N₀` when `f k = 0` for all `k ≥ N₀`. -/
private lemma tsum_int_eq_limit_of_zero_above {f : ℤ → ℂ} (hsumm : Summable f) {N₀ : ℤ}
    (hzero : ∀ k : ℤ, N₀ ≤ k → f k = 0) {L : ℂ}
    (hlim : Tendsto (fun M : ℕ ↦ ∑ k ∈ Finset.Ico (N₀ - (M : ℤ)) N₀, f k) atTop (𝓝 L)) :
    ∑' k : ℤ, f k = L := by
  have hhas : HasSum f (∑' k : ℤ, f k) := hsumm.hasSum
  have hsub : Tendsto (fun M : ℕ ↦ ∑ k ∈ Finset.Ico (N₀ - (M : ℤ)) N₀, f k) atTop
      (𝓝 (∑' k : ℤ, f k)) := by
    have ht : Tendsto (fun M : ℕ ↦ Finset.Ico (N₀ - (M : ℤ)) (N₀ + (M : ℤ))) atTop atTop := by
      rw [Filter.tendsto_atTop_atTop]
      intro s
      obtain ⟨B, hB⟩ := s.bddAbove
      by_cases hs : s.Nonempty
      · set M₀ : ℕ := max (N₀ - s.min' hs).toNat (s.max' hs - N₀ + 1).toNat
        refine ⟨M₀, fun M hM k hk ↦ Finset.mem_Ico.mpr ?_⟩
        have hmin := Finset.min'_le s k hk
        have hmax := Finset.le_max' s k hk
        have h1 : (N₀ - s.min' hs).toNat ≤ M := (le_max_left _ _).trans hM
        have h2 : (s.max' hs - N₀ + 1).toNat ≤ M := (le_max_right _ _).trans hM
        constructor <;> omega
      · rw [Finset.not_nonempty_iff_eq_empty] at hs
        exact ⟨0, fun _ _ ↦ by simp [hs]⟩
    have hcomp := hhas.comp ht
    refine hcomp.congr fun M ↦ ?_
    refine (Finset.sum_subset (Finset.Ico_subset_Ico_right (by omega)) fun k hk hnot ↦ ?_).symm
    rw [Finset.mem_Ico] at hk hnot
    exact hzero k (by omega)
  exact tendsto_nhds_unique hsub hlim

private lemma integral_complex_ofReal {Y : Type*} [MeasurableSpace Y] {μ : Measure Y}
    (f : Y → ℝ) : ∫ x, Complex.ofReal (f x) ∂μ = Complex.ofReal (∫ x, f x ∂μ) :=
  integral_ofReal

end DyadicHelpers

section SteinAtomicDecomposition

variable {Y : Type*} [PseudoMetricSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
variable {μ : Measure Y}

/-- **Stein's constructive atomic decomposition from the grand maximal function**:
on a Borel-regular polynomial doubling space `(Y, dist, μ)` of infinite total measure
`μ univ = ⊤`, for every `α ∈ (0, 1]` there exist constants `C_at, C_dom > 0` (depending only on
`d, C_d`) such that every `g ∈ L¹(μ)` with `∫⁻ grandMaximalOp μ α g ∂μ < ⊤` admits a
`(μ, 1)`-atomic decomposition `g = ∑' n, lam n • a n` satisfying:
1. each `a n` is supported in `ball (z n) (R n)` (`R n > 0`), `Integrable (a n) μ`,
   `eLpNorm (a n) ∞ μ ≤ (μ (ball (z n) (R n)))⁻¹`, and `∫ y, a n y ∂μ = 0`;
2. `∑' n, ‖lam n‖ₑ ≤ ENNReal.ofReal C_at * ∫⁻ x, grandMaximalOp μ α g x ∂μ`;
3. `∀ᵐ y ∂μ, ∑' n, ‖lam n • a n y‖ₑ ≤ ENNReal.ofReal C_dom * grandMaximalOp μ α g y`;
4. `∀ᵐ y ∂μ, HasSum (fun n ↦ lam n • a n y) (g y)`;
5. `L¹(μ)` convergence of the partial sums to `g`;
6. `L²(μ)` convergence of the partial sums to `g` whenever `∫⁻ grandMaximalOp μ α g ^ 2 < ⊤`. -/
public theorem exists_atomicDecomp_of_grandMaximal [IsBorelRegularMetricMeasure μ]
    {d C_d α : ℝ} (hD : IsPolyDoublingMeasure μ d C_d)
    (hBall : ∀ x : Y, ∀ r > 0, 0 < μ (ball x r) ∧ μ (ball x r) < ⊤)
    (hInf : μ (univ : Set Y) = ⊤) (hα_pos : 0 < α) (hα_le1 : α ≤ 1) :
    ∃ C_at C_dom : ℝ, 0 < C_at ∧ 0 < C_dom ∧
      ∀ {g : Y → ℂ}, Integrable g μ → ∫⁻ x, grandMaximalOp μ α g x ∂μ < ⊤ →
        ∃ (lam : ℕ → ℂ) (a : ℕ → Y → ℂ) (z : ℕ → Y) (R : ℕ → ℝ),
          (∀ n, 0 < R n) ∧
          (∀ n, Integrable (a n) μ) ∧
          (∀ n, ∀ y, y ∉ ball (z n) (R n) → a n y = 0) ∧
          (∀ n, eLpNorm (a n) ∞ μ ≤ (μ (ball (z n) (R n)))⁻¹) ∧
          (∀ n, ∫ y, a n y ∂μ = 0) ∧
          (∑' n, ‖lam n‖ₑ ≤ ENNReal.ofReal C_at * ∫⁻ x, grandMaximalOp μ α g x ∂μ) ∧
          (∀ᵐ y ∂μ, ∑' n, ‖lam n • a n y‖ₑ ≤ ENNReal.ofReal C_dom * grandMaximalOp μ α g y) ∧
          (∀ᵐ y ∂μ, HasSum (fun n ↦ lam n • a n y) (g y)) ∧
          Tendsto (fun N ↦ eLpNorm (fun y ↦ g y - ∑ n ∈ Finset.range N, lam n • a n y) 1 μ)
            atTop (𝓝 0) ∧
          (∫⁻ x, grandMaximalOp μ α g x ^ (2 : ℝ) ∂μ < ⊤ →
            Tendsto (fun N ↦ eLpNorm (fun y ↦ g y - ∑ n ∈ Finset.range N, lam n • a n y) 2 μ)
              atTop (𝓝 0)) := by
  classical
  have hd_pos : 0 < d := hD.dim_pos
  have hCd_pos : 0 < C_d := hD.const_pos
  have hY_ne : Nonempty Y := by
    by_contra h
    rw [not_nonempty_iff] at h
    have h0 : μ (univ : Set Y) = 0 := by rw [Set.univ_eq_empty_iff.mpr h, measure_empty]
    exact ENNReal.zero_ne_top (h0.symm.trans hInf)
  obtain ⟨y_base⟩ := hY_ne
  set N_ov : ℕ := Nat.ceil (C_d * (50 : ℝ) ^ d) + 1
  set N_cr : ℕ := Nat.ceil (C_d * (76 : ℝ) ^ d)
  have hN_ov_pos : 0 < (N_ov : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
  set C₀ : ℝ := 2 * C_d * (2 : ℝ) ^ d
  have hC₀_pos : 0 < C₀ := by
    have : 0 < (2 : ℝ) ^ d := Real.rpow_pos_of_pos two_pos d; positivity
  set C_c : ℝ := (N_ov : ℝ) * (C_d * (15 / 2 : ℝ) ^ d) * (15 * (1 + 6 * (N_ov : ℝ)))
  have hC_c_pos : 0 < C_c := by
    have : 0 < (15 / 2 : ℝ) ^ d := Real.rpow_pos_of_pos (by norm_num) d; positivity
  set C_blk : ℝ := 2 * C₀ + C_c + 10 * (N_ov : ℝ) * C_c
  have hC_blk_pos : 0 < C_blk := by positivity
  set C_at : ℝ := 2 * C_blk * C_d * (30 : ℝ) ^ d
  have hC_at_pos : 0 < C_at := by
    have : 0 < (30 : ℝ) ^ d := Real.rpow_pos_of_pos (by norm_num) d; positivity
  set C_dom : ℝ := 2 * ((N_ov : ℝ) + (N_ov : ℝ) * (N_cr : ℝ)) * C_blk
  have hC_dom_pos : 0 < C_dom := by positivity
  refine ⟨C_at, C_dom, hC_at_pos, hC_dom_pos, fun {g} hg hG_fin ↦ ?_⟩
  set G : Y → ℝ≥0∞ := grandMaximalOp μ α g
  have hG_meas : Measurable G := measurable_grandMaximalOp μ α g
  -- Level sets `Ω k = {x | 2^k < G x}` and their Whitney partitions `W k`
  set Ω : ℤ → Set Y := fun k ↦ {x : Y | ENNReal.ofReal ((2 : ℝ) ^ k) < G x}
  have hΩ_open : ∀ k : ℤ, IsOpen (Ω k) := fun k ↦ isOpen_lt_grandMaximalOp μ α g _
  have hΩ_meas : ∀ k : ℤ, MeasurableSet (Ω k) := fun k ↦ (hΩ_open k).measurableSet
  have hΩ_mono : ∀ k : ℤ, Ω (k + 1) ⊆ Ω k := fun k x hx ↦ by
    change ENNReal.ofReal ((2 : ℝ) ^ k) < G x
    have hlt : (2 : ℝ) ^ k < (2 : ℝ) ^ (k + 1) := by
      rw [zpow_add_one₀ two_ne_zero]; linarith [zpow_pos (by norm_num : (0 : ℝ) < 2) k]
    have hlt' : ENNReal.ofReal ((2 : ℝ) ^ k) < ENNReal.ofReal ((2 : ℝ) ^ (k + 1)) :=
      (ENNReal.ofReal_lt_ofReal_iff (zpow_pos two_pos (k + 1))).mpr hlt
    exact lt_trans hlt' hx
  have hΩ_lt_top : ∀ k : ℤ, μ (Ω k) < ⊤ := fun k ↦ by
    have hpow_pos : 0 < (2 : ℝ) ^ k := zpow_pos two_pos k
    have hmarkov : ENNReal.ofReal ((2 : ℝ) ^ k) * μ (Ω k) ≤ ∫⁻ x, G x ∂μ := by
      calc ENNReal.ofReal ((2 : ℝ) ^ k) * μ (Ω k)
        _ = ∫⁻ _ in Ω k, ENNReal.ofReal ((2 : ℝ) ^ k) ∂μ := (setLIntegral_const _ _).symm
        _ ≤ ∫⁻ x in Ω k, G x ∂μ := setLIntegral_mono_ae' (hΩ_meas k) (.of_forall fun x hx ↦ hx.le)
        _ ≤ ∫⁻ x, G x ∂μ := setLIntegral_le_lintegral _ _
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hpow_pos).ne'] at hmarkov
    exact hG_fin.ne (top_unique hmarkov)
  have hΩc_ne : ∀ k : ℤ, (Ω k)ᶜ.Nonempty := fun k ↦ by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty, compl_empty_iff] at hemp
    exact (hΩ_lt_top k).ne (by rw [hemp, hInf])
  choose W hW_ov using fun k : ℤ ↦ exists_whitneyPartition hD hBall (hΩ_open k) (hΩc_ne k)
  -- Helper: integrability of `g * φ`
  have hint_gφ : ∀ (k : ℤ) (i : (W k).S),
      Integrable (fun y ↦ Complex.ofReal ((W k).φ i y) * g y) μ := fun k i ↦
    hg.bdd_mul (c := 1)
      (Complex.continuous_ofReal.measurable.comp ((W k).measurable_φ i)).aestronglyMeasurable
      (.of_forall fun y ↦ by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ((W k).φ_nonneg i y)]
        exact (W k).φ_le_one i y)
  -- Local averages `c k i` and cross-level correction constants `c_cross k i j`
  let c : ∀ k : ℤ, (W k).S → ℂ := fun k i ↦
    (Complex.ofReal (∫ y, (W k).φ i y ∂μ))⁻¹ * ∫ y, Complex.ofReal ((W k).φ i y) * g y ∂μ
  let c_cross : ∀ k : ℤ, (W k).S → (W (k + 1)).S → ℂ := fun k i j ↦
    (Complex.ofReal (∫ y, (W (k + 1)).φ j y ∂μ))⁻¹ *
      ∫ y, (g y - c (k + 1) j) * Complex.ofReal ((W (k + 1)).φ j y * (W k).φ i y) ∂μ
  -- Uniform bound `‖c k i‖ ≤ C_c * 2^k`
  have hc_bdd : ∀ (k : ℤ) (i : (W k).S), ‖c k i‖ ≤ C_c * (2 : ℝ) ^ k := fun k i ↦ by
    have hri := (W k).r_pos i.1 ((W k).subset i.2)
    have hvol_pos : 0 < (μ (ball i.1 (15 * (W k).r i.1))).toReal :=
      ENNReal.toReal_pos (hBall i.1 (15 * (W k).r i.1) (by positivity)).1.ne'
        (hBall i.1 (15 * (W k).r i.1) (by positivity)).2.ne
    have hM_pos : 0 < 15 * (1 + 6 * (N_ov : ℝ)) := by positivity
    obtain ⟨z₀, hz₀_ball, hz₀_compl⟩ := (W k).fifteen_ball_meets_compl i
    have hG_z₀ : G z₀ ≤ ENNReal.ofReal ((2 : ℝ) ^ k) := not_lt.mp hz₀_compl
    have hbump := (W k).isHolderBump_φ hα_pos hα_le1 hBall i
    rw [hW_ov k] at hbump
    set scale : ℝ := (μ (ball i.1 (15 * (W k).r i.1))).toReal * (15 * (1 + 6 * (N_ov : ℝ)))
    have hscale_pos : 0 < scale := mul_pos hvol_pos hM_pos
    have hle_G : ‖∫ y, Complex.ofReal (scale⁻¹ * (W k).φ i y) * g y ∂μ‖ₑ ≤
        ENNReal.ofReal ((2 : ℝ) ^ k) :=
      (le_grandMaximalOp μ α g (by positivity) hz₀_ball hbump).trans hG_z₀
    have hint_eq : ∫ y, Complex.ofReal (scale⁻¹ * (W k).φ i y) * g y ∂μ =
        Complex.ofReal scale⁻¹ * ∫ y, Complex.ofReal ((W k).φ i y) * g y ∂μ := by
      rw [← integral_const_mul]
      refine integral_congr_ae (.of_forall fun y ↦ ?_)
      dsimp only; rw [Complex.ofReal_mul, mul_assoc]
    rw [hint_eq, eNorm_mul, ← ofReal_norm, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hscale_pos), ← ofReal_norm,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr hscale_pos.le)] at hle_G
    have hnum : ‖∫ y, Complex.ofReal ((W k).φ i y) * g y ∂μ‖ ≤ scale * (2 : ℝ) ^ k := by
      have h1 := (ENNReal.ofReal_le_ofReal_iff (zpow_pos two_pos k).le).mp hle_G
      calc ‖∫ y, Complex.ofReal ((W k).φ i y) * g y ∂μ‖
        _ = scale * (scale⁻¹ * ‖∫ y, Complex.ofReal ((W k).φ i y) * g y ∂μ‖) := by
          field_simp [hscale_pos.ne']
        _ ≤ scale * (2 : ℝ) ^ k := mul_le_mul_of_nonneg_left h1 hscale_pos.le
    have hden_ge := (W k).integral_φ_ge hD hBall i
    rw [hW_ov k] at hden_ge
    have hden_pos := (W k).integral_φ_pos hD hBall i
    have hK_pos : 0 < C_d * (15 / 2 : ℝ) ^ d :=
      mul_pos hCd_pos (Real.rpow_pos_of_pos (by norm_num) d)
    have hden_inv : (∫ y, (W k).φ i y ∂μ)⁻¹ ≤
        (N_ov : ℝ) * (C_d * (15 / 2 : ℝ) ^ d) * (μ (ball i.1 (15 * (W k).r i.1))).toReal⁻¹ := by
      have h1 := inv_anti₀ (by positivity) hden_ge
      rwa [mul_inv, mul_inv, inv_inv, inv_inv] at h1
    dsimp only [c]
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hden_pos]
    calc (∫ y, (W k).φ i y ∂μ)⁻¹ * ‖∫ y, Complex.ofReal ((W k).φ i y) * g y ∂μ‖
      _ ≤ ((N_ov : ℝ) * (C_d * (15 / 2 : ℝ) ^ d) *
            (μ (ball i.1 (15 * (W k).r i.1))).toReal⁻¹) * (scale * (2 : ℝ) ^ k) :=
        mul_le_mul hden_inv hnum (norm_nonneg _) (by positivity)
      _ = C_c * (2 : ℝ) ^ k := by
        dsimp only [C_c, scale]; field_simp [hvol_pos.ne']
  -- Vanishing of `c_cross k i j` when supports are disjoint
  have hc_cross_zero : ∀ (k : ℤ) (i : (W k).S) (j : (W (k + 1)).S),
      ¬(ball j.1 (3 * (W (k + 1)).r j.1) ∩ ball i.1 (3 * (W k).r i.1)).Nonempty →
        c_cross k i j = 0 := fun k i j hdisj ↦ by
    dsimp only [c_cross]
    have h0 : ∀ y, (W (k + 1)).φ j y * (W k).φ i y = 0 := fun y ↦ by
      by_cases hy : y ∈ ball j.1 (3 * (W (k + 1)).r j.1)
      · have hy' : y ∉ ball i.1 (3 * (W k).r i.1) := fun h ↦ hdisj ⟨y, hy, h⟩
        rw [(W k).φ_eq_zero_of_notMem i y hy', mul_zero]
      · rw [(W (k + 1)).φ_eq_zero_of_notMem j y hy, zero_mul]
    simp [h0]
  -- Uniform bound `‖c_cross k i j‖ ≤ 8 * C_c * 2^k`
  have hc_cross_bdd : ∀ (k : ℤ) (i : (W k).S) (j : (W (k + 1)).S),
      ‖c_cross k i j‖ ≤ 8 * C_c * (2 : ℝ) ^ k := fun k i j ↦ by
    have hrj := (W (k + 1)).r_pos j.1 ((W (k + 1)).subset j.2)
    have hvol_pos : 0 < (μ (ball j.1 (15 * (W (k + 1)).r j.1))).toReal :=
      ENNReal.toReal_pos (hBall j.1 (15 * (W (k + 1)).r j.1) (by positivity)).1.ne'
        (hBall j.1 (15 * (W (k + 1)).r j.1) (by positivity)).2.ne
    have hden_pos := (W (k + 1)).integral_φ_pos hD hBall j
    have hden_ge := (W (k + 1)).integral_φ_ge hD hBall j
    rw [hW_ov (k + 1)] at hden_ge
    have hK_pos : 0 < C_d * (15 / 2 : ℝ) ^ d :=
      mul_pos hCd_pos (Real.rpow_pos_of_pos (by norm_num) d)
    have hden_inv : (∫ y, (W (k + 1)).φ j y ∂μ)⁻¹ ≤
        (N_ov : ℝ) * (C_d * (15 / 2 : ℝ) ^ d) *
          (μ (ball j.1 (15 * (W (k + 1)).r j.1))).toReal⁻¹ := by
      have h1 := inv_anti₀ (by positivity) hden_ge
      rwa [mul_inv, mul_inv, inv_inv, inv_inv] at h1
    have hint1 : Integrable (fun y ↦ g y * Complex.ofReal ((W (k + 1)).φ j y * (W k).φ i y)) μ :=
      (hg.bdd_mul (c := 1)
        (Complex.continuous_ofReal.measurable.comp
          (((W (k + 1)).measurable_φ j).mul ((W k).measurable_φ i))).aestronglyMeasurable
        (.of_forall fun y ↦ by
          simp only [Function.comp_apply, Pi.mul_apply]
          rw [Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (mul_nonneg ((W (k + 1)).φ_nonneg j y) ((W k).φ_nonneg i y))]
          exact (mul_le_mul ((W (k + 1)).φ_le_one j y) ((W k).φ_le_one i y)
            ((W k).φ_nonneg i y) zero_le_one).trans_eq (one_mul 1))).congr
        (.of_forall fun y ↦ mul_comm _ _)
    have hint_prod_real : Integrable (fun y ↦ (W (k + 1)).φ j y * (W k).φ i y) μ :=
      (((W (k + 1)).integrable_φ hBall j).bdd_mul (c := 1)
        ((W k).measurable_φ i).aestronglyMeasurable
        (.of_forall fun y ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg ((W k).φ_nonneg i y)]
          exact (W k).φ_le_one i y)).congr (.of_forall fun y ↦ mul_comm _ _)
    have hint2 : Integrable
        (fun y ↦ c (k + 1) j * Complex.ofReal ((W (k + 1)).φ j y * (W k).φ i y)) μ :=
      (hint_prod_real.ofReal).const_mul (c (k + 1) j)
    have hsplit : ∫ y, (g y - c (k + 1) j) *
          Complex.ofReal ((W (k + 1)).φ j y * (W k).φ i y) ∂μ =
        (∫ y, g y * Complex.ofReal ((W (k + 1)).φ j y * (W k).φ i y) ∂μ) -
          c (k + 1) j * Complex.ofReal (∫ y, (W (k + 1)).φ j y * (W k).φ i y ∂μ) := by
      have hsub_eq : (fun y ↦ (g y - c (k + 1) j) *
            Complex.ofReal ((W (k + 1)).φ j y * (W k).φ i y)) =
          fun y ↦ g y * Complex.ofReal ((W (k + 1)).φ j y * (W k).φ i y) -
            c (k + 1) j * Complex.ofReal ((W (k + 1)).φ j y * (W k).φ i y) := by
        ext y; ring
      rw [hsub_eq, integral_sub hint1 hint2, integral_const_mul, integral_complex_ofReal]
    -- First term via grandMaximalOp at `z₁ ∈ ball j (15 r_j) ∩ (Ω (k+1))ᶜ`
    obtain ⟨z₁, hz₁_ball, hz₁_compl⟩ := (W (k + 1)).fifteen_ball_meets_compl j
    have hG_z₁ : G z₁ ≤ ENNReal.ofReal ((2 : ℝ) ^ (k + 1)) := not_lt.mp hz₁_compl
    have hbump := (W k).isHolderBump_mul_φ (W (k + 1)) hα_pos hα_le1 hBall (hΩ_mono k) j i
    rw [hW_ov k, hW_ov (k + 1), max_self] at hbump
    set scale : ℝ := (μ (ball j.1 (15 * (W (k + 1)).r j.1))).toReal * (45 * (1 + 6 * (N_ov : ℝ)))
    have hscale_pos : 0 < scale := by positivity
    have hle_G : ‖∫ y, Complex.ofReal (scale⁻¹ * ((W (k + 1)).φ j y * (W k).φ i y)) * g y ∂μ‖ₑ ≤
        ENNReal.ofReal ((2 : ℝ) ^ (k + 1)) :=
      (le_grandMaximalOp μ α g (by positivity) hz₁_ball hbump).trans hG_z₁
    have hint_eq : ∫ y, Complex.ofReal (scale⁻¹ * ((W (k + 1)).φ j y * (W k).φ i y)) * g y ∂μ =
        Complex.ofReal scale⁻¹ *
          ∫ y, g y * Complex.ofReal ((W (k + 1)).φ j y * (W k).φ i y) ∂μ := by
      rw [← integral_const_mul]
      refine integral_congr_ae (.of_forall fun y ↦ ?_)
      dsimp only; rw [Complex.ofReal_mul]; ring
    rw [hint_eq, eNorm_mul, ← ofReal_norm, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hscale_pos), ← ofReal_norm,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr hscale_pos.le)] at hle_G
    have hterm1 : ‖∫ y, g y * Complex.ofReal ((W (k + 1)).φ j y * (W k).φ i y) ∂μ‖ ≤
        scale * (2 : ℝ) ^ (k + 1) := by
      have h1 := (ENNReal.ofReal_le_ofReal_iff (zpow_pos two_pos (k + 1)).le).mp hle_G
      calc ‖∫ y, g y * Complex.ofReal ((W (k + 1)).φ j y * (W k).φ i y) ∂μ‖
        _ = scale * (scale⁻¹ *
              ‖∫ y, g y * Complex.ofReal ((W (k + 1)).φ j y * (W k).φ i y) ∂μ‖) := by
          field_simp [hscale_pos.ne']
        _ ≤ scale * (2 : ℝ) ^ (k + 1) := mul_le_mul_of_nonneg_left h1 hscale_pos.le
    have hint_prod_le : 0 ≤ ∫ y, (W (k + 1)).φ j y * (W k).φ i y ∂μ ∧
        ∫ y, (W (k + 1)).φ j y * (W k).φ i y ∂μ ≤ ∫ y, (W (k + 1)).φ j y ∂μ := by
      refine ⟨integral_nonneg fun y ↦ mul_nonneg ((W (k + 1)).φ_nonneg j y) ((W k).φ_nonneg i y),
        integral_mono hint_prod_real ((W (k + 1)).integrable_φ hBall j) fun y ↦ ?_⟩
      exact mul_le_of_le_one_right ((W (k + 1)).φ_nonneg j y) ((W k).φ_le_one i y)
    dsimp only [c_cross]
    rw [hsplit, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hden_pos]
    have hpow_succ : (2 : ℝ) ^ (k + 1) = 2 * (2 : ℝ) ^ k := by
      rw [zpow_add_one₀ two_ne_zero]; ring
    calc (∫ y, (W (k + 1)).φ j y ∂μ)⁻¹ *
          ‖(∫ y, g y * Complex.ofReal ((W (k + 1)).φ j y * (W k).φ i y) ∂μ) -
            c (k + 1) j * Complex.ofReal (∫ y, (W (k + 1)).φ j y * (W k).φ i y ∂μ)‖
      _ ≤ (∫ y, (W (k + 1)).φ j y ∂μ)⁻¹ *
            (‖∫ y, g y * Complex.ofReal ((W (k + 1)).φ j y * (W k).φ i y) ∂μ‖ +
              ‖c (k + 1) j‖ * (∫ y, (W (k + 1)).φ j y * (W k).φ i y ∂μ)) := by
        gcongr
        refine (norm_sub_le _ _).trans ?_
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hint_prod_le.1]
      _ = (∫ y, (W (k + 1)).φ j y ∂μ)⁻¹ *
            ‖∫ y, g y * Complex.ofReal ((W (k + 1)).φ j y * (W k).φ i y) ∂μ‖ +
          ‖c (k + 1) j‖ * ((∫ y, (W (k + 1)).φ j y ∂μ)⁻¹ *
            ∫ y, (W (k + 1)).φ j y * (W k).φ i y ∂μ) := by ring
      _ ≤ ((N_ov : ℝ) * (C_d * (15 / 2 : ℝ) ^ d) *
            (μ (ball j.1 (15 * (W (k + 1)).r j.1))).toReal⁻¹) * (scale * (2 : ℝ) ^ (k + 1)) +
          (C_c * (2 : ℝ) ^ (k + 1)) * 1 := by
        refine add_le_add (mul_le_mul hden_inv hterm1 (norm_nonneg _) (by positivity)) ?_
        refine mul_le_mul (hc_bdd (k + 1) j) ?_
          (mul_nonneg (inv_nonneg.mpr hden_pos.le) hint_prod_le.1) (by positivity)
        rw [inv_mul_le_iff₀ hden_pos, mul_one]; exact hint_prod_le.2
      _ = 8 * C_c * (2 : ℝ) ^ k := by
        rw [hpow_succ]; dsimp only [C_c, scale]; field_simp [hvol_pos.ne']; ring
  -- Cancellation of `∑' i, c_cross k i j = 0`
  have htsum_c_cross : ∀ (k : ℤ) (j : (W (k + 1)).S), ∑' i : (W k).S, c_cross k i j = 0 := by
    intro k j
    have hfin := ((W k).cross_overlap_finite (W (k + 1)) hD hBall (hΩ_mono k) j).1
    set F := hfin.toFinset
    have hts : ∑' i : (W k).S, c_cross k i j = ∑ i ∈ F, c_cross k i j :=
      tsum_eq_sum fun i hi ↦ hc_cross_zero k i j (by
        simp only [F, Finite.mem_toFinset, mem_ofPred_eq] at hi; exact hi)
    rw [hts]
    have hint_ij : ∀ i ∈ F, Integrable
        (fun y ↦ (g y - c (k + 1) j) * Complex.ofReal ((W (k + 1)).φ j y * (W k).φ i y)) μ := by
      intro i _
      have h1 : Integrable (fun y ↦ g y * Complex.ofReal ((W (k + 1)).φ j y * (W k).φ i y)) μ :=
        (hg.bdd_mul (c := 1)
          (Complex.continuous_ofReal.measurable.comp
            (((W (k + 1)).measurable_φ j).mul ((W k).measurable_φ i))).aestronglyMeasurable
          (.of_forall fun y ↦ by
            simp only [Function.comp_apply, Pi.mul_apply]
            rw [Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg (mul_nonneg ((W (k + 1)).φ_nonneg j y) ((W k).φ_nonneg i y))]
            exact (mul_le_mul ((W (k + 1)).φ_le_one j y) ((W k).φ_le_one i y)
              ((W k).φ_nonneg i y) zero_le_one).trans_eq (one_mul 1))).congr
          (.of_forall fun y ↦ mul_comm _ _)
      have h2 : Integrable
          (fun y ↦ c (k + 1) j * Complex.ofReal ((W (k + 1)).φ j y * (W k).φ i y)) μ :=
        ((((((W (k + 1)).integrable_φ hBall j).bdd_mul (c := 1)
          ((W k).measurable_φ i).aestronglyMeasurable
          (.of_forall fun y ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg ((W k).φ_nonneg i y)]
            exact (W k).φ_le_one i y)).congr (.of_forall fun y ↦ mul_comm _ _)).ofReal).const_mul _)
      exact (h1.sub h2).congr (.of_forall fun y ↦ by simp only [Pi.sub_apply]; ring)
    have hsum_φ : ∀ y : Y,
        ∑ i ∈ F, (W (k + 1)).φ j y * (W k).φ i y = (W (k + 1)).φ j y := fun y ↦ by
      by_cases hy : y ∈ ball j.1 (3 * (W (k + 1)).r j.1)
      · rw [← Finset.mul_sum]
        have hyΩk : y ∈ Ω k := hΩ_mono k ((W (k + 1)).four_ball_subset j (by
          rw [mem_ball] at hy ⊢; linarith [(W (k + 1)).r_pos j.1 ((W (k + 1)).subset j.2)]))
        have h1 : ∑ i ∈ F, (W k).φ i y = ∑' i : (W k).S, (W k).φ i y :=
          (tsum_eq_sum fun i hi ↦ (W k).φ_eq_zero_of_notMem i y fun hyi ↦ hi (by
            simp only [F, Finite.mem_toFinset, mem_ofPred_eq]
            exact ⟨y, hy, hyi⟩)).symm
        rw [h1, (W k).tsum_φ_of_mem y hyΩk, mul_one]
      · simp [(W (k + 1)).φ_eq_zero_of_notMem j y hy]
    dsimp only [c_cross]
    rw [← Finset.mul_sum, ← integral_finsetSum F hint_ij]
    have hinner : ∫ y, ∑ i ∈ F, (g y - c (k + 1) j) *
          Complex.ofReal ((W (k + 1)).φ j y * (W k).φ i y) ∂μ = 0 := by
      have heq : (fun y ↦ ∑ i ∈ F, (g y - c (k + 1) j) *
            Complex.ofReal ((W (k + 1)).φ j y * (W k).φ i y)) =
          fun y ↦ Complex.ofReal ((W (k + 1)).φ j y) * g y -
            c (k + 1) j * Complex.ofReal ((W (k + 1)).φ j y) := by
        ext y
        rw [← Finset.mul_sum, ← Complex.ofReal_sum, hsum_φ y]; ring
      have hint_phi_c : Integrable (fun y ↦ c (k + 1) j * Complex.ofReal ((W (k + 1)).φ j y)) μ :=
        (((W (k + 1)).integrable_φ hBall j).ofReal).const_mul _
      rw [heq, integral_sub (hint_gφ (k + 1) j) hint_phi_c,
        integral_const_mul, integral_complex_ofReal]
      dsimp only [c]
      have hne : (Complex.ofReal (∫ y, (W (k + 1)).φ j y ∂μ)) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr ((W (k + 1)).integral_φ_pos hD hBall j).ne'
      rw [mul_comm _ (Complex.ofReal (∫ y, (W (k + 1)).φ j y ∂μ)), ← mul_assoc,
        mul_inv_cancel₀ hne, one_mul, sub_self]
    rw [hinner, mul_zero]
  -- Define atom blocks `A k i` using the bounded formula
  let A : ∀ k : ℤ, (W k).S → Y → ℂ := fun k i y ↦
    (if y ∈ Ω (k + 1) then 0 else g y * Complex.ofReal ((W k).φ i y)) -
      c k i * Complex.ofReal ((W k).φ i y) +
      ∑' j : (W (k + 1)).S,
        (c (k + 1) j * Complex.ofReal ((W (k + 1)).φ j y * (W k).φ i y) +
          c_cross k i j * Complex.ofReal ((W (k + 1)).φ j y))
  -- Equivalence with the cancelling Calderón–Zygmund formula
  have hA_cancel : ∀ (k : ℤ) (i : (W k).S) (y : Y),
      A k i y = (g y - c k i) * Complex.ofReal ((W k).φ i y) -
        ∑' j : (W (k + 1)).S,
          ((g y - c (k + 1) j) * Complex.ofReal ((W (k + 1)).φ j y * (W k).φ i y) -
            c_cross k i j * Complex.ofReal ((W (k + 1)).φ j y)) := fun k i y ↦ by
    set J := ((W (k + 1)).finite_four_ball y).toFinset
    have hzero_j : ∀ j ∉ J, (W (k + 1)).φ j y = 0 := fun j hj ↦ by
      simp only [J, Finite.mem_toFinset, mem_ofPred_eq] at hj
      exact (W (k + 1)).φ_eq_zero_of_notMem j y fun h3 ↦ hj (by
        rw [mem_ball] at h3 ⊢; linarith [(W (k + 1)).r_pos j.1 ((W (k + 1)).subset j.2)])
    have hs1 : ∑' j : (W (k + 1)).S,
          (c (k + 1) j * Complex.ofReal ((W (k + 1)).φ j y * (W k).φ i y) +
            c_cross k i j * Complex.ofReal ((W (k + 1)).φ j y)) =
        ∑ j ∈ J, (c (k + 1) j * Complex.ofReal ((W (k + 1)).φ j y * (W k).φ i y) +
          c_cross k i j * Complex.ofReal ((W (k + 1)).φ j y)) :=
      tsum_eq_sum fun j hj ↦ by simp [hzero_j j hj]
    have hs2 : ∑' j : (W (k + 1)).S,
          ((g y - c (k + 1) j) * Complex.ofReal ((W (k + 1)).φ j y * (W k).φ i y) -
            c_cross k i j * Complex.ofReal ((W (k + 1)).φ j y)) =
        ∑ j ∈ J, ((g y - c (k + 1) j) * Complex.ofReal ((W (k + 1)).φ j y * (W k).φ i y) -
          c_cross k i j * Complex.ofReal ((W (k + 1)).φ j y)) :=
      tsum_eq_sum fun j hj ↦ by simp [hzero_j j hj]
    have hsum_φ' : ∑ j ∈ J, (W (k + 1)).φ j y = if y ∈ Ω (k + 1) then 1 else 0 := by
      have hts : ∑ j ∈ J, (W (k + 1)).φ j y = ∑' j : (W (k + 1)).S, (W (k + 1)).φ j y :=
        (tsum_eq_sum fun j hj ↦ hzero_j j hj).symm
      rw [hts]
      split_ifs with hy
      · exact (W (k + 1)).tsum_φ_of_mem y hy
      · exact (W (k + 1)).tsum_φ_of_notMem y hy
    have hsplit_sum : ∑ j ∈ J,
          ((g y - c (k + 1) j) * Complex.ofReal ((W (k + 1)).φ j y * (W k).φ i y) -
            c_cross k i j * Complex.ofReal ((W (k + 1)).φ j y)) =
        g y * Complex.ofReal ((W k).φ i y) * Complex.ofReal (if y ∈ Ω (k + 1) then 1 else 0) -
          ∑ j ∈ J, (c (k + 1) j * Complex.ofReal ((W (k + 1)).φ j y * (W k).φ i y) +
            c_cross k i j * Complex.ofReal ((W (k + 1)).φ j y)) := by
      rw [← hsum_φ', Complex.ofReal_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Complex.ofReal_mul]; ring
    dsimp only [A]
    rw [hs1, hs2, hsplit_sum]
    split_ifs <;> simp <;> ring
  -- Support of `A k i` inside `ball i (15 * r_i)`
  have hA_supp : ∀ (k : ℤ) (i : (W k).S) (y : Y),
      y ∉ ball i.1 (15 * (W k).r i.1) → A k i y = 0 := fun k i y hy ↦ by
    have hri := (W k).r_pos i.1 ((W k).subset i.2)
    have hφi0 : (W k).φ i y = 0 := (W k).φ_eq_zero_of_notMem i y fun h3 ↦ hy (by
      rw [mem_ball] at h3 ⊢; linarith)
    have hterm0 : ∀ j : (W (k + 1)).S,
        c (k + 1) j * Complex.ofReal ((W (k + 1)).φ j y * (W k).φ i y) +
          c_cross k i j * Complex.ofReal ((W (k + 1)).φ j y) = 0 := fun j ↦ by
      rw [hφi0, mul_zero, Complex.ofReal_zero, mul_zero, zero_add]
      by_cases hyj : y ∈ ball j.1 (3 * (W (k + 1)).r j.1)
      · have hdisj : ¬(ball j.1 (3 * (W (k + 1)).r j.1) ∩
            ball i.1 (3 * (W k).r i.1)).Nonempty := fun hinter ↦
          hy (((W k).cross_ball_subset (W (k + 1)) (hΩ_mono k) j i hinter).2 hyj)
        rw [hc_cross_zero k i j hdisj, zero_mul]
      · rw [(W (k + 1)).φ_eq_zero_of_notMem j y hyj, Complex.ofReal_zero, mul_zero]
    dsimp only [A]
    simp_rw [hterm0, tsum_zero, hφi0, Complex.ofReal_zero, mul_zero, ite_self, sub_self, add_zero]
  -- Almost-everywhere good set `E_good`: `‖g y‖ₑ ≤ C₀ * G y` and `G y < ⊤`
  have hgood_ae : ∀ᵐ y ∂μ, ‖g y‖ₑ ≤ ENNReal.ofReal C₀ * G y ∧ G y < ⊤ :=
    (ae_enorm_le_grandMaximalOp hD hBall hα_pos hα_le1 hg).and (ae_lt_top hG_meas hG_fin.ne)
  -- Pointwise bound `‖A k i y‖ ≤ C_blk * 2^k` on `E_good`
  have hA_bdd_good : ∀ {y : Y}, ‖g y‖ₑ ≤ ENNReal.ofReal C₀ * G y →
      ∀ (k : ℤ) (i : (W k).S), ‖A k i y‖ ≤ C_blk * (2 : ℝ) ^ k := fun {y} hgy k i ↦ by
    have h1 : ‖if y ∈ Ω (k + 1) then (0 : ℂ) else g y * Complex.ofReal ((W k).φ i y)‖ ≤
        2 * C₀ * (2 : ℝ) ^ k := by
      split_ifs with hy
      · rw [norm_zero]; positivity
      · have hG_le : G y ≤ ENNReal.ofReal ((2 : ℝ) ^ (k + 1)) := not_lt.mp hy
        have hg_le : ‖g y‖ ≤ C₀ * (2 : ℝ) ^ (k + 1) := by
          have hle := hgy.trans (mul_le_mul_right hG_le _)
          rw [← ENNReal.ofReal_mul hC₀_pos.le, ← ofReal_norm] at hle
          exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hle
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ((W k).φ_nonneg i y)]
        have hpow : (2 : ℝ) ^ (k + 1) = 2 * (2 : ℝ) ^ k := by
          rw [zpow_add_one₀ two_ne_zero]; ring
        calc ‖g y‖ * (W k).φ i y ≤ ‖g y‖ * 1 :=
            mul_le_mul_of_nonneg_left ((W k).φ_le_one i y) (norm_nonneg _)
          _ = ‖g y‖ := mul_one _
          _ ≤ C₀ * (2 : ℝ) ^ (k + 1) := hg_le
          _ = 2 * C₀ * (2 : ℝ) ^ k := by rw [hpow]; ring
    have h2 : ‖c k i * Complex.ofReal ((W k).φ i y)‖ ≤ C_c * (2 : ℝ) ^ k := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ((W k).φ_nonneg i y)]
      calc ‖c k i‖ * (W k).φ i y ≤ (C_c * (2 : ℝ) ^ k) * 1 :=
          mul_le_mul (hc_bdd k i) ((W k).φ_le_one i y) ((W k).φ_nonneg i y) (by positivity)
        _ = C_c * (2 : ℝ) ^ k := mul_one _
    have h3 : ‖∑' j : (W (k + 1)).S,
          (c (k + 1) j * Complex.ofReal ((W (k + 1)).φ j y * (W k).φ i y) +
            c_cross k i j * Complex.ofReal ((W (k + 1)).φ j y))‖ ≤
        10 * (N_ov : ℝ) * C_c * (2 : ℝ) ^ k := by
      set J := ((W (k + 1)).finite_four_ball y).toFinset
      have hts : ∑' j : (W (k + 1)).S,
            (c (k + 1) j * Complex.ofReal ((W (k + 1)).φ j y * (W k).φ i y) +
              c_cross k i j * Complex.ofReal ((W (k + 1)).φ j y)) =
          ∑ j ∈ J, (c (k + 1) j * Complex.ofReal ((W (k + 1)).φ j y * (W k).φ i y) +
            c_cross k i j * Complex.ofReal ((W (k + 1)).φ j y)) :=
        tsum_eq_sum fun j hj ↦ by
          simp only [J, Finite.mem_toFinset, mem_ofPred_eq] at hj
          have h0 : (W (k + 1)).φ j y = 0 := (W (k + 1)).φ_eq_zero_of_notMem j y fun h3 ↦ hj (by
            rw [mem_ball] at h3 ⊢; linarith [(W (k + 1)).r_pos j.1 ((W (k + 1)).subset j.2)])
          simp [h0]
      rw [hts]
      have hcard : (J.card : ℝ) ≤ (N_ov : ℝ) := by
        have hnc := (W (k + 1)).ncard_four_ball_le y
        rw [hW_ov (k + 1), Set.ncard_eq_toFinset_card _ ((W (k + 1)).finite_four_ball y)] at hnc
        exact_mod_cast hnc
      calc ‖∑ j ∈ J, (c (k + 1) j * Complex.ofReal ((W (k + 1)).φ j y * (W k).φ i y) +
              c_cross k i j * Complex.ofReal ((W (k + 1)).φ j y))‖
        _ ≤ ∑ j ∈ J, ‖c (k + 1) j * Complex.ofReal ((W (k + 1)).φ j y * (W k).φ i y) +
              c_cross k i j * Complex.ofReal ((W (k + 1)).φ j y)‖ := norm_sum_le _ _
        _ ≤ ∑ _ ∈ J, (10 * C_c * (2 : ℝ) ^ k) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          have hpow : (2 : ℝ) ^ (k + 1) = 2 * (2 : ℝ) ^ k := by
            rw [zpow_add_one₀ two_ne_zero]; ring
          calc ‖c (k + 1) j * Complex.ofReal ((W (k + 1)).φ j y * (W k).φ i y) +
                  c_cross k i j * Complex.ofReal ((W (k + 1)).φ j y)‖
            _ ≤ ‖c (k + 1) j‖ * ((W (k + 1)).φ j y * (W k).φ i y) +
                  ‖c_cross k i j‖ * (W (k + 1)).φ j y := by
              refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
              · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
                  abs_of_nonneg (mul_nonneg ((W (k + 1)).φ_nonneg j y) ((W k).φ_nonneg i y))]
              · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
                  abs_of_nonneg ((W (k + 1)).φ_nonneg j y)]
            _ ≤ (C_c * (2 : ℝ) ^ (k + 1)) * 1 + (8 * C_c * (2 : ℝ) ^ k) * 1 := by
              refine add_le_add ?_ ?_
              · exact mul_le_mul (hc_bdd (k + 1) j)
                  ((mul_le_mul ((W (k + 1)).φ_le_one j y) ((W k).φ_le_one i y)
                    ((W k).φ_nonneg i y) zero_le_one).trans_eq (one_mul 1))
                  (mul_nonneg ((W (k + 1)).φ_nonneg j y) ((W k).φ_nonneg i y)) (by positivity)
              · exact mul_le_mul (hc_cross_bdd k i j) ((W (k + 1)).φ_le_one j y)
                  ((W (k + 1)).φ_nonneg j y) (by positivity)
            _ = 10 * C_c * (2 : ℝ) ^ k := by rw [hpow]; ring
        _ = (J.card : ℝ) * (10 * C_c * (2 : ℝ) ^ k) := by simp
        _ ≤ (N_ov : ℝ) * (10 * C_c * (2 : ℝ) ^ k) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
        _ = 10 * (N_ov : ℝ) * C_c * (2 : ℝ) ^ k := by ring
    dsimp only [A]
    calc ‖(if y ∈ Ω (k + 1) then 0 else g y * Complex.ofReal ((W k).φ i y)) -
            c k i * Complex.ofReal ((W k).φ i y) +
            ∑' j : (W (k + 1)).S,
              (c (k + 1) j * Complex.ofReal ((W (k + 1)).φ j y * (W k).φ i y) +
                c_cross k i j * Complex.ofReal ((W (k + 1)).φ j y))‖
      _ ≤ ‖if y ∈ Ω (k + 1) then 0 else g y * Complex.ofReal ((W k).φ i y)‖ +
            ‖c k i * Complex.ofReal ((W k).φ i y)‖ +
            ‖∑' j : (W (k + 1)).S,
              (c (k + 1) j * Complex.ofReal ((W (k + 1)).φ j y * (W k).φ i y) +
                c_cross k i j * Complex.ofReal ((W (k + 1)).φ j y))‖ := by
        exact (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
      _ ≤ 2 * C₀ * (2 : ℝ) ^ k + C_c * (2 : ℝ) ^ k + 10 * (N_ov : ℝ) * C_c * (2 : ℝ) ^ k :=
        add_le_add (add_le_add h1 h2) h3
      _ = C_blk * (2 : ℝ) ^ k := by dsimp only [C_blk]; ring
  -- Integrability and zero integral of `A k i`
  have hA_int_zero : ∀ (k : ℤ) (i : (W k).S),
      Integrable (A k i) μ ∧ ∫ y, A k i y ∂μ = 0 := fun k i ↦ by
    have : Countable (W (k + 1)).S := (W (k + 1)).countable.to_subtype
    let h_j : (W (k + 1)).S → Y → ℂ := fun j y ↦
      (g y - c (k + 1) j) * Complex.ofReal ((W (k + 1)).φ j y * (W k).φ i y) -
        c_cross k i j * Complex.ofReal ((W (k + 1)).φ j y)
    have hh_int : ∀ j : (W (k + 1)).S, Integrable (h_j j) μ := fun j ↦ by
      have h1 : Integrable (fun y ↦ g y * Complex.ofReal ((W (k + 1)).φ j y * (W k).φ i y)) μ :=
        (hg.bdd_mul (c := 1)
          (Complex.continuous_ofReal.measurable.comp
            (((W (k + 1)).measurable_φ j).mul ((W k).measurable_φ i))).aestronglyMeasurable
          (.of_forall fun y ↦ by
            simp only [Function.comp_apply, Pi.mul_apply]
            rw [Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg (mul_nonneg ((W (k + 1)).φ_nonneg j y) ((W k).φ_nonneg i y))]
            exact (mul_le_mul ((W (k + 1)).φ_le_one j y) ((W k).φ_le_one i y)
              ((W k).φ_nonneg i y) zero_le_one).trans_eq (one_mul 1))).congr
          (.of_forall fun y ↦ mul_comm _ _)
      have h2 : Integrable
          (fun y ↦ c (k + 1) j * Complex.ofReal ((W (k + 1)).φ j y * (W k).φ i y)) μ :=
        ((((((W (k + 1)).integrable_φ hBall j).bdd_mul (c := 1)
          ((W k).measurable_φ i).aestronglyMeasurable
          (.of_forall fun y ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg ((W k).φ_nonneg i y)]
            exact (W k).φ_le_one i y)).congr (.of_forall fun y ↦ mul_comm _ _)).ofReal).const_mul _)
      have h3 : Integrable (fun y ↦ c_cross k i j * Complex.ofReal ((W (k + 1)).φ j y)) μ :=
        (((W (k + 1)).integrable_φ hBall j).ofReal).const_mul _
      exact ((h1.sub h2).sub h3).congr (.of_forall fun y ↦ by
        dsimp only [h_j, Pi.sub_apply]; ring)
    have hsum_enorm_lt : (∑' j : (W (k + 1)).S, ∫⁻ y, ‖h_j j y‖ₑ ∂μ) ≠ ⊤ := by
      have hbound : ∀ j y, ‖h_j j y‖ₑ ≤
          (‖g y‖ₑ + ENNReal.ofReal (10 * C_c * (2 : ℝ) ^ k)) *
            ENNReal.ofReal ((W (k + 1)).φ j y) := fun j y ↦ by
        have hpow : (2 : ℝ) ^ (k + 1) = 2 * (2 : ℝ) ^ k := by
          rw [zpow_add_one₀ two_ne_zero]; ring
        have hreal : ‖h_j j y‖ ≤ (‖g y‖ + 10 * C_c * (2 : ℝ) ^ k) * (W (k + 1)).φ j y := by
          dsimp only [h_j]
          calc ‖(g y - c (k + 1) j) * Complex.ofReal ((W (k + 1)).φ j y * (W k).φ i y) -
                  c_cross k i j * Complex.ofReal ((W (k + 1)).φ j y)‖
            _ ≤ ‖g y - c (k + 1) j‖ * ((W (k + 1)).φ j y * (W k).φ i y) +
                  ‖c_cross k i j‖ * (W (k + 1)).φ j y := by
              refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
              · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
                  abs_of_nonneg (mul_nonneg ((W (k + 1)).φ_nonneg j y) ((W k).φ_nonneg i y))]
              · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
                  abs_of_nonneg ((W (k + 1)).φ_nonneg j y)]
            _ ≤ (‖g y‖ + ‖c (k + 1) j‖) * ((W (k + 1)).φ j y * 1) +
                  (8 * C_c * (2 : ℝ) ^ k) * (W (k + 1)).φ j y := by
              refine add_le_add ?_
                (mul_le_mul_of_nonneg_right (hc_cross_bdd k i j) ((W (k + 1)).φ_nonneg j y))
              exact mul_le_mul (norm_sub_le _ _)
                (mul_le_mul_of_nonneg_left ((W k).φ_le_one i y) ((W (k + 1)).φ_nonneg j y))
                (mul_nonneg ((W (k + 1)).φ_nonneg j y) ((W k).φ_nonneg i y)) (by positivity)
            _ ≤ (‖g y‖ + C_c * (2 : ℝ) ^ (k + 1)) * (W (k + 1)).φ j y +
                  (8 * C_c * (2 : ℝ) ^ k) * (W (k + 1)).φ j y := by
              rw [mul_one]
              exact add_le_add
                (mul_le_mul_of_nonneg_right (add_le_add le_rfl (hc_bdd (k + 1) j))
                  ((W (k + 1)).φ_nonneg j y))
                le_rfl
            _ = (‖g y‖ + 10 * C_c * (2 : ℝ) ^ k) * (W (k + 1)).φ j y := by rw [hpow]; ring
        rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_add (norm_nonneg _) (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        exact ENNReal.ofReal_le_ofReal hreal
      have htsum_φ : ∀ y, (∑' j : (W (k + 1)).S, ENNReal.ofReal ((W (k + 1)).φ j y)) =
          (Ω (k + 1)).indicator (fun _ ↦ (1 : ℝ≥0∞)) y := fun y ↦ by
        set J := ((W (k + 1)).finite_four_ball y).toFinset
        have hz : ∀ j ∉ J, (W (k + 1)).φ j y = 0 := fun j hj ↦ by
          simp only [J, Finite.mem_toFinset, mem_ofPred_eq] at hj
          exact (W (k + 1)).φ_eq_zero_of_notMem j y fun h3 ↦ hj (by
            rw [mem_ball] at h3 ⊢; linarith [(W (k + 1)).r_pos j.1 ((W (k + 1)).subset j.2)])
        have hts_real : (∑' j : (W (k + 1)).S, (W (k + 1)).φ j y) =
            ∑ j ∈ J, (W (k + 1)).φ j y := tsum_eq_sum hz
        rw [tsum_eq_sum (s := J) (fun j hj ↦ by rw [hz j hj, ENNReal.ofReal_zero]),
          ← ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ (W (k + 1)).φ_nonneg j y), ← hts_real]
        by_cases hy : y ∈ Ω (k + 1)
        · rw [indicator_of_mem hy, (W (k + 1)).tsum_φ_of_mem y hy, ENNReal.ofReal_one]
        · rw [indicator_of_notMem hy, (W (k + 1)).tsum_φ_of_notMem y hy, ENNReal.ofReal_zero]
      have hle : ∑' j : (W (k + 1)).S, ∫⁻ y, ‖h_j j y‖ₑ ∂μ < ⊤ := by
        calc ∑' j : (W (k + 1)).S, ∫⁻ y, ‖h_j j y‖ₑ ∂μ
          _ ≤ ∑' j : (W (k + 1)).S, ∫⁻ y,
                (‖g y‖ₑ + ENNReal.ofReal (10 * C_c * (2 : ℝ) ^ k)) *
                  ENNReal.ofReal ((W (k + 1)).φ j y) ∂μ :=
            tsum_le_tsum fun j ↦ lintegral_mono (hbound j)
          _ = ∫⁻ y, ∑' j : (W (k + 1)).S,
                (‖g y‖ₑ + ENNReal.ofReal (10 * C_c * (2 : ℝ) ^ k)) *
                  ENNReal.ofReal ((W (k + 1)).φ j y) ∂μ :=
            (lintegral_tsum fun j ↦
              ((hg.aestronglyMeasurable.eNorm.add aemeasurable_const).mul
                (ENNReal.continuous_ofReal.measurable.comp
                  ((W (k + 1)).measurable_φ j)).aemeasurable)).symm
          _ = ∫⁻ y, (‖g y‖ₑ + ENNReal.ofReal (10 * C_c * (2 : ℝ) ^ k)) *
                (Ω (k + 1)).indicator (fun _ ↦ (1 : ℝ≥0∞)) y ∂μ := by
            refine lintegral_congr fun y ↦ ?_
            rw [ENNReal.tsum_mul_left, htsum_φ y]
          _ ≤ ∫⁻ y, ‖g y‖ₑ ∂μ +
                ∫⁻ y, ENNReal.ofReal (10 * C_c * (2 : ℝ) ^ k) *
                  (Ω (k + 1)).indicator (fun _ ↦ (1 : ℝ≥0∞)) y ∂μ := by
            rw [← lintegral_add_left' (hg.aestronglyMeasurable.eNorm)]
            refine lintegral_mono fun y ↦ ?_
            rw [add_mul]
            refine add_le_add ?_ le_rfl
            by_cases hy : y ∈ Ω (k + 1)
            · simp [indicator_of_mem hy]
            · simp [indicator_of_notMem hy]
          _ = (∫⁻ y, ‖g y‖ₑ ∂μ) +
                ENNReal.ofReal (10 * C_c * (2 : ℝ) ^ k) * μ (Ω (k + 1)) := by
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
              lintegral_indicator (hΩ_meas (k + 1)), setLIntegral_one]
          _ < ⊤ := ENNReal.add_lt_top.mpr
            ⟨hg.2, ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hΩ_lt_top (k + 1))⟩
      exact hle.ne
    have hint_phi_c : Integrable (fun y ↦ c k i * Complex.ofReal ((W k).φ i y)) μ :=
      (((W k).integrable_φ hBall i).ofReal).const_mul (c k i)
    have hint_first : Integrable (fun y ↦ (g y - c k i) * Complex.ofReal ((W k).φ i y)) μ :=
      ((hint_gφ k i).sub hint_phi_c).congr (.of_forall fun y ↦ by dsimp only [Pi.sub_apply]; ring)
    have hint_tsum : Integrable (fun y ↦ ∑' j : (W (k + 1)).S, h_j j y) μ := by
      refine ⟨?_, ?_⟩
      · obtain ⟨e', he'⟩ := exists_injective_nat (W (k + 1)).S
        let f' : ℕ → Y → ℂ := fun n y ↦ if h : ∃ j, e' j = n then h_j h.choose y else 0
        have hf'_meas : ∀ n, AEStronglyMeasurable (f' n) μ := fun n ↦ by
          by_cases h : ∃ j, e' j = n
          · simp only [f', h, ↓reduceDIte]; exact (hh_int h.choose).aestronglyMeasurable
          · simp only [f', h, ↓reduceDIte]; exact aestronglyMeasurable_zero
        refine aestronglyMeasurable_of_tendsto_ae atTop
          (fun N ↦ Finset.aestronglyMeasurable_fun_sum (Finset.range N) fun n _ ↦ hf'_meas n)
          (.of_forall fun y ↦ ?_)
        set J := ((W (k + 1)).finite_four_ball y).toFinset
        have hzero_j : ∀ j ∉ J, h_j j y = 0 := fun j hj ↦ by
          simp only [J, Finite.mem_toFinset, mem_ofPred_eq] at hj
          have h0 := (W (k + 1)).φ_eq_zero_of_notMem j y fun h3 ↦ hj (by
            rw [mem_ball] at h3 ⊢; linarith [(W (k + 1)).r_pos j.1 ((W (k + 1)).subset j.2)])
          simp [h_j, h0]
        have hts_eq : (∑' j : (W (k + 1)).S, h_j j y) = ∑ j ∈ J, h_j j y := tsum_eq_sum hzero_j
        rw [hts_eq]
        refine tendsto_atTop_of_eventually_const (i₀ := (J.image e').sup id + 1) fun N hN ↦ ?_
        have hsub : J.image e' ⊆ Finset.range N := fun n hn ↦ by
          rw [Finset.mem_range]
          exact lt_of_le_of_lt (Finset.le_sup (f := id) hn) (Nat.lt_of_succ_le hN)
        rw [← Finset.sum_subset hsub]
        · rw [Finset.sum_image (fun _ _ _ _ h ↦ he' h)]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hex : ∃ q, e' q = e' j := ⟨j, rfl⟩
          have hch : hex.choose = j := he' hex.choose_spec
          simp only [f', hex, ↓reduceDIte, hch]
        · intro n _ hnot
          by_cases h : ∃ j, e' j = n
          · simp only [f', h, ↓reduceDIte]
            exact hzero_j h.choose fun hj ↦
              hnot (Finset.mem_image.mpr ⟨h.choose, hj, h.choose_spec⟩)
          · simp only [f', h, ↓reduceDIte]
      · rw [HasFiniteIntegral]
        calc ∫⁻ y, ‖∑' j : (W (k + 1)).S, h_j j y‖ₑ ∂μ
          _ ≤ ∫⁻ y, ∑' j : (W (k + 1)).S, ‖h_j j y‖ₑ ∂μ :=
            lintegral_mono fun y ↦ eNorm_tsum_le_tsum_eNorm
          _ = ∑' j : (W (k + 1)).S, ∫⁻ y, ‖h_j j y‖ₑ ∂μ :=
            lintegral_tsum fun j ↦ (hh_int j).aestronglyMeasurable.eNorm
          _ < ⊤ := lt_top_iff_ne_top.mpr hsum_enorm_lt
    have hA_int : Integrable (A k i) μ :=
      (hint_first.sub hint_tsum).congr (.of_forall fun y ↦ (hA_cancel k i y).symm)
    refine ⟨hA_int, ?_⟩
    have hint_0_first : ∫ y, (g y - c k i) * Complex.ofReal ((W k).φ i y) ∂μ = 0 := by
      have heq : (fun y ↦ (g y - c k i) * Complex.ofReal ((W k).φ i y)) =
          fun y ↦ Complex.ofReal ((W k).φ i y) * g y - c k i * Complex.ofReal ((W k).φ i y) := by
        ext y; ring
      rw [heq, integral_sub (hint_gφ k i) hint_phi_c, integral_const_mul,
        integral_complex_ofReal]
      dsimp only [c]
      have hne : Complex.ofReal (∫ y, (W k).φ i y ∂μ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr ((W k).integral_φ_pos hD hBall i).ne'
      rw [mul_comm _ (Complex.ofReal (∫ y, (W k).φ i y ∂μ)), ← mul_assoc,
        mul_inv_cancel₀ hne, one_mul, sub_self]
    have hint_0_j : ∀ j : (W (k + 1)).S, ∫ y, h_j j y ∂μ = 0 := fun j ↦ by
      have h1 : Integrable
          (fun y ↦ (g y - c (k + 1) j) * Complex.ofReal ((W (k + 1)).φ j y * (W k).φ i y)) μ := by
        have ha : Integrable
            (fun y ↦ g y * Complex.ofReal ((W (k + 1)).φ j y * (W k).φ i y)) μ :=
          (hg.bdd_mul (c := 1)
            (Complex.continuous_ofReal.measurable.comp
              (((W (k + 1)).measurable_φ j).mul ((W k).measurable_φ i))).aestronglyMeasurable
            (.of_forall fun y ↦ by
              simp only [Function.comp_apply, Pi.mul_apply]
              rw [Complex.norm_real, Real.norm_eq_abs,
                abs_of_nonneg (mul_nonneg ((W (k + 1)).φ_nonneg j y) ((W k).φ_nonneg i y))]
              exact (mul_le_mul ((W (k + 1)).φ_le_one j y) ((W k).φ_le_one i y)
                ((W k).φ_nonneg i y) zero_le_one).trans_eq (one_mul 1))).congr
            (.of_forall fun y ↦ mul_comm _ _)
        have hb : Integrable
            (fun y ↦ c (k + 1) j * Complex.ofReal ((W (k + 1)).φ j y * (W k).φ i y)) μ :=
          ((((((W (k + 1)).integrable_φ hBall j).bdd_mul (c := 1)
            ((W k).measurable_φ i).aestronglyMeasurable
            (.of_forall fun y ↦ by
              rw [Real.norm_eq_abs, abs_of_nonneg ((W k).φ_nonneg i y)]
              exact (W k).φ_le_one i y)).congr
            (.of_forall fun y ↦ mul_comm _ _)).ofReal).const_mul _)
        exact (ha.sub hb).congr (.of_forall fun y ↦ by simp only [Pi.sub_apply]; ring)
      have h2 : Integrable (fun y ↦ c_cross k i j * Complex.ofReal ((W (k + 1)).φ j y)) μ :=
        (((W (k + 1)).integrable_φ hBall j).ofReal).const_mul _
      dsimp only [h_j]
      rw [integral_sub h1 h2, integral_const_mul, integral_complex_ofReal]
      dsimp only [c_cross]
      have hne : Complex.ofReal (∫ y, (W (k + 1)).φ j y ∂μ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr ((W (k + 1)).integral_φ_pos hD hBall j).ne'
      rw [mul_comm _ (Complex.ofReal (∫ y, (W (k + 1)).φ j y ∂μ)), ← mul_assoc,
        mul_inv_cancel₀ hne, one_mul, sub_self]
    have hts_int : ∫ y, ∑' j : (W (k + 1)).S, h_j j y ∂μ = 0 := by
      rw [integral_tsum (fun j ↦ (hh_int j).aestronglyMeasurable) hsum_enorm_lt]
      simp [hint_0_j]
    calc ∫ y, A k i y ∂μ
      _ = ∫ y, ((g y - c k i) * Complex.ofReal ((W k).φ i y) -
            ∑' j : (W (k + 1)).S, h_j j y) ∂μ :=
        integral_congr_ae (.of_forall fun y ↦ hA_cancel k i y)
      _ = (∫ y, (g y - c k i) * Complex.ofReal ((W k).φ i y) ∂μ) -
            ∫ y, ∑' j : (W (k + 1)).S, h_j j y ∂μ := integral_sub hint_first hint_tsum
      _ = 0 := by rw [hint_0_first, hts_int, sub_self]
  -- Pointwise finite support in `i` at level `k`, and absolute domination
  have hA_fin_i : ∀ (k : ℤ) (y : Y),
      {i : (W k).S | A k i y ≠ 0}.Finite ∧
        {i : (W k).S | A k i y ≠ 0}.ncard ≤ N_ov + N_ov * N_cr ∧
        (y ∉ Ω k → ∀ i : (W k).S, A k i y = 0) := fun k y ↦ by
    have hnotΩ : y ∉ Ω k → ∀ i : (W k).S, A k i y = 0 := fun hy i ↦ by
      have hφi0 : (W k).φ i y = 0 := (W k).φ_eq_zero_of_notMem i y fun h3 ↦
        hy ((W k).four_ball_subset i (by
          rw [mem_ball] at h3 ⊢; linarith [(W k).r_pos i.1 ((W k).subset i.2)]))
      have hy' : y ∉ Ω (k + 1) := fun h ↦ hy (hΩ_mono k h)
      have hφj0 : ∀ j : (W (k + 1)).S, (W (k + 1)).φ j y = 0 := fun j ↦
        (W (k + 1)).φ_eq_zero_of_notMem j y fun h3 ↦ hy' ((W (k + 1)).four_ball_subset j (by
          rw [mem_ball] at h3 ⊢; linarith [(W (k + 1)).r_pos j.1 ((W (k + 1)).subset j.2)]))
      dsimp only [A]; simp [hφi0, hφj0]
    set S1 : Set (W k).S := {i : (W k).S | y ∈ ball i.1 (4 * (W k).r i.1)}
    set J_y := ((W (k + 1)).finite_four_ball y).toFinset
    set S2 : Set (W k).S := ⋃ j ∈ J_y,
      {i : (W k).S | (ball j.1 (3 * (W (k + 1)).r j.1) ∩ ball i.1 (3 * (W k).r i.1)).Nonempty}
    have hsub : {i : (W k).S | A k i y ≠ 0} ⊆ S1 ∪ S2 := fun i hi ↦ by
      by_contra hnot
      rw [mem_union, not_or] at hnot
      have hφi0 : (W k).φ i y = 0 := (W k).φ_eq_zero_of_notMem i y fun h3 ↦ hnot.1 (by
        change y ∈ ball i.1 (4 * (W k).r i.1)
        rw [mem_ball] at h3 ⊢; linarith [(W k).r_pos i.1 ((W k).subset i.2)])
      have hterm0 : ∀ j : (W (k + 1)).S,
          c (k + 1) j * Complex.ofReal ((W (k + 1)).φ j y * (W k).φ i y) +
            c_cross k i j * Complex.ofReal ((W (k + 1)).φ j y) = 0 := fun j ↦ by
        rw [hφi0, mul_zero, Complex.ofReal_zero, mul_zero, zero_add]
        by_cases hj : j ∈ J_y
        · have hdisj : ¬(ball j.1 (3 * (W (k + 1)).r j.1) ∩
              ball i.1 (3 * (W k).r i.1)).Nonempty := fun hinter ↦
            hnot.2 (mem_iUnion₂.mpr ⟨j, hj, hinter⟩)
          rw [hc_cross_zero k i j hdisj, zero_mul]
        · simp only [J_y, Finite.mem_toFinset, mem_ofPred_eq] at hj
          have h0 : (W (k + 1)).φ j y = 0 := (W (k + 1)).φ_eq_zero_of_notMem j y fun h3 ↦ hj (by
            rw [mem_ball] at h3 ⊢; linarith [(W (k + 1)).r_pos j.1 ((W (k + 1)).subset j.2)])
          rw [h0, Complex.ofReal_zero, mul_zero]
      exact hi (by
        dsimp only [A]
        simp_rw [hterm0, tsum_zero, hφi0, Complex.ofReal_zero, mul_zero, ite_self, sub_self,
          add_zero])
    have hS1_fin : S1.Finite := (W k).finite_four_ball y
    have hS1_nc : S1.ncard ≤ N_ov := by
      have := (W k).ncard_four_ball_le y; rwa [hW_ov k] at this
    have hS2_fin : S2.Finite := J_y.finite_toSet.biUnion fun j _ ↦
      ((W k).cross_overlap_finite (W (k + 1)) hD hBall (hΩ_mono k) j).1
    have hS2_nc : S2.ncard ≤ N_ov * N_cr := by
      set F2 := J_y.biUnion fun j ↦
        ((W k).cross_overlap_finite (W (k + 1)) hD hBall (hΩ_mono k) j).1.toFinset
      have hS2_eq : S2 = (F2 : Set (W k).S) := by
        ext i; simp [S2, F2]
      rw [hS2_eq, Set.ncard_coe_finset]
      have hJy_card : J_y.card ≤ N_ov := by
        have hnc := (W (k + 1)).ncard_four_ball_le y
        rwa [hW_ov (k + 1), Set.ncard_eq_toFinset_card _ ((W (k + 1)).finite_four_ball y)] at hnc
      calc F2.card ≤ ∑ j ∈ J_y,
            (((W k).cross_overlap_finite (W (k + 1)) hD hBall (hΩ_mono k) j).1.toFinset).card :=
          Finset.card_biUnion_le
        _ ≤ ∑ _ ∈ J_y, N_cr := Finset.sum_le_sum fun j _ ↦ by
          have hnc := ((W k).cross_overlap_finite (W (k + 1)) hD hBall (hΩ_mono k) j).2
          rwa [Set.ncard_eq_toFinset_card _
            ((W k).cross_overlap_finite (W (k + 1)) hD hBall (hΩ_mono k) j).1] at hnc
        _ = J_y.card * N_cr := by simp
        _ ≤ N_ov * N_cr := Nat.mul_le_mul_right N_cr hJy_card
    refine ⟨(hS1_fin.union hS2_fin).subset hsub, ?_, hnotΩ⟩
    calc {i : (W k).S | A k i y ≠ 0}.ncard
      _ ≤ (S1 ∪ S2).ncard := Set.ncard_le_ncard hsub (hS1_fin.union hS2_fin)
      _ ≤ S1.ncard + S2.ncard := Set.ncard_union_le S1 S2
      _ ≤ N_ov + N_ov * N_cr := add_le_add hS1_nc hS2_nc
  -- Pointwise domination `∑' (k, i), ‖A k i y‖ₑ ≤ C_dom * G y` on `E_good`
  have hA_dom_good : ∀ {y : Y}, ‖g y‖ₑ ≤ ENNReal.ofReal C₀ * G y →
      (∑' k : ℤ, ∑' i : (W k).S, ‖A k i y‖ₑ) ≤ ENNReal.ofReal C_dom * G y := fun {y} hgy ↦ by
    have hlevel : ∀ k : ℤ, (∑' i : (W k).S, ‖A k i y‖ₑ) ≤
        ENNReal.ofReal (((N_ov : ℝ) + (N_ov : ℝ) * (N_cr : ℝ)) * C_blk) *
          (if ENNReal.ofReal ((2 : ℝ) ^ k) < G y then ENNReal.ofReal ((2 : ℝ) ^ k) else 0) := by
      intro k
      by_cases hy : y ∈ Ω k
      · have hy' : ENNReal.ofReal ((2 : ℝ) ^ k) < G y := hy
        simp only [hy', ↓reduceIte]
        have hfin := (hA_fin_i k y).1
        have hnc := (hA_fin_i k y).2.1
        rw [tsum_eq_sum (s := hfin.toFinset) (fun i hi ↦ by
          simp only [Finite.mem_toFinset, mem_ofPred_eq, not_not] at hi; rw [hi, eNorm_zero])]
        calc ∑ i ∈ hfin.toFinset, ‖A k i y‖ₑ
          _ ≤ ∑ _ ∈ hfin.toFinset, ENNReal.ofReal (C_blk * (2 : ℝ) ^ k) :=
            Finset.sum_le_sum fun i _ ↦ by
              rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hA_bdd_good hgy k i)
          _ = (hfin.toFinset.card : ℝ≥0∞) * ENNReal.ofReal (C_blk * (2 : ℝ) ^ k) := by simp
          _ ≤ ((N_ov + N_ov * N_cr : ℕ) : ℝ≥0∞) * ENNReal.ofReal (C_blk * (2 : ℝ) ^ k) := by
            gcongr; rwa [← Set.ncard_eq_toFinset_card _ hfin]
          _ = ENNReal.ofReal (((N_ov : ℝ) + (N_ov : ℝ) * (N_cr : ℝ)) * C_blk) *
                ENNReal.ofReal ((2 : ℝ) ^ k) := by
            rw [← ENNReal.ofReal_natCast, Nat.cast_add, Nat.cast_mul,
              ← ENNReal.ofReal_mul (by positivity),
              ← ENNReal.ofReal_mul (by positivity)]
            congr 1; ring
      · have hy' : ¬ENNReal.ofReal ((2 : ℝ) ^ k) < G y := hy
        simp only [hy', ↓reduceIte, mul_zero]
        have h0 : ∀ i : (W k).S, ‖A k i y‖ₑ = 0 := fun i ↦ by
          rw [(hA_fin_i k y).2.2 hy i, eNorm_zero]
        simp [h0]
    calc ∑' k : ℤ, ∑' i : (W k).S, ‖A k i y‖ₑ
      _ ≤ ∑' k : ℤ, ENNReal.ofReal (((N_ov : ℝ) + (N_ov : ℝ) * (N_cr : ℝ)) * C_blk) *
            (if ENNReal.ofReal ((2 : ℝ) ^ k) < G y then ENNReal.ofReal ((2 : ℝ) ^ k) else 0) :=
        tsum_le_tsum hlevel
      _ = ENNReal.ofReal (((N_ov : ℝ) + (N_ov : ℝ) * (N_cr : ℝ)) * C_blk) *
            ∑' k : ℤ,
              (if ENNReal.ofReal ((2 : ℝ) ^ k) < G y then ENNReal.ofReal ((2 : ℝ) ^ k) else 0) :=
        ENNReal.tsum_mul_left
      _ ≤ ENNReal.ofReal (((N_ov : ℝ) + (N_ov : ℝ) * (N_cr : ℝ)) * C_blk) * (2 * G y) :=
        mul_le_mul_right (tsum_zpow_two_lt_le (G y)) _
      _ = ENNReal.ofReal C_dom * G y := by
        rw [← mul_assoc, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by positivity)]
        congr 2; dsimp only [C_dom]; ring
  -- Good-part functions `g_good k` and telescoping `∑' i, A k i y = g_good (k+1) y - g_good k y`
  let g_good : ℤ → Y → ℂ := fun k y ↦
    (if y ∈ Ω k then 0 else g y) + ∑' i : (W k).S, c k i * Complex.ofReal ((W k).φ i y)
  have htelesc : ∀ (k : ℤ) (y : Y),
      (∑' i : (W k).S, A k i y) = g_good (k + 1) y - g_good k y := fun k y ↦ by
    set J := ((W (k + 1)).finite_four_ball y).toFinset
    set I_fin := ((hA_fin_i k y).1.union ((W k).finite_four_ball y)).toFinset
    set I_all := I_fin ∪ J.biUnion fun j ↦
      ((W k).cross_overlap_finite (W (k + 1)) hD hBall (hΩ_mono k) j).1.toFinset
    have hA_tsum : ∑' i : (W k).S, A k i y = ∑ i ∈ I_all, A k i y :=
      tsum_eq_sum fun i hi ↦ by
        by_contra hne
        exact hi (Finset.mem_union_left _ (by
          simp only [I_fin, Finite.mem_toFinset, mem_union, mem_ofPred_eq]
          exact Or.inl hne))
    have hφk_zero : ∀ i ∉ I_all, (W k).φ i y = 0 := fun i hi ↦
      (W k).φ_eq_zero_of_notMem i y fun h3 ↦ hi (Finset.mem_union_left _ (by
        simp only [I_fin, Finite.mem_toFinset, mem_union, mem_ofPred_eq]
        exact Or.inr (by rw [mem_ball] at h3 ⊢; linarith [(W k).r_pos i.1 ((W k).subset i.2)])))
    have hφj_zero : ∀ j ∉ J, (W (k + 1)).φ j y = 0 := fun j hj ↦ by
      simp only [J, Finite.mem_toFinset, mem_ofPred_eq] at hj
      exact (W (k + 1)).φ_eq_zero_of_notMem j y fun h3 ↦ hj (by
        rw [mem_ball] at h3 ⊢; linarith [(W (k + 1)).r_pos j.1 ((W (k + 1)).subset j.2)])
    have hsum_φk : ∑ i ∈ I_all, (W k).φ i y = if y ∈ Ω k then 1 else 0 := by
      have hts : (∑' i : (W k).S, (W k).φ i y) = ∑ i ∈ I_all, (W k).φ i y :=
        tsum_eq_sum hφk_zero
      rw [← hts]
      split_ifs with hy
      · exact (W k).tsum_φ_of_mem y hy
      · exact (W k).tsum_φ_of_notMem y hy
    have hsum_A_term : ∀ i ∈ I_all, A k i y =
        (if y ∈ Ω (k + 1) then 0 else g y * Complex.ofReal ((W k).φ i y)) -
          c k i * Complex.ofReal ((W k).φ i y) +
          ∑ j ∈ J, (c (k + 1) j * Complex.ofReal ((W (k + 1)).φ j y * (W k).φ i y) +
            c_cross k i j * Complex.ofReal ((W (k + 1)).φ j y)) := fun i _ ↦ by
      dsimp only [A]; congr 1
      exact tsum_eq_sum fun j hj ↦ by simp [hφj_zero j hj]
    have hterm1 : ∑ i ∈ I_all,
          (if y ∈ Ω (k + 1) then (0 : ℂ) else g y * Complex.ofReal ((W k).φ i y)) =
        (if y ∈ Ω (k + 1) then 0 else g y) - (if y ∈ Ω k then 0 else g y) := by
      by_cases hy1 : y ∈ Ω (k + 1)
      · have hy0 : y ∈ Ω k := hΩ_mono k hy1
        simp [hy1, hy0]
      · simp only [hy1, ↓reduceIte, ← Finset.mul_sum, ← Complex.ofReal_sum, hsum_φk]
        by_cases hy0 : y ∈ Ω k <;> simp [hy0]
    have hterm2 : ∑ i ∈ I_all, c k i * Complex.ofReal ((W k).φ i y) =
        ∑' i : (W k).S, c k i * Complex.ofReal ((W k).φ i y) :=
      (tsum_eq_sum fun i hi ↦ by rw [hφk_zero i hi, Complex.ofReal_zero, mul_zero]).symm
    have hterm3 : ∑ i ∈ I_all, ∑ j ∈ J,
          (c (k + 1) j * Complex.ofReal ((W (k + 1)).φ j y * (W k).φ i y) +
            c_cross k i j * Complex.ofReal ((W (k + 1)).φ j y)) =
        ∑' j : (W (k + 1)).S, c (k + 1) j * Complex.ofReal ((W (k + 1)).φ j y) := by
      rw [Finset.sum_comm, tsum_eq_sum (s := J) (fun j hj ↦ by
        rw [hφj_zero j hj, Complex.ofReal_zero, mul_zero])]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.sum_add_distrib]
      have ha : ∑ i ∈ I_all, c (k + 1) j * Complex.ofReal ((W (k + 1)).φ j y * (W k).φ i y) =
          c (k + 1) j * Complex.ofReal ((W (k + 1)).φ j y) := by
        have hmul : ∀ i, c (k + 1) j * Complex.ofReal ((W (k + 1)).φ j y * (W k).φ i y) =
            (c (k + 1) j * Complex.ofReal ((W (k + 1)).φ j y)) * Complex.ofReal ((W k).φ i y) :=
          fun i ↦ by rw [Complex.ofReal_mul]; ring
        simp_rw [hmul, ← Finset.mul_sum, ← Complex.ofReal_sum, hsum_φk]
        have hyΩk : y ∈ Ω k := hΩ_mono k ((W (k + 1)).four_ball_subset j (by
          simp only [J, Finite.mem_toFinset, mem_ofPred_eq] at hj; exact hj))
        simp [hyΩk]
      have hb : ∑ i ∈ I_all, c_cross k i j * Complex.ofReal ((W (k + 1)).φ j y) = 0 := by
        rw [← Finset.sum_mul]
        have hsum_c : ∑ i ∈ I_all, c_cross k i j = ∑' i : (W k).S, c_cross k i j :=
          (tsum_eq_sum fun i hi ↦ hc_cross_zero k i j fun hinter ↦ hi (Finset.mem_union_right _
            (Finset.mem_biUnion.mpr ⟨j, hj, by simp [hinter]⟩))).symm
        rw [hsum_c, htsum_c_cross k j, zero_mul]
      rw [ha, hb, add_zero]
    rw [hA_tsum, Finset.sum_congr rfl hsum_A_term, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      hterm1, hterm2, hterm3]
    dsimp only [g_good]; ring
  -- Pointwise `HasSum` on `E_good`
  set ι := Σ k : ℤ, (W k).S
  have hι_count : Countable ι := by
    have : ∀ k : ℤ, Countable (W k).S := fun k ↦ (W k).countable.to_subtype
    infer_instance
  have hA_hasSum_good : ∀ {y : Y}, ‖g y‖ₑ ≤ ENNReal.ofReal C₀ * G y → G y < ⊤ →
      HasSum (fun p : ι ↦ A p.1 p.2 y) (g y) := fun {y} hgy hG_lt ↦ by
    have hnorm_sum_lt : (∑' p : ι, ‖A p.1 p.2 y‖ₑ) < ⊤ := by
      rw [tsum_sigma']
      exact (hA_dom_good hgy).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hG_lt)
    have hsumm_norm : Summable (fun p : ι ↦ ‖A p.1 p.2 y‖) := by
      have h1 : Summable (fun p : ι ↦ (‖A p.1 p.2 y‖₊ : ℝ)) := by
        rw [← ENNReal.tsum_coe_ne_top_iff_summable_coe]
        exact hnorm_sum_lt.ne
      exact h1
    have hsumm : Summable (fun p : ι ↦ A p.1 p.2 y) := hsumm_norm.of_norm
    have hsumm_k : Summable (fun k : ℤ ↦ ∑' i : (W k).S, A k i y) := hsumm.sigma
    have htsum_eq : ∑' p : ι, A p.1 p.2 y = ∑' k : ℤ, ∑' i : (W k).S, A k i y :=
      hsumm.tsum_sigma' (fun k ↦ hsumm.comp_injective sigma_mk_injective)
    -- Choose `N₀ : ℤ` with `G y ≤ 2^N₀`
    set N₀ : ℤ := max 0 (⌈Real.log ((G y).toReal + 1) / Real.log 2⌉)
    have hG_le_N0 : ∀ k : ℤ, N₀ ≤ k → y ∉ Ω k := fun k hk hy ↦ by
      have hpos : 0 < (G y).toReal + 1 := by positivity
      have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hle_exp : Real.log ((G y).toReal + 1) ≤ Real.log 2 * (N₀ : ℝ) := by
        have h1 : Real.log ((G y).toReal + 1) / Real.log 2 ≤ (N₀ : ℝ) :=
          le_trans (Int.le_ceil _) (by exact_mod_cast le_max_right _ _)
        have h2 := (div_le_iff₀ hlog2).mp h1
        linarith
      have h1 : (G y).toReal < (2 : ℝ) ^ N₀ := by
        calc (G y).toReal < (G y).toReal + 1 := lt_add_one _
          _ = Real.exp (Real.log ((G y).toReal + 1)) := (Real.exp_log hpos).symm
          _ ≤ Real.exp (Real.log 2 * (N₀ : ℝ)) := Real.exp_le_exp.mpr hle_exp
          _ = (2 : ℝ) ^ (N₀ : ℝ) := (Real.rpow_def_of_pos two_pos _).symm
          _ = (2 : ℝ) ^ N₀ := Real.rpow_intCast 2 N₀
      have h2 : (2 : ℝ) ^ N₀ ≤ (2 : ℝ) ^ k := zpow_le_zpow_right₀ (by norm_num) hk
      have h3 : G y ≤ ENNReal.ofReal ((2 : ℝ) ^ k) := by
        rw [← ENNReal.ofReal_toReal hG_lt.ne]
        exact ENNReal.ofReal_le_ofReal (h1.le.trans h2)
      exact not_lt.mpr h3 hy
    have hzero_above : ∀ k : ℤ, N₀ ≤ k → (∑' i : (W k).S, A k i y) = 0 := fun k hk ↦ by
      simp [(hA_fin_i k y).2.2 (hG_le_N0 k hk)]
    have hg_good_N0 : g_good N₀ y = g y := by
      have hnot : y ∉ Ω N₀ := hG_le_N0 N₀ le_rfl
      have hφ0 : ∀ i : (W N₀).S, (W N₀).φ i y = 0 := fun i ↦
        (W N₀).φ_eq_zero_of_notMem i y fun h3 ↦ hnot ((W N₀).four_ball_subset i (by
          rw [mem_ball] at h3 ⊢; linarith [(W N₀).r_pos i.1 ((W N₀).subset i.2)]))
      dsimp only [g_good]; simp [hnot, hφ0]
    have hg_good_bdd : ∀ k : ℤ, ‖g_good k y‖ ≤ (C₀ + (N_ov : ℝ) * C_c) * (2 : ℝ) ^ k := fun k ↦ by
      have h1 : ‖if y ∈ Ω k then (0 : ℂ) else g y‖ ≤ C₀ * (2 : ℝ) ^ k := by
        split_ifs with hy
        · rw [norm_zero]; positivity
        · have hle := hgy.trans (mul_le_mul_right (not_lt.mp hy) _)
          rw [← ENNReal.ofReal_mul hC₀_pos.le, ← ofReal_norm] at hle
          exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hle
      have h2 : ‖∑' i : (W k).S, c k i * Complex.ofReal ((W k).φ i y)‖ ≤
          (N_ov : ℝ) * C_c * (2 : ℝ) ^ k := by
        set F := ((W k).finite_four_ball y).toFinset
        rw [tsum_eq_sum (s := F) (fun i hi ↦ by
          simp only [F, Finite.mem_toFinset, mem_ofPred_eq] at hi
          have h0 := (W k).φ_eq_zero_of_notMem i y fun h3 ↦ hi (by
            rw [mem_ball] at h3 ⊢; linarith [(W k).r_pos i.1 ((W k).subset i.2)])
          simp [h0])]
        have hcard : (F.card : ℝ) ≤ (N_ov : ℝ) := by
          have hnc := (W k).ncard_four_ball_le y
          rw [hW_ov k, Set.ncard_eq_toFinset_card _ ((W k).finite_four_ball y)] at hnc
          exact_mod_cast hnc
        calc ‖∑ i ∈ F, c k i * Complex.ofReal ((W k).φ i y)‖
          _ ≤ ∑ i ∈ F, ‖c k i * Complex.ofReal ((W k).φ i y)‖ := norm_sum_le _ _
          _ ≤ ∑ _ ∈ F, (C_c * (2 : ℝ) ^ k) := Finset.sum_le_sum fun i _ ↦ by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ((W k).φ_nonneg i y)]
            exact (mul_le_mul (hc_bdd k i) ((W k).φ_le_one i y)
              ((W k).φ_nonneg i y) (by positivity)).trans_eq (mul_one _)
          _ = (F.card : ℝ) * (C_c * (2 : ℝ) ^ k) := by simp
          _ ≤ (N_ov : ℝ) * (C_c * (2 : ℝ) ^ k) :=
            mul_le_mul_of_nonneg_right hcard (by positivity)
          _ = (N_ov : ℝ) * C_c * (2 : ℝ) ^ k := by ring
      dsimp only [g_good]
      calc ‖(if y ∈ Ω k then 0 else g y) + ∑' i : (W k).S, c k i * Complex.ofReal ((W k).φ i y)‖
        _ ≤ ‖if y ∈ Ω k then (0 : ℂ) else g y‖ +
              ‖∑' i : (W k).S, c k i * Complex.ofReal ((W k).φ i y)‖ := norm_add_le _ _
        _ ≤ C₀ * (2 : ℝ) ^ k + (N_ov : ℝ) * C_c * (2 : ℝ) ^ k := add_le_add h1 h2
        _ = (C₀ + (N_ov : ℝ) * C_c) * (2 : ℝ) ^ k := by ring
    have hlim_tel : Tendsto (fun M : ℕ ↦ ∑ k ∈ Finset.Ico (N₀ - (M : ℤ)) N₀,
          ∑' i : (W k).S, A k i y) atTop (𝓝 (g y)) := by
      have htel_eq : ∀ M : ℕ,
          ∑ k ∈ Finset.Ico (N₀ - (M : ℤ)) N₀, (∑' i : (W k).S, A k i y) =
            g y - g_good (N₀ - (M : ℤ)) y := fun M ↦ by
        simp_rw [htelesc]
        induction M with
        | zero => simp [hg_good_N0]
        | succ M ih =>
          have hIco : Finset.Ico (N₀ - ((M + 1 : ℕ) : ℤ)) N₀ =
              insert (N₀ - ((M + 1 : ℕ) : ℤ)) (Finset.Ico (N₀ - (M : ℤ)) N₀) := by
            ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
          rw [hIco, Finset.sum_insert (by simp only [Finset.mem_Ico]; omega), ih]
          have hstep : N₀ - ((M + 1 : ℕ) : ℤ) + 1 = N₀ - (M : ℤ) := by omega
          rw [hstep]; ring
      simp_rw [htel_eq]
      have hzero_lim : Tendsto (fun M : ℕ ↦ g_good (N₀ - (M : ℤ)) y) atTop (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        refine squeeze_zero (fun _ ↦ norm_nonneg _)
          (fun M ↦ hg_good_bdd (N₀ - (M : ℤ))) ?_
        have hrew : ∀ M : ℕ, (C₀ + (N_ov : ℝ) * C_c) * (2 : ℝ) ^ (N₀ - (M : ℤ)) =
            ((C₀ + (N_ov : ℝ) * C_c) * (2 : ℝ) ^ N₀) * (1 / 2 : ℝ) ^ M := fun M ↦ by
          rw [zpow_sub₀ two_ne_zero, zpow_natCast, one_div, inv_pow]; ring
        simp_rw [hrew]
        simpa only [mul_zero] using
          (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul
            ((C₀ + (N_ov : ℝ) * C_c) * (2 : ℝ) ^ N₀)
      simpa only [sub_zero] using tendsto_const_nhds.sub hzero_lim
    have hsum_val : ∑' p : ι, A p.1 p.2 y = g y := by
      rw [htsum_eq]
      exact tsum_int_eq_limit_of_zero_above hsumm_k hzero_above hlim_tel
    rw [← hsum_val]
    exact hsumm.hasSum
  -- Define normalized atoms indexed by `ι` and inject into `ℕ`
  let lam₀ : ι → ℂ := fun p ↦
    Complex.ofReal (C_blk * (2 : ℝ) ^ p.1 * (μ (ball p.2.1 (15 * (W p.1).r p.2.1))).toReal)
  let a₀ : ι → Y → ℂ := fun p y ↦ (lam₀ p)⁻¹ * A p.1 p.2 y
  let z₀ : ι → Y := fun p ↦ p.2.1
  let R₀ : ι → ℝ := fun p ↦ 15 * (W p.1).r p.2.1
  have hlam₀_pos : ∀ p : ι,
      0 < C_blk * (2 : ℝ) ^ p.1 * (μ (ball (z₀ p) (R₀ p))).toReal := fun p ↦ by
    have hR := mul_pos (by norm_num : (0 : ℝ) < 15) ((W p.1).r_pos p.2.1 ((W p.1).subset p.2.2))
    have hv := ENNReal.toReal_pos (hBall (z₀ p) (R₀ p) hR).1.ne' (hBall (z₀ p) (R₀ p) hR).2.ne
    positivity
  have hlam₀_mul_a₀ : ∀ p y, lam₀ p • a₀ p y = A p.1 p.2 y := fun p y ↦ by
    dsimp only [a₀, smul_eq_mul]
    rw [← mul_assoc, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (hlam₀_pos p).ne'), one_mul]
  -- `ℓ¹` coefficient sum over `ι`
  have hlam₀_sum : ∑' p : ι, ‖lam₀ p‖ₑ ≤ ENNReal.ofReal C_at * ∫⁻ x, G x ∂μ := by
    rw [tsum_sigma']
    have hlevel : ∀ k : ℤ, ∑' i : (W k).S, ‖lam₀ ⟨k, i⟩‖ₑ ≤
        ENNReal.ofReal (C_blk * C_d * (30 : ℝ) ^ d) *
          (ENNReal.ofReal ((2 : ℝ) ^ k) * μ (Ω k)) := fun k ↦ by
      have hterm : ∀ i : (W k).S, ‖lam₀ ⟨k, i⟩‖ₑ =
          ENNReal.ofReal (C_blk * (2 : ℝ) ^ k) * μ (ball i.1 (15 * (W k).r i.1)) := fun i ↦ by
        have hri := (W k).r_pos i.1 ((W k).subset i.2)
        dsimp only [lam₀]
        rw [← ofReal_norm, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hlam₀_pos ⟨k, i⟩),
          ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_toReal (hBall i.1 (15 * (W k).r i.1) (by positivity)).2.ne]
      simp_rw [hterm, ENNReal.tsum_mul_left]
      calc ENNReal.ofReal (C_blk * (2 : ℝ) ^ k) * ∑' i : (W k).S, μ (ball i.1 (15 * (W k).r i.1))
        _ ≤ ENNReal.ofReal (C_blk * (2 : ℝ) ^ k) *
              (ENNReal.ofReal (C_d * (30 : ℝ) ^ d) * μ (Ω k)) :=
          mul_le_mul_right ((W k).tsum_measure_fifteen_ball_le hD) _
        _ = ENNReal.ofReal (C_blk * C_d * (30 : ℝ) ^ d) *
              (ENNReal.ofReal ((2 : ℝ) ^ k) * μ (Ω k)) := by
          rw [ENNReal.ofReal_mul hC_blk_pos.le]
          have h1 : ENNReal.ofReal C_blk * ENNReal.ofReal ((2 : ℝ) ^ k) *
                (ENNReal.ofReal (C_d * (30 : ℝ) ^ d) * μ (Ω k)) =
              (ENNReal.ofReal C_blk * ENNReal.ofReal (C_d * (30 : ℝ) ^ d)) *
                (ENNReal.ofReal ((2 : ℝ) ^ k) * μ (Ω k)) := by ring
          rw [h1, ← ENNReal.ofReal_mul hC_blk_pos.le]; congr 2; ring
    have hlayer : ∑' k : ℤ, ENNReal.ofReal ((2 : ℝ) ^ k) * μ (Ω k) ≤ 2 * ∫⁻ x, G x ∂μ := by
      have hind : ∀ k : ℤ, ENNReal.ofReal ((2 : ℝ) ^ k) * μ (Ω k) =
          ∫⁻ x, (if ENNReal.ofReal ((2 : ℝ) ^ k) < G x
            then ENNReal.ofReal ((2 : ℝ) ^ k) else 0) ∂μ :=
        fun k ↦ by
          have heq : (fun x ↦ if ENNReal.ofReal ((2 : ℝ) ^ k) < G x
                then ENNReal.ofReal ((2 : ℝ) ^ k) else 0) =
              (Ω k).indicator (fun _ ↦ ENNReal.ofReal ((2 : ℝ) ^ k)) := by
            ext x; by_cases hx : x ∈ Ω k
            · have hx' : ENNReal.ofReal ((2 : ℝ) ^ k) < G x := hx
              simp only [indicator_of_mem hx, hx', ↓reduceIte]
            · have hx' : ¬ENNReal.ofReal ((2 : ℝ) ^ k) < G x := hx
              simp only [indicator_of_notMem hx, hx', ↓reduceIte]
          rw [heq, lintegral_indicator (hΩ_meas k), setLIntegral_const]
      simp_rw [hind]
      rw [← lintegral_tsum fun k ↦
        (measurable_const.ite (hΩ_meas k) measurable_const).aemeasurable]
      calc ∫⁻ x, ∑' k : ℤ,
              (if ENNReal.ofReal ((2 : ℝ) ^ k) < G x then ENNReal.ofReal ((2 : ℝ) ^ k) else 0) ∂μ
        _ ≤ ∫⁻ x, 2 * G x ∂μ := lintegral_mono fun x ↦ tsum_zpow_two_lt_le (G x)
        _ = 2 * ∫⁻ x, G x ∂μ := lintegral_const_mul' _ _ (by norm_num)
    calc ∑' k : ℤ, ∑' i : (W k).S, ‖lam₀ ⟨k, i⟩‖ₑ
      _ ≤ ∑' k : ℤ, ENNReal.ofReal (C_blk * C_d * (30 : ℝ) ^ d) *
            (ENNReal.ofReal ((2 : ℝ) ^ k) * μ (Ω k)) := tsum_le_tsum hlevel
      _ = ENNReal.ofReal (C_blk * C_d * (30 : ℝ) ^ d) *
            ∑' k : ℤ, ENNReal.ofReal ((2 : ℝ) ^ k) * μ (Ω k) := ENNReal.tsum_mul_left
      _ ≤ ENNReal.ofReal (C_blk * C_d * (30 : ℝ) ^ d) * (2 * ∫⁻ x, G x ∂μ) :=
        mul_le_mul_right hlayer _
      _ = ENNReal.ofReal C_at * ∫⁻ x, G x ∂μ := by
        rw [← mul_assoc, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by positivity)]
        congr 2; dsimp only [C_at]; ring
  -- Re-index `ι` into `ℕ` via an injection `e : ι → ℕ` (padding outside `range e` with `0`)
  obtain ⟨e, he_inj⟩ := exists_injective_nat ι
  let lam : ℕ → ℂ := fun n ↦ if h : ∃ p : ι, e p = n then lam₀ h.choose else 0
  let a : ℕ → Y → ℂ := fun n ↦ if h : ∃ p : ι, e p = n then a₀ h.choose else 0
  let z : ℕ → Y := fun n ↦ if h : ∃ p : ι, e p = n then z₀ h.choose else y_base
  let R : ℕ → ℝ := fun n ↦ if h : ∃ p : ι, e p = n then R₀ h.choose else 1
  have hval_e : ∀ p : ι, lam (e p) = lam₀ p ∧ a (e p) = a₀ p ∧ z (e p) = z₀ p ∧ R (e p) = R₀ p :=
    fun p ↦ by
      have hex : ∃ q : ι, e q = e p := ⟨p, rfl⟩
      have hch : hex.choose = p := he_inj hex.choose_spec
      refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [lam, a, z, R, hex, ↓reduceDIte, hch]
  have hval_not : ∀ n : ℕ, n ∉ Set.range e → lam n = 0 ∧ a n = 0 ∧ z n = y_base ∧ R n = 1 :=
    fun n hn ↦ by
      have hnex : ¬∃ q : ι, e q = n := hn
      refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [lam, a, z, R, hnex, ↓reduceDIte]
  -- Pointwise domination and `HasSum` for the `ℕ`-indexed sequence
  have hdom_nat : ∀ᵐ y ∂μ, ∑' n : ℕ, ‖lam n • a n y‖ₑ ≤ ENNReal.ofReal C_dom * G y := by
    filter_upwards [hgood_ae] with y hy
    have heq : ∑' n : ℕ, ‖lam n • a n y‖ₑ = ∑' p : ι, ‖A p.1 p.2 y‖ₑ := by
      rw [← he_inj.tsum_eq (f := fun n ↦ ‖lam n • a n y‖ₑ)]
      · refine tsum_congr fun p ↦ ?_
        rw [(hval_e p).1, (hval_e p).2.1, hlam₀_mul_a₀]
      · intro n hn
        by_contra hnot
        exact hn (by dsimp only; rw [(hval_not n hnot).1, zero_smul, eNorm_zero])
    rw [heq, tsum_sigma']
    exact hA_dom_good hy.1
  have hhasSum_nat : ∀ᵐ y ∂μ, HasSum (fun n : ℕ ↦ lam n • a n y) (g y) := by
    filter_upwards [hgood_ae] with y hy
    have hcomp : (fun n : ℕ ↦ lam n • a n y) ∘ e = fun p : ι ↦ A p.1 p.2 y := by
      ext p; simp only [Function.comp_apply, (hval_e p).1, (hval_e p).2.1, hlam₀_mul_a₀]
    rw [← he_inj.hasSum_iff (f := fun n ↦ lam n • a n y), hcomp]
    · exact hA_hasSum_good hy.1 hy.2
    · intro n hn; rw [(hval_not n hn).1, zero_smul]
  -- Atom properties for every `n : ℕ`
  have hR_pos : ∀ n, 0 < R n := fun n ↦ by
    by_cases h : ∃ p : ι, e p = n
    · simp only [R, h, ↓reduceDIte]; dsimp only [R₀]
      exact mul_pos (by norm_num)
        ((W h.choose.1).r_pos h.choose.2.1 ((W h.choose.1).subset h.choose.2.2))
    · simp only [R, h, ↓reduceDIte]; exact zero_lt_one
  have ha_int : ∀ n, Integrable (a n) μ := fun n ↦ by
    by_cases h : ∃ p : ι, e p = n
    · simp only [a, h, ↓reduceDIte]; exact (hA_int_zero h.choose.1 h.choose.2).1.const_mul _
    · simp only [a, h, ↓reduceDIte]; exact integrable_zero _ _ _
  have ha_supp : ∀ n y, y ∉ ball (z n) (R n) → a n y = 0 := fun n y hy ↦ by
    by_cases h : ∃ p : ι, e p = n
    · simp only [a, z, R, h, ↓reduceDIte] at hy ⊢
      dsimp only [a₀]
      rw [hA_supp h.choose.1 h.choose.2 y hy, mul_zero]
    · simp only [a, h, ↓reduceDIte]; rfl
  have ha_eLp : ∀ n, eLpNorm (a n) ∞ μ ≤ (μ (ball (z n) (R n)))⁻¹ := fun n ↦ by
    by_cases h : ∃ p : ι, e p = n
    · simp only [a, z, R, h, ↓reduceDIte]
      set p := h.choose
      have hpos := hlam₀_pos p
      have hR := mul_pos (by norm_num : (0 : ℝ) < 15) ((W p.1).r_pos p.2.1 ((W p.1).subset p.2.2))
      have hv_pos := ENNReal.toReal_pos (hBall (z₀ p) (R₀ p) hR).1.ne' (hBall (z₀ p) (R₀ p) hR).2.ne
      rw [eLpNorm_exponent_top ((hA_int_zero p.1 p.2).1.const_mul _).aestronglyMeasurable]
      have hbound_real : eLpNormEssSup (a₀ p) μ ≤
          ENNReal.ofReal ((μ (ball (z₀ p) (R₀ p))).toReal⁻¹) := by
        refine eLpNormEssSup_le_of_ae_bound ?_
        filter_upwards [hgood_ae] with y hy
        dsimp only [a₀]
        rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos]
        calc (C_blk * (2 : ℝ) ^ p.1 * (μ (ball (z₀ p) (R₀ p))).toReal)⁻¹ * ‖A p.1 p.2 y‖
          _ ≤ (C_blk * (2 : ℝ) ^ p.1 * (μ (ball (z₀ p) (R₀ p))).toReal)⁻¹ *
                (C_blk * (2 : ℝ) ^ p.1) := by
            gcongr; exact hA_bdd_good hy.1 p.1 p.2
          _ = (μ (ball (z₀ p) (R₀ p))).toReal⁻¹ := by
            have hpow : (2 : ℝ) ^ p.1 ≠ 0 := (zpow_pos (by norm_num : (0 : ℝ) < 2) p.1).ne'
            field_simp [hC_blk_pos.ne', hpow, hv_pos.ne']
      refine hbound_real.trans_eq ?_
      rw [ENNReal.ofReal_inv_of_pos hv_pos, ENNReal.ofReal_toReal (hBall (z₀ p) (R₀ p) hR).2.ne]
    · simp only [a, h, ↓reduceDIte, eLpNorm_zero]; exact zero_le
  have ha_zero : ∀ n, ∫ y, a n y ∂μ = 0 := fun n ↦ by
    by_cases h : ∃ p : ι, e p = n
    · simp only [a, h, ↓reduceDIte]; dsimp only [a₀]
      rw [integral_const_mul, (hA_int_zero h.choose.1 h.choose.2).2, mul_zero]
    · simp only [a, h, ↓reduceDIte]; exact integral_zero _ _
  have hlam_sum_nat : ∑' n : ℕ, ‖lam n‖ₑ ≤ ENNReal.ofReal C_at * ∫⁻ x, G x ∂μ := by
    have heq : ∑' n : ℕ, ‖lam n‖ₑ = ∑' p : ι, ‖lam₀ p‖ₑ := by
      rw [← he_inj.tsum_eq (f := fun n ↦ ‖lam n‖ₑ)]
      · exact tsum_congr fun p ↦ by rw [(hval_e p).1]
      · intro n hn
        by_contra hnot
        exact hn (by dsimp only; rw [(hval_not n hnot).1, eNorm_zero])
    rw [heq]; exact hlam₀_sum
  -- Partial sum pointwise domination and convergence in `L¹(μ)` and `L²(μ)`
  have hpartial_ae : ∀ᵐ y ∂μ,
      (∀ N : ℕ, ‖g y - ∑ n ∈ Finset.range N, lam n • a n y‖ₑ ≤
        ENNReal.ofReal (C₀ + C_dom) * G y) ∧
      Tendsto (fun N : ℕ ↦ ‖g y - ∑ n ∈ Finset.range N, lam n • a n y‖ₑ) atTop (𝓝 0) := by
    filter_upwards [hgood_ae, hdom_nat, hhasSum_nat] with y hy hdom hhas
    refine ⟨fun N ↦ ?_, ?_⟩
    · calc ‖g y - ∑ n ∈ Finset.range N, lam n • a n y‖ₑ
        _ ≤ ‖g y‖ₑ + ‖∑ n ∈ Finset.range N, lam n • a n y‖ₑ := eNorm_sub_le
        _ ≤ ‖g y‖ₑ + ∑ n ∈ Finset.range N, ‖lam n • a n y‖ₑ :=
          add_le_add le_rfl (eNorm_sum_le _ _)
        _ ≤ ENNReal.ofReal C₀ * G y + ∑' n : ℕ, ‖lam n • a n y‖ₑ :=
          add_le_add hy.1 (sum_le_tsum _)
        _ ≤ ENNReal.ofReal C₀ * G y + ENNReal.ofReal C_dom * G y :=
          add_le_add le_rfl hdom
        _ = ENNReal.ofReal (C₀ + C_dom) * G y := by
          rw [ENNReal.ofReal_add hC₀_pos.le hC_dom_pos.le, add_mul]
    · have hsub : Tendsto (fun N : ℕ ↦ g y - ∑ n ∈ Finset.range N, lam n • a n y) atTop (𝓝 0) := by
        simpa only [sub_self] using (tendsto_const_nhds (x := g y)).sub hhas.tendsto_sum_nat
      simpa only [Function.comp_def, eNorm_zero] using
        (continuous_eNorm.tendsto (0 : ℂ)).comp hsub
  have hN_meas : ∀ N : ℕ,
      AEStronglyMeasurable (fun y ↦ g y - ∑ n ∈ Finset.range N, lam n • a n y) μ := fun N ↦
    hg.aestronglyMeasurable.sub
      (Finset.aestronglyMeasurable_fun_sum (Finset.range N) fun n _ ↦
        (ha_int n).aestronglyMeasurable.const_smul (lam n))
  have hL1_conv : Tendsto
      (fun N ↦ eLpNorm (fun y ↦ g y - ∑ n ∈ Finset.range N, lam n • a n y) 1 μ) atTop (𝓝 0) := by
    have heq : ∀ N : ℕ, eLpNorm (fun y ↦ g y - ∑ n ∈ Finset.range N, lam n • a n y) 1 μ =
        ∫⁻ y, ‖g y - ∑ n ∈ Finset.range N, lam n • a n y‖ₑ ∂μ := fun N ↦
      eLpNorm_one_eq_lintegral_eNorm (hN_meas N)
    simp_rw [heq]
    have h0 : (0 : ℝ≥0∞) = ∫⁻ _, (0 : ℝ≥0∞) ∂μ := (lintegral_zero).symm
    rw [h0]
    refine tendsto_lintegral_of_dominated_convergence'
      (fun y ↦ ENNReal.ofReal (C₀ + C_dom) * G y)
      (fun N ↦ (hN_meas N).eNorm)
      (fun N ↦ hpartial_ae.mono fun y hy ↦ hy.1 N)
      ((lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).trans_lt
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hG_fin)).ne
      (hpartial_ae.mono fun y hy ↦ hy.2)
  have hL2_conv : ∫⁻ x, G x ^ (2 : ℝ) ∂μ < ⊤ →
      Tendsto (fun N ↦ eLpNorm (fun y ↦ g y - ∑ n ∈ Finset.range N, lam n • a n y) 2 μ)
        atTop (𝓝 0) := fun hG2_fin ↦ by
    have heq : ∀ N : ℕ, eLpNorm (fun y ↦ g y - ∑ n ∈ Finset.range N, lam n • a n y) 2 μ =
        (∫⁻ y, ‖g y - ∑ n ∈ Finset.range N, lam n • a n y‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) :=
      fun N ↦ by
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top (hN_meas N)]
        norm_num
    simp_rw [heq]
    have hlim_sq : Tendsto
        (fun N ↦ ∫⁻ y, ‖g y - ∑ n ∈ Finset.range N, lam n • a n y‖ₑ ^ (2 : ℝ) ∂μ)
        atTop (𝓝 0) := by
      have h0 : (0 : ℝ≥0∞) = ∫⁻ _, (0 : ℝ≥0∞) ∂μ := lintegral_zero.symm
      rw [h0]
      refine tendsto_lintegral_of_dominated_convergence'
        (fun y ↦ ENNReal.ofReal ((C₀ + C_dom) ^ 2) * G y ^ (2 : ℝ))
        (fun N ↦ (hN_meas N).eNorm.pow_const 2)
        (fun N ↦ hpartial_ae.mono fun y hy ↦ by
          have h1 := ENNReal.rpow_le_rpow (hy.1 N) (by norm_num : (0 : ℝ) ≤ 2)
          rwa [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
            ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), Real.rpow_two] at h1)
        ((lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).trans_lt
          (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hG2_fin)).ne
        (hpartial_ae.mono fun y hy ↦ by
          simpa only [Function.comp_def, ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 2)] using
            (ENNReal.continuous_rpow_const (y := (2 : ℝ))).continuousAt.tendsto.comp hy.2)
    simpa only [Function.comp_def, ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] using
      (ENNReal.continuous_rpow_const (y := (1 / 2 : ℝ))).continuousAt.tendsto.comp hlim_sq
  exact ⟨lam, a, z, R, hR_pos, ha_int, ha_supp, ha_eLp, ha_zero,
    hlam_sum_nat, hdom_nat, hhasSum_nat, hL1_conv, hL2_conv⟩

end SteinAtomicDecomposition

end MeasureTheory
