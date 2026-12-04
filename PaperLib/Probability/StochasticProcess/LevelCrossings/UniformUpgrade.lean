module

public import PaperLib.Probability.StochasticProcess.LevelCrossings.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Int.Interval
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Pathwise Uniform Upgrade to Local Time, Lebesgue Variation, and Horizontal Roughness

Deterministic pathwise upgrade theorems following Chacon–Le Jan–Perkins–Taylor (1981) and
Lemieux (1983):

1. Upgrading uniform convergence of rescaled upcrossings along the polynomial spatial grids
   `G_k = {i * k⁻⁷ : |i| ≤ k⁸}` at scale `ε_k = k⁻⁶` to uniform convergence over all spatial
   levels `a ∈ ℝ` and all scales `ε → 0⁺`, and further uniformly over `t ∈ [0, T]` via time
   monotonicity of `U_{0, t}` and joint continuity of the local time `L(t, a)`.
2. Defining the `p`-th Lebesgue variation `lebesgueVariation p s t P w` along an arbitrary
   space partition `P`, proving its exact representation on uniform partitions
   `V_{s, t}(P^ε, w) = ε^p * K_{s, t}(ε, w)`, and upgrading uniform convergence of upcrossings to
   uniform convergence of `V_{0, t}(P, w) → c * t` simultaneously over all `t ∈ [0, T]` and all
   space partitions `P` with mesh `≤ ε → 0⁺` via the occupation-density formula.
3. Defining `IsHorizontallyRough` and proving that non-constant linear functions and every
   continuous path satisfying uniform Lebesgue variation convergence (with `c > 0`) are
   horizontally rough.

## Main declarations

* `ProbabilityTheory.polyGrid`: the polynomial spatial grid `G_k = {i * k⁻⁷ : |i| ≤ k⁸}`.
* `ProbabilityTheory.lebesgueVariation`: the `p`-th variation along a space partition `P`,
  `V_{s, t}(P, w) = ∑'_{n : ℤ} (P.pts (n + 1) - P.pts n)^p * (U + D)`.
* `ProbabilityTheory.lebesgueVariation_uniformPartition`: exact identity
  `lebesgueVariation p s t (uniformPartition ε hε) w = ε ^ p * levelCrossings s t ε w`.
* `ProbabilityTheory.tendsto_sup_upcrossings_of_polyGrid`: pathwise upgrade from polynomial-grid
  convergence at `ε_k = k⁻⁶` to `sup_{a ∈ ℝ} |ε^γ U_{0, t}(ε, w - a) - c * L a| → 0`.
* `ProbabilityTheory.tendsto_sup_time_upcrossings_of_forall_time`: time-uniform upgrade from
  fixed-time spatial-uniform convergence to `sup_{t ∈ [0, T], a ∈ ℝ}`.
* `ProbabilityTheory.tendsto_sup_downcrossings_of_upcrossings`: automatic downcrossing upgrade
  from `|U - D| ≤ 1`.
* `ProbabilityTheory.tendsto_sup_lebesgueVariation_of_upcrossings`: uniform convergence of
  `V_{0, t}(P, w) → c * t` over `t ∈ [0, T]` and all space partitions `P` with mesh `≤ ε → 0⁺`.
* `ProbabilityTheory.IsHorizontallyRough`, `ProbabilityTheory.isHorizontallyRough_linear`,
  `ProbabilityTheory.isHorizontallyRough_of_tendsto_lebesgueVariation`,
  `ProbabilityTheory.isHorizontallyRough_of_tendsto_sup_lebesgueVariation`: horizontal roughness
  predicate and deterministic criteria.
-/

@[expose] public section

open Filter MeasureTheory Set Topology

namespace ProbabilityTheory

/-! ### Polynomial spatial grid and uniform local-time upgrade -/

section PolyGridUpgrade

/-- The polynomial spatial grid `G_k = {i * k⁻⁷ : i ∈ ℤ, |i| ≤ k⁸}` used in the Chacon–Lemieux
uniform upgrade argument. -/
noncomputable def polyGrid (k : ℕ) : Finset ℝ :=
  (Finset.Icc (-(k ^ 8 : ℤ)) (k ^ 8 : ℤ)).image fun i : ℤ ↦ (i : ℝ) * ((k : ℝ) ^ (7 : ℕ))⁻¹

@[simp]
lemma mem_polyGrid_iff {k : ℕ} {x : ℝ} :
    x ∈ polyGrid k ↔ ∃ i : ℤ, -(k ^ 8 : ℤ) ≤ i ∧ i ≤ (k ^ 8 : ℤ) ∧
      (i : ℝ) * ((k : ℝ) ^ (7 : ℕ))⁻¹ = x := by
  simp only [polyGrid, Finset.mem_image, Finset.mem_Icc]
  exact ⟨fun ⟨i, ⟨h1, h2⟩, h3⟩ ↦ ⟨i, h1, h2, h3⟩, fun ⟨i, h1, h2, h3⟩ ↦ ⟨i, ⟨h1, h2⟩, h3⟩⟩

/-- For all `k ≥ 8`, `(k - 1)⁻⁶ - (k - 1)⁻⁷ > k⁻⁶`. -/
private lemma inv_pow6_sub_pow7_gt {k : ℕ} (hk : 8 ≤ k) :
    ((k : ℝ) ^ (6 : ℕ))⁻¹ < (((k - 1 : ℕ) : ℝ) ^ (6 : ℕ))⁻¹ -
      (((k - 1 : ℕ) : ℝ) ^ (7 : ℕ))⁻¹ := by
  set m : ℝ := ((k - 1 : ℕ) : ℝ)
  have hm_ge : (7 : ℝ) ≤ m := by dsimp [m]; exact_mod_cast (by omega : 7 ≤ k - 1)
  have hm_pos : 0 < m := by linarith
  have hk_eq : (k : ℝ) = m + 1 := by
    dsimp [m]; rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]; ring
  have hk_pos : 0 < (k : ℝ) := by linarith
  rw [show (m ^ (6 : ℕ))⁻¹ - (m ^ (7 : ℕ))⁻¹ = (m - 1) / m ^ (7 : ℕ) by
    field_simp [hm_pos.ne'], inv_eq_one_div,
    div_lt_div_iff₀ (pow_pos hk_pos 6) (pow_pos hm_pos 7), one_mul, hk_eq]
  have h1 : 0 < 5 * m ^ 6 + 9 * m ^ 5 + 5 * m ^ 4 - 5 * m ^ 3 - 9 * m ^ 2 - 5 * m - 1 := by
    have h2 : 5 * m ^ 3 ≤ m ^ 4 := by
      have : 5 * m ^ 3 ≤ m * m ^ 3 := mul_le_mul_of_nonneg_right (by linarith) (pow_pos hm_pos 3).le
      linarith [show m * m ^ 3 = m ^ 4 by ring]
    have h3 : 9 * m ^ 2 ≤ 2 * m ^ 4 := by
      have : 9 * m ^ 2 ≤ 2 * m ^ 2 * m ^ 2 :=
        mul_le_mul_of_nonneg_right (by nlinarith) (pow_pos hm_pos 2).le
      linarith [show 2 * m ^ 2 * m ^ 2 = 2 * m ^ 4 by ring]
    have h4 : 5 * m ≤ m ^ 4 := by
      have : 5 * m ≤ m ^ 3 * m := mul_le_mul_of_nonneg_right (by nlinarith) hm_pos.le
      linarith [show m ^ 3 * m = m ^ 4 by ring]
    have h5 : (1 : ℝ) ≤ m ^ 4 := one_le_pow₀ (by linarith)
    nlinarith [pow_pos hm_pos 6, pow_pos hm_pos 5, pow_pos hm_pos 4]
  have hpoly : (m + 1) ^ 6 * (m - 1) - m ^ 7 =
      5 * m ^ 6 + 9 * m ^ 5 + 5 * m ^ 4 - 5 * m ^ 3 - 9 * m ^ 2 - 5 * m - 1 := by ring
  linarith

/-- For `|a| ≤ k - 1` and `k ≥ 2`, there exists `x ∈ polyGrid k` with `x ≤ a < x + k⁻⁷` and
`x + k⁻⁷ ∈ polyGrid k`. -/
private lemma exists_polyGrid_bracket {k : ℕ} (hk : 2 ≤ k) {a : ℝ} (ha : |a| ≤ (k : ℝ) - 1) :
    ∃ x ∈ polyGrid k, x + ((k : ℝ) ^ (7 : ℕ))⁻¹ ∈ polyGrid k ∧
      x ≤ a ∧ a < x + ((k : ℝ) ^ (7 : ℕ))⁻¹ := by
  have hkpos : (0 : ℝ) < k := by positivity
  have hpow7 : (0 : ℝ) < (k : ℝ) ^ (7 : ℕ) := pow_pos hkpos 7
  set i : ℤ := Int.floor (a * (k : ℝ) ^ (7 : ℕ))
  have hi_le : (i : ℝ) ≤ a * (k : ℝ) ^ (7 : ℕ) := Int.floor_le _
  have hi_lt : a * (k : ℝ) ^ (7 : ℕ) < (i : ℝ) + 1 := Int.lt_floor_add_one _
  have habs_a : -(k : ℝ) + 1 ≤ a ∧ a ≤ (k : ℝ) - 1 := by
    have := abs_le.mp ha; exact ⟨by linarith [this.1], this.2⟩
  have hpow8 : (k : ℝ) * (k : ℝ) ^ (7 : ℕ) = (((k ^ 8 : ℤ) : ℝ)) := by push_cast; ring
  have h3 : (1 : ℝ) ≤ (k : ℝ) ^ (7 : ℕ) := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ k))
  have hi_lo : -(k ^ 8 : ℤ) ≤ i := by
    have h2 : (-(k : ℝ) + 1) * (k : ℝ) ^ (7 : ℕ) ≤ a * (k : ℝ) ^ (7 : ℕ) :=
      mul_le_mul_of_nonneg_right habs_a.1 hpow7.le
    have h1 : -(((k ^ 8 : ℤ) : ℝ)) < (i : ℝ) + 1 := by
      have hexp : (-(k : ℝ) + 1) * (k : ℝ) ^ (7 : ℕ) = -((k : ℝ) * (k : ℝ) ^ (7 : ℕ)) +
          (k : ℝ) ^ (7 : ℕ) := by ring
      linarith
    have h1' : -(k ^ 8 : ℤ) < i + 1 := by exact_mod_cast h1
    omega
  have hi1_hi : i + 1 ≤ (k ^ 8 : ℤ) := by
    have h2 : a * (k : ℝ) ^ (7 : ℕ) ≤ ((k : ℝ) - 1) * (k : ℝ) ^ (7 : ℕ) :=
      mul_le_mul_of_nonneg_right habs_a.2 hpow7.le
    have h1 : (i : ℝ) + 1 ≤ ((k ^ 8 : ℤ) : ℝ) := by
      have hexp : ((k : ℝ) - 1) * (k : ℝ) ^ (7 : ℕ) = (k : ℝ) * (k : ℝ) ^ (7 : ℕ) -
          (k : ℝ) ^ (7 : ℕ) := by ring
      linarith
    exact_mod_cast h1
  refine ⟨(i : ℝ) * ((k : ℝ) ^ (7 : ℕ))⁻¹, mem_polyGrid_iff.mpr ⟨i, hi_lo, by omega, rfl⟩,
    mem_polyGrid_iff.mpr ⟨i + 1, by omega, hi1_hi, by push_cast; ring⟩, ?_, ?_⟩
  · rw [← div_eq_mul_inv]; exact (div_le_iff₀ hpow7).mpr hi_le
  · rw [show (i : ℝ) * ((k : ℝ) ^ (7 : ℕ))⁻¹ + ((k : ℝ) ^ (7 : ℕ))⁻¹ =
        ((i : ℝ) + 1) / (k : ℝ) ^ (7 : ℕ) by ring]
    exact (lt_div_iff₀ hpow7).mpr hi_lt

/-- Pathwise Chacon–Lemieux spatial-and-scale uniform upgrade:
if `w` is continuous, `L` is continuous and vanishes outside `[-M, M]` where `|w r| ≤ M` on
`[0, t]`, and `k^{-6γ} U_{0, t}(k⁻⁶, w - x) → c * L x` uniformly over `x ∈ polyGrid k`, then
`ε^γ U_{0, t}(ε, w - a) → c * L a` uniformly over all `a ∈ ℝ` as `ε → 0⁺`. -/
theorem tendsto_sup_upcrossings_of_polyGrid {w L : ℝ → ℝ} (hw : Continuous w) (hL : Continuous L)
    {t γ c : ℝ} (hγ : 0 < γ) (hc : 0 ≤ c)
    (hsupp : ∀ a : ℝ, (∀ r ∈ Set.Icc 0 t, |w r| < |a|) → L a = 0)
    (hgrid : ∀ δ > 0, ∃ N : ℕ, ∀ k ≥ N, ∀ x ∈ polyGrid k,
      |(((k : ℝ) ^ (6 : ℕ))⁻¹) ^ γ * (upcrossings 0 t (((k : ℝ) ^ (6 : ℕ))⁻¹)
        (fun r ↦ w r - x) : ℝ) - c * L x| < δ) :
    ∀ δ > 0, ∃ ε₀ > 0, ∀ ε ∈ Set.Ioo 0 ε₀, ∀ a : ℝ,
      |ε ^ γ * (upcrossings 0 t ε (fun r ↦ w r - a) : ℝ) - c * L a| < δ := by
  intro δ hδ
  have hbdd_w : ∃ M : ℝ, 0 ≤ M ∧ ∀ r ∈ Set.Icc 0 t, |w r| ≤ M := by
    by_cases ht : 0 ≤ t
    · obtain ⟨M, hM⟩ :=
        ((isCompact_Icc (a := (0 : ℝ)) (b := t)).image hw).isBounded.subset_closedBall 0
      refine ⟨max M 0, le_max_right _ _, fun r hr ↦ ?_⟩
      have hwr : |w r| ≤ M := by simpa [Metric.mem_closedBall, Real.dist_eq] using hM ⟨r, hr, rfl⟩
      exact hwr.trans (le_max_left _ _)
    · exact ⟨0, le_rfl, fun _ hr ↦ (ht (hr.1.trans hr.2)).elim⟩
  obtain ⟨M, hM0, hbound⟩ := hbdd_w
  have hL_zero : ∀ a : ℝ, M < |a| → L a = 0 := fun a ha ↦
    hsupp a fun r hr ↦ (hbound r hr).trans_lt ha
  have hL_uc : UniformContinuous L := by
    rw [Metric.uniformContinuous_iff]; intro η hη
    obtain ⟨ρ, hρ, huc⟩ := Metric.uniformContinuousOn_iff.mp
      ((isCompact_Icc (a := -(M + 1)) (b := M + 1)).uniformContinuousOn_of_continuous
        hL.continuousOn) η hη
    refine ⟨min ρ 1, lt_min hρ one_pos, fun x y hxy ↦ ?_⟩
    have hxy1 : |x - y| < 1 := by simpa [Real.dist_eq] using hxy.trans_le (min_le_right _ _)
    by_cases hx : |x| ≤ M + 1
    · by_cases hy : |y| ≤ M + 1
      · exact huc x (abs_le.mp hx) y (abs_le.mp hy) (hxy.trans_le (min_le_left _ _))
      · have hxM : M < |x| := by
          have := abs_sub_abs_le_abs_sub y x; rw [abs_sub_comm] at this
          linarith [not_le.mp hy]
        rw [Real.dist_eq, hL_zero x hxM, hL_zero y (by linarith [not_le.mp hy]), sub_self, abs_zero]
        exact hη
    · have hyM : M < |y| := by have := abs_sub_abs_le_abs_sub x y; linarith [not_le.mp hx]
      rw [Real.dist_eq, hL_zero x (by linarith [not_le.mp hx]), hL_zero y hyM, sub_self, abs_zero]
      exact hη
  obtain ⟨B₀, hB₀⟩ := ((isCompact_Icc (a := -M) (b := M)).image hL).isBounded.subset_closedBall 0
  set B : ℝ := max (c * max B₀ 0) 1
  have hB_pos : 0 < B := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hL_bdd : ∀ a : ℝ, |c * L a| ≤ B := fun a ↦ by
    by_cases ha : |a| ≤ M
    · have h1 : |L a| ≤ B₀ := by
        simpa [Metric.mem_closedBall, Real.dist_eq] using hB₀ ⟨a, abs_le.mp ha, rfl⟩
      rw [abs_mul, abs_of_nonneg hc]
      exact (mul_le_mul_of_nonneg_left (h1.trans (le_max_left _ _)) hc).trans (le_max_left _ _)
    · rw [hL_zero a (not_le.mp ha), mul_zero, abs_zero]; exact hB_pos.le
  set δ₁ : ℝ := δ / 4
  have hδ₁ : 0 < δ₁ := by positivity
  obtain ⟨N₁, hN₁⟩ := hgrid δ₁ hδ₁
  obtain ⟨ρ, hρ, hL_mod⟩ := Metric.uniformContinuous_iff.mp hL_uc (δ₁ / (c + 1)) (by positivity)
  have hcL_mod : ∀ x y : ℝ, |x - y| < ρ → |c * L x - c * L y| < δ₁ := fun x y hxy ↦ by
    have h1 : |L x - L y| < δ₁ / (c + 1) := by simpa [Real.dist_eq] using hL_mod hxy
    rw [← mul_sub, abs_mul, abs_of_nonneg hc]
    calc c * |L x - L y| ≤ c * (δ₁ / (c + 1)) := mul_le_mul_of_nonneg_left h1.le hc
      _ < (c + 1) * (δ₁ / (c + 1)) := mul_lt_mul_of_pos_right (by linarith) (by positivity)
      _ = δ₁ := mul_div_cancel₀ δ₁ (by linarith)
  have hpow_cont : ContinuousAt (fun x : ℝ ↦ (x ^ (6 : ℕ)) ^ γ) 1 :=
    (continuous_pow 6).continuousAt.rpow_const (Or.inl (by norm_num : (1 : ℝ) ^ (6 : ℕ) ≠ 0))
  have hrat_hi : Tendsto (fun m : ℕ ↦ ((((m + 2 : ℕ) : ℝ) / (m : ℝ)) ^ (6 : ℕ)) ^ γ)
      atTop (𝓝 1) := by
    have h1 : Tendsto (fun m : ℕ ↦ ((m + 2 : ℕ) : ℝ) / (m : ℝ)) atTop (𝓝 1) := by
      have h0 : Tendsto (fun m : ℕ ↦ (1 : ℝ) + 2 / (m : ℝ)) atTop (𝓝 (1 + 0)) :=
        tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
      rw [add_zero] at h0
      refine h0.congr' (eventually_atTop.mpr ⟨1, fun m hm ↦ ?_⟩)
      have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      push_cast; field_simp [hm0]
    simpa [Function.comp_def] using hpow_cont.tendsto.comp h1
  have hrat_lo : Tendsto (fun m : ℕ ↦ ((((m - 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) ^ (6 : ℕ)) ^ γ)
      atTop (𝓝 1) := by
    have h1 : Tendsto (fun m : ℕ ↦ ((m - 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) atTop (𝓝 1) := by
      have h0 : Tendsto (fun m : ℕ ↦ (1 : ℝ) - 2 / ((m : ℝ) + 1)) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
      rw [sub_zero] at h0
      refine h0.congr' (eventually_atTop.mpr ⟨1, fun m hm ↦ ?_⟩)
      dsimp only
      have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
      rw [Nat.cast_sub hm, Nat.cast_add, Nat.cast_one]; field_simp [hm1]; ring
    simpa [Function.comp_def] using hpow_cont.tendsto.comp h1
  set η : ℝ := δ₁ / (B + δ₁)
  have hη : 0 < η := by positivity
  obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.mp hrat_hi) η hη
  obtain ⟨N₃, hN₃⟩ := (Metric.tendsto_atTop.mp hrat_lo) η hη
  obtain ⟨N₄, hN₄⟩ := exists_nat_gt (1 / ρ)
  obtain ⟨N₅, hN₅⟩ := exists_nat_gt (M + 4)
  set N : ℕ := max (max (max (max (N₁ + 2) (max N₂ N₃)) (max (N₄ + 1) N₅)) 10) 1
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  refine ⟨((N : ℝ) ^ (6 : ℕ))⁻¹, inv_pos.mpr (pow_pos hN_pos 6), fun ε hε a ↦ ?_⟩
  by_cases ha : M < |a|
  · rw [upcrossings_eq_zero_of_abs_gt fun r hr ↦ (hbound r hr).trans_lt ha, hL_zero a ha]
    simpa using hδ
  push Not at ha
  set s : ℝ := (ε⁻¹) ^ ((1 : ℝ) / 6)
  have hs_pos : 0 < s := Real.rpow_pos_of_pos (inv_pos.mpr hε.1) _
  have hs6 : s ^ (6 : ℕ) = ε⁻¹ := by
    dsimp [s]; rw [← Real.rpow_natCast, ← Real.rpow_mul (inv_pos.mpr hε.1).le]; norm_num
  have hN_lt_s : (N : ℝ) < s := by
    have h1 : (N : ℝ) ^ (6 : ℕ) < s ^ (6 : ℕ) := by
      rw [hs6]; exact (lt_inv_comm₀ hε.1 (pow_pos hN_pos 6)).mp hε.2
    by_contra hle; push Not at hle
    exact h1.not_ge (pow_le_pow_left₀ hs_pos.le hle 6)
  set m : ℕ := Nat.floor s
  have hm_ge : N ≤ m := Nat.le_floor hN_lt_s.le
  have hm_le_s : (m : ℝ) ≤ s := Nat.floor_le hs_pos.le
  have hs_lt_m1 : s < (m : ℝ) + 1 := Nat.lt_floor_add_one s
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hε_le : ε ≤ ((m : ℝ) ^ (6 : ℕ))⁻¹ := by
    rw [← inv_inv ε, inv_le_inv₀ (inv_pos.mpr hε.1) (pow_pos hm_pos 6), ← hs6]
    exact pow_le_pow_left₀ hm_pos.le hm_le_s 6
  have hε_gt : (((m + 1 : ℕ) : ℝ) ^ (6 : ℕ))⁻¹ < ε := by
    rw [← inv_inv ε, inv_lt_inv₀ (pow_pos (by positivity) 6) (inv_pos.mpr hε.1), ← hs6]
    push_cast; exact pow_lt_pow_left₀ hs_lt_m1 hs_pos.le (by norm_num)
  have ha_m1 : |a| ≤ ((m - 1 : ℕ) : ℝ) - 1 := by
    have h1 : M + 4 < (N₅ : ℝ) := hN₅
    have h2 : (N₅ : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show N₅ ≤ N by omega)
    have h3 : (N : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge
    rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]; linarith
  have ha_m2 : |a| ≤ ((m + 2 : ℕ) : ℝ) - 1 := by
    have h1 : ((m - 1 : ℕ) : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : m - 1 ≤ m + 2)
    linarith
  obtain ⟨x₁, hx₁_mem, _, hx₁_le, hx₁_lt⟩ := exists_polyGrid_bracket (by omega : 2 ≤ m - 1) ha_m1
  obtain ⟨x₂, _, hx₂'_mem, hx₂_le, hx₂_lt⟩ := exists_polyGrid_bracket (by omega : 2 ≤ m + 2) ha_m2
  set x₂' : ℝ := x₂ + (((m + 2 : ℕ) : ℝ) ^ (7 : ℕ))⁻¹
  have hgap1 := inv_pow6_sub_pow7_gt (k := m) (by omega)
  have hgap2 := inv_pow6_sub_pow7_gt (k := m + 2) (by omega)
  have hsub1 : a + ε ≤ x₁ + (((m - 1 : ℕ) : ℝ) ^ (6 : ℕ))⁻¹ := by linarith
  have hsub2 : x₂' + (((m + 2 : ℕ) : ℝ) ^ (6 : ℕ))⁻¹ ≤ a + ε := by
    have hstep : (((m + 2 : ℕ) : ℝ) ^ (6 : ℕ))⁻¹ + (((m + 2 : ℕ) : ℝ) ^ (7 : ℕ))⁻¹ <
        (((m + 1 : ℕ) : ℝ) ^ (6 : ℕ))⁻¹ := by
      have hm21_pos : (0 : ℝ) < ((m + 2 - 1 : ℕ) : ℝ) := by
        exact_mod_cast (show 0 < m + 2 - 1 by omega)
      have h1 : (((m + 2 : ℕ) : ℝ) ^ (7 : ℕ))⁻¹ ≤ ((((m + 2 - 1 : ℕ) : ℝ)) ^ (7 : ℕ))⁻¹ :=
        inv_anti₀ (pow_pos hm21_pos 7)
          (pow_le_pow_left₀ hm21_pos.le (by exact_mod_cast (by omega : m + 2 - 1 ≤ m + 2)) 7)
      have h2 : (m + 2 - 1 : ℕ) = m + 1 := by omega
      rw [h2] at hgap2 h1; linarith
    dsimp [x₂']; linarith
  have hm1_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < m - 1 by omega)
  have hm2_pos : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) := by positivity
  have hinv1_pos : 0 < (((m - 1 : ℕ) : ℝ) ^ (6 : ℕ))⁻¹ := inv_pos.mpr (pow_pos hm1_pos 6)
  have hinv2_pos : 0 < (((m + 2 : ℕ) : ℝ) ^ (6 : ℕ))⁻¹ := inv_pos.mpr (pow_pos hm2_pos 6)
  have hU_lo : upcrossings 0 t (((m - 1 : ℕ) : ℝ) ^ (6 : ℕ))⁻¹ (fun r ↦ w r - x₁) ≤
      upcrossings 0 t ε (fun r ↦ w r - a) :=
    upcrossings_mono_Icc hw hε.1 hx₁_le hsub1
  have hU_hi : upcrossings 0 t ε (fun r ↦ w r - a) ≤
      upcrossings 0 t (((m + 2 : ℕ) : ℝ) ^ (6 : ℕ))⁻¹ (fun r ↦ w r - x₂') :=
    upcrossings_mono_Icc hw hinv2_pos hx₂_lt.le hsub2
  have hg1 := hN₁ (m - 1) (by omega) x₁ hx₁_mem
  have hg2 := hN₁ (m + 2) (by omega) x₂' hx₂'_mem
  have hdist1 : |x₁ - a| < ρ := by
    have h1 : (((m - 1 : ℕ) : ℝ) ^ (7 : ℕ))⁻¹ < ρ := by
      have h2 : 1 / ρ < ((m - 1 : ℕ) : ℝ) := by
        have : (N₄ : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : N₄ ≤ m - 1)
        linarith
      have h3 : ((m - 1 : ℕ) : ℝ) ≤ ((m - 1 : ℕ) : ℝ) ^ (7 : ℕ) :=
        le_self_pow₀ (by exact_mod_cast (by omega : 1 ≤ m - 1)) (by norm_num)
      rw [inv_eq_one_div]; exact (div_lt_iff₀ (pow_pos hm1_pos 7)).mpr
        (by have := (div_lt_iff₀ hρ).mp h2; nlinarith)
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hx₁_le)]; linarith
  have hdist2 : |x₂' - a| < ρ := by
    have h1 : (((m + 2 : ℕ) : ℝ) ^ (7 : ℕ))⁻¹ < ρ := by
      have h2 : 1 / ρ < ((m + 2 : ℕ) : ℝ) := by
        have : (N₄ : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : N₄ ≤ m + 2)
        linarith
      have h3 : ((m + 2 : ℕ) : ℝ) ≤ ((m + 2 : ℕ) : ℝ) ^ (7 : ℕ) :=
        le_self_pow₀ (by exact_mod_cast (by omega : 1 ≤ m + 2)) (by norm_num)
      rw [inv_eq_one_div]; exact (div_lt_iff₀ (pow_pos hm2_pos 7)).mpr
        (by have := (div_lt_iff₀ hρ).mp h2; nlinarith)
    rw [abs_of_pos (sub_pos.mpr hx₂_lt)]; dsimp [x₂']; linarith
  have hL1 := hcL_mod x₁ a hdist1
  have hL2 := hcL_mod x₂' a hdist2
  set s₁ : ℝ := ((((m - 1 : ℕ) : ℝ) ^ (6 : ℕ))⁻¹) ^ γ
  set s₂ : ℝ := ((((m + 2 : ℕ) : ℝ) ^ (6 : ℕ))⁻¹) ^ γ
  have hs₁_pos : 0 < s₁ := Real.rpow_pos_of_pos hinv1_pos γ
  have hs₂_pos : 0 < s₂ := Real.rpow_pos_of_pos hinv2_pos γ
  have hrat_lo' : 1 - η < ε ^ γ / s₁ := by
    have hq : ((((m - 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) ^ (6 : ℕ)) ^ γ < ε ^ γ / s₁ := by
      dsimp [s₁]; rw [← Real.div_rpow hε.1.le hinv1_pos.le, div_inv_eq_mul]
      refine Real.rpow_lt_rpow (pow_nonneg (div_nonneg hm1_pos.le (by positivity)) 6) ?_ hγ
      rw [div_pow, div_eq_mul_inv, mul_comm]
      exact mul_lt_mul_of_pos_right hε_gt (pow_pos hm1_pos 6)
    have h3 : |((((m - 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) ^ (6 : ℕ)) ^ γ - 1| < η := by
      simpa [Real.dist_eq] using hN₃ m (by omega)
    linarith [(abs_lt.mp h3).1]
  have hrat_hi' : ε ^ γ / s₂ < 1 + η := by
    have hq : ε ^ γ / s₂ ≤ ((((m + 2 : ℕ) : ℝ) / (m : ℝ)) ^ (6 : ℕ)) ^ γ := by
      dsimp [s₂]; rw [← Real.div_rpow hε.1.le hinv2_pos.le, div_inv_eq_mul]
      refine Real.rpow_le_rpow (mul_nonneg hε.1.le (pow_pos hm2_pos 6).le) ?_ hγ.le
      rw [div_pow, div_eq_mul_inv, mul_comm (ε : ℝ) _]
      exact mul_le_mul_of_nonneg_left hε_le (pow_pos hm2_pos 6).le
    have h3 : |((((m + 2 : ℕ) : ℝ) / (m : ℝ)) ^ (6 : ℕ)) ^ γ - 1| < η := by
      simpa [Real.dist_eq] using hN₂ m (by omega)
    linarith [(abs_lt.mp h3).2]
  set U₁ : ℝ := (upcrossings 0 t (((m - 1 : ℕ) : ℝ) ^ (6 : ℕ))⁻¹ (fun r ↦ w r - x₁) : ℝ)
  set U₂ : ℝ := (upcrossings 0 t (((m + 2 : ℕ) : ℝ) ^ (6 : ℕ))⁻¹ (fun r ↦ w r - x₂') : ℝ)
  have hg1' : |s₁ * U₁ - c * L x₁| < δ₁ := hg1
  have hg2' : |s₂ * U₂ - c * L x₂'| < δ₁ := hg2
  have hU₁_bdd : s₁ * U₁ ≤ B + δ₁ := by
    linarith [(abs_lt.mp hg1').2, (abs_le.mp (hL_bdd x₁)).2]
  have hU₂_bdd : s₂ * U₂ ≤ B + δ₁ := by
    linarith [(abs_lt.mp hg2').2, (abs_le.mp (hL_bdd x₂')).2]
  have hη_mul : η * (B + δ₁) = δ₁ := div_mul_cancel₀ δ₁ (by positivity)
  have hδ_eq : 4 * δ₁ = δ := by dsimp [δ₁]; ring
  have hU₁_nn : 0 ≤ U₁ := Nat.cast_nonneg _
  have hU₂_nn : 0 ≤ U₂ := Nat.cast_nonneg _
  rw [abs_lt]; constructor
  · have hstep1 : ε ^ γ * U₁ ≤ ε ^ γ * (upcrossings 0 t ε (fun r ↦ w r - a) : ℝ) :=
      mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hU_lo) (Real.rpow_nonneg hε.1.le γ)
    have hstep2 : (1 - η) * (s₁ * U₁) ≤ ε ^ γ * U₁ := by
      have hmul := mul_le_mul_of_nonneg_right hrat_lo'.le (mul_nonneg hs₁_pos.le hU₁_nn)
      have heq : ε ^ γ / s₁ * (s₁ * U₁) = ε ^ γ * U₁ := by field_simp [hs₁_pos.ne']
      linarith
    have hstep3 : η * (s₁ * U₁) ≤ δ₁ :=
      (mul_le_mul_of_nonneg_left hU₁_bdd hη.le).trans_eq hη_mul
    have hlin : (1 - η) * (s₁ * U₁) = s₁ * U₁ - η * (s₁ * U₁) := by ring
    linarith [(abs_lt.mp hg1').1, (abs_lt.mp hL1).1]
  · have hstep1 : ε ^ γ * (upcrossings 0 t ε (fun r ↦ w r - a) : ℝ) ≤ ε ^ γ * U₂ :=
      mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hU_hi) (Real.rpow_nonneg hε.1.le γ)
    have hstep2 : ε ^ γ * U₂ ≤ (1 + η) * (s₂ * U₂) := by
      have hmul := mul_le_mul_of_nonneg_right hrat_hi'.le (mul_nonneg hs₂_pos.le hU₂_nn)
      have heq : ε ^ γ / s₂ * (s₂ * U₂) = ε ^ γ * U₂ := by field_simp [hs₂_pos.ne']
      linarith
    have hstep3 : η * (s₂ * U₂) ≤ δ₁ :=
      (mul_le_mul_of_nonneg_left hU₂_bdd hη.le).trans_eq hη_mul
    have hlin : (1 + η) * (s₂ * U₂) = s₂ * U₂ + η * (s₂ * U₂) := by ring
    linarith [(abs_lt.mp hg2').2, (abs_lt.mp hL2).2]

/-- Time-uniform upgrade: if `L : ℝ × ℝ → ℝ` is continuous on `[0, T] × ℝ`, vanishes outside
`|a| ≤ M` on `[0, T]`, is monotone in `t`, and for every fixed `t ∈ [0, T]` we have
`sup_{a ∈ ℝ} |ε^γ U_{0, t}(ε, w - a) - c * L(t, a)| → 0`, then the convergence holds uniformly
over `(t, a) ∈ [0, T] × ℝ`. -/
theorem tendsto_sup_time_upcrossings_of_forall_time {w : ℝ → ℝ} {L : ℝ → ℝ → ℝ}
    (hw : Continuous w) (hL : Continuous (Function.uncurry L)) {T γ c : ℝ} (hT : 0 ≤ T)
    (_hγ : 0 < γ) (hc : 0 ≤ c) (hL_mono : ∀ a, MonotoneOn (fun t ↦ L t a) (Set.Icc 0 T))
    (hL_zero : ∃ M : ℝ, ∀ t ∈ Set.Icc 0 T, ∀ a : ℝ, M < |a| → L t a = 0)
    (hfixed : ∀ t ∈ Set.Icc 0 T, ∀ δ > 0, ∃ ε₀ > 0, ∀ ε ∈ Set.Ioo 0 ε₀, ∀ a : ℝ,
      |ε ^ γ * (upcrossings 0 t ε (fun r ↦ w r - a) : ℝ) - c * L t a| < δ) :
    ∀ δ > 0, ∃ ε₀ > 0, ∀ ε ∈ Set.Ioo 0 ε₀, ∀ t ∈ Set.Icc 0 T, ∀ a : ℝ,
      |ε ^ γ * (upcrossings 0 t ε (fun r ↦ w r - a) : ℝ) - c * L t a| < δ := by
  intro δ hδ
  obtain ⟨M₀, hM₀⟩ := hL_zero
  set M : ℝ := max M₀ 0
  have hL_zero' : ∀ t ∈ Set.Icc 0 T, ∀ a : ℝ, M < |a| → L t a = 0 := fun t ht a ha ↦
    hM₀ t ht a ((le_max_left _ _).trans_lt ha)
  have hcomp : IsCompact (Set.Icc 0 T ×ˢ Set.Icc (-M) M) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨η, hη, huc⟩ := Metric.uniformContinuousOn_iff.mp
    (hcomp.uniformContinuousOn_of_continuous hL.continuousOn) (δ / (2 * (c + 1))) (by positivity)
  have hcL_time : ∀ t₁ ∈ Set.Icc 0 T, ∀ t₂ ∈ Set.Icc 0 T, |t₁ - t₂| < η → ∀ a : ℝ,
      |c * L t₁ a - c * L t₂ a| < δ / 2 := fun t₁ ht₁ t₂ ht₂ hdt a ↦ by
    by_cases ha : |a| ≤ M
    · have hdist : dist (t₁, a) (t₂, a) < η := by
        rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_self, abs_zero,
          max_eq_left (abs_nonneg _)]; exact hdt
      have h1 : |L t₁ a - L t₂ a| < δ / (2 * (c + 1)) := by
        simpa [Real.dist_eq] using huc (t₁, a) ⟨ht₁, abs_le.mp ha⟩ (t₂, a) ⟨ht₂, abs_le.mp ha⟩ hdist
      rw [← mul_sub, abs_mul, abs_of_nonneg hc]
      calc c * |L t₁ a - L t₂ a| ≤ c * (δ / (2 * (c + 1))) := mul_le_mul_of_nonneg_left h1.le hc
        _ < (c + 1) * (δ / (2 * (c + 1))) := mul_lt_mul_of_pos_right (by linarith) (by positivity)
        _ = δ / 2 := by field_simp [show c + 1 ≠ 0 by linarith]
    · rw [hL_zero' t₁ ht₁ a (not_le.mp ha), hL_zero' t₂ ht₂ a (not_le.mp ha), mul_zero, sub_self,
        abs_zero]; positivity
  obtain ⟨m, hm⟩ := exists_nat_gt (T / η)
  have hm_pos : 0 < max m 1 := lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _)
  set K : ℕ := max m 1
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hm_pos
  have hstep_lt : T / (K : ℝ) < η := by
    have h1 : T / η < (K : ℝ) := hm.trans_le (by exact_mod_cast le_max_left m 1)
    exact (div_lt_iff₀ hK_pos).mpr (by rw [mul_comm]; exact (div_lt_iff₀ hη).mp h1)
  let grid : Fin (K + 1) → ℝ := fun i ↦ (i.1 : ℝ) * (T / (K : ℝ))
  have hgrid_mem : ∀ i : Fin (K + 1), grid i ∈ Set.Icc 0 T := fun i ↦
    ⟨mul_nonneg (Nat.cast_nonneg _) (div_nonneg hT hK_pos.le), by
      have hi : (i.1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast Nat.le_of_lt_succ i.2
      calc (i.1 : ℝ) * (T / (K : ℝ)) ≤ (K : ℝ) * (T / (K : ℝ)) :=
            mul_le_mul_of_nonneg_right hi (div_nonneg hT hK_pos.le)
        _ = T := mul_div_cancel₀ T hK_pos.ne'⟩
  have hex : ∀ i : Fin (K + 1), ∃ ε₀ > 0, ∀ ε ∈ Set.Ioo 0 ε₀, ∀ a : ℝ,
      |ε ^ γ * (upcrossings 0 (grid i) ε (fun r ↦ w r - a) : ℝ) - c * L (grid i) a| < δ / 2 :=
    fun i ↦ hfixed (grid i) (hgrid_mem i) (δ / 2) (by positivity)
  choose εi hεi_pos hεi using hex
  set ε₀ : ℝ := Finset.univ.inf' Finset.univ_nonempty εi
  refine ⟨ε₀, (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hεi_pos i,
    fun ε hε t ht a ↦ ?_⟩
  rcases eq_or_lt_of_le hT with rfl | hTpos
  · have ht0 : t = 0 := le_antisymm ht.2 ht.1; subst ht0
    have h0 := hεi ⟨0, by omega⟩ ε ⟨hε.1, hε.2.trans_le (Finset.inf'_le εi (Finset.mem_univ _))⟩ a
    simp only [grid, Nat.cast_zero, zero_mul] at h0; linarith
  set j : ℕ := min (Nat.floor (t / (T / (K : ℝ)))) (K - 1)
  have hj_lt : j < K := by omega
  let i₁ : Fin (K + 1) := ⟨j, by omega⟩
  let i₂ : Fin (K + 1) := ⟨j + 1, by omega⟩
  have hstep_pos : 0 < T / (K : ℝ) := div_pos hTpos hK_pos
  have hbracket : grid i₁ ≤ t ∧ t ≤ grid i₂ := by
    have hfl_le : (Nat.floor (t / (T / (K : ℝ))) : ℝ) * (T / (K : ℝ)) ≤ t :=
      (le_div_iff₀ hstep_pos).mp (Nat.floor_le (div_nonneg ht.1 hstep_pos.le))
    have h1 : grid i₁ ≤ t := by
      dsimp [grid, i₁, j]
      have hmin : ((min (Nat.floor (t / (T / (K : ℝ)))) (K - 1) : ℕ) : ℝ) ≤
          (Nat.floor (t / (T / (K : ℝ))) : ℝ) := by exact_mod_cast min_le_left _ _
      exact (mul_le_mul_of_nonneg_right hmin hstep_pos.le).trans hfl_le
    have h2 : t ≤ grid i₂ := by
      dsimp [grid, i₂, j]
      by_cases hlt : Nat.floor (t / (T / (K : ℝ))) ≤ K - 1
      · rw [min_eq_left hlt]
        have hlt' : t / (T / (K : ℝ)) < (Nat.floor (t / (T / (K : ℝ))) : ℝ) + 1 :=
          Nat.lt_floor_add_one _
        push_cast; exact ((div_lt_iff₀ hstep_pos).mp hlt').le
      · rw [min_eq_right (by omega), show K - 1 + 1 = K by omega, mul_div_cancel₀ T hK_pos.ne']
        exact ht.2
    exact ⟨h1, h2⟩
  have hdiff : |grid i₂ - grid i₁| < η := by
    have heq : grid i₂ - grid i₁ = T / (K : ℝ) := by dsimp [grid, i₁, i₂]; push_cast; ring
    rw [heq, abs_of_pos hstep_pos]; exact hstep_lt
  have hU_lo : (upcrossings 0 (grid i₁) ε (fun r ↦ w r - a) : ℝ) ≤
      (upcrossings 0 t ε (fun r ↦ w r - a) : ℝ) :=
    Nat.cast_le.mpr (upcrossings_mono_time (by fun_prop) le_rfl hbracket.1)
  have hU_hi : (upcrossings 0 t ε (fun r ↦ w r - a) : ℝ) ≤
      (upcrossings 0 (grid i₂) ε (fun r ↦ w r - a) : ℝ) :=
    Nat.cast_le.mpr (upcrossings_mono_time (by fun_prop) le_rfl hbracket.2)
  have hL_lo : c * L (grid i₁) a ≤ c * L t a :=
    mul_le_mul_of_nonneg_left (hL_mono a (hgrid_mem i₁) ht hbracket.1) hc
  have hL_hi : c * L t a ≤ c * L (grid i₂) a :=
    mul_le_mul_of_nonneg_left (hL_mono a ht (hgrid_mem i₂) hbracket.2) hc
  have hb1 := hεi i₁ ε ⟨hε.1, hε.2.trans_le (Finset.inf'_le εi (Finset.mem_univ _))⟩ a
  have hb2 := hεi i₂ ε ⟨hε.1, hε.2.trans_le (Finset.inf'_le εi (Finset.mem_univ _))⟩ a
  have hLdiff := hcL_time (grid i₂) (hgrid_mem i₂) (grid i₁) (hgrid_mem i₁) hdiff a
  have hpow_nn : 0 ≤ ε ^ γ := Real.rpow_nonneg hε.1.le γ
  rw [abs_lt]; constructor
  · have h1 := mul_le_mul_of_nonneg_left hU_lo hpow_nn
    linarith [(abs_lt.mp hb1).1, (abs_lt.mp hLdiff).2, hL_hi]
  · have h1 := mul_le_mul_of_nonneg_left hU_hi hpow_nn
    linarith [(abs_lt.mp hb2).2, (abs_lt.mp hLdiff).2, hL_lo]

/-- Automatic downcrossing upgrade from uniform upcrossing convergence via `|U - D| ≤ 1`. -/
theorem tendsto_sup_downcrossings_of_upcrossings {w : ℝ → ℝ} {L : ℝ → ℝ → ℝ}
    (hw : Continuous w) {T γ c : ℝ} (hγ : 0 < γ)
    (hup : ∀ δ > 0, ∃ ε₀ > 0, ∀ ε ∈ Set.Ioo 0 ε₀, ∀ t ∈ Set.Icc 0 T, ∀ a : ℝ,
      |ε ^ γ * (upcrossings 0 t ε (fun r ↦ w r - a) : ℝ) - c * L t a| < δ) :
    ∀ δ > 0, ∃ ε₀ > 0, ∀ ε ∈ Set.Ioo 0 ε₀, ∀ t ∈ Set.Icc 0 T, ∀ a : ℝ,
      |ε ^ γ * (downcrossings 0 t ε (fun r ↦ w r - a) : ℝ) - c * L t a| < δ := by
  intro δ hδ
  obtain ⟨ε₁, hε₁, hup₁⟩ := hup (δ / 2) (by positivity)
  set ε₂ : ℝ := (δ / 2) ^ (1 / γ)
  refine ⟨min ε₁ ε₂, lt_min hε₁ (Real.rpow_pos_of_pos (by positivity) _), fun ε hε t ht a ↦ ?_⟩
  have hdiff : |(upcrossings 0 t ε (fun r ↦ w r - a) : ℝ) -
      (downcrossings 0 t ε (fun r ↦ w r - a) : ℝ)| ≤ 1 := by
    exact_mod_cast abs_sub_upcrossings_downcrossings_le_one
      (by fun_prop : Continuous fun r ↦ w r - a) 0 t ε
  have hεγ : ε ^ γ < δ / 2 := by
    have hlt : ε < ε₂ := hε.2.trans_le (min_le_right _ _)
    calc ε ^ γ < ε₂ ^ γ := Real.rpow_lt_rpow hε.1.le hlt hγ
      _ = δ / 2 := by
        dsimp [ε₂]; rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hγ.ne', Real.rpow_one]
  have h1 := hup₁ ε ⟨hε.1, hε.2.trans_le (min_le_left _ _)⟩ t ht a
  have h2 : |ε ^ γ * (downcrossings 0 t ε (fun r ↦ w r - a) : ℝ) -
      ε ^ γ * (upcrossings 0 t ε (fun r ↦ w r - a) : ℝ)| ≤ ε ^ γ := by
    rw [← mul_sub, abs_mul, abs_of_nonneg (Real.rpow_nonneg hε.1.le γ), abs_sub_comm]
    simpa using mul_le_mul_of_nonneg_left hdiff (Real.rpow_nonneg hε.1.le γ)
  linarith [abs_sub_le (ε ^ γ * (downcrossings 0 t ε (fun r ↦ w r - a) : ℝ))
    (ε ^ γ * (upcrossings 0 t ε (fun r ↦ w r - a) : ℝ)) (c * L t a)]

end PolyGridUpgrade

/-! ### Lebesgue variation along general space partitions -/

section LebesgueVariation

/-- The `p`-th Lebesgue variation `V_{s, t}(P, w)` along an arbitrary space partition `P` of `ℝ`,
summing `(P.pts (n + 1) - P.pts n)^p * (U + D)` over all cells `[P.pts n, P.pts (n+1)]`. -/
noncomputable def lebesgueVariation (p s t : ℝ) (P : SpacePartition) (w : ℝ → ℝ) : ℝ :=
  ∑' n : ℤ, (P.pts (n + 1) - P.pts n) ^ p *
    ((upcrossings s t (P.pts (n + 1) - P.pts n) (fun r ↦ w r - P.pts n) +
      downcrossings s t (P.pts (n + 1) - P.pts n) (fun r ↦ w r - P.pts n) : ℕ) : ℝ)

lemma lebesgueVariation_def (p s t : ℝ) (P : SpacePartition) (w : ℝ → ℝ) :
    lebesgueVariation p s t P w =
      ∑' n : ℤ, (P.pts (n + 1) - P.pts n) ^ p *
        ((upcrossings s t (P.pts (n + 1) - P.pts n) (fun r ↦ w r - P.pts n) +
          downcrossings s t (P.pts (n + 1) - P.pts n) (fun r ↦ w r - P.pts n) : ℕ) : ℝ) := rfl

lemma lebesgueVariation_nonneg (p s t : ℝ) (P : SpacePartition) (w : ℝ → ℝ) :
    0 ≤ lebesgueVariation p s t P w :=
  tsum_nonneg fun n ↦ mul_nonneg (Real.rpow_nonneg (P.sub_pts_pos n).le p) (Nat.cast_nonneg _)

@[simp]
lemma lebesgueVariation_of_le {p s t : ℝ} (hst : t ≤ s) (P : SpacePartition) (w : ℝ → ℝ) :
    lebesgueVariation p s t P w = 0 := by
  simp [lebesgueVariation_def, upcrossings_of_le hst, downcrossings_of_le hst]

/-- Exact identity `V_{s, t}(P^ε, w) = ε ^ p * K_{s, t}(ε, w)` on a uniform partition `P^ε`. -/
theorem lebesgueVariation_uniformPartition {w : ℝ → ℝ} (hw : Continuous w) (p s t : ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    lebesgueVariation p s t (uniformPartition ε hε) w = ε ^ p * (levelCrossings s t ε w : ℝ) := by
  rw [lebesgueVariation_def, levelCrossings_eq_tsum_upcrossings_add_downcrossings hw hε]
  have hsupp := finite_support_upcrossings_add_downcrossings hw hε (s := s) (t := t)
  have hstep : ∀ n : ℤ, (uniformPartition ε hε).pts (n + 1) - (uniformPartition ε hε).pts n = ε :=
    fun n ↦ by simp only [uniformPartition_pts, Int.cast_add, Int.cast_one]; ring
  have hpt : ∀ n : ℤ, (uniformPartition ε hε).pts n = (n : ℝ) * ε := fun n ↦ by
    simp only [uniformPartition_pts, mul_comm]
  simp_rw [hstep, hpt]
  have hz : ∀ k ∉ hsupp.toFinset, upcrossings s t ε (fun r ↦ w r - k * ε) +
      downcrossings s t ε (fun r ↦ w r - k * ε) = 0 := fun _ hk ↦
    by_contra fun h ↦ hk (hsupp.mem_toFinset.mpr h)
  rw [tsum_eq_sum (s := hsupp.toFinset) (fun k hk ↦ by simp [hz k hk]),
    tsum_eq_sum hz, Nat.cast_sum, Finset.mul_sum]

/-- Uniform convergence of `p`-th Lebesgue variation over all `t ∈ [0, T]` and all space partitions
`P` with mesh `≤ ε → 0⁺` (Lemieux's Lebesgue-partition criterion). -/
theorem tendsto_sup_lebesgueVariation_of_upcrossings {w : ℝ → ℝ} {L : ℝ → ℝ → ℝ}
    (hw : Continuous w) (hL : Continuous (Function.uncurry L)) {T p c : ℝ} (_hT : 0 ≤ T)
    (hp : 1 < p) (hc : 0 ≤ c)
    (hL_zero : ∀ t ∈ Set.Icc 0 T, ∀ a : ℝ, (∀ r ∈ Set.Icc 0 T, |w r| < |a|) → L t a = 0)
    (hocc : ∀ t ∈ Set.Icc 0 T, ∫ a : ℝ, L t a = t)
    (hup : ∀ δ > 0, ∃ ε₀ > 0, ∀ ε ∈ Set.Ioo 0 ε₀, ∀ t ∈ Set.Icc 0 T, ∀ a : ℝ,
      |ε ^ (p - 1) * (upcrossings 0 t ε (fun r ↦ w r - a) : ℝ) - (c / 2) * L t a| < δ) :
    ∀ δ > 0, ∃ ε₀ > 0, ∀ ε ∈ Set.Ioo 0 ε₀, ∀ P : SpacePartition, P.HasMeshLe ε →
      ∀ t ∈ Set.Icc 0 T, |lebesgueVariation p 0 t P w - c * t| < δ := by
  intro δ hδ
  have hγ : 0 < p - 1 := sub_pos.mpr hp
  obtain ⟨M₀, hM₀⟩ :=
    ((isCompact_Icc (a := (0 : ℝ)) (b := T)).image hw).isBounded.subset_closedBall 0
  set M : ℝ := max M₀ 1
  have hbound : ∀ r ∈ Set.Icc 0 T, |w r| ≤ M := fun r hr ↦
    (by simpa [Metric.mem_closedBall, Real.dist_eq] using hM₀ ⟨r, hr, rfl⟩ : |w r| ≤ M₀).trans
      (le_max_left _ _)
  have hL_vanish : ∀ t ∈ Set.Icc 0 T, ∀ a : ℝ, M < |a| → L t a = 0 := fun t ht a ha ↦
    hL_zero t ht a fun r hr ↦ (hbound r hr).trans_lt ha
  have hdn := tendsto_sup_downcrossings_of_upcrossings hw hγ hup
  have hUD : ∀ η > 0, ∃ ε₀ > 0, ∀ ε ∈ Set.Ioo 0 ε₀, ∀ t ∈ Set.Icc 0 T, ∀ a : ℝ,
      |ε ^ (p - 1) * ((upcrossings 0 t ε (fun r ↦ w r - a) +
        downcrossings 0 t ε (fun r ↦ w r - a) : ℕ) : ℝ) - c * L t a| < η := fun η hη ↦ by
    obtain ⟨ε₁, hε₁, hu⟩ := hup (η / 2) (by positivity)
    obtain ⟨ε₂, hε₂, hd⟩ := hdn (η / 2) (by positivity)
    refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun ε hε t ht a ↦ ?_⟩
    have h1 := hu ε ⟨hε.1, hε.2.trans_le (min_le_left _ _)⟩ t ht a
    have h2 := hd ε ⟨hε.1, hε.2.trans_le (min_le_right _ _)⟩ t ht a
    rw [Nat.cast_add, mul_add]
    have heq : ε ^ (p - 1) * (upcrossings 0 t ε (fun r ↦ w r - a) : ℝ) +
        ε ^ (p - 1) * (downcrossings 0 t ε (fun r ↦ w r - a) : ℝ) - c * L t a =
        (ε ^ (p - 1) * (upcrossings 0 t ε (fun r ↦ w r - a) : ℝ) - c / 2 * L t a) +
        (ε ^ (p - 1) * (downcrossings 0 t ε (fun r ↦ w r - a) : ℝ) - c / 2 * L t a) := by ring
    rw [heq]; exact (abs_add_le _ _).trans_lt (by linarith)
  set W : ℝ := 2 * (M + 1)
  have hW_pos : 0 < W := by have : 1 ≤ M := le_max_right _ _; positivity
  set η : ℝ := δ / (4 * W)
  have hη : 0 < η := by positivity
  obtain ⟨ε₁, hε₁, hUD₁⟩ := hUD η hη
  have hcomp : IsCompact (Set.Icc 0 T ×ˢ Set.Icc (-(M + 1)) (M + 1)) :=
    isCompact_Icc.prod isCompact_Icc
  obtain ⟨ε₂, hε₂, hLuc⟩ := Metric.uniformContinuousOn_iff.mp
    (hcomp.uniformContinuousOn_of_continuous hL.continuousOn) (η / (c + 1)) (by positivity)
  refine ⟨min (min ε₁ ε₂) 1, lt_min (lt_min hε₁ hε₂) one_pos, fun ε hε P hP t ht ↦ ?_⟩
  have hε1 : ε < ε₁ := hε.2.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hε2 : ε < ε₂ := hε.2.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hε_le1 : ε ≤ 1 := (hε.2.trans_le (min_le_right _ _)).le
  obtain ⟨n_lo, hn_lo⟩ := (P.tendsto_atBot.eventually (eventually_le_atBot (-(M + 1)))).exists
  obtain ⟨n_hi, hn_hi⟩ := (P.tendsto_atTop.eventually (eventually_ge_atTop (M + 1))).exists
  set F : Finset ℤ := Finset.Ico n_lo n_hi
  have hcell_zero : ∀ n : ℤ, n ∉ F → (P.pts (n + 1) - P.pts n) ^ p *
      ((upcrossings 0 t (P.pts (n + 1) - P.pts n) (fun r ↦ w r - P.pts n) +
        downcrossings 0 t (P.pts (n + 1) - P.pts n) (fun r ↦ w r - P.pts n) : ℕ) : ℝ) = 0 := by
    intro n hn; simp only [F, Finset.mem_Ico, not_and_or, not_le, not_lt] at hn
    have hM1 : (1 : ℝ) ≤ M := le_max_right _ _
    have habs_gt : M < |P.pts n| := by
      rcases hn with h1 | h2
      · have hle : P.pts n < -(M + 1) := (P.strictMono h1).trans_le hn_lo
        rw [abs_of_neg (by linarith)]; linarith
      · have hge : M + 1 ≤ P.pts n := hn_hi.trans (P.strictMono.monotone h2)
        rw [abs_of_pos (by linarith)]; linarith
    have hlt_w : ∀ r ∈ Set.Icc 0 t, |w r| < |P.pts n| := fun r hr ↦
      (hbound r ⟨hr.1, hr.2.trans ht.2⟩).trans_lt habs_gt
    rw [upcrossings_eq_zero_of_abs_gt hlt_w, downcrossings_eq_zero_of_abs_gt hlt_w]; simp
  have hV_fin : lebesgueVariation p 0 t P w = ∑ n ∈ F, (P.pts (n + 1) - P.pts n) ^ p *
      ((upcrossings 0 t (P.pts (n + 1) - P.pts n) (fun r ↦ w r - P.pts n) +
        downcrossings 0 t (P.pts (n + 1) - P.pts n) (fun r ↦ w r - P.pts n) : ℕ) : ℝ) :=
    tsum_eq_sum hcell_zero
  have hL_int : Integrable (fun a : ℝ ↦ c * L t a) volume := by
    have hcont_t : Continuous (fun a : ℝ ↦ c * L t a) :=
      continuous_const.mul (hL.comp (continuous_const.prodMk continuous_id))
    have h1 : IntegrableOn (fun a : ℝ ↦ c * L t a) (Set.Icc (-M) M) volume :=
      hcont_t.continuousOn.integrableOn_Icc
    rw [← integrable_indicator_iff measurableSet_Icc] at h1
    refine h1.congr (Eventually.of_forall fun a ↦ ?_)
    by_cases ha : a ∈ Set.Icc (-M) M
    · simp [Set.indicator_of_mem ha]
    · simp [Set.indicator_of_notMem ha,
        hL_vanish t ht a (by_contra fun h ↦ ha (abs_le.mp (not_lt.mp h)))]
  have hdisj : (F : Set ℤ).PairwiseDisjoint fun n ↦ Set.Ioc (P.pts n) (P.pts (n + 1)) := by
    intro n₁ _ n₂ _ hne
    refine Set.disjoint_left.mpr fun x hx1 hx2 ↦ hne ?_
    obtain ⟨_, _, huniq⟩ := P.existsUnique_mem_Ioc x
    exact (huniq n₁ hx1).trans (huniq n₂ hx2).symm
  have hct_int : c * t = ∑ n ∈ F, ∫ x in Set.Ioc (P.pts n) (P.pts (n + 1)), c * L t x := by
    have hIoc_eq : ∫ x in Set.Ioc (P.pts n_lo) (P.pts n_hi), c * L t x = c * t := by
      have heq : ∫ x in Set.Ioc (P.pts n_lo) (P.pts n_hi), c * L t x = ∫ x : ℝ, c * L t x := by
        refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_
        simp only [Set.mem_Ioc, not_and_or, not_lt, not_le] at hx
        have hM1 : (1 : ℝ) ≤ M := le_max_right _ _
        have hMx : M < |x| := by
          rcases hx with h1 | h2
          · rw [abs_of_neg (by linarith)]; linarith
          · rw [abs_of_pos (by linarith)]; linarith
        rw [hL_vanish t ht x hMx, mul_zero]
      rw [heq, integral_const_mul, hocc t ht]
    rw [← hIoc_eq]
    have hbi : Set.Ioc (P.pts n_lo) (P.pts n_hi) =
        ⋃ n ∈ F, Set.Ioc (P.pts n) (P.pts (n + 1)) := by
      ext x; simp only [Set.mem_Ioc, Set.mem_iUnion, F, Finset.mem_Ico]
      constructor
      · intro ⟨h1, h2⟩
        obtain ⟨n, hn, _⟩ := P.existsUnique_mem_Ioc x
        have hlo : n_lo ≤ n := by_contra fun hlt ↦
          (hn.2.trans (P.strictMono.monotone (Int.add_one_le_iff.mpr (not_le.mp hlt)))).not_gt h1
        exact ⟨n, ⟨hlo, P.strictMono.lt_iff_lt.mp (hn.1.trans_le h2)⟩, hn⟩
      · rintro ⟨n, ⟨hlo, hhi⟩, ⟨hx1, hx2⟩⟩
        exact ⟨(P.strictMono.monotone hlo).trans_lt hx1,
          hx2.trans (P.strictMono.monotone (Int.add_one_le_iff.mpr hhi))⟩
    rw [hbi, integral_biUnion_finset F (fun _ _ ↦ measurableSet_Ioc) hdisj
      (fun _ _ ↦ hL_int.integrableOn)]
  have hcell_bound : ∀ n ∈ F,
      |(P.pts (n + 1) - P.pts n) ^ p *
        ((upcrossings 0 t (P.pts (n + 1) - P.pts n) (fun r ↦ w r - P.pts n) +
          downcrossings 0 t (P.pts (n + 1) - P.pts n) (fun r ↦ w r - P.pts n) : ℕ) : ℝ) -
        ∫ x in Set.Ioc (P.pts n) (P.pts (n + 1)), c * L t x| ≤
      ∫ x in Set.Ioc (P.pts n) (P.pts (n + 1)),
        (Set.Icc (-(M + 1)) (M + 1)).indicator (fun _ ↦ 2 * η) x := by
    intro n _
    set d : ℝ := P.pts (n + 1) - P.pts n
    have hd_pos : 0 < d := P.sub_pts_pos n
    have hd_le : d ≤ ε := hP n
    set val : ℝ := d ^ (p - 1) * ((upcrossings 0 t d (fun r ↦ w r - P.pts n) +
      downcrossings 0 t d (fun r ↦ w r - P.pts n) : ℕ) : ℝ)
    have hdp : d ^ p * ((upcrossings 0 t d (fun r ↦ w r - P.pts n) +
        downcrossings 0 t d (fun r ↦ w r - P.pts n) : ℕ) : ℝ) = d * val := by
      dsimp [val]; rw [← mul_assoc]; congr 1
      rw [← Real.rpow_one_add' hd_pos.le (by linarith : 1 + (p - 1) ≠ 0)]; ring_nf
    have hval_int : d * val = ∫ _ in Set.Ioc (P.pts n) (P.pts (n + 1)), val := by
      rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioc,
        ENNReal.toReal_ofReal hd_pos.le]
    rw [hdp, hval_int, ← integral_sub (integrableOn_const (by simp)) hL_int.integrableOn]
    by_cases hhit : Set.Icc (P.pts n) (P.pts (n + 1)) ⊆ Set.Icc (-(M + 1)) (M + 1)
    · refine (abs_integral_le_integral_abs).trans ?_
      have hsub_int : IntegrableOn (fun x ↦ val - c * L t x)
          (Set.Ioc (P.pts n) (P.pts (n + 1))) volume :=
        (integrableOn_const (by simp)).sub hL_int.integrableOn
      have habs_int : IntegrableOn (fun x ↦ |val - c * L t x|)
          (Set.Ioc (P.pts n) (P.pts (n + 1))) volume :=
        hsub_int.norm.congr (Eventually.of_forall fun _ ↦ Real.norm_eq_abs _)
      refine setIntegral_mono_on habs_int
        ((integrableOn_const (by simp)).indicator measurableSet_Icc) measurableSet_Ioc fun x hx ↦ ?_
      have hx_sub : x ∈ Set.Icc (-(M + 1)) (M + 1) := hhit ⟨hx.1.le, hx.2⟩
      have hpn_sub : P.pts n ∈ Set.Icc (-(M + 1)) (M + 1) :=
        hhit ⟨le_rfl, (P.pts_lt_pts_succ n).le⟩
      rw [Set.indicator_of_mem hx_sub]
      have h1 : |val - c * L t (P.pts n)| < η :=
        hUD₁ d ⟨hd_pos, hd_le.trans_lt hε1⟩ t ht (P.pts n)
      have h2 : |c * L t (P.pts n) - c * L t x| ≤ η := by
        have hdist : dist (t, P.pts n) (t, x) < ε₂ := by
          rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_self, abs_zero,
            max_eq_right (abs_nonneg _), abs_sub_comm, abs_of_pos (sub_pos.mpr hx.1)]
          exact (sub_le_sub_right hx.2 _).trans_lt (hd_le.trans_lt hε2)
        have h3 : |L t (P.pts n) - L t x| < η / (c + 1) := by
          have := hLuc (t, P.pts n) ⟨ht, hpn_sub⟩ (t, x) ⟨ht, hx_sub⟩ hdist
          rwa [Function.uncurry_apply_pair, Function.uncurry_apply_pair, Real.dist_eq] at this
        rw [← mul_sub, abs_mul, abs_of_nonneg hc]
        calc c * |L t (P.pts n) - L t x| ≤ c * (η / (c + 1)) := mul_le_mul_of_nonneg_left h3.le hc
          _ ≤ (c + 1) * (η / (c + 1)) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          _ = η := mul_div_cancel₀ η (by linarith)
      linarith [abs_sub_le val (c * L t (P.pts n)) (c * L t x)]
    · have hdisjM : ∀ x ∈ Set.Icc (P.pts n) (P.pts (n + 1)), M < |x| := fun x hx ↦ by
        obtain ⟨y, hy, hynot⟩ := Set.not_subset.mp hhit
        have hy_gt : M + 1 < |y| := by_contra fun h ↦ hynot (abs_le.mp (not_lt.mp h))
        have hxy : |y - x| ≤ 1 := by
          rw [abs_le]; constructor <;> linarith [hx.1, hx.2, hy.1, hy.2, hd_le, hε_le1]
        linarith [abs_sub_abs_le_abs_sub y x]
      have hval0 : val = 0 := by
        have hlt_w : ∀ r ∈ Set.Icc 0 t, |w r| < |P.pts n| := fun r hr ↦
          (hbound r ⟨hr.1, hr.2.trans ht.2⟩).trans_lt
            (hdisjM (P.pts n) ⟨le_rfl, (P.pts_lt_pts_succ n).le⟩)
        dsimp [val]; rw [upcrossings_eq_zero_of_abs_gt hlt_w, downcrossings_eq_zero_of_abs_gt hlt_w]
        simp
      have hzero_int : ∫ x in Set.Ioc (P.pts n) (P.pts (n + 1)), (val - c * L t x) = 0 := by
        refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
        rw [hval0, hL_vanish t ht x (hdisjM x ⟨hx.1.le, hx.2⟩), mul_zero, sub_self]
      rw [hzero_int, abs_zero]
      exact setIntegral_nonneg measurableSet_Ioc fun x _ ↦
        Set.indicator_nonneg (fun _ _ ↦ by positivity) x
  rw [hV_fin, hct_int, ← Finset.sum_sub_distrib]
  have hsum_abs : |∑ n ∈ F, ((P.pts (n + 1) - P.pts n) ^ p *
        ((upcrossings 0 t (P.pts (n + 1) - P.pts n) (fun r ↦ w r - P.pts n) +
          downcrossings 0 t (P.pts (n + 1) - P.pts n) (fun r ↦ w r - P.pts n) : ℕ) : ℝ) -
        ∫ x in Set.Ioc (P.pts n) (P.pts (n + 1)), c * L t x)| ≤
      ∑ n ∈ F, ∫ x in Set.Ioc (P.pts n) (P.pts (n + 1)),
        (Set.Icc (-(M + 1)) (M + 1)).indicator (fun _ ↦ 2 * η) x :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hcell_bound)
  have hind_int : Integrable ((Set.Icc (-(M + 1)) (M + 1)).indicator (fun _ ↦ 2 * η)) volume :=
    (integrableOn_const (by simp)).integrable_indicator measurableSet_Icc
  have hsum_eq : ∑ n ∈ F, ∫ x in Set.Ioc (P.pts n) (P.pts (n + 1)),
        (Set.Icc (-(M + 1)) (M + 1)).indicator (fun _ ↦ 2 * η) x =
      ∫ x in (⋃ n ∈ F, Set.Ioc (P.pts n) (P.pts (n + 1))),
        (Set.Icc (-(M + 1)) (M + 1)).indicator (fun _ ↦ 2 * η) x :=
    (integral_biUnion_finset F (fun _ _ ↦ measurableSet_Ioc) hdisj
      (fun _ _ ↦ hind_int.integrableOn)).symm
  have hsum_le : ∑ n ∈ F, ∫ x in Set.Ioc (P.pts n) (P.pts (n + 1)),
        (Set.Icc (-(M + 1)) (M + 1)).indicator (fun _ ↦ 2 * η) x ≤
      ∫ x : ℝ, (Set.Icc (-(M + 1)) (M + 1)).indicator (fun _ ↦ 2 * η) x := by
    rw [hsum_eq]
    have hle := setIntegral_mono_set
      (s := ⋃ n ∈ F, Set.Ioc (P.pts n) (P.pts (n + 1))) (t := Set.univ) hind_int.integrableOn
      (Eventually.of_forall fun x ↦ Set.indicator_nonneg (fun _ _ ↦ by positivity) x)
      (Set.subset_univ _).eventuallySubset
    rwa [setIntegral_univ] at hle
  have htot : ∫ x : ℝ, (Set.Icc (-(M + 1)) (M + 1)).indicator (fun _ ↦ 2 * η) x = δ / 2 := by
    have hM1 : (1 : ℝ) ≤ M := le_max_right _ _
    rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, Measure.real_def,
      Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]
    dsimp [η, W]; field_simp [show 2 * (M + 1) ≠ 0 by linarith]; ring
  linarith

end LebesgueVariation

/-! ### Horizontal roughness -/

section HorizontalRoughness

/-- A continuous path `w` is *horizontally rough* on `[0, T]` if for every
`t ∈ (0, T]`, every vertical shift `ρ ∈ ℝ`, and every vanishing positive scale sequence
`ε_n → 0⁺`, the ratio `K_{0, t}(ε_n, w + ρ) / K_{0, t}(ε_n, w)` converges to `1`. -/
def IsHorizontallyRough (T : ℝ) (w : ℝ → ℝ) : Prop :=
  Continuous w ∧ ∀ t ∈ Set.Ioc 0 T, ∀ ρ : ℝ, ∀ ε : ℕ → ℝ,
    (∀ n, 0 < ε n) → Tendsto ε atTop (𝓝 0) →
    Tendsto (fun n ↦ (levelCrossings 0 t (ε n) (fun r ↦ w r + ρ) : ℝ) /
      (levelCrossings 0 t (ε n) w : ℝ)) atTop (𝓝 1)

/-- Any continuous path whose uniform `p`-th Lebesgue variation converges to `c * t` (`c > 0`)
for every vertical shift `ρ ∈ ℝ` is horizontally rough. -/
theorem isHorizontallyRough_of_tendsto_lebesgueVariation {w : ℝ → ℝ} (hw : Continuous w)
    {T p c : ℝ} (hc : 0 < c)
    (hvar : ∀ t ∈ Set.Ioc 0 T, ∀ ρ : ℝ,
      Tendsto (fun ε : ℝ ↦ ε ^ p * (levelCrossings 0 t ε (fun r ↦ w r + ρ) : ℝ))
        (𝓝[>] 0) (𝓝 (c * t))) :
    IsHorizontallyRough T w := by
  refine ⟨hw, fun t ht ρ ε hεpos hεlim ↦ ?_⟩
  have hε_nhds : Tendsto ε atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hεlim, Eventually.of_forall hεpos⟩
  have hnum := (hvar t ht ρ).comp hε_nhds
  have hden : Tendsto (fun n ↦ (ε n) ^ p * (levelCrossings 0 t (ε n) w : ℝ)) atTop (𝓝 (c * t)) := by
    have h0 := (hvar t ht 0).comp hε_nhds
    exact h0.congr fun n ↦ by simp [Function.comp_apply]
  have hct : c * t ≠ 0 := (mul_pos hc ht.1).ne'
  have hdiv : Tendsto (fun n ↦ ((ε n) ^ p * (levelCrossings 0 t (ε n) (fun r ↦ w r + ρ) : ℝ)) /
      ((ε n) ^ p * (levelCrossings 0 t (ε n) w : ℝ))) atTop (𝓝 ((c * t) / (c * t))) :=
    hnum.div hden hct
  rw [div_self hct] at hdiv
  exact hdiv.congr fun n ↦ mul_div_mul_left _ _ (Real.rpow_pos_of_pos (hεpos n) p).ne'

/-- Uniform convergence of `p`-th Lebesgue variation over all partitions with mesh `≤ ε` implies
horizontal roughness. -/
theorem isHorizontallyRough_of_tendsto_sup_lebesgueVariation {w : ℝ → ℝ} (hw : Continuous w)
    {T p c : ℝ} (hc : 0 < c)
    (hvar : ∀ δ > 0, ∃ ε₀ > 0, ∀ ε ∈ Set.Ioo 0 ε₀, ∀ P : SpacePartition, P.HasMeshLe ε →
      ∀ t ∈ Set.Icc 0 T, |lebesgueVariation p 0 t P w - c * t| < δ) :
    IsHorizontallyRough T w := by
  refine isHorizontallyRough_of_tendsto_lebesgueVariation hw (p := p) hc fun t ht ρ ↦ ?_
  rw [Metric.tendsto_nhdsWithin_nhds]; intro δ hδ
  obtain ⟨ε₀, hε₀, h⟩ := hvar δ hδ
  refine ⟨ε₀, hε₀, fun ε hεpos hεdist ↦ ?_⟩
  have hεpos' : 0 < ε := hεpos
  have hεlt : ε < ε₀ := by simpa [Real.dist_eq, abs_of_pos hεpos'] using hεdist
  have hP := h ε ⟨hεpos', hεlt⟩ (shiftedUniformPartition ε hεpos' ρ)
    (shiftedUniformPartition_hasMeshLe ε hεpos' ρ) t ⟨ht.1.le, ht.2⟩
  have hV_eq : lebesgueVariation p 0 t (shiftedUniformPartition ε hεpos' ρ) w =
      ε ^ p * (levelCrossings 0 t ε (fun r ↦ w r + ρ) : ℝ) := by
    have hwc : Continuous (fun r ↦ w r + ρ) := by fun_prop
    rw [← lebesgueVariation_uniformPartition hwc p 0 t hεpos',
      lebesgueVariation_def, lebesgueVariation_def]
    refine tsum_congr fun n ↦ ?_
    have hdiff : (shiftedUniformPartition ε hεpos' ρ).pts (n + 1) -
        (shiftedUniformPartition ε hεpos' ρ).pts n =
        (uniformPartition ε hεpos').pts (n + 1) - (uniformPartition ε hεpos').pts n := by
      simp only [shiftedUniformPartition_pts, uniformPartition_pts]; ring
    have hfn : (fun r ↦ w r - (shiftedUniformPartition ε hεpos' ρ).pts n) =
        fun r ↦ (w r + ρ) - (uniformPartition ε hεpos').pts n := by
      ext r; simp only [shiftedUniformPartition_pts, uniformPartition_pts]; ring
    rw [hdiff, hfn]
  simpa [Real.dist_eq, hV_eq] using hP

/-- Every non-constant linear function `r ↦ a * r + b` (`a ≠ 0`) is horizontally rough. -/
theorem isHorizontallyRough_linear {a b T : ℝ} (ha : a ≠ 0) :
    IsHorizontallyRough T (fun r ↦ a * r + b) := by
  refine isHorizontallyRough_of_tendsto_lebesgueVariation (by fun_prop) (p := 1) (abs_pos.mpr ha)
    fun t ht ρ ↦ ?_
  rw [Metric.tendsto_nhdsWithin_nhds]; intro δ hδ
  refine ⟨δ / 3, by positivity, fun ε hεpos hεdist ↦ ?_⟩
  have hεlt : ε < δ / 3 := by simpa [Real.dist_eq, abs_of_pos hεpos] using hεdist
  set v : ℝ → ℝ := fun r ↦ a * r + b + ρ
  have hv : Continuous v := by fun_prop
  have hK_eq : levelCrossings 0 t ε v = ∑' k : ℤ, (upcrossings 0 t ε (fun r ↦ v r - k * ε) +
      downcrossings 0 t ε (fun r ↦ v r - k * ε)) :=
    levelCrossings_eq_tsum_upcrossings_add_downcrossings hv hεpos
  set lo : ℝ := min (v 0) (v t); set hi : ℝ := max (v 0) (v t)
  have hlen : hi - lo = |a| * t := by
    dsimp [hi, lo, v]
    rcases lt_or_gt_of_ne ha with hneg | hpos
    · rw [min_eq_right (by nlinarith [ht.1]), max_eq_left (by nlinarith [ht.1]), abs_of_neg hneg]
      ring
    · rw [min_eq_left (by nlinarith [ht.1]), max_eq_right (by nlinarith [ht.1]), abs_of_pos hpos]
      ring
  have hcell : ∀ k : ℤ,
      upcrossings 0 t ε (fun r ↦ v r - k * ε) + downcrossings 0 t ε (fun r ↦ v r - k * ε) =
        if lo ≤ k * ε ∧ ((k + 1 : ℤ) : ℝ) * ε ≤ hi then 1 else 0 := fun k ↦ by
    have hstep : ((k + 1 : ℤ) : ℝ) * ε = k * ε + ε := by push_cast; ring
    have hmono : StrictMono v ∨ StrictAnti v := by
      rcases lt_or_gt_of_ne ha with hneg | hpos
      · exact Or.inr fun _ _ h ↦ by dsimp [v]; nlinarith
      · exact Or.inl fun _ _ h ↦ by dsimp [v]; nlinarith
    split_ifs with hmem
    · rcases hmono with hsm | hsa
      · have hlo : lo = v 0 := min_eq_left (hsm ht.1).le
        have hhi : hi = v t := max_eq_right (hsm ht.1).le
        have hD0 : downcrossings 0 t ε (fun r ↦ v r - k * ε) = 0 := by_contra fun h ↦ by
          obtain ⟨p, hp⟩ := Set.nonempty_of_ncard_ne_zero h
          rw [mem_upcrossingSet_sub_iff] at hp
          have := hsm hp.2.1; linarith [hp.2.2.2.1, hp.2.2.2.2.1, show 0 < ε from hεpos]
        have hU1 : upcrossings 0 t ε (fun r ↦ v r - k * ε) = 1 := by
          have hge : 1 ≤ upcrossings 0 t ε (fun r ↦ v r - k * ε) := by
            obtain ⟨u, r₂, h1, huv, h2, hwu, hwv, hmid⟩ := exists_upcrossing_of_le_of_ge
              (by fun_prop : Continuous fun r ↦ v r - k * ε) ht.1 hεpos (by linarith [hmem.1])
              (by linarith [hmem.2])
            exact (Set.ncard_pos (upcrossingSet_finite (by fun_prop))).mpr
              ⟨(u, r₂), ⟨h1, huv, h2, hwu, hwv, hmid⟩⟩
          have hle : upcrossings 0 t ε (fun r ↦ v r - k * ε) ≤ 1 :=
            (Set.ncard_le_one (upcrossingSet_finite (by fun_prop))).mpr fun p hp q hq ↦
              by_contra fun hne ↦ by
                rcases upcrossingSet_disjoint hp hq hne with hle | hle
                · have := hsm (hp.2.1.trans_le hle); linarith [hp.2.2.2.1, hq.2.2.2.1]
                · have := hsm (hq.2.1.trans_le hle); linarith [hp.2.2.2.1, hq.2.2.2.1]
          omega
        omega
      · have hlo : lo = v t := min_eq_right (hsa ht.1).le
        have hhi : hi = v 0 := max_eq_left (hsa ht.1).le
        have hU0 : upcrossings 0 t ε (fun r ↦ v r - k * ε) = 0 := by_contra fun h ↦ by
          obtain ⟨p, hp⟩ := Set.nonempty_of_ncard_ne_zero h
          have := hsa hp.2.1; linarith [hp.2.2.2.1, hp.2.2.2.2.1, show 0 < ε from hεpos]
        have hD1 : downcrossings 0 t ε (fun r ↦ v r - k * ε) = 1 := by
          have hge : 1 ≤ downcrossings 0 t ε (fun r ↦ v r - k * ε) := by
            obtain ⟨u, r₂, h1, huv, h2, hwu, hwv, hmid⟩ := exists_upcrossing_of_le_of_ge
              (by fun_prop : Continuous fun r ↦ ε - (v r - k * ε)) ht.1 hεpos
              (by linarith [hmem.2]) (by linarith [hmem.1])
            exact (Set.ncard_pos (upcrossingSet_finite (by fun_prop))).mpr
              ⟨(u, r₂), ⟨h1, huv, h2, hwu, hwv, hmid⟩⟩
          have hle : downcrossings 0 t ε (fun r ↦ v r - k * ε) ≤ 1 :=
            (Set.ncard_le_one (upcrossingSet_finite (by fun_prop))).mpr fun p hp q hq ↦
              by_contra fun hne ↦ by
                have hdisj := upcrossingSet_disjoint hp hq hne
                rw [mem_upcrossingSet_sub_iff] at hp hq
                rcases hdisj with hle | hle
                · have := hsa (hp.2.1.trans_le hle); linarith [hp.2.2.2.1, hq.2.2.2.1]
                · have := hsa (hq.2.1.trans_le hle); linarith [hp.2.2.2.1, hq.2.2.2.1]
          omega
        omega
    · have hbd : ∀ r ∈ Set.Icc 0 t, lo ≤ v r ∧ v r ≤ hi := fun r hr ↦ by
        rcases hmono with hsm | hsa
        · exact ⟨(min_le_left _ _).trans (hsm.monotone hr.1),
            (hsm.monotone hr.2).trans (le_max_right _ _)⟩
        · exact ⟨(min_le_right _ _).trans (hsa.antitone hr.2),
            (hsa.antitone hr.1).trans (le_max_left _ _)⟩
      have hU0 : upcrossings 0 t ε (fun r ↦ v r - k * ε) = 0 := by_contra fun h ↦ by
        obtain ⟨r₁, hr₁, hw₁⟩ := exists_eq_of_pos_upcrossings (Nat.pos_of_ne_zero h)
        obtain ⟨r₂, hr₂, hw₂⟩ := exists_eq_add_of_pos_upcrossings (Nat.pos_of_ne_zero h)
        exact hmem ⟨(hbd r₁ hr₁).1.trans_eq hw₁, by linarith [(hbd r₂ hr₂).2]⟩
      have hD0 : downcrossings 0 t ε (fun r ↦ v r - k * ε) = 0 := by_contra fun h ↦ by
        obtain ⟨⟨r₁, hr₁, hw₁⟩, ⟨r₂, hr₂, hw₂⟩⟩ :=
          exists_eq_of_pos_downcrossings (Nat.pos_of_ne_zero h)
        exact hmem ⟨(hbd r₁ hr₁).1.trans_eq hw₁, by linarith [(hbd r₂ hr₂).2]⟩
      omega
  set k₁ : ℤ := Int.ceil (lo / ε); set k₂ : ℤ := Int.floor (hi / ε) - 1
  have hiff : ∀ k : ℤ, (lo ≤ k * ε ∧ ((k + 1 : ℤ) : ℝ) * ε ≤ hi) ↔ k ∈ Finset.Icc k₁ k₂ := by
    intro k; simp only [Finset.mem_Icc, k₁, k₂]
    constructor
    · rintro ⟨h1, h2⟩
      have hfl : k + 1 ≤ Int.floor (hi / ε) := Int.le_floor.mpr ((le_div_iff₀ hεpos).mpr h2)
      exact ⟨Int.ceil_le.mpr ((div_le_iff₀ hεpos).mpr h1), by omega⟩
    · rintro ⟨h1, h2⟩
      exact ⟨(div_le_iff₀ hεpos).mp (Int.ceil_le.mp h1),
        (le_div_iff₀ hεpos).mp (Int.le_floor.mp (by omega : k + 1 ≤ Int.floor (hi / ε)))⟩
  have hK_card : levelCrossings 0 t ε v = (Finset.Icc k₁ k₂).card := by
    rw [hK_eq]; simp_rw [hcell, hiff]
    rw [tsum_eq_sum (s := Finset.Icc k₁ k₂) fun _ hk ↦
        ite_eq_right_iff.mpr fun h ↦ (hk h).elim,
      Finset.sum_congr rfl fun _ hk ↦ ite_eq_left_iff.mpr fun h ↦ (h hk).elim,
      Finset.sum_const_nat (fun _ _ ↦ rfl), mul_one]
  have hcard_bounds : (hi - lo) / ε - 2 ≤ ((Finset.Icc k₁ k₂).card : ℝ) ∧
      ((Finset.Icc k₁ k₂).card : ℝ) ≤ (hi - lo) / ε := by
    have h1 : (lo / ε) ≤ (k₁ : ℝ) ∧ (k₁ : ℝ) < lo / ε + 1 :=
      ⟨Int.le_ceil _, Int.ceil_lt_add_one _⟩
    have h2 : hi / ε - 2 < (k₂ : ℝ) ∧ (k₂ : ℝ) ≤ hi / ε - 1 := by
      dsimp [k₂]; push_cast
      exact ⟨by linarith [Int.sub_one_lt_floor (hi / ε)], by linarith [Int.floor_le (hi / ε)]⟩
    by_cases hle : k₁ ≤ k₂
    · have hcard : ((Finset.Icc k₁ k₂).card : ℝ) = (k₂ : ℝ) - (k₁ : ℝ) + 1 := by
        rw [Int.card_Icc]; have hnn : 0 ≤ k₂ + 1 - k₁ := by omega
        have hcast : (((k₂ + 1 - k₁).toNat : ℕ) : ℝ) = (k₂ : ℝ) + 1 - (k₁ : ℝ) := by
          exact_mod_cast Int.toNat_of_nonneg hnn
        linarith
      rw [hcard, sub_div]; constructor <;> linarith
    · have hemp : Finset.Icc k₁ k₂ = ∅ := Finset.Icc_eq_empty hle
      rw [hemp, Finset.card_empty, Nat.cast_zero]
      have hk12 : (k₂ : ℝ) + 1 ≤ (k₁ : ℝ) := by
        exact_mod_cast (Int.add_one_le_iff.mpr (not_le.mp hle))
      have hlo_hi : lo ≤ hi := min_le_max
      refine ⟨?_, div_nonneg (sub_nonneg.mpr hlo_hi) hεpos.le⟩
      rw [sub_div]; linarith
  rw [Real.dist_eq, Real.rpow_one]
  change |ε * (levelCrossings 0 t ε v : ℝ) - |a| * t| < δ
  rw [hK_card, ← hlen]
  have hlo' : hi - lo - 2 * ε ≤ ε * ((Finset.Icc k₁ k₂).card : ℝ) := by
    have := mul_le_mul_of_nonneg_left hcard_bounds.1 hεpos.le
    rw [mul_sub, mul_div_cancel₀ _ hεpos.ne'] at this; linarith
  have hhi' : ε * ((Finset.Icc k₁ k₂).card : ℝ) ≤ hi - lo := by
    have := mul_le_mul_of_nonneg_left hcard_bounds.2 hεpos.le
    rwa [mul_div_cancel₀ _ hεpos.ne'] at this
  rw [abs_lt]; constructor <;> linarith

end HorizontalRoughness

end ProbabilityTheory
