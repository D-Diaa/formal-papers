/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Multiplicative.Pretentious.AdditivePrimeEnergy
public import PaperLib.NumberTheory.Multiplicative.Pretentious.MajorArcs

import PaperLib.NumberTheory.Analytic.FareyArcs.Basic
import Mathlib.Data.Fintype.Pigeonhole

/-!
# Unified Prime-Shift-to-Short-Interval Reduction

Glues Pillars 2A, 2B (`PaperLib.NumberTheory.Multiplicative.Pretentious.AdditivePrimeEnergy`),
and 2C (`PaperLib.NumberTheory.Multiplicative.Pretentious.MajorArcs`) via Dirichlet's Diophantine
approximation theorem to reduce dyadic prime-shift $L^2$ averages of $1$-bounded
multiplicative functions directly to untwisted character-twisted short-interval $L^2$ averages.

## Main declarations

* `PaperLib.Pretentious.exists_coprime_dirichlet_approx`: Dirichlet's approximation theorem
  yielding coprime $a/q$ with $1 \le q \le Q$ and $|\alpha - a/q| \le 1 / (q (Q + 1))$.
* `PaperLib.Pretentious.shortIntervalTwistedL2_le_twistedShortIntervalL2`: endpoint comparison
  between the `[y, y + L)` and `(y, y + L]` twisted short-interval $L^2$ variances.
* `PaperLib.Pretentious.exists_primeShift_L2_le_of_shortInterval_bound`: the unified
  reduction from dyadic prime-shift $L^2$ averages to character-twisted short-interval $L^2$
  averages.
-/

public section

noncomputable section

open scoped BigOperators

namespace PaperLib.Pretentious

/-! ### Dirichlet's Diophantine approximation theorem -/

private lemma exists_dirichlet_approx_unreduced (α : ℝ) {Q : ℕ} (hQ : 1 ≤ Q) :
    ∃ (q₀ : ℕ) (a₀ : ℤ), 1 ≤ q₀ ∧ q₀ ≤ Q ∧
      |(q₀ : ℝ) * α - (a₀ : ℝ)| ≤ 1 / ((Q : ℝ) + 1) := by
  set N : ℕ := Q + 1
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hN_cast : (N : ℝ) = (Q : ℝ) + 1 := by dsimp [N]; push_cast; ring
  by_cases hlow : ∃ k ∈ Finset.Icc 1 Q, Int.fract ((k : ℝ) * α) < 1 / (N : ℝ)
  · rcases hlow with ⟨k, hk, hlt⟩
    rcases Finset.mem_Icc.mp hk with ⟨hk1, hkQ⟩
    refine ⟨k, ⌊(k : ℝ) * α⌋, hk1, hkQ, ?_⟩
    have hfr : (k : ℝ) * α - (⌊(k : ℝ) * α⌋ : ℝ) = Int.fract ((k : ℝ) * α) := rfl
    rw [hfr, abs_of_nonneg (Int.fract_nonneg _), ← hN_cast]
    exact hlt.le
  · by_cases hhi : ∃ k ∈ Finset.Icc 1 Q, (Q : ℝ) / (N : ℝ) ≤ Int.fract ((k : ℝ) * α)
    · rcases hhi with ⟨k, hk, hge⟩
      rcases Finset.mem_Icc.mp hk with ⟨hk1, hkQ⟩
      refine ⟨k, ⌊(k : ℝ) * α⌋ + 1, hk1, hkQ, ?_⟩
      have hfr : (k : ℝ) * α - ((⌊(k : ℝ) * α⌋ + 1 : ℤ) : ℝ) =
          Int.fract ((k : ℝ) * α) - 1 := by
        rw [Int.fract, Int.cast_add, Int.cast_one]; ring
      rw [hfr, abs_of_nonpos (by linarith [Int.fract_lt_one ((k : ℝ) * α)]), ← hN_cast]
      have h1 : 1 - (Q : ℝ) / (N : ℝ) = 1 / (N : ℝ) := by
        rw [hN_cast]; field_simp [hN_pos.ne']; ring
      linarith
    · push Not at hlow hhi
      let bucket : Fin Q → Fin (Q - 1) := fun i ↦
        have hi : i.1 + 1 ∈ Finset.Icc 1 Q := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        have hlo_i : 1 / (N : ℝ) ≤ Int.fract (((i.1 + 1 : ℕ) : ℝ) * α) := hlow (i.1 + 1) hi
        have hhi_i : Int.fract (((i.1 + 1 : ℕ) : ℝ) * α) < (Q : ℝ) / (N : ℝ) := hhi (i.1 + 1) hi
        have hge1 : 1 ≤ ⌊(N : ℝ) * Int.fract (((i.1 + 1 : ℕ) : ℝ) * α)⌋₊ :=
          (Nat.le_floor_iff (by positivity)).mpr <| by
            rw [Nat.cast_one]
            have := mul_le_mul_of_nonneg_left hlo_i hN_pos.le
            rwa [mul_one_div_cancel hN_pos.ne'] at this
        have hltQ : ⌊(N : ℝ) * Int.fract (((i.1 + 1 : ℕ) : ℝ) * α)⌋₊ < Q :=
          (Nat.floor_lt (by positivity)).mpr <| by
            have := mul_lt_mul_of_pos_left hhi_i hN_pos
            rwa [mul_div_cancel₀ _ hN_pos.ne'] at this
        ⟨⌊(N : ℝ) * Int.fract (((i.1 + 1 : ℕ) : ℝ) * α)⌋₊ - 1, by omega⟩
      have hcard : Fintype.card (Fin (Q - 1)) < Fintype.card (Fin Q) := by
        simp only [Fintype.card_fin]; omega
      obtain ⟨i, j, hij, hbij⟩ := Fintype.exists_ne_map_eq_of_card_lt bucket hcard
      have hfl_eq : ⌊(N : ℝ) * Int.fract (((i.1 + 1 : ℕ) : ℝ) * α)⌋₊ =
          ⌊(N : ℝ) * Int.fract (((j.1 + 1 : ℕ) : ℝ) * α)⌋₊ := by
        have hval := congrArg Fin.val hbij
        dsimp only [bucket] at hval
        have hi1 : 1 ≤ ⌊(N : ℝ) * Int.fract (((i.1 + 1 : ℕ) : ℝ) * α)⌋₊ :=
          (Nat.le_floor_iff (by positivity)).mpr <| by
            rw [Nat.cast_one]
            have hlo_i := hlow (i.1 + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
            have := mul_le_mul_of_nonneg_left hlo_i hN_pos.le
            rwa [mul_one_div_cancel hN_pos.ne'] at this
        have hj1 : 1 ≤ ⌊(N : ℝ) * Int.fract (((j.1 + 1 : ℕ) : ℝ) * α)⌋₊ :=
          (Nat.le_floor_iff (by positivity)).mpr <| by
            rw [Nat.cast_one]
            have hlo_j := hlow (j.1 + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
            have := mul_le_mul_of_nonneg_left hlo_j hN_pos.le
            rwa [mul_one_div_cancel hN_pos.ne'] at this
        omega
      have hne_val : i.1 ≠ j.1 := fun h ↦ hij (Fin.ext h)
      have hpair : ∃ k₁ k₂ : ℕ, 1 ≤ k₁ ∧ k₁ < k₂ ∧ k₂ ≤ Q ∧
          ⌊(N : ℝ) * Int.fract ((k₁ : ℝ) * α)⌋₊ = ⌊(N : ℝ) * Int.fract ((k₂ : ℝ) * α)⌋₊ := by
        rcases lt_or_gt_of_ne hne_val with hlt | hgt
        · exact ⟨i.1 + 1, j.1 + 1, by omega, by omega, by omega, hfl_eq⟩
        · exact ⟨j.1 + 1, i.1 + 1, by omega, by omega, by omega, hfl_eq.symm⟩
      rcases hpair with ⟨k₁, k₂, hk₁, hk₁₂, hk₂, hfeq⟩
      refine ⟨k₂ - k₁, ⌊(k₂ : ℝ) * α⌋ - ⌊(k₁ : ℝ) * α⌋, by omega, by omega, ?_⟩
      have hdiff_eq : ((k₂ - k₁ : ℕ) : ℝ) * α - ((⌊(k₂ : ℝ) * α⌋ - ⌊(k₁ : ℝ) * α⌋ : ℤ) : ℝ) =
          Int.fract ((k₂ : ℝ) * α) - Int.fract ((k₁ : ℝ) * α) := by
        rw [Nat.cast_sub hk₁₂.le, Int.cast_sub, Int.fract, Int.fract]; ring
      rw [hdiff_eq, ← hN_cast]
      set m : ℕ := ⌊(N : ℝ) * Int.fract ((k₁ : ℝ) * α)⌋₊
      have hm1_lo : (m : ℝ) ≤ (N : ℝ) * Int.fract ((k₁ : ℝ) * α) :=
        Nat.floor_le (by positivity)
      have hm1_hi : (N : ℝ) * Int.fract ((k₁ : ℝ) * α) < (m : ℝ) + 1 :=
        Nat.lt_floor_add_one _
      have hm2_lo : (m : ℝ) ≤ (N : ℝ) * Int.fract ((k₂ : ℝ) * α) := by
        rw [show m = ⌊(N : ℝ) * Int.fract ((k₂ : ℝ) * α)⌋₊ from hfeq]
        exact Nat.floor_le (by positivity)
      have hm2_hi : (N : ℝ) * Int.fract ((k₂ : ℝ) * α) < (m : ℝ) + 1 := by
        rw [show m = ⌊(N : ℝ) * Int.fract ((k₂ : ℝ) * α)⌋₊ from hfeq]
        exact Nat.lt_floor_add_one _
      have habs_mul : |(N : ℝ) * (Int.fract ((k₂ : ℝ) * α) - Int.fract ((k₁ : ℝ) * α))| ≤ 1 := by
        rw [mul_sub, abs_le]; constructor <;> linarith
      rw [abs_mul, abs_of_pos hN_pos] at habs_mul
      exact (le_div_iff₀ hN_pos).mpr (by linarith)

/-- **Dirichlet's Diophantine Approximation Theorem**: for every real `α` and `Q ≥ 1`,
there exist coprime `a : ℤ` and `1 ≤ q ≤ Q` with `|α - a / q| ≤ 1 / (q * (Q + 1))`. -/
theorem exists_coprime_dirichlet_approx (α : ℝ) {Q : ℕ} (hQ : 1 ≤ Q) :
    ∃ (q : ℕ) (a : ℤ), 1 ≤ q ∧ q ≤ Q ∧ a.natAbs.Coprime q ∧
      |α - (a : ℝ) / (q : ℝ)| ≤ 1 / ((q : ℝ) * ((Q : ℝ) + 1)) := by
  obtain ⟨q₀, a₀, hq₀1, hq₀Q, happrox⟩ := exists_dirichlet_approx_unreduced α hQ
  set g : ℕ := Nat.gcd a₀.natAbs q₀
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right a₀.natAbs (by omega)
  have hg_dvd_q : g ∣ q₀ := Nat.gcd_dvd_right a₀.natAbs q₀
  have hg_dvd_a : (g : ℤ) ∣ a₀ := Int.natCast_dvd.mpr (Nat.gcd_dvd_left a₀.natAbs q₀)
  set q : ℕ := q₀ / g
  set a : ℤ := a₀ / (g : ℤ)
  have hq1 : 1 ≤ q := Nat.div_pos (Nat.le_of_dvd (by omega) hg_dvd_q) hg_pos
  have hq_le_q₀ : q ≤ q₀ := Nat.div_le_self q₀ g
  have hga : (g : ℤ) * a = a₀ := Int.mul_ediv_cancel' hg_dvd_a
  have hgq : g * q = q₀ := Nat.mul_div_cancel' hg_dvd_q
  have ha_abs : a.natAbs = a₀.natAbs / g := by
    have hmul : g * a.natAbs = a₀.natAbs := by
      have := congrArg Int.natAbs hga
      rwa [Int.natAbs_mul, Int.natAbs_natCast] at this
    rw [← hmul, Nat.mul_div_cancel_left _ hg_pos]
  have hcop : a.natAbs.Coprime q := by
    rw [ha_abs]; exact Nat.coprime_div_gcd_div_gcd hg_pos
  have hfrac : (a : ℝ) / (q : ℝ) = (a₀ : ℝ) / (q₀ : ℝ) := by
    have hq_ne : (q : ℝ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
    have hq₀_ne : (q₀ : ℝ) ≠ 0 := by exact_mod_cast (by omega : q₀ ≠ 0)
    have hgaR : (g : ℝ) * (a : ℝ) = (a₀ : ℝ) := by exact_mod_cast hga
    have hgqR : (g : ℝ) * (q : ℝ) = (q₀ : ℝ) := by exact_mod_cast hgq
    rw [div_eq_div_iff hq_ne hq₀_ne, ← hgaR, ← hgqR]; ring
  have hq₀_posR : (0 : ℝ) < (q₀ : ℝ) := by positivity
  have hq_posR : (0 : ℝ) < (q : ℝ) := by positivity
  have hQ1_pos : (0 : ℝ) < (Q : ℝ) + 1 := by positivity
  refine ⟨q, a, hq1, hq_le_q₀.trans hq₀Q, hcop, ?_⟩
  rw [hfrac]
  have hsub : α - (a₀ : ℝ) / (q₀ : ℝ) = ((q₀ : ℝ) * α - (a₀ : ℝ)) / (q₀ : ℝ) := by
    field_simp [hq₀_posR.ne']
  rw [hsub, abs_div, abs_of_pos hq₀_posR]
  calc |(q₀ : ℝ) * α - (a₀ : ℝ)| / (q₀ : ℝ)
      ≤ (1 / ((Q : ℝ) + 1)) / (q₀ : ℝ) := div_le_div_of_nonneg_right happrox hq₀_posR.le
    _ = 1 / ((q₀ : ℝ) * ((Q : ℝ) + 1)) := by rw [div_div, mul_comm]
    _ ≤ 1 / ((q : ℝ) * ((Q : ℝ) + 1)) :=
        div_le_div_of_nonneg_left zero_le_one (mul_pos hq_posR hQ1_pos)
          (mul_le_mul_of_nonneg_right (by exact_mod_cast hq_le_q₀) hQ1_pos.le)

/-! ### Bridge between `shortIntervalTwistedL2` and `twistedShortIntervalL2` -/

/-- Endpoint comparison between the `[y, y + L)` variance `shortIntervalTwistedL2` and
the `(y, y + L]` variance `twistedShortIntervalL2`. -/
theorem shortIntervalTwistedL2_le_twistedShortIntervalL2 {f : ℕ → ℂ} (hf : ∀ n, ‖f n‖ ≤ 1)
    {X : ℝ} (hX : 1 ≤ X) {L : ℕ} (hL : 1 ≤ L) (α : ℝ) :
    shortIntervalTwistedL2 f X L α ≤ 2 * twistedShortIntervalL2 f X L α + 16 / (L : ℝ) ^ 2 := by
  rw [shortIntervalTwistedL2_def, twistedShortIntervalL2_def]
  have hX_pos : (0 : ℝ) < X := by linarith
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  have hexp_eq : ∀ n : ℕ, CircleMethod.stdExp (-(α * (n : ℝ))) =
      Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (α : ℂ) * (n : ℂ)) := fun n ↦ by
    rw [CircleMethod.stdExp_def]; congr 1; push_cast; ring
  let g : ℕ → ℂ := fun n ↦ f n * CircleMethod.stdExp (-(α * (n : ℝ)))
  have hg_bd : ∀ n, ‖g n‖ ≤ 1 := fun n ↦ by
    dsimp only [g]; rw [norm_mul, CircleMethod.norm_stdExp, mul_one]; exact hf n
  have hpt : ∀ y : ℕ,
      ‖(1 / (L : ℂ)) * ∑ m ∈ Finset.Ico y (y + L), g m‖ ^ 2 ≤
        2 * ‖(1 / (L : ℂ)) * ∑ m ∈ Finset.Ioc y (y + L), g m‖ ^ 2 + 8 / (L : ℝ) ^ 2 := fun y ↦ by
    have hIco : Finset.Ico y (y + L) = insert y (Finset.Ioo y (y + L)) := by
      ext m; simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_Ioo]; omega
    have hIoc : Finset.Ioc y (y + L) = insert (y + L) (Finset.Ioo y (y + L)) := by
      ext m; simp only [Finset.mem_Ioc, Finset.mem_insert, Finset.mem_Ioo]; omega
    have hsub_sum : (∑ m ∈ Finset.Ico y (y + L), g m) - (∑ m ∈ Finset.Ioc y (y + L), g m) =
        g y - g (y + L) := by
      rw [hIco, hIoc, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]; ring
    have hdiff : ‖(1 / (L : ℂ)) * ∑ m ∈ Finset.Ico y (y + L), g m -
        (1 / (L : ℂ)) * ∑ m ∈ Finset.Ioc y (y + L), g m‖ ≤ 2 / (L : ℝ) := by
      rw [← mul_sub, hsub_sum, norm_mul, one_div, norm_inv, Complex.norm_natCast]
      have h2 : ‖g y - g (y + L)‖ ≤ 2 :=
        (norm_sub_le _ _).trans (by linarith [hg_bd y, hg_bd (y + L)])
      calc (L : ℝ)⁻¹ * ‖g y - g (y + L)‖ ≤ (L : ℝ)⁻¹ * 2 :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = 2 / (L : ℝ) := by ring
    set u := (1 / (L : ℂ)) * ∑ m ∈ Finset.Ico y (y + L), g m
    set v := (1 / (L : ℂ)) * ∑ m ∈ Finset.Ioc y (y + L), g m
    have htri : ‖u‖ ≤ ‖v‖ + 2 / (L : ℝ) := by
      calc ‖u‖ = ‖v + (u - v)‖ := by rw [add_sub_cancel]
        _ ≤ ‖v‖ + ‖u - v‖ := norm_add_le _ _
        _ ≤ ‖v‖ + 2 / (L : ℝ) := by linarith
    have hsq := pow_le_pow_left₀ (norm_nonneg u) htri 2
    have h8 : 2 * (2 / (L : ℝ)) ^ 2 = 8 / (L : ℝ) ^ 2 := by ring
    nlinarith [hsq, h8, sq_nonneg (‖v‖ - 2 / (L : ℝ))]
  have hcard : ((Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊).card : ℝ) ≤ 2 * X := by
    rw [Nat.card_Ioc, Nat.cast_sub (Nat.floor_mono (by linarith))]
    linarith [Nat.floor_le (by linarith : (0 : ℝ) ≤ 2 * X), Nat.lt_floor_add_one X]
  simp_rw [← hexp_eq]
  change (1 / X) * ∑ y ∈ Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊,
      ‖(1 / (L : ℂ)) * ∑ m ∈ Finset.Ico y (y + L), g m‖ ^ 2 ≤
    2 * ((1 / X) * ∑ y ∈ Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊,
      ‖(1 / (L : ℂ)) * ∑ m ∈ Finset.Ioc y (y + L), g m‖ ^ 2) + 16 / (L : ℝ) ^ 2
  calc (1 / X) * ∑ y ∈ Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊,
        ‖(1 / (L : ℂ)) * ∑ m ∈ Finset.Ico y (y + L), g m‖ ^ 2
      ≤ (1 / X) * ∑ y ∈ Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊,
          (2 * ‖(1 / (L : ℂ)) * ∑ m ∈ Finset.Ioc y (y + L), g m‖ ^ 2 + 8 / (L : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ ↦ hpt y) (by positivity)
    _ = 2 * ((1 / X) * ∑ y ∈ Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊,
          ‖(1 / (L : ℂ)) * ∑ m ∈ Finset.Ioc y (y + L), g m‖ ^ 2) +
          ((Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊).card : ℝ) / X * (8 / (L : ℝ) ^ 2) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ 2 * ((1 / X) * ∑ y ∈ Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊,
          ‖(1 / (L : ℂ)) * ∑ m ∈ Finset.Ioc y (y + L), g m‖ ^ 2) +
          2 * (8 / (L : ℝ) ^ 2) := by
        have hc2 : ((Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊).card : ℝ) / X ≤ 2 :=
          (div_le_iff₀ hX_pos).mpr hcard
        have hm := mul_le_mul_of_nonneg_right hc2 (by positivity : 0 ≤ 8 / (L : ℝ) ^ 2)
        linarith
    _ = _ := by ring

/-! ### Main unified prime-shift-to-short-interval reduction -/

/-- **Unified Prime-Shift-to-Short-Interval Reduction**:
For any `ε > 0` and shift `h ≥ 1`, there exist uniform parameters `Q, D, M_sub, H₀, η_mr, C_X`
such that for every `1`-bounded multiplicative function `f`, if the untwisted short-interval
$L^2$ averages of `arithTwist f χ` are bounded by `η_mr` for all `1 ≤ q ≤ Q`, `χ mod q`,
`1 ≤ d ≤ D`, and `Y ∈ [X/d, 2X/d]`, then the dyadic prime-shift $L^2$ average over
`P = (H, 2H] ∩ ℙ` is at most `ε`. -/
theorem exists_primeShift_L2_le_of_shortInterval_bound :
    ∀ (ε : ℝ) (h : ℕ), 0 < ε → 1 ≤ h →
      ∃ (Q D M_sub H₀ : ℕ) (η_mr C_X : ℝ),
        1 ≤ Q ∧ 1 ≤ D ∧ 1 ≤ M_sub ∧ 2 ≤ H₀ ∧ 0 < η_mr ∧ 12 ≤ C_X ∧
        ∀ (f : ArithmeticFunction ℂ), f.IsMultiplicative → (∀ n, ‖f n‖ ≤ 1) →
        ∀ (H : ℕ) (X : ℝ), H₀ ≤ H → C_X * (H : ℝ) * (h : ℝ) ≤ X →
          (∀ (q : ℕ) (χ : DirichletCharacter ℂ q) (d : ℕ) (Y : ℝ),
            1 ≤ q → q ≤ Q → 1 ≤ d → d ≤ D →
            X / (d : ℝ) ≤ Y → Y ≤ 2 * X / (d : ℝ) →
            (1 / Y) * ∑ m ∈ Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊,
              ‖_root_.Pretentious.shortIntervalAvg (arithTwist f χ) (m : ℝ)
                (((3 * H * h : ℕ) : ℝ) / (M_sub : ℝ) / (d : ℝ))‖ ^ 2 ≤ η_mr) →
          let P := _root_.Pretentious.primesInRange (H : ℝ) (2 * (H : ℝ))
          (1 / X) * ∑ n ∈ Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊,
            ‖(1 / (P.card : ℂ)) * ∑ p ∈ P, starRingEnd ℂ (f (n + p * h))‖ ^ 2 ≤ ε := by
  intro ε h hε hh
  obtain ⟨C_A, H_E, hC_A, hH_E2, hP2A⟩ := primeShift_L2_le_sqrt_sup_shortIntervalTwistedL2
  have hh_posR : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh
  have hsqrt_h : 0 < Real.sqrt (h : ℝ) := Real.sqrt_pos.mpr hh_posR
  set M : ℝ := (ε / (4 * C_A * Real.sqrt (h : ℝ))) ^ 2
  have hM_pos : 0 < M := sq_pos_of_pos (div_pos hε (by positivity))
  have hsqrt_M : Real.sqrt M = ε / (4 * C_A * Real.sqrt (h : ℝ)) :=
    Real.sqrt_sq (div_nonneg hε.le (by positivity))
  obtain ⟨W, H_min, hW2, hH_min2, hW4, hP2B⟩ :=
    exists_shortIntervalTwistedL2_minorArc_le (δ := M) hM_pos
  have hW1 : 1 ≤ W := by omega
  have hWR1 : (1 : ℝ) ≤ (W : ℝ) := by exact_mod_cast hW1
  have hWR_pos : (0 : ℝ) < (W : ℝ) := by positivity
  obtain ⟨D, M_sub, L₀, hD1, hM_sub1, _, hP2C⟩ :=
    exists_majorArc_twistedShortIntervalL2_le (M / 4) (W : ℝ) W (by positivity) hWR1 hW1
  set η_mr : ℝ := ((M / 4) / (1000 * ((W : ℝ) + 1) * (D : ℝ))) ^ 2
  have hη_pos : 0 < η_mr := sq_pos_of_pos (div_pos (by positivity) (by positivity))
  set C_X : ℝ := max 12 (4 / ε)
  have hCX12 : 12 ≤ C_X := le_max_left _ _
  set H₀ : ℕ := max (max (max H_E H_min) ⌈L₀⌉₊) ⌈Real.sqrt (32 / M)⌉₊
  have hH₀2 : 2 ≤ H₀ :=
    le_trans hH_E2 (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _)))
  refine ⟨W, D, M_sub, H₀, η_mr, C_X, hW1, hD1, hM_sub1, hH₀2, hη_pos, hCX12,
    fun f hf_mul hf_bd H X hH hX_ge hshort ↦ ?_⟩
  set L : ℕ := 3 * H * h
  have hH_E_le : H_E ≤ H :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) hH
  have hH_min_le : H_min ≤ H :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) hH
  have hH_le_L : H ≤ L := by
    have : 1 ≤ 3 * h := by omega
    calc H = H * 1 := (mul_one H).symm
      _ ≤ H * (3 * h) := Nat.mul_le_mul_left H this
      _ = L := by dsimp [L]; ring
  have hL_min : H_min ≤ L := hH_min_le.trans hH_le_L
  have hL1 : 1 ≤ L := le_trans (by omega : 1 ≤ H_min) hL_min
  have hLR_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL1
  have hL_cast : (L : ℝ) = 3 * (H : ℝ) * (h : ℝ) := by dsimp [L]; push_cast; ring
  have hHR_pos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (by omega : 0 < H)
  have h12Hh_X : 12 * (H : ℝ) * (h : ℝ) ≤ X := by
    have := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hCX12 hHR_pos.le) hh_posR.le
    linarith
  have hX1 : 1 ≤ X := by
    have hH2 : (2 : ℝ) ≤ (H : ℝ) := by exact_mod_cast (le_trans hH₀2 hH)
    have hh1 : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
    nlinarith
  have hX_pos : 0 < X := by linarith
  have h3Hh_X : 3 * (H : ℝ) * (h : ℝ) ≤ X := by nlinarith
  have hLX4 : (L : ℝ) ≤ X / 4 := by rw [hL_cast]; linarith
  have hL_ge_L₀ : L₀ ≤ (L : ℝ) := by
    have h1 : L₀ ≤ (H₀ : ℝ) := (Nat.le_ceil L₀).trans
      (by exact_mod_cast le_trans (le_max_right _ _) (le_max_left _ _))
    exact h1.trans (by exact_mod_cast hH.trans hH_le_L)
  have h16L : 16 / (L : ℝ) ^ 2 ≤ M / 2 := by
    have hceil_le : (⌈Real.sqrt (32 / M)⌉₊ : ℝ) ≤ (H₀ : ℝ) := by
      exact_mod_cast le_max_right (max (max H_E H_min) ⌈L₀⌉₊) ⌈Real.sqrt (32 / M)⌉₊
    have h1 : Real.sqrt (32 / M) ≤ (L : ℝ) :=
      ((Nat.le_ceil _).trans hceil_le).trans (by exact_mod_cast hH.trans hH_le_L)
    have h2 : 32 / M ≤ (L : ℝ) ^ 2 := by
      have := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
      rwa [Real.sq_sqrt (by positivity)] at this
    rw [div_le_div_iff₀ (sq_pos_of_pos hLR_pos) two_pos]
    have := (div_le_iff₀ hM_pos).mp h2
    linarith
  have hsup : ∀ α : ℝ, shortIntervalTwistedL2 f X L α ≤ M := fun α ↦ by
    set Q_dir : ℕ := ⌊(L : ℝ) / (W : ℝ)⌋₊
    have hW_le_L : (W : ℝ) ≤ (L : ℝ) := by
      have h1 : W ≤ W ^ 4 := le_self_pow₀ (by omega) (by decide)
      exact_mod_cast (h1.trans hW4).trans hL_min
    have hQ_dir1 : 1 ≤ Q_dir := (Nat.le_floor_iff (by positivity)).mpr <| by
      rw [Nat.cast_one, one_le_div hWR_pos]; exact hW_le_L
    obtain ⟨q, a, hq1, hqQ, hcop, hdir⟩ := exists_coprime_dirichlet_approx α hQ_dir1
    have hq_posR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
    have hq_le_LW : (q : ℝ) ≤ (L : ℝ) / (W : ℝ) :=
      (by exact_mod_cast hqQ : (q : ℝ) ≤ (Q_dir : ℝ)).trans (Nat.floor_le (by positivity))
    have harc_W : |α - (a : ℝ) / (q : ℝ)| ≤ (W : ℝ) / ((q : ℝ) * (L : ℝ)) := by
      have hlt : (L : ℝ) / (W : ℝ) < (Q_dir : ℝ) + 1 := Nat.lt_floor_add_one _
      have hmul : (q : ℝ) * ((L : ℝ) / (W : ℝ)) ≤ (q : ℝ) * ((Q_dir : ℝ) + 1) :=
        mul_le_mul_of_nonneg_left hlt.le hq_posR.le
      calc |α - (a : ℝ) / (q : ℝ)| ≤ 1 / ((q : ℝ) * ((Q_dir : ℝ) + 1)) := hdir
        _ ≤ 1 / ((q : ℝ) * ((L : ℝ) / (W : ℝ))) :=
            div_le_div_of_nonneg_left zero_le_one (mul_pos hq_posR (div_pos hLR_pos hWR_pos)) hmul
        _ = (W : ℝ) / ((q : ℝ) * (L : ℝ)) := by field_simp [hq_posR.ne', hLR_pos.ne', hWR_pos.ne']
    by_cases hWq : W < q
    · exact hP2B hf_mul hf_bd hX1 hL_min hLX4 hcop hWq hq_le_LW harc_W
    · have hqW : q ≤ W := by omega
      have harc_K : |α - (a : ℝ) / (q : ℝ)| ≤ (W : ℝ) / (L : ℝ) := by
        refine harc_W.trans (div_le_div_of_nonneg_left hWR_pos.le hLR_pos ?_)
        have hq1R : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
        nlinarith
      have hmaj : twistedShortIntervalL2 f X L α ≤ M / 4 :=
        hP2C f hf_mul hf_bd q a hq1 hqW α X L harc_K hL_ge_L₀ (by linarith)
          fun χ d hd1 hdD Y hY1 hY2 ↦ hshort q χ d Y hq1 hqW hd1 hdD hY1 hY2
      have hbr := shortIntervalTwistedL2_le_twistedShortIntervalL2 hf_bd hX1 hL1 α
      linarith
  have hmain := hP2A hf_bd hh hH_E_le hX1 h3Hh_X hM_pos.le hsup
  have hterm1 : C_A * Real.sqrt (h : ℝ) * Real.sqrt M = ε / 4 := by
    rw [hsqrt_M]; field_simp [hC_A.ne', hsqrt_h.ne']
  have hterm2 : ((H : ℝ) * (h : ℝ)) / X ≤ ε / 4 := by
    have h4ε : (4 / ε) * (H : ℝ) * (h : ℝ) ≤ X := by
      have hle : 4 / ε ≤ C_X := le_max_right _ _
      have := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hle hHR_pos.le) hh_posR.le
      linarith
    rw [div_le_div_iff₀ hX_pos (by norm_num : (0 : ℝ) < 4)]
    have h1 : 4 * ((H : ℝ) * (h : ℝ)) / ε = (4 / ε) * (H : ℝ) * (h : ℝ) := by ring
    have h2 : 4 * ((H : ℝ) * (h : ℝ)) ≤ X * ε := (div_le_iff₀ hε).mp (h1.trans_le h4ε)
    linarith
  dsimp only at hmain ⊢
  linarith

end PaperLib.Pretentious
