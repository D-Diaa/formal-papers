module

public import PaperLib.NumberTheory.ClassFieldHecke.ExtremalBounds

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Level-2 Second-Moment Refutation for Even Indices $m = 2k$ ($4 \mid m$, $m \ge 16$)

This module proves the infinite-family Check 2 refutation for every even $k \ge 8$ in the GGKMO
classification of extremal $\mathcal{N} = (2, 2)$ elliptic genera:
1. Every coefficient of $D_2(-s)$ is nonnegative, and $[s^k]\,D_2(-s) \ge 4$ for even $k \ge 8$.
2. Every coefficient of $Q(s) = \frac{s}{(1 - s^2)^2}(1 - s)^2 (A(-s) - 1)$ is nonnegative.
3. For every even $k$, the exact identity
   $3\,[s^k]\,D_2(-s) - k\,[s^k]\,P_1(s) - k\,[s^k](E_2(s^2) A(-s)) - 24 k^2
     = -(24 k\,[s^k]\,Q(s) + (12 k - 3)\,[s^k]\,D_2(-s))$
   forces a strict inequality refuting `extremal_even_obstruction` for all even $k \ge 8$.
-/

@[expose] public section

open scoped Finset PowerSeries

namespace TauCeti

open PaperLib
open PaperLib.JacobiForm

/-- Auxiliary series $Q(X) = \frac{X}{(1 - X^2)^2} (1 - X)^2 (A(-X) - 1)$. -/
noncomputable def svSeriesQ : ℤ⟦X⟧ :=
  PowerSeries.X * (svInvOneSubXPow 2) ^ 2 * ((1 - PowerSeries.X) ^ 2 * (svSeriesAneg - 1))

@[simp]
theorem svSeriesQ_def :
    svSeriesQ =
      PowerSeries.X * (svInvOneSubXPow 2) ^ 2 * ((1 - PowerSeries.X) ^ 2 * (svSeriesAneg - 1)) :=
  rfl

/-! ## Section 1: Positivity of `svSeriesD2neg` for Even Indices $k \ge 8$ -/

private theorem coeff_neg_svNegX_svSoddSeries_eq_sum (N : ℕ) {k : ℕ} (hk : k ≤ N) :
    (-svNegX svSoddSeries).coeff k =
      (∑ r ∈ Finset.range N,
        (PowerSeries.X : ℤ⟦X⟧) ^ (2 * r + 3) * (svInvOneAddXPow (2 * r + 3)) ^ 2).coeff k := by
  have hterm : ∀ d : ℕ, 1 ≤ d → d % 2 = 1 →
      ((PowerSeries.X : ℤ⟦X⟧) ^ d * (svInvOneAddXPow d) ^ 2).coeff k =
        if d ∣ k ∧ 1 ≤ k then -((-1 : ℤ) ^ k * ((k / d : ℕ) : ℤ)) else 0 := by
    intro d hd hodd
    have hpow : (svInvOneAddXPow d) ^ 2 = svSubPow d (svInvOneAddX ^ 2) := by
      rw [svSubPow_pow hd]; rfl
    rw [mul_comm, PowerSeries.coeff_mul_X_pow']
    by_cases hdk : d ≤ k
    · simp only [hdk, ↓reduceIte, hpow, coeff_svSubPow]
      by_cases hdvd : d ∣ k
      · have hkd : d ∣ (k - d) := (Nat.dvd_sub_iff_left hdk (dvd_refl d)).mpr hdvd
        have hk1 : 1 ≤ k := by omega
        simp only [hkd, hdvd, hk1, and_self, ↓reduceIte, coeff_svInvOneAddX_sq]
        obtain ⟨q, hq⟩ := hdvd
        have hq1 : 1 ≤ q := by
          rcases Nat.eq_zero_or_pos q with rfl | hpos
          · omega
          · exact hpos
        have hsub : k - d = d * (q - 1) := by
          rw [hq, Nat.mul_sub_left_distrib, mul_one]
        have hdiv : (k - d) / d + 1 = k / d := by
          rw [hsub, hq, Nat.mul_div_cancel_left _ (by omega : 0 < d),
            Nat.mul_div_cancel_left _ (by omega : 0 < d)]
          omega
        have hsgn : (-1 : ℤ) ^ ((k - d) / d) = -(-1 : ℤ) ^ k := by
          rw [hsub, hq, Nat.mul_div_cancel_left _ (by omega : 0 < d)]
          have hd_neg : (-1 : ℤ) ^ d = -1 := Odd.neg_one_pow ⟨d / 2, by omega⟩
          have hpow_dq : (-1 : ℤ) ^ (d * q) = (-1 : ℤ) ^ q := by
            rw [pow_mul, hd_neg]
          rw [hpow_dq, show (-1 : ℤ) ^ q = (-1 : ℤ) ^ (q - 1) * (-1) by
            rw [← pow_succ, show q - 1 + 1 = q by omega]]
          ring
        rw [hdiv, hsgn]; ring
      · have hnot : ¬ d ∣ (k - d) := fun h ↦ hdvd ((Nat.dvd_sub_iff_left hdk (dvd_refl d)).mp h)
        simp [hnot, hdvd]
    · have hnot : ¬ (d ∣ k ∧ 1 ≤ k) := fun hc ↦ hdk (Nat.le_of_dvd (by omega) hc.1)
      simp [hdk, hnot]
  rw [map_neg, coeff_svNegX, coeff_svSoddSeries, map_sum]
  have hrew : ∀ r ∈ Finset.range N,
      ((PowerSeries.X : ℤ⟦X⟧) ^ (2 * r + 3) * (svInvOneAddXPow (2 * r + 3)) ^ 2).coeff k =
        if (2 * r + 3) ∣ k ∧ 1 ≤ k then
          -((-1 : ℤ) ^ k * ((k / (2 * r + 3) : ℕ) : ℤ))
        else 0 := fun r _ ↦ hterm (2 * r + 3) (by omega) (by omega)
  rw [Finset.sum_congr rfl hrew]
  by_cases hk0 : k = 0
  · subst hk0; simp
  · rw [← Finset.sum_filter, Finset.sum_neg_distrib, ← Finset.mul_sum]
    congr 2
    symm
    refine Finset.sum_of_injOn (fun r ↦ 2 * r + 3)
      (fun r₁ _ r₂ _ h ↦ by dsimp only at h; omega)
      (fun r hr ↦ ?_) (fun d hd hnot ↦ ?_) (fun _ _ ↦ rfl)
    · rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hr
      rw [Finset.mem_coe, Finset.mem_filter, Nat.mem_divisors]
      exact ⟨⟨hr.2.1, hk0⟩, by dsimp only; omega, by dsimp only; omega⟩
    · exfalso; apply hnot
      rw [Finset.mem_filter, Nat.mem_divisors] at hd
      have hdle : d ≤ k := Nat.le_of_dvd (by omega) hd.1.1
      refine ⟨(d - 3) / 2, ?_, by dsimp only; omega⟩
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, by rw [show 2 * ((d - 3) / 2) + 3 = d by omega]; exact hd.1.1, by omega⟩

private theorem svSeriesD2neg_coeff_eq_sum_nonneg (N : ℕ) {k : ℕ} (hk : k ≤ N) :
    svSeriesD2neg.coeff k =
      2 * ∑ r ∈ Finset.range N,
        ((PowerSeries.X : ℤ⟦X⟧) ^ (2 * r + 3) * svInvOneSubXPow 2 *
          (∏ j ∈ Finset.Ico 1 (N + 1), (svInvOneSubXPow (2 * (j + 1))) ^ 2) *
          (∏ s ∈ (Finset.range N).erase r,
            (1 + (PowerSeries.X : ℤ⟦X⟧) ^ (2 * s + 3)) ^ 2)).coeff k := by
  have hD2 : svSeriesD2neg =
      PowerSeries.C (2 : ℤ) * ((-svNegX svSoddSeries) * svSeriesAneg) := by
    rw [svSeriesD2neg_eq]; simp; ring
  rw [hD2, PowerSeries.coeff_C_mul]
  congr 1
  set SN : ℤ⟦X⟧ := ∑ r ∈ Finset.range N,
    (PowerSeries.X : ℤ⟦X⟧) ^ (2 * r + 3) * (svInvOneAddXPow (2 * r + 3)) ^ 2
  set DN : ℤ⟦X⟧ := svInvOneSubXPow 2 *
    ∏ j ∈ Finset.Ico 1 (N + 1), (svInvOneSubXPow (2 * (j + 1))) ^ 2
  set RN : ℤ⟦X⟧ := ∏ s ∈ Finset.range N, (1 + (PowerSeries.X : ℤ⟦X⟧) ^ (2 * s + 3)) ^ 2
  have hmul : ((-svNegX svSoddSeries) * svSeriesAneg).coeff k = (SN * (DN * RN)).coeff k :=
    coeff_mul_eq_of_coeff_eq
      (fun a ha ↦ coeff_neg_svNegX_svSoddSeries_eq_sum N (by omega))
      (fun b hb ↦ svSeriesAneg_coeff_eq_finite_prod N (by omega))
  rw [hmul, Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  set E : ℤ⟦X⟧ :=
    ∏ s ∈ (Finset.range N).erase r, (1 + (PowerSeries.X : ℤ⟦X⟧) ^ (2 * s + 3)) ^ 2
  have herase : RN = (1 + (PowerSeries.X : ℤ⟦X⟧) ^ (2 * r + 3)) ^ 2 * E :=
    (Finset.mul_prod_erase (Finset.range N)
      (fun s ↦ (1 + (PowerSeries.X : ℤ⟦X⟧) ^ (2 * s + 3)) ^ 2) hr).symm
  have hinv : (svInvOneAddXPow (2 * r + 3)) ^ 2 *
      (1 + (PowerSeries.X : ℤ⟦X⟧) ^ (2 * r + 3)) ^ 2 = 1 := by
    rw [← mul_pow, mul_comm, one_add_X_pow_mul_svInvOneAddXPow (by omega), one_pow]
  congr 1
  rw [herase]
  calc (PowerSeries.X : ℤ⟦X⟧) ^ (2 * r + 3) * (svInvOneAddXPow (2 * r + 3)) ^ 2 *
        (DN * ((1 + (PowerSeries.X : ℤ⟦X⟧) ^ (2 * r + 3)) ^ 2 * E))
      = ((svInvOneAddXPow (2 * r + 3)) ^ 2 *
          (1 + (PowerSeries.X : ℤ⟦X⟧) ^ (2 * r + 3)) ^ 2) *
        ((PowerSeries.X : ℤ⟦X⟧) ^ (2 * r + 3) * DN * E) := by ring
    _ = (PowerSeries.X : ℤ⟦X⟧) ^ (2 * r + 3) * DN * E := by rw [hinv, one_mul]
    _ = (PowerSeries.X : ℤ⟦X⟧) ^ (2 * r + 3) * svInvOneSubXPow 2 *
          (∏ j ∈ Finset.Ico 1 (N + 1), (svInvOneSubXPow (2 * (j + 1))) ^ 2) * E := by
        dsimp only [DN]; ring

/-- Every coefficient of $D_2(-s)$ is nonnegative. -/
theorem svSeriesD2neg_coeff_nonneg (k : ℕ) : 0 ≤ svSeriesD2neg.coeff k := by
  rw [svSeriesD2neg_coeff_eq_sum_nonneg k le_rfl]
  refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun r _ ↦ ?_)
  exact isNonnegSeries_mul
    (isNonnegSeries_mul
      (isNonnegSeries_mul (isNonnegSeries_X_pow _) isNonnegSeries_svInvOneSubXPow)
      (isNonnegSeries_prod _ _ fun j _ ↦
        isNonnegSeries_pow isNonnegSeries_svInvOneSubXPow 2))
    (isNonnegSeries_prod _ _ fun s _ ↦ isNonnegSeries_pow (isNonnegSeries_one_add_X_pow _) 2) k

/-- For every even $k \ge 8$, $[s^k]\,D_2(-s) \ge 4 > 0$. -/
theorem svSeriesD2neg_coeff_ge_four_of_even {k : ℕ} (hk : Even k) (hk8 : 8 ≤ k) :
    4 ≤ svSeriesD2neg.coeff k := by
  rw [svSeriesD2neg_coeff_eq_sum_nonneg k le_rfl]
  have hmem0 : (0 : ℕ) ∈ Finset.range k := Finset.mem_range.mpr (by omega)
  have hmem1 : (1 : ℕ) ∈ (Finset.range k).erase 0 :=
    Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩
  set Pj : ℤ⟦X⟧ := ∏ j ∈ Finset.Ico 1 (k + 1), (svInvOneSubXPow (2 * (j + 1))) ^ 2
  set Pr0 : ℤ⟦X⟧ :=
    ∏ s ∈ (Finset.range k).erase 0, (1 + (PowerSeries.X : ℤ⟦X⟧) ^ (2 * s + 3)) ^ 2
  set Pr01 : ℤ⟦X⟧ :=
    ∏ s ∈ ((Finset.range k).erase 0).erase 1, (1 + (PowerSeries.X : ℤ⟦X⟧) ^ (2 * s + 3)) ^ 2
  have hsingle := Finset.single_le_sum
    (f := fun r ↦ ((PowerSeries.X : ℤ⟦X⟧) ^ (2 * r + 3) * svInvOneSubXPow 2 * Pj *
      (∏ s ∈ (Finset.range k).erase r,
        (1 + (PowerSeries.X : ℤ⟦X⟧) ^ (2 * s + 3)) ^ 2)).coeff k)
    (fun r _ ↦ isNonnegSeries_mul
      (isNonnegSeries_mul
        (isNonnegSeries_mul (isNonnegSeries_X_pow _) isNonnegSeries_svInvOneSubXPow)
        (isNonnegSeries_prod _ _ fun j _ ↦
          isNonnegSeries_pow isNonnegSeries_svInvOneSubXPow 2))
      (isNonnegSeries_prod _ _ fun s _ ↦
        isNonnegSeries_pow (isNonnegSeries_one_add_X_pow _) 2) k) hmem0
  have hcore : 2 ≤
      ((PowerSeries.X : ℤ⟦X⟧) ^ 3 * svInvOneSubXPow 2 *
        (1 + (PowerSeries.X : ℤ⟦X⟧) ^ 5) ^ 2).coeff k := by
    have hsplit : (PowerSeries.X : ℤ⟦X⟧) ^ 3 * svInvOneSubXPow 2 *
        (1 + (PowerSeries.X : ℤ⟦X⟧) ^ 5) ^ 2 =
        (PowerSeries.X : ℤ⟦X⟧) ^ 3 * svInvOneSubXPow 2 +
          PowerSeries.C (2 : ℤ) * ((PowerSeries.X : ℤ⟦X⟧) ^ 8 * svInvOneSubXPow 2) +
          (PowerSeries.X : ℤ⟦X⟧) ^ 13 * svInvOneSubXPow 2 := by
      have halg : ∀ (x b : ℤ⟦X⟧),
          x ^ 3 * b * (1 + x ^ 5) ^ 2 =
            x ^ 3 * b + (2 : ℤ⟦X⟧) * (x ^ 8 * b) + x ^ 13 * b := fun _ _ ↦ by ring
      simpa using halg PowerSeries.X (svInvOneSubXPow 2)
    rw [hsplit, map_add, map_add, PowerSeries.coeff_C_mul]
    have hnn1 : 0 ≤ ((PowerSeries.X : ℤ⟦X⟧) ^ 3 * svInvOneSubXPow 2).coeff k :=
      isNonnegSeries_mul (isNonnegSeries_X_pow 3) isNonnegSeries_svInvOneSubXPow k
    have hnn3 : 0 ≤ ((PowerSeries.X : ℤ⟦X⟧) ^ 13 * svInvOneSubXPow 2).coeff k :=
      isNonnegSeries_mul (isNonnegSeries_X_pow 13) isNonnegSeries_svInvOneSubXPow k
    have hmid : ((PowerSeries.X : ℤ⟦X⟧) ^ 8 * svInvOneSubXPow 2).coeff k = 1 := by
      rw [mul_comm, PowerSeries.coeff_mul_X_pow']
      simp only [hk8, ↓reduceIte, svInvOneSubXPow_def, coeff_svSubPow]
      obtain ⟨t, rfl⟩ := hk
      have h2 : 2 ∣ (t + t - 8) := ⟨t - 4, by omega⟩
      simp [h2]
    linarith
  have herase1 : Pr0 = (1 + (PowerSeries.X : ℤ⟦X⟧) ^ 5) ^ 2 * Pr01 :=
    (Finset.mul_prod_erase ((Finset.range k).erase 0)
      (fun s ↦ (1 + (PowerSeries.X : ℤ⟦X⟧) ^ (2 * s + 3)) ^ 2) hmem1).symm
  set F : ℤ⟦X⟧ := (PowerSeries.X : ℤ⟦X⟧) ^ 3 * svInvOneSubXPow 2 *
    (1 + (PowerSeries.X : ℤ⟦X⟧) ^ 5) ^ 2
  set G : ℤ⟦X⟧ := Pj * Pr01
  have hFG : (PowerSeries.X : ℤ⟦X⟧) ^ 3 * svInvOneSubXPow 2 * Pj * Pr0 = F * G := by
    rw [herase1]
    have halg : ∀ (a b c d e : ℤ⟦X⟧), a * b * c * (d * e) = a * b * d * (c * e) :=
      fun _ _ _ _ _ ↦ by ring
    exact halg _ _ _ _ _
  have hFnn : IsNonnegSeries F :=
    isNonnegSeries_mul
      (isNonnegSeries_mul (isNonnegSeries_X_pow 3) isNonnegSeries_svInvOneSubXPow)
      (isNonnegSeries_pow (isNonnegSeries_one_add_X_pow 5) 2)
  have hGnn : IsNonnegSeries G :=
    isNonnegSeries_mul
      (isNonnegSeries_prod _ _ fun j _ ↦
        isNonnegSeries_pow isNonnegSeries_svInvOneSubXPow 2)
      (isNonnegSeries_prod _ _ fun s _ ↦ isNonnegSeries_pow (isNonnegSeries_one_add_X_pow _) 2)
  have hG0 : G.coeff 0 = 1 := by
    dsimp only [G, Pj, Pr01]
    rw [PowerSeries.coeff_zero_eq_constantCoeff, map_mul]
    simp only [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_zero_prod]
    rw [Finset.prod_eq_one (fun j _ ↦ by
      rw [PowerSeries.coeff_zero_eq_constantCoeff, map_pow,
        ← PowerSeries.coeff_zero_eq_constantCoeff, coeff_zero_svInvOneSubXPow, one_pow]),
      Finset.prod_eq_one (fun s _ ↦ by
      rw [PowerSeries.coeff_zero_eq_constantCoeff, map_pow,
        ← PowerSeries.coeff_zero_eq_constantCoeff, coeff_zero_one_add_X_pow (by omega), one_pow]),
      one_mul]
  have hleF := coeff_le_coeff_mul_of_one_le_coeff_zero hFnn hGnn (by omega) k
  rw [← hFG] at hleF
  dsimp only [Pr0] at hleF
  linarith

/-! ## Section 2: Nonnegativity of $(1 - X)^2 (A(-X) - 1)$ -/

private noncomputable def svSeriesP0 : ℤ⟦X⟧ :=
  (1 - PowerSeries.X) ^ 2 * svSeriesPTrunc 5

private noncomputable def svSeriesT1 : ℤ⟦X⟧ := svInvOneSubXPow 2 * svSeriesP0

private noncomputable def svSeriesT2 : ℤ⟦X⟧ := svInvOneSubXPow 4 * svSeriesT1

private noncomputable def svSeriesT3 : ℤ⟦X⟧ := svInvOneSubXPow 4 * svSeriesT2

private noncomputable def svSeriesT4 : ℤ⟦X⟧ := svInvOneSubXPow 6 * svSeriesT3

private noncomputable def svSeriesT5 : ℤ⟦X⟧ := svInvOneSubXPow 6 * svSeriesT4

private noncomputable def svSeriesT6 : ℤ⟦X⟧ := svInvOneSubXPow 8 * svSeriesT5

private noncomputable def svSeriesT7 : ℤ⟦X⟧ := svInvOneSubXPow 8 * svSeriesT6

private noncomputable def svSeriesT8 : ℤ⟦X⟧ := svInvOneSubXPow 10 * svSeriesT7

private noncomputable def svSeriesS0 : ℤ⟦X⟧ := svInvOneSubXPow 10 * svSeriesT8

private def litP0_1 : List ℤ :=
  [1, -2, 1, 2, -4, 2, 1, -2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

private def litP0_2 : List ℤ :=
  [1, -2, 1, 2, -4, 4, -3, 2, 1, -6, 9, -8, 5, -2, -3, 10, -14, 10, -3, -2, 5, -8, 9, -6, 1, 2,
   -3, 4, -4, 2, 1, -2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

private def litP0 : List ℤ :=
  [1, -2, 1, 2, -4, 4, -3, 2, 1, -4, 5, -4, 5, -8, 9, -4, -2, 6, -10, 16, -18, 14, -10, 8, -1,
   -12, 22, -24, 22, -22, 19, -10, -1, 8, -17, 30, -38, 30, -17, 8, -1, -10, 19, -22, 22, -24,
   22, -12, -1, 8, -10, 14, -18, 16, -10, 6, -2, -4, 9, -8, 5, -4, 5, -4, 1, 2, -3, 4, -4, 2, 1,
   -2, 1, 0, 0]

private def litT1 : List ℤ :=
  [1, -2, 2, 0, -2, 4, -5, 6, -4, 2, 1, -2, 6, -10, 15, -14, 13, -8, 3, 8, -15, 22, -25, 30, -26,
   18, -4, -6, 18, -28, 37, -38, 36, -30, 19, 0, -19, 30, -36, 38, -37, 28, -18, 6, 4, -18, 26,
   -30, 25, -22, 15, -8, -3, 8, -13, 14, -15, 10, -6, 2, -1, -2, 4, -6, 5, -4, 2, 0, -2, 2, -1,
   0, 0, 0, 0]

private def litT2 : List ℤ :=
  [1, -2, 2, 0, -1, 2, -3, 6, -5, 4, -2, 4, 1, -6, 13, -10, 14, -14, 16, -2, -1, 8, -9, 28, -27,
   26, -13, 22, -9, -2, 24, -16, 27, -32, 43, -16, 8, -2, 7, 22, -29, 26, -11, 28, -25, 8, 15,
   -2, 0, -14, 30, -10, -3, -6, 17, 4, -18, 4, 11, 6, -19, 2, 15, 0, -14, -2, 17, 0, -16, 0, 16,
   0, -16, 0, 16]

private def litT3 : List ℤ :=
  [1, -2, 2, 0, 0, 0, -1, 6, -5, 4, -3, 10, -4, -2, 10, 0, 10, -16, 26, -2, 9, -8, 17, 26, -18,
   18, 4, 48, -27, 16, 28, 32, 0, -16, 71, 16, 8, -18, 78, 38, -21, 8, 67, 66, -46, 16, 82, 64,
   -46, 2, 112, 54, -49, -4, 129, 58, -67, 0, 140, 64, -86, 2, 155, 64, -100, 0, 172, 64, -116,
   0, 188, 64, -132, 0, 204]

private def litT4 : List ℤ :=
  [1, -2, 2, 0, 0, 0, 0, 4, -3, 4, -3, 10, -4, 2, 7, 4, 7, -6, 22, 0, 16, -4, 24, 20, 4, 18, 20,
   44, -3, 36, 32, 50, 20, 28, 68, 52, 40, 32, 98, 66, 47, 60, 107, 98, 52, 82, 129, 124, 61,
   100, 164, 136, 80, 120, 190, 158, 97, 136, 220, 184, 104, 160, 252, 200, 120, 184, 276, 224,
   136, 200, 308, 248, 144, 224, 340]

private def litT5 : List ℤ :=
  [1, -2, 2, 0, 0, 0, 1, 2, -1, 4, -3, 10, -3, 4, 6, 8, 4, 4, 19, 4, 22, 4, 28, 24, 23, 22, 42,
   48, 25, 60, 55, 72, 62, 76, 93]

private def litT6 : List ℤ :=
  [1, -2, 2, 0, 0, 0, 1, 2, 0, 2, -1, 10, -3, 4, 7, 10, 4, 6, 18, 14, 19, 8, 35]

private def litT7 : List ℤ :=
  [1, -2, 2, 0, 0, 0, 1, 2, 1, 0, 1, 10, -3, 4, 8, 12, 5, 6, 19, 24, 16, 12, 43]

private def litT8 : List ℤ :=
  [1, -2, 2, 0, 0, 0, 1, 2, 1, 0, 2, 8, -1, 4, 8, 12, 6, 8, 20, 24, 18, 20, 42]

private def litS0 : List ℤ :=
  [1, -2, 2, 0, 0, 0, 1, 2, 1, 0, 3, 6, 1, 4, 8, 12, 7, 10, 21, 24, 21, 26, 43]

private theorem hasCoeffsUpTo_litP0 : HasCoeffsUpTo svSeriesP0 74 litP0 := by
  have h1 : HasCoeffsUpTo
      ((1 + (PowerSeries.X : ℤ⟦X⟧) ^ 3) * ((1 + PowerSeries.X ^ 3) *
        ((1 - PowerSeries.X ^ 1) * ((1 - PowerSeries.X ^ 1) * 1)))) 74 litP0_1 :=
    hasCoeffsUpTo_of_eq
      (hasCoeffsUpTo_lsMulOneAddXPow (hasCoeffsUpTo_lsMulOneAddXPow
        (hasCoeffsUpTo_lsMulOneSubXPow (hasCoeffsUpTo_lsMulOneSubXPow
          (hasCoeffsUpTo_lsOne 74))))) (by decide)
  have h2 : HasCoeffsUpTo
      ((1 + (PowerSeries.X : ℤ⟦X⟧) ^ 7) * ((1 + PowerSeries.X ^ 7) *
        ((1 + PowerSeries.X ^ 5) * ((1 + PowerSeries.X ^ 5) *
          ((1 + PowerSeries.X ^ 3) * ((1 + PowerSeries.X ^ 3) *
            ((1 - PowerSeries.X ^ 1) * ((1 - PowerSeries.X ^ 1) * 1)))))))) 74 litP0_2 :=
    hasCoeffsUpTo_of_eq
      (hasCoeffsUpTo_lsMulOneAddXPow (hasCoeffsUpTo_lsMulOneAddXPow
        (hasCoeffsUpTo_lsMulOneAddXPow (hasCoeffsUpTo_lsMulOneAddXPow h1)))) (by decide)
  have h3 : HasCoeffsUpTo
      ((1 + (PowerSeries.X : ℤ⟦X⟧) ^ 11) * ((1 + PowerSeries.X ^ 11) *
        ((1 + PowerSeries.X ^ 9) * ((1 + PowerSeries.X ^ 9) *
          ((1 + PowerSeries.X ^ 7) * ((1 + PowerSeries.X ^ 7) *
            ((1 + PowerSeries.X ^ 5) * ((1 + PowerSeries.X ^ 5) *
              ((1 + PowerSeries.X ^ 3) * ((1 + PowerSeries.X ^ 3) *
                ((1 - PowerSeries.X ^ 1) * ((1 - PowerSeries.X ^ 1) * 1)))))))))))) 74 litP0 :=
    hasCoeffsUpTo_of_eq
      (hasCoeffsUpTo_lsMulOneAddXPow (hasCoeffsUpTo_lsMulOneAddXPow
        (hasCoeffsUpTo_lsMulOneAddXPow (hasCoeffsUpTo_lsMulOneAddXPow h2)))) (by decide)
  have hP0 : svSeriesP0 =
      (1 + (PowerSeries.X : ℤ⟦X⟧) ^ 11) * ((1 + PowerSeries.X ^ 11) *
        ((1 + PowerSeries.X ^ 9) * ((1 + PowerSeries.X ^ 9) *
          ((1 + PowerSeries.X ^ 7) * ((1 + PowerSeries.X ^ 7) *
            ((1 + PowerSeries.X ^ 5) * ((1 + PowerSeries.X ^ 5) *
              ((1 + PowerSeries.X ^ 3) * ((1 + PowerSeries.X ^ 3) *
                ((1 - PowerSeries.X ^ 1) * ((1 - PowerSeries.X ^ 1) * 1))))))))))) := by
    dsimp only [svSeriesP0]
    rw [svSeriesPTrunc_def 5, Finset.prod_range_succ, Finset.prod_range_succ,
      Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ,
      Finset.prod_range_zero]
    ring
  rwa [hP0]

private theorem hasCoeffsUpTo_litT1 : HasCoeffsUpTo svSeriesT1 74 litT1 :=
  hasCoeffsUpTo_svInvOneSubXPow_mul_of_eq (d := 2) (by omega) hasCoeffsUpTo_litP0 (by decide)

private theorem hasCoeffsUpTo_litT2 : HasCoeffsUpTo svSeriesT2 74 litT2 :=
  hasCoeffsUpTo_svInvOneSubXPow_mul_of_eq (d := 4) (by omega) hasCoeffsUpTo_litT1 (by decide)

private theorem hasCoeffsUpTo_litT3 : HasCoeffsUpTo svSeriesT3 74 litT3 :=
  hasCoeffsUpTo_svInvOneSubXPow_mul_of_eq (d := 4) (by omega) hasCoeffsUpTo_litT2 (by decide)

private theorem hasCoeffsUpTo_litT4 : HasCoeffsUpTo svSeriesT4 74 litT4 :=
  hasCoeffsUpTo_svInvOneSubXPow_mul_of_eq (d := 6) (by omega) hasCoeffsUpTo_litT3 (by decide)

private theorem hasCoeffsUpTo_litT5 : HasCoeffsUpTo svSeriesT5 34 litT5 :=
  hasCoeffsUpTo_svInvOneSubXPow_mul_of_eq (d := 6) (by omega)
    (hasCoeffsUpTo_take (hasCoeffsUpTo_of_le (by omega) hasCoeffsUpTo_litT4)) (by decide)

private theorem hasCoeffsUpTo_litT6 : HasCoeffsUpTo svSeriesT6 22 litT6 :=
  hasCoeffsUpTo_svInvOneSubXPow_mul_of_eq (d := 8) (by omega)
    (hasCoeffsUpTo_take (hasCoeffsUpTo_of_le (by omega) hasCoeffsUpTo_litT5)) (by decide)

private theorem hasCoeffsUpTo_litT7 : HasCoeffsUpTo svSeriesT7 22 litT7 :=
  hasCoeffsUpTo_svInvOneSubXPow_mul_of_eq (d := 8) (by omega) hasCoeffsUpTo_litT6 (by decide)

private theorem hasCoeffsUpTo_litT8 : HasCoeffsUpTo svSeriesT8 22 litT8 :=
  hasCoeffsUpTo_svInvOneSubXPow_mul_of_eq (d := 10) (by omega) hasCoeffsUpTo_litT7 (by decide)

private theorem hasCoeffsUpTo_litS0 : HasCoeffsUpTo svSeriesS0 22 litS0 :=
  hasCoeffsUpTo_svInvOneSubXPow_mul_of_eq (d := 10) (by omega) hasCoeffsUpTo_litT8 (by decide)

private theorem coeff_mul_one_add_X_pow_zero_of_gt {f : ℤ⟦X⟧} {d D : ℕ}
    (hf : ∀ n, D < n → f.coeff n = 0) {n : ℕ} (hn : D + d < n) :
    ((1 + (PowerSeries.X : ℤ⟦X⟧) ^ d) * f).coeff n = 0 := by
  rw [add_mul, one_mul, map_add, mul_comm ((PowerSeries.X : ℤ⟦X⟧) ^ d),
    PowerSeries.coeff_mul_X_pow']
  split_ifs with h
  · rw [hf n (by omega), hf (n - d) (by omega), add_zero]
  · rw [hf n (by omega), add_zero]

private theorem coeff_mul_one_sub_X_pow_zero_of_gt {f : ℤ⟦X⟧} {d D : ℕ}
    (hf : ∀ n, D < n → f.coeff n = 0) {n : ℕ} (hn : D + d < n) :
    ((1 - (PowerSeries.X : ℤ⟦X⟧) ^ d) * f).coeff n = 0 := by
  rw [sub_mul, one_mul, map_sub, mul_comm ((PowerSeries.X : ℤ⟦X⟧) ^ d),
    PowerSeries.coeff_mul_X_pow']
  split_ifs with h
  · rw [hf n (by omega), hf (n - d) (by omega), sub_zero]
  · rw [hf n (by omega), sub_zero]

private theorem coeff_svSeriesP0_eq_zero_of_gt {n : ℕ} (hn : 72 < n) :
    svSeriesP0.coeff n = 0 := by
  have hP0 : svSeriesP0 =
      (1 + (PowerSeries.X : ℤ⟦X⟧) ^ 11) * ((1 + PowerSeries.X ^ 11) *
        ((1 + PowerSeries.X ^ 9) * ((1 + PowerSeries.X ^ 9) *
          ((1 + PowerSeries.X ^ 7) * ((1 + PowerSeries.X ^ 7) *
            ((1 + PowerSeries.X ^ 5) * ((1 + PowerSeries.X ^ 5) *
              ((1 + PowerSeries.X ^ 3) * ((1 + PowerSeries.X ^ 3) *
                ((1 - PowerSeries.X ^ 1) * ((1 - PowerSeries.X ^ 1) * 1))))))))))) := by
    dsimp only [svSeriesP0]
    rw [svSeriesPTrunc_def 5, Finset.prod_range_succ, Finset.prod_range_succ,
      Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ,
      Finset.prod_range_zero]
    ring
  rw [hP0]
  have h0 : ∀ m, 0 < m → (1 : ℤ⟦X⟧).coeff m = 0 := fun m hm ↦ by
    rw [PowerSeries.coeff_one]; simp [show m ≠ 0 by omega]
  have h1 : ∀ m, 1 < m → ((1 - (PowerSeries.X : ℤ⟦X⟧) ^ 1) * 1).coeff m = 0 := fun m hm ↦
    coeff_mul_one_sub_X_pow_zero_of_gt h0 (by omega)
  have h2 : ∀ m, 2 < m →
      ((1 - (PowerSeries.X : ℤ⟦X⟧) ^ 1) * ((1 - PowerSeries.X ^ 1) * 1)).coeff m = 0 :=
    fun m hm ↦ coeff_mul_one_sub_X_pow_zero_of_gt h1 (by omega)
  have h3 : ∀ m, 5 < m → _ := fun m hm ↦ coeff_mul_one_add_X_pow_zero_of_gt (d := 3) h2 (by omega)
  have h4 : ∀ m, 8 < m → _ := fun m hm ↦ coeff_mul_one_add_X_pow_zero_of_gt (d := 3) h3 (by omega)
  have h5 : ∀ m, 13 < m → _ := fun m hm ↦ coeff_mul_one_add_X_pow_zero_of_gt (d := 5) h4 (by omega)
  have h6 : ∀ m, 18 < m → _ := fun m hm ↦ coeff_mul_one_add_X_pow_zero_of_gt (d := 5) h5 (by omega)
  have h7 : ∀ m, 25 < m → _ := fun m hm ↦ coeff_mul_one_add_X_pow_zero_of_gt (d := 7) h6 (by omega)
  have h8 : ∀ m, 32 < m → _ := fun m hm ↦ coeff_mul_one_add_X_pow_zero_of_gt (d := 7) h7 (by omega)
  have h9 : ∀ m, 41 < m → _ := fun m hm ↦ coeff_mul_one_add_X_pow_zero_of_gt (d := 9) h8 (by omega)
  have h10 : ∀ m, 50 < m → _ := fun m hm ↦ coeff_mul_one_add_X_pow_zero_of_gt (d := 9) h9 (by omega)
  have h11 : ∀ m, 61 < m → _ := fun m hm ↦
    coeff_mul_one_add_X_pow_zero_of_gt (d := 11) h10 (by omega)
  exact coeff_mul_one_add_X_pow_zero_of_gt (d := 11) h11 (by omega)

private theorem coeff_svSeriesT1_eq_zero_of_ge {n : ℕ} (hn : 71 ≤ n) :
    svSeriesT1.coeff n = 0 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hle : n ≤ 72
    · rw [hasCoeffsUpTo_litT1 n (by omega)]
      have hcheck : litT1.getD 71 0 = 0 ∧ litT1.getD 72 0 = 0 := by decide
      have : n = 71 ∨ n = 72 := by omega
      rcases this with rfl | rfl <;> [exact hcheck.1; exact hcheck.2]
    · have hrec : svSeriesT1.coeff n = svSeriesT1.coeff (n - 2) + svSeriesP0.coeff n := by
        have := coeff_svInvOneSubXPow_mul 2 (by omega) svSeriesP0 (n - 2)
        rwa [show n - 2 + 2 = n by omega] at this
      rw [hrec, ih (n - 2) (by omega) (by omega), coeff_svSeriesP0_eq_zero_of_gt (by omega),
        add_zero]

private theorem coeff_svSeriesT2_period4 {n : ℕ} (hn : 67 ≤ n) :
    svSeriesT2.coeff (n + 4) = svSeriesT2.coeff n := by
  dsimp only [svSeriesT2]
  rw [coeff_svInvOneSubXPow_mul 4 (by omega), coeff_svSeriesT1_eq_zero_of_ge (by omega), add_zero]

private theorem forall_of_list_all_range {k : ℕ} {p : ℕ → Bool}
    (h : (List.range k).all p = true) {i : ℕ} (hi : i < k) : p i = true :=
  List.all_eq_true.mp h i (List.mem_range.mpr hi)

private theorem coeff_svSeriesT2_antiperiod2 {n : ℕ} (hn : 67 ≤ n) :
    svSeriesT2.coeff n + svSeriesT2.coeff (n + 2) = 0 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hle : n ≤ 70
    · rw [hasCoeffsUpTo_litT2 n (by omega), hasCoeffsUpTo_litT2 (n + 2) (by omega)]
      have hcheck : (List.range 4).all (fun i ↦
          decide (litT2.getD (i + 67) 0 + litT2.getD (i + 67 + 2) 0 = 0)) = true := by decide
      have hm := of_decide_eq_true (forall_of_list_all_range hcheck (i := n - 67) (by omega))
      rwa [show n - 67 + 67 = n by omega] at hm
    · have h1 := coeff_svSeriesT2_period4 (n := n - 4) (by omega)
      have h2 := coeff_svSeriesT2_period4 (n := n - 2) (by omega)
      rw [show n - 4 + 4 = n by omega] at h1
      rw [show n - 2 + 4 = n + 2 by omega] at h2
      rw [h1, h2]
      have h3 := ih (n - 4) (by omega) (by omega)
      rwa [show n - 4 + 2 = n - 2 by omega] at h3

private theorem coeff_svSeriesT3_pair_nonneg {n : ℕ} (hn : 63 ≤ n) :
    0 ≤ svSeriesT3.coeff n + svSeriesT3.coeff (n + 6) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hle : n ≤ 66
    · rw [hasCoeffsUpTo_litT3 n (by omega), hasCoeffsUpTo_litT3 (n + 6) (by omega)]
      have hcheck : (List.range 4).all (fun i ↦
          decide (0 ≤ litT3.getD (i + 63) 0 + litT3.getD (i + 63 + 6) 0)) = true := by decide
      have hm := of_decide_eq_true (forall_of_list_all_range hcheck (i := n - 63) (by omega))
      rwa [show n - 63 + 63 = n by omega] at hm
    · have h1 : svSeriesT3.coeff n = svSeriesT3.coeff (n - 4) + svSeriesT2.coeff n := by
        have := coeff_svInvOneSubXPow_mul 4 (by omega) svSeriesT2 (n - 4)
        rwa [show n - 4 + 4 = n by omega] at this
      have h2 : svSeriesT3.coeff (n + 6) =
          svSeriesT3.coeff (n + 2) + svSeriesT2.coeff (n + 6) := by
        have := coeff_svInvOneSubXPow_mul 4 (by omega) svSeriesT2 (n + 2)
        rwa [show n + 2 + 4 = n + 6 by omega] at this
      have hper : svSeriesT2.coeff (n + 6) = svSeriesT2.coeff (n + 2) := by
        have := coeff_svSeriesT2_period4 (n := n + 2) (by omega)
        rwa [show n + 2 + 4 = n + 6 by omega] at this
      have hanti : svSeriesT2.coeff n + svSeriesT2.coeff (n + 2) = 0 :=
        coeff_svSeriesT2_antiperiod2 (by omega)
      have hprev := ih (n - 4) (by omega) (by omega)
      rw [show n - 4 + 6 = n + 2 by omega] at hprev
      linarith

private theorem coeff_svSeriesT4_nonneg {n : ℕ} (hn : 29 ≤ n) : 0 ≤ svSeriesT4.coeff n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hle : n ≤ 68
    · rw [hasCoeffsUpTo_litT4 n (by omega)]
      have hcheck : (List.range 40).all (fun i ↦ decide (0 ≤ litT4.getD (i + 29) 0)) = true := by
        decide
      have hm := of_decide_eq_true (forall_of_list_all_range hcheck (i := n - 29) (by omega))
      rwa [show n - 29 + 29 = n by omega] at hm
    · have h1 : svSeriesT4.coeff n = svSeriesT4.coeff (n - 6) + svSeriesT3.coeff n := by
        have := coeff_svInvOneSubXPow_mul 6 (by omega) svSeriesT3 (n - 6)
        rwa [show n - 6 + 6 = n by omega] at this
      have h2 : svSeriesT4.coeff (n - 6) =
          svSeriesT4.coeff (n - 12) + svSeriesT3.coeff (n - 6) := by
        have := coeff_svInvOneSubXPow_mul 6 (by omega) svSeriesT3 (n - 12)
        rwa [show n - 12 + 6 = n - 6 by omega] at this
      have hpair := coeff_svSeriesT3_pair_nonneg (n := n - 6) (by omega)
      rw [show n - 6 + 6 = n by omega] at hpair
      have hprev := ih (n - 12) (by omega) (by omega)
      linarith

private theorem coeff_svSeriesT5_nonneg {n : ℕ} (hn : 13 ≤ n) : 0 ≤ svSeriesT5.coeff n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hle : n ≤ 34
    · rw [hasCoeffsUpTo_litT5 n hle]
      have hcheck : (List.range 22).all (fun i ↦ decide (0 ≤ litT5.getD (i + 13) 0)) = true := by
        decide
      have hm := of_decide_eq_true (forall_of_list_all_range hcheck (i := n - 13) (by omega))
      rwa [show n - 13 + 13 = n by omega] at hm
    · have h1 := coeff_svInvOneSubXPow_mul 6 (by omega) svSeriesT4 (n - 6)
      rw [show n - 6 + 6 = n by omega] at h1
      dsimp only [svSeriesT5]
      rw [h1]
      exact add_nonneg (ih (n - 6) (by omega) (by omega)) (coeff_svSeriesT4_nonneg (by omega))

private theorem coeff_svSeriesT6_nonneg {n : ℕ} (hn : 13 ≤ n) : 0 ≤ svSeriesT6.coeff n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hle : n ≤ 20
    · rw [hasCoeffsUpTo_litT6 n (by omega)]
      have hcheck : (List.range 8).all (fun i ↦ decide (0 ≤ litT6.getD (i + 13) 0)) = true := by
        decide
      have hm := of_decide_eq_true (forall_of_list_all_range hcheck (i := n - 13) (by omega))
      rwa [show n - 13 + 13 = n by omega] at hm
    · have h1 := coeff_svInvOneSubXPow_mul 8 (by omega) svSeriesT5 (n - 8)
      rw [show n - 8 + 8 = n by omega] at h1
      dsimp only [svSeriesT6]
      rw [h1]
      exact add_nonneg (ih (n - 8) (by omega) (by omega)) (coeff_svSeriesT5_nonneg (by omega))

private theorem coeff_svSeriesT7_nonneg {n : ℕ} (hn : 13 ≤ n) : 0 ≤ svSeriesT7.coeff n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hle : n ≤ 20
    · rw [hasCoeffsUpTo_litT7 n (by omega)]
      have hcheck : (List.range 8).all (fun i ↦ decide (0 ≤ litT7.getD (i + 13) 0)) = true := by
        decide
      have hm := of_decide_eq_true (forall_of_list_all_range hcheck (i := n - 13) (by omega))
      rwa [show n - 13 + 13 = n by omega] at hm
    · have h1 := coeff_svInvOneSubXPow_mul 8 (by omega) svSeriesT6 (n - 8)
      rw [show n - 8 + 8 = n by omega] at h1
      dsimp only [svSeriesT7]
      rw [h1]
      exact add_nonneg (ih (n - 8) (by omega) (by omega)) (coeff_svSeriesT6_nonneg (by omega))

private theorem coeff_svSeriesT8_nonneg {n : ℕ} (hn : 13 ≤ n) : 0 ≤ svSeriesT8.coeff n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hle : n ≤ 22
    · rw [hasCoeffsUpTo_litT8 n hle]
      have hcheck : (List.range 10).all (fun i ↦ decide (0 ≤ litT8.getD (i + 13) 0)) = true := by
        decide
      have hm := of_decide_eq_true (forall_of_list_all_range hcheck (i := n - 13) (by omega))
      rwa [show n - 13 + 13 = n by omega] at hm
    · have h1 := coeff_svInvOneSubXPow_mul 10 (by omega) svSeriesT7 (n - 10)
      rw [show n - 10 + 10 = n by omega] at h1
      dsimp only [svSeriesT8]
      rw [h1]
      exact add_nonneg (ih (n - 10) (by omega) (by omega)) (coeff_svSeriesT7_nonneg (by omega))

private theorem coeff_svSeriesS0_ge_four {n : ℕ} (hn : 13 ≤ n) : 4 ≤ svSeriesS0.coeff n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hle : n ≤ 22
    · rw [hasCoeffsUpTo_litS0 n hle]
      have hcheck : (List.range 10).all (fun i ↦ decide (4 ≤ litS0.getD (i + 13) 0)) = true := by
        decide
      have hm := of_decide_eq_true (forall_of_list_all_range hcheck (i := n - 13) (by omega))
      rwa [show n - 13 + 13 = n by omega] at hm
    · have h1 : svSeriesS0.coeff n = svSeriesS0.coeff (n - 10) + svSeriesT8.coeff n := by
        have := coeff_svInvOneSubXPow_mul 10 (by omega) svSeriesT8 (n - 10)
        rwa [show n - 10 + 10 = n by omega] at this
      rw [h1]
      have hprev := ih (n - 10) (by omega) (by omega)
      have ht8 := coeff_svSeriesT8_nonneg (n := n) (by omega)
      omega

private def IsGoodFrom (M : ℕ) (f : ℤ⟦X⟧) : Prop :=
  f.coeff 0 = 1 ∧ f.coeff 1 = -2 ∧
    (∀ n, 2 ≤ n → 0 ≤ f.coeff n) ∧
    (∀ n, M + 1 < n → 4 ≤ f.coeff n)

private theorem isGoodFrom_svSeriesS0 : IsGoodFrom 11 svSeriesS0 := by
  refine ⟨?_, ?_, ?_, fun n hn ↦ coeff_svSeriesS0_ge_four (by omega)⟩
  · rw [hasCoeffsUpTo_litS0 0 (by omega)]; decide
  · rw [hasCoeffsUpTo_litS0 1 (by omega)]; decide
  · intro n hn
    by_cases h12 : n ≤ 12
    · rw [hasCoeffsUpTo_litS0 n (by omega)]
      have hcheck : (List.range 11).all (fun i ↦ decide (0 ≤ litS0.getD (i + 2) 0)) = true := by
        decide
      have hm := of_decide_eq_true (forall_of_list_all_range hcheck (i := n - 2) (by omega))
      rwa [show n - 2 + 2 = n by omega] at hm
    · linarith [coeff_svSeriesS0_ge_four (n := n) (by omega)]

private theorem isGoodFrom_mul_one_add_X_pow_sq {M : ℕ} (hM : 11 ≤ M) {f : ℤ⟦X⟧}
    (hf : IsGoodFrom M f) :
    IsGoodFrom (M + 1) ((1 + (PowerSeries.X : ℤ⟦X⟧) ^ (M + 1)) ^ 2 * f) := by
  set d := M + 1
  have hstep : ∀ {g : ℤ⟦X⟧}, g.coeff 0 = 1 → g.coeff 1 = -2 →
      (∀ n, 2 ≤ n → 0 ≤ g.coeff n) → 2 ≤ g.coeff (d + 1) →
      (∀ n, d + 1 < n → 4 ≤ g.coeff n) →
      ((1 + (PowerSeries.X : ℤ⟦X⟧) ^ d) * g).coeff 0 = 1 ∧
      ((1 + (PowerSeries.X : ℤ⟦X⟧) ^ d) * g).coeff 1 = -2 ∧
      (∀ n, 2 ≤ n → 0 ≤ ((1 + (PowerSeries.X : ℤ⟦X⟧) ^ d) * g).coeff n) ∧
      ((1 + (PowerSeries.X : ℤ⟦X⟧) ^ d) * g).coeff (d + 1) = g.coeff (d + 1) - 2 ∧
      (∀ n, d + 1 < n → 4 ≤ ((1 + (PowerSeries.X : ℤ⟦X⟧) ^ d) * g).coeff n) := by
    intro g hg0 hg1 hgnn hgd1 hgtail
    have hcoeff : ∀ n, ((1 + (PowerSeries.X : ℤ⟦X⟧) ^ d) * g).coeff n =
        g.coeff n + if d ≤ n then g.coeff (n - d) else 0 := fun n ↦ by
      rw [add_mul, one_mul, map_add, mul_comm ((PowerSeries.X : ℤ⟦X⟧) ^ d),
        PowerSeries.coeff_mul_X_pow']
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [hcoeff 0]; simp only [show ¬ d ≤ 0 by omega, ↓reduceIte, add_zero, hg0]
    · rw [hcoeff 1]; simp only [show ¬ d ≤ 1 by omega, ↓reduceIte, add_zero, hg1]
    · intro n hn
      rw [hcoeff n]
      split_ifs with hdn
      · by_cases heq0 : n = d
        · subst heq0; rw [Nat.sub_self, hg0]; linarith [hgnn d (by omega)]
        · by_cases heq1 : n = d + 1
          · subst heq1; rw [show d + 1 - d = 1 by omega, hg1]; omega
          · exact add_nonneg (hgnn n hn) (hgnn (n - d) (by omega))
      · rw [add_zero]; exact hgnn n hn
    · rw [hcoeff (d + 1)]
      simp only [show d ≤ d + 1 by omega, ↓reduceIte, show d + 1 - d = 1 by omega, hg1]
      ring
    · intro n hn
      rw [hcoeff n]
      simp only [show d ≤ n by omega, ↓reduceIte]
      linarith [hgtail n hn, hgnn (n - d) (by omega)]
  obtain ⟨hf0, hf1, hfnn, hftail⟩ := hf
  have h1 := hstep hf0 hf1 hfnn (by linarith [hftail (d + 1) (by omega)])
    (fun n hn ↦ hftail n (by omega))
  obtain ⟨h10, h11, h1nn, h1d1, h1tail⟩ := h1
  have h2 := hstep h10 h11 h1nn (by linarith [hftail (d + 1) (by omega)]) h1tail
  obtain ⟨h20, h21, h2nn, _, h2tail⟩ := h2
  rw [sq, mul_assoc]
  exact ⟨h20, h21, h2nn, fun n hn ↦ h2tail n (by omega)⟩

private theorem isGoodFrom_mul_svInvOneSubXPow_sq {M : ℕ} (hM : 11 ≤ M) {f : ℤ⟦X⟧}
    (hf : IsGoodFrom M f) :
    IsGoodFrom (M + 1) ((svInvOneSubXPow (M + 1)) ^ 2 * f) := by
  set d := M + 1
  have hd : 1 ≤ d := by omega
  have hstep : ∀ {g : ℤ⟦X⟧}, g.coeff 0 = 1 → g.coeff 1 = -2 →
      (∀ n, 2 ≤ n → 0 ≤ g.coeff n) → 2 ≤ g.coeff (d + 1) →
      (∀ n, d + 1 < n → 4 ≤ g.coeff n) →
      (svInvOneSubXPow d * g).coeff 0 = 1 ∧
      (svInvOneSubXPow d * g).coeff 1 = -2 ∧
      (∀ n, 2 ≤ n → 0 ≤ (svInvOneSubXPow d * g).coeff n) ∧
      (svInvOneSubXPow d * g).coeff (d + 1) = g.coeff (d + 1) - 2 ∧
      (∀ n, d + 1 < n → 4 ≤ (svInvOneSubXPow d * g).coeff n) := by
    intro g hg0 hg1 hgnn hgd1 hgtail
    have h0 : (svInvOneSubXPow d * g).coeff 0 = 1 := by
      rw [coeff_svInvOneSubXPow_mul_lt d hd g (by omega), hg0]
    have h1 : (svInvOneSubXPow d * g).coeff 1 = -2 := by
      rw [coeff_svInvOneSubXPow_mul_lt d hd g (by omega), hg1]
    have hd1 : (svInvOneSubXPow d * g).coeff (d + 1) = g.coeff (d + 1) - 2 := by
      have hrec := coeff_svInvOneSubXPow_mul d hd g 1
      rw [show 1 + d = d + 1 by omega] at hrec
      rw [hrec, h1]; ring
    have hnn : ∀ n, 2 ≤ n → 0 ≤ (svInvOneSubXPow d * g).coeff n := by
      intro n hn
      induction n using Nat.strong_induction_on with
      | ind n ih =>
        by_cases hlt : n < d
        · rw [coeff_svInvOneSubXPow_mul_lt d hd g hlt]; exact hgnn n hn
        · by_cases heq0 : n = d
          · subst heq0
            have hrec := coeff_svInvOneSubXPow_mul d hd g 0
            rw [zero_add] at hrec
            rw [hrec, h0]; linarith [hgnn d (by omega)]
          · by_cases heq1 : n = d + 1
            · subst heq1; omega
            · have hrec := coeff_svInvOneSubXPow_mul d hd g (n - d)
              rw [show n - d + d = n by omega] at hrec
              rw [hrec]
              exact add_nonneg (ih (n - d) (by omega) (by omega)) (hgnn n hn)
    have htail : ∀ n, d + 1 < n → 4 ≤ (svInvOneSubXPow d * g).coeff n := fun n hn ↦ by
      have hrec := coeff_svInvOneSubXPow_mul d hd g (n - d)
      rw [show n - d + d = n by omega] at hrec
      rw [hrec]
      linarith [hnn (n - d) (by omega), hgtail n hn]
    exact ⟨h0, h1, hnn, hd1, htail⟩
  obtain ⟨hf0, hf1, hfnn, hftail⟩ := hf
  have h1 := hstep hf0 hf1 hfnn (by linarith [hftail (d + 1) (by omega)])
    (fun n hn ↦ hftail n (by omega))
  obtain ⟨h10, h11, h1nn, h1d1, h1tail⟩ := h1
  have h2 := hstep h10 h11 h1nn (by linarith [hftail (d + 1) (by omega)]) h1tail
  obtain ⟨h20, h21, h2nn, _, h2tail⟩ := h2
  rw [sq, mul_assoc]
  exact ⟨h20, h21, h2nn, fun n hn ↦ h2tail n (by omega)⟩

private noncomputable def svGoodFactor (d : ℕ) : ℤ⟦X⟧ :=
  if d % 2 = 0 then (svInvOneSubXPow d) ^ 2 else (1 + (PowerSeries.X : ℤ⟦X⟧) ^ d) ^ 2

private theorem isGoodFrom_prod_svGoodFactor (M : ℕ) (hM : 11 ≤ M) :
    IsGoodFrom M ((∏ d ∈ Finset.Ico 12 (M + 1), svGoodFactor d) * svSeriesS0) := by
  induction M, hM using Nat.le_induction with
  | base =>
    simp [isGoodFrom_svSeriesS0]
  | succ M hM ih =>
    have hIco : Finset.Ico 12 (M + 1 + 1) = insert (M + 1) (Finset.Ico 12 (M + 1)) := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hIco, Finset.prod_insert (by simp only [Finset.mem_Ico]; omega), mul_assoc]
    dsimp only [svGoodFactor]
    split_ifs
    · exact isGoodFrom_mul_svInvOneSubXPow_sq hM ih
    · exact isGoodFrom_mul_one_add_X_pow_sq hM ih

private theorem prod_svGoodFactor_coeff_eq_one (s : Finset ℕ) (m : ℕ)
    (hs : ∀ d ∈ s, m < d) :
    ∀ u ≤ m, (∏ d ∈ s, svGoodFactor d).coeff u = (1 : ℤ⟦X⟧).coeff u := by
  classical
  induction s using Finset.induction_on with
  | empty => intro u _; simp
  | insert a s ha ih =>
    intro u hu
    rw [Finset.prod_insert ha]
    have ha_gt : m < a := hs a (Finset.mem_insert_self a s)
    have hsingle : ∀ v ≤ m, (svGoodFactor a).coeff v = (1 : ℤ⟦X⟧).coeff v := fun v hv ↦ by
      dsimp only [svGoodFactor]
      split_ifs
      · have h1 : ∀ w ≤ m, (svInvOneSubXPow a).coeff w = (1 : ℤ⟦X⟧).coeff w := fun w hw ↦ by
          rw [svInvOneSubXPow_def, coeff_svSubPow, PowerSeries.coeff_one]
          split_ifs with hd h0 h0'
          · simp
          · exfalso; have := Nat.le_of_dvd (by omega) hd; omega
          · exfalso; exact hd (by subst h0'; exact dvd_zero _)
          · rfl
        rw [sq]
        simpa using coeff_mul_eq_of_coeff_eq (n := v)
          (fun x hx ↦ h1 x (by omega)) (fun y hy ↦ h1 y (by omega))
      · have h1 : ∀ w ≤ m,
            (1 + (PowerSeries.X : ℤ⟦X⟧) ^ a).coeff w = (1 : ℤ⟦X⟧).coeff w := fun w hw ↦ by
          rw [map_add, PowerSeries.coeff_X_pow]
          have : w ≠ a := by omega
          simp [this]
        rw [sq]
        simpa using coeff_mul_eq_of_coeff_eq (n := v)
          (fun x hx ↦ h1 x (by omega)) (fun y hy ↦ h1 y (by omega))
    simpa using coeff_mul_eq_of_coeff_eq (n := u)
      (fun x hx ↦ hsingle x (by omega))
      (fun y hy ↦ ih (fun d hd ↦ hs d (Finset.mem_insert_of_mem hd)) y (by omega))

private theorem svSeriesS0_eq :
    svSeriesS0 = (1 - PowerSeries.X) ^ 2 * svInvOneSubXPow 2 *
      (∏ j ∈ Finset.Ico 1 5, (svInvOneSubXPow (2 * (j + 1))) ^ 2) * svSeriesPTrunc 5 := by
  have hIco : Finset.Ico 1 5 = ({1, 2, 3, 4} : Finset ℕ) := by decide
  rw [hIco, Finset.prod_insert (by decide : (1 : ℕ) ∉ ({2, 3, 4} : Finset ℕ)),
    Finset.prod_insert (by decide : (2 : ℕ) ∉ ({3, 4} : Finset ℕ)),
    Finset.prod_pair (by decide : (3 : ℕ) ≠ 4)]
  change svInvOneSubXPow 10 * (svInvOneSubXPow 10 * (svInvOneSubXPow 8 * (svInvOneSubXPow 8 *
    (svInvOneSubXPow 6 * (svInvOneSubXPow 6 * (svInvOneSubXPow 4 * (svInvOneSubXPow 4 *
      (svInvOneSubXPow 2 * ((1 - PowerSeries.X) ^ 2 * svSeriesPTrunc 5))))))))) = _
  have hgen : ∀ (a b c d e p q : ℤ⟦X⟧),
      e * (e * (d * (d * (c * (c * (b * (b * (a * (p * q))))))))) =
        p * a * (b ^ 2 * (c ^ 2 * (d ^ 2 * e ^ 2))) * q := fun _ _ _ _ _ _ _ ↦ by ring
  exact hgen _ _ _ _ _ _ _

/-- Nonnegativity of every coefficient of $(1 - X)^2 (A(-X) - 1)$. -/
theorem one_sub_X_sq_mul_svSeriesAneg_sub_one_nonneg (n : ℕ) :
    0 ≤ ((1 - PowerSeries.X) ^ 2 * (svSeriesAneg - 1)).coeff n := by
  set M := max 11 (2 * n + 12)
  set F : ℤ⟦X⟧ := (∏ d ∈ Finset.Ico 12 (M + 1), svGoodFactor d) * svSeriesS0
  have hFgood : IsGoodFrom M F := isGoodFrom_prod_svGoodFactor M (le_max_left _ _)
  have hFeq : ∀ k ≤ n, ((1 - PowerSeries.X) ^ 2 * svSeriesAneg).coeff k = F.coeff k := by
    have hS0 := svSeriesS0_eq
    set N := M + 1
    have hsplit : (∏ d ∈ Finset.Ico 12 (2 * N + 3), svGoodFactor d) =
        (∏ j ∈ Finset.Ico 5 (N + 1), (svInvOneSubXPow (2 * (j + 1))) ^ 2) *
        (∏ r ∈ Finset.Ico 5 N, (1 + (PowerSeries.X : ℤ⟦X⟧) ^ (2 * r + 3)) ^ 2) := by
      rw [← Finset.prod_filter_mul_prod_filter_not (Finset.Ico 12 (2 * N + 3)) (fun d ↦ d % 2 = 0)]
      refine congrArg₂ (· * ·) ?_ ?_
      · symm
        refine Finset.prod_bij (fun j _ ↦ 2 * (j + 1)) ?_ ?_ ?_ ?_
        · intro j hj
          rw [Finset.mem_Ico] at hj
          rw [Finset.mem_filter, Finset.mem_Ico]; exact ⟨⟨by omega, by omega⟩, by omega⟩
        · intro _ _ _ _ h; omega
        · intro d hd
          rw [Finset.mem_filter, Finset.mem_Ico] at hd
          exact ⟨d / 2 - 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro j _
          dsimp only [svGoodFactor]; simp [show 2 * (j + 1) % 2 = 0 by omega]
      · symm
        refine Finset.prod_bij (fun r _ ↦ 2 * r + 3) ?_ ?_ ?_ ?_
        · intro r hr
          rw [Finset.mem_Ico] at hr
          rw [Finset.mem_filter, Finset.mem_Ico]; exact ⟨⟨by omega, by omega⟩, by omega⟩
        · intro _ _ _ _ h; omega
        · intro d hd
          rw [Finset.mem_filter, Finset.mem_Ico] at hd
          exact ⟨(d - 3) / 2, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro r _
          dsimp only [svGoodFactor]; simp
    set Fbig : ℤ⟦X⟧ := (∏ d ∈ Finset.Ico 12 (2 * N + 3), svGoodFactor d) * svSeriesS0
    have hFbig_eq : Fbig = (1 - PowerSeries.X) ^ 2 *
        (svInvOneSubXPow 2 *
          (∏ j ∈ Finset.Ico 1 (N + 1), (svInvOneSubXPow (2 * (j + 1))) ^ 2) *
          (∏ r ∈ Finset.range N, (1 + (PowerSeries.X : ℤ⟦X⟧) ^ (2 * r + 3)) ^ 2)) := by
      have hJ : (∏ j ∈ Finset.Ico 1 (N + 1), (svInvOneSubXPow (2 * (j + 1))) ^ 2) =
          (∏ j ∈ Finset.Ico 1 5, (svInvOneSubXPow (2 * (j + 1))) ^ 2) *
          (∏ j ∈ Finset.Ico 5 (N + 1), (svInvOneSubXPow (2 * (j + 1))) ^ 2) :=
        (Finset.prod_Ico_consecutive
          (f := fun j ↦ (svInvOneSubXPow (2 * (j + 1))) ^ 2) (by omega) (by omega)).symm
      have hR : (∏ r ∈ Finset.range N, (1 + (PowerSeries.X : ℤ⟦X⟧) ^ (2 * r + 3)) ^ 2) =
          svSeriesPTrunc 5 *
          (∏ r ∈ Finset.Ico 5 N, (1 + (PowerSeries.X : ℤ⟦X⟧) ^ (2 * r + 3)) ^ 2) := by
        rw [svSeriesPTrunc_def 5]
        have hN : Finset.range N = Finset.Ico 0 N := by ext x; simp
        have h5 : Finset.range 5 = Finset.Ico 0 5 := by ext x; simp
        rw [hN, h5]
        exact (Finset.prod_Ico_consecutive
          (f := fun r ↦ (1 + (PowerSeries.X : ℤ⟦X⟧) ^ (2 * r + 3)) ^ 2)
          (by omega) (by omega)).symm
      dsimp only [Fbig]
      rw [hsplit, hS0, hJ, hR]
      have halg : ∀ (a b c d e f : ℤ⟦X⟧),
          (a * b) * (c * d * e * f) = c * (d * (e * a) * (f * b)) := fun _ _ _ _ _ _ ↦ by ring
      exact halg _ _ _ _ _ _
    have htail_one : ∀ u ≤ n,
        (∏ d ∈ Finset.Ico (M + 1) (2 * N + 3), svGoodFactor d).coeff u = (1 : ℤ⟦X⟧).coeff u :=
      prod_svGoodFactor_coeff_eq_one _ n fun d hd ↦ by rw [Finset.mem_Ico] at hd; omega
    have hFbig_F : Fbig = (∏ d ∈ Finset.Ico (M + 1) (2 * N + 3), svGoodFactor d) * F := by
      dsimp only [Fbig, F]
      rw [← mul_assoc, mul_comm (∏ d ∈ Finset.Ico (M + 1) (2 * N + 3), svGoodFactor d),
        Finset.prod_Ico_consecutive (f := svGoodFactor) (by omega) (by omega)]
    intro k hk
    have h1 : ((1 - PowerSeries.X) ^ 2 * svSeriesAneg).coeff k = Fbig.coeff k := by
      rw [hFbig_eq]
      exact coeff_mul_eq_of_coeff_eq (fun _ _ ↦ rfl)
        (fun b hb ↦ svSeriesAneg_coeff_eq_finite_prod N (by omega))
    rw [h1, hFbig_F]
    simpa using coeff_mul_eq_of_coeff_eq (n := k) (fun a ha ↦ htail_one a (by omega))
      (fun _ _ ↦ rfl)
  rw [mul_sub, mul_one, map_sub, hFeq n le_rfl]
  have h1X2 : ((1 - (PowerSeries.X : ℤ⟦X⟧)) ^ 2).coeff n =
      if n = 0 then 1 else if n = 1 then -2 else if n = 2 then 1 else 0 := by
    rw [show (1 - (PowerSeries.X : ℤ⟦X⟧)) ^ 2 =
        1 - PowerSeries.C (2 : ℤ) * PowerSeries.X ^ 1 + PowerSeries.X ^ 2 by simp; ring,
      map_add, map_sub, PowerSeries.coeff_one, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_X_pow, PowerSeries.coeff_X_pow]
    rcases n with _ | _ | _ | n <;> simp
  rw [h1X2]
  obtain ⟨hF0, hF1, hFnn, _⟩ := hFgood
  rcases n with _ | _ | _ | n
  · simp [hF0]
  · simp [hF1]
  · have hF2 : F.coeff 2 = 2 := by
      have hS2 : svSeriesS0.coeff 2 = 2 := by
        rw [hasCoeffsUpTo_litS0 2 (by omega)]; decide
      have hprod1 : ∀ u ≤ 2,
          (∏ d ∈ Finset.Ico 12 (M + 1), svGoodFactor d).coeff u = (1 : ℤ⟦X⟧).coeff u :=
        prod_svGoodFactor_coeff_eq_one _ 2 fun d hd ↦ by rw [Finset.mem_Ico] at hd; omega
      dsimp only [F]
      have := coeff_mul_eq_of_coeff_eq (g₁ := svSeriesS0) (g₂ := svSeriesS0) (n := 2)
        (fun a ha ↦ hprod1 a ha) (fun _ _ ↦ rfl)
      simpa [hS2] using this
    simp [hF2]
  · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      Nat.reduceEqDiff, sub_zero]
    exact hFnn (n + 3) (by omega)

/-- Every coefficient of $Q(X)$ is nonnegative. -/
theorem svSeriesQ_coeff_nonneg (n : ℕ) : 0 ≤ svSeriesQ.coeff n := by
  rw [svSeriesQ_def]
  exact isNonnegSeries_mul
    (isNonnegSeries_mul isNonnegSeries_X
      (isNonnegSeries_pow isNonnegSeries_svInvOneSubXPow 2))
    one_sub_X_sq_mul_svSeriesAneg_sub_one_nonneg n

/-! ## Section 3: Exact Check 2 Identity and Refutation for Even $k \ge 8$ -/

private theorem svSeriesQ_eq_invOneAddX_sq :
    svSeriesQ = PowerSeries.X * svInvOneAddX ^ 2 * (svSeriesAneg - 1) := by
  have h1 : (1 - PowerSeries.X ^ 2 : ℤ⟦X⟧) = (1 - PowerSeries.X) * (1 + PowerSeries.X) := by ring
  have hinv_sq : svInvOneAddX ^ 2 * (1 + PowerSeries.X) ^ 2 = 1 := by
    rw [← mul_pow, svInvOneAddX_mul_one_add_X, one_pow]
  have hinv : (svInvOneSubXPow 2) ^ 2 * (1 - PowerSeries.X) ^ 2 = svInvOneAddX ^ 2 := by
    have hmul : (1 + PowerSeries.X) ^ 2 * ((svInvOneSubXPow 2) ^ 2 * (1 - PowerSeries.X) ^ 2) =
        1 := by
      calc (1 + PowerSeries.X) ^ 2 * ((svInvOneSubXPow 2) ^ 2 * (1 - PowerSeries.X) ^ 2)
          = ((1 - PowerSeries.X ^ 2) * svInvOneSubXPow 2) ^ 2 := by rw [h1]; ring
        _ = 1 := by rw [one_sub_X_pow_mul_svInvOneSubXPow (by omega), one_pow]
    calc (svInvOneSubXPow 2) ^ 2 * (1 - PowerSeries.X) ^ 2
        = (svInvOneAddX ^ 2 * (1 + PowerSeries.X) ^ 2) *
            ((svInvOneSubXPow 2) ^ 2 * (1 - PowerSeries.X) ^ 2) := by
          rw [hinv_sq, one_mul]
      _ = svInvOneAddX ^ 2 *
            ((1 + PowerSeries.X) ^ 2 * ((svInvOneSubXPow 2) ^ 2 * (1 - PowerSeries.X) ^ 2)) := by
          ring
      _ = svInvOneAddX ^ 2 := by rw [hmul, mul_one]
  calc svSeriesQ
      = PowerSeries.X * ((svInvOneSubXPow 2) ^ 2 * (1 - PowerSeries.X) ^ 2) *
          (svSeriesAneg - 1) := by rw [svSeriesQ_def]; ring
    _ = PowerSeries.X * svInvOneAddX ^ 2 * (svSeriesAneg - 1) := by rw [hinv]

private theorem svE2Level2_eq_two_mul_sub :
    svE2Level2 = 2 * svSubPow 2 svE2Series - svE2Series := by
  ext n
  rw [coeff_svE2Level2, map_sub,
    show (2 : ℤ⟦X⟧) * svSubPow 2 svE2Series = PowerSeries.C (2 : ℤ) * svSubPow 2 svE2Series by
      simp,
    PowerSeries.coeff_C_mul, coeff_svSubPow]
  by_cases hn0 : n = 0
  · subst hn0; simp [coeff_svE2Series]
  · simp only [hn0, ↓reduceIte]
    by_cases h2 : 2 ∣ n
    · simp only [h2, ↓reduceIte]
      obtain ⟨m, rfl⟩ := h2
      have hm0 : m ≠ 0 := by omega
      rw [Nat.mul_div_cancel_left m (by omega : 0 < 2), coeff_svE2Series, coeff_svE2Series]
      simp only [hm0, show 2 * m ≠ 0 by omega, ↓reduceIte]
      have hsplit : ∑ d ∈ (2 * m).divisors, (d : ℤ) =
          (∑ d ∈ (2 * m).divisors.filter (fun d ↦ d % 2 = 1), (d : ℤ)) +
            2 * ∑ d ∈ m.divisors, (d : ℤ) := by
        rw [← Finset.sum_filter_add_sum_filter_not (2 * m).divisors (fun d ↦ d % 2 = 1)]
        congr 1
        rw [Finset.mul_sum]
        symm
        refine Finset.sum_nbij (fun d ↦ 2 * d) ?_ ?_ ?_ ?_
        · intro d hd
          rw [Nat.mem_divisors] at hd
          rw [Finset.mem_filter, Nat.mem_divisors]
          exact ⟨⟨mul_dvd_mul_left 2 hd.1, by omega⟩, by omega⟩
        · intro _ _ _ _ h; dsimp only at h; omega
        · intro d hd
          simp only [Finset.mem_coe, Finset.mem_filter, Nat.mem_divisors] at hd
          refine ⟨d / 2, ?_, by dsimp only; omega⟩
          rw [Finset.mem_coe, Nat.mem_divisors]
          refine ⟨?_, hm0⟩
          have hev : 2 * (d / 2) = d := by omega
          exact (mul_dvd_mul_iff_left (by omega : (2 : ℕ) ≠ 0)).mp (by rw [hev]; exact hd.1.1)
        · intro d _; push_cast; ring
      linarith
    · simp only [h2, ↓reduceIte, coeff_svE2Series, hn0]
      have hfilt : n.divisors.filter (fun d ↦ d % 2 = 1) = n.divisors := by
        refine Finset.filter_true_of_mem fun d hd ↦ ?_
        rw [Nat.mem_divisors] at hd
        by_contra h
        have h2d : 2 ∣ d := Nat.dvd_of_mod_eq_zero (by omega)
        exact h2 (dvd_trans h2d hd.1)
      rw [hfilt]; ring

private theorem svNegX_svE2Series_sub_svSubPow_two :
    svNegX svE2Series - svSubPow 2 svE2Series =
      24 * (PowerSeries.X * svInvOneAddX ^ 2) - 24 * svNegX svSoddSeries := by
  have hdiv_id : ∀ n : ℕ, 1 ≤ n →
      (∑ d ∈ n.divisors, (d : ℤ)) -
        (if 2 ∣ n then ∑ d ∈ (n / 2).divisors, (d : ℤ) else 0) =
      (n : ℤ) + ∑ q ∈ n.divisors.filter (fun q ↦ 3 ≤ q ∧ q % 2 = 1), ((n / q : ℕ) : ℤ) := by
    intro n hn
    have hodd_sum : (∑ d ∈ n.divisors, (d : ℤ)) -
        (if 2 ∣ n then ∑ d ∈ (n / 2).divisors, (d : ℤ) else 0) =
        ∑ q ∈ n.divisors.filter (fun q ↦ q % 2 = 1), ((n / q : ℕ) : ℤ) := by
      have htot : ∑ d ∈ n.divisors, (d : ℤ) = ∑ q ∈ n.divisors, ((n / q : ℕ) : ℤ) :=
        (Nat.sum_div_divisors n (fun d ↦ (d : ℤ))).symm
      rw [htot, ← Finset.sum_filter_add_sum_filter_not n.divisors (fun q ↦ q % 2 = 1)]
      have heven : ∑ q ∈ n.divisors.filter (fun q ↦ ¬ q % 2 = 1), ((n / q : ℕ) : ℤ) =
          if 2 ∣ n then ∑ d ∈ (n / 2).divisors, (d : ℤ) else 0 := by
        split_ifs with h2
        · obtain ⟨m, rfl⟩ := h2
          rw [Nat.mul_div_cancel_left m (by omega : 0 < 2),
            ← Nat.sum_div_divisors m (fun d ↦ (d : ℤ))]
          symm
          refine Finset.sum_nbij (fun q ↦ 2 * q) ?_ ?_ ?_ ?_
          · intro q hq
            rw [Nat.mem_divisors] at hq
            rw [Finset.mem_filter, Nat.mem_divisors]
            exact ⟨⟨mul_dvd_mul_left 2 hq.1, by omega⟩, by omega⟩
          · intro _ _ _ _ h; dsimp only at h; omega
          · intro q hq
            simp only [Finset.mem_coe, Finset.mem_filter, Nat.mem_divisors] at hq
            refine ⟨q / 2, ?_, by dsimp only; omega⟩
            rw [Finset.mem_coe, Nat.mem_divisors]
            have hev : 2 * (q / 2) = q := by omega
            exact ⟨(mul_dvd_mul_iff_left (by omega : (2 : ℕ) ≠ 0)).mp (by rw [hev]; exact hq.1.1),
              by omega⟩
          · intro q _
            rw [Nat.mul_div_mul_left m q (by omega : 0 < 2)]
        · refine Finset.sum_eq_zero fun q hq ↦ ?_
          rw [Finset.mem_filter, Nat.mem_divisors] at hq
          exfalso
          have h2q : 2 ∣ q := Nat.dvd_of_mod_eq_zero (by omega)
          exact h2 (dvd_trans h2q hq.1.1)
      linarith
    rw [hodd_sum]
    have hsplit : n.divisors.filter (fun q ↦ q % 2 = 1) =
        insert 1 (n.divisors.filter (fun q ↦ 3 ≤ q ∧ q % 2 = 1)) := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_insert, Nat.mem_divisors]
      constructor
      · rintro ⟨⟨hdvd, hne⟩, hodd⟩
        by_cases h1 : q = 1
        · left; exact h1
        · right
          have hq1 : 1 ≤ q := Nat.pos_of_dvd_of_pos hdvd (by omega)
          exact ⟨⟨hdvd, hne⟩, by omega, hodd⟩
      · rintro (rfl | ⟨hmem, _, hodd⟩)
        · exact ⟨⟨one_dvd n, by omega⟩, by decide⟩
        · exact ⟨hmem, hodd⟩
    rw [hsplit, Finset.sum_insert (by simp only [Finset.mem_filter]; omega), Nat.div_one]
  ext n
  rw [map_sub, map_sub, coeff_svNegX, coeff_svSubPow, coeff_svE2Series,
    show (24 : ℤ⟦X⟧) * (PowerSeries.X * svInvOneAddX ^ 2) =
      PowerSeries.C (24 : ℤ) * (PowerSeries.X * svInvOneAddX ^ 2) by simp,
    show (24 : ℤ⟦X⟧) * svNegX svSoddSeries =
      PowerSeries.C (24 : ℤ) * svNegX svSoddSeries by simp,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, coeff_svNegX, coeff_svSoddSeries]
  have hXsq : (PowerSeries.X * svInvOneAddX ^ 2).coeff n =
      if n = 0 then 0 else -((-1 : ℤ) ^ n * (n : ℤ)) := by
    rw [mul_comm, show (PowerSeries.X : ℤ⟦X⟧) = PowerSeries.X ^ 1 by simp,
      PowerSeries.coeff_mul_X_pow']
    rcases n with _ | m
    · simp
    · simp only [Nat.succ_le_succ_iff, Nat.zero_le, ↓reduceIte, Nat.add_sub_cancel,
        Nat.add_eq_zero_iff, one_ne_zero, and_false]
      rw [coeff_svInvOneAddX_sq, pow_succ]
      push_cast
      ring
  rw [hXsq]
  rcases n with _ | m
  · simp [coeff_svE2Series]
  · set n := m + 1
    have hn1 : 1 ≤ n := by omega
    have hn0 : n ≠ 0 := by omega
    simp only [hn0, ↓reduceIte]
    have hd := hdiv_id n hn1
    split_ifs with h2
    · have hnd0 : n / 2 ≠ 0 := by
        obtain ⟨t, ht⟩ := h2; omega
      rw [coeff_svE2Series]
      simp only [hnd0, ↓reduceIte]
      have hev : (-1 : ℤ) ^ n = 1 := Even.neg_one_pow (even_iff_two_dvd.mpr h2)
      rw [hev]
      simp only [h2, ↓reduceIte] at hd
      linarith
    · have hodd : (-1 : ℤ) ^ n = -1 := by
        have : n % 2 = 1 := by omega
        exact Odd.neg_one_pow ⟨n / 2, by omega⟩
      rw [hodd]
      simp only [h2, ↓reduceIte, sub_zero] at hd
      linarith

/-- Exact Form A identity for even $k$:
$3\,[s^k]\,D_2(-s) - k\,[s^k]\,P_1(s) - k\,[s^k](E_2(s^2) A(-s)) - 24 k^2
  = -(24 k\,[s^k]\,Q(s) + (12 k - 3)\,[s^k]\,D_2(-s))$. -/
theorem extremal_even_check2_identity {k : ℕ} (hk : Even k) :
    3 * svSeriesD2neg.coeff k - (k : ℤ) * svSeriesP1.coeff k -
      (k : ℤ) * (svSubPow 2 svE2Series * svSeriesAneg).coeff k - 24 * (k : ℤ) ^ 2 =
      -(24 * (k : ℤ) * svSeriesQ.coeff k + (12 * (k : ℤ) - 3) * svSeriesD2neg.coeff k) := by
  have hcomb : -svSeriesP1 - svSubPow 2 svE2Series * svSeriesAneg =
      -24 * svSeriesQ - 24 * (PowerSeries.X * svInvOneAddX ^ 2) - 12 * svSeriesD2neg := by
    have hP1 : -svSeriesP1 = svNegX svE2Level2 * svSeriesAneg := by
      rw [svSeriesP1_def]; ring
    have hE2L2 : svNegX svE2Level2 = 2 * svSubPow 2 svE2Series - svNegX svE2Series := by
      have h := congrArg svNegX svE2Level2_eq_two_mul_sub
      have h2 : svNegX (2 : ℤ⟦X⟧) = 2 := by
        ext j; rw [coeff_svNegX, show (2 : ℤ⟦X⟧) = PowerSeries.C 2 by simp, PowerSeries.coeff_C]
        split_ifs with hj <;> simp [hj]
      rw [svNegX_sub, svNegX_mul, h2, svNegX_svSubPow_even ⟨1, rfl⟩] at h
      exact h
    calc -svSeriesP1 - svSubPow 2 svE2Series * svSeriesAneg
        = (svNegX svE2Level2 - svSubPow 2 svE2Series) * svSeriesAneg := by rw [hP1]; ring
      _ = -(svNegX svE2Series - svSubPow 2 svE2Series) * svSeriesAneg := by rw [hE2L2]; ring
      _ = -(24 * (PowerSeries.X * svInvOneAddX ^ 2) - 24 * svNegX svSoddSeries) *
            svSeriesAneg := by rw [svNegX_svE2Series_sub_svSubPow_two]
      _ = -24 * (PowerSeries.X * svInvOneAddX ^ 2 * (svSeriesAneg - 1)) -
            24 * (PowerSeries.X * svInvOneAddX ^ 2) -
            12 * (-2 * svNegX svSoddSeries * svSeriesAneg) := by ring
      _ = -24 * svSeriesQ - 24 * (PowerSeries.X * svInvOneAddX ^ 2) - 12 * svSeriesD2neg := by
          rw [← svSeriesQ_eq_invOneAddX_sq, ← svSeriesD2neg_eq]
  have hc := congrArg (PowerSeries.coeff k) hcomb
  have hXsq : (PowerSeries.X * svInvOneAddX ^ 2).coeff k = -(k : ℤ) := by
    rcases k with _ | m
    · simp
    · rw [mul_comm, show (PowerSeries.X : ℤ⟦X⟧) = PowerSeries.X ^ 1 by simp,
        PowerSeries.coeff_mul_X_pow']
      simp only [Nat.succ_le_succ_iff, Nat.zero_le, ↓reduceIte, Nat.add_sub_cancel,
        coeff_svInvOneAddX_sq]
      have hodd : Odd m := by obtain ⟨t, ht⟩ := hk; exact ⟨t - 1, by omega⟩
      rw [Odd.neg_one_pow hodd]
      ring
  have hc' : -svSeriesP1.coeff k - (svSubPow 2 svE2Series * svSeriesAneg).coeff k =
      -24 * svSeriesQ.coeff k - 24 * (-(k : ℤ)) - 12 * svSeriesD2neg.coeff k := by
    have hrew : (-24 * svSeriesQ - 24 * (PowerSeries.X * svInvOneAddX ^ 2) -
        12 * svSeriesD2neg : ℤ⟦X⟧) =
        PowerSeries.C (-24 : ℤ) * svSeriesQ -
          PowerSeries.C (24 : ℤ) * (PowerSeries.X * svInvOneAddX ^ 2) -
          PowerSeries.C (12 : ℤ) * svSeriesD2neg := by simp
    rw [hrew, map_sub, map_sub, map_sub, map_neg, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, hXsq] at hc
    exact hc
  have hmul := congrArg (fun x : ℤ ↦ (k : ℤ) * x) hc'
  linarith

/-- Strict Check 2 inequality for all even $k \ge 8$ ($4 \mid m$, $m \ge 16$). -/
theorem extremal_even_check2_lt {k : ℕ} (hk : Even k) (hk8 : 8 ≤ k) :
    3 * svSeriesD2neg.coeff k - (k : ℤ) * svSeriesP1.coeff k -
      (k : ℤ) * (svSubPow 2 svE2Series * svSeriesAneg).coeff k <
      24 * (k : ℤ) ^ 2 * (-1 : ℤ) ^ k := by
  rw [Even.neg_one_pow hk, mul_one]
  have hid := extremal_even_check2_identity hk
  have hQ : 0 ≤ svSeriesQ.coeff k := svSeriesQ_coeff_nonneg k
  have hD2 : 4 ≤ svSeriesD2neg.coeff k := svSeriesD2neg_coeff_ge_four_of_even hk hk8
  have hpos : 0 < 24 * (k : ℤ) * svSeriesQ.coeff k +
      (12 * (k : ℤ) - 3) * svSeriesD2neg.coeff k := by
    have h1 : 0 ≤ 24 * (k : ℤ) * svSeriesQ.coeff k := by positivity
    have h2 : 0 < (12 * (k : ℤ) - 3) * svSeriesD2neg.coeff k := by nlinarith
    linarith
  linarith

/-- Refutation of level-$2$ Check 2 (Form A) for all even $k \ge 8$ ($4 \mid m$, $m \ge 16$). -/
theorem extremal_even_check2_ne {k : ℕ} (hk : Even k) (hk8 : 8 ≤ k) :
    3 * svSeriesD2neg.coeff k - (k : ℤ) * svSeriesP1.coeff k -
      (k : ℤ) * (svSubPow 2 svE2Series * svSeriesAneg).coeff k ≠
      24 * (k : ℤ) ^ 2 * (-1 : ℤ) ^ k :=
  ne_of_lt (extremal_even_check2_lt hk hk8)

end TauCeti
