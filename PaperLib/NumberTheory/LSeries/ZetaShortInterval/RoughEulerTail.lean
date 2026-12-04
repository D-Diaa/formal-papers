module

public import PaperLib.NumberTheory.LSeries.ZetaShortInterval.FiniteEulerProd

/-!
# Rough Euler Tail $H^1$ Mean-Square Control on $\mathrm{Re}(s) = 1 + \sigma$

This module establishes the $H^1([U - 1, 2 U + 1])$ mean-square tail control for
$$g_{S, \sigma}(t) := \zeta(1 + \sigma + i t) P_S(1 + \sigma + i t) - 1,$$
relative to the $\sigma$-independent $S$-rough prefix
$$G_{S, Y}(t) := \sum_{1 < m \le Y,\; S\text{-rough}} m^{-1 - i t}$$
and its derivative $G'_{S, Y}(t)$, used in the upper-bound half of Andersson's short-interval
$L^1$ asymptotics.

## Main declarations

- `RiemannZeta.roughFinset`, `RiemannZeta.roughPrefix`, `RiemannZeta.roughPrefixDeriv`: the
  $\sigma$-independent $S$-rough Dirichlet polynomial prefix and its $t$-derivative.
- `RiemannZeta.exists_roughEulerTail_L2_bound`: for any finite prime set $S$ and $Y \ge 2$,
  produces a constant $C_1(S, Y) > 0$ (independent of $\sigma$ and $U$) bounding the mean squares
  of $g_{S, \sigma} - G_{S, Y}$ and $g'_{S, \sigma} - G'_{S, Y}$ on $[U - 1, 2 U + 1]$.
-/

@[expose] public section

open Complex Real Filter Set Finset MeasureTheory
open scoped Topology

namespace RiemannZeta

/-! ### 1. $S$-Rough Prefix Definitions and Elementary Tail Sums -/

/-- The finite set of $S$-rough integers in $(1, Y]$: integers $m \in \{2, \dots, Y\}$ not
divisible by any prime $p \in S$. -/
def roughFinset (S : Finset ℕ) (Y : ℕ) : Finset ℕ :=
  (Finset.Icc 2 Y).filter fun m ↦ ∀ p ∈ S, ¬ p ∣ m

/-- The $\sigma$-independent $S$-rough Dirichlet polynomial prefix
$G_{S, Y}(t) := \sum_{m \in \mathrm{roughFinset}(S, Y)} m^{-1} e^{-i t \log m}$. -/
noncomputable def roughPrefix (S : Finset ℕ) (Y : ℕ) (t : ℝ) : ℂ :=
  ∑ m ∈ roughFinset S Y, (((1 / (m : ℝ) : ℝ) : ℂ)) *
    Complex.exp (-(((t * Real.log m : ℝ) : ℂ) * I))

/-- Defining equation for `RiemannZeta.roughPrefix`. -/
lemma roughPrefix_def (S : Finset ℕ) (Y : ℕ) (t : ℝ) :
    roughPrefix S Y t = ∑ m ∈ roughFinset S Y, (((1 / (m : ℝ) : ℝ) : ℂ)) *
      Complex.exp (-(((t * Real.log m : ℝ) : ℂ) * I)) := rfl

/-- The $\sigma$-independent $t$-derivative of `RiemannZeta.roughPrefix`:
$G'_{S, Y}(t) := \sum_{m \in \mathrm{roughFinset}(S, Y)} (-i (\log m) / m) e^{-i t \log m}$. -/
noncomputable def roughPrefixDeriv (S : Finset ℕ) (Y : ℕ) (t : ℝ) : ℂ :=
  ∑ m ∈ roughFinset S Y, (-I * (((Real.log m / (m : ℝ) : ℝ) : ℂ))) *
    Complex.exp (-(((t * Real.log m : ℝ) : ℂ) * I))

/-- Defining equation for `RiemannZeta.roughPrefixDeriv`. -/
lemma roughPrefixDeriv_def (S : Finset ℕ) (Y : ℕ) (t : ℝ) :
    roughPrefixDeriv S Y t = ∑ m ∈ roughFinset S Y, (-I * (((Real.log m / (m : ℝ) : ℝ) : ℂ))) *
      Complex.exp (-(((t * Real.log m : ℝ) : ℂ) * I)) := rfl

@[simp]
lemma roughFinset_zero (S : Finset ℕ) : roughFinset S 0 = ∅ := by
  simp [roughFinset]

@[simp]
lemma roughFinset_one (S : Finset ℕ) : roughFinset S 1 = ∅ := by
  simp [roughFinset]

@[simp]
lemma roughPrefix_zero (S : Finset ℕ) (t : ℝ) : roughPrefix S 0 t = 0 := by
  simp [roughPrefix_def]

@[simp]
lemma roughPrefixDeriv_zero (S : Finset ℕ) (t : ℝ) : roughPrefixDeriv S 0 t = 0 := by
  simp [roughPrefixDeriv_def]

/-- Tail bound $\sum_{m = Y + 1}^{M} 1 / m^2 \le 1 / Y$ for $Y \ge 1$. -/
private lemma sum_inv_sq_gt_le {Y M : ℕ} (hY : 1 ≤ Y) :
    (∑ m ∈ Finset.Icc (Y + 1) M, 1 / (m : ℝ) ^ 2) ≤ 1 / (Y : ℝ) := by
  by_cases hYM : M < Y + 1
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]; positivity
  · push Not at hYM
    have hstep : ∀ k : ℕ, Y ≤ k →
        (∑ m ∈ Finset.Icc (Y + 1) k, 1 / (m : ℝ) ^ 2) ≤ 1 / (Y : ℝ) - 1 / (k : ℝ) := by
      intro k hk
      induction k with
      | zero => omega
      | succ j ih =>
        by_cases hj : j < Y
        · have hjY : j + 1 = Y := by omega
          rw [hjY, Finset.Icc_eq_empty (by omega), Finset.sum_empty, sub_self]
        · push Not at hj
          have hIcc : Finset.Icc (Y + 1) (j + 1) = insert (j + 1) (Finset.Icc (Y + 1) j) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hIcc, Finset.sum_insert (by simp)]
          have hj_pos : (0 : ℝ) < j := Nat.cast_pos.mpr (by omega)
          have hterm : 1 / ((j + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / (j : ℝ) - 1 / ((j + 1 : ℕ) : ℝ) := by
            have hdiff : 1 / (j : ℝ) - 1 / ((j + 1 : ℕ) : ℝ) =
                1 / ((j : ℝ) * ((j + 1 : ℕ) : ℝ)) := by
              push_cast
              field_simp [hj_pos.ne', (by linarith : (j : ℝ) + 1 ≠ 0)]
              ring
            rw [hdiff]
            exact one_div_le_one_div_of_le (by positivity) (by push_cast; nlinarith)
          linarith [ih hj]
    have h1 := hstep M (by omega)
    have hnn : (0 : ℝ) ≤ 1 / (M : ℝ) := by positivity
    linarith

/-- Tail bound $\sum_{m = Y + 1}^{M} (\log m)^2 / m^2 \le 32 / \sqrt{Y}$ for $Y \ge 1$. -/
private lemma sum_log_sq_div_sq_gt_le {Y M : ℕ} (hY : 1 ≤ Y) :
    (∑ m ∈ Finset.Icc (Y + 1) M, (Real.log m) ^ 2 / (m : ℝ) ^ 2) ≤ 32 / Real.sqrt Y := by
  have hY_pos : (0 : ℝ) < Y := Nat.cast_pos.mpr hY
  have hpt : ∀ m ∈ Finset.Icc (Y + 1) M,
      (Real.log m) ^ 2 / (m : ℝ) ^ 2 ≤ 16 * (m : ℝ) ^ (-(3 / 2 : ℝ)) := by
    intro m hm
    have hm1 : 1 ≤ m := by have := (Finset.mem_Icc.mp hm).1; omega
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
    have hlog_le : Real.log m ≤ 4 * (m : ℝ) ^ (1 / 4 : ℝ) := by
      have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hm_pos (1 / 4 : ℝ))
      rw [Real.log_rpow hm_pos] at h
      linarith
    have hsq : (Real.log m) ^ 2 ≤ 16 * (m : ℝ) ^ (1 / 2 : ℝ) := by
      calc (Real.log m) ^ 2
          ≤ (4 * (m : ℝ) ^ (1 / 4 : ℝ)) ^ 2 :=
            pow_le_pow_left₀ (Real.log_nonneg (by exact_mod_cast hm1)) hlog_le 2
        _ = 16 * ((m : ℝ) ^ (1 / 4 : ℝ) * (m : ℝ) ^ (1 / 4 : ℝ)) := by ring
        _ = 16 * (m : ℝ) ^ (1 / 2 : ℝ) := by rw [← Real.rpow_add hm_pos]; norm_num
    calc (Real.log m) ^ 2 / (m : ℝ) ^ 2
        ≤ (16 * (m : ℝ) ^ (1 / 2 : ℝ)) / (m : ℝ) ^ 2 :=
          div_le_div_of_nonneg_right hsq (sq_nonneg _)
      _ = 16 * (m : ℝ) ^ (-(3 / 2 : ℝ)) := by
          rw [mul_div_assoc,
            show (m : ℝ) ^ 2 = (m : ℝ) ^ (2 : ℝ) from (Real.rpow_two _).symm,
            ← Real.rpow_sub hm_pos]
          norm_num
  have hsum32 : (∑ m ∈ Finset.Icc (Y + 1) M, (m : ℝ) ^ (-(3 / 2 : ℝ))) ≤
      2 / Real.sqrt Y := by
    by_cases hYM : M < Y + 1
    · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]; positivity
    · push Not at hYM
      have hstep : ∀ k : ℕ, Y ≤ k →
          (∑ m ∈ Finset.Icc (Y + 1) k, (m : ℝ) ^ (-(3 / 2 : ℝ))) ≤
            2 * (Y : ℝ) ^ (-(1 / 2 : ℝ)) - 2 * (k : ℝ) ^ (-(1 / 2 : ℝ)) := by
        intro k hk
        induction k with
        | zero => omega
        | succ j ih =>
          by_cases hj : j < Y
          · have hjY : j + 1 = Y := by omega
            rw [hjY, Finset.Icc_eq_empty (by omega), Finset.sum_empty, sub_self]
          · push Not at hj
            have hIcc : Finset.Icc (Y + 1) (j + 1) = insert (j + 1) (Finset.Icc (Y + 1) j) := by
              ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            rw [hIcc, Finset.sum_insert (by simp)]
            have hj_pos : (0 : ℝ) < j := Nat.cast_pos.mpr (by omega)
            have hcont : ContinuousOn (fun t : ℝ ↦ t ^ (-(3 / 2 : ℝ)))
                (Set.Icc (j : ℝ) ((j : ℝ) + 1)) := fun t ht ↦
              (Real.continuousAt_rpow_const t _ (Or.inl (by linarith [ht.1]))).continuousWithinAt
            have hint_le : ((j + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) ≤
                ∫ t in (j : ℝ)..((j : ℝ) + 1), t ^ (-(3 / 2 : ℝ)) := by
              have hm := intervalIntegral.integral_mono_on (μ := volume) (by linarith)
                intervalIntegrable_const (hcont.intervalIntegrable_of_Icc (by linarith))
                fun t ht ↦ Real.rpow_le_rpow_of_nonpos (by linarith [ht.1]) ht.2 (by norm_num)
              rw [intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left,
                one_mul] at hm
              push_cast; exact hm
            have hint_val : (∫ t in (j : ℝ)..((j : ℝ) + 1), t ^ (-(3 / 2 : ℝ))) =
                2 * (j : ℝ) ^ (-(1 / 2 : ℝ)) -
                  2 * ((j + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) := by
              have hd : ∀ t ∈ Set.uIcc (j : ℝ) ((j : ℝ) + 1),
                  HasDerivAt (fun x : ℝ ↦ -2 * x ^ (-(1 / 2 : ℝ)))
                    (t ^ (-(3 / 2 : ℝ))) t := by
                intro t ht
                rw [Set.uIcc_of_le (by linarith)] at ht
                have ht_pos : 0 < t := by linarith [ht.1]
                refine ((Real.hasDerivAt_rpow_const
                  (Or.inl ht_pos.ne')).const_mul (-2)).congr_deriv ?_
                norm_num; ring
              rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
                (hcont.intervalIntegrable_of_Icc (by linarith))]
              push_cast; ring
            linarith [ih hj]
      have h1 := hstep M (by omega)
      have hnn : (0 : ℝ) ≤ 2 * (M : ℝ) ^ (-(1 / 2 : ℝ)) := by positivity
      have hrpow : (Y : ℝ) ^ (-(1 / 2 : ℝ)) = 1 / Real.sqrt Y := by
        rw [Real.rpow_neg hY_pos.le, ← Real.sqrt_eq_rpow, one_div]
      rw [hrpow] at h1
      have h2Y : 2 * (1 / Real.sqrt Y) = 2 / Real.sqrt Y := by ring
      linarith
  calc (∑ m ∈ Finset.Icc (Y + 1) M, (Real.log m) ^ 2 / (m : ℝ) ^ 2)
      ≤ ∑ m ∈ Finset.Icc (Y + 1) M, 16 * (m : ℝ) ^ (-(3 / 2 : ℝ)) := Finset.sum_le_sum hpt
    _ = 16 * ∑ m ∈ Finset.Icc (Y + 1) M, (m : ℝ) ^ (-(3 / 2 : ℝ)) := by
        rw [← Finset.mul_sum]
    _ ≤ 16 * (2 / Real.sqrt Y) := mul_le_mul_of_nonneg_left hsum32 (by norm_num)
    _ = 32 / Real.sqrt Y := by ring

/-! ### 2. Factored Sub-Lemmas for the $S$-Rough Tail Polynomials $Q_0, Q_1$ -/

/-- Convolution coefficients for $(\sum_{n = 1}^N n^{-s}) P_S(s)$. -/
private def convCoeff (S : Finset ℕ) (N m : ℕ) : ℤ :=
  ∑ A ∈ S.powerset,
    if (∏ p ∈ A, p) ∣ m ∧ m / (∏ p ∈ A, p) ∈ Finset.Icc 1 N then (-1 : ℤ) ^ A.card else 0

/-- Dirichlet polynomial coefficients $a_0(m)$ for the $g_{S,\sigma} - G_{S,Y}$ approximation. -/
private noncomputable def tailCoeff0 (S : Finset ℕ) (Y N : ℕ) (σ : ℝ) (m : ℕ) : ℂ :=
  if m = 1 then 0
  else if m ≤ Y then
    if ∀ p ∈ S, ¬ p ∣ m then ((((m : ℝ) ^ (-(1 + σ)) - 1 / (m : ℝ) : ℝ) : ℂ)) else 0
  else ((convCoeff S N m : ℂ) * (((m : ℝ) ^ (-(1 + σ)) : ℝ) : ℂ))

/-- Dirichlet polynomial coefficients $a_1(m)$ for the $g'_{S,\sigma} - G'_{S,Y}$ approximation. -/
private noncomputable def tailCoeff1 (S : Finset ℕ) (Y N : ℕ) (σ : ℝ) (m : ℕ) : ℂ :=
  if m = 1 then 0
  else if m ≤ Y then
    if ∀ p ∈ S, ¬ p ∣ m then
      (-I) * ((((Real.log m * ((m : ℝ) ^ (-(1 + σ)) - 1 / (m : ℝ)) : ℝ) : ℂ)))
    else 0
  else (-I) * ((convCoeff S N m : ℂ) * ((((Real.log m * (m : ℝ) ^ (-(1 + σ)) : ℝ) : ℂ))))

private lemma tailPoly0_eq {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime)
    {Y N : ℕ} (hY : 2 ≤ Y) (hYN : Y ≤ N) (σ t : ℝ) :
    (∑ m ∈ Finset.Icc 1 (N * ∏ p ∈ S, p), tailCoeff0 S Y N σ m * ((m : ℂ) ^ (-((t : ℂ) * I)))) =
      (∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-(((1 + σ : ℝ) : ℂ) + (t : ℂ) * I))) *
        eulerProdFin S (((1 + σ : ℝ) : ℂ) + (t : ℂ) * I) - 1 - roughPrefix S Y t := by
  set D : ℕ := ∏ p ∈ S, p
  have hD_pos : 0 < D := Finset.prod_pos fun p hp ↦ (hS p hp).pos
  have hN1 : 1 ≤ N := by omega
  have hND1 : 1 ≤ N * D := Nat.mul_pos hN1 hD_pos
  have hY_ND : Y ≤ N * D := hYN.trans (Nat.le_mul_of_pos_right N hD_pos)
  have hcoeff_low : ∀ m ∈ Finset.Icc 1 N,
      convCoeff S N m = if ∀ p ∈ S, ¬ p ∣ m then 1 else 0 :=
    (eulerProdFin_conv_coeff_props hS N).1
  rw [sum_mul_eulerProdFin_eq hS N]
  have hrough_sum : roughPrefix S Y t =
      ∑ m ∈ Finset.Icc 1 (N * D),
        if 2 ≤ m ∧ m ≤ Y ∧ (∀ p ∈ S, ¬ p ∣ m) then
          (((1 / (m : ℝ) : ℝ) : ℂ)) * ((m : ℂ) ^ (-((t : ℂ) * I)))
        else 0 := by
    dsimp only [roughPrefix, roughFinset]
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun m hm ↦ ?_
    · ext m; simp only [Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨h2, hY'⟩, hr⟩; exact ⟨⟨by omega, hY'.trans hY_ND⟩, h2, hY', hr⟩
      · rintro ⟨_, h2, hY', hr⟩; exact ⟨⟨h2, hY'⟩, hr⟩
    · have hm1 : 1 ≤ m := by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1; omega
      have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
      have hm_ne : (m : ℂ) ≠ 0 := by exact_mod_cast hm_pos.ne'
      congr 1
      rw [Complex.cpow_def_of_ne_zero hm_ne, ← Complex.ofReal_natCast,
        ← Complex.ofReal_log hm_pos.le]
      congr 1; push_cast; ring
  have hone_sum : (1 : ℂ) = ∑ m ∈ Finset.Icc 1 (N * D), if m = 1 then (1 : ℂ) else 0 := by
    rw [Finset.sum_ite_eq' (Finset.Icc 1 (N * D)) 1 (fun _ ↦ (1 : ℂ)),
      ite_eq_left_iff.mpr fun hc ↦ (hc (Finset.mem_Icc.mpr ⟨le_rfl, hND1⟩)).elim]
  rw [hrough_sum, hone_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
  have hm_ne : (m : ℂ) ≠ 0 := by exact_mod_cast hm_pos.ne'
  have hpow_m : (m : ℂ) ^ (-(((1 + σ : ℝ) : ℂ) + (t : ℂ) * I)) =
      ((((m : ℝ) ^ (-(1 + σ)) : ℝ) : ℂ)) * (m : ℂ) ^ (-((t : ℂ) * I)) := by
    rw [neg_add, Complex.cpow_add _ _ hm_ne]
    congr 1
    have hcast : -((1 + σ : ℝ) : ℂ) = ((-(1 + σ) : ℝ) : ℂ) := by push_cast; ring
    rw [hcast, ← Complex.ofReal_natCast, ← Complex.ofReal_cpow hm_pos.le]
  have hcoeff_def : (∑ A ∈ S.powerset,
      if ∏ p ∈ A, p ∣ m ∧ m / ∏ p ∈ A, p ∈ Finset.Icc 1 N then (-1 : ℤ) ^ A.card else 0) =
      convCoeff S N m := rfl
  dsimp only
  rw [hpow_m, hcoeff_def]
  dsimp only [tailCoeff0]
  by_cases hm_eq1 : m = 1
  · subst hm_eq1
    have hc1 : convCoeff S N 1 = 1 := by
      rw [hcoeff_low 1 (Finset.mem_Icc.mpr ⟨le_rfl, hN1⟩)]
      exact ite_eq_left_iff.mpr fun hc ↦
        (hc fun p hp hd ↦ (hS p hp).ne_one (Nat.dvd_one.mp hd)).elim
    rw [hc1]; simp
  · have hm2 : 2 ≤ m := by omega
    rw [ite_eq_right_iff.mpr fun hc ↦ (hm_eq1 hc).elim,
      ite_eq_right_iff.mpr fun hc ↦ (hm_eq1 hc).elim, sub_zero]
    by_cases hmY : m ≤ Y
    · rw [ite_eq_left_iff.mpr fun hc ↦ (hc hmY).elim]
      have hmN : m ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨hm1, hmY.trans hYN⟩
      have hcl : (convCoeff S N m : ℂ) = if ∀ p ∈ S, ¬ p ∣ m then (1 : ℂ) else 0 := by
        rw [hcoeff_low m hmN]; split_ifs <;> simp
      rw [hcl]
      by_cases hr : ∀ p ∈ S, ¬ p ∣ m
      · rw [ite_eq_left_iff.mpr fun hc ↦ (hc hr).elim,
          ite_eq_left_iff.mpr fun hc ↦ (hc hr).elim,
          ite_eq_left_iff.mpr fun hc ↦ (hc ⟨hm2, hmY, hr⟩).elim]
        push_cast; ring
      · rw [ite_eq_right_iff.mpr fun hc ↦ (hr hc).elim,
          ite_eq_right_iff.mpr fun hc ↦ (hr hc).elim,
          ite_eq_right_iff.mpr fun hc ↦ (hr hc.2.2).elim]
        ring
    · rw [ite_eq_right_iff.mpr fun hc ↦ (hmY hc).elim,
        ite_eq_right_iff.mpr fun hc ↦ (hmY hc.2.1).elim, sub_zero]
      ring

private lemma tailPoly1_eq {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime)
    {Y N : ℕ} (hY : 2 ≤ Y) (hYN : Y ≤ N) (σ t : ℝ) :
    (∑ m ∈ Finset.Icc 1 (N * ∏ p ∈ S, p), tailCoeff1 S Y N σ m * ((m : ℂ) ^ (-((t : ℂ) * I)))) =
      I * ((-(∑ n ∈ Finset.Icc 1 N, ((Real.log n : ℝ) : ℂ) *
          (n : ℂ) ^ (-(((1 + σ : ℝ) : ℂ) + (t : ℂ) * I)))) *
          eulerProdFin S (((1 + σ : ℝ) : ℂ) + (t : ℂ) * I) +
        (∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-(((1 + σ : ℝ) : ℂ) + (t : ℂ) * I))) *
          deriv (eulerProdFin S) (((1 + σ : ℝ) : ℂ) + (t : ℂ) * I)) -
        roughPrefixDeriv S Y t := by
  set D : ℕ := ∏ p ∈ S, p
  have hD_pos : 0 < D := Finset.prod_pos fun p hp ↦ (hS p hp).pos
  have hN1 : 1 ≤ N := by omega
  have hY_ND : Y ≤ N * D := hYN.trans (Nat.le_mul_of_pos_right N hD_pos)
  have hcoeff_low : ∀ m ∈ Finset.Icc 1 N,
      convCoeff S N m = if ∀ p ∈ S, ¬ p ∣ m then 1 else 0 :=
    (eulerProdFin_conv_coeff_props hS N).1
  set s : ℂ := ((1 + σ : ℝ) : ℂ) + (t : ℂ) * I
  have hnd : (∑ n ∈ Finset.Icc 1 N, ((Real.log n : ℝ) : ℂ) * (n : ℂ) ^ (-s)) *
        eulerProdFin S s -
      (∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-s)) * deriv (eulerProdFin S) s =
      ∑ m ∈ Finset.Icc 1 (N * D),
        (convCoeff S N m : ℂ) * ((Real.log m : ℝ) : ℂ) * (m : ℂ) ^ (-s) :=
    neg_deriv_sum_mul_eulerProdFin_eq hS N s
  have hmul_I : I * ((-(∑ n ∈ Finset.Icc 1 N, ((Real.log n : ℝ) : ℂ) * (n : ℂ) ^ (-s))) *
        eulerProdFin S s +
      (∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-s)) * deriv (eulerProdFin S) s) =
      (-I) * ∑ m ∈ Finset.Icc 1 (N * D),
        (convCoeff S N m : ℂ) * ((Real.log m : ℝ) : ℂ) * (m : ℂ) ^ (-s) := by
    rw [show (-(∑ n ∈ Finset.Icc 1 N, ((Real.log n : ℝ) : ℂ) * (n : ℂ) ^ (-s))) *
          eulerProdFin S s +
        (∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-s)) * deriv (eulerProdFin S) s =
        -((∑ n ∈ Finset.Icc 1 N, ((Real.log n : ℝ) : ℂ) * (n : ℂ) ^ (-s)) * eulerProdFin S s -
          (∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-s)) * deriv (eulerProdFin S) s) by ring]
    rw [hnd]; ring
  rw [hmul_I, Finset.mul_sum]
  have hrough_sum : roughPrefixDeriv S Y t =
      ∑ m ∈ Finset.Icc 1 (N * D),
        if 2 ≤ m ∧ m ≤ Y ∧ (∀ p ∈ S, ¬ p ∣ m) then
          (-I) * (((Real.log m / (m : ℝ) : ℝ) : ℂ)) * ((m : ℂ) ^ (-((t : ℂ) * I)))
        else 0 := by
    dsimp only [roughPrefixDeriv, roughFinset]
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun m hm ↦ ?_
    · ext m; simp only [Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨h2, hY'⟩, hr⟩; exact ⟨⟨by omega, hY'.trans hY_ND⟩, h2, hY', hr⟩
      · rintro ⟨_, h2, hY', hr⟩; exact ⟨⟨h2, hY'⟩, hr⟩
    · have hm1 : 1 ≤ m := by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1; omega
      have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
      have hm_ne : (m : ℂ) ≠ 0 := by exact_mod_cast hm_pos.ne'
      congr 1
      rw [Complex.cpow_def_of_ne_zero hm_ne, ← Complex.ofReal_natCast,
        ← Complex.ofReal_log hm_pos.le]
      congr 1; push_cast; ring
  rw [hrough_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
  have hm_ne : (m : ℂ) ≠ 0 := by exact_mod_cast hm_pos.ne'
  have hpow_m : (m : ℂ) ^ (-s) =
      ((((m : ℝ) ^ (-(1 + σ)) : ℝ) : ℂ)) * (m : ℂ) ^ (-((t : ℂ) * I)) := by
    dsimp only [s]; rw [neg_add, Complex.cpow_add _ _ hm_ne]
    congr 1
    have hcast : -((1 + σ : ℝ) : ℂ) = ((-(1 + σ) : ℝ) : ℂ) := by push_cast; ring
    rw [hcast, ← Complex.ofReal_natCast, ← Complex.ofReal_cpow hm_pos.le]
  rw [hpow_m]
  dsimp only [tailCoeff1]
  by_cases hm_eq1 : m = 1
  · subst hm_eq1; simp
  · have hm2 : 2 ≤ m := by omega
    rw [ite_eq_right_iff.mpr fun hc ↦ (hm_eq1 hc).elim]
    by_cases hmY : m ≤ Y
    · rw [ite_eq_left_iff.mpr fun hc ↦ (hc hmY).elim]
      have hmN : m ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨hm1, hmY.trans hYN⟩
      have hcl : (convCoeff S N m : ℂ) = if ∀ p ∈ S, ¬ p ∣ m then (1 : ℂ) else 0 := by
        rw [hcoeff_low m hmN]; split_ifs <;> simp
      rw [hcl]
      by_cases hr : ∀ p ∈ S, ¬ p ∣ m
      · rw [ite_eq_left_iff.mpr fun hc ↦ (hc hr).elim,
          ite_eq_left_iff.mpr fun hc ↦ (hc hr).elim,
          ite_eq_left_iff.mpr fun hc ↦ (hc ⟨hm2, hmY, hr⟩).elim]
        push_cast; ring
      · rw [ite_eq_right_iff.mpr fun hc ↦ (hr hc).elim,
          ite_eq_right_iff.mpr fun hc ↦ (hr hc).elim,
          ite_eq_right_iff.mpr fun hc ↦ (hr hc.2.2).elim]
        ring
    · rw [ite_eq_right_iff.mpr fun hc ↦ (hmY hc).elim,
        ite_eq_right_iff.mpr fun hc ↦ (hmY hc.2.1).elim, sub_zero]
      push_cast; ring

private lemma tailCoeff0_bounds {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime)
    {Y N : ℕ} (hY : 2 ≤ Y) (hYN : Y ≤ N) {σ U : ℝ} (hσ0 : 0 < σ) (hU : 0 < U)
    (hN_ge : U ^ 2 ≤ (N : ℝ)) :
    let D := ∏ p ∈ S, p
    let K_S := (2 : ℝ) ^ S.card
    let L_Y := 1 + Real.log Y
    (∀ m ∈ Finset.Icc 1 (N * D), ‖tailCoeff0 S Y N σ m‖ ≤ K_S / (m : ℝ)) ∧
    (∑ m ∈ Finset.Icc 1 (N * D), ‖tailCoeff0 S Y N σ m‖ ^ 2) ≤
      (Y : ℝ) * L_Y ^ 2 * σ ^ 2 + 1 / (Y : ℝ) + K_S ^ 2 / U ^ 2 := by
  intro D K_S L_Y
  have hD_pos : 0 < D := Finset.prod_pos fun p hp ↦ (hS p hp).pos
  have hY1 : 1 ≤ Y := by omega
  have hN1 : 1 ≤ N := by omega
  have hK_pos : 0 < K_S := by positivity
  have hK_ge1 : (1 : ℝ) ≤ K_S := one_le_pow₀ one_le_two
  have hcoeff_props := eulerProdFin_conv_coeff_props hS N
  have hcoeff_low : ∀ m ∈ Finset.Icc 1 N,
      convCoeff S N m = if ∀ p ∈ S, ¬ p ∣ m then 1 else 0 := hcoeff_props.1
  have hcoeff_bd : ∀ m : ℕ, |(convCoeff S N m : ℝ)| ≤ K_S := hcoeff_props.2
  have ha0_bd : ∀ m ∈ Finset.Icc 1 (N * D), ‖tailCoeff0 S Y N σ m‖ ≤ K_S / (m : ℝ) := by
    intro m hm
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
    have hpow_le : (m : ℝ) ^ (-(1 + σ)) ≤ 1 / (m : ℝ) := by
      calc (m : ℝ) ^ (-(1 + σ))
          ≤ (m : ℝ) ^ (-1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hm1) (by linarith)
        _ = 1 / (m : ℝ) := by rw [Real.rpow_neg_one, one_div]
    dsimp only [tailCoeff0]
    split_ifs
    · rw [norm_zero]; positivity
    · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith), neg_sub]
      have hnn : 0 ≤ (m : ℝ) ^ (-(1 + σ)) := Real.rpow_nonneg hm_pos.le _
      calc 1 / (m : ℝ) - (m : ℝ) ^ (-(1 + σ))
          ≤ 1 / (m : ℝ) := by linarith
        _ ≤ K_S / (m : ℝ) := div_le_div_of_nonneg_right hK_ge1 hm_pos.le
    · rw [norm_zero]; positivity
    · rw [norm_mul, Complex.norm_intCast, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.rpow_nonneg hm_pos.le _)]
      calc |(convCoeff S N m : ℝ)| * (m : ℝ) ^ (-(1 + σ))
          ≤ K_S * (1 / (m : ℝ)) :=
            mul_le_mul (hcoeff_bd m) hpow_le (Real.rpow_nonneg hm_pos.le _) hK_pos.le
        _ = K_S / (m : ℝ) := by ring
  refine ⟨ha0_bd, ?_⟩
  have hsplit : (∑ m ∈ Finset.Icc 1 (N * D), ‖tailCoeff0 S Y N σ m‖ ^ 2) =
      (∑ m ∈ Finset.Icc 1 Y, ‖tailCoeff0 S Y N σ m‖ ^ 2) +
      (∑ m ∈ Finset.Icc (Y + 1) N, ‖tailCoeff0 S Y N σ m‖ ^ 2) +
      (∑ m ∈ Finset.Icc (N + 1) (N * D), ‖tailCoeff0 S Y N σ m‖ ^ 2) := by
    have hu1 : Finset.Icc 1 N = Finset.Icc 1 Y ∪ Finset.Icc (Y + 1) N := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hu2 : Finset.Icc 1 (N * D) = Finset.Icc 1 N ∪ Finset.Icc (N + 1) (N * D) := by
      have hN_ND : N ≤ N * D := Nat.le_mul_of_pos_right N hD_pos
      ext m; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    rw [hu2, Finset.sum_union (Finset.disjoint_left.mpr fun m h1 h2 ↦ by
      have := Finset.mem_Icc.mp h1; have := Finset.mem_Icc.mp h2; omega),
      hu1, Finset.sum_union (Finset.disjoint_left.mpr fun m h1 h2 ↦ by
      have := Finset.mem_Icc.mp h1; have := Finset.mem_Icc.mp h2; omega)]
  rw [hsplit]
  have hp1 : (∑ m ∈ Finset.Icc 1 Y, ‖tailCoeff0 S Y N σ m‖ ^ 2) ≤
      (Y : ℝ) * L_Y ^ 2 * σ ^ 2 := by
    calc (∑ m ∈ Finset.Icc 1 Y, ‖tailCoeff0 S Y N σ m‖ ^ 2)
        ≤ ∑ _m ∈ Finset.Icc 1 Y, L_Y ^ 2 * σ ^ 2 := by
          refine Finset.sum_le_sum fun m hm ↦ ?_
          have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
          have hmY : m ≤ Y := (Finset.mem_Icc.mp hm).2
          have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
          have hLY_nn : 0 ≤ L_Y := by
            have := Real.log_nonneg (by exact_mod_cast hY1 : (1 : ℝ) ≤ Y)
            dsimp only [L_Y]; linarith
          have hnorm_le : ‖tailCoeff0 S Y N σ m‖ ≤ L_Y * σ := by
            dsimp only [tailCoeff0]
            by_cases hm_eq1 : m = 1
            · rw [ite_eq_left_iff.mpr fun hc ↦ (hc hm_eq1).elim, norm_zero]; positivity
            · rw [ite_eq_right_iff.mpr fun hc ↦ (hm_eq1 hc).elim,
                ite_eq_left_iff.mpr fun hc ↦ (hc hmY).elim]
              split_ifs
              · rw [Complex.norm_real, Real.norm_eq_abs]
                have hsub : (m : ℝ) ^ (-(1 + σ)) - 1 / (m : ℝ) =
                    -(1 / (m : ℝ) * (1 - (m : ℝ) ^ (-σ))) := by
                  rw [show -(1 + σ) = -σ - 1 by ring, Real.rpow_sub hm_pos, Real.rpow_one]; ring
                rw [hsub, abs_neg, abs_mul, abs_of_pos (by positivity)]
                have h1sub_nn : 0 ≤ 1 - (m : ℝ) ^ (-σ) := by
                  have : (m : ℝ) ^ (-σ) ≤ 1 := by
                    simpa using Real.rpow_le_rpow_of_exponent_le
                      (by exact_mod_cast hm1 : (1 : ℝ) ≤ m) (by linarith : -σ ≤ 0)
                  linarith
                have h1sub_le : 1 - (m : ℝ) ^ (-σ) ≤ σ * Real.log m := by
                  rw [Real.rpow_def_of_pos hm_pos]
                  have := Real.add_one_le_exp (-(σ * Real.log m))
                  rw [show Real.log m * -σ = -(σ * Real.log m) by ring]; linarith
                rw [abs_of_nonneg h1sub_nn]
                have hinv_le : 1 / (m : ℝ) ≤ 1 :=
                  (div_le_one hm_pos).mpr (by exact_mod_cast hm1)
                have hlog_le : Real.log m ≤ L_Y := by
                  have := Real.log_le_log hm_pos (by exact_mod_cast hmY : (m : ℝ) ≤ Y)
                  dsimp only [L_Y]; linarith
                calc 1 / (m : ℝ) * (1 - (m : ℝ) ^ (-σ))
                    ≤ 1 * (σ * Real.log m) := mul_le_mul hinv_le h1sub_le h1sub_nn zero_le_one
                  _ ≤ L_Y * σ := by nlinarith
              · rw [norm_zero]; positivity
          exact (pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2).trans_eq (by ring)
      _ = (Y : ℝ) * L_Y ^ 2 * σ ^ 2 := by
          rw [Finset.sum_const, Nat.card_Icc, show Y + 1 - 1 = Y by omega, nsmul_eq_mul]; ring
  have hp2 : (∑ m ∈ Finset.Icc (Y + 1) N, ‖tailCoeff0 S Y N σ m‖ ^ 2) ≤ 1 / (Y : ℝ) := by
    calc (∑ m ∈ Finset.Icc (Y + 1) N, ‖tailCoeff0 S Y N σ m‖ ^ 2)
        ≤ ∑ m ∈ Finset.Icc (Y + 1) N, 1 / (m : ℝ) ^ 2 := by
          refine Finset.sum_le_sum fun m hm ↦ ?_
          have hm1 : 1 ≤ m := by have := (Finset.mem_Icc.mp hm).1; omega
          have hmN : m ≤ N := (Finset.mem_Icc.mp hm).2
          have hm_gtY : ¬ m ≤ Y := by have := (Finset.mem_Icc.mp hm).1; omega
          have hm_ne1 : m ≠ 1 := by have := (Finset.mem_Icc.mp hm).1; omega
          have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
          have hc_le1 : |(convCoeff S N m : ℝ)| ≤ 1 := by
            rw [hcoeff_low m (Finset.mem_Icc.mpr ⟨hm1, hmN⟩)]; split_ifs <;> simp
          have hpow : (m : ℝ) ^ (-(1 + σ)) ≤ 1 / (m : ℝ) := by
            calc (m : ℝ) ^ (-(1 + σ))
                ≤ (m : ℝ) ^ (-1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hm1) (by linarith)
              _ = 1 / (m : ℝ) := by rw [Real.rpow_neg_one, one_div]
          have hn_le : ‖tailCoeff0 S Y N σ m‖ ≤ 1 / (m : ℝ) := by
            dsimp only [tailCoeff0]
            rw [ite_eq_right_iff.mpr fun hc ↦ (hm_ne1 hc).elim,
              ite_eq_right_iff.mpr fun hc ↦ (hm_gtY hc).elim,
              norm_mul, Complex.norm_intCast, Complex.norm_real,
              Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hm_pos.le _)]
            calc |(convCoeff S N m : ℝ)| * (m : ℝ) ^ (-(1 + σ))
                ≤ 1 * (1 / (m : ℝ)) :=
                  mul_le_mul hc_le1 hpow (Real.rpow_nonneg hm_pos.le _) zero_le_one
              _ = 1 / (m : ℝ) := one_mul _
          exact (pow_le_pow_left₀ (norm_nonneg _) hn_le 2).trans_eq (by ring)
      _ ≤ 1 / (Y : ℝ) := sum_inv_sq_gt_le hY1
  have hp3 : (∑ m ∈ Finset.Icc (N + 1) (N * D), ‖tailCoeff0 S Y N σ m‖ ^ 2) ≤
      K_S ^ 2 / U ^ 2 := by
    calc (∑ m ∈ Finset.Icc (N + 1) (N * D), ‖tailCoeff0 S Y N σ m‖ ^ 2)
        ≤ ∑ m ∈ Finset.Icc (N + 1) (N * D), K_S ^ 2 * (1 / (m : ℝ) ^ 2) := by
          refine Finset.sum_le_sum fun m hm ↦ ?_
          have hmND : m ∈ Finset.Icc 1 (N * D) := Finset.mem_Icc.mpr
            ⟨by have := (Finset.mem_Icc.mp hm).1; omega, (Finset.mem_Icc.mp hm).2⟩
          exact (pow_le_pow_left₀ (norm_nonneg _) (ha0_bd m hmND) 2).trans_eq (by ring)
      _ = K_S ^ 2 * ∑ m ∈ Finset.Icc (N + 1) (N * D), 1 / (m : ℝ) ^ 2 := by
          rw [← Finset.mul_sum]
      _ ≤ K_S ^ 2 * (1 / (N : ℝ)) :=
          mul_le_mul_of_nonneg_left (sum_inv_sq_gt_le hN1) (sq_nonneg _)
      _ ≤ K_S ^ 2 * (1 / U ^ 2) :=
          mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (sq_pos_of_pos hU) hN_ge)
            (sq_nonneg _)
      _ = K_S ^ 2 / U ^ 2 := by ring
  linarith

private lemma tailCoeff1_bounds {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime)
    {Y N : ℕ} (hY : 2 ≤ Y) (hYN : Y ≤ N) {σ U : ℝ} (hσ0 : 0 < σ) (hU : 0 < U)
    (hN_ge : U ^ 2 ≤ (N : ℝ)) :
    let D := ∏ p ∈ S, p
    let K_S := (2 : ℝ) ^ S.card
    let L_Y := 1 + Real.log Y
    (∀ m ∈ Finset.Icc 1 (N * D),
      ‖tailCoeff1 S Y N σ m‖ ≤ (K_S * (1 + Real.log (N * D : ℕ))) / (m : ℝ)) ∧
    (∑ m ∈ Finset.Icc 1 (N * D), ‖tailCoeff1 S Y N σ m‖ ^ 2) ≤
      (Y : ℝ) * L_Y ^ 4 * σ ^ 2 + 32 / Real.sqrt Y + 32 * K_S ^ 2 / U := by
  intro D K_S L_Y
  have hD_pos : 0 < D := Finset.prod_pos fun p hp ↦ (hS p hp).pos
  have hY1 : 1 ≤ Y := by omega
  have hN1 : 1 ≤ N := by omega
  have hND1 : 1 ≤ N * D := Nat.mul_pos hN1 hD_pos
  have hK_pos : 0 < K_S := by positivity
  have hK_ge1 : (1 : ℝ) ≤ K_S := one_le_pow₀ one_le_two
  have h1logND_nn : 0 ≤ 1 + Real.log (N * D : ℕ) := by
    linarith [Real.log_nonneg (by exact_mod_cast hND1 : (1 : ℝ) ≤ (N * D : ℕ))]
  have hcoeff_props := eulerProdFin_conv_coeff_props hS N
  have hcoeff_low : ∀ m ∈ Finset.Icc 1 N,
      convCoeff S N m = if ∀ p ∈ S, ¬ p ∣ m then 1 else 0 := hcoeff_props.1
  have hcoeff_bd : ∀ m : ℕ, |(convCoeff S N m : ℝ)| ≤ K_S := hcoeff_props.2
  have ha1_bd : ∀ m ∈ Finset.Icc 1 (N * D),
      ‖tailCoeff1 S Y N σ m‖ ≤ (K_S * (1 + Real.log (N * D : ℕ))) / (m : ℝ) := by
    intro m hm
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hmND : m ≤ N * D := (Finset.mem_Icc.mp hm).2
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
    have hlogm_nn : 0 ≤ Real.log m := Real.log_nonneg (by exact_mod_cast hm1)
    have hlogm_le : Real.log m ≤ 1 + Real.log (N * D : ℕ) := by
      linarith [Real.log_le_log hm_pos (by exact_mod_cast hmND : (m : ℝ) ≤ (N * D : ℕ))]
    have hpow_le : (m : ℝ) ^ (-(1 + σ)) ≤ 1 / (m : ℝ) := by
      calc (m : ℝ) ^ (-(1 + σ))
          ≤ (m : ℝ) ^ (-1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hm1) (by linarith)
        _ = 1 / (m : ℝ) := by rw [Real.rpow_neg_one, one_div]
    dsimp only [tailCoeff1]
    split_ifs
    · rw [norm_zero]; exact div_nonneg (mul_nonneg hK_pos.le h1logND_nn) hm_pos.le
    · rw [norm_mul, norm_neg, norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_mul, abs_of_nonneg hlogm_nn, abs_of_nonpos (by linarith), neg_sub]
      have hnn : 0 ≤ (m : ℝ) ^ (-(1 + σ)) := Real.rpow_nonneg hm_pos.le _
      calc Real.log m * (1 / (m : ℝ) - (m : ℝ) ^ (-(1 + σ)))
          ≤ (1 + Real.log (N * D : ℕ)) * (1 / (m : ℝ)) :=
            mul_le_mul hlogm_le (by linarith) (by linarith) (by linarith)
        _ ≤ (K_S * (1 + Real.log (N * D : ℕ))) / (m : ℝ) := by
            rw [mul_one_div]
            exact div_le_div_of_nonneg_right (by nlinarith) hm_pos.le
    · rw [norm_zero]; exact div_nonneg (mul_nonneg hK_pos.le h1logND_nn) hm_pos.le
    · rw [norm_mul, norm_neg, norm_I, one_mul, norm_mul, Complex.norm_intCast, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hlogm_nn (Real.rpow_nonneg hm_pos.le _))]
      calc |(convCoeff S N m : ℝ)| * (Real.log m * (m : ℝ) ^ (-(1 + σ)))
          ≤ K_S * ((1 + Real.log (N * D : ℕ)) * (1 / (m : ℝ))) :=
            mul_le_mul (hcoeff_bd m)
              (mul_le_mul hlogm_le hpow_le (Real.rpow_nonneg hm_pos.le _) (by linarith))
              (by positivity) hK_pos.le
        _ = (K_S * (1 + Real.log (N * D : ℕ))) / (m : ℝ) := by ring
  refine ⟨ha1_bd, ?_⟩
  have hsplit : (∑ m ∈ Finset.Icc 1 (N * D), ‖tailCoeff1 S Y N σ m‖ ^ 2) =
      (∑ m ∈ Finset.Icc 1 Y, ‖tailCoeff1 S Y N σ m‖ ^ 2) +
      (∑ m ∈ Finset.Icc (Y + 1) N, ‖tailCoeff1 S Y N σ m‖ ^ 2) +
      (∑ m ∈ Finset.Icc (N + 1) (N * D), ‖tailCoeff1 S Y N σ m‖ ^ 2) := by
    have hu1 : Finset.Icc 1 N = Finset.Icc 1 Y ∪ Finset.Icc (Y + 1) N := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hu2 : Finset.Icc 1 (N * D) = Finset.Icc 1 N ∪ Finset.Icc (N + 1) (N * D) := by
      have hN_ND : N ≤ N * D := Nat.le_mul_of_pos_right N hD_pos
      ext m; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    rw [hu2, Finset.sum_union (Finset.disjoint_left.mpr fun m h1 h2 ↦ by
      have := Finset.mem_Icc.mp h1; have := Finset.mem_Icc.mp h2; omega),
      hu1, Finset.sum_union (Finset.disjoint_left.mpr fun m h1 h2 ↦ by
      have := Finset.mem_Icc.mp h1; have := Finset.mem_Icc.mp h2; omega)]
  rw [hsplit]
  have hp1 : (∑ m ∈ Finset.Icc 1 Y, ‖tailCoeff1 S Y N σ m‖ ^ 2) ≤
      (Y : ℝ) * L_Y ^ 4 * σ ^ 2 := by
    calc (∑ m ∈ Finset.Icc 1 Y, ‖tailCoeff1 S Y N σ m‖ ^ 2)
        ≤ ∑ _m ∈ Finset.Icc 1 Y, L_Y ^ 4 * σ ^ 2 := by
          refine Finset.sum_le_sum fun m hm ↦ ?_
          have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
          have hmY : m ≤ Y := (Finset.mem_Icc.mp hm).2
          have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
          have hLY_nn : 0 ≤ L_Y := by
            have := Real.log_nonneg (by exact_mod_cast hY1 : (1 : ℝ) ≤ Y)
            dsimp only [L_Y]; linarith
          have hnorm_le : ‖tailCoeff1 S Y N σ m‖ ≤ L_Y ^ 2 * σ := by
            dsimp only [tailCoeff1]
            by_cases hm_eq1 : m = 1
            · rw [ite_eq_left_iff.mpr fun hc ↦ (hc hm_eq1).elim, norm_zero]; positivity
            · rw [ite_eq_right_iff.mpr fun hc ↦ (hm_eq1 hc).elim,
                ite_eq_left_iff.mpr fun hc ↦ (hc hmY).elim]
              split_ifs
              · rw [norm_mul, norm_neg, norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
                  abs_mul, abs_of_nonneg (Real.log_nonneg (by exact_mod_cast hm1))]
                have hsub : (m : ℝ) ^ (-(1 + σ)) - 1 / (m : ℝ) =
                    -(1 / (m : ℝ) * (1 - (m : ℝ) ^ (-σ))) := by
                  rw [show -(1 + σ) = -σ - 1 by ring, Real.rpow_sub hm_pos, Real.rpow_one]; ring
                rw [hsub, abs_neg, abs_mul, abs_of_pos (by positivity)]
                have h1sub_nn : 0 ≤ 1 - (m : ℝ) ^ (-σ) := by
                  have : (m : ℝ) ^ (-σ) ≤ 1 := by
                    simpa using Real.rpow_le_rpow_of_exponent_le
                      (by exact_mod_cast hm1 : (1 : ℝ) ≤ m) (by linarith : -σ ≤ 0)
                  linarith
                have h1sub_le : 1 - (m : ℝ) ^ (-σ) ≤ σ * Real.log m := by
                  rw [Real.rpow_def_of_pos hm_pos]
                  have := Real.add_one_le_exp (-(σ * Real.log m))
                  rw [show Real.log m * -σ = -(σ * Real.log m) by ring]; linarith
                rw [abs_of_nonneg h1sub_nn]
                have hinv_le : 1 / (m : ℝ) ≤ 1 :=
                  (div_le_one hm_pos).mpr (by exact_mod_cast hm1)
                have hlog_le : Real.log m ≤ L_Y := by
                  have := Real.log_le_log hm_pos (by exact_mod_cast hmY : (m : ℝ) ≤ Y)
                  dsimp only [L_Y]; linarith
                calc Real.log m * (1 / (m : ℝ) * (1 - (m : ℝ) ^ (-σ)))
                    ≤ L_Y * (1 * (σ * Real.log m)) :=
                      mul_le_mul hlog_le (mul_le_mul hinv_le h1sub_le h1sub_nn zero_le_one)
                        (by positivity) hLY_nn
                  _ = (L_Y * σ) * Real.log m := by ring
                  _ ≤ (L_Y * σ) * L_Y := mul_le_mul_of_nonneg_left hlog_le (by positivity)
                  _ = L_Y ^ 2 * σ := by ring
              · rw [norm_zero]; positivity
          exact (pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2).trans_eq (by ring)
      _ = (Y : ℝ) * L_Y ^ 4 * σ ^ 2 := by
          rw [Finset.sum_const, Nat.card_Icc, show Y + 1 - 1 = Y by omega, nsmul_eq_mul]; ring
  have hp2 : (∑ m ∈ Finset.Icc (Y + 1) N, ‖tailCoeff1 S Y N σ m‖ ^ 2) ≤
      32 / Real.sqrt Y := by
    calc (∑ m ∈ Finset.Icc (Y + 1) N, ‖tailCoeff1 S Y N σ m‖ ^ 2)
        ≤ ∑ m ∈ Finset.Icc (Y + 1) N, (Real.log m) ^ 2 / (m : ℝ) ^ 2 := by
          refine Finset.sum_le_sum fun m hm ↦ ?_
          have hm1 : 1 ≤ m := by have := (Finset.mem_Icc.mp hm).1; omega
          have hmN : m ≤ N := (Finset.mem_Icc.mp hm).2
          have hm_gtY : ¬ m ≤ Y := by have := (Finset.mem_Icc.mp hm).1; omega
          have hm_ne1 : m ≠ 1 := by have := (Finset.mem_Icc.mp hm).1; omega
          have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
          have hc_le1 : |(convCoeff S N m : ℝ)| ≤ 1 := by
            rw [hcoeff_low m (Finset.mem_Icc.mpr ⟨hm1, hmN⟩)]; split_ifs <;> simp
          have hpow : (m : ℝ) ^ (-(1 + σ)) ≤ 1 / (m : ℝ) := by
            calc (m : ℝ) ^ (-(1 + σ))
                ≤ (m : ℝ) ^ (-1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hm1) (by linarith)
              _ = 1 / (m : ℝ) := by rw [Real.rpow_neg_one, one_div]
          have hlog_nn : 0 ≤ Real.log m := Real.log_nonneg (by exact_mod_cast hm1)
          have hn_le : ‖tailCoeff1 S Y N σ m‖ ≤ Real.log m / (m : ℝ) := by
            dsimp only [tailCoeff1]
            rw [ite_eq_right_iff.mpr fun hc ↦ (hm_ne1 hc).elim,
              ite_eq_right_iff.mpr fun hc ↦ (hm_gtY hc).elim,
              norm_mul, norm_neg, norm_I, one_mul, norm_mul,
              Complex.norm_intCast, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg (mul_nonneg hlog_nn (Real.rpow_nonneg hm_pos.le _))]
            calc |(convCoeff S N m : ℝ)| * (Real.log m * (m : ℝ) ^ (-(1 + σ)))
                ≤ 1 * (Real.log m * (1 / (m : ℝ))) :=
                  mul_le_mul hc_le1 (mul_le_mul_of_nonneg_left hpow hlog_nn) (by positivity)
                    zero_le_one
              _ = Real.log m / (m : ℝ) := by ring
          exact (pow_le_pow_left₀ (norm_nonneg _) hn_le 2).trans_eq (by ring)
      _ ≤ 32 / Real.sqrt Y := sum_log_sq_div_sq_gt_le hY1
  have hp3 : (∑ m ∈ Finset.Icc (N + 1) (N * D), ‖tailCoeff1 S Y N σ m‖ ^ 2) ≤
      32 * K_S ^ 2 / U := by
    calc (∑ m ∈ Finset.Icc (N + 1) (N * D), ‖tailCoeff1 S Y N σ m‖ ^ 2)
        ≤ ∑ m ∈ Finset.Icc (N + 1) (N * D), K_S ^ 2 * ((Real.log m) ^ 2 / (m : ℝ) ^ 2) := by
          refine Finset.sum_le_sum fun m hm ↦ ?_
          have hm1 : 1 ≤ m := by have := (Finset.mem_Icc.mp hm).1; omega
          have hm_gtY : ¬ m ≤ Y := by have := (Finset.mem_Icc.mp hm).1; omega
          have hm_ne1 : m ≠ 1 := by have := (Finset.mem_Icc.mp hm).1; omega
          have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
          have hlog_nn : 0 ≤ Real.log m := Real.log_nonneg (by exact_mod_cast hm1)
          have hpow : (m : ℝ) ^ (-(1 + σ)) ≤ 1 / (m : ℝ) := by
            calc (m : ℝ) ^ (-(1 + σ))
                ≤ (m : ℝ) ^ (-1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hm1) (by linarith)
              _ = 1 / (m : ℝ) := by rw [Real.rpow_neg_one, one_div]
          have hn_le : ‖tailCoeff1 S Y N σ m‖ ≤ K_S * (Real.log m / (m : ℝ)) := by
            dsimp only [tailCoeff1]
            rw [ite_eq_right_iff.mpr fun hc ↦ (hm_ne1 hc).elim,
              ite_eq_right_iff.mpr fun hc ↦ (hm_gtY hc).elim,
              norm_mul, norm_neg, norm_I, one_mul, norm_mul,
              Complex.norm_intCast, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg (mul_nonneg hlog_nn (Real.rpow_nonneg hm_pos.le _))]
            calc |(convCoeff S N m : ℝ)| * (Real.log m * (m : ℝ) ^ (-(1 + σ)))
                ≤ K_S * (Real.log m * (1 / (m : ℝ))) :=
                  mul_le_mul (hcoeff_bd m) (mul_le_mul_of_nonneg_left hpow hlog_nn)
                    (by positivity) hK_pos.le
              _ = K_S * (Real.log m / (m : ℝ)) := by ring
          exact (pow_le_pow_left₀ (norm_nonneg _) hn_le 2).trans_eq (by ring)
      _ = K_S ^ 2 * ∑ m ∈ Finset.Icc (N + 1) (N * D), (Real.log m) ^ 2 / (m : ℝ) ^ 2 := by
          rw [← Finset.mul_sum]
      _ ≤ K_S ^ 2 * (32 / Real.sqrt N) :=
          mul_le_mul_of_nonneg_left (sum_log_sq_div_sq_gt_le hN1) (sq_nonneg _)
      _ ≤ K_S ^ 2 * (32 / U) := by
          have hsqrt : U ≤ Real.sqrt N := by
            rw [← Real.sqrt_sq hU.le]; exact Real.sqrt_le_sqrt hN_ge
          exact mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_left (by norm_num) hU hsqrt) (sq_nonneg _)
      _ = 32 * K_S ^ 2 / U := by ring
  linarith

/-! ### 3. Main $H^1$ Mean-Square Tail Theorem -/

private lemma euler_maclaurin_rem0_le {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime)
    {Y N : ℕ} (hY : 2 ≤ Y) (hYN : Y ≤ N) {σ U : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1 / 2)
    (hU5 : 5 ≤ U) (hN_ge : U ^ 2 ≤ (N : ℝ)) :
    let D := ∏ p ∈ S, p
    let B_S := ∏ p ∈ S, (1 + (p : ℝ)⁻¹)
    ∀ t ∈ Set.Icc (U - 1) (2 * U + 1),
      ‖(riemannZeta (((1 + σ : ℝ) : ℂ) + (t : ℂ) * I) *
            eulerProdFin S (((1 + σ : ℝ) : ℂ) + (t : ℂ) * I) - 1 - roughPrefix S Y t) -
          ∑ m ∈ Finset.Icc 1 (N * D),
            tailCoeff0 S Y N σ m * ((m : ℂ) ^ (-((t : ℂ) * I)))‖ ≤
        B_S * (6 / U) := by
  intro D B_S t ht
  have hN1 : 1 ≤ N := by omega
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hU_pos : 0 < U := by linarith
  have ht_ge_half : U / 2 ≤ t := by linarith [ht.1]
  have ht_pos : 0 < t := by linarith
  have ht_le : t ≤ 3 * U := by linarith [ht.2]
  set s : ℂ := ((1 + σ : ℝ) : ℂ) + (t : ℂ) * I
  have hEM_zeta : ‖riemannZeta s - ∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-s)‖ ≤ 6 / U := by
    have hEM := norm_riemannZeta_sub_sum_le hN1 (s := s) (by simp [s]; linarith)
      (by simp [s, ht_pos.ne'])
    refine hEM.trans ?_
    simp only [s, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
      add_zero, add_im, mul_im, zero_add]
    rw [abs_of_pos ht_pos]
    have hNge1 : (1 : ℝ) ≤ N := by exact_mod_cast hN1
    have hr1 : (N : ℝ) ^ (1 - (1 + σ)) ≤ 1 := by
      simpa using Real.rpow_le_rpow_of_exponent_le hNge1 (by linarith : 1 - (1 + σ) ≤ 0)
    have ha1 : (N : ℝ) ^ (1 - (1 + σ)) / t ≤ 2 / U := by
      calc (N : ℝ) ^ (1 - (1 + σ)) / t ≤ 1 / (U / 2) :=
            div_le_div₀ zero_le_one hr1 (by positivity) ht_ge_half
        _ = 2 / U := by ring
    have hnorm_s : ‖((1 + σ : ℝ) : ℂ) + (t : ℂ) * I‖ ≤ 4 * U := by
      have := Complex.norm_le_abs_re_add_abs_im (((1 + σ : ℝ) : ℂ) + (t : ℂ) * I)
      simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
        add_zero, add_im, mul_im, zero_add, abs_of_pos (by linarith : 0 < 1 + σ),
        abs_of_pos ht_pos] at this
      linarith
    have hr2 : (N : ℝ) ^ (-(1 + σ)) ≤ (U ^ 2)⁻¹ := by
      calc (N : ℝ) ^ (-(1 + σ))
          ≤ (N : ℝ) ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hNge1 (by linarith)
        _ = (N : ℝ)⁻¹ := Real.rpow_neg_one _
        _ ≤ (U ^ 2)⁻¹ := inv_anti₀ (sq_pos_of_pos hU_pos) hN_ge
    have hdiv_re : ‖((1 + σ : ℝ) : ℂ) + (t : ℂ) * I‖ / (1 + σ) ≤ 4 * U :=
      (div_le_self (norm_nonneg _) (by linarith)).trans hnorm_s
    have ha2 : ‖((1 + σ : ℝ) : ℂ) + (t : ℂ) * I‖ / (1 + σ) *
        (N : ℝ) ^ (-(1 + σ)) ≤ 4 / U := by
      calc ‖((1 + σ : ℝ) : ℂ) + (t : ℂ) * I‖ / (1 + σ) * (N : ℝ) ^ (-(1 + σ))
          ≤ (4 * U) * (U ^ 2)⁻¹ :=
            mul_le_mul hdiv_re hr2 (Real.rpow_nonneg hN_pos.le _) (by positivity)
        _ = 4 / U := by field_simp [hU_pos.ne']
    have h6 : 2 / U + 4 / U = 6 / U := by ring
    linarith
  have hQ0t : (∑ m ∈ Finset.Icc 1 (N * D),
        tailCoeff0 S Y N σ m * ((m : ℂ) ^ (-((t : ℂ) * I)))) =
      (∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-s)) * eulerProdFin S s - 1 - roughPrefix S Y t :=
    tailPoly0_eq hS hY hYN σ t
  rw [hQ0t]
  have hrew : (riemannZeta s * eulerProdFin S s - 1 - roughPrefix S Y t) -
      ((∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-s)) * eulerProdFin S s - 1 - roughPrefix S Y t) =
      (riemannZeta s - ∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-s)) * eulerProdFin S s := by ring
  rw [hrew, norm_mul]
  have hs_re : 1 ≤ s.re := by simp [s]; linarith
  calc ‖riemannZeta s - ∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-s)‖ * ‖eulerProdFin S s‖
      ≤ (6 / U) * B_S := mul_le_mul hEM_zeta (norm_eulerProdFin_le hS hs_re)
          (norm_nonneg _) (by positivity)
    _ = B_S * (6 / U) := by ring

private lemma euler_maclaurin_rem1_le {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime)
    {Y N : ℕ} (hY : 2 ≤ Y) (hYN : Y ≤ N) (hN3 : 3 ≤ N)
    {σ U : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1 / 2) (hU5 : 5 ≤ U)
    (hN_ge : U ^ 2 ≤ (N : ℝ)) (hlogN_le : Real.log N ≤ 3 * Real.log U) :
    let D := ∏ p ∈ S, p
    let B_S := ∏ p ∈ S, (1 + (p : ℝ)⁻¹)
    let B'_S := (2 : ℝ) ^ S.card * Real.log D
    ∀ t ∈ Set.Icc (U - 1) (2 * U + 1),
      ‖(I * (deriv riemannZeta (((1 + σ : ℝ) : ℂ) + (t : ℂ) * I) *
            eulerProdFin S (((1 + σ : ℝ) : ℂ) + (t : ℂ) * I) +
          riemannZeta (((1 + σ : ℝ) : ℂ) + (t : ℂ) * I) *
            deriv (eulerProdFin S) (((1 + σ : ℝ) : ℂ) + (t : ℂ) * I)) -
          roughPrefixDeriv S Y t) -
          ∑ m ∈ Finset.Icc 1 (N * D),
            tailCoeff1 S Y N σ m * ((m : ℂ) ^ (-((t : ℂ) * I)))‖ ≤
        (B_S + B'_S) * (300 * (1 + Real.log U) / U) := by
  intro D B_S B'_S t ht
  have hN1 : 1 ≤ N := by omega
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hU_pos : 0 < U := by linarith
  have hlogU_ge1 : 1 ≤ Real.log U := by
    have h2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (2 : ℝ)⁻¹ by norm_num)
      rw [Real.log_inv] at h; linarith
    have h4 : (2 : ℝ) ^ 2 ≤ U := by norm_num; linarith
    have := Real.log_le_log (by positivity) h4
    rw [Real.log_pow] at this; push_cast at this; linarith
  have ht_ge4 : 4 ≤ t := by linarith [ht.1]
  have ht_ge_half : U / 2 ≤ t := by linarith [ht.1]
  have ht_pos : 0 < t := by linarith
  have ht_le : t ≤ 3 * U := by linarith [ht.2]
  set s : ℂ := ((1 + σ : ℝ) : ℂ) + (t : ℂ) * I
  have hs_re : 1 ≤ s.re := by simp [s]; linarith
  have hEM_zeta : ‖riemannZeta s - ∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-s)‖ ≤ 6 / U := by
    have hEM := norm_riemannZeta_sub_sum_le hN1 (s := s) (by simp [s]; linarith)
      (by simp [s, ht_pos.ne'])
    refine hEM.trans ?_
    simp only [s, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
      add_zero, add_im, mul_im, zero_add]
    rw [abs_of_pos ht_pos]
    have hNge1 : (1 : ℝ) ≤ N := by exact_mod_cast hN1
    have hr1 : (N : ℝ) ^ (1 - (1 + σ)) ≤ 1 := by
      simpa using Real.rpow_le_rpow_of_exponent_le hNge1 (by linarith : 1 - (1 + σ) ≤ 0)
    have ha1 : (N : ℝ) ^ (1 - (1 + σ)) / t ≤ 2 / U := by
      calc (N : ℝ) ^ (1 - (1 + σ)) / t ≤ 1 / (U / 2) :=
            div_le_div₀ zero_le_one hr1 (by positivity) ht_ge_half
        _ = 2 / U := by ring
    have hnorm_s : ‖((1 + σ : ℝ) : ℂ) + (t : ℂ) * I‖ ≤ 4 * U := by
      have := Complex.norm_le_abs_re_add_abs_im (((1 + σ : ℝ) : ℂ) + (t : ℂ) * I)
      simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
        add_zero, add_im, mul_im, zero_add, abs_of_pos (by linarith : 0 < 1 + σ),
        abs_of_pos ht_pos] at this
      linarith
    have hr2 : (N : ℝ) ^ (-(1 + σ)) ≤ (U ^ 2)⁻¹ := by
      calc (N : ℝ) ^ (-(1 + σ))
          ≤ (N : ℝ) ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hNge1 (by linarith)
        _ = (N : ℝ)⁻¹ := Real.rpow_neg_one _
        _ ≤ (U ^ 2)⁻¹ := inv_anti₀ (sq_pos_of_pos hU_pos) hN_ge
    have hdiv_re : ‖((1 + σ : ℝ) : ℂ) + (t : ℂ) * I‖ / (1 + σ) ≤ 4 * U :=
      (div_le_self (norm_nonneg _) (by linarith)).trans hnorm_s
    have ha2 : ‖((1 + σ : ℝ) : ℂ) + (t : ℂ) * I‖ / (1 + σ) *
        (N : ℝ) ^ (-(1 + σ)) ≤ 4 / U := by
      calc ‖((1 + σ : ℝ) : ℂ) + (t : ℂ) * I‖ / (1 + σ) * (N : ℝ) ^ (-(1 + σ))
          ≤ (4 * U) * (U ^ 2)⁻¹ :=
            mul_le_mul hdiv_re hr2 (Real.rpow_nonneg hN_pos.le _) (by positivity)
        _ = 4 / U := by field_simp [hU_pos.ne']
    have h6 : 2 / U + 4 / U = 6 / U := by ring
    linarith
  have hQ1t : (∑ m ∈ Finset.Icc 1 (N * D),
        tailCoeff1 S Y N σ m * ((m : ℂ) ^ (-((t : ℂ) * I)))) =
      I * ((-(∑ n ∈ Finset.Icc 1 N, ((Real.log n : ℝ) : ℂ) * (n : ℂ) ^ (-s))) *
          eulerProdFin S s +
        (∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-s)) * deriv (eulerProdFin S) s) -
        roughPrefixDeriv S Y t :=
    tailPoly1_eq hS hY hYN σ t
  rw [hQ1t]
  have hrew : (I * (deriv riemannZeta s * eulerProdFin S s +
        riemannZeta s * deriv (eulerProdFin S) s) - roughPrefixDeriv S Y t) -
      (I * ((-(∑ n ∈ Finset.Icc 1 N, ((Real.log n : ℝ) : ℂ) * (n : ℂ) ^ (-s))) *
          eulerProdFin S s +
        (∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-s)) * deriv (eulerProdFin S) s) -
        roughPrefixDeriv S Y t) =
      I * ((deriv riemannZeta s +
          ∑ n ∈ Finset.Icc 1 N, ((Real.log n : ℝ) : ℂ) * (n : ℂ) ^ (-s)) *
        eulerProdFin S s +
        (riemannZeta s - ∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-s)) *
          deriv (eulerProdFin S) s) := by ring
  rw [hrew, norm_mul, norm_I, one_mul]
  have hEMd := norm_deriv_riemannZeta_sub_sum_le hN3 hσ0.le (by linarith) ht_ge4
  have hEMd_le : ‖deriv riemannZeta s +
      ∑ n ∈ Finset.Icc 1 N, ((Real.log n : ℝ) : ℂ) * (n : ℂ) ^ (-s)‖ ≤
      300 * (1 + Real.log U) / U := by
    refine hEMd.trans ?_
    have h4t : 4 / t ≤ 8 / U := by
      calc 4 / t ≤ 4 / (U / 2) :=
            div_le_div_of_nonneg_left (by norm_num) (by positivity) ht_ge_half
        _ = 8 / U := by ring
    have h8t : 8 * (t + 3) / (N : ℝ) ≤ 32 / U := by
      have ht3 : t + 3 ≤ 4 * U := by linarith
      calc 8 * (t + 3) / (N : ℝ)
          ≤ 8 * (4 * U) / U ^ 2 :=
            div_le_div₀ (by positivity) (by linarith) (sq_pos_of_pos hU_pos) hN_ge
        _ = 32 / U := by field_simp [hU_pos.ne']; ring
    have hsum40 : 4 / t + 8 * (t + 3) / (N : ℝ) ≤ 40 / U := by
      have h40 : 8 / U + 32 / U = 40 / U := by ring
      linarith
    calc (2 * Real.log N) * (4 / t + 8 * (t + 3) / (N : ℝ))
        ≤ (6 * (1 + Real.log U)) * (40 / U) :=
          mul_le_mul (by linarith) hsum40 (by positivity) (by positivity)
      _ = 240 * (1 + Real.log U) / U := by ring
      _ ≤ 300 * (1 + Real.log U) / U :=
          div_le_div_of_nonneg_right (by linarith) hU_pos.le
  have hEMz_le : ‖riemannZeta s - ∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-s)‖ ≤
      300 * (1 + Real.log U) / U :=
    hEM_zeta.trans (div_le_div_of_nonneg_right (by linarith) hU_pos.le)
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul]
  have h1 := mul_le_mul hEMd_le (norm_eulerProdFin_le hS hs_re)
    (norm_nonneg _) (by positivity)
  have h2 := mul_le_mul hEMz_le (norm_deriv_eulerProdFin_le hS hs_re)
    (norm_nonneg _) (by positivity)
  linarith

private lemma avg_integral_sq_le_of_approx {U R : ℝ} (hU5 : 5 ≤ U)
    {f Q : ℝ → ℂ} (hf : ContinuousOn f (Set.Icc (U - 1) (2 * U + 1))) (hQ : Continuous Q)
    (hdiff : ∀ t ∈ Set.Icc (U - 1) (2 * U + 1), ‖f t - Q t‖ ≤ R) :
    U⁻¹ * (∫ t in (U - 1)..(2 * U + 1), ‖f t‖ ^ 2) ≤
      2 * (U⁻¹ * ∫ t in (U - 1)..(2 * U + 1), ‖Q t‖ ^ 2) + 4 * R ^ 2 := by
  have hU_pos : 0 < U := by linarith
  have hle_int : U - 1 ≤ 2 * U + 1 := by linarith
  have hint_f : IntervalIntegrable (fun t ↦ ‖f t‖ ^ 2) volume (U - 1) (2 * U + 1) :=
    (hf.norm.pow 2).intervalIntegrable_of_Icc hle_int
  have hint_Q : IntervalIntegrable (fun t ↦ ‖Q t‖ ^ 2) volume (U - 1) (2 * U + 1) :=
    (by fun_prop : Continuous fun t : ℝ ↦ ‖Q t‖ ^ 2).intervalIntegrable _ _
  have hm := intervalIntegral.integral_mono_on hle_int hint_f
    ((hint_Q.const_mul 2).add (intervalIntegrable_const (c := 2 * R ^ 2))) fun t ht ↦ by
      have htri : ‖f t‖ ≤ ‖Q t‖ + R := by
        have h1 : ‖f t‖ ≤ ‖Q t‖ + ‖f t - Q t‖ := by
          calc ‖f t‖ = ‖Q t + (f t - Q t)‖ := by abel_nf
            _ ≤ ‖Q t‖ + ‖f t - Q t‖ := norm_add_le _ _
        linarith [hdiff t ht]
      have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
      nlinarith [sq_nonneg (‖Q t‖ - R)]
  rw [intervalIntegral.integral_add (hint_Q.const_mul 2) intervalIntegrable_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul,
    show 2 * U + 1 - (U - 1) = U + 2 by ring] at hm
  have hmul := mul_le_mul_of_nonneg_left hm (inv_nonneg.mpr hU_pos.le)
  have hU2_le : U⁻¹ * ((U + 2) * (2 * R ^ 2)) ≤ 4 * R ^ 2 := by
    have hU2' : U + 2 ≤ 2 * U := by linarith
    calc U⁻¹ * ((U + 2) * (2 * R ^ 2))
        ≤ U⁻¹ * ((2 * U) * (2 * R ^ 2)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hU2' (by positivity)) (by positivity)
      _ = 4 * R ^ 2 := by field_simp [hU_pos.ne']; ring
  have hrew : U⁻¹ * (2 * (∫ t in (U - 1)..(2 * U + 1), ‖Q t‖ ^ 2) +
        (U + 2) * (2 * R ^ 2)) =
      2 * (U⁻¹ * ∫ t in (U - 1)..(2 * U + 1), ‖Q t‖ ^ 2) +
        U⁻¹ * ((U + 2) * (2 * R ^ 2)) := by ring
  rw [hrew] at hmul; linarith

private lemma continuous_dirichlet_poly_finset (M : ℕ) (a : ℕ → ℂ) :
    Continuous fun t : ℝ ↦ ∑ m ∈ Finset.Icc 1 M, a m * ((m : ℂ) ^ (-((t : ℂ) * I))) :=
  continuous_finset_sum_c _ _ fun m hm ↦ by
    have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr
      (Nat.pos_of_ne_zero (by have := (Finset.mem_Icc.mp hm).1; omega)).ne'
    have : (fun t : ℝ ↦ a m * ((m : ℂ) ^ (-((t : ℂ) * I)))) =
        fun t : ℝ ↦ a m * Complex.exp (Complex.log (m : ℂ) * -((t : ℂ) * I)) := by
      ext t; rw [Complex.cpow_def_of_ne_zero hm_ne]
    rw [this]; fun_prop

private lemma continuousOn_zeta_eulerProd_deriv {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime)
    {σ U : ℝ} (hU5 : 5 ≤ U) :
    ContinuousOn
      (fun t : ℝ ↦ I * (deriv riemannZeta (((1 + σ : ℝ) : ℂ) + (t : ℂ) * I) *
          eulerProdFin S (((1 + σ : ℝ) : ℂ) + (t : ℂ) * I) +
        riemannZeta (((1 + σ : ℝ) : ℂ) + (t : ℂ) * I) *
          deriv (eulerProdFin S) (((1 + σ : ℝ) : ℂ) + (t : ℂ) * I)))
      (Set.Icc (U - 1) (2 * U + 1)) := by
  intro t ht
  have ht_pos : 0 < t := by linarith [ht.1]
  set s : ℂ := ((1 + σ : ℝ) : ℂ) + (t : ℂ) * I
  have hs_ne1 : s ≠ 1 := fun h ↦ by
    have := congrArg Complex.im h; simp [s] at this; linarith
  have hpath : Continuous fun u : ℝ ↦ ((1 + σ : ℝ) : ℂ) + (u : ℂ) * I := by fun_prop
  have hc_z : ContinuousAt
      (fun u : ℝ ↦ riemannZeta (((1 + σ : ℝ) : ℂ) + (u : ℂ) * I)) t :=
    ContinuousAt.comp (g := riemannZeta)
      (f := fun u : ℝ ↦ ((1 + σ : ℝ) : ℂ) + (u : ℂ) * I)
      (differentiableAt_riemannZeta hs_ne1).continuousAt hpath.continuousAt
  have hc_dz : ContinuousAt
      (fun u : ℝ ↦ deriv riemannZeta (((1 + σ : ℝ) : ℂ) + (u : ℂ) * I)) t := by
    have hopen : IsOpen ({1}ᶜ : Set ℂ) := isOpen_compl_singleton
    have hdiff_on : DifferentiableOn ℂ riemannZeta ({1}ᶜ : Set ℂ) :=
      fun z hz ↦ (differentiableAt_riemannZeta hz).differentiableWithinAt
    have hcd := (hdiff_on.deriv hopen).continuousOn.continuousAt (hopen.mem_nhds hs_ne1)
    exact ContinuousAt.comp (g := deriv riemannZeta)
      (f := fun u : ℝ ↦ ((1 + σ : ℝ) : ℂ) + (u : ℂ) * I) hcd hpath.continuousAt
  have hc_P : Continuous
      (fun u : ℝ ↦ eulerProdFin S (((1 + σ : ℝ) : ℂ) + (u : ℂ) * I)) := by
    have hfun : (fun u : ℝ ↦ eulerProdFin S (((1 + σ : ℝ) : ℂ) + (u : ℂ) * I)) =
        fun u : ℝ ↦ ∑ A ∈ S.powerset, ((-1 : ℂ) ^ A.card) *
          Complex.exp (Complex.log ((∏ p ∈ A, p : ℕ) : ℂ) *
            (-(((1 + σ : ℝ) : ℂ) + (u : ℂ) * I))) := by
      ext u; rw [eulerProdFin_eq_sum_powerset hS]
      refine Finset.sum_congr rfl fun A hA ↦ ?_
      have hd_ne : ((∏ p ∈ A, p : ℕ) : ℂ) ≠ 0 := by
        exact_mod_cast
          (Finset.prod_pos fun p hp ↦ (hS p (Finset.mem_powerset.mp hA hp)).pos).ne'
      rw [Complex.cpow_def_of_ne_zero hd_ne]
    rw [hfun]; exact continuous_finset_sum_c _ _ fun _ _ ↦ by fun_prop
  have hc_dP : Continuous
      (fun u : ℝ ↦ deriv (eulerProdFin S) (((1 + σ : ℝ) : ℂ) + (u : ℂ) * I)) := by
    have hfun : (fun u : ℝ ↦ deriv (eulerProdFin S) (((1 + σ : ℝ) : ℂ) + (u : ℂ) * I)) =
        fun u : ℝ ↦ ∑ A ∈ S.powerset, ((-1 : ℂ) ^ A.card) *
          (-((Real.log (∏ p ∈ A, p : ℕ) : ℝ) : ℂ)) *
          Complex.exp (Complex.log ((∏ p ∈ A, p : ℕ) : ℂ) *
            (-(((1 + σ : ℝ) : ℂ) + (u : ℂ) * I))) := by
      ext u; rw [(hasDerivAt_eulerProdFin hS _).deriv]
      refine Finset.sum_congr rfl fun A hA ↦ ?_
      have hd_ne : ((∏ p ∈ A, p : ℕ) : ℂ) ≠ 0 := by
        exact_mod_cast
          (Finset.prod_pos fun p hp ↦ (hS p (Finset.mem_powerset.mp hA hp)).pos).ne'
      rw [Complex.cpow_def_of_ne_zero hd_ne]
    rw [hfun]; exact continuous_finset_sum_c _ _ fun _ _ ↦ by fun_prop
  exact (continuousAt_const.mul ((hc_dz.mul hc_P.continuousAt).add
    (hc_z.mul hc_dP.continuousAt))).continuousWithinAt

private lemma combine_tail0_algebra {Y K B L_Y L_D L_ND L_U σ U C_base : ℝ}
    (hY1 : 1 ≤ Y) (hLY : 1 ≤ L_Y) (hLD : 0 ≤ L_D)
    (hLND : 0 ≤ L_ND) (hLU : 2 ≤ L_U) (hU : 5 ≤ U)
    (hLND_le : L_ND ≤ 3 * (1 + L_D) * L_U)
    (hCb1 : Y ^ 2 * L_Y ^ 4 ≤ C_base) (hCb2 : K ^ 2 * (1 + L_D) ^ 4 ≤ C_base)
    (hCb3 : B ^ 2 ≤ C_base) (hCb_pos : 0 < C_base) :
    (8 * (Y * L_Y ^ 2 * σ ^ 2) + 8 * (1 / Y) + 8 * (K ^ 2 / U ^ 2) +
        400 * K ^ 2 * L_ND ^ 2 / U) + 4 * (B * (6 / U)) ^ 2 ≤
      16 / Y + (2000000 * C_base) * (σ ^ 2 + L_U ^ 4 / U) := by
  have hU_pos : 0 < U := by linarith
  have hY_pos : 0 < Y := by linarith
  have hU_inv : 1 / U ^ 2 ≤ 1 / U := one_div_le_one_div_of_le hU_pos (by nlinarith)
  have hLU4 : 1 ≤ L_U ^ 4 := one_le_pow₀ (by linarith)
  have hLU24 : L_U ^ 2 ≤ L_U ^ 4 := pow_le_pow_right₀ (by linarith) (by omega)
  have hLD4 : 1 ≤ (1 + L_D) ^ 4 := one_le_pow₀ (by linarith)
  have hLD24 : (1 + L_D) ^ 2 ≤ (1 + L_D) ^ 4 := pow_le_pow_right₀ (by linarith) (by omega)
  have hK_le : K ^ 2 ≤ C_base := (le_mul_of_one_le_right (sq_nonneg K) hLD4).trans hCb2
  have hKLD_le : K ^ 2 * (1 + L_D) ^ 2 ≤ C_base :=
    (mul_le_mul_of_nonneg_left hLD24 (sq_nonneg K)).trans hCb2
  have hYL_le : Y * L_Y ^ 2 ≤ C_base := by
    have h1 : Y ≤ Y ^ 2 := by nlinarith
    have h2 : L_Y ^ 2 ≤ L_Y ^ 4 := pow_le_pow_right₀ hLY (by omega)
    exact (mul_le_mul h1 h2 (sq_nonneg _) (by positivity)).trans hCb1
  have hsig : 8 * (Y * L_Y ^ 2 * σ ^ 2) ≤ (2000000 * C_base) * σ ^ 2 := by
    calc 8 * (Y * L_Y ^ 2 * σ ^ 2) = (8 * (Y * L_Y ^ 2)) * σ ^ 2 := by ring
      _ ≤ (2000000 * C_base) * σ ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  have h8Y : 8 * (1 / Y) ≤ 16 / Y := by
    rw [show 8 * (1 / Y) = 8 / Y by ring]
    exact div_le_div_of_nonneg_right (by norm_num) hY_pos.le
  have ha : 8 * (K ^ 2 / U ^ 2) ≤ 8 * C_base * (L_U ^ 4 / U) := by
    calc 8 * (K ^ 2 / U ^ 2) = 8 * K ^ 2 * (1 / U ^ 2) := by ring
      _ ≤ 8 * C_base * (1 / U) := mul_le_mul (by linarith) hU_inv (by positivity) (by positivity)
      _ ≤ 8 * C_base * (L_U ^ 4 / U) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hLU4 hU_pos.le) (by positivity)
  have hb : 400 * K ^ 2 * L_ND ^ 2 / U ≤ 3600 * C_base * (L_U ^ 4 / U) := by
    have hsq : L_ND ^ 2 ≤ 9 * (1 + L_D) ^ 2 * L_U ^ 2 :=
      (pow_le_pow_left₀ hLND hLND_le 2).trans_eq (by ring)
    calc 400 * K ^ 2 * L_ND ^ 2 / U
        ≤ 400 * K ^ 2 * (9 * (1 + L_D) ^ 2 * L_U ^ 2) / U :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq (by positivity)) hU_pos.le
      _ = 3600 * (K ^ 2 * (1 + L_D) ^ 2) * (L_U ^ 2 / U) := by ring
      _ ≤ 3600 * C_base * (L_U ^ 4 / U) :=
          mul_le_mul (by linarith) (div_le_div_of_nonneg_right hLU24 hU_pos.le)
            (by positivity) (by positivity)
  have hc : 4 * (B * (6 / U)) ^ 2 ≤ 144 * C_base * (L_U ^ 4 / U) := by
    calc 4 * (B * (6 / U)) ^ 2 = 144 * B ^ 2 * (1 / U ^ 2) := by ring
      _ ≤ 144 * C_base * (1 / U) := mul_le_mul (by linarith) hU_inv (by positivity) (by positivity)
      _ ≤ 144 * C_base * (L_U ^ 4 / U) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hLU4 hU_pos.le) (by positivity)
  have hU_tot : 8 * (K ^ 2 / U ^ 2) + 400 * K ^ 2 * L_ND ^ 2 / U + 4 * (B * (6 / U)) ^ 2 ≤
      (2000000 * C_base) * (L_U ^ 4 / U) := by
    have hsum : (8 + 3600 + 144) * C_base * (L_U ^ 4 / U) ≤
        (2000000 * C_base) * (L_U ^ 4 / U) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith
  linarith

private lemma combine_tail1_algebra {Y sY K B L_Y L_D L_ND L_U σ U C_base : ℝ}
    (hY1 : 1 ≤ Y) (hsY : 0 ≤ sY) (hLY : 1 ≤ L_Y) (hLD : 0 ≤ L_D)
    (hLND : 0 ≤ L_ND) (hLU : 2 ≤ L_U) (hU : 5 ≤ U)
    (hLND_le : L_ND ≤ 3 * (1 + L_D) * L_U)
    (hCb1 : Y ^ 2 * L_Y ^ 4 ≤ C_base) (hCb2 : K ^ 2 * (1 + L_D) ^ 4 ≤ C_base)
    (hCb3 : B ^ 2 ≤ C_base) (hCb_pos : 0 < C_base) :
    (8 * (Y * L_Y ^ 4 * σ ^ 2) + 8 * (32 / sY) + 8 * (32 * K ^ 2 / U) +
        400 * (K * L_ND) ^ 2 * L_ND ^ 2 / U) + 4 * (B * (300 * L_U / U)) ^ 2 ≤
      512 / sY + (2000000 * C_base) * (σ ^ 2 + L_U ^ 6 / U) := by
  have hU_pos : 0 < U := by linarith
  have hU_inv : 1 / U ^ 2 ≤ 1 / U := one_div_le_one_div_of_le hU_pos (by nlinarith)
  have hLU6 : 1 ≤ L_U ^ 6 := one_le_pow₀ (by linarith)
  have hLU26 : L_U ^ 2 ≤ L_U ^ 6 := pow_le_pow_right₀ (by linarith) (by omega)
  have hLU46 : L_U ^ 4 ≤ L_U ^ 6 := pow_le_pow_right₀ (by linarith) (by omega)
  have hLD4 : 1 ≤ (1 + L_D) ^ 4 := one_le_pow₀ (by linarith)
  have hK_le : K ^ 2 ≤ C_base := (le_mul_of_one_le_right (sq_nonneg K) hLD4).trans hCb2
  have hYL_le : Y * L_Y ^ 4 ≤ C_base := by
    have h1 : Y ≤ Y ^ 2 := by nlinarith
    exact (mul_le_mul_of_nonneg_right h1 (by positivity)).trans hCb1
  have hsig : 8 * (Y * L_Y ^ 4 * σ ^ 2) ≤ (2000000 * C_base) * σ ^ 2 := by
    calc 8 * (Y * L_Y ^ 4 * σ ^ 2) = (8 * (Y * L_Y ^ 4)) * σ ^ 2 := by ring
      _ ≤ (2000000 * C_base) * σ ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  have h256 : 8 * (32 / sY) ≤ 512 / sY := by
    rw [show 8 * (32 / sY) = 256 / sY by ring]
    exact div_le_div_of_nonneg_right (by norm_num) hsY
  have ha : 8 * (32 * K ^ 2 / U) ≤ 256 * C_base * (L_U ^ 6 / U) := by
    calc 8 * (32 * K ^ 2 / U) = 256 * K ^ 2 * (1 / U) := by ring
      _ ≤ 256 * C_base * (L_U ^ 6 / U) :=
          mul_le_mul (by linarith) (div_le_div_of_nonneg_right hLU6 hU_pos.le)
            (by positivity) (by positivity)
  have hb : 400 * (K * L_ND) ^ 2 * L_ND ^ 2 / U ≤ 32400 * C_base * (L_U ^ 6 / U) := by
    have hpow4 : L_ND ^ 4 ≤ 81 * (1 + L_D) ^ 4 * L_U ^ 4 :=
      (pow_le_pow_left₀ hLND hLND_le 4).trans_eq (by ring)
    calc 400 * (K * L_ND) ^ 2 * L_ND ^ 2 / U = 400 * K ^ 2 * L_ND ^ 4 / U := by ring
      _ ≤ 400 * K ^ 2 * (81 * (1 + L_D) ^ 4 * L_U ^ 4) / U :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpow4 (by positivity)) hU_pos.le
      _ = 32400 * (K ^ 2 * (1 + L_D) ^ 4) * (L_U ^ 4 / U) := by ring
      _ ≤ 32400 * C_base * (L_U ^ 6 / U) :=
          mul_le_mul (by linarith) (div_le_div_of_nonneg_right hLU46 hU_pos.le)
            (by positivity) (by positivity)
  have hc : 4 * (B * (300 * L_U / U)) ^ 2 ≤ 360000 * C_base * (L_U ^ 6 / U) := by
    calc 4 * (B * (300 * L_U / U)) ^ 2 = 360000 * B ^ 2 * (L_U ^ 2 * (1 / U ^ 2)) := by ring
      _ ≤ 360000 * C_base * (L_U ^ 2 * (1 / U)) :=
          mul_le_mul (by linarith) (mul_le_mul_of_nonneg_left hU_inv (sq_nonneg _))
            (by positivity) (by positivity)
      _ = 360000 * C_base * (L_U ^ 2 / U) := by ring
      _ ≤ 360000 * C_base * (L_U ^ 6 / U) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hLU26 hU_pos.le) (by positivity)
  have hU_tot : 8 * (32 * K ^ 2 / U) + 400 * (K * L_ND) ^ 2 * L_ND ^ 2 / U +
      4 * (B * (300 * L_U / U)) ^ 2 ≤ (2000000 * C_base) * (L_U ^ 6 / U) := by
    have hsum : (256 + 32400 + 360000) * C_base * (L_U ^ 6 / U) ≤
        (2000000 * C_base) * (L_U ^ 6 / U) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith
  linarith

/-- **Main rough-Euler-tail $H^1$ mean-square bound on $[U - 1, 2 U + 1]$**:
for any finite set of primes $S$ and cutoff $Y \ge 2$, letting
$g_{S, \sigma}(t) := \zeta(1 + \sigma + i t) P_S(1 + \sigma + i t) - 1$, there exists a constant
$C_1(S, Y) > 0$ (depending only on $S$ and $Y$, independent of $\sigma$ and $U$) such that
for all $\sigma \in (0, 1 / 2]$ and $U \ge \max(5, Y)$:
1. $U^{-1} \int_{U - 1}^{2 U + 1} \|g_{S, \sigma}(t) - G_{S, Y}(t)\|^2\,dt
   \le \dfrac{16}{Y} + C_1(S, Y) \Bigl(\sigma^2 + \dfrac{(1 + \log U)^4}{U}\Bigr)$,
2. $U^{-1} \int_{U - 1}^{2 U + 1} \|g'_{S, \sigma}(t) - G'_{S, Y}(t)\|^2\,dt
   \le \dfrac{512}{\sqrt{Y}} + C_1(S, Y) \Bigl(\sigma^2 + \dfrac{(1 + \log U)^6}{U}\Bigr)$. -/
theorem exists_roughEulerTail_L2_bound {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime)
    {Y : ℕ} (hY : 2 ≤ Y) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ σ : ℝ, 0 < σ → σ ≤ 1 / 2 →
      ∀ U : ℝ, max 5 (Y : ℝ) ≤ U →
        let g : ℝ → ℂ := fun t ↦
          riemannZeta (((1 + σ : ℝ) : ℂ) + (t : ℂ) * I) *
            eulerProdFin S (((1 + σ : ℝ) : ℂ) + (t : ℂ) * I) - 1
        let g' : ℝ → ℂ := fun t ↦
          I * (deriv riemannZeta (((1 + σ : ℝ) : ℂ) + (t : ℂ) * I) *
              eulerProdFin S (((1 + σ : ℝ) : ℂ) + (t : ℂ) * I) +
            riemannZeta (((1 + σ : ℝ) : ℂ) + (t : ℂ) * I) *
              deriv (eulerProdFin S) (((1 + σ : ℝ) : ℂ) + (t : ℂ) * I))
        (∀ t ∈ Set.Icc (U - 1) (2 * U + 1), HasDerivAt g (g' t) t) ∧
        U⁻¹ * ∫ t in (U - 1)..(2 * U + 1), ‖g t - roughPrefix S Y t‖ ^ 2 ≤
          16 / (Y : ℝ) + C₁ * (σ ^ 2 + (1 + Real.log U) ^ 4 / U) ∧
        U⁻¹ * ∫ t in (U - 1)..(2 * U + 1), ‖g' t - roughPrefixDeriv S Y t‖ ^ 2 ≤
          512 / Real.sqrt Y + C₁ * (σ ^ 2 + (1 + Real.log U) ^ 6 / U) := by
  set D : ℕ := ∏ p ∈ S, p
  have hD_pos : 0 < D := Finset.prod_pos fun p hp ↦ (hS p hp).pos
  have hD_ge1 : (1 : ℝ) ≤ D := by exact_mod_cast hD_pos
  set K_S : ℝ := (2 : ℝ) ^ S.card
  set B_S : ℝ := ∏ p ∈ S, (1 + (p : ℝ)⁻¹)
  set B'_S : ℝ := K_S * Real.log D
  have hK_pos : 0 < K_S := by positivity
  have hB_pos : 0 < B_S := Finset.prod_pos fun p _ ↦ by positivity
  have hB'_nn : 0 ≤ B'_S := mul_nonneg hK_pos.le (Real.log_nonneg hD_ge1)
  have hlogD_nn : 0 ≤ Real.log D := Real.log_nonneg hD_ge1
  have hY1 : 1 ≤ Y := by omega
  have hY_pos : (0 : ℝ) < Y := Nat.cast_pos.mpr hY1
  set L_Y : ℝ := 1 + Real.log Y
  have hLY_ge1 : 1 ≤ L_Y := by
    have : 0 ≤ Real.log Y := Real.log_nonneg (by exact_mod_cast hY1)
    linarith
  set C_base : ℝ := (Y : ℝ) ^ 2 * L_Y ^ 4 + K_S ^ 2 * (1 + Real.log D) ^ 4 +
    (B_S + B'_S + 1) ^ 2 + 1
  set C₁ : ℝ := 2000000 * C_base
  refine ⟨C₁, by positivity, fun σ hσ0 hσ1 U hU_max ↦ ?_⟩
  have hU5 : 5 ≤ U := (le_max_left 5 (Y : ℝ)).trans hU_max
  have hUY : (Y : ℝ) ≤ U := (le_max_right 5 (Y : ℝ)).trans hU_max
  have hU2 : 2 ≤ U := by linarith
  have hU_pos : 0 < U := by linarith
  have hlogU_ge1 : 1 ≤ Real.log U := by
    have h2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (2 : ℝ)⁻¹ by norm_num)
      rw [Real.log_inv] at h; linarith
    have h4 : (2 : ℝ) ^ 2 ≤ U := by norm_num; linarith
    have := Real.log_le_log (by positivity) h4
    rw [Real.log_pow] at this; push_cast at this; linarith
  let g : ℝ → ℂ := fun t ↦
    riemannZeta (((1 + σ : ℝ) : ℂ) + (t : ℂ) * I) *
      eulerProdFin S (((1 + σ : ℝ) : ℂ) + (t : ℂ) * I) - 1
  let g' : ℝ → ℂ := fun t ↦
    I * (deriv riemannZeta (((1 + σ : ℝ) : ℂ) + (t : ℂ) * I) *
        eulerProdFin S (((1 + σ : ℝ) : ℂ) + (t : ℂ) * I) +
      riemannZeta (((1 + σ : ℝ) : ℂ) + (t : ℂ) * I) *
        deriv (eulerProdFin S) (((1 + σ : ℝ) : ℂ) + (t : ℂ) * I))
  have hderiv_g : ∀ t ∈ Set.Icc (U - 1) (2 * U + 1), HasDerivAt g (g' t) t := by
    intro t ht
    have ht_pos : 0 < t := by linarith [ht.1]
    set s : ℂ := ((1 + σ : ℝ) : ℂ) + (t : ℂ) * I
    have hs_ne1 : s ≠ 1 := fun h ↦ by
      have := congrArg Complex.im h; simp [s] at this; linarith
    have hd_lin : HasDerivAt (fun x : ℝ ↦ ((1 + σ : ℝ) : ℂ) + (x : ℂ) * I) I t := by
      simpa using ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const I).const_add
        ((1 + σ : ℝ) : ℂ)
    have hd_z : HasDerivAt (fun x : ℝ ↦ riemannZeta (((1 + σ : ℝ) : ℂ) + (x : ℂ) * I))
        (deriv riemannZeta s * I) t :=
      ((differentiableAt_riemannZeta hs_ne1).hasDerivAt).comp t hd_lin
    have hd_P : HasDerivAt (fun x : ℝ ↦ eulerProdFin S (((1 + σ : ℝ) : ℂ) + (x : ℂ) * I))
        (deriv (eulerProdFin S) s * I) t := by
      have hP := hasDerivAt_eulerProdFin hS s
      rw [hP.deriv]; exact hP.comp t hd_lin
    exact ((hd_z.mul hd_P).sub_const (1 : ℂ)).congr_deriv (by dsimp only [g', s]; ring)
  set N : ℕ := ⌈U ^ 2⌉₊
  have hN_ge_Usq : U ^ 2 ≤ (N : ℝ) := Nat.le_ceil _
  have hN_le : (N : ℝ) ≤ U ^ 2 + 1 := by
    have := Nat.ceil_lt_add_one (show 0 ≤ U ^ 2 by positivity); linarith
  have hN3 : 3 ≤ N := by
    have : (25 : ℝ) ≤ (N : ℝ) := by nlinarith
    exact_mod_cast (by linarith : (3 : ℝ) ≤ N)
  have hN1 : 1 ≤ N := by omega
  have hYN : Y ≤ N := by
    have : (Y : ℝ) ≤ (N : ℝ) := by nlinarith
    exact_mod_cast this
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hND1 : 1 ≤ N * D := Nat.mul_pos hN1 hD_pos
  have hlogN_le : Real.log N ≤ 3 * Real.log U := by
    have h1 : (N : ℝ) ≤ U ^ 3 := by nlinarith
    have h2 := Real.log_le_log hN_pos h1
    rw [Real.log_pow] at h2; push_cast at h2; exact h2
  have hlogND_le : 1 + Real.log (N * D : ℕ) ≤ 3 * (1 + Real.log D) * (1 + Real.log U) := by
    rw [Nat.cast_mul, Real.log_mul hN_pos.ne' (by positivity)]
    nlinarith
  have hrem0_pt := euler_maclaurin_rem0_le hS hY hYN hσ0 hσ1 hU5 hN_ge_Usq
  have hrem1_pt := euler_maclaurin_rem1_le hS hY hYN hN3 hσ0 hσ1 hU5 hN_ge_Usq hlogN_le
  obtain ⟨ha0_bd, hdiag0⟩ := tailCoeff0_bounds hS hY hYN hσ0 hU_pos hN_ge_Usq
  obtain ⟨ha1_bd, hdiag1⟩ := tailCoeff1_bounds hS hY hYN hσ0 hU_pos hN_ge_Usq
  have h1logND_nn : 0 ≤ 1 + Real.log (N * D : ℕ) := by
    linarith [Real.log_nonneg (by exact_mod_cast hND1 : (1 : ℝ) ≤ (N * D : ℕ))]
  have hQ0_l2 := avg_integral_dirichlet_poly_sq_le_of_bound hU2 hK_pos.le hND1 ha0_bd
  have hQ1_l2 := avg_integral_dirichlet_poly_sq_le_of_bound hU2
    (mul_nonneg hK_pos.le h1logND_nn) hND1 ha1_bd
  have hcont_g : ContinuousOn (fun t : ℝ ↦ g t - roughPrefix S Y t)
      (Set.Icc (U - 1) (2 * U + 1)) := by
    have h1 : ContinuousOn g (Set.Icc (U - 1) (2 * U + 1)) := fun t ht ↦
      (hderiv_g t ht).continuousAt.continuousWithinAt
    have h2 : Continuous (roughPrefix S Y) :=
      continuous_finset_sum_c _ _ fun _ _ ↦ by fun_prop
    exact h1.sub h2.continuousOn
  have hcont_g' : ContinuousOn (fun t : ℝ ↦ g' t - roughPrefixDeriv S Y t)
      (Set.Icc (U - 1) (2 * U + 1)) :=
    (continuousOn_zeta_eulerProd_deriv hS hU5).sub
      (continuous_finset_sum_c _ _ fun _ _ ↦ by fun_prop).continuousOn
  have hQ0_cont := continuous_dirichlet_poly_finset (N * D) (tailCoeff0 S Y N σ)
  have hQ1_cont := continuous_dirichlet_poly_finset (N * D) (tailCoeff1 S Y N σ)
  have hCb1 : (Y : ℝ) ^ 2 * L_Y ^ 4 ≤ C_base := by
    have h1 : (0 : ℝ) ≤ K_S ^ 2 * (1 + Real.log D) ^ 4 + (B_S + B'_S + 1) ^ 2 + 1 := by positivity
    dsimp only [C_base]; linarith
  have hCb2 : K_S ^ 2 * (1 + Real.log D) ^ 4 ≤ C_base := by
    have h1 : (0 : ℝ) ≤ (Y : ℝ) ^ 2 * L_Y ^ 4 := by positivity
    have h2 : (0 : ℝ) ≤ (B_S + B'_S + 1) ^ 2 + 1 := by positivity
    dsimp only [C_base]; linarith
  have hCb3_0 : B_S ^ 2 ≤ C_base := by
    have h1 : B_S ^ 2 ≤ (B_S + B'_S + 1) ^ 2 := pow_le_pow_left₀ hB_pos.le (by linarith) 2
    have h2 : (0 : ℝ) ≤ (Y : ℝ) ^ 2 * L_Y ^ 4 + K_S ^ 2 * (1 + Real.log D) ^ 4 := by positivity
    dsimp only [C_base]; linarith
  have hCb3_1 : (B_S + B'_S) ^ 2 ≤ C_base := by
    have h1 : (B_S + B'_S) ^ 2 ≤ (B_S + B'_S + 1) ^ 2 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 2
    have h2 : (0 : ℝ) ≤ (Y : ℝ) ^ 2 * L_Y ^ 4 + K_S ^ 2 * (1 + Real.log D) ^ 4 := by positivity
    dsimp only [C_base]; linarith
  have hCb_pos : 0 < C_base := by positivity
  refine ⟨hderiv_g, ?_, ?_⟩
  · have hstep := avg_integral_sq_le_of_approx hU5 hcont_g hQ0_cont hrem0_pt
    have hQ0_comb : 2 * (U⁻¹ * ∫ t in (U - 1)..(2 * U + 1),
          ‖∑ m ∈ Finset.Icc 1 (N * D),
            tailCoeff0 S Y N σ m * ((m : ℂ) ^ (-((t : ℂ) * I)))‖ ^ 2) ≤
        8 * ((Y : ℝ) * L_Y ^ 2 * σ ^ 2) + 8 * (1 / (Y : ℝ)) + 8 * (K_S ^ 2 / U ^ 2) +
          400 * K_S ^ 2 * (1 + Real.log (N * D : ℕ)) ^ 2 / U := by
      calc 2 * (U⁻¹ * ∫ t in (U - 1)..(2 * U + 1),
              ‖∑ m ∈ Finset.Icc 1 (N * D),
                tailCoeff0 S Y N σ m * ((m : ℂ) ^ (-((t : ℂ) * I)))‖ ^ 2)
          ≤ 2 * (4 * ∑ n ∈ Finset.Icc 1 (N * D), ‖tailCoeff0 S Y N σ n‖ ^ 2 +
              200 * K_S ^ 2 * (1 + Real.log (N * D : ℕ)) ^ 2 / U) :=
            mul_le_mul_of_nonneg_left hQ0_l2 zero_le_two
        _ = 8 * ∑ m ∈ Finset.Icc 1 (N * D), ‖tailCoeff0 S Y N σ m‖ ^ 2 +
              400 * K_S ^ 2 * (1 + Real.log (N * D : ℕ)) ^ 2 / U := by ring
        _ ≤ 8 * ((Y : ℝ) * L_Y ^ 2 * σ ^ 2 + 1 / (Y : ℝ) + K_S ^ 2 / U ^ 2) +
              400 * K_S ^ 2 * (1 + Real.log (N * D : ℕ)) ^ 2 / U :=
            add_le_add_left (mul_le_mul_of_nonneg_left hdiag0 (by norm_num)) _
        _ = 8 * ((Y : ℝ) * L_Y ^ 2 * σ ^ 2) + 8 * (1 / (Y : ℝ)) + 8 * (K_S ^ 2 / U ^ 2) +
              400 * K_S ^ 2 * (1 + Real.log (N * D : ℕ)) ^ 2 / U := by ring
    exact (hstep.trans (add_le_add hQ0_comb le_rfl)).trans
      (combine_tail0_algebra (by exact_mod_cast hY1) hLY_ge1 hlogD_nn
        h1logND_nn (by linarith) hU5 hlogND_le hCb1 hCb2 hCb3_0 hCb_pos)
  · have hstep := avg_integral_sq_le_of_approx hU5 hcont_g' hQ1_cont hrem1_pt
    have hQ1_comb : 2 * (U⁻¹ * ∫ t in (U - 1)..(2 * U + 1),
          ‖∑ m ∈ Finset.Icc 1 (N * D),
            tailCoeff1 S Y N σ m * ((m : ℂ) ^ (-((t : ℂ) * I)))‖ ^ 2) ≤
        8 * ((Y : ℝ) * L_Y ^ 4 * σ ^ 2) + 8 * (32 / Real.sqrt Y) + 8 * (32 * K_S ^ 2 / U) +
          400 * (K_S * (1 + Real.log (N * D : ℕ))) ^ 2 * (1 + Real.log (N * D : ℕ)) ^ 2 / U := by
      calc 2 * (U⁻¹ * ∫ t in (U - 1)..(2 * U + 1),
              ‖∑ m ∈ Finset.Icc 1 (N * D),
                tailCoeff1 S Y N σ m * ((m : ℂ) ^ (-((t : ℂ) * I)))‖ ^ 2)
          ≤ 2 * (4 * ∑ n ∈ Finset.Icc 1 (N * D), ‖tailCoeff1 S Y N σ n‖ ^ 2 +
              200 * (K_S * (1 + Real.log (N * D : ℕ))) ^ 2 *
                (1 + Real.log (N * D : ℕ)) ^ 2 / U) :=
            mul_le_mul_of_nonneg_left hQ1_l2 zero_le_two
        _ = 8 * ∑ m ∈ Finset.Icc 1 (N * D), ‖tailCoeff1 S Y N σ m‖ ^ 2 +
              400 * (K_S * (1 + Real.log (N * D : ℕ))) ^ 2 *
                (1 + Real.log (N * D : ℕ)) ^ 2 / U := by ring
        _ ≤ 8 * ((Y : ℝ) * L_Y ^ 4 * σ ^ 2 + 32 / Real.sqrt Y + 32 * K_S ^ 2 / U) +
              400 * (K_S * (1 + Real.log (N * D : ℕ))) ^ 2 *
                (1 + Real.log (N * D : ℕ)) ^ 2 / U :=
            add_le_add_left (mul_le_mul_of_nonneg_left hdiag1 (by norm_num)) _
        _ = 8 * ((Y : ℝ) * L_Y ^ 4 * σ ^ 2) + 8 * (32 / Real.sqrt Y) + 8 * (32 * K_S ^ 2 / U) +
              400 * (K_S * (1 + Real.log (N * D : ℕ))) ^ 2 *
                (1 + Real.log (N * D : ℕ)) ^ 2 / U := by ring
    exact (hstep.trans (add_le_add hQ1_comb le_rfl)).trans
      (combine_tail1_algebra (by exact_mod_cast hY1) (Real.sqrt_nonneg _)
        hLY_ge1 hlogD_nn h1logND_nn (by linarith) hU5 hlogND_le
        hCb1 hCb2 hCb3_1 hCb_pos)

end RiemannZeta
