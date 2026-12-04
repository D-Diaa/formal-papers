module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Weakly Singular Volterra–Gronwall Inequality

Proves a self-contained weakly singular Volterra–Gronwall bound for bounded nonnegative
measurable functions $g$ on $(c, T]$ satisfying
$$g(t) \le A_0 (t - c)^{-1/2} + A_1 + K \int_c^t (t - s)^{-1/2} g(s)\,ds.$$
One iteration of the weakly singular kernel removes the $(t - s)^{-1/2}$ singularity via
$\int_r^t (t - s)^{-1/2} (s - r)^{-1/2}\,ds \le 4$, reducing to standard $n$-step Picard
iteration and producing a bound depending only on $(A_0, A_1, K, T - c)$, independent of any
a priori bound $B$ on $g$.
-/

@[expose] public section

noncomputable section

namespace IncompressibleNavierStokes

open MeasureTheory Set Filter

lemma integral_Ioo_rpow_neg_half_sub {a b : ℝ} (hab : a < b) :
    ∫ s in Ioo a b, (s - a) ^ (-1 / 2 : ℝ) = 2 * (b - a) ^ (1 / 2 : ℝ) := by
  have hint_pos : IntervalIntegrable (fun u : ℝ ↦ u ^ (-1 / 2 : ℝ)) volume 0 (b - a) :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have hint : IntegrableOn (fun s : ℝ ↦ (s - a) ^ (-1 / 2 : ℝ)) (Ioo a b) volume := by
    have hcomp := hint_pos.comp_sub_right a
    simp only [zero_add, sub_add_cancel] at hcomp
    exact (intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).mp hcomp
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le hab.le]
  calc ∫ s in a..b, (s - a) ^ (-1 / 2 : ℝ)
      = ∫ u in (a - a)..(b - a), u ^ (-1 / 2 : ℝ) :=
        intervalIntegral.integral_comp_sub_right (fun u : ℝ ↦ u ^ (-1 / 2 : ℝ)) a
    _ = ∫ u in (0 : ℝ)..(b - a), u ^ (-1 / 2 : ℝ) := by rw [sub_self]
    _ = ((b - a) ^ (-1 / 2 + 1 : ℝ) - (0 : ℝ) ^ (-1 / 2 + 1 : ℝ)) / (-1 / 2 + 1 : ℝ) :=
        integral_rpow (Or.inl (by norm_num))
    _ = 2 * (b - a) ^ (1 / 2 : ℝ) := by
        rw [show (-1 / 2 + 1 : ℝ) = 1 / 2 by norm_num, Real.zero_rpow (by norm_num), sub_zero]
        ring

lemma integral_Ioo_sub_rpow_neg_half {a b : ℝ} (hab : a < b) :
    ∫ s in Ioo a b, (b - s) ^ (-1 / 2 : ℝ) = 2 * (b - a) ^ (1 / 2 : ℝ) := by
  have h1 := integral_Ioo_rpow_neg_half_sub hab
  have hswap : ∫ s in Ioo a b, (b - s) ^ (-1 / 2 : ℝ) =
      ∫ s in Ioo a b, (s - a) ^ (-1 / 2 : ℝ) := by
    simp_rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hab.le]
    calc ∫ s in a..b, (b - s) ^ (-1 / 2 : ℝ)
        = ∫ s in a..b, ((a + b - s) - a) ^ (-1 / 2 : ℝ) := by
          refine intervalIntegral.integral_congr fun x _ ↦ ?_
          ring_nf
      _ = ∫ u in (a + b - b)..(a + b - a), (u - a) ^ (-1 / 2 : ℝ) :=
          intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ (u - a) ^ (-1 / 2 : ℝ)) (a + b)
      _ = ∫ u in a..b, (u - a) ^ (-1 / 2 : ℝ) := by
          rw [add_sub_cancel_right, add_sub_cancel_left]
  rw [hswap, h1]

lemma integrableOn_Ioo_rpow_neg_half_sub {a b : ℝ} (hab : a < b) :
    IntegrableOn (fun s : ℝ ↦ (s - a) ^ (-1 / 2 : ℝ)) (Ioo a b) volume := by
  have h1 : IntervalIntegrable (fun u : ℝ ↦ u ^ (-1 / 2 : ℝ)) volume 0 (b - a) :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have h2 := h1.comp_sub_right a
  simp only [zero_add, sub_add_cancel] at h2
  exact (intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).mp h2

lemma integrableOn_Ioo_sub_rpow_neg_half {a b : ℝ} (hab : a < b) :
    IntegrableOn (fun s : ℝ ↦ (b - s) ^ (-1 / 2 : ℝ)) (Ioo a b) volume := by
  have h1 : IntervalIntegrable (fun u : ℝ ↦ u ^ (-1 / 2 : ℝ)) volume 0 (b - a) :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have h2 := h1.comp_sub_left b
  simp only [sub_zero, sub_sub_cancel] at h2
  exact (intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).mp h2.symm

lemma integrableOn_Ioo_sub_rpow_neg_half_mul_sub {r t : ℝ} (hrt : r < t) :
    IntegrableOn (fun s : ℝ ↦ (t - s) ^ (-1 / 2 : ℝ) * (s - r) ^ (-1 / 2 : ℝ))
      (Ioo r t) volume := by
  let m : ℝ := (r + t) / 2
  have hrm : r < m := by dsimp [m]; linarith
  have hmt : m < t := by dsimp [m]; linarith
  have haesm : AEStronglyMeasurable
      (fun s : ℝ ↦ (t - s) ^ (-1 / 2 : ℝ) * (s - r) ^ (-1 / 2 : ℝ)) volume :=
    ((measurable_const.sub measurable_id).pow_const _).mul
      ((measurable_id.sub measurable_const).pow_const _) |>.aestronglyMeasurable
  have hsub1 : IntegrableOn (fun s : ℝ ↦ (t - s) ^ (-1 / 2 : ℝ) * (s - r) ^ (-1 / 2 : ℝ))
      (Ioc r m) volume := by
    rw [IntegrableOn, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    have hm_int : IntegrableOn (fun s ↦ (t - m) ^ (-1 / 2 : ℝ) * (s - r) ^ (-1 / 2 : ℝ))
        (Ioo r m) volume :=
      (integrableOn_Ioo_rpow_neg_half_sub hrm).const_mul _
    refine hm_int.mono' haesm.restrict ((ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (by linarith [hs.2, hmt]) _)
      (Real.rpow_nonneg (by linarith [hs.1]) _))]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_nonpos (sub_pos.mpr hmt) (by linarith [hs.2]) (by norm_num))
      (Real.rpow_nonneg (by linarith [hs.1]) _)
  have hsub2 : IntegrableOn (fun s ↦ (t - s) ^ (-1 / 2 : ℝ) * (s - r) ^ (-1 / 2 : ℝ))
      (Ioo m t) volume := by
    have hm_int : IntegrableOn (fun s ↦ (t - s) ^ (-1 / 2 : ℝ) * (m - r) ^ (-1 / 2 : ℝ))
        (Ioo m t) volume :=
      (integrableOn_Ioo_sub_rpow_neg_half hmt).mul_const _
    refine hm_int.mono' haesm.restrict ((ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (by linarith [hs.2]) _)
      (Real.rpow_nonneg (by linarith [hs.1, hrm]) _))]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos (sub_pos.mpr hrm) (by linarith [hs.1]) (by norm_num))
      (Real.rpow_nonneg (by linarith [hs.2]) _)
  have hunion : Ioo r t ⊆ Ioc r m ∪ Ioo m t := fun s hs ↦ by
    by_cases hsm : s ≤ m
    · exact Or.inl ⟨hs.1, hsm⟩
    · exact Or.inr ⟨not_le.mp hsm, hs.2⟩
  exact (hsub1.union hsub2).mono_set hunion

lemma integral_Ioo_sub_rpow_neg_half_mul_sub_le {r t : ℝ} (hrt : r < t) :
    ∫ s in Ioo r t, (t - s) ^ (-1 / 2 : ℝ) * (s - r) ^ (-1 / 2 : ℝ) ≤ 4 := by
  let m : ℝ := (r + t) / 2
  have hrm : r < m := by dsimp [m]; linarith
  have hmt : m < t := by dsimp [m]; linarith
  have hhalf : m - r = (t - r) / 2 ∧ t - m = (t - r) / 2 := by
    dsimp [m]; constructor <;> ring
  have hint := integrableOn_Ioo_sub_rpow_neg_half_mul_sub hrt
  have h1 : ∫ s in Ioo r m, (t - s) ^ (-1 / 2 : ℝ) * (s - r) ^ (-1 / 2 : ℝ) ≤ 2 := by
    calc ∫ s in Ioo r m, (t - s) ^ (-1 / 2 : ℝ) * (s - r) ^ (-1 / 2 : ℝ)
        ≤ ∫ s in Ioo r m, (t - m) ^ (-1 / 2 : ℝ) * (s - r) ^ (-1 / 2 : ℝ) := by
          refine setIntegral_mono_on (hint.mono_set (Ioo_subset_Ioo le_rfl hmt.le))
            ((integrableOn_Ioo_rpow_neg_half_sub hrm).const_mul _) measurableSet_Ioo
            fun s hs ↦ ?_
          exact mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow_of_nonpos (sub_pos.mpr hmt) (by linarith [hs.2]) (by norm_num))
            (Real.rpow_nonneg (by linarith [hs.1]) _)
      _ = (t - m) ^ (-1 / 2 : ℝ) * (2 * (m - r) ^ (1 / 2 : ℝ)) := by
          rw [integral_const_mul, integral_Ioo_rpow_neg_half_sub hrm]
      _ = 2 * ((t - r) / 2) ^ ((-1 / 2 : ℝ) + (1 / 2 : ℝ)) := by
          rw [hhalf.1, hhalf.2, Real.rpow_add (by linarith)]; ring
      _ = 2 := by norm_num
  have h2 : ∫ s in Ioo m t, (t - s) ^ (-1 / 2 : ℝ) * (s - r) ^ (-1 / 2 : ℝ) ≤ 2 := by
    calc ∫ s in Ioo m t, (t - s) ^ (-1 / 2 : ℝ) * (s - r) ^ (-1 / 2 : ℝ)
        ≤ ∫ s in Ioo m t, (t - s) ^ (-1 / 2 : ℝ) * (m - r) ^ (-1 / 2 : ℝ) := by
          refine setIntegral_mono_on (hint.mono_set (Ioo_subset_Ioo hrm.le le_rfl))
            ((integrableOn_Ioo_sub_rpow_neg_half hmt).mul_const _) measurableSet_Ioo
            fun s hs ↦ ?_
          exact mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_nonpos (sub_pos.mpr hrm) (by linarith [hs.1]) (by norm_num))
            (Real.rpow_nonneg (by linarith [hs.2]) _)
      _ = (2 * (t - m) ^ (1 / 2 : ℝ)) * (m - r) ^ (-1 / 2 : ℝ) := by
          rw [integral_mul_const, integral_Ioo_sub_rpow_neg_half hmt]
      _ = 2 * ((t - r) / 2) ^ ((1 / 2 : ℝ) + (-1 / 2 : ℝ)) := by
          rw [hhalf.1, hhalf.2, Real.rpow_add (by linarith)]; ring
      _ = 2 := by norm_num
  have hsplit : ∫ s in Ioo r t, (t - s) ^ (-1 / 2 : ℝ) * (s - r) ^ (-1 / 2 : ℝ) =
      (∫ s in Ioo r m, (t - s) ^ (-1 / 2 : ℝ) * (s - r) ^ (-1 / 2 : ℝ)) +
        (∫ s in Ioo m t, (t - s) ^ (-1 / 2 : ℝ) * (s - r) ^ (-1 / 2 : ℝ)) := by
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hrt.le,
      ← intervalIntegral.integral_add_adjacent_intervals
        ((intervalIntegrable_iff_integrableOn_Ioo_of_le hrm.le).mpr
          (hint.mono_set (Ioo_subset_Ioo le_rfl hmt.le)))
        ((intervalIntegrable_iff_integrableOn_Ioo_of_le hmt.le).mpr
          (hint.mono_set (Ioo_subset_Ioo hrm.le le_rfl))),
      intervalIntegral.integral_of_le hrm.le, intervalIntegral.integral_of_le hmt.le,
      ← Measure.restrict_congr_set Ioo_ae_eq_Ioc,
      ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  linarith

private lemma integral_Ioo_sub_pow {c t : ℝ} (hct : c ≤ t) (k : ℕ) :
    ∫ r in Ioo c t, (r - c) ^ k = (t - c) ^ (k + 1) / ((k : ℝ) + 1) := by
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hct]
  calc ∫ r in c..t, (r - c) ^ k
      = ∫ u in (c - c)..(t - c), u ^ k :=
        intervalIntegral.integral_comp_sub_right (fun u : ℝ ↦ u ^ k) c
    _ = ∫ u in (0 : ℝ)..(t - c), u ^ k := by rw [sub_self]
    _ = ((t - c) ^ (k + 1) - (0 : ℝ) ^ (k + 1)) / ((k : ℝ) + 1) := integral_pow k
    _ = (t - c) ^ (k + 1) / ((k : ℝ) + 1) := by
        rw [zero_pow (Nat.succ_ne_zero k), sub_zero]

private lemma picard_gronwall_Icc {c T C_H K' B_H : ℝ} (_hcT : c < T) (hCH : 0 ≤ C_H)
    (hK' : 0 ≤ K') (_hBH : 0 ≤ B_H) {H : ℝ → ℝ}
    (hH_meas : AEStronglyMeasurable H (volume.restrict (Ioo c T)))
    (hH_bd : ∀ t ∈ Icc c T, 0 ≤ H t ∧ H t ≤ B_H)
    (hH_ineq : ∀ t ∈ Icc c T, H t ≤ C_H + K' * ∫ r in Ioo c t, H r) :
    ∀ t ∈ Icc c T, H t ≤ C_H * Real.exp (K' * (T - c)) := by
  have hint_H : IntegrableOn H (Ioo c T) volume :=
    (integrableOn_const (C := B_H) (by simp)).mono' hH_meas
      ((ae_restrict_mem measurableSet_Ioo).mono fun r hr ↦ by
        rw [Real.norm_of_nonneg (hH_bd r (Ioo_subset_Icc_self hr)).1]
        exact (hH_bd r (Ioo_subset_Icc_self hr)).2)
  have hstep : ∀ n : ℕ, ∀ t ∈ Icc c T,
      H t ≤ C_H * (∑ k ∈ Finset.range n, (K' * (t - c)) ^ k / (Nat.factorial k : ℝ)) +
        B_H * (K' * (t - c)) ^ n / (Nat.factorial n : ℝ) := by
    intro n
    induction n with
    | zero =>
        intro t ht
        simpa using (hH_bd t ht).2
    | succ n ih =>
        intro t ht
        have hIoo_sub : Ioo c t ⊆ Ioo c T := Ioo_subset_Ioo le_rfl ht.2
        have hint_sub : IntegrableOn H (Ioo c t) volume := hint_H.mono_set hIoo_sub
        let R_fun : ℝ → ℝ := fun r ↦
          C_H * (∑ k ∈ Finset.range n, (K' * (r - c)) ^ k / (Nat.factorial k : ℝ)) +
            B_H * (K' * (r - c)) ^ n / (Nat.factorial n : ℝ)
        have hterm_int : ∀ k : ℕ, IntegrableOn
            (fun r : ℝ ↦ (K' * (r - c)) ^ k / (Nat.factorial k : ℝ)) (Ioo c t) volume :=
          fun k ↦ (((continuous_const.mul (continuous_id.sub continuous_const)).pow k).div_const
            _).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
        have h1 : IntegrableOn (fun r : ℝ ↦ C_H * ∑ k ∈ Finset.range n,
            (K' * (r - c)) ^ k / (Nat.factorial k : ℝ)) (Ioo c t) volume :=
          (integrable_finsetSum (Finset.range n) fun k _ ↦ hterm_int k).const_mul C_H
        have h2 : IntegrableOn (fun r : ℝ ↦ B_H * (K' * (r - c)) ^ n / (Nat.factorial n : ℝ))
            (Ioo c t) volume :=
          ((continuous_const.mul ((continuous_const.mul
            (continuous_id.sub continuous_const)).pow n)).div_const
            _).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
        have hR_int : IntegrableOn R_fun (Ioo c t) volume := h1.add h2
        have hle_int : ∫ r in Ioo c t, H r ≤ ∫ r in Ioo c t, R_fun r :=
          setIntegral_mono_on hint_sub hR_int measurableSet_Ioo
            fun r hr ↦ ih r ⟨hr.1.le, hr.2.le.trans ht.2⟩
        have hsum_int : ∫ r in Ioo c t, ∑ k ∈ Finset.range n,
              (K' * (r - c)) ^ k / (Nat.factorial k : ℝ) =
            ∑ k ∈ Finset.range n,
              (K' ^ k / (Nat.factorial k : ℝ)) * ((t - c) ^ (k + 1) / ((k : ℝ) + 1)) := by
          rw [integral_finsetSum (Finset.range n) fun k _ ↦ hterm_int k]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          calc ∫ r in Ioo c t, (K' * (r - c)) ^ k / (Nat.factorial k : ℝ)
              = ∫ r in Ioo c t, (K' ^ k / (Nat.factorial k : ℝ)) * (r - c) ^ k :=
                integral_congr_ae (Eventually.of_forall fun r ↦ by dsimp only; rw [mul_pow]; ring)
            _ = (K' ^ k / (Nat.factorial k : ℝ)) * ((t - c) ^ (k + 1) / ((k : ℝ) + 1)) := by
                rw [integral_const_mul, integral_Ioo_sub_pow ht.1 k]
        have hn_int : ∫ r in Ioo c t, B_H * (K' * (r - c)) ^ n / (Nat.factorial n : ℝ) =
            B_H * (K' ^ n / (Nat.factorial n : ℝ)) * ((t - c) ^ (n + 1) / ((n : ℝ) + 1)) := by
          calc ∫ r in Ioo c t, B_H * (K' * (r - c)) ^ n / (Nat.factorial n : ℝ)
              = ∫ r in Ioo c t, (B_H * (K' ^ n / (Nat.factorial n : ℝ))) * (r - c) ^ n :=
                integral_congr_ae (Eventually.of_forall fun r ↦ by dsimp only; rw [mul_pow]; ring)
            _ = B_H * (K' ^ n / (Nat.factorial n : ℝ)) *
                  ((t - c) ^ (n + 1) / ((n : ℝ) + 1)) := by
                rw [integral_const_mul, integral_Ioo_sub_pow ht.1 n]
        have hR_calc : ∫ r in Ioo c t, R_fun r =
            C_H * (∑ k ∈ Finset.range n,
              (K' ^ k / (Nat.factorial k : ℝ)) * ((t - c) ^ (k + 1) / ((k : ℝ) + 1))) +
              B_H * (K' ^ n / (Nat.factorial n : ℝ)) * ((t - c) ^ (n + 1) / ((n : ℝ) + 1)) := by
          have heq1 : ∫ r in Ioo c t, C_H * ∑ k ∈ Finset.range n,
                (K' * (r - c)) ^ k / (Nat.factorial k : ℝ) =
              C_H * ∑ k ∈ Finset.range n,
                (K' ^ k / (Nat.factorial k : ℝ)) * ((t - c) ^ (k + 1) / ((k : ℝ) + 1)) := by
            rw [integral_const_mul, hsum_int]
          have hadd_i := integral_add h1 h2
          simpa only [R_fun, Pi.add_apply] using hadd_i.trans (by rw [heq1, hn_int])
        have hK_mul : C_H + K' * ∫ r in Ioo c t, R_fun r =
            C_H * (∑ k ∈ Finset.range (n + 1), (K' * (t - c)) ^ k / (Nat.factorial k : ℝ)) +
              B_H * (K' * (t - c)) ^ (n + 1) / (Nat.factorial (n + 1) : ℝ) := by
          rw [hR_calc]
          have hterms : K' * ∑ k ∈ Finset.range n,
              (K' ^ k / (Nat.factorial k : ℝ)) * ((t - c) ^ (k + 1) / ((k : ℝ) + 1)) =
              ∑ k ∈ Finset.range n,
                (K' * (t - c)) ^ (k + 1) / (Nat.factorial (k + 1) : ℝ) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, mul_pow,
              pow_succ K' k]
            have hkpos : (k : ℝ) + 1 ≠ 0 := by positivity
            have hfpos : (Nat.factorial k : ℝ) ≠ 0 :=
              Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
            field_simp
          have hS : C_H + C_H * (K' * ∑ k ∈ Finset.range n,
              (K' ^ k / (Nat.factorial k : ℝ)) * ((t - c) ^ (k + 1) / ((k : ℝ) + 1))) =
              C_H * (∑ k ∈ Finset.range (n + 1),
                (K' * (t - c)) ^ k / (Nat.factorial k : ℝ)) := by
            rw [hterms, Finset.sum_range_succ']
            simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]
            ring
          have hB : K' * (B_H * (K' ^ n / (Nat.factorial n : ℝ)) *
                ((t - c) ^ (n + 1) / ((n : ℝ) + 1))) =
              B_H * (K' * (t - c)) ^ (n + 1) / (Nat.factorial (n + 1) : ℝ) := by
            rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, mul_pow,
              pow_succ K' n]
            have hnpos : (n : ℝ) + 1 ≠ 0 := by positivity
            have hfpos : (Nat.factorial n : ℝ) ≠ 0 :=
              Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
            field_simp
          nlinarith [hS, hB]
        exact (hH_ineq t ht).trans (by
          rw [← hK_mul]
          gcongr)
  intro t ht
  have hsum_le : ∀ n : ℕ,
      ∑ k ∈ Finset.range n, (K' * (t - c)) ^ k / (Nat.factorial k : ℝ) ≤
        Real.exp (K' * (T - c)) := fun n ↦ by
    have hnn : 0 ≤ K' * (t - c) := mul_nonneg hK' (sub_nonneg.mpr ht.1)
    exact (Real.sum_le_exp_of_nonneg hnn n).trans (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (sub_le_sub_right ht.2 c) hK'))
  have htail_lim : Tendsto (fun n : ℕ ↦ B_H * (K' * (t - c)) ^ n / (Nat.factorial n : ℝ))
      atTop (nhds 0) := by
    have hlim0 := (Real.summable_pow_div_factorial (K' * (t - c))).tendsto_atTop_zero
    simpa [mul_div_assoc, mul_zero] using (tendsto_const_nhds (x := B_H)).mul hlim0
  have hlim_rhs : Tendsto
      (fun n : ℕ ↦ C_H * Real.exp (K' * (T - c)) +
        B_H * (K' * (t - c)) ^ n / (Nat.factorial n : ℝ))
      atTop (nhds (C_H * Real.exp (K' * (T - c)))) := by
    simpa only [add_zero] using tendsto_const_nhds.add htail_lim
  refine le_of_tendsto_of_tendsto' tendsto_const_nhds hlim_rhs fun n ↦ ?_
  have h1 := hstep n t ht
  have h2 : C_H * (∑ k ∈ Finset.range n, (K' * (t - c)) ^ k / (Nat.factorial k : ℝ)) ≤
      C_H * Real.exp (K' * (T - c)) := mul_le_mul_of_nonneg_left (hsum_le n) hCH
  linarith

/-- Uniform weakly singular Volterra–Gronwall inequality on `(c, T]`:
the resulting constants `G₀, G₁` depend only on `(c, T, A₀, A₁, K)` and hold simultaneously
for every uniformly bounded function `g` satisfying the integral inequality. -/
theorem weaklySingular_volterra_gronwall_uniform {c T A₀ A₁ K : ℝ} (hcT : c < T)
    (hA₀ : 0 ≤ A₀) (hA₁ : 0 ≤ A₁) (hK : 0 ≤ K) :
    ∃ G₀ G₁ : ℝ, 0 ≤ G₀ ∧ 0 ≤ G₁ ∧
      ∀ {B : ℝ} (_hB : 0 ≤ B) {g : ℝ → ℝ},
        AEStronglyMeasurable g (volume.restrict (Ioo c T)) →
        (∀ t ∈ Ioc c T, 0 ≤ g t ∧ g t ≤ B) →
        (∀ t ∈ Ioc c T,
          g t ≤ A₀ * (t - c) ^ (-1 / 2 : ℝ) + A₁ +
            K * ∫ s in Ioo c t, (t - s) ^ (-1 / 2 : ℝ) * g s) →
        ∀ t ∈ Ioc c T, g t ≤ G₀ * (t - c) ^ (-1 / 2 : ℝ) + G₁ := by
  let C₀ : ℝ := A₀
  let C₁ : ℝ := A₁ + 4 * K * A₀ + 2 * K * A₁ * (T - c) ^ (1 / 2 : ℝ)
  let K' : ℝ := 4 * K ^ 2
  let C_H : ℝ := 2 * C₀ * (T - c) ^ (1 / 2 : ℝ) + C₁ * (T - c)
  let G₁ : ℝ := C₁ + K' * (C_H * Real.exp (K' * (T - c)))
  have hC₀ : 0 ≤ C₀ := hA₀
  have hC₁ : 0 ≤ C₁ := by positivity
  have hK' : 0 ≤ K' := by positivity
  have hCH : 0 ≤ C_H := by positivity
  have hG₁ : 0 ≤ G₁ := by positivity
  refine ⟨C₀, G₁, hC₀, hG₁, fun {B} hB {g} hg_meas hg_bd hg_ineq ↦ ?_⟩
  have hg_int : IntegrableOn g (Ioo c T) volume :=
    (integrableOn_const (C := B) (by simp)).mono' hg_meas
      ((ae_restrict_mem measurableSet_Ioo).mono fun r hr ↦ by
        rw [Real.norm_of_nonneg (hg_bd r (Ioo_subset_Ioc_self hr)).1]
        exact (hg_bd r (Ioo_subset_Ioc_self hr)).2)
  have hg_kern_int : ∀ t ∈ Ioc c T,
      IntegrableOn (fun s ↦ (t - s) ^ (-1 / 2 : ℝ) * g s) (Ioo c t) volume := fun t ht ↦ by
    refine ((integrableOn_Ioo_sub_rpow_neg_half ht.1).mul_const B).mono' ?_ ?_
    · exact (((measurable_const.sub measurable_id).pow_const _).aestronglyMeasurable.restrict.mul
        (hg_meas.mono_measure (Measure.restrict_mono (Ioo_subset_Ioo le_rfl ht.2) le_rfl)))
    · refine (ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦ ?_
      have hgs := hg_bd s ⟨hs.1, hs.2.le.trans ht.2⟩
      rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (by linarith [hs.2]) _) hgs.1)]
      exact mul_le_mul_of_nonneg_left hgs.2 (Real.rpow_nonneg (by linarith [hs.2]) _)
  have hiter_Ioc : ∀ t ∈ Ioc c T,
      g t ≤ C₀ * (t - c) ^ (-1 / 2 : ℝ) + C₁ + K' * ∫ r in Ioo c t, g r := fun t ht ↦ by
    have h1 : ∀ s ∈ Ioo c t,
        (t - s) ^ (-1 / 2 : ℝ) * g s ≤
          A₀ * ((t - s) ^ (-1 / 2 : ℝ) * (s - c) ^ (-1 / 2 : ℝ)) +
            A₁ * (t - s) ^ (-1 / 2 : ℝ) +
            K * ∫ r in Ioo c t,
              (if r < s then (t - s) ^ (-1 / 2 : ℝ) * (s - r) ^ (-1 / 2 : ℝ) * g r else 0) := by
      intro s hs
      have hts_nn : 0 ≤ (t - s) ^ (-1 / 2 : ℝ) := Real.rpow_nonneg (by linarith [hs.2]) _
      have hs_Ioc : s ∈ Ioc c T := ⟨hs.1, hs.2.le.trans ht.2⟩
      have hgs := hg_ineq s hs_Ioc
      have hind_eq : ∫ r in Ioo c t,
            (if r < s then (t - s) ^ (-1 / 2 : ℝ) * (s - r) ^ (-1 / 2 : ℝ) * g r else 0) =
          (t - s) ^ (-1 / 2 : ℝ) * ∫ r in Ioo c s, (s - r) ^ (-1 / 2 : ℝ) * g r := by
        rw [← integral_const_mul]
        have hcongr : ∫ r in Ioo c t,
              (if r < s then (t - s) ^ (-1 / 2 : ℝ) * (s - r) ^ (-1 / 2 : ℝ) * g r else 0) =
            ∫ r in Ioo c t,
              (Ioo c s).indicator
                (fun r ↦ (t - s) ^ (-1 / 2 : ℝ) * ((s - r) ^ (-1 / 2 : ℝ) * g r)) r := by
          refine setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
          by_cases hrs : r < s
          · have hmem : r ∈ Ioo c s := ⟨hr.1, hrs⟩
            simp [hrs, indicator_of_mem hmem, mul_assoc]
          · simp [hrs]
        rw [hcongr, setIntegral_indicator measurableSet_Ioo,
          inter_eq_self_of_subset_right (Ioo_subset_Ioo le_rfl hs.2.le)]
      rw [hind_eq]
      calc (t - s) ^ (-1 / 2 : ℝ) * g s
          ≤ (t - s) ^ (-1 / 2 : ℝ) *
              (A₀ * (s - c) ^ (-1 / 2 : ℝ) + A₁ +
                K * ∫ r in Ioo c s, (s - r) ^ (-1 / 2 : ℝ) * g r) :=
            mul_le_mul_of_nonneg_left hgs hts_nn
        _ = _ := by ring
    let μt : Measure ℝ := volume.restrict (Ioo c t)
    let F : ℝ × ℝ → ℝ := fun p ↦
      if p.2 < p.1 then (t - p.1) ^ (-1 / 2 : ℝ) * (p.1 - p.2) ^ (-1 / 2 : ℝ) * g p.2 else 0
    have hF_meas : AEStronglyMeasurable F (μt.prod μt) := by
      have hmeas_lt : MeasurableSet {p : ℝ × ℝ | p.2 < p.1} :=
        isOpen_lt continuous_snd continuous_fst |>.measurableSet
      have hm1 : AEStronglyMeasurable
          (fun p : ℝ × ℝ ↦ (t - p.1) ^ (-1 / 2 : ℝ) * (p.1 - p.2) ^ (-1 / 2 : ℝ))
          (μt.prod μt) :=
        (((measurable_const.sub measurable_fst).pow_const _).mul
          ((measurable_fst.sub measurable_snd).pow_const _)).aestronglyMeasurable
      have hm2 : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ g p.2) (μt.prod μt) :=
        (hg_meas.mono_measure (Measure.restrict_mono (Ioo_subset_Ioo le_rfl ht.2)
          le_rfl)).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
      exact (hm1.mul hm2).indicator hmeas_lt |>.congr (Eventually.of_forall fun p ↦ by
        simp [F, indicator])
    have hF_prod : Integrable F (μt.prod μt) := by
      refine (integrable_prod_iff' hF_meas).mpr ⟨?_, ?_⟩
      · refine (ae_restrict_mem measurableSet_Ioo).mono fun r hr ↦ ?_
        have hker : Integrable (fun s ↦ (t - s) ^ (-1 / 2 : ℝ) * (s - r) ^ (-1 / 2 : ℝ))
            (volume.restrict (Ioo r t)) := integrableOn_Ioo_sub_rpow_neg_half_mul_sub hr.2
        have hker_r : Integrable (fun s ↦
            if r < s then (t - s) ^ (-1 / 2 : ℝ) * (s - r) ^ (-1 / 2 : ℝ) * g r else 0)
            μt := by
          have hind_eq : (fun s ↦
              if r < s then (t - s) ^ (-1 / 2 : ℝ) * (s - r) ^ (-1 / 2 : ℝ) * g r else 0) =
              (Ioi r).indicator
                (fun s ↦ (t - s) ^ (-1 / 2 : ℝ) * (s - r) ^ (-1 / 2 : ℝ) * g r) := by
            ext s; by_cases hrs : r < s <;> simp [hrs]
          rw [hind_eq]
          refine (integrable_indicator_iff measurableSet_Ioi).mpr ?_
          rw [IntegrableOn, Measure.restrict_restrict measurableSet_Ioi,
            show Ioi r ∩ Ioo c t = Ioo r t from Set.ext fun s ↦
              ⟨fun ⟨h1, _, h2⟩ ↦ ⟨h1, h2⟩,
                fun ⟨h1, h2⟩ ↦ ⟨h1, hr.1.trans h1, h2⟩⟩]
          exact hker.mul_const (g r)
        exact hker_r
      · have hnorm_le : ∀ᵐ r ∂μt, ∫ s, ‖F (s, r)‖ ∂μt ≤ 4 * B := by
          refine (ae_restrict_mem measurableSet_Ioo).mono fun r hr ↦ ?_
          have hgr := hg_bd r ⟨hr.1, hr.2.le.trans ht.2⟩
          have h1 : ∀ s ∈ Ioo c t, ‖F (s, r)‖ = F (s, r) := fun s hs ↦ by
            dsimp only [F]
            by_cases hrs : r < s
            · simp only [hrs, ↓reduceIte]
              exact Real.norm_of_nonneg (mul_nonneg (mul_nonneg
                (Real.rpow_nonneg (by linarith [hs.2]) _)
                (Real.rpow_nonneg (by linarith) _)) hgr.1)
            · simp [hrs]
          calc ∫ s, ‖F (s, r)‖ ∂μt
              = ∫ s in Ioo c t, F (s, r) := setIntegral_congr_fun measurableSet_Ioo h1
            _ = ∫ s in Ioo r t, (t - s) ^ (-1 / 2 : ℝ) * (s - r) ^ (-1 / 2 : ℝ) * g r := by
                have hind_eq : ∫ s in Ioo c t, F (s, r) =
                    ∫ s in Ioo c t, (Ioi r).indicator
                      (fun s ↦ (t - s) ^ (-1 / 2 : ℝ) * (s - r) ^ (-1 / 2 : ℝ) * g r) s :=
                  setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ by
                    dsimp only [F]; by_cases hrs : r < s <;> simp [hrs]
                rw [hind_eq, setIntegral_indicator measurableSet_Ioi,
                  show Ioo c t ∩ Ioi r = Ioo r t from Set.ext fun s ↦
                    ⟨fun ⟨⟨_, h2⟩, h1⟩ ↦ ⟨h1, h2⟩,
                      fun ⟨h1, h2⟩ ↦ ⟨⟨hr.1.trans h1, h2⟩, h1⟩⟩]
            _ = (∫ s in Ioo r t, (t - s) ^ (-1 / 2 : ℝ) * (s - r) ^ (-1 / 2 : ℝ)) * g r :=
                integral_mul_const _ _
            _ ≤ 4 * B := mul_le_mul (integral_Ioo_sub_rpow_neg_half_mul_sub_le hr.2) hgr.2
                hgr.1 (by norm_num)
        refine (integrableOn_const (C := 4 * B) (by simp)).mono' ?_ ?_
        · exact AEStronglyMeasurable.integral_prod_right' hF_meas.norm.prod_swap
        · exact hnorm_le.mono fun r hr ↦ by
            rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
            exact hr
    have hF_swap : ∫ s in Ioo c t, ∫ r in Ioo c t, F (s, r) =
        ∫ r in Ioo c t, ∫ s in Ioo c t, F (s, r) := integral_integral_swap hF_prod
    have hF_rhs : ∫ r in Ioo c t, ∫ s in Ioo c t, F (s, r) ≤ 4 * ∫ r in Ioo c t, g r := by
      have hint_right : Integrable (fun r ↦ ∫ s in Ioo c t, F (s, r)) μt :=
        hF_prod.integral_prod_right
      have hint_4g : Integrable (fun r ↦ 4 * g r) μt :=
        (hg_int.mono_set (Ioo_subset_Ioo le_rfl ht.2)).const_mul 4
      rw [← integral_const_mul]
      refine integral_mono_ae hint_right hint_4g
        ((ae_restrict_mem measurableSet_Ioo).mono fun r hr ↦ ?_)
      have hgr := hg_bd r ⟨hr.1, hr.2.le.trans ht.2⟩
      have hind_eq : ∫ s in Ioo c t, F (s, r) =
          ∫ s in Ioo r t, (t - s) ^ (-1 / 2 : ℝ) * (s - r) ^ (-1 / 2 : ℝ) * g r := by
        have h1 : ∫ s in Ioo c t, F (s, r) =
            ∫ s in Ioo c t, (Ioi r).indicator
              (fun s ↦ (t - s) ^ (-1 / 2 : ℝ) * (s - r) ^ (-1 / 2 : ℝ) * g r) s :=
          setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ by
            dsimp only [F]; by_cases hrs : r < s <;> simp [hrs]
        rw [h1, setIntegral_indicator measurableSet_Ioi,
          show Ioo c t ∩ Ioi r = Ioo r t from Set.ext fun s ↦
            ⟨fun ⟨⟨_, h2⟩, h1⟩ ↦ ⟨h1, h2⟩,
              fun ⟨h1, h2⟩ ↦ ⟨⟨hr.1.trans h1, h2⟩, h1⟩⟩]
      dsimp only
      rw [hind_eq, integral_mul_const]
      exact mul_le_mul_of_nonneg_right (integral_Ioo_sub_rpow_neg_half_mul_sub_le hr.2) hgr.1
    have hker_int1 : Integrable
        (fun s ↦ A₀ * ((t - s) ^ (-1 / 2 : ℝ) * (s - c) ^ (-1 / 2 : ℝ))) μt :=
      (integrableOn_Ioo_sub_rpow_neg_half_mul_sub ht.1).const_mul A₀
    have hker_int2 : Integrable (fun s ↦ A₁ * (t - s) ^ (-1 / 2 : ℝ)) μt :=
      (integrableOn_Ioo_sub_rpow_neg_half ht.1).const_mul A₁
    have hker_int3 : Integrable (fun s ↦ K * ∫ r in Ioo c t, F (s, r)) μt :=
      hF_prod.integral_prod_left.const_mul K
    have hint_outer : ∫ s in Ioo c t, (t - s) ^ (-1 / 2 : ℝ) * g s ≤
        (∫ s in Ioo c t, A₀ * ((t - s) ^ (-1 / 2 : ℝ) * (s - c) ^ (-1 / 2 : ℝ))) +
          (∫ s in Ioo c t, A₁ * (t - s) ^ (-1 / 2 : ℝ)) +
          (∫ s in Ioo c t, K * ∫ r in Ioo c t, F (s, r)) := by
      have hmo := setIntegral_mono_on (hg_kern_int t ht) ((hker_int1.add hker_int2).add hker_int3)
        measurableSet_Ioo h1
      have heq_int : ∫ s in Ioo c t,
          (((fun s ↦ A₀ * ((t - s) ^ (-1 / 2 : ℝ) * (s - c) ^ (-1 / 2 : ℝ))) +
            (fun s ↦ A₁ * (t - s) ^ (-1 / 2 : ℝ))) +
            (fun s ↦ K * ∫ r in Ioo c t, F (s, r))) s =
          (∫ s in Ioo c t, A₀ * ((t - s) ^ (-1 / 2 : ℝ) * (s - c) ^ (-1 / 2 : ℝ))) +
            (∫ s in Ioo c t, A₁ * (t - s) ^ (-1 / 2 : ℝ)) +
            (∫ s in Ioo c t, K * ∫ r in Ioo c t, F (s, r)) := by
        have ha1 := integral_add (hker_int1.add hker_int2) hker_int3
        have ha2 := integral_add hker_int1 hker_int2
        simpa only [Pi.add_apply] using
          ha1.trans (congr_arg (· + ∫ s in Ioo c t, K * ∫ r in Ioo c t, F (s, r)) ha2)
      exact hmo.trans_eq heq_int
    rw [integral_const_mul, integral_const_mul, integral_const_mul, hF_swap,
      integral_Ioo_sub_rpow_neg_half ht.1] at hint_outer
    have hb1 : A₀ * ∫ s in Ioo c t, (t - s) ^ (-1 / 2 : ℝ) * (s - c) ^ (-1 / 2 : ℝ) ≤
        4 * A₀ := by
      have := mul_le_mul_of_nonneg_left (integral_Ioo_sub_rpow_neg_half_mul_sub_le ht.1) hA₀
      linarith
    have hb2 : A₁ * (2 * (t - c) ^ (1 / 2 : ℝ)) ≤ 2 * A₁ * (T - c) ^ (1 / 2 : ℝ) := by
      have hrt := Real.rpow_le_rpow (sub_pos.mpr ht.1).le (sub_le_sub_right ht.2 c)
        (by norm_num : (0 : ℝ) ≤ 1 / 2)
      nlinarith
    have hb3 : K * ∫ r in Ioo c t, ∫ s in Ioo c t, F (s, r) ≤
        4 * K * ∫ r in Ioo c t, g r := by
      have := mul_le_mul_of_nonneg_left hF_rhs hK
      linarith
    have hK_step :=
      mul_le_mul_of_nonneg_left (hint_outer.trans (add_le_add (add_le_add hb1 hb2) hb3)) hK
    have hmain := (hg_ineq t ht).trans (add_le_add_right hK_step _)
    calc g t ≤ A₀ * (t - c) ^ (-1 / 2 : ℝ) + A₁ +
          K * (4 * A₀ + 2 * A₁ * (T - c) ^ (1 / 2 : ℝ) + 4 * K * ∫ r in Ioo c t, g r) :=
          hmain
      _ = C₀ * (t - c) ^ (-1 / 2 : ℝ) + C₁ + K' * ∫ r in Ioo c t, g r := by
          dsimp only [C₀, C₁, K']; ring
  let H : ℝ → ℝ := fun t ↦ ∫ r in Ioo c t, g r
  have hH_bd : ∀ t ∈ Icc c T, 0 ≤ H t ∧ H t ≤ B * (T - c) := fun t ht ↦ by
    constructor
    · refine setIntegral_nonneg measurableSet_Ioo fun r hr ↦
        (hg_bd r ⟨hr.1, hr.2.le.trans ht.2⟩).1
    · calc H t ≤ ∫ _ in Ioo c t, B :=
            setIntegral_mono_on (hg_int.mono_set (Ioo_subset_Ioo le_rfl ht.2))
              (integrableOn_const (by simp)) measurableSet_Ioo fun r hr ↦
              (hg_bd r ⟨hr.1, hr.2.le.trans ht.2⟩).2
        _ = (t - c) * B := by
            rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le ht.1]
        _ ≤ B * (T - c) := by
            rw [mul_comm]; exact mul_le_mul_of_nonneg_left (sub_le_sub_right ht.2 c) hB
  have hH_mono : MonotoneOn H (Icc c T) := fun t₁ ht₁ t₂ ht₂ h12 ↦
    setIntegral_mono_set (hg_int.mono_set (Ioo_subset_Ioo le_rfl ht₂.2))
      ((ae_restrict_mem measurableSet_Ioo).mono fun r hr ↦
        (hg_bd r ⟨hr.1, hr.2.le.trans ht₂.2⟩).1)
      (Eventually.of_forall (Ioo_subset_Ioo le_rfl h12))
  have hH_cont : ContinuousOn H (Icc c T) := by
    have hg_icc : IntegrableOn g (uIcc c T) volume := by
      rw [uIcc_of_le hcT.le]
      exact hg_int.congr_set_ae Ioo_ae_eq_Icc.symm
    have hprim := intervalIntegral.continuousOn_primitive_interval hg_icc
    rw [uIcc_of_le hcT.le] at hprim
    refine hprim.congr fun t ht ↦ ?_
    dsimp only [H]
    rw [intervalIntegral.integral_of_le ht.1, Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  have hH_meas : AEStronglyMeasurable H (volume.restrict (Ioo c T)) :=
    (hH_cont.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo
  have hH_ineq : ∀ t ∈ Icc c T, H t ≤ C_H + K' * ∫ r in Ioo c t, H r := fun t ht ↦ by
    by_cases hct : c < t
    · have hint_sub := hg_int.mono_set (Ioo_subset_Ioo le_rfl ht.2)
      have h1 : IntegrableOn (fun s ↦ C₀ * (s - c) ^ (-1 / 2 : ℝ)) (Ioo c t) volume :=
        (integrableOn_Ioo_rpow_neg_half_sub hct).const_mul C₀
      have h2 : IntegrableOn (fun _ : ℝ ↦ C₁) (Ioo c t) volume := integrableOn_const (by simp)
      have h3 : IntegrableOn (fun s ↦ K' * H s) (Ioo c t) volume :=
        ((integrableOn_const (C := B * (T - c)) (by simp)).mono'
          (hH_meas.mono_measure (Measure.restrict_mono (Ioo_subset_Ioo le_rfl ht.2) le_rfl))
          ((ae_restrict_mem measurableSet_Ioo).mono fun r hr ↦ by
            have hrb := hH_bd r ⟨hr.1.le, hr.2.le.trans ht.2⟩
            rw [Real.norm_of_nonneg hrb.1]; exact hrb.2)).const_mul K'
      have hmono : ∫ s in Ioo c t, g s ≤
          (∫ s in Ioo c t, C₀ * (s - c) ^ (-1 / 2 : ℝ)) + (∫ _ in Ioo c t, C₁) +
            ∫ s in Ioo c t, K' * H s := by
        have hm := setIntegral_mono_on hint_sub ((h1.add h2).add h3) measurableSet_Ioo fun s hs ↦
          hiter_Ioc s ⟨hs.1, hs.2.le.trans ht.2⟩
        have heq_int : ∫ s in Ioo c t,
            (((fun s ↦ C₀ * (s - c) ^ (-1 / 2 : ℝ)) + (fun _ : ℝ ↦ C₁)) +
              (fun s ↦ K' * H s)) s =
            (∫ s in Ioo c t, C₀ * (s - c) ^ (-1 / 2 : ℝ)) + (∫ _ in Ioo c t, C₁) +
              ∫ s in Ioo c t, K' * H s := by
          have ha1 := integral_add (h1.add h2) h3
          have ha2 := integral_add h1 h2
          simpa only [Pi.add_apply] using
            ha1.trans (congr_arg (· + ∫ s in Ioo c t, K' * H s) ha2)
        exact hm.trans_eq heq_int
      rw [integral_const_mul, integral_Ioo_rpow_neg_half_sub hct, setIntegral_const, smul_eq_mul,
        Real.volume_real_Ioo_of_le ht.1, integral_const_mul] at hmono
      have hpow_le : (t - c) ^ (1 / 2 : ℝ) ≤ (T - c) ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow (sub_nonneg.mpr ht.1) (sub_le_sub_right ht.2 c) (by norm_num)
      have hlin_le : t - c ≤ T - c := sub_le_sub_right ht.2 c
      calc H t ≤ C₀ * (2 * (t - c) ^ (1 / 2 : ℝ)) + (t - c) * C₁ +
            K' * ∫ s in Ioo c t, H s := hmono
        _ ≤ C₀ * (2 * (T - c) ^ (1 / 2 : ℝ)) + (T - c) * C₁ +
            K' * ∫ s in Ioo c t, H s := by gcongr
        _ = C_H + K' * ∫ r in Ioo c t, H r := by dsimp only [C_H]; ring
    · have htc : t = c := le_antisymm (not_lt.mp hct) ht.1
      subst htc
      simp only [H, Ioo_self, Measure.restrict_empty, integral_zero_measure]
      positivity
  have hH_final := picard_gronwall_Icc hcT hCH hK' (mul_nonneg hB (sub_nonneg.mpr hcT.le))
    hH_meas hH_bd hH_ineq
  intro t ht
  have ht_Icc : t ∈ Icc c T := ⟨ht.1.le, ht.2⟩
  calc g t ≤ C₀ * (t - c) ^ (-1 / 2 : ℝ) + C₁ + K' * H t := hiter_Ioc t ht
    _ ≤ C₀ * (t - c) ^ (-1 / 2 : ℝ) + C₁ + K' * (C_H * Real.exp (K' * (T - c))) := by
        gcongr; exact hH_final t ht_Icc
    _ = C₀ * (t - c) ^ (-1 / 2 : ℝ) + G₁ := by dsimp only [G₁]; ring

/-- Quantitative weakly singular Volterra–Gronwall inequality on `(c, T]`:
the resulting bound constant depends only on `(A₀, A₁, K, T - c)` and is independent of any
a priori uniform bound `B` on `g`. -/
theorem weaklySingular_volterra_gronwall {c T A₀ A₁ K B : ℝ} (hcT : c < T)
    (hA₀ : 0 ≤ A₀) (hA₁ : 0 ≤ A₁) (hK : 0 ≤ K) (hB : 0 ≤ B)
    {g : ℝ → ℝ} (hg_meas : AEStronglyMeasurable g (volume.restrict (Ioo c T)))
    (hg_bd : ∀ t ∈ Ioc c T, 0 ≤ g t ∧ g t ≤ B)
    (hg_ineq : ∀ t ∈ Ioc c T,
      g t ≤ A₀ * (t - c) ^ (-1 / 2 : ℝ) + A₁ +
        K * ∫ s in Ioo c t, (t - s) ^ (-1 / 2 : ℝ) * g s) :
    ∃ G₀ G₁ : ℝ, 0 ≤ G₀ ∧ 0 ≤ G₁ ∧
      ∀ t ∈ Ioc c T, g t ≤ G₀ * (t - c) ^ (-1 / 2 : ℝ) + G₁ := by
  obtain ⟨G₀, G₁, hG₀, hG₁, h⟩ :=
    weaklySingular_volterra_gronwall_uniform hcT hA₀ hA₁ hK
  exact ⟨G₀, G₁, hG₀, hG₁, h hB hg_meas hg_bd hg_ineq⟩

end IncompressibleNavierStokes

end
