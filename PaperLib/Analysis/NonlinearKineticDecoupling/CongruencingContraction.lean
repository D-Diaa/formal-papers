module

public import PaperLib.Analysis.NonlinearKineticDecoupling.CongruencingLifting

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.Floor

/-!
# Weighted `du / u^2` Contraction for Nested Efficient Congruencing

This module establishes the weighted `du / u^2` contraction engine
(`padicBilinearConst_contraction_step`): integrating the bilinear Hölder + congruence-lifting
recurrences over `u ∈ [A, B]` yields a strict exponent gain
`B_m(p, k, N; 1, 1) ≤ C * p^((α₀ - 1 / (2 R)) * N)` for some `1 ≤ m < k`.

## Main declarations

- `MeasureTheory.padicBilinearConst_contraction_step`: weighted `du / u^2` contraction step
  producing an index `1 ≤ m < k` with a strict exponent saving for `B_m(p, k, N; 1, 1)`.
-/

public section

namespace MeasureTheory

/-! ### Section 1: `du / u^2` Integral & Weight Identities -/

private lemma integral_one_div_sq {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫ u in a..b, (1 : ℝ) / u ^ 2 = 1 / a - 1 / b := by
  have hne : ∀ u ∈ Set.uIcc a b, u ≠ 0 := by
    intro u hu; rw [Set.uIcc_of_le hab] at hu; exact (lt_of_lt_of_le ha hu.1).ne'
  have hderiv : ∀ u ∈ Set.uIcc a b,
      HasDerivAt (fun x : ℝ ↦ (-1 : ℝ) * x⁻¹) ((1 : ℝ) / u ^ 2) u := by
    intro u hu
    have h := (hasDerivAt_inv (hne u hu)).const_mul (-1 : ℝ)
    rwa [mul_neg, neg_mul, one_mul, neg_neg, ← one_div] at h
  have hint : IntervalIntegrable (fun u : ℝ ↦ (1 : ℝ) / u ^ 2) volume a b :=
    ContinuousOn.intervalIntegrable
      (continuousOn_const.div (continuousOn_id.pow 2) fun u hu ↦ pow_ne_zero 2 (hne u hu))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [one_div]; ring

private lemma integral_comp_mul_div_sq (g : ℝ → ℝ) {c a b : ℝ} (hc : 0 < c) :
    ∫ u in a..b, g (c * u) / u ^ 2 = c * ∫ v in (c * a)..(c * b), g v / v ^ 2 := by
  have hrew : (fun u : ℝ ↦ g (c * u) / u ^ 2) =
      fun u : ℝ ↦ c ^ 2 * (g (c * u) / (c * u) ^ 2) := by
    ext u; by_cases hu : u = 0
    · subst hu; simp
    · field_simp [hc.ne']
  rw [hrew, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_left (f := fun v ↦ g v / v ^ 2) hc.ne', smul_eq_mul]
  field_simp [hc.ne']

private lemma intervalIntegrable_floor_pair_div_sq (F : ℕ × ℕ → ℝ) (c₁ c₂ : ℝ)
    (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable
      (fun u : ℝ ↦ F (⌊c₁ * u⌋₊, ⌊c₂ * u⌋₊) / u ^ 2) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  have hmeas : Measurable (fun u : ℝ ↦ F (⌊c₁ * u⌋₊, ⌊c₂ * u⌋₊) / u ^ 2) :=
    ((measurable_of_countable F).comp
      ((Nat.measurable_floor.comp (measurable_const.mul measurable_id)).prodMk
        (Nat.measurable_floor.comp (measurable_const.mul measurable_id)))).div
      (measurable_id.pow_const 2)
  let S : Finset (ℕ × ℕ) :=
    Finset.range (⌊c₁ * b⌋₊ + 1) ×ˢ Finset.range (⌊c₂ * b⌋₊ + 1)
  let M : ℝ := ∑ p ∈ S, |F p|
  have hdom : IntegrableOn (fun _ : ℝ ↦ M / a ^ 2) (Set.Ioc a b) volume :=
    integrableOn_const (hs := measure_Ioc_lt_top.ne)
  refine hdom.mono' hmeas.aestronglyMeasurable ?_
  rw [ae_restrict_iff' measurableSet_Ioc]
  refine Filter.Eventually.of_forall fun u hu ↦ ?_
  have hmem : (⌊c₁ * u⌋₊, ⌊c₂ * u⌋₊) ∈ S := Finset.mem_product.mpr
    ⟨Finset.mem_range.mpr
        (Nat.lt_succ_of_le (Nat.floor_mono (mul_le_mul_of_nonneg_left hu.2 hc₁))),
     Finset.mem_range.mpr
        (Nat.lt_succ_of_le (Nat.floor_mono (mul_le_mul_of_nonneg_left hu.2 hc₂)))⟩
  have hF_le : |F (⌊c₁ * u⌋₊, ⌊c₂ * u⌋₊)| ≤ M :=
    Finset.single_le_sum (f := fun p : ℕ × ℕ ↦ |F p|) (fun _ _ ↦ abs_nonneg _) hmem
  have ha2 : 0 < a ^ 2 := pow_pos ha 2
  have hu2 : a ^ 2 ≤ u ^ 2 := by nlinarith only [ha, hu.1]
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (lt_of_lt_of_le ha2 hu2)]
  calc |F (⌊c₁ * u⌋₊, ⌊c₂ * u⌋₊)| / u ^ 2
      ≤ M / u ^ 2 := div_le_div_of_nonneg_right hF_le (lt_of_lt_of_le ha2 hu2).le
    _ ≤ M / a ^ 2 :=
        div_le_div_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) ha2 hu2

private lemma sum_inv_mul_succ (k : ℕ) (hk2 : 2 ≤ k) :
    ∑ m ∈ Finset.Icc 1 (k - 1), (1 : ℝ) / ((m : ℝ) * ((m : ℝ) + 1)) =
      ((k - 1 : ℕ) : ℝ) / (k : ℝ) := by
  have hterm : ∀ m ∈ Finset.Icc 1 (k - 1),
      (1 : ℝ) / ((m : ℝ) * ((m : ℝ) + 1)) = 1 / (m : ℝ) - 1 / ((m : ℝ) + 1) := by
    intro m hm
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hm10 : (m : ℝ) + 1 ≠ 0 := by positivity
    field_simp; ring
  rw [Finset.sum_congr rfl hterm]
  have htele : ∀ n : ℕ, 1 ≤ n →
      ∑ m ∈ Finset.Icc 1 n, ((1 : ℝ) / (m : ℝ) - 1 / ((m : ℝ) + 1)) =
        1 - 1 / ((n : ℝ) + 1) := by
    intro n hn
    induction n with
    | zero => omega
    | succ n ih =>
      by_cases h0 : n = 0
      · subst h0; simp
      · have hn1 : 1 ≤ n := by omega
        have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.sum_insert (by simp), ih hn1]
        push_cast; ring
  rw [htele (k - 1) (by omega)]
  have hkcast : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by
    exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ k)
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [hkcast]
  field_simp
  linarith

private lemma weighted_recurrence_sum_eq (k : ℕ) (hk2 : 2 ≤ k) (ψ : ℕ → ℝ) :
    (1 : ℝ) / (k : ℝ) * (((k : ℝ) / ((k - 1 : ℕ) : ℝ)) * ψ (k - 1)) +
      ∑ r ∈ Finset.Icc 2 (k - 1), (1 : ℝ) / (r : ℝ) *
        ((((k - r : ℕ) : ℝ) / ((k - r + 1 : ℕ) : ℝ)) *
            (((r : ℝ) / ((r - 1 : ℕ) : ℝ)) * ψ (r - 1)) +
         ((1 : ℝ) / ((k - r + 1 : ℕ) : ℝ)) *
            ((((k - r + 1 : ℕ) : ℝ) / ((k - r : ℕ) : ℝ)) * ψ (k - r))) =
    ∑ m ∈ Finset.Icc 1 (k - 1), (1 : ℝ) / (m : ℝ) * ψ m := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hk10 : ((k - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hfirst : (1 : ℝ) / (k : ℝ) * (((k : ℝ) / ((k - 1 : ℕ) : ℝ)) * ψ (k - 1)) =
      (1 : ℝ) / ((k - 1 : ℕ) : ℝ) * ψ (k - 1) := by
    field_simp
  have hsplit : ∑ r ∈ Finset.Icc 2 (k - 1), (1 : ℝ) / (r : ℝ) *
        ((((k - r : ℕ) : ℝ) / ((k - r + 1 : ℕ) : ℝ)) *
            (((r : ℝ) / ((r - 1 : ℕ) : ℝ)) * ψ (r - 1)) +
         ((1 : ℝ) / ((k - r + 1 : ℕ) : ℝ)) *
            ((((k - r + 1 : ℕ) : ℝ) / ((k - r : ℕ) : ℝ)) * ψ (k - r))) =
      (∑ r ∈ Finset.Icc 2 (k - 1),
        (((k - r : ℕ) : ℝ) /
          (((r - 1 : ℕ) : ℝ) * ((k - r + 1 : ℕ) : ℝ))) * ψ (r - 1)) +
      (∑ r ∈ Finset.Icc 2 (k - 1),
        ((1 : ℝ) / ((r : ℝ) * ((k - r : ℕ) : ℝ))) * ψ (k - r)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hr2 : 2 ≤ r := (Finset.mem_Icc.mp hr).1
    have hrk : r ≤ k - 1 := (Finset.mem_Icc.mp hr).2
    have hr0 : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hr10 : ((r - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hkr0 : ((k - r : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hkr10 : ((k - r + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp
  have hS1 : ∑ r ∈ Finset.Icc 2 (k - 1),
        (((k - r : ℕ) : ℝ) /
          (((r - 1 : ℕ) : ℝ) * ((k - r + 1 : ℕ) : ℝ))) * ψ (r - 1) =
      ∑ m ∈ Finset.Icc 1 (k - 2),
        (((k - m - 1 : ℕ) : ℝ) / ((m : ℝ) * ((k - m : ℕ) : ℝ))) * ψ m := by
    refine Finset.sum_nbij (fun r ↦ r - 1) ?_ ?_ ?_ ?_
    · intro r hr; simp only [Finset.mem_Icc] at hr ⊢; omega
    · intro r₁ hr₁ r₂ hr₂ h
      simp only [Finset.mem_coe, Finset.mem_Icc] at hr₁ hr₂
      dsimp only at h; omega
    · intro m hm
      simp only [Finset.mem_coe, Finset.mem_Icc] at hm
      exact ⟨m + 1, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩),
        by dsimp only; omega⟩
    · intro r hr
      have hr2 : 2 ≤ r := (Finset.mem_Icc.mp hr).1
      have hrk : r ≤ k - 1 := (Finset.mem_Icc.mp hr).2
      rw [show k - (r - 1) - 1 = k - r by omega, show k - (r - 1) = k - r + 1 by omega]
  have hS2 : ∑ r ∈ Finset.Icc 2 (k - 1),
        ((1 : ℝ) / ((r : ℝ) * ((k - r : ℕ) : ℝ))) * ψ (k - r) =
      ∑ m ∈ Finset.Icc 1 (k - 2),
        ((1 : ℝ) / (((k - m : ℕ) : ℝ) * (m : ℝ))) * ψ m := by
    refine Finset.sum_nbij (fun r ↦ k - r) ?_ ?_ ?_ ?_
    · intro r hr; simp only [Finset.mem_Icc] at hr ⊢; omega
    · intro r₁ hr₁ r₂ hr₂ h
      simp only [Finset.mem_coe, Finset.mem_Icc] at hr₁ hr₂
      dsimp only at h; omega
    · intro m hm
      simp only [Finset.mem_coe, Finset.mem_Icc] at hm
      exact ⟨k - m, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩),
        by dsimp only; omega⟩
    · intro r hr
      have hr2 : 2 ≤ r := (Finset.mem_Icc.mp hr).1
      have hrk : r ≤ k - 1 := (Finset.mem_Icc.mp hr).2
      rw [show k - (k - r) = r by omega]
  have hS12 :
      (∑ m ∈ Finset.Icc 1 (k - 2),
          (((k - m - 1 : ℕ) : ℝ) / ((m : ℝ) * ((k - m : ℕ) : ℝ))) * ψ m) +
      (∑ m ∈ Finset.Icc 1 (k - 2),
          ((1 : ℝ) / (((k - m : ℕ) : ℝ) * (m : ℝ))) * ψ m) =
      ∑ m ∈ Finset.Icc 1 (k - 2), (1 : ℝ) / (m : ℝ) * ψ m := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hmk : m ≤ k - 2 := (Finset.mem_Icc.mp hm).2
    have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hkm0 : ((k - m : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hsub : ((k - m - 1 : ℕ) : ℝ) + 1 = ((k - m : ℕ) : ℝ) := by
      exact_mod_cast Nat.sub_add_cancel (show 1 ≤ k - m by omega)
    calc (((k - m - 1 : ℕ) : ℝ) / ((m : ℝ) * ((k - m : ℕ) : ℝ))) * ψ m +
          ((1 : ℝ) / (((k - m : ℕ) : ℝ) * (m : ℝ))) * ψ m
        = ((((k - m - 1 : ℕ) : ℝ) + 1) / ((m : ℝ) * ((k - m : ℕ) : ℝ))) * ψ m := by
          rw [mul_comm ((k - m : ℕ) : ℝ) (m : ℝ)]; ring
      _ = (((k - m : ℕ) : ℝ) / ((m : ℝ) * ((k - m : ℕ) : ℝ))) * ψ m := by rw [hsub]
      _ = (1 : ℝ) / (m : ℝ) * ψ m := by field_simp
  rw [hfirst, hsplit, hS1, hS2, hS12]
  have hIcc : Finset.Icc 1 (k - 1) = insert (k - 1) (Finset.Icc 1 (k - 2)) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hIcc, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]

/-! ### Section 2: Pointwise Bilinear Lifting Recurrences -/

private lemma phi_lift_and_subdivide (p k m N a_cur a_tgt b : ℕ) [NeZero p]
    (hp : p.Prime) (hkp : k < p) (hm1 : 1 ≤ m) (hmk : m < k)
    (hm_acur : m ≤ a_cur) (hacur_tgt : a_cur ≤ a_tgt) (hatgt_N : a_tgt ≤ N)
    (hb1 : 1 ≤ b) (hb_N : b ≤ N)
    (hcur_cond : m * a_cur ≤ (k - m + 1) * b)
    (htgt_cond : m * a_tgt ≤ (k - m + 1) * b + k)
    (hratio : a_tgt ≤ 8 * a_cur)
    {C_low δ u : ℝ} (hC_low : 1 ≤ C_low) (hδ : 0 ≤ δ)
    (hatgt_u : (a_tgt : ℝ) ≤ 4 * (k : ℝ) * u)
    (hDm : ∀ M : ℕ, padicDecouplingConst p m M ≤ C_low * (p : ℝ) ^ (δ * (M : ℝ))) :
    Real.log (padicBilinearConst p k m N a_cur b) / Real.log (p : ℝ) ≤
      6 * (k : ℝ) * (Real.log C_low / Real.log (p : ℝ)) + ((k : ℝ) + 1) +
        4 * (k : ℝ) * δ * u +
        Real.log (padicBilinearConst p k m N a_tgt b) / Real.log (p : ℝ) := by
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hlogp : 0 < Real.log (p : ℝ) := Real.log_pos hp1
  set a_lift : ℕ := min a_tgt ((k - m + 1) * b / m)
  have ha_cur_lift : a_cur ≤ a_lift :=
    le_min hacur_tgt ((Nat.le_div_iff_mul_le hm1).mpr (by rwa [mul_comm]))
  have ha_lift_tgt : a_lift ≤ a_tgt := min_le_left _ _
  have ha_lift_cond : m * a_lift ≤ (k - m + 1) * b :=
    (Nat.mul_le_mul_left m (min_le_right _ _)).trans (Nat.mul_div_le _ _)
  have ha_lift_ratio : a_lift ≤ 2 ^ 3 * a_cur := by
    have : 2 ^ 3 = 8 := by norm_num
    rw [this]; exact ha_lift_tgt.trans hratio
  have hgap : a_tgt - a_lift ≤ k + 1 := by
    by_cases hmin : a_tgt ≤ (k - m + 1) * b / m
    · rw [show a_lift = a_tgt from min_eq_left hmin, Nat.sub_self]; omega
    · push Not at hmin
      rw [show a_lift = (k - m + 1) * b / m from min_eq_right hmin.le]
      have hdiv := Nat.div_add_mod ((k - m + 1) * b) m
      have hmod := Nat.mod_lt ((k - m + 1) * b) hm1
      have hlt : m * a_tgt < m * ((k - m + 1) * b / m + k + 2) := by
        nlinarith only [htgt_cond, hdiv, hmod, hm1]
      have hle : a_tgt < (k - m + 1) * b / m + k + 2 := (Nat.mul_lt_mul_left hm1).mp hlt
      omega
  have hstep1 := padicBilinearConst_iterated_lift p k m N a_cur a_lift b 3 hp hkp hm1 hmk
    hm_acur ha_cur_lift (ha_lift_tgt.trans hatgt_N) hb_N ha_lift_cond ha_lift_ratio
    hC_low hδ hDm
  have hstep2 := padicBilinearConst_subdivide p k m N a_lift b a_tgt b hm1 hmk
    (by omega) hb1 ha_lift_tgt hatgt_N le_rfl hb_N
  have hB_tgt_pos : 0 < padicBilinearConst p k m N a_tgt b :=
    lt_of_lt_of_le zero_lt_one (one_le_padicBilinearConst p k m N a_tgt b hp.two_le hm1 hmk
      (by omega) hb1 hatgt_N hb_N)
  have hB_cur_pos : 0 < padicBilinearConst p k m N a_cur b :=
    lt_of_lt_of_le zero_lt_one (one_le_padicBilinearConst p k m N a_cur b hp.two_le hm1 hmk
      (by omega) hb1 (hacur_tgt.trans hatgt_N) hb_N)
  have hcomb : padicBilinearConst p k m N a_cur b ≤
      C_low ^ (2 * m * 3) * (p : ℝ) ^ (δ * ((a_lift - a_cur : ℕ) : ℝ)) *
        ((p : ℝ) ^ (a_tgt - a_lift) * padicBilinearConst p k m N a_tgt b) := by
    rw [Nat.sub_self, add_zero] at hstep2
    exact hstep1.trans (mul_le_mul_of_nonneg_left hstep2
      (mul_nonneg (pow_nonneg (by linarith) _) (Real.rpow_nonneg (by linarith) _)))
  have hlog := Real.log_le_log hB_cur_pos hcomb
  rw [Real.log_mul
        (mul_ne_zero (pow_ne_zero _ (by linarith)) (Real.rpow_pos_of_pos (by linarith) _).ne')
        (mul_ne_zero (pow_ne_zero _ (by linarith)) hB_tgt_pos.ne'),
    Real.log_mul (pow_ne_zero _ (by linarith)) (Real.rpow_pos_of_pos (by linarith) _).ne',
    Real.log_mul (pow_ne_zero _ (by linarith)) hB_tgt_pos.ne',
    Real.log_pow, Real.log_pow, Real.log_rpow (by linarith)] at hlog
  have hdiv := div_le_div_of_nonneg_right hlog hlogp.le
  have hsimp :
      (((2 * m * 3 : ℕ) : ℝ) * Real.log C_low +
          δ * ((a_lift - a_cur : ℕ) : ℝ) * Real.log (p : ℝ) +
          (((a_tgt - a_lift : ℕ) : ℝ) * Real.log (p : ℝ) +
            Real.log (padicBilinearConst p k m N a_tgt b))) / Real.log (p : ℝ) =
      ((2 * m * 3 : ℕ) : ℝ) * (Real.log C_low / Real.log (p : ℝ)) +
        δ * ((a_lift - a_cur : ℕ) : ℝ) + ((a_tgt - a_lift : ℕ) : ℝ) +
        Real.log (padicBilinearConst p k m N a_tgt b) / Real.log (p : ℝ) := by
    have hlp : Real.log (p : ℝ) ≠ 0 := hlogp.ne'
    field_simp
    ring
  rw [hsimp] at hdiv
  have h1 : ((2 * m * 3 : ℕ) : ℝ) * (Real.log C_low / Real.log (p : ℝ)) ≤
      6 * (k : ℝ) * (Real.log C_low / Real.log (p : ℝ)) := by
    refine mul_le_mul_of_nonneg_right ?_ (div_nonneg (Real.log_nonneg hC_low) hlogp.le)
    have : 2 * m * 3 ≤ 6 * k := by omega
    exact_mod_cast this
  have h2 : δ * ((a_lift - a_cur : ℕ) : ℝ) ≤ 4 * (k : ℝ) * δ * u := by
    have hsub : ((a_lift - a_cur : ℕ) : ℝ) ≤ (a_tgt : ℝ) := by
      exact_mod_cast (Nat.sub_le a_lift a_cur).trans ha_lift_tgt
    calc δ * ((a_lift - a_cur : ℕ) : ℝ)
        ≤ δ * (a_tgt : ℝ) := mul_le_mul_of_nonneg_left hsub hδ
      _ ≤ δ * (4 * (k : ℝ) * u) := mul_le_mul_of_nonneg_left hatgt_u hδ
      _ = 4 * (k : ℝ) * δ * u := by ring
  have h3 : ((a_tgt - a_lift : ℕ) : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast hgap
  linarith only [hdiv, h1, h2, h3]

private lemma contraction_scales_range (k m N : ℕ)
    (hm1 : 1 ≤ m) (hmk : m < k) {u : ℝ} (huA : 4 * (k : ℝ) ≤ u)
    (huB : (k : ℝ) * u ≤ (N : ℝ)) :
    k ≤ ⌊((k - m + 1 : ℕ) : ℝ) * u⌋₊ ∧
      ⌊((k - m + 1 : ℕ) : ℝ) * u⌋₊ ≤ N ∧
      k ≤ ⌊(m : ℝ) * u⌋₊ ∧ ⌊(m : ℝ) * u⌋₊ ≤ N := by
  have hkm1_ge1 : (1 : ℝ) ≤ ((k - m + 1 : ℕ) : ℝ) := by
    exact_mod_cast (show 1 ≤ k - m + 1 by omega)
  have hkm1_le : ((k - m + 1 : ℕ) : ℝ) ≤ (k : ℝ) := by
    exact_mod_cast (show k - m + 1 ≤ k by omega)
  have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
  have hm_le : (m : ℝ) ≤ (k : ℝ) := by exact_mod_cast hmk.le
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hu0 : 0 ≤ u := by linarith only [huA, hk0]
  refine ⟨Nat.le_floor (by nlinarith only [hkm1_ge1, huA, hk0]),
    Nat.floor_le_of_le (le_trans (mul_le_mul_of_nonneg_right hkm1_le hu0) huB),
    Nat.le_floor (by nlinarith only [hm_ge1, huA, hk0]),
    Nat.floor_le_of_le (le_trans (mul_le_mul_of_nonneg_right hm_le hu0) huB)⟩

private lemma contraction_rec_one (p k N : ℕ) [NeZero p]
    (hp : p.Prime) (hk2 : 2 ≤ k) (hkp : k < p)
    {C_low δ lam u : ℝ} (hC_low : 1 ≤ C_low) (hδ : 0 ≤ δ)
    (huA : 4 * (k : ℝ) ≤ u) (huB : 2 * (k : ℝ) * u ≤ (N : ℝ))
    (hD_low : ∀ M : ℕ,
      padicDecouplingConst p (k - 1) M ≤ C_low * (p : ℝ) ^ (δ * (M : ℝ))) :
    Real.log (padicBilinearConst p k 1 N
        ⌊((k - 1 + 1 : ℕ) : ℝ) * u⌋₊ ⌊((1 : ℕ) : ℝ) * u⌋₊) /
        Real.log (p : ℝ) - lam * (N : ℝ) ≤
      (((k - 1 : ℕ) : ℝ) / (k : ℝ)) *
          (Real.log (padicDecouplingConst p k (N - ⌊u⌋₊)) / Real.log (p : ℝ) -
            lam * (N : ℝ)) +
      ((1 : ℝ) / (k : ℝ)) *
          (Real.log (padicBilinearConst p k (k - 1) N
              ⌊((k - (k - 1) + 1 : ℕ) : ℝ) *
                ((((k - 1 + 1 : ℕ) : ℝ) / ((k - 1 : ℕ) : ℝ)) * u)⌋₊
              ⌊((k - 1 : ℕ) : ℝ) *
                ((((k - 1 + 1 : ℕ) : ℝ) / ((k - 1 : ℕ) : ℝ)) * u)⌋₊) /
            Real.log (p : ℝ) - lam * (N : ℝ)) +
      (6 * (k : ℝ) * (Real.log C_low / Real.log (p : ℝ)) + ((k : ℝ) + 2) +
        4 * (k : ℝ) * δ * u) := by
  have hk : 1 ≤ k := by omega
  have hkm1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hlogp : 0 < Real.log (p : ℝ) := Real.log_pos hp1
  have hu_pos : 0 < u := by linarith only [huA, hk_pos]
  have hksub : ((k - 1 + 1 : ℕ) : ℝ) = (k : ℝ) := by exact_mod_cast Nat.sub_add_cancel hk
  have hku : ((k - 1 + 1 : ℕ) : ℝ) * u = (k : ℝ) * u := by rw [hksub]
  set a := ⌊(k : ℝ) * u⌋₊
  set b := ⌊u⌋₊
  have ha_eq : ⌊((k - 1 + 1 : ℕ) : ℝ) * u⌋₊ = a := by rw [hku]
  have hb_eq : ⌊((1 : ℕ) : ℝ) * u⌋₊ = b := by simp [b]
  have ⟨ha_lo, ha_hi, hb_lo, hb_hi⟩ :=
    contraction_scales_range k 1 N le_rfl (by omega) huA
      (by nlinarith only [huB, hk_pos, hu_pos])
  rw [ha_eq] at ha_lo ha_hi
  rw [hb_eq] at hb_lo hb_hi
  set v : ℝ := (((k - 1 + 1 : ℕ) : ℝ) / ((k - 1 : ℕ) : ℝ)) * u
  have hk_div_le2 : (k : ℝ) / ((k - 1 : ℕ) : ℝ) ≤ 2 := by
    rw [div_le_iff₀ hkm1_pos]
    exact_mod_cast (show k ≤ 2 * (k - 1) by omega)
  have hk_div_ge1 : (1 : ℝ) ≤ (k : ℝ) / ((k - 1 : ℕ) : ℝ) :=
    (one_le_div hkm1_pos).mpr (by exact_mod_cast Nat.sub_le k 1)
  have hv_le2u : v ≤ 2 * u := by
    dsimp only [v]; rw [hksub]
    exact mul_le_mul_of_nonneg_right hk_div_le2 hu_pos.le
  have hv_geu : u ≤ v := by
    dsimp only [v]; rw [hksub]
    exact le_mul_of_one_le_left hu_pos.le hk_div_ge1
  have ⟨hatgt_lo, hatgt_hi, _, _⟩ :=
    contraction_scales_range k (k - 1) N (by omega) (by omega) (huA.trans hv_geu)
      (by nlinarith only [hv_le2u, huB, hk_pos])
  set a_tgt := ⌊((k - (k - 1) + 1 : ℕ) : ℝ) * v⌋₊
  have hbtgt_eq : ⌊((k - 1 : ℕ) : ℝ) * v⌋₊ = a := by
    have h1 : ((k - 1 : ℕ) : ℝ) * v = (k : ℝ) * u := by
      dsimp only [v]; rw [hksub]
      have hk10 : ((k - 1 : ℕ) : ℝ) ≠ 0 := hkm1_pos.ne'
      field_simp
    rw [h1]
  have hhold := padicBilinearConst_one_holder p k N a b hk2 ha_hi hb_hi
  have hB1_pos : 0 < padicBilinearConst p k 1 N a b :=
    lt_of_lt_of_le zero_lt_one (one_le_padicBilinearConst p k 1 N a b hp.two_le le_rfl
      (by omega) (by omega) (by omega) ha_hi hb_hi)
  have hD_pos : 0 < padicDecouplingConst p k (N - b) :=
    lt_of_lt_of_le zero_lt_one (one_le_padicDecouplingConst p k (N - b) hk)
  have hBk1_pos : 0 < padicBilinearConst p k (k - 1) N b a :=
    lt_of_lt_of_le zero_lt_one (one_le_padicBilinearConst p k (k - 1) N b a hp.two_le
      (by omega) (by omega) (by omega) (by omega) hb_hi ha_hi)
  have hlog1 := Real.log_le_log hB1_pos hhold
  rw [Real.log_mul (Real.rpow_pos_of_pos hD_pos _).ne' (Real.rpow_pos_of_pos hBk1_pos _).ne',
    Real.log_rpow hD_pos, Real.log_rpow hBk1_pos] at hlog1
  have hPhi1 : Real.log (padicBilinearConst p k 1 N a b) / Real.log (p : ℝ) ≤
      (((k - 1 : ℕ) : ℝ) / (k : ℝ)) *
        (Real.log (padicDecouplingConst p k (N - b)) / Real.log (p : ℝ)) +
      ((1 : ℝ) / (k : ℝ)) *
        (Real.log (padicBilinearConst p k (k - 1) N b a) / Real.log (p : ℝ)) := by
    have hd := div_le_div_of_nonneg_right hlog1 hlogp.le
    have hsplit :
        ((((k - 1 : ℕ) : ℝ) / (k : ℝ)) * Real.log (padicDecouplingConst p k (N - b)) +
          ((1 : ℝ) / (k : ℝ)) * Real.log (padicBilinearConst p k (k - 1) N b a)) /
            Real.log (p : ℝ) =
        (((k - 1 : ℕ) : ℝ) / (k : ℝ)) *
            (Real.log (padicDecouplingConst p k (N - b)) / Real.log (p : ℝ)) +
          ((1 : ℝ) / (k : ℝ)) *
            (Real.log (padicBilinearConst p k (k - 1) N b a) / Real.log (p : ℝ)) := by ring
    linarith only [hd, hsplit]
  have h2_eq : k - (k - 1) + 1 = 2 := by omega
  have hv_eq : ((k - (k - 1) + 1 : ℕ) : ℝ) * v =
      (2 : ℝ) * ((k : ℝ) / ((k - 1 : ℕ) : ℝ)) * u := by
    rw [h2_eq]; dsimp only [v]; rw [hksub]; push_cast; ring
  have ha_tgt_le_real : (a_tgt : ℝ) ≤ (2 : ℝ) * ((k : ℝ) / ((k - 1 : ℕ) : ℝ)) * u := by
    rw [← hv_eq]; exact Nat.floor_le (by positivity)
  have hb_le_atgt : b ≤ a_tgt := by
    refine Nat.floor_mono ?_
    rw [hv_eq]
    nlinarith only [hk_div_ge1, hu_pos]
  have hcur_cond : (k - 1) * b ≤ (k - (k - 1) + 1) * a := by
    rw [h2_eq]
    have hbr : (b : ℝ) ≤ u := Nat.floor_le hu_pos.le
    have har : (k : ℝ) * u - 1 < (a : ℝ) := by
      linarith only [Nat.lt_floor_add_one ((k : ℝ) * u)]
    have hreal : (((k - 1) * b : ℕ) : ℝ) ≤ ((2 * a : ℕ) : ℝ) := by
      push_cast
      rw [Nat.cast_sub hk, Nat.cast_one]
      nlinarith only [hbr, har, huA, hk_pos]
    exact_mod_cast hreal
  have htgt_cond : (k - 1) * a_tgt ≤ (k - (k - 1) + 1) * a + k := by
    rw [h2_eq]
    have har : (k : ℝ) * u - 1 < (a : ℝ) := by
      linarith only [Nat.lt_floor_add_one ((k : ℝ) * u)]
    have hmul : ((k - 1 : ℕ) : ℝ) * (a_tgt : ℝ) ≤ 2 * (k : ℝ) * u := by
      have h1 := mul_le_mul_of_nonneg_left ha_tgt_le_real hkm1_pos.le
      have hk10 : ((k - 1 : ℕ) : ℝ) ≠ 0 := hkm1_pos.ne'
      calc ((k - 1 : ℕ) : ℝ) * (a_tgt : ℝ)
          ≤ ((k - 1 : ℕ) : ℝ) * ((2 : ℝ) * ((k : ℝ) / ((k - 1 : ℕ) : ℝ)) * u) := h1
        _ = 2 * (k : ℝ) * u := by field_simp
    have hreal : (((k - 1) * a_tgt : ℕ) : ℝ) ≤ ((2 * a + k : ℕ) : ℝ) := by
      push_cast
      have hk2r : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
      linarith only [har, hmul, hk2r]
    exact_mod_cast hreal
  have hratio : a_tgt ≤ 8 * b := by
    have hu_b : u < (b : ℝ) + 1 := Nat.lt_floor_add_one u
    have hb1r : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast (show 1 ≤ b by omega)
    have hreal : (a_tgt : ℝ) ≤ ((8 * b : ℕ) : ℝ) := by
      push_cast
      nlinarith only [ha_tgt_le_real, hk_div_le2, hu_b, hb1r, hu_pos]
    exact_mod_cast hreal
  have hatgt_u : (a_tgt : ℝ) ≤ 4 * (k : ℝ) * u := by
    have hk2r : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
    nlinarith only [ha_tgt_le_real, hk_div_le2, hk2r, hu_pos]
  have hlift := phi_lift_and_subdivide p k (k - 1) N b a_tgt a hp hkp (by omega) (by omega)
    (by omega) hb_le_atgt hatgt_hi (by omega) ha_hi hcur_cond htgt_cond hratio
    hC_low hδ hatgt_u hD_low
  have hfrac_le1 : (1 : ℝ) / (k : ℝ) ≤ 1 := by
    rw [div_le_one hk_pos]; exact_mod_cast hk
  have hfrac_sum : ((k - 1 : ℕ) : ℝ) / (k : ℝ) + (1 : ℝ) / (k : ℝ) = 1 := by
    rw [← add_div,
      show ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) by exact_mod_cast Nat.sub_add_cancel hk,
      div_self hk_pos.ne']
  have hc_low0 : 0 ≤ Real.log C_low / Real.log (p : ℝ) :=
    div_nonneg (Real.log_nonneg hC_low) hlogp.le
  have herr_le : ((1 : ℝ) / (k : ℝ)) *
      (6 * (k : ℝ) * (Real.log C_low / Real.log (p : ℝ)) + ((k : ℝ) + 1) +
        4 * (k : ℝ) * δ * u) ≤
      6 * (k : ℝ) * (Real.log C_low / Real.log (p : ℝ)) + ((k : ℝ) + 2) +
        4 * (k : ℝ) * δ * u := by
    have hnonneg : 0 ≤ 6 * (k : ℝ) * (Real.log C_low / Real.log (p : ℝ)) + ((k : ℝ) + 1) +
        4 * (k : ℝ) * δ * u := by positivity
    calc ((1 : ℝ) / (k : ℝ)) * _ ≤ 1 * _ := mul_le_mul_of_nonneg_right hfrac_le1 hnonneg
      _ ≤ _ := by linarith only [hnonneg]
  have h1 := mul_le_mul_of_nonneg_left hlift (by positivity : (0 : ℝ) ≤ (1 : ℝ) / (k : ℝ))
  rw [ha_eq, hb_eq, hbtgt_eq]
  have hsub_lam : (((k - 1 : ℕ) : ℝ) / (k : ℝ)) *
      (Real.log (padicDecouplingConst p k (N - b)) / Real.log (p : ℝ) - lam * (N : ℝ)) +
      ((1 : ℝ) / (k : ℝ)) *
      (Real.log (padicBilinearConst p k (k - 1) N a_tgt a) / Real.log (p : ℝ) - lam * (N : ℝ)) =
      (((k - 1 : ℕ) : ℝ) / (k : ℝ)) *
        (Real.log (padicDecouplingConst p k (N - b)) / Real.log (p : ℝ)) +
      ((1 : ℝ) / (k : ℝ)) *
        (Real.log (padicBilinearConst p k (k - 1) N a_tgt a) / Real.log (p : ℝ)) -
      lam * (N : ℝ) := by
    linear_combination -(lam * (N : ℝ)) * hfrac_sum
  linarith only [hPhi1, h1, herr_le, hsub_lam]

private lemma contraction_rec_ge2 (p k r N : ℕ) [NeZero p]
    (hp : p.Prime) (hk2 : 2 ≤ k) (hkp : k < p) (hr2 : 2 ≤ r) (hrk : r < k)
    {C_low δ lam u : ℝ} (hC_low : 1 ≤ C_low) (hδ : 0 ≤ δ)
    (huA : 4 * (k : ℝ) ≤ u) (huB : 2 * (k : ℝ) * u ≤ (N : ℝ))
    (hD_r1 : ∀ M : ℕ,
      padicDecouplingConst p (r - 1) M ≤ C_low * (p : ℝ) ^ (δ * (M : ℝ)))
    (hD_kr : ∀ M : ℕ,
      padicDecouplingConst p (k - r) M ≤ C_low * (p : ℝ) ^ (δ * (M : ℝ))) :
    Real.log (padicBilinearConst p k r N
        ⌊((k - r + 1 : ℕ) : ℝ) * u⌋₊ ⌊(r : ℝ) * u⌋₊) /
        Real.log (p : ℝ) - lam * (N : ℝ) ≤
      (((k - r : ℕ) : ℝ) / ((k - r + 1 : ℕ) : ℝ)) *
        (Real.log (padicBilinearConst p k (r - 1) N
            ⌊((k - (r - 1) + 1 : ℕ) : ℝ) *
              ((((r - 1 + 1 : ℕ) : ℝ) / ((r - 1 : ℕ) : ℝ)) * u)⌋₊
            ⌊((r - 1 : ℕ) : ℝ) *
              ((((r - 1 + 1 : ℕ) : ℝ) / ((r - 1 : ℕ) : ℝ)) * u)⌋₊) /
          Real.log (p : ℝ) - lam * (N : ℝ)) +
      ((1 : ℝ) / ((k - r + 1 : ℕ) : ℝ)) *
        (Real.log (padicBilinearConst p k (k - r) N
            ⌊((k - (k - r) + 1 : ℕ) : ℝ) *
              ((((k - r + 1 : ℕ) : ℝ) / ((k - r : ℕ) : ℝ)) * u)⌋₊
            ⌊((k - r : ℕ) : ℝ) *
              ((((k - r + 1 : ℕ) : ℝ) / ((k - r : ℕ) : ℝ)) * u)⌋₊) /
          Real.log (p : ℝ) - lam * (N : ℝ)) +
      (6 * (k : ℝ) * (Real.log C_low / Real.log (p : ℝ)) + ((k : ℝ) + 2) +
        4 * (k : ℝ) * δ * u) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hr1_pos : (0 : ℝ) < ((r - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hkr_pos : (0 : ℝ) < ((k - r : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hlogp : 0 < Real.log (p : ℝ) := Real.log_pos hp1
  have hu_pos : 0 < u := by linarith only [huA, hk_pos]
  set a := ⌊((k - r + 1 : ℕ) : ℝ) * u⌋₊
  set b := ⌊(r : ℝ) * u⌋₊
  have ⟨ha_lo, ha_hi, hb_lo, hb_hi⟩ :=
    contraction_scales_range k r N (by omega) hrk huA
      (by nlinarith only [huB, hk_pos, hu_pos])
  have hhold := padicBilinearConst_holder_step p k r N a b hr2 hrk ha_hi hb_hi
  have hBr_pos : 0 < padicBilinearConst p k r N a b :=
    lt_of_lt_of_le zero_lt_one (one_le_padicBilinearConst p k r N a b hp.two_le (by omega)
      hrk (by omega) (by omega) ha_hi hb_hi)
  have hBr1_pos : 0 < padicBilinearConst p k (r - 1) N a b :=
    lt_of_lt_of_le zero_lt_one (one_le_padicBilinearConst p k (r - 1) N a b hp.two_le
      (by omega) (by omega) (by omega) (by omega) ha_hi hb_hi)
  have hBkr_pos : 0 < padicBilinearConst p k (k - r) N b a :=
    lt_of_lt_of_le zero_lt_one (one_le_padicBilinearConst p k (k - r) N b a hp.two_le
      (by omega) (by omega) (by omega) (by omega) hb_hi ha_hi)
  have hlog := Real.log_le_log hBr_pos hhold
  rw [Real.log_mul (Real.rpow_pos_of_pos hBr1_pos _).ne' (Real.rpow_pos_of_pos hBkr_pos _).ne',
    Real.log_rpow hBr1_pos, Real.log_rpow hBkr_pos] at hlog
  have hPhir : Real.log (padicBilinearConst p k r N a b) / Real.log (p : ℝ) ≤
      (((k - r : ℕ) : ℝ) / ((k - r + 1 : ℕ) : ℝ)) *
        (Real.log (padicBilinearConst p k (r - 1) N a b) / Real.log (p : ℝ)) +
      ((1 : ℝ) / ((k - r + 1 : ℕ) : ℝ)) *
        (Real.log (padicBilinearConst p k (k - r) N b a) / Real.log (p : ℝ)) := by
    have hd := div_le_div_of_nonneg_right hlog hlogp.le
    have hsplit :
        ((((k - r : ℕ) : ℝ) / ((k - r + 1 : ℕ) : ℝ)) *
            Real.log (padicBilinearConst p k (r - 1) N a b) +
          ((1 : ℝ) / ((k - r + 1 : ℕ) : ℝ)) *
            Real.log (padicBilinearConst p k (k - r) N b a)) / Real.log (p : ℝ) =
        (((k - r : ℕ) : ℝ) / ((k - r + 1 : ℕ) : ℝ)) *
            (Real.log (padicBilinearConst p k (r - 1) N a b) / Real.log (p : ℝ)) +
          ((1 : ℝ) / ((k - r + 1 : ℕ) : ℝ)) *
            (Real.log (padicBilinearConst p k (k - r) N b a) / Real.log (p : ℝ)) := by ring
    linarith only [hd, hsplit]
  -- Lift 1: `r - 1`
  have hrsub : ((r - 1 + 1 : ℕ) : ℝ) = (r : ℝ) := by
    exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ r)
  have hr_div_ge1 : (1 : ℝ) ≤ (r : ℝ) / ((r - 1 : ℕ) : ℝ) :=
    (one_le_div hr1_pos).mpr (by exact_mod_cast Nat.sub_le r 1)
  have hr_div_le2 : (r : ℝ) / ((r - 1 : ℕ) : ℝ) ≤ 2 := by
    rw [div_le_iff₀ hr1_pos]
    exact_mod_cast (show r ≤ 2 * (r - 1) by omega)
  set v₁ : ℝ := (((r - 1 + 1 : ℕ) : ℝ) / ((r - 1 : ℕ) : ℝ)) * u
  have hv₁_geu : u ≤ v₁ := by
    dsimp only [v₁]; rw [hrsub]
    exact le_mul_of_one_le_left hu_pos.le hr_div_ge1
  have hv₁_le2u : v₁ ≤ 2 * u := by
    dsimp only [v₁]; rw [hrsub]
    exact mul_le_mul_of_nonneg_right hr_div_le2 hu_pos.le
  have ⟨ha1_lo, ha1_hi, _, _⟩ :=
    contraction_scales_range k (r - 1) N (by omega) (by omega) (huA.trans hv₁_geu)
      (by nlinarith only [hv₁_le2u, huB, hk_pos])
  set a₁ := ⌊((k - (r - 1) + 1 : ℕ) : ℝ) * v₁⌋₊
  have hb1_eq : ⌊((r - 1 : ℕ) : ℝ) * v₁⌋₊ = b := by
    have h1 : ((r - 1 : ℕ) : ℝ) * v₁ = (r : ℝ) * u := by
      dsimp only [v₁]; rw [hrsub]
      have hr10 : ((r - 1 : ℕ) : ℝ) ≠ 0 := hr1_pos.ne'
      field_simp
    rw [h1]
  have hkm_r1 : k - (r - 1) + 1 = k - r + 2 := by omega
  have hv₁_scale : ((k - (r - 1) + 1 : ℕ) : ℝ) * v₁ =
      ((k - r + 2 : ℕ) : ℝ) * ((r : ℝ) / ((r - 1 : ℕ) : ℝ)) * u := by
    rw [hkm_r1]; dsimp only [v₁]; rw [hrsub]; ring
  have ha1_le_real : (a₁ : ℝ) ≤
      ((k - r + 2 : ℕ) : ℝ) * ((r : ℝ) / ((r - 1 : ℕ) : ℝ)) * u := by
    rw [← hv₁_scale]; exact Nat.floor_le (by positivity)
  have ha_le_a1 : a ≤ a₁ := by
    refine Nat.floor_mono ?_
    rw [hv₁_scale]
    have h2 : ((k - r + 1 : ℕ) : ℝ) ≤ ((k - r + 2 : ℕ) : ℝ) := by
      exact_mod_cast (show k - r + 1 ≤ k - r + 2 by omega)
    have h12 : ((k - r + 1 : ℕ) : ℝ) ≤
        ((k - r + 2 : ℕ) : ℝ) * ((r : ℝ) / ((r - 1 : ℕ) : ℝ)) :=
      h2.trans (le_mul_of_one_le_right (Nat.cast_nonneg _) hr_div_ge1)
    exact mul_le_mul_of_nonneg_right h12 hu_pos.le
  have hcur1 : (r - 1) * a ≤ (k - (r - 1) + 1) * b := by
    rw [hkm_r1]
    have har : (a : ℝ) ≤ ((k - r + 1 : ℕ) : ℝ) * u := Nat.floor_le (by positivity)
    have hbr : (r : ℝ) * u - 1 < (b : ℝ) := by
      linarith only [Nat.lt_floor_add_one ((r : ℝ) * u)]
    have hdiff : ((k - r + 2 : ℕ) : ℝ) * (r : ℝ) -
        ((r - 1 : ℕ) : ℝ) * ((k - r + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by
      have hc1 : ((k - r + 2 : ℕ) : ℝ) = (k : ℝ) - (r : ℝ) + 2 := by
        rw [Nat.cast_add, Nat.cast_sub hrk.le]; push_cast; ring
      have hc2 : ((k - r + 1 : ℕ) : ℝ) = (k : ℝ) - (r : ℝ) + 1 := by
        rw [Nat.cast_add, Nat.cast_sub hrk.le]; push_cast; ring
      have hc3 : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ r)]; push_cast; ring
      rw [hc1, hc2, hc3]; ring
    have hreal : (((r - 1) * a : ℕ) : ℝ) ≤ (((k - r + 2) * b : ℕ) : ℝ) := by
      rw [Nat.cast_mul, Nat.cast_mul]
      have hle1 : ((r - 1 : ℕ) : ℝ) * (a : ℝ) ≤
          ((r - 1 : ℕ) : ℝ) * (((k - r + 1 : ℕ) : ℝ) * u) :=
        mul_le_mul_of_nonneg_left har hr1_pos.le
      have hle2 : ((k - r + 2 : ℕ) : ℝ) * ((r : ℝ) * u - 1) ≤
          ((k - r + 2 : ℕ) : ℝ) * (b : ℝ) :=
        mul_le_mul_of_nonneg_left hbr.le (Nat.cast_nonneg _)
      have hkr2_le : ((k - r + 2 : ℕ) : ℝ) ≤ (k : ℝ) := by
        exact_mod_cast (show k - r + 2 ≤ k by omega)
      nlinarith only [hle1, hle2, hdiff, hkr2_le, huA, hk_pos]
    exact_mod_cast hreal
  have htgt1 : (r - 1) * a₁ ≤ (k - (r - 1) + 1) * b + k := by
    rw [hkm_r1]
    have hbr : (r : ℝ) * u - 1 < (b : ℝ) := by
      linarith only [Nat.lt_floor_add_one ((r : ℝ) * u)]
    have hmul : ((r - 1 : ℕ) : ℝ) * (a₁ : ℝ) ≤
        ((k - r + 2 : ℕ) : ℝ) * (r : ℝ) * u := by
      have h1 := mul_le_mul_of_nonneg_left ha1_le_real hr1_pos.le
      have hr10 : ((r - 1 : ℕ) : ℝ) ≠ 0 := hr1_pos.ne'
      calc ((r - 1 : ℕ) : ℝ) * (a₁ : ℝ)
          ≤ ((r - 1 : ℕ) : ℝ) *
              (((k - r + 2 : ℕ) : ℝ) * ((r : ℝ) / ((r - 1 : ℕ) : ℝ)) * u) := h1
        _ = ((k - r + 2 : ℕ) : ℝ) * (r : ℝ) * u := by field_simp
    have hkr2_le : ((k - r + 2 : ℕ) : ℝ) ≤ (k : ℝ) := by
      exact_mod_cast (show k - r + 2 ≤ k by omega)
    have hle2 : ((k - r + 2 : ℕ) : ℝ) * ((r : ℝ) * u - 1) ≤
        ((k - r + 2 : ℕ) : ℝ) * (b : ℝ) :=
      mul_le_mul_of_nonneg_left hbr.le (Nat.cast_nonneg _)
    have hreal : (((r - 1) * a₁ : ℕ) : ℝ) ≤ (((k - r + 2) * b + k : ℕ) : ℝ) := by
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul]
      linarith only [hmul, hle2, hkr2_le]
    exact_mod_cast hreal
  have hratio1 : a₁ ≤ 8 * a := by
    have h2 : ((k - r + 2 : ℕ) : ℝ) ≤ 2 * ((k - r + 1 : ℕ) : ℝ) := by
      exact_mod_cast (show k - r + 2 ≤ 2 * (k - r + 1) by omega)
    have hau : ((k - r + 1 : ℕ) : ℝ) * u < (a : ℝ) + 1 := Nat.lt_floor_add_one _
    have ha1r : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast (show 1 ≤ a by omega)
    have hreal : (a₁ : ℝ) ≤ ((8 * a : ℕ) : ℝ) := by
      rw [Nat.cast_mul, Nat.cast_ofNat]
      have h21 : ((k - r + 2 : ℕ) : ℝ) * ((r : ℝ) / ((r - 1 : ℕ) : ℝ)) ≤
          4 * ((k - r + 1 : ℕ) : ℝ) := by
        nlinarith only [h2, hr_div_le2, Nat.cast_nonneg (α := ℝ) (k - r + 2)]
      have h3 := mul_le_mul_of_nonneg_right h21 hu_pos.le
      linarith only [ha1_le_real, h3, hau, ha1r]
    exact_mod_cast hreal
  have ha1_u : (a₁ : ℝ) ≤ 4 * (k : ℝ) * u := by
    have h2 : ((k - r + 2 : ℕ) : ℝ) ≤ (k : ℝ) := by
      exact_mod_cast (show k - r + 2 ≤ k by omega)
    have h21 : ((k - r + 2 : ℕ) : ℝ) * ((r : ℝ) / ((r - 1 : ℕ) : ℝ)) ≤
        4 * (k : ℝ) := by
      nlinarith only [h2, hr_div_le2, hk_pos, Nat.cast_nonneg (α := ℝ) (k - r + 2)]
    exact ha1_le_real.trans (mul_le_mul_of_nonneg_right h21 hu_pos.le)
  have hlift1 := phi_lift_and_subdivide p k (r - 1) N a a₁ b hp hkp (by omega) (by omega)
    (by omega) ha_le_a1 ha1_hi (by omega) hb_hi hcur1 htgt1 hratio1
    hC_low hδ ha1_u hD_r1
  -- Lift 2: `k - r`
  have hkr_div_ge1 : (1 : ℝ) ≤ ((k - r + 1 : ℕ) : ℝ) / ((k - r : ℕ) : ℝ) :=
    (one_le_div hkr_pos).mpr (by exact_mod_cast Nat.le_succ (k - r))
  have hkr_div_le2 : ((k - r + 1 : ℕ) : ℝ) / ((k - r : ℕ) : ℝ) ≤ 2 := by
    rw [div_le_iff₀ hkr_pos]
    exact_mod_cast (show k - r + 1 ≤ 2 * (k - r) by omega)
  set v₂ : ℝ := (((k - r + 1 : ℕ) : ℝ) / ((k - r : ℕ) : ℝ)) * u
  have hv₂_geu : u ≤ v₂ := by
    dsimp only [v₂]
    exact le_mul_of_one_le_left hu_pos.le hkr_div_ge1
  have hv₂_le2u : v₂ ≤ 2 * u := by
    dsimp only [v₂]
    exact mul_le_mul_of_nonneg_right hkr_div_le2 hu_pos.le
  have ⟨ha2_lo, ha2_hi, _, _⟩ :=
    contraction_scales_range k (k - r) N (by omega) (by omega) (huA.trans hv₂_geu)
      (by nlinarith only [hv₂_le2u, huB, hk_pos])
  set a₂ := ⌊((k - (k - r) + 1 : ℕ) : ℝ) * v₂⌋₊
  have hb2_eq : ⌊((k - r : ℕ) : ℝ) * v₂⌋₊ = a := by
    have h1 : ((k - r : ℕ) : ℝ) * v₂ = ((k - r + 1 : ℕ) : ℝ) * u := by
      dsimp only [v₂]
      have hkr0 : ((k - r : ℕ) : ℝ) ≠ 0 := hkr_pos.ne'
      field_simp
    rw [h1]
  have hkm_kr : k - (k - r) + 1 = r + 1 := by omega
  have hv₂_scale : ((k - (k - r) + 1 : ℕ) : ℝ) * v₂ =
      ((r + 1 : ℕ) : ℝ) * (((k - r + 1 : ℕ) : ℝ) / ((k - r : ℕ) : ℝ)) * u := by
    rw [hkm_kr]; dsimp only [v₂]; ring
  have ha2_le_real : (a₂ : ℝ) ≤
      ((r + 1 : ℕ) : ℝ) * (((k - r + 1 : ℕ) : ℝ) / ((k - r : ℕ) : ℝ)) * u := by
    rw [← hv₂_scale]; exact Nat.floor_le (by positivity)
  have hb_le_a2 : b ≤ a₂ := by
    refine Nat.floor_mono ?_
    rw [hv₂_scale]
    have h2 : (r : ℝ) ≤ ((r + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ r
    have h12 : (r : ℝ) ≤
        ((r + 1 : ℕ) : ℝ) * (((k - r + 1 : ℕ) : ℝ) / ((k - r : ℕ) : ℝ)) :=
      h2.trans (le_mul_of_one_le_right (Nat.cast_nonneg _) hkr_div_ge1)
    exact mul_le_mul_of_nonneg_right h12 hu_pos.le
  have hcur2 : (k - r) * b ≤ (k - (k - r) + 1) * a := by
    rw [hkm_kr]
    have hbr : (b : ℝ) ≤ (r : ℝ) * u := Nat.floor_le (by positivity)
    have har : ((k - r + 1 : ℕ) : ℝ) * u - 1 < (a : ℝ) := by
      linarith only [Nat.lt_floor_add_one (((k - r + 1 : ℕ) : ℝ) * u)]
    have hdiff : ((r + 1 : ℕ) : ℝ) * ((k - r + 1 : ℕ) : ℝ) -
        ((k - r : ℕ) : ℝ) * (r : ℝ) = (k : ℝ) + 1 := by
      have hc1 : ((k - r + 1 : ℕ) : ℝ) = (k : ℝ) - (r : ℝ) + 1 := by
        rw [Nat.cast_add, Nat.cast_sub hrk.le]; push_cast; ring
      have hc2 : ((k - r : ℕ) : ℝ) = (k : ℝ) - (r : ℝ) := Nat.cast_sub hrk.le
      rw [hc1, hc2]; push_cast; ring
    have hreal : (((k - r) * b : ℕ) : ℝ) ≤ (((r + 1) * a : ℕ) : ℝ) := by
      rw [Nat.cast_mul, Nat.cast_mul]
      have hle1 : ((k - r : ℕ) : ℝ) * (b : ℝ) ≤ ((k - r : ℕ) : ℝ) * ((r : ℝ) * u) :=
        mul_le_mul_of_nonneg_left hbr hkr_pos.le
      have hle2 : ((r + 1 : ℕ) : ℝ) * (((k - r + 1 : ℕ) : ℝ) * u - 1) ≤
          ((r + 1 : ℕ) : ℝ) * (a : ℝ) :=
        mul_le_mul_of_nonneg_left har.le (Nat.cast_nonneg _)
      have hr1_le : ((r + 1 : ℕ) : ℝ) ≤ (k : ℝ) := by
        exact_mod_cast (show r + 1 ≤ k by omega)
      nlinarith only [hle1, hle2, hdiff, hr1_le, huA, hk_pos]
    exact_mod_cast hreal
  have htgt2 : (k - r) * a₂ ≤ (k - (k - r) + 1) * a + k := by
    rw [hkm_kr]
    have har : ((k - r + 1 : ℕ) : ℝ) * u - 1 < (a : ℝ) := by
      linarith only [Nat.lt_floor_add_one (((k - r + 1 : ℕ) : ℝ) * u)]
    have hmul : ((k - r : ℕ) : ℝ) * (a₂ : ℝ) ≤
        ((r + 1 : ℕ) : ℝ) * ((k - r + 1 : ℕ) : ℝ) * u := by
      have h1 := mul_le_mul_of_nonneg_left ha2_le_real hkr_pos.le
      have hkr0 : ((k - r : ℕ) : ℝ) ≠ 0 := hkr_pos.ne'
      calc ((k - r : ℕ) : ℝ) * (a₂ : ℝ)
          ≤ ((k - r : ℕ) : ℝ) *
              (((r + 1 : ℕ) : ℝ) *
                (((k - r + 1 : ℕ) : ℝ) / ((k - r : ℕ) : ℝ)) * u) := h1
        _ = ((r + 1 : ℕ) : ℝ) * ((k - r + 1 : ℕ) : ℝ) * u := by field_simp
    have hr1_le : ((r + 1 : ℕ) : ℝ) ≤ (k : ℝ) := by
      exact_mod_cast (show r + 1 ≤ k by omega)
    have hle2 : ((r + 1 : ℕ) : ℝ) * (((k - r + 1 : ℕ) : ℝ) * u - 1) ≤
        ((r + 1 : ℕ) : ℝ) * (a : ℝ) :=
      mul_le_mul_of_nonneg_left har.le (Nat.cast_nonneg _)
    have hreal : (((k - r) * a₂ : ℕ) : ℝ) ≤ (((r + 1) * a + k : ℕ) : ℝ) := by
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul]
      linarith only [hmul, hle2, hr1_le]
    exact_mod_cast hreal
  have hratio2 : a₂ ≤ 8 * b := by
    have h2 : ((r + 1 : ℕ) : ℝ) ≤ 2 * (r : ℝ) := by
      exact_mod_cast (show r + 1 ≤ 2 * r by omega)
    have hbu : (r : ℝ) * u < (b : ℝ) + 1 := Nat.lt_floor_add_one _
    have hb1r : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast (show 1 ≤ b by omega)
    have hreal : (a₂ : ℝ) ≤ ((8 * b : ℕ) : ℝ) := by
      rw [Nat.cast_mul, Nat.cast_ofNat]
      have h21 : ((r + 1 : ℕ) : ℝ) * (((k - r + 1 : ℕ) : ℝ) / ((k - r : ℕ) : ℝ)) ≤
          4 * (r : ℝ) := by
        nlinarith only [h2, hkr_div_le2, Nat.cast_nonneg (α := ℝ) (r + 1)]
      have h3 := mul_le_mul_of_nonneg_right h21 hu_pos.le
      linarith only [ha2_le_real, h3, hbu, hb1r]
    exact_mod_cast hreal
  have ha2_u : (a₂ : ℝ) ≤ 4 * (k : ℝ) * u := by
    have h2 : ((r + 1 : ℕ) : ℝ) ≤ (k : ℝ) := by
      exact_mod_cast (show r + 1 ≤ k by omega)
    have h21 : ((r + 1 : ℕ) : ℝ) * (((k - r + 1 : ℕ) : ℝ) / ((k - r : ℕ) : ℝ)) ≤
        4 * (k : ℝ) := by
      nlinarith only [h2, hkr_div_le2, hk_pos, Nat.cast_nonneg (α := ℝ) (r + 1)]
    exact ha2_le_real.trans (mul_le_mul_of_nonneg_right h21 hu_pos.le)
  have hlift2 := phi_lift_and_subdivide p k (k - r) N b a₂ a hp hkp (by omega) (by omega)
    (by omega) hb_le_a2 ha2_hi (by omega) ha_hi hcur2 htgt2 hratio2
    hC_low hδ ha2_u hD_kr
  have hfrac_sum : ((k - r : ℕ) : ℝ) / ((k - r + 1 : ℕ) : ℝ) +
      (1 : ℝ) / ((k - r + 1 : ℕ) : ℝ) = 1 := by
    rw [← add_div, show ((k - r : ℕ) : ℝ) + 1 = ((k - r + 1 : ℕ) : ℝ) by push_cast; ring,
      div_self (Nat.cast_ne_zero.mpr (by omega))]
  have h1 := mul_le_mul_of_nonneg_left hlift1
    (by positivity : (0 : ℝ) ≤ ((k - r : ℕ) : ℝ) / ((k - r + 1 : ℕ) : ℝ))
  have h2 := mul_le_mul_of_nonneg_left hlift2
    (by positivity : (0 : ℝ) ≤ (1 : ℝ) / ((k - r + 1 : ℕ) : ℝ))
  set E : ℝ :=
    6 * (k : ℝ) * (Real.log C_low / Real.log (p : ℝ)) + ((k : ℝ) + 1) + 4 * (k : ℝ) * δ * u
  have herr_comb :
      (((k - r : ℕ) : ℝ) / ((k - r + 1 : ℕ) : ℝ)) * E +
        ((1 : ℝ) / ((k - r + 1 : ℕ) : ℝ)) * E ≤ E + 1 := by
    rw [← add_mul, hfrac_sum, one_mul]; linarith only []
  have hE_eq : E + 1 = 6 * (k : ℝ) * (Real.log C_low / Real.log (p : ℝ)) + ((k : ℝ) + 2) +
      4 * (k : ℝ) * δ * u := by
    dsimp only [E]; ring
  rw [hb1_eq, hb2_eq]
  have hsub_lam :
      (((k - r : ℕ) : ℝ) / ((k - r + 1 : ℕ) : ℝ)) *
          (Real.log (padicBilinearConst p k (r - 1) N a₁ b) / Real.log (p : ℝ) - lam * (N : ℝ)) +
      ((1 : ℝ) / ((k - r + 1 : ℕ) : ℝ)) *
          (Real.log (padicBilinearConst p k (k - r) N a₂ a) / Real.log (p : ℝ) - lam * (N : ℝ)) =
      (((k - r : ℕ) : ℝ) / ((k - r + 1 : ℕ) : ℝ)) *
        (Real.log (padicBilinearConst p k (r - 1) N a₁ b) / Real.log (p : ℝ)) +
      ((1 : ℝ) / ((k - r + 1 : ℕ) : ℝ)) *
        (Real.log (padicBilinearConst p k (k - r) N a₂ a) / Real.log (p : ℝ)) -
      lam * (N : ℝ) := by
    linear_combination -(lam * (N : ℝ)) * hfrac_sum
  linarith only [hPhir, h1, h2, herr_comb, hE_eq, hsub_lam]

/-! ### Section 3: Weighted `du / u^2` Contraction Step -/

/-- Weighted `du / u^2` contraction step: given an upper exponent `α₀ + δ` for `D_k` and
lower-degree bounds `D_r(p, M) ≤ C_low * p^(δ * M)` for `1 ≤ r < k`, for every sufficiently
large `N` there exists `1 ≤ m < k` with a strict exponent saving at scale `(1, 1)`. -/
theorem padicBilinearConst_contraction_step (p k N : ℕ) [NeZero p]
    (hp : p.Prime) (hk2 : 2 ≤ k) (hkp : k < p)
    {α₀ δ C₁ C_low : ℝ} (hα₀ : 0 < α₀) (hδ : 0 < δ)
    (hC₁ : 1 ≤ C₁) (hC_low : 1 ≤ C_low)
    (hδ_Hk : 8 * (k : ℝ) * (∑ r ∈ Finset.Icc 1 (k - 1), (1 : ℝ) / (r : ℝ)) * δ ≤
      α₀ / 2)
    (hδ_R : δ ≤ 1 / (4 * Real.exp (12 * (k : ℝ) / α₀)))
    (hN : 8 * (k : ℝ) * (k : ℝ) * Real.exp (12 * (k : ℝ) / α₀) ≤ (N : ℝ))
    (hDk : ∀ M : ℕ,
      padicDecouplingConst p k M ≤ C₁ * (p : ℝ) ^ ((α₀ + δ) * (M : ℝ)))
    (hD_low : ∀ r : ℕ, 1 ≤ r → r < k → ∀ M : ℕ,
      padicDecouplingConst p r M ≤ C_low * (p : ℝ) ^ (δ * (M : ℝ))) :
    ∃ m : ℕ, 1 ≤ m ∧ m < k ∧
      padicBilinearConst p k m N 1 1 ≤
        (p : ℝ) ^ (2 * (Real.log C₁ / Real.log (p : ℝ)) + (α₀ + δ) +
          2 * (∑ r ∈ Finset.Icc 1 (k - 1), (1 : ℝ) / (r : ℝ)) *
            (6 * (k : ℝ) * (Real.log C_low / Real.log (p : ℝ)) + ((k : ℝ) + 2)) + 1) *
        (p : ℝ) ^ ((α₀ - 1 / (2 * Real.exp (12 * (k : ℝ) / α₀))) * (N : ℝ)) := by
  have hk : 1 ≤ k := by omega
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hkm1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hp0 : (0 : ℝ) < (p : ℝ) := lt_trans zero_lt_one hp1
  have hlogp : 0 < Real.log (p : ℝ) := Real.log_pos hp1
  set R : ℝ := Real.exp (12 * (k : ℝ) / α₀)
  have hR_gt1 : 1 < R := Real.one_lt_exp_iff.mpr (by positivity)
  have hR_pos : 0 < R := lt_trans zero_lt_one hR_gt1
  have hlogR : Real.log R = 12 * (k : ℝ) / α₀ := Real.log_exp _
  set Hk : ℝ := ∑ r ∈ Finset.Icc 1 (k - 1), (1 : ℝ) / (r : ℝ)
  have hHk_pos : 0 < Hk := by
    have h1mem : 1 ∈ Finset.Icc 1 (k - 1) := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
    have hterm : (1 : ℝ) / ((1 : ℕ) : ℝ) ≤ Hk :=
      Finset.single_le_sum (f := fun r : ℕ ↦ (1 : ℝ) / (r : ℝ))
        (fun r _ ↦ by positivity) h1mem
    have hle : (1 : ℝ) ≤ Hk := by simpa using hterm
    linarith only [hle]
  set lam : ℝ := α₀ + δ
  have hlam0 : 0 ≤ lam := by dsimp only [lam]; linarith only [hα₀, hδ]
  set c₁ : ℝ := Real.log C₁ / Real.log (p : ℝ)
  have hc₁0 : 0 ≤ c₁ := div_nonneg (Real.log_nonneg hC₁) hlogp.le
  set c_low : ℝ := Real.log C_low / Real.log (p : ℝ)
  have hc_low0 : 0 ≤ c_low := div_nonneg (Real.log_nonneg hC_low) hlogp.le
  set C₀ : ℝ := 6 * (k : ℝ) * c_low + ((k : ℝ) + 2)
  have hC₀0 : 0 ≤ C₀ := by positivity
  set K_const : ℝ := 2 * c₁ + lam + 2 * Hk * C₀
  set β : ℝ := α₀ - 1 / (2 * R)
  have hN1 : 1 ≤ N := by
    have hk2r : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
    have hkk : (4 : ℝ) ≤ (k : ℝ) * (k : ℝ) := by nlinarith only [hk2r]
    have h1 : (1 : ℝ) ≤ (N : ℝ) := by nlinarith only [hN, hkk, hR_gt1]
    exact_mod_cast h1
  set A : ℝ := (N : ℝ) / (2 * (k : ℝ) * R)
  set B : ℝ := (N : ℝ) / (2 * (k : ℝ))
  have hA_ge : 4 * (k : ℝ) ≤ A := by
    dsimp only [A]; rw [le_div_iff₀ (by positivity)]
    linarith only [hN]
  have hA_pos : 0 < A := by linarith only [hA_ge, hk_pos]
  have hB_eq : B = R * A := by
    dsimp only [A, B]
    have hR0 : R ≠ 0 := hR_pos.ne'
    have hk0 : (k : ℝ) ≠ 0 := hk_pos.ne'
    field_simp
  have hAB : A ≤ B := by rw [hB_eq]; exact le_mul_of_one_le_left hA_pos.le hR_gt1.le
  have hB_pos : 0 < B := lt_of_lt_of_le hA_pos hAB
  let Φ : ℕ → ℕ → ℕ → ℝ := fun m a b ↦
    Real.log (padicBilinearConst p k m N a b) / Real.log (p : ℝ)
  let Δ : ℕ → ℝ := fun M ↦ Real.log (padicDecouplingConst p k M) / Real.log (p : ℝ)
  have hΔ_le : ∀ M : ℕ, Δ M ≤ c₁ + lam * (M : ℝ) := by
    intro M
    have hDpos : 0 < padicDecouplingConst p k M :=
      lt_of_lt_of_le zero_lt_one (one_le_padicDecouplingConst p k M hk)
    have h1 := Real.log_le_log hDpos (hDk M)
    rw [Real.log_mul (by linarith only [hC₁]) (Real.rpow_pos_of_pos hp0 _).ne',
      Real.log_rpow hp0] at h1
    have h2 := div_le_div_of_nonneg_right h1 hlogp.le
    have h3 : (Real.log C₁ + lam * (M : ℝ) * Real.log (p : ℝ)) / Real.log (p : ℝ) =
        c₁ + lam * (M : ℝ) := by
      dsimp only [c₁]; field_simp [hlogp.ne']
    rwa [h3] at h2
  let F : ℕ → ℝ → ℝ :=
    fun m u ↦ Φ m ⌊((k - m + 1 : ℕ) : ℝ) * u⌋₊ ⌊(m : ℝ) * u⌋₊
  let g : ℕ → ℝ → ℝ := fun m u ↦ F m u - lam * (N : ℝ)
  let cm : ℕ → ℝ := fun m ↦ ((m + 1 : ℕ) : ℝ) / (m : ℝ)
  have hcm_gt1 : ∀ m ∈ Finset.Icc 1 (k - 1), 1 < cm m := by
    intro m hm
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    dsimp only [cm]; rw [one_lt_div hm_pos]
    exact_mod_cast Nat.lt_succ_self m
  have hcm_le2 : ∀ m ∈ Finset.Icc 1 (k - 1), cm m ≤ 2 := by
    intro m hm
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    dsimp only [cm]; rw [div_le_iff₀ hm_pos]
    exact_mod_cast (show m + 1 ≤ 2 * m by omega)
  have h2kB : 2 * (k : ℝ) * B = (N : ℝ) := by
    dsimp only [B]
    have hk0 : (k : ℝ) ≠ 0 := hk_pos.ne'
    field_simp
  have hg_top : ∀ m ∈ Finset.Icc 1 (k - 1), ∀ v : ℝ,
      A ≤ v → v ≤ cm m * B → g m v ≤ c₁ := by
    intro m hm v hvA hvB
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hmk : m < k := by have := (Finset.mem_Icc.mp hm).2; omega
    have hv_upper : (k : ℝ) * v ≤ (N : ℝ) := by
      have hv2B : v ≤ 2 * B :=
        hvB.trans (mul_le_mul_of_nonneg_right (hcm_le2 m hm) hB_pos.le)
      calc (k : ℝ) * v ≤ (k : ℝ) * (2 * B) := mul_le_mul_of_nonneg_left hv2B hk_pos.le
        _ = 2 * (k : ℝ) * B := by ring
        _ = (N : ℝ) := h2kB
    have ⟨ha_lo, ha_hi, hb_lo, hb_hi⟩ :=
      contraction_scales_range k m N hm1 hmk (hA_ge.trans hvA) hv_upper
    set a := ⌊((k - m + 1 : ℕ) : ℝ) * v⌋₊
    set b := ⌊(m : ℝ) * v⌋₊
    have hpar := padicBilinearConst_le_parabolic p k m N a b hm1 hmk ha_hi hb_hi
    have hBpos : 0 < padicBilinearConst p k m N a b :=
      lt_of_lt_of_le zero_lt_one (one_le_padicBilinearConst p k m N a b hp.two_le hm1 hmk
        (by omega) (by omega) ha_hi hb_hi)
    have hDa_pos : 0 < padicDecouplingConst p k (N - a) :=
      lt_of_lt_of_le zero_lt_one (one_le_padicDecouplingConst p k (N - a) hk)
    have hDb_pos : 0 < padicDecouplingConst p k (N - b) :=
      lt_of_lt_of_le zero_lt_one (one_le_padicDecouplingConst p k (N - b) hk)
    have hlog := Real.log_le_log hBpos hpar
    set q : ℕ := k * (k + 1)
    set em : ℕ := m * (m + 1)
    have hqpos : 0 < q := Nat.mul_pos hk (Nat.succ_pos k)
    have hem_lt : em < q := Nat.mul_lt_mul'' hmk (Nat.add_lt_add_right hmk 1)
    rw [Real.log_mul (Real.rpow_pos_of_pos hDa_pos _).ne'
          (Real.rpow_pos_of_pos hDb_pos _).ne',
      Real.log_rpow hDa_pos, Real.log_rpow hDb_pos] at hlog
    have hdiv := div_le_div_of_nonneg_right hlog hlogp.le
    have hF_le : F m v ≤ ((em : ℝ) / (q : ℝ)) * Δ (N - a) +
        (((q - em : ℕ) : ℝ) / (q : ℝ)) * Δ (N - b) := by
      dsimp only [F, Φ, Δ]
      have hsplit : (((em : ℝ) / (q : ℝ)) * Real.log (padicDecouplingConst p k (N - a)) +
            (((q - em : ℕ) : ℝ) / (q : ℝ)) * Real.log (padicDecouplingConst p k (N - b))) /
            Real.log (p : ℝ) =
          ((em : ℝ) / (q : ℝ)) *
            (Real.log (padicDecouplingConst p k (N - a)) / Real.log (p : ℝ)) +
          (((q - em : ℕ) : ℝ) / (q : ℝ)) *
            (Real.log (padicDecouplingConst p k (N - b)) / Real.log (p : ℝ)) := by ring
      linarith only [hdiv, hsplit]
    have hDa_le : Δ (N - a) ≤ c₁ + lam * (N : ℝ) := by
      have h1 := hΔ_le (N - a)
      have h2 : ((N - a : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.sub_le N a
      have h3 := mul_le_mul_of_nonneg_left h2 hlam0
      linarith only [h1, h3]
    have hDb_le : Δ (N - b) ≤ c₁ + lam * (N : ℝ) := by
      have h1 := hΔ_le (N - b)
      have h2 : ((N - b : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.sub_le N b
      have h3 := mul_le_mul_of_nonneg_left h2 hlam0
      linarith only [h1, h3]
    have hsum1 : (em : ℝ) / (q : ℝ) + ((q - em : ℕ) : ℝ) / (q : ℝ) = 1 := by
      rw [← add_div, ← Nat.cast_add, Nat.add_sub_of_le hem_lt.le,
        div_self (Nat.cast_ne_zero.mpr hqpos.ne')]
    have hconv : ((em : ℝ) / (q : ℝ)) * Δ (N - a) +
        (((q - em : ℕ) : ℝ) / (q : ℝ)) * Δ (N - b) ≤ c₁ + lam * (N : ℝ) := by
      calc _ ≤ ((em : ℝ) / (q : ℝ)) * (c₁ + lam * (N : ℝ)) +
            (((q - em : ℕ) : ℝ) / (q : ℝ)) * (c₁ + lam * (N : ℝ)) :=
            add_le_add (mul_le_mul_of_nonneg_left hDa_le (by positivity))
              (mul_le_mul_of_nonneg_left hDb_le (by positivity))
        _ = ((em : ℝ) / (q : ℝ) + ((q - em : ℕ) : ℝ) / (q : ℝ)) *
            (c₁ + lam * (N : ℝ)) := by ring
        _ = c₁ + lam * (N : ℝ) := by rw [hsum1, one_mul]
    dsimp only [g]; linarith only [hF_le, hconv]
  have hg_int : ∀ m : ℕ, ∀ x y : ℝ, 0 < x → x ≤ y →
      IntervalIntegrable (fun u : ℝ ↦ g m u / u ^ 2) volume x y := by
    intro m x y hx hxy
    exact intervalIntegrable_floor_pair_div_sq
      (fun pr ↦ Φ m pr.1 pr.2 - lam * (N : ℝ))
      ((k - m + 1 : ℕ) : ℝ) (m : ℝ) (Nat.cast_nonneg _) (Nat.cast_nonneg _) hx hxy
  have hg_comp_int : ∀ m ∈ Finset.Icc 1 (k - 1),
      IntervalIntegrable (fun u : ℝ ↦ g m (cm m * u) / u ^ 2) volume A B := by
    intro m hm
    have hcm0 : 0 ≤ cm m := (lt_trans zero_lt_one (hcm_gt1 m hm)).le
    have hEq : (fun u : ℝ ↦ g m (cm m * u) / u ^ 2) =
        fun u : ℝ ↦
          (Φ m ⌊(((k - m + 1 : ℕ) : ℝ) * cm m) * u⌋₊ ⌊((m : ℝ) * cm m) * u⌋₊ -
            lam * (N : ℝ)) / u ^ 2 := by
      ext u; dsimp only [g, F]; rw [mul_assoc, mul_assoc]
    rw [hEq]
    exact intervalIntegrable_floor_pair_div_sq
      (fun pr ↦ Φ m pr.1 pr.2 - lam * (N : ℝ))
      (((k - m + 1 : ℕ) : ℝ) * cm m) ((m : ℝ) * cm m)
      (mul_nonneg (Nat.cast_nonneg _) hcm0) (mul_nonneg (Nat.cast_nonneg _) hcm0) hA_pos hAB
  have hΔ_int : IntervalIntegrable
      (fun u : ℝ ↦ (Δ (N - ⌊u⌋₊) - lam * (N : ℝ)) / u ^ 2) volume A B := by
    have hEq : (fun u : ℝ ↦ (Δ (N - ⌊u⌋₊) - lam * (N : ℝ)) / u ^ 2) =
        fun u : ℝ ↦ (Δ (N - ⌊(1 : ℝ) * u⌋₊) - lam * (N : ℝ)) / u ^ 2 := by
      ext u; simp
    rw [hEq]
    exact intervalIntegrable_floor_pair_div_sq
      (fun pr ↦ Δ (N - pr.1) - lam * (N : ℝ)) 1 0 zero_le_one le_rfl hA_pos hAB
  have h1_div_sq_int : ∀ x y : ℝ, 0 < x → x ≤ y →
      IntervalIntegrable (fun u : ℝ ↦ (1 : ℝ) / u ^ 2) volume x y := by
    intro x y hx hxy
    exact intervalIntegrable_floor_pair_div_sq (fun _ ↦ 1) 0 0 le_rfl le_rfl hx hxy
  have h1_div_int : IntervalIntegrable (fun u : ℝ ↦ (1 : ℝ) / u) volume A B := by
    have hcont : ContinuousOn (fun u : ℝ ↦ (1 : ℝ) / u) (Set.uIcc A B) := by
      rw [Set.uIcc_of_le hAB]
      exact continuousOn_const.div continuousOn_id
        (fun u hu ↦ (lt_of_lt_of_le hA_pos hu.1).ne')
    exact hcont.intervalIntegrable
  have herr_eq : (fun u : ℝ ↦ (C₀ + 4 * (k : ℝ) * δ * u) / u ^ 2) =
      fun u : ℝ ↦ C₀ * ((1 : ℝ) / u ^ 2) + (4 * (k : ℝ) * δ) * ((1 : ℝ) / u) := by
    ext u
    by_cases hu : u = 0
    · subst hu; simp
    · field_simp
  have herr_int : IntervalIntegrable
      (fun u : ℝ ↦ (C₀ + 4 * (k : ℝ) * δ * u) / u ^ 2) volume A B := by
    rw [herr_eq]
    exact ((h1_div_sq_int A B hA_pos hAB).const_mul C₀).add
      (h1_div_int.const_mul (4 * (k : ℝ) * δ))
  let I : ℕ → ℝ → ℝ → ℝ := fun m x y ↦ ∫ u in x..y, g m u / u ^ 2
  have hcomp_split : ∀ m ∈ Finset.Icc 1 (k - 1),
      ∫ u in A..B, g m (cm m * u) / u ^ 2 =
        cm m * (I m A B + I m B (cm m * B) - I m A (cm m * A)) := by
    intro m hm
    have hcm_pos : 0 < cm m := lt_trans zero_lt_one (hcm_gt1 m hm)
    rw [integral_comp_mul_div_sq (g m) hcm_pos]
    congr 1
    have hAcm : A ≤ cm m * A := le_mul_of_one_le_left hA_pos.le (hcm_gt1 m hm).le
    have hBcm : B ≤ cm m * B := le_mul_of_one_le_left hB_pos.le (hcm_gt1 m hm).le
    have h1 : I m A (cm m * A) + I m (cm m * A) (cm m * B) = I m A (cm m * B) :=
      intervalIntegral.integral_add_adjacent_intervals
        (hg_int m A (cm m * A) hA_pos hAcm)
        (hg_int m (cm m * A) (cm m * B) (mul_pos hcm_pos hA_pos)
          (mul_le_mul_of_nonneg_left hAB hcm_pos.le))
    have h2 : I m A B + I m B (cm m * B) = I m A (cm m * B) :=
      intervalIntegral.integral_add_adjacent_intervals
        (hg_int m A B hA_pos hAB)
        (hg_int m B (cm m * B) hB_pos hBcm)
    dsimp only [I] at h1 h2 ⊢; linarith only [h1, h2]
  have hI1_le : I 1 A B ≤
      (((k - 1 : ℕ) : ℝ) / (k : ℝ)) *
          (∫ u in A..B, (Δ (N - ⌊u⌋₊) - lam * (N : ℝ)) / u ^ 2) +
      ((1 : ℝ) / (k : ℝ)) *
          (cm (k - 1) * (I (k - 1) A B + I (k - 1) B (cm (k - 1) * B) -
            I (k - 1) A (cm (k - 1) * A))) +
      ∫ u in A..B, (C₀ + 4 * (k : ℝ) * δ * u) / u ^ 2 := by
    have hk1mem : k - 1 ∈ Finset.Icc 1 (k - 1) := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
    have hrhs_int : IntervalIntegrable
        (fun u : ℝ ↦
          (((k - 1 : ℕ) : ℝ) / (k : ℝ)) * ((Δ (N - ⌊u⌋₊) - lam * (N : ℝ)) / u ^ 2) +
          ((1 : ℝ) / (k : ℝ)) * (g (k - 1) (cm (k - 1) * u) / u ^ 2) +
          (C₀ + 4 * (k : ℝ) * δ * u) / u ^ 2) volume A B :=
      ((hΔ_int.const_mul _).add ((hg_comp_int (k - 1) hk1mem).const_mul _)).add herr_int
    have hmono := intervalIntegral.integral_mono_on hAB (hg_int 1 A B hA_pos hAB) hrhs_int
      fun u hu ↦ by
        have h2ku : 2 * (k : ℝ) * u ≤ (N : ℝ) :=
          (mul_le_mul_of_nonneg_left hu.2 (by positivity)).trans_eq h2kB
        have hle : g 1 u ≤
            (((k - 1 : ℕ) : ℝ) / (k : ℝ)) * (Δ (N - ⌊u⌋₊) - lam * (N : ℝ)) +
            ((1 : ℝ) / (k : ℝ)) * g (k - 1) (cm (k - 1) * u) +
            (C₀ + 4 * (k : ℝ) * δ * u) := by
          dsimp only [g, F, Φ, Δ, cm, C₀, c_low]
          exact contraction_rec_one p k N hp hk2 hkp hC_low hδ.le (hA_ge.trans hu.1)
            h2ku (hD_low (k - 1) (by omega) (by omega))
        have hu2 : 0 < u ^ 2 := pow_pos (lt_of_lt_of_le hA_pos hu.1) 2
        calc g 1 u / u ^ 2
            ≤ ((((k - 1 : ℕ) : ℝ) / (k : ℝ)) * (Δ (N - ⌊u⌋₊) - lam * (N : ℝ)) +
                ((1 : ℝ) / (k : ℝ)) * g (k - 1) (cm (k - 1) * u) +
                (C₀ + 4 * (k : ℝ) * δ * u)) / u ^ 2 :=
              div_le_div_of_nonneg_right hle hu2.le
          _ = (((k - 1 : ℕ) : ℝ) / (k : ℝ)) *
                ((Δ (N - ⌊u⌋₊) - lam * (N : ℝ)) / u ^ 2) +
              ((1 : ℝ) / (k : ℝ)) * (g (k - 1) (cm (k - 1) * u) / u ^ 2) +
              (C₀ + 4 * (k : ℝ) * δ * u) / u ^ 2 := by ring
    rw [intervalIntegral.integral_add
          ((hΔ_int.const_mul _).add ((hg_comp_int (k - 1) hk1mem).const_mul _)) herr_int,
        intervalIntegral.integral_add (hΔ_int.const_mul _)
          ((hg_comp_int (k - 1) hk1mem).const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        hcomp_split (k - 1) hk1mem] at hmono
    exact hmono
  have hIr_le : ∀ r ∈ Finset.Icc 2 (k - 1), I r A B ≤
      (((k - r : ℕ) : ℝ) / ((k - r + 1 : ℕ) : ℝ)) *
          (cm (r - 1) * (I (r - 1) A B + I (r - 1) B (cm (r - 1) * B) -
            I (r - 1) A (cm (r - 1) * A))) +
      ((1 : ℝ) / ((k - r + 1 : ℕ) : ℝ)) *
          (cm (k - r) * (I (k - r) A B + I (k - r) B (cm (k - r) * B) -
            I (k - r) A (cm (k - r) * A))) +
      ∫ u in A..B, (C₀ + 4 * (k : ℝ) * δ * u) / u ^ 2 := by
    intro r hr
    have hr2 : 2 ≤ r := (Finset.mem_Icc.mp hr).1
    have hrk1 : r ≤ k - 1 := (Finset.mem_Icc.mp hr).2
    have hr1mem : r - 1 ∈ Finset.Icc 1 (k - 1) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hkrmem : k - r ∈ Finset.Icc 1 (k - 1) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hrhs_int : IntervalIntegrable
        (fun u : ℝ ↦
          (((k - r : ℕ) : ℝ) / ((k - r + 1 : ℕ) : ℝ)) *
              (g (r - 1) (cm (r - 1) * u) / u ^ 2) +
          ((1 : ℝ) / ((k - r + 1 : ℕ) : ℝ)) * (g (k - r) (cm (k - r) * u) / u ^ 2) +
          (C₀ + 4 * (k : ℝ) * δ * u) / u ^ 2) volume A B :=
      (((hg_comp_int (r - 1) hr1mem).const_mul _).add
        ((hg_comp_int (k - r) hkrmem).const_mul _)).add herr_int
    have hmono := intervalIntegral.integral_mono_on hAB (hg_int r A B hA_pos hAB) hrhs_int
      fun u hu ↦ by
        have h2ku : 2 * (k : ℝ) * u ≤ (N : ℝ) :=
          (mul_le_mul_of_nonneg_left hu.2 (by positivity)).trans_eq h2kB
        have hle : g r u ≤
            (((k - r : ℕ) : ℝ) / ((k - r + 1 : ℕ) : ℝ)) * g (r - 1) (cm (r - 1) * u) +
            ((1 : ℝ) / ((k - r + 1 : ℕ) : ℝ)) * g (k - r) (cm (k - r) * u) +
            (C₀ + 4 * (k : ℝ) * δ * u) := by
          dsimp only [g, F, Φ, cm, C₀, c_low]
          exact contraction_rec_ge2 p k r N hp hk2 hkp hr2 (by omega) hC_low hδ.le
            (hA_ge.trans hu.1) h2ku
            (hD_low (r - 1) (by omega) (by omega)) (hD_low (k - r) (by omega) (by omega))
        have hu2 : 0 < u ^ 2 := pow_pos (lt_of_lt_of_le hA_pos hu.1) 2
        calc g r u / u ^ 2
            ≤ ((((k - r : ℕ) : ℝ) / ((k - r + 1 : ℕ) : ℝ)) *
                  g (r - 1) (cm (r - 1) * u) +
                ((1 : ℝ) / ((k - r + 1 : ℕ) : ℝ)) * g (k - r) (cm (k - r) * u) +
                (C₀ + 4 * (k : ℝ) * δ * u)) / u ^ 2 :=
              div_le_div_of_nonneg_right hle hu2.le
          _ = (((k - r : ℕ) : ℝ) / ((k - r + 1 : ℕ) : ℝ)) *
                (g (r - 1) (cm (r - 1) * u) / u ^ 2) +
              ((1 : ℝ) / ((k - r + 1 : ℕ) : ℝ)) * (g (k - r) (cm (k - r) * u) / u ^ 2) +
              (C₀ + 4 * (k : ℝ) * δ * u) / u ^ 2 := by ring
    rw [intervalIntegral.integral_add
          (((hg_comp_int (r - 1) hr1mem).const_mul _).add
            ((hg_comp_int (k - r) hkrmem).const_mul _)) herr_int,
        intervalIntegral.integral_add ((hg_comp_int (r - 1) hr1mem).const_mul _)
          ((hg_comp_int (k - r) hkrmem).const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        hcomp_split (r - 1) hr1mem, hcomp_split (k - r) hkrmem] at hmono
    exact hmono
  -- Weighted sum and interior cancellation
  let ψ : ℕ → ℝ := fun m ↦ I m A B + I m B (cm m * B) - I m A (cm m * A)
  have hbot_le :
      ∑ m ∈ Finset.Icc 1 (k - 1), (1 : ℝ) / (m : ℝ) * I m A (cm m * A) ≤
        ∑ m ∈ Finset.Icc 1 (k - 1), (1 : ℝ) / (m : ℝ) * I m B (cm m * B) +
        (((k - 1 : ℕ) : ℝ) / (k : ℝ)) *
          (∫ u in A..B, (Δ (N - ⌊u⌋₊) - lam * (N : ℝ)) / u ^ 2) +
        Hk * ∫ u in A..B, (C₀ + 4 * (k : ℝ) * δ * u) / u ^ 2 := by
    have hIcc1 : Finset.Icc 1 (k - 1) = insert 1 (Finset.Icc 2 (k - 1)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hLHS_split :
        ∑ m ∈ Finset.Icc 1 (k - 1), (1 : ℝ) / (m : ℝ) * I m A B =
          I 1 A B + ∑ r ∈ Finset.Icc 2 (k - 1), (1 : ℝ) / (r : ℝ) * I r A B := by
      rw [hIcc1, Finset.sum_insert (by simp)]; simp
    have hHk_split : Hk = 1 + ∑ r ∈ Finset.Icc 2 (k - 1), (1 : ℝ) / (r : ℝ) := by
      dsimp only [Hk]; rw [hIcc1, Finset.sum_insert (by simp)]; simp
    have hsum_ge2 :
        ∑ r ∈ Finset.Icc 2 (k - 1), (1 : ℝ) / (r : ℝ) * I r A B ≤
          (∑ r ∈ Finset.Icc 2 (k - 1), (1 : ℝ) / (r : ℝ) *
            ((((k - r : ℕ) : ℝ) / ((k - r + 1 : ℕ) : ℝ)) * (cm (r - 1) * ψ (r - 1)) +
             ((1 : ℝ) / ((k - r + 1 : ℕ) : ℝ)) * (cm (k - r) * ψ (k - r)))) +
          (∑ r ∈ Finset.Icc 2 (k - 1), (1 : ℝ) / (r : ℝ)) *
            ∫ u in A..B, (C₀ + 4 * (k : ℝ) * δ * u) / u ^ 2 := by
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun r hr ↦ ?_
      have h1 := mul_le_mul_of_nonneg_left (hIr_le r hr)
        (by positivity : (0 : ℝ) ≤ (1 : ℝ) / (r : ℝ))
      dsimp only [ψ]; linarith only [h1]
    have hcancel := weighted_recurrence_sum_eq k hk2 ψ
    have hcm_k1 : cm (k - 1) = (k : ℝ) / ((k - 1 : ℕ) : ℝ) := by
      dsimp only [cm]
      rw [show ((k - 1 + 1 : ℕ) : ℝ) = (k : ℝ) by exact_mod_cast Nat.sub_add_cancel hk]
    have hcm_r1 : ∀ r ∈ Finset.Icc 2 (k - 1),
        cm (r - 1) = (r : ℝ) / ((r - 1 : ℕ) : ℝ) := by
      intro r hr
      have hr2 : 2 ≤ r := (Finset.mem_Icc.mp hr).1
      dsimp only [cm]
      rw [show ((r - 1 + 1 : ℕ) : ℝ) = (r : ℝ) by
        exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ r)]
    have hsum_eq :
        (1 : ℝ) / (k : ℝ) * (cm (k - 1) * ψ (k - 1)) +
        ∑ r ∈ Finset.Icc 2 (k - 1), (1 : ℝ) / (r : ℝ) *
          ((((k - r : ℕ) : ℝ) / ((k - r + 1 : ℕ) : ℝ)) * (cm (r - 1) * ψ (r - 1)) +
           ((1 : ℝ) / ((k - r + 1 : ℕ) : ℝ)) * (cm (k - r) * ψ (k - r))) =
        ∑ m ∈ Finset.Icc 1 (k - 1), (1 : ℝ) / (m : ℝ) * ψ m := by
      rw [← hcancel, hcm_k1]
      congr 1
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      rw [hcm_r1 r hr]
    have hψ_split :
        ∑ m ∈ Finset.Icc 1 (k - 1), (1 : ℝ) / (m : ℝ) * ψ m =
          (∑ m ∈ Finset.Icc 1 (k - 1), (1 : ℝ) / (m : ℝ) * I m A B) +
          (∑ m ∈ Finset.Icc 1 (k - 1), (1 : ℝ) / (m : ℝ) * I m B (cm m * B)) -
          (∑ m ∈ Finset.Icc 1 (k - 1), (1 : ℝ) / (m : ℝ) * I m A (cm m * A)) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      dsimp only [ψ]; ring
    dsimp only [ψ] at hI1_le hsum_eq hψ_split hsum_ge2
    have hHk_mul : Hk * ∫ u in A..B, (C₀ + 4 * (k : ℝ) * δ * u) / u ^ 2 =
        (∫ u in A..B, (C₀ + 4 * (k : ℝ) * δ * u) / u ^ 2) +
        (∑ r ∈ Finset.Icc 2 (k - 1), (1 : ℝ) / (r : ℝ)) *
          ∫ u in A..B, (C₀ + 4 * (k : ℝ) * δ * u) / u ^ 2 := by
      rw [hHk_split]; ring
    linarith only [hLHS_split, hI1_le, hsum_ge2, hsum_eq, hψ_split, hHk_mul]
  have hinv_int : ∫ u in A..B, (1 : ℝ) / u = Real.log R := by
    have hne : ∀ u ∈ Set.uIcc A B, u ≠ 0 := by
      intro u hu; rw [Set.uIcc_of_le hAB] at hu; exact (lt_of_lt_of_le hA_pos hu.1).ne'
    have hderiv : ∀ u ∈ Set.uIcc A B, HasDerivAt Real.log ((1 : ℝ) / u) u := by
      intro u hu; have h := Real.hasDerivAt_log (hne u hu); rwa [← one_div] at h
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv h1_div_int,
      ← Real.log_div hB_pos.ne' hA_pos.ne', hB_eq, mul_div_cancel_right₀ R hA_pos.ne']
  have htop_bound :
      ∑ m ∈ Finset.Icc 1 (k - 1), (1 : ℝ) / (m : ℝ) * I m B (cm m * B) ≤
        c₁ * (((k - 1 : ℕ) : ℝ) / (k : ℝ)) / A := by
    have hterm : ∀ m ∈ Finset.Icc 1 (k - 1),
        I m B (cm m * B) ≤ c₁ / (B * ((m : ℝ) + 1)) := by
      intro m hm
      have hBcm : B ≤ cm m * B := le_mul_of_one_le_left hB_pos.le (hcm_gt1 m hm).le
      have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
      have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hmono := intervalIntegral.integral_mono_on hBcm
        (hg_int m B (cm m * B) hB_pos hBcm)
        ((h1_div_sq_int B (cm m * B) hB_pos hBcm).const_mul c₁)
        fun v hv ↦ by
          have hgv := hg_top m hm v (hAB.trans hv.1) hv.2
          have hv2 : 0 < v ^ 2 := pow_pos (lt_of_lt_of_le hB_pos hv.1) 2
          calc g m v / v ^ 2 ≤ c₁ / v ^ 2 := div_le_div_of_nonneg_right hgv hv2.le
            _ = c₁ * (1 / v ^ 2) := by ring
      rw [intervalIntegral.integral_const_mul, integral_one_div_sq hB_pos hBcm] at hmono
      refine hmono.trans_eq ?_
      dsimp only [cm]; push_cast
      have hB0 : B ≠ 0 := hB_pos.ne'
      have hm10 : (m : ℝ) + 1 ≠ 0 := by positivity
      field_simp; ring
    calc ∑ m ∈ Finset.Icc 1 (k - 1), (1 : ℝ) / (m : ℝ) * I m B (cm m * B)
        ≤ ∑ m ∈ Finset.Icc 1 (k - 1),
            (1 : ℝ) / (m : ℝ) * (c₁ / (B * ((m : ℝ) + 1))) :=
          Finset.sum_le_sum fun m hm ↦ mul_le_mul_of_nonneg_left (hterm m hm) (by positivity)
      _ = (c₁ / B) *
            ∑ m ∈ Finset.Icc 1 (k - 1), (1 : ℝ) / ((m : ℝ) * ((m : ℝ) + 1)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ ↦ by simp only [div_eq_mul_inv, mul_inv]; ring
      _ = c₁ * (((k - 1 : ℕ) : ℝ) / (k : ℝ)) / B := by rw [sum_inv_mul_succ k hk2]; ring
      _ ≤ c₁ * (((k - 1 : ℕ) : ℝ) / (k : ℝ)) / A :=
          div_le_div_of_nonneg_left (by positivity) hA_pos hAB
  have hsaving_bound :
      ∫ u in A..B, (Δ (N - ⌊u⌋₊) - lam * (N : ℝ)) / u ^ 2 ≤
        (c₁ + lam) / A - lam * Real.log R := by
    have hrhs_int : IntervalIntegrable
        (fun u : ℝ ↦ (c₁ + lam) * ((1 : ℝ) / u ^ 2) - lam * ((1 : ℝ) / u)) volume A B :=
      ((h1_div_sq_int A B hA_pos hAB).const_mul (c₁ + lam)).sub (h1_div_int.const_mul lam)
    have hmono := intervalIntegral.integral_mono_on hAB hΔ_int hrhs_int fun u hu ↦ by
      have hu_pos : 0 < u := lt_of_lt_of_le hA_pos hu.1
      have hu2 : 0 < u ^ 2 := pow_pos hu_pos 2
      have hfloor_le_N : ⌊u⌋₊ ≤ N := by
        refine Nat.floor_le_of_le ?_
        have hk2r : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
        have hB_le_N : B ≤ (N : ℝ) := by
          dsimp only [B]; exact div_le_self (Nat.cast_nonneg N) (by linarith only [hk2r])
        exact hu.2.trans hB_le_N
      have hfloor_gt : u - 1 < (⌊u⌋₊ : ℝ) := by linarith only [Nat.lt_floor_add_one u]
      have hsub_le : ((N - ⌊u⌋₊ : ℕ) : ℝ) ≤ (N : ℝ) - u + 1 := by
        rw [Nat.cast_sub hfloor_le_N]; linarith only [hfloor_gt]
      have hΔu : Δ (N - ⌊u⌋₊) - lam * (N : ℝ) ≤ (c₁ + lam) - lam * u := by
        have h1 := hΔ_le (N - ⌊u⌋₊)
        have h2 := mul_le_mul_of_nonneg_left hsub_le hlam0
        linarith only [h1, h2]
      calc (Δ (N - ⌊u⌋₊) - lam * (N : ℝ)) / u ^ 2
          ≤ ((c₁ + lam) - lam * u) / u ^ 2 := div_le_div_of_nonneg_right hΔu hu2.le
        _ = (c₁ + lam) * ((1 : ℝ) / u ^ 2) - lam * ((1 : ℝ) / u) := by
            have hu0 : u ≠ 0 := hu_pos.ne'
            field_simp
    rw [intervalIntegral.integral_sub ((h1_div_sq_int A B hA_pos hAB).const_mul _)
          (h1_div_int.const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        integral_one_div_sq hA_pos hAB, hinv_int] at hmono
    have h1B : 0 ≤ (c₁ + lam) * (1 / B) := by positivity
    have hsplit : (c₁ + lam) * (1 / A - 1 / B) - lam * Real.log R =
        (c₁ + lam) / A - lam * Real.log R - (c₁ + lam) * (1 / B) := by ring
    linarith only [hmono, h1B, hsplit]
  have herr_bound :
      ∫ u in A..B, (C₀ + 4 * (k : ℝ) * δ * u) / u ^ 2 ≤
        C₀ / A + 4 * (k : ℝ) * δ * Real.log R := by
    rw [herr_eq, intervalIntegral.integral_add ((h1_div_sq_int A B hA_pos hAB).const_mul _)
          (h1_div_int.const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        integral_one_div_sq hA_pos hAB, hinv_int]
    have hC0B : 0 ≤ C₀ * (1 / B) := by positivity
    have hsplit : C₀ * (1 / A - 1 / B) + 4 * (k : ℝ) * δ * Real.log R =
        C₀ / A + 4 * (k : ℝ) * δ * Real.log R - C₀ * (1 / B) := by ring
    linarith only [hC0B, hsplit]
  let W : ℝ := (((k - 1 : ℕ) : ℝ) / (k : ℝ)) / A
  have hW_pos : 0 < W := by positivity
  have hW_eq : ∑ m ∈ Finset.Icc 1 (k - 1),
        (1 : ℝ) / (m : ℝ) * (∫ v in A..(cm m * A), (1 : ℝ) / v ^ 2) = W := by
    have hterm : ∀ m ∈ Finset.Icc 1 (k - 1),
        (1 : ℝ) / (m : ℝ) * (∫ v in A..(cm m * A), (1 : ℝ) / v ^ 2) =
          (1 / A) * ((1 : ℝ) / ((m : ℝ) * ((m : ℝ) + 1))) := by
      intro m hm
      have hAcm : A ≤ cm m * A := le_mul_of_one_le_left hA_pos.le (hcm_gt1 m hm).le
      rw [integral_one_div_sq hA_pos hAcm]
      dsimp only [cm]; push_cast
      have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
      have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hm10 : (m : ℝ) + 1 ≠ 0 := by positivity
      have hA0 : A ≠ 0 := hA_pos.ne'
      field_simp; ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, sum_inv_mul_succ k hk2]
    dsimp only [W]; ring
  have hRHS_le :
      ∑ m ∈ Finset.Icc 1 (k - 1), (1 : ℝ) / (m : ℝ) * I m A (cm m * A) ≤
        (K_const - 6 * (k : ℝ) * A) * W := by
    have hfrac_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) / (k : ℝ) := by positivity
    have hfrac_ge_half : (1 : ℝ) / 2 ≤ ((k - 1 : ℕ) : ℝ) / (k : ℝ) := by
      rw [div_le_div_iff₀ (by norm_num) hk_pos]
      exact_mod_cast (show 1 * k ≤ (k - 1) * 2 by omega)
    have hstep1 := hbot_le.trans (add_le_add
      (add_le_add htop_bound (mul_le_mul_of_nonneg_left hsaving_bound hfrac_pos.le))
      (mul_le_mul_of_nonneg_left herr_bound hHk_pos.le))
    refine hstep1.trans ?_
    have hHk_C0 : Hk * (C₀ / A) ≤ 2 * Hk * C₀ * W := by
      have h1 : (1 : ℝ) ≤ 2 * (((k - 1 : ℕ) : ℝ) / (k : ℝ)) := by
        linarith only [hfrac_ge_half]
      have h2 : Hk * (C₀ / A) = (Hk * C₀) * (1 / A) := by ring
      have h3 : 2 * Hk * C₀ * W =
          (Hk * C₀) * (2 * (((k - 1 : ℕ) : ℝ) / (k : ℝ))) * (1 / A) := by
        dsimp only [W]; ring
      rw [h2, h3]
      have hHC0 : 0 ≤ Hk * C₀ := mul_nonneg hHk_pos.le hC₀0
      have hA1 : 0 ≤ (1 : ℝ) / A := by positivity
      exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hHC0 h1) hA1
    have hlog_comb :
        (((k - 1 : ℕ) : ℝ) / (k : ℝ)) * (-lam * Real.log R) +
          Hk * (4 * (k : ℝ) * δ * Real.log R) ≤
        (-6 * (k : ℝ) * A) * W := by
      have hlogR0 : 0 ≤ Real.log R := by rw [hlogR]; positivity
      have h1 : Hk * (4 * (k : ℝ) * δ * Real.log R) ≤
          (((k - 1 : ℕ) : ℝ) / (k : ℝ)) * ((α₀ / 2) * Real.log R) := by
        have ha : Hk * (4 * (k : ℝ) * δ) ≤ (1 / 2) * (α₀ / 2) := by
          have heq : 8 * (k : ℝ) * Hk * δ = 2 * (Hk * (4 * (k : ℝ) * δ)) := by ring
          linarith only [hδ_Hk, heq]
        have hb : (1 / 2) * (α₀ / 2) ≤ (((k - 1 : ℕ) : ℝ) / (k : ℝ)) * (α₀ / 2) :=
          mul_le_mul_of_nonneg_right hfrac_ge_half (by positivity)
        have hc := mul_le_mul_of_nonneg_right (ha.trans hb) hlogR0
        have heq1 : Hk * (4 * (k : ℝ) * δ) * Real.log R =
            Hk * (4 * (k : ℝ) * δ * Real.log R) := by ring
        have heq2 : (((k - 1 : ℕ) : ℝ) / (k : ℝ)) * (α₀ / 2) * Real.log R =
            (((k - 1 : ℕ) : ℝ) / (k : ℝ)) * ((α₀ / 2) * Real.log R) := by ring
        linarith only [hc, heq1, heq2]
      have h2 : (((k - 1 : ℕ) : ℝ) / (k : ℝ)) * (-lam * Real.log R) +
          (((k - 1 : ℕ) : ℝ) / (k : ℝ)) * ((α₀ / 2) * Real.log R) ≤
          (((k - 1 : ℕ) : ℝ) / (k : ℝ)) * (-(α₀ / 2) * Real.log R) := by
        have hcoef : -lam + α₀ / 2 ≤ -(α₀ / 2) := by
          dsimp only [lam]; linarith only [hδ]
        have hmul := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hcoef hfrac_pos.le) hlogR0
        have heq1 : (((k - 1 : ℕ) : ℝ) / (k : ℝ)) * (-lam + α₀ / 2) * Real.log R =
            (((k - 1 : ℕ) : ℝ) / (k : ℝ)) * (-lam * Real.log R) +
            (((k - 1 : ℕ) : ℝ) / (k : ℝ)) * ((α₀ / 2) * Real.log R) := by ring
        have heq2 : (((k - 1 : ℕ) : ℝ) / (k : ℝ)) * (-(α₀ / 2)) * Real.log R =
            (((k - 1 : ℕ) : ℝ) / (k : ℝ)) * (-(α₀ / 2) * Real.log R) := by ring
        linarith only [hmul, heq1, heq2]
      have h3 : (((k - 1 : ℕ) : ℝ) / (k : ℝ)) * (-(α₀ / 2) * Real.log R) =
          (-6 * (k : ℝ) * A) * W := by
        rw [hlogR]; dsimp only [W]
        have hα0 : α₀ ≠ 0 := hα₀.ne'
        have hA0 : A ≠ 0 := hA_pos.ne'
        field_simp; ring
      linarith only [h1, h2, h3]
    have htop_sav :
        c₁ * (((k - 1 : ℕ) : ℝ) / (k : ℝ)) / A +
          (((k - 1 : ℕ) : ℝ) / (k : ℝ)) * ((c₁ + lam) / A) =
        (2 * c₁ + lam) * W := by
      dsimp only [W]; ring
    have hexpand :
        c₁ * (((k - 1 : ℕ) : ℝ) / (k : ℝ)) / A +
          (((k - 1 : ℕ) : ℝ) / (k : ℝ)) * ((c₁ + lam) / A - lam * Real.log R) +
          Hk * (C₀ / A + 4 * (k : ℝ) * δ * Real.log R) =
        (c₁ * (((k - 1 : ℕ) : ℝ) / (k : ℝ)) / A +
          (((k - 1 : ℕ) : ℝ) / (k : ℝ)) * ((c₁ + lam) / A)) +
        ((((k - 1 : ℕ) : ℝ) / (k : ℝ)) * (-lam * Real.log R) +
          Hk * (4 * (k : ℝ) * δ * Real.log R)) +
        Hk * (C₀ / A) := by ring
    have hrhs_eq : (K_const - 6 * (k : ℝ) * A) * W =
        (2 * c₁ + lam) * W + (-6 * (k : ℝ) * A) * W + 2 * Hk * C₀ * W := by
      dsimp only [K_const]; ring
    linarith only [hexpand, htop_sav, hlog_comb, hHk_C0, hrhs_eq]
  have hexists_pt : ∃ m ∈ Finset.Icc 1 (k - 1), ∃ u ∈ Set.Icc A (cm m * A),
      g m u ≤ K_const - 6 * (k : ℝ) * A + 1 := by
    by_contra hall
    push Not at hall
    have hge : (K_const - 6 * (k : ℝ) * A + 1) * W ≤
        ∑ m ∈ Finset.Icc 1 (k - 1), (1 : ℝ) / (m : ℝ) * I m A (cm m * A) := by
      rw [← hW_eq, Finset.mul_sum]
      refine Finset.sum_le_sum fun m hm ↦ ?_
      have hAcm : A ≤ cm m * A := le_mul_of_one_le_left hA_pos.le (hcm_gt1 m hm).le
      rw [mul_left_comm]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on hAcm
        ((h1_div_sq_int A (cm m * A) hA_pos hAcm).const_mul _)
        (hg_int m A (cm m * A) hA_pos hAcm) fun u hu ↦ ?_
      have hu2 : 0 < u ^ 2 := pow_pos (lt_of_lt_of_le hA_pos hu.1) 2
      calc (K_const - 6 * (k : ℝ) * A + 1) * (1 / u ^ 2)
          = (K_const - 6 * (k : ℝ) * A + 1) / u ^ 2 := by ring
        _ ≤ g m u / u ^ 2 := div_le_div_of_nonneg_right (hall m hm u hu).le hu2.le
    have hlt := mul_lt_mul_of_pos_right
      (by linarith only [] : K_const - 6 * (k : ℝ) * A < K_const - 6 * (k : ℝ) * A + 1)
      hW_pos
    linarith only [hRHS_le, hge, hlt]
  obtain ⟨m, hm, u, hu, hgu⟩ := hexists_pt
  have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
  have hmk : m < k := by have := (Finset.mem_Icc.mp hm).2; omega
  have hu_le_2A : u ≤ 2 * A :=
    hu.2.trans (mul_le_mul_of_nonneg_right (hcm_le2 m hm) hA_pos.le)
  have hu_upper : (k : ℝ) * u ≤ (N : ℝ) := by
    have hu2B : u ≤ 2 * B := hu_le_2A.trans (by linarith only [hAB])
    calc (k : ℝ) * u ≤ (k : ℝ) * (2 * B) := mul_le_mul_of_nonneg_left hu2B hk_pos.le
      _ = 2 * (k : ℝ) * B := by ring
      _ = (N : ℝ) := h2kB
  have ⟨ha_lo, ha_hi, hb_lo, hb_hi⟩ :=
    contraction_scales_range k m N hm1 hmk (hA_ge.trans hu.1) hu_upper
  set a := ⌊((k - m + 1 : ℕ) : ℝ) * u⌋₊
  set b := ⌊(m : ℝ) * u⌋₊
  have hsubdiv := padicBilinearConst_subdivide p k m N 1 1 a b hm1 hmk le_rfl le_rfl
    (by omega) ha_hi (by omega) hb_hi
  have hB11_pos : 0 < padicBilinearConst p k m N 1 1 :=
    lt_of_lt_of_le zero_lt_one (one_le_padicBilinearConst p k m N 1 1 hp.two_le hm1 hmk
      le_rfl le_rfl hN1 hN1)
  have hBab_pos : 0 < padicBilinearConst p k m N a b :=
    lt_of_lt_of_le zero_lt_one (one_le_padicBilinearConst p k m N a b hp.two_le hm1 hmk
      (by omega) (by omega) ha_hi hb_hi)
  have hlog_sub := Real.log_le_log hB11_pos hsubdiv
  rw [Real.log_mul (pow_ne_zero _ hp0.ne') hBab_pos.ne', Real.log_pow] at hlog_sub
  have hΦ11_le : Φ m 1 1 ≤ (((a - 1) + (b - 1) : ℕ) : ℝ) + F m u := by
    have hd := div_le_div_of_nonneg_right hlog_sub hlogp.le
    have hr : ((((a - 1) + (b - 1) : ℕ) : ℝ) * Real.log (p : ℝ) +
        Real.log (padicBilinearConst p k m N a b)) / Real.log (p : ℝ) =
        (((a - 1) + (b - 1) : ℕ) : ℝ) + Φ m a b := by
      dsimp only [Φ]; field_simp [hlogp.ne']
    rw [hr] at hd; exact hd
  have hab_le : (((a - 1) + (b - 1) : ℕ) : ℝ) ≤ 4 * (k : ℝ) * A := by
    have hu0 : 0 ≤ u := (lt_of_lt_of_le hA_pos hu.1).le
    have h1 : (((a - 1) + (b - 1) : ℕ) : ℝ) ≤ (a : ℝ) + (b : ℝ) := by
      exact_mod_cast (show (a - 1) + (b - 1) ≤ a + b by omega)
    have h2 : (a : ℝ) ≤ ((k - m + 1 : ℕ) : ℝ) * u := Nat.floor_le (by positivity)
    have h3 : (b : ℝ) ≤ (m : ℝ) * u := Nat.floor_le (by positivity)
    have hsum : ((k - m + 1 : ℕ) : ℝ) + (m : ℝ) = (k : ℝ) + 1 := by
      exact_mod_cast (show k - m + 1 + m = k + 1 by omega)
    have hk1_le : (k : ℝ) + 1 ≤ 2 * (k : ℝ) := by
      have hk2r : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
      linarith only [hk2r]
    calc (((a - 1) + (b - 1) : ℕ) : ℝ) ≤ (((k - m + 1 : ℕ) : ℝ) + (m : ℝ)) * u := by
          linarith only [h1, h2, h3]
      _ = ((k : ℝ) + 1) * u := by rw [hsum]
      _ ≤ (2 * (k : ℝ)) * (2 * A) := mul_le_mul hk1_le hu_le_2A hu0 (by positivity)
      _ = 4 * (k : ℝ) * A := by ring
  have h2kA : 2 * (k : ℝ) * A = (N : ℝ) / R := by
    dsimp only [A]; field_simp [hk_pos.ne', hR_pos.ne']
  have hΦ11_final : Φ m 1 1 ≤ (K_const + 1) + β * (N : ℝ) := by
    have h1 : Φ m 1 1 - lam * (N : ℝ) ≤ (K_const + 1) - 2 * (k : ℝ) * A := by
      dsimp only [g] at hgu; linarith only [hΦ11_le, hab_le, hgu]
    have h2 : lam - 1 / R ≤ β := by
      dsimp only [lam, β]
      have h42 : 1 / (4 * R) ≤ 1 / (2 * R) :=
        one_div_le_one_div_of_le (by positivity) (by linarith only [hR_pos])
      have heq : 1 / (2 * R) = 1 / R - 1 / (2 * R) := by ring
      linarith only [hδ_R, h42, heq]
    have h3 := mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg N)
    have h4 : lam * (N : ℝ) - (N : ℝ) / R = (lam - 1 / R) * (N : ℝ) := by ring
    linarith only [h1, h2kA, h3, h4]
  refine ⟨m, hm1, hmk, (Real.log_le_log_iff hB11_pos
    (mul_pos (Real.rpow_pos_of_pos hp0 _) (Real.rpow_pos_of_pos hp0 _))).mp ?_⟩
  rw [Real.log_mul (Real.rpow_pos_of_pos hp0 _).ne' (Real.rpow_pos_of_pos hp0 _).ne',
    Real.log_rpow hp0, Real.log_rpow hp0]
  have hmul := (div_le_iff₀ hlogp).mp hΦ11_final
  linarith only [hmul, (by ring : ((K_const + 1) + β * (N : ℝ)) * Real.log (p : ℝ) =
    (K_const + 1) * Real.log (p : ℝ) + β * (N : ℝ) * Real.log (p : ℝ))]

end MeasureTheory
