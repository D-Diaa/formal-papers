module

public import PaperLib.NumericalAnalysis.Approximation.Leja.NodalIdentity

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Chebyshev $T_2$ Fiber Bounds and Exact Odd-Offset Recursion

Reusable infrastructure for the Chebyshev $T_2$ fiber inequality and exact odd-offset recursion on
Leja circle sets:

* `Leja.lejaQSum`: trig-normalized reciprocal derivative sum.
* `Leja.lejaQSum_step_two_le`, `Leja.lejaQSum_fiber_two_pow_le`: Chebyshev $T_2$ one-step and
  $2^d$-step fiber inequalities.
* `Leja.lejaQSum_odd_neg_le`, `Leja.lejaQSum_prev_le`: exact odd-offset recursion bounds.
-/

public section

open scoped Polynomial

namespace Leja

/-! ### 1. Trig-normalized reciprocal derivative sum and Chebyshev $T_2$ fiber inequality -/

private lemma exp_arg_mul_I_eq_of_norm_eq_one {z : ℂ} (hz : ‖z‖ = 1) :
    Complex.exp ((z.arg : ℂ) * Complex.I) = z := by
  simpa [hz] using Complex.norm_mul_exp_arg_mul_I z

/-- The trig-normalized reciprocal derivative sum
$\sum_{y \in P} (|x - y| \cdot 2^{2^s + l - 1 - \sigma_1(l)} |W'_P(y)|)^{-1}$. -/
noncomputable def lejaQSum (s l : ℕ) (P : Finset ℝ) (x : ℝ) : ℝ :=
  ∑ y ∈ P, (|x - y| * (2 : ℝ) ^ (2 ^ s + l - 1 - l.popcount) *
    |∏ u ∈ P.erase y, (y - u)|)⁻¹

/-- Definitional unfolding of `Leja.lejaQSum`. -/
theorem lejaQSum_def (s l : ℕ) (P : Finset ℝ) (x : ℝ) :
    lejaQSum s l P x =
      ∑ y ∈ P, (|x - y| * (2 : ℝ) ^ (2 ^ s + l - 1 - l.popcount) *
        |∏ u ∈ P.erase y, (y - u)|)⁻¹ := by rfl

/-- `Leja.lejaQSum` is nonnegative everywhere. -/
theorem lejaQSum_nonneg (s l : ℕ) (P : Finset ℝ) (x : ℝ) : 0 ≤ lejaQSum s l P x :=
  Finset.sum_nonneg fun _ _ ↦ by positivity

/-- Base case: `lejaQSum 0 0 {1, -1} 0 = 1`. -/
@[simp, grind =]
theorem lejaQSum_zero_zero : lejaQSum 0 0 {1, -1} 0 = 1 := by
  rw [lejaQSum_def, Finset.sum_pair (by norm_num)]
  have h1 : ({1, -1} : Finset ℝ).erase 1 = {-1} := by
    ext x; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hne, rfl | rfl⟩
      · exact absurd rfl hne
      · rfl
    · rintro rfl; exact ⟨by norm_num, Or.inr rfl⟩
  have h2 : ({1, -1} : Finset ℝ).erase (-1) = {1} := by
    ext x; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hne, rfl | rfl⟩
      · rfl
      · exact absurd rfl hne
    · rintro rfl; exact ⟨by norm_num, Or.inl rfl⟩
  rw [h1, h2, Finset.prod_singleton, Finset.prod_singleton]
  norm_num

private lemma t2_preimage_lejaCircleSet {s l : ℕ} {Z : Finset ℂ}
    (hZ : IsLejaCircleSet (s + 1) (2 * l) Z) :
    IsLejaCircleSet s l (Z.image (· ^ 2)) ∧
    (0 : ℝ) ∈ Z.image Complex.re ∧
    (∀ u ∈ Z.image Complex.re, 2 * u ^ 2 - 1 ∈ (Z.image (· ^ 2)).image Complex.re) ∧
    (∀ u : ℝ, u ∈ Z.image Complex.re ↔
      u ∈ Set.Icc (-1 : ℝ) 1 ∧ 2 * u ^ 2 - 1 ∈ (Z.image (· ^ 2)).image Complex.re) := by
  classical
  have hred := isLejaCircleSet_image_pow_two (d := 1) (l' := l) (by simpa using hZ) (by omega)
  simp only [pow_one, Nat.add_sub_cancel] at hred
  set Z_red := Z.image (· ^ 2)
  set P_up := Z.image Complex.re
  set P_red := Z_red.image Complex.re
  have hsq_re : ∀ w : ℂ, ‖w‖ = 1 → (w ^ 2).re = 2 * w.re ^ 2 - 1 := fun w hw ↦ by
    have him := Complex.normSq_eq_norm_sq w
    rw [Complex.normSq_apply, hw] at him; rw [sq, Complex.mul_re]; nlinarith
  have hmem_iff : ∀ u : ℝ, u ∈ P_up ↔ u ∈ Set.Icc (-1 : ℝ) 1 ∧ 2 * u ^ 2 - 1 ∈ P_red := by
    intro u
    constructor
    · intro hu
      refine ⟨isLejaCircleSet_re_mem_Icc hZ hu, ?_⟩
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hu
      refine Finset.mem_image.mpr ⟨w ^ 2, Finset.mem_image_of_mem _ hw, ?_⟩
      exact hsq_re w (isLejaCircleSet_norm_eq_one hZ hw)
    · rintro ⟨huI, ht⟩
      set w : ℂ := ⟨u, Real.sqrt (1 - u ^ 2)⟩
      have hwn : ‖w‖ = 1 := by
        rw [Complex.norm_def, Complex.normSq_apply]; dsimp [w]
        rw [← sq, ← sq, Real.sq_sqrt (by nlinarith [huI.1, huI.2])]; norm_num
      have hw2 : w ^ 2 ∈ Z_red :=
        (isLejaCircleSet_mem_iff_re hred.1 (w ^ 2)).mpr
          ⟨by rw [norm_pow, hwn, one_pow], by rw [hsq_re w hwn]; exact ht⟩
      exact Finset.mem_image.mpr ⟨w, (hred.2 w).mpr hw2, rfl⟩
  refine ⟨hred.1, (hmem_iff 0).mpr ⟨by norm_num, by
    norm_num; exact Finset.mem_image.mpr ⟨-1, isLejaCircleSet_neg_one_mem hred.1, by simp⟩⟩,
    fun u hu ↦ ((hmem_iff u).mp hu).2, hmem_iff⟩

private lemma t2_fiber_neg_one {s l : ℕ} {Z : Finset ℂ}
    (hZ : IsLejaCircleSet (s + 1) (2 * l) Z) :
    (Z.image Complex.re).filter (fun u ↦ 2 * u ^ 2 - 1 = -1) = {0} := by
  obtain ⟨_, h0_mem, _, _⟩ := t2_preimage_lejaCircleSet hZ
  ext u; simp only [Finset.mem_filter, Finset.mem_singleton]
  exact ⟨fun ⟨_, h⟩ ↦ by nlinarith, fun h ↦ by subst h; exact ⟨h0_mem, by norm_num⟩⟩

private lemma t2_fiber_pair {s l : ℕ} {Z : Finset ℂ}
    (hZ : IsLejaCircleSet (s + 1) (2 * l) Z) {y : ℝ}
    (hy : y ∈ (Z.image (· ^ 2)).image Complex.re) (hym1 : y ≠ -1) :
    ∃ a : ℝ, 0 < a ∧ a ≤ 1 ∧ 2 * a ^ 2 - 1 = y ∧
      a ∈ Z.image Complex.re ∧ -a ∈ Z.image Complex.re ∧
      (Z.image Complex.re).filter (fun u ↦ 2 * u ^ 2 - 1 = y) = {a, -a} := by
  obtain ⟨hred, _, _, hiff⟩ := t2_preimage_lejaCircleSet hZ
  have hyI := isLejaCircleSet_re_mem_Icc hred hy
  have hy1_pos : 0 < (1 + y) / 2 := by
    have : -1 < y := lt_of_le_of_ne hyI.1 hym1.symm; linarith
  set a : ℝ := Real.sqrt ((1 + y) / 2)
  have ha_pos : 0 < a := Real.sqrt_pos.mpr hy1_pos
  have ha_sq : a ^ 2 = (1 + y) / 2 := Real.sq_sqrt hy1_pos.le
  have ha_le : a ≤ 1 := by
    have : a ^ 2 ≤ 1 ^ 2 := by linarith [hyI.2]
    nlinarith [ha_pos]
  have ha_eq : 2 * a ^ 2 - 1 = y := by linarith
  have ha_mem : a ∈ Z.image Complex.re := (hiff a).mpr ⟨⟨by linarith, ha_le⟩, by rwa [ha_eq]⟩
  have hna_mem : -a ∈ Z.image Complex.re :=
    (hiff (-a)).mpr ⟨⟨by linarith, by linarith⟩, by rw [neg_sq]; rwa [ha_eq]⟩
  refine ⟨a, ha_pos, ha_le, ha_eq, ha_mem, hna_mem, ?_⟩
  ext u; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
  refine ⟨fun ⟨_, hu⟩ ↦ sq_eq_sq_iff_eq_or_eq_neg.mp (by linarith : u ^ 2 = a ^ 2), ?_⟩
  rintro (rfl | rfl)
  · exact ⟨ha_mem, ha_eq⟩
  · exact ⟨hna_mem, by rw [neg_sq]; exact ha_eq⟩

private lemma t2_nodal_poly_eq {s l : ℕ} {Z : Finset ℂ}
    (hZ : IsLejaCircleSet (s + 1) (2 * l) Z) :
    ∏ y ∈ (Z.image (· ^ 2)).image Complex.re,
        (Polynomial.C (2 : ℝ) * Polynomial.X ^ 2 - 1 - Polynomial.C y) =
      Polynomial.C ((2 : ℝ) ^ ((Z.image (· ^ 2)).image Complex.re).card) * Polynomial.X *
        ∏ u ∈ Z.image Complex.re, (Polynomial.X - Polynomial.C u) := by
  classical
  obtain ⟨hred, _, hmaps, _⟩ := t2_preimage_lejaCircleSet hZ
  set P_up := Z.image Complex.re
  set P_red := (Z.image (· ^ 2)).image Complex.re
  rw [← Finset.prod_fiberwise_of_maps_to (g := fun u : ℝ ↦ 2 * u ^ 2 - 1) (t := P_red) hmaps]
  have hm1_mem : (-1 : ℝ) ∈ P_red :=
    Finset.mem_image.mpr ⟨-1, isLejaCircleSet_neg_one_mem hred, by simp⟩
  rw [← Finset.mul_prod_erase _ _ hm1_mem]
  conv_rhs => rw [← Finset.mul_prod_erase _ _ hm1_mem]
  have hfib_other : ∀ y ∈ P_red.erase (-1),
      Polynomial.C (2 : ℝ) * Polynomial.X ^ 2 - 1 - Polynomial.C y =
        Polynomial.C (2 : ℝ) *
          ∏ u ∈ P_up.filter (fun u ↦ 2 * u ^ 2 - 1 = y), (Polynomial.X - Polynomial.C u) := by
    intro y hy
    obtain ⟨a, ha_pos, _, ha_eq, _, _, hfib⟩ :=
      t2_fiber_pair hZ (Finset.mem_erase.mp hy).2 (Finset.mem_erase.mp hy).1
    rw [hfib, Finset.prod_pair (by linarith : a ≠ -a)]
    have hC2 : Polynomial.C (2 : ℝ) * Polynomial.C a ^ 2 = Polynomial.C (1 + y) := by
      rw [← map_pow, ← map_mul]; congr 1; linarith
    simp only [map_neg, map_add, map_one] at hC2 ⊢
    linear_combination hC2
  rw [Finset.prod_congr rfl hfib_other, Finset.prod_mul_distrib, Finset.prod_const,
    t2_fiber_neg_one hZ, Finset.prod_singleton, map_zero, sub_zero,
    Finset.card_erase_of_mem hm1_mem]
  have hP1 : 1 ≤ P_red.card := Finset.card_pos.mpr ⟨-1, hm1_mem⟩
  have hCpow : Polynomial.C ((2 : ℝ) ^ P_red.card) =
      Polynomial.C (2 : ℝ) * (Polynomial.C (2 : ℝ)) ^ (P_red.card - 1) := by
    rw [← map_pow, ← map_mul, ← pow_succ', Nat.sub_add_cancel hP1]
  rw [hCpow]; simp only [map_neg, map_one]; ring

private lemma t2_deriv_norm_eq {s l : ℕ} {Z : Finset ℂ}
    (hZ : IsLejaCircleSet (s + 1) (2 * l) Z) {u : ℝ} (hu : u ∈ Z.image Complex.re) :
    (2 : ℝ) ^ (2 ^ (s + 1) + 2 * l - 1 - (2 * l).popcount) *
        |∏ v ∈ (Z.image Complex.re).erase u, (u - v)| =
      (if u = 0 then (1 : ℝ) else 2) *
        ((2 : ℝ) ^ (2 ^ s + l - 1 - l.popcount) *
          |∏ t ∈ ((Z.image (· ^ 2)).image Complex.re).erase (2 * u ^ 2 - 1),
            ((2 * u ^ 2 - 1) - t)|) := by
  classical
  obtain ⟨hred, _, hmaps, _⟩ := t2_preimage_lejaCircleSet hZ
  set P_up := Z.image Complex.re
  set P_red := (Z.image (· ^ 2)).image Complex.re
  have hpoly := t2_nodal_poly_eq hZ
  have hy_mem : 2 * u ^ 2 - 1 ∈ P_red := hmaps u hu
  have hPred_card : P_red.card = 2 ^ s + 1 + l := isLejaCircleSet_re_card hred
  have hle_exp : 1 + l.popcount ≤ 2 ^ s + l := by
    have := Nat.one_le_two_pow (n := s); have := Nat.popcount_le_self l; omega
  have hexp_diff : 2 ^ (s + 1) + 2 * l - 1 - (2 * l).popcount =
      (2 ^ s + l - 1 - l.popcount) + (P_red.card - 1) := by
    rw [Nat.popcount_two_mul, hPred_card, pow_succ']; omega
  by_cases hu0 : u = 0
  · subst hu0
    have hy0 : (2 : ℝ) * 0 ^ 2 - 1 = -1 := by norm_num
    have hfac : Polynomial.X ^ 2 *
        (Polynomial.C (2 : ℝ) * ∏ t ∈ P_red.erase (-1),
          (Polynomial.C (2 : ℝ) * Polynomial.X ^ 2 - 1 - Polynomial.C t)) =
        Polynomial.X ^ 2 *
          (Polynomial.C ((2 : ℝ) ^ P_red.card) *
            ∏ v ∈ P_up.erase 0, (Polynomial.X - Polynomial.C v)) := by
      calc _ = (Polynomial.C (2 : ℝ) * Polynomial.X ^ 2 - 1 - Polynomial.C (-1 : ℝ)) *
            ∏ t ∈ P_red.erase (-1),
              (Polynomial.C (2 : ℝ) * Polynomial.X ^ 2 - 1 - Polynomial.C t) := by
            simp only [map_neg, map_one]; ring
        _ = ∏ t ∈ P_red, (Polynomial.C (2 : ℝ) * Polynomial.X ^ 2 - 1 - Polynomial.C t) :=
            Finset.mul_prod_erase P_red
              (fun t ↦ Polynomial.C (2 : ℝ) * Polynomial.X ^ 2 - 1 - Polynomial.C t)
              (by simpa [hy0] using hy_mem)
        _ = Polynomial.C ((2 : ℝ) ^ P_red.card) * Polynomial.X *
            ∏ v ∈ P_up, (Polynomial.X - Polynomial.C v) := hpoly
        _ = Polynomial.C ((2 : ℝ) ^ P_red.card) * Polynomial.X *
            ((Polynomial.X - Polynomial.C (0 : ℝ)) *
              ∏ v ∈ P_up.erase 0, (Polynomial.X - Polynomial.C v)) := by
            rw [Finset.mul_prod_erase P_up (fun v ↦ Polynomial.X - Polynomial.C v) hu]
        _ = _ := by simp only [map_zero, sub_zero]; ring
    have hcancel := mul_left_cancel₀ (pow_ne_zero 2 Polynomial.X_ne_zero) hfac
    have hev := congrArg (Polynomial.eval (0 : ℝ)) hcancel
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod, Polynomial.eval_sub,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one, zero_pow (by decide : 2 ≠ 0),
      mul_zero, zero_sub] at hev
    have habs := congrArg abs hev
    rw [abs_mul, abs_two, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ P_red.card)]
      at habs
    rw [ite_eq_left rfl, one_mul, hexp_diff, pow_add, hy0]
    have hpow : (2 : ℝ) ^ P_red.card = 2 * (2 : ℝ) ^ (P_red.card - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ P_red.card)]
    rw [hpow, mul_assoc] at habs
    have heq : (2 : ℝ) ^ (P_red.card - 1) * |∏ v ∈ P_up.erase 0, (0 - v)| =
        |∏ t ∈ P_red.erase (-1), (-1 - t)| := by
      have h0neg : |∏ v ∈ P_up.erase 0, (0 - v)| = |∏ v ∈ P_up.erase 0, -v| := by
        simp only [zero_sub]
      rw [h0neg]; linarith
    rw [mul_assoc, heq]
  · have hfac : (Polynomial.X - Polynomial.C u) *
        (Polynomial.C (2 : ℝ) * (Polynomial.X + Polynomial.C u) *
          ∏ t ∈ P_red.erase (2 * u ^ 2 - 1),
            (Polynomial.C (2 : ℝ) * Polynomial.X ^ 2 - 1 - Polynomial.C t)) =
        (Polynomial.X - Polynomial.C u) *
          (Polynomial.C ((2 : ℝ) ^ P_red.card) * Polynomial.X *
            ∏ v ∈ P_up.erase u, (Polynomial.X - Polynomial.C v)) := by
      have hquad : (Polynomial.X - Polynomial.C u) *
            (Polynomial.C (2 : ℝ) * (Polynomial.X + Polynomial.C u)) =
          Polynomial.C (2 : ℝ) * Polynomial.X ^ 2 - 1 - Polynomial.C (2 * u ^ 2 - 1) := by
        simp only [map_sub, map_mul, map_pow, map_one]; ring
      calc _ = (Polynomial.C (2 : ℝ) * Polynomial.X ^ 2 - 1 - Polynomial.C (2 * u ^ 2 - 1)) *
            ∏ t ∈ P_red.erase (2 * u ^ 2 - 1),
              (Polynomial.C (2 : ℝ) * Polynomial.X ^ 2 - 1 - Polynomial.C t) := by
            rw [← mul_assoc, hquad]
        _ = ∏ t ∈ P_red, (Polynomial.C (2 : ℝ) * Polynomial.X ^ 2 - 1 - Polynomial.C t) :=
            Finset.mul_prod_erase P_red
              (fun t ↦ Polynomial.C (2 : ℝ) * Polynomial.X ^ 2 - 1 - Polynomial.C t) hy_mem
        _ = Polynomial.C ((2 : ℝ) ^ P_red.card) * Polynomial.X *
            ∏ v ∈ P_up, (Polynomial.X - Polynomial.C v) := hpoly
        _ = Polynomial.C ((2 : ℝ) ^ P_red.card) * Polynomial.X *
            ((Polynomial.X - Polynomial.C u) *
              ∏ v ∈ P_up.erase u, (Polynomial.X - Polynomial.C v)) := by
            rw [Finset.mul_prod_erase P_up (fun v ↦ Polynomial.X - Polynomial.C v) hu]
        _ = _ := by ring
    have hcancel := mul_left_cancel₀ (Polynomial.X_sub_C_ne_zero u) hfac
    have hev := congrArg (Polynomial.eval u) hcancel
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_one] at hev
    have habs := congrArg abs hev
    rw [show 2 * (u + u) = 4 * u by ring, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4),
      abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ P_red.card)] at habs
    have h4 : 4 * |∏ t ∈ P_red.erase (2 * u ^ 2 - 1), (2 * u ^ 2 - 1 - t)| =
        (2 : ℝ) ^ P_red.card * |∏ v ∈ P_up.erase u, (u - v)| :=
      mul_left_cancel₀ (abs_ne_zero.mpr hu0) (by linarith)
    rw [ite_eq_right hu0, hexp_diff, pow_add]
    have hpow : (2 : ℝ) ^ P_red.card = 2 * (2 : ℝ) ^ (P_red.card - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ P_red.card)]
    rw [hpow, mul_assoc] at h4
    have heq : (2 : ℝ) ^ (P_red.card - 1) * |∏ v ∈ P_up.erase u, (u - v)| =
        2 * |∏ t ∈ P_red.erase (2 * u ^ 2 - 1), (2 * u ^ 2 - 1 - t)| := by linarith
    rw [mul_assoc, heq]; ring

/-- One-step Chebyshev $T_2$ fiber inequality: for `IsLejaCircleSet (s + 1) (2 * l) Z`
and any `x ∈ [-1, 1]` outside `P_up = Z.image Complex.re`,
`lejaQSum (s + 1) (2 * l) P_up x ≤ 2 * lejaQSum s l P_red (2 * x ^ 2 - 1)`. -/
theorem lejaQSum_step_two_le {s l : ℕ} {Z : Finset ℂ}
    (hZ : IsLejaCircleSet (s + 1) (2 * l) Z) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1)
    (hx_not : x ∉ Z.image Complex.re) :
    lejaQSum (s + 1) (2 * l) (Z.image Complex.re) x ≤
      2 * lejaQSum s l ((Z.image (· ^ 2)).image Complex.re) (2 * x ^ 2 - 1) := by
  classical
  obtain ⟨_, h0_mem, hmaps, _⟩ := t2_preimage_lejaCircleSet hZ
  set P_up := Z.image Complex.re
  set P_red := (Z.image (· ^ 2)).image Complex.re
  have hx0 : x ≠ 0 := fun h0 ↦ hx_not (h0 ▸ h0_mem)
  rw [lejaQSum_def, lejaQSum_def, Finset.mul_sum,
    ← Finset.sum_fiberwise_of_maps_to (g := fun u : ℝ ↦ 2 * u ^ 2 - 1) (t := P_red) hmaps]
  refine Finset.sum_le_sum fun y hy ↦ ?_
  by_cases hym1 : y = -1
  · subst hym1
    rw [t2_fiber_neg_one hZ, Finset.sum_singleton, mul_assoc, t2_deriv_norm_eq hZ h0_mem,
      ite_eq_left rfl, one_mul, show (2 : ℝ) * 0 ^ 2 - 1 = -1 by norm_num, sub_zero,
      show 2 * x ^ 2 - 1 - (-1) = 2 * x ^ 2 by ring, abs_mul, abs_two, abs_pow]
    set D := (2 : ℝ) ^ (2 ^ s + l - 1 - l.popcount) * |∏ t ∈ P_red.erase (-1), (-1 - t)|
    have hD_nn : 0 ≤ D := by positivity
    rw [mul_assoc (2 * |x| ^ 2)]
    change (|x| * D)⁻¹ ≤ 2 * (2 * |x| ^ 2 * D)⁻¹
    have h1 : (|x| * D)⁻¹ = |x|⁻¹ * D⁻¹ := mul_inv |x| D
    have h2 : 2 * (2 * |x| ^ 2 * D)⁻¹ = (|x| ^ 2)⁻¹ * D⁻¹ := by
      rw [mul_inv, mul_inv]; ring
    rw [h1, h2]
    refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr hD_nn)
    have hx_pos : 0 < |x| := abs_pos.mpr hx0
    have hx_le : |x| ≤ 1 := abs_le.mpr hx
    exact inv_anti₀ (pow_pos hx_pos 2) (by nlinarith)
  · obtain ⟨a, ha_pos, ha_le, ha_eq, ha_mem, hna_mem, hfib⟩ := t2_fiber_pair hZ hy hym1
    have hxa : x ≠ a := fun h ↦ hx_not (h ▸ ha_mem)
    have hxna : x ≠ -a := fun h ↦ hx_not (h ▸ hna_mem)
    have hda := t2_deriv_norm_eq hZ ha_mem
    have hdna := t2_deriv_norm_eq hZ hna_mem
    rw [ite_eq_right ha_pos.ne', ha_eq] at hda
    rw [ite_eq_right (by linarith : -a ≠ 0), neg_sq, ha_eq] at hdna
    rw [hfib, Finset.sum_pair (by linarith : a ≠ -a), mul_assoc, hda, mul_assoc, hdna]
    set D := (2 : ℝ) ^ (2 ^ s + l - 1 - l.popcount) * |∏ t ∈ P_red.erase y, (y - t)|
    have hD_nn : 0 ≤ D := by positivity
    rw [show 2 * x ^ 2 - 1 - y = 2 * ((x - a) * (x - (-a))) by linarith,
      abs_mul, abs_two, abs_mul, mul_assoc]
    have h1 : (|x - a| * (2 * D))⁻¹ + (|x - -a| * (2 * D))⁻¹ =
        (2⁻¹ * (|x - a|⁻¹ + |x - -a|⁻¹)) * D⁻¹ := by
      rw [mul_inv, mul_inv, mul_inv]; ring
    have h2 : 2 * (2 * (|x - a| * |x - -a|) * D)⁻¹ = (|x - a| * |x - -a|)⁻¹ * D⁻¹ := by
      rw [mul_inv, mul_inv]; ring
    rw [h1, h2]
    refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr hD_nn)
    have hp1 : 0 < |x - a| := abs_pos.mpr (sub_ne_zero.mpr hxa)
    have hp2 : 0 < |x - -a| := abs_pos.mpr (sub_ne_zero.mpr hxna)
    have hsum_le : |x - -a| + |x - a| ≤ 2 := by
      have hx1 := hx.1; have hx2 := hx.2
      rw [sub_neg_eq_add]
      rcases le_total 0 (x + a) with h1 | h1 <;> rcases le_total 0 (x - a) with h2 | h2
      · rw [abs_of_nonneg h1, abs_of_nonneg h2]; linarith
      · rw [abs_of_nonneg h1, abs_of_nonpos h2]; linarith
      · rw [abs_of_nonpos h1, abs_of_nonneg h2]; linarith
      · rw [abs_of_nonpos h1, abs_of_nonpos h2]; linarith
    have hcomb : |x - a|⁻¹ + |x - -a|⁻¹ = (|x - -a| + |x - a|) * (|x - a| * |x - -a|)⁻¹ := by
      field_simp [hp1.ne', hp2.ne']
    rw [hcomb, ← mul_assoc]
    exact mul_le_of_le_one_left (inv_nonneg.mpr (mul_pos hp1 hp2).le) (by linarith)

/-- Iterated $2^d$-th power Chebyshev fiber inequality: for
`IsLejaCircleSet s (2 ^ d * l') Z` (`d ≤ s`) and any angle `φ` with `cos φ ∉ Z.image Complex.re`,
`lejaQSum s (2 ^ d * l') P_up (cos φ) ≤ 2 ^ d * lejaQSum (s - d) l' P_red (cos (2 ^ d * φ))`. -/
theorem lejaQSum_fiber_two_pow_le {s d l' : ℕ} {Z : Finset ℂ}
    (hZ : IsLejaCircleSet s (2 ^ d * l') Z) (hd : d ≤ s) (φ : ℝ)
    (hnot : Real.cos φ ∉ Z.image Complex.re) :
    lejaQSum s (2 ^ d * l') (Z.image Complex.re) (Real.cos φ) ≤
      (2 : ℝ) ^ d *
        lejaQSum (s - d) l' ((Z.image (· ^ 2 ^ d)).image Complex.re)
          (Real.cos ((2 ^ d : ℕ) * φ)) := by
  induction d generalizing s Z φ with
  | zero =>
    simp only [pow_zero, one_mul, Nat.sub_zero, Nat.cast_one, pow_one, Finset.image_id']
    exact le_rfl
  | succ d ih =>
    have hs_eq : s = (s - 1) + 1 := by omega
    have hl_eq : 2 ^ (d + 1) * l' = 2 * (2 ^ d * l') := by rw [pow_succ', mul_assoc]
    have hZ' : IsLejaCircleSet ((s - 1) + 1) (2 * (2 ^ d * l')) Z := by
      rwa [← hs_eq, ← hl_eq]
    have hstep := lejaQSum_step_two_le hZ'
      ⟨Real.neg_one_le_cos φ, Real.cos_le_one φ⟩ hnot
    have hcos2 : 2 * Real.cos φ ^ 2 - 1 = Real.cos (2 * φ) := (Real.cos_two_mul φ).symm
    rw [hcos2] at hstep
    obtain ⟨hred1, _, _, hiff⟩ := t2_preimage_lejaCircleSet hZ'
    have hnot2 : Real.cos (2 * φ) ∉ (Z.image (· ^ 2)).image Complex.re := fun hmem ↦
      hnot ((hiff (Real.cos φ)).mpr ⟨⟨Real.neg_one_le_cos φ, Real.cos_le_one φ⟩, by rwa [hcos2]⟩)
    have hih := ih hred1 (by omega) (2 * φ) hnot2
    have him_eq : (Z.image (· ^ 2)).image (· ^ 2 ^ d) = Z.image (· ^ 2 ^ (d + 1)) := by
      rw [Finset.image_image]
      congr 1; ext w; dsimp only [Function.comp_apply]
      rw [← pow_mul, ← pow_succ']
    have hangle : ((2 ^ d : ℕ) : ℝ) * (2 * φ) = ((2 ^ (d + 1) : ℕ) : ℝ) * φ := by
      rw [pow_succ']; push_cast; ring
    rw [him_eq, hangle, show s - 1 - d = s - (d + 1) by omega] at hih
    calc lejaQSum s (2 ^ (d + 1) * l') (Z.image Complex.re) (Real.cos φ)
        = lejaQSum ((s - 1) + 1) (2 * (2 ^ d * l')) (Z.image Complex.re) (Real.cos φ) := by
          rw [← hs_eq, ← hl_eq]
      _ ≤ 2 * lejaQSum (s - 1) (2 ^ d * l') ((Z.image (· ^ 2)).image Complex.re)
            (Real.cos (2 * φ)) := hstep
      _ ≤ 2 * ((2 : ℝ) ^ d * lejaQSum (s - (d + 1)) l'
            ((Z.image (· ^ 2 ^ (d + 1))).image Complex.re) (Real.cos ((2 ^ (d + 1) : ℕ) * φ))) :=
          mul_le_mul_of_nonneg_left hih (by norm_num)
      _ = (2 : ℝ) ^ (d + 1) * lejaQSum (s - (d + 1)) l'
            ((Z.image (· ^ 2 ^ (d + 1))).image Complex.re) (Real.cos ((2 ^ (d + 1) : ℕ) * φ)) := by
          rw [pow_succ']; ring

/-! ### 2. Exact odd-offset recursion -/

private lemma t2_even_qsum_exact {s l : ℕ} {Z : Finset ℂ}
    (hZ : IsLejaCircleSet (s + 1) (2 * l) Z) (y_star : ℝ) :
    ∑ y ∈ Z.image Complex.re, (|-y_star - y| * |y - y_star| *
        (2 : ℝ) ^ (2 ^ (s + 1) + 2 * l - 1 - (2 * l).popcount) *
        |∏ u ∈ (Z.image Complex.re).erase y, (y - u)|)⁻¹ =
      2 * lejaQSum s l ((Z.image (· ^ 2)).image Complex.re) (2 * y_star ^ 2 - 1) := by
  classical
  obtain ⟨_, h0_mem, hmaps, _⟩ := t2_preimage_lejaCircleSet hZ
  set P_up := Z.image Complex.re
  set P_red := (Z.image (· ^ 2)).image Complex.re
  rw [lejaQSum_def, Finset.mul_sum,
    ← Finset.sum_fiberwise_of_maps_to (g := fun u : ℝ ↦ 2 * u ^ 2 - 1) (t := P_red) hmaps]
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  have hpair_prod : ∀ u : ℝ, |-y_star - u| * |u - y_star| =
      (2 : ℝ)⁻¹ * |(2 * y_star ^ 2 - 1) - (2 * u ^ 2 - 1)| := fun u ↦ by
    rw [show (2 * y_star ^ 2 - 1) - (2 * u ^ 2 - 1) = 2 * ((-y_star - u) * (u - y_star)) by ring,
      abs_mul, abs_two, abs_mul]; ring
  by_cases htm1 : t = -1
  · subst htm1
    rw [t2_fiber_neg_one hZ, Finset.sum_singleton, hpair_prod 0, mul_assoc, mul_assoc,
      t2_deriv_norm_eq hZ h0_mem, ite_eq_left rfl, one_mul,
      show (2 : ℝ) * 0 ^ 2 - 1 = -1 by norm_num, mul_inv, inv_inv, mul_assoc]
  · obtain ⟨a, ha_pos, _, ha_eq, ha_mem, hna_mem, hfib⟩ := t2_fiber_pair hZ ht htm1
    have hda := t2_deriv_norm_eq hZ ha_mem
    have hdna := t2_deriv_norm_eq hZ hna_mem
    rw [ite_eq_right ha_pos.ne', ha_eq] at hda
    rw [ite_eq_right (by linarith : -a ≠ 0), neg_sq, ha_eq] at hdna
    rw [hfib, Finset.sum_pair (by linarith : a ≠ -a), hpair_prod a, hpair_prod (-a),
      neg_sq, ha_eq, mul_assoc, mul_assoc, hda, mul_assoc, mul_assoc, hdna]
    set X := |(2 * y_star ^ 2 - 1) - t|
    set D := (2 : ℝ) ^ (2 ^ s + l - 1 - l.popcount) * |∏ u ∈ P_red.erase t, (t - u)|
    rw [show (2 : ℝ)⁻¹ * (X * (2 * D)) = X * D by ring,
      show (X * D)⁻¹ + (X * D)⁻¹ = 2 * (X * D)⁻¹ by ring, mul_assoc]

private lemma isLejaCircleSet_zero_zero_re_eq {Z : Finset ℂ} (hZ : IsLejaCircleSet 0 0 Z) :
    Z.image Complex.re = {1, -1} := by
  obtain ⟨_, _, _, _, _, _, _, hmem⟩ := (isLejaCircleSet_def 0 0 Z).mp hZ
  ext y; simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨w, hw, rfl⟩
    have hsq : w ^ 2 = 1 := by
      rcases (hmem w).mp hw with h | ⟨_, hk, _⟩
      · simpa using h
      · simp at hk
    have hpm : w = 1 ∨ w = -1 := by
      rcases mul_eq_zero.mp (show (w - 1) * (w + 1) = 0 by linear_combination hsq) with h | h
      · exact Or.inl (sub_eq_zero.mp h)
      · exact Or.inr (eq_neg_of_add_eq_zero_left h)
    rcases hpm with rfl | rfl <;> simp
  · rintro (rfl | rfl)
    · exact ⟨1, (hmem 1).mpr (Or.inl (one_pow _)), by simp⟩
    · exact ⟨-1, (hmem (-1)).mpr (Or.inl (by norm_num)), by simp⟩

private lemma odd_reduce_next_data {s l d l_next : ℕ} {Zp : Finset ℂ}
    (hl : Odd l) (hl_fac : 2 ^ d * l_next = l - 1)
    (hl_next_odd : Odd l_next) (hd_lt : d < s)
    {η b : ℂ} {c : ℕ → ℂ} (hη : η = Complex.I ∨ η = -Complex.I)
    (hc_norm : ∀ k ∈ Finset.equivBitIndices (l - 1), ‖c k‖ = 1)
    (hc_top : ∀ k ∈ Finset.equivBitIndices (l - 1), c k ^ 2 ^ (s - k) = η)
    (hc_rel : ∀ j ∈ Finset.equivBitIndices (l - 1), ∀ k ∈ Finset.equivBitIndices (l - 1),
      j < k → c j ^ 2 ^ (k - j) = -c k)
    (hb_rel : ∀ k ∈ Finset.equivBitIndices (l - 1), b ^ 2 ^ k = -c k)
    (hZp_mem : ∀ w : ℂ, w ∈ Zp ↔
      w ^ 2 ^ (s + 1) = 1 ∨
      ∃ k ∈ Finset.equivBitIndices (l - 1), w ^ 2 ^ k = c k ∨ w ^ 2 ^ k = starRingEnd ℂ (c k))
    (hZp_set : IsLejaCircleSet s (l - 1) Zp) :
    IsLejaCircleSet (s - d) l_next (Zp.image (· ^ 2 ^ d)) ∧
    l_next.popcount = l.popcount - 1 ∧
    ‖c d‖ = 1 ∧ c d ∈ Zp.image (· ^ 2 ^ d) ∧ c d ^ 2 ^ (s - d) = η ∧
    b ^ 2 ^ d = -c d ∧
    (∀ k ∈ Finset.equivBitIndices (l_next - 1), c d ^ 2 ^ k = -c (d + k)) ∧
    (∀ u : ℂ, u ∈ ((Zp.image (· ^ 2 ^ d)).erase (c d)).erase (starRingEnd ℂ (c d)) ↔
      u ^ 2 ^ (s - d + 1) = 1 ∨
      ∃ k ∈ Finset.equivBitIndices (l_next - 1),
        u ^ 2 ^ k = c (d + k) ∨ u ^ 2 ^ k = starRingEnd ℂ (c (d + k))) := by
  classical
  have hZp_fac : IsLejaCircleSet s (2 ^ d * l_next) Zp := by rwa [hl_fac]
  set Z_next := Zp.image (· ^ 2 ^ d)
  have hZ_next_set : IsLejaCircleSet (s - d) l_next Z_next :=
    (isLejaCircleSet_image_pow_two hZp_fac hd_lt.le).1
  have hZ_next_mem : ∀ u : ℂ, u ∈ Z_next ↔
      u ^ 2 ^ (s - d + 1) = 1 ∨
      ∃ k ∈ Finset.equivBitIndices l_next,
        u ^ 2 ^ k = c (d + k) ∨ u ^ 2 ^ k = starRingEnd ℂ (c (d + k)) := fun u ↦ by
    have h0 := isLejaCircleSet_mem_image_pow_two_of_data (s := s) (d := d) (l' := l_next)
      hd_lt.le (c := c) (by rwa [hl_fac]) (by rwa [hl_fac]) u
    simpa only [add_comm _ d] using h0
  have hmem_fn : ∀ k ∈ Finset.equivBitIndices l_next,
      d + k ∈ Finset.equivBitIndices (l - 1) := fun k hk ↦ by
    rw [← hl_fac, equivBitIndices_mul_two_pow, add_comm]; exact Finset.mem_image_of_mem _ hk
  have hd_mem : d ∈ Finset.equivBitIndices (l - 1) := by
    have h0 : 0 ∈ Finset.equivBitIndices l_next := by
      rw [(equivBitIndices_odd_eq_insert_zero hl_next_odd).1]; simp
    simpa using hmem_fn 0 h0
  refine ⟨hZ_next_set,
    by rw [← Nat.popcount_two_pow_mul d l_next, hl_fac, popcount_sub_one_of_odd hl],
    hc_norm d hd_mem,
    (hZ_next_mem (c d)).mpr (Or.inr ⟨0,
      by rw [(equivBitIndices_odd_eq_insert_zero hl_next_odd).1]; simp, Or.inl (by simp)⟩),
    hc_top d hd_mem, hb_rel d hd_mem, fun k hk ↦ ?_, ?_⟩
  · have hk0 : 0 < k := Nat.pos_of_ne_zero fun h0 ↦
      (equivBitIndices_odd_eq_insert_zero hl_next_odd).2 (h0 ▸ hk)
    have hkd_mem : d + k ∈ Finset.equivBitIndices (l - 1) := hmem_fn k (by
      rw [(equivBitIndices_odd_eq_insert_zero hl_next_odd).1]
      exact Finset.mem_insert_of_mem hk)
    simpa [show d + k - d = k by omega] using hc_rel d hd_mem (d + k) hkd_mem (by omega)
  · exact isLejaCircleSet_mem_erase_bit_zero_of_data (s := s - d) (l := l_next)
      (c := fun k ↦ c (d + k))
      hl_next_odd ((isLejaCircleSet_def _ _ _).mp hZ_next_set).1 hη
      (fun k hk ↦ hc_norm _ (hmem_fn k hk))
      (fun k hk ↦ by rw [show s - d - k = s - (d + k) by omega]; exact hc_top _ (hmem_fn k hk))
      (fun j hj k hk hlt ↦ by
        rw [show k - j = (d + k) - (d + j) by omega]
        exact hc_rel _ (hmem_fn j hj) _ (hmem_fn k hk) (by omega))
      hZ_next_mem

private lemma isLejaCircleSet_pred_of_bit_zero {s l : ℕ} {Z : Finset ℂ}
    (hZ : IsLejaCircleSet s l Z) (hl : Odd l)
    {η b : ℂ} {c : ℕ → ℂ} (hη : η = Complex.I ∨ η = -Complex.I)
    (hb_norm : ‖b‖ = 1) (hb_top : b ^ 2 ^ s = η)
    (hb_rel : ∀ k ∈ Finset.equivBitIndices (l - 1), b ^ 2 ^ k = -c k)
    (hZp_mem : ∀ w : ℂ, w ∈ (Z.erase b).erase (starRingEnd ℂ b) ↔
      w ^ 2 ^ (s + 1) = 1 ∨
      ∃ k ∈ Finset.equivBitIndices (l - 1), w ^ 2 ^ k = c k ∨ w ^ 2 ^ k = starRingEnd ℂ (c k)) :
    1 ≤ l ∧ 1 ≤ s ∧
    (∀ k ∈ Finset.equivBitIndices (l - 1), ‖c k‖ = 1) ∧
    (∀ k ∈ Finset.equivBitIndices (l - 1), c k ^ 2 ^ (s - k) = η) ∧
    (∀ j ∈ Finset.equivBitIndices (l - 1), ∀ k ∈ Finset.equivBitIndices (l - 1),
      j < k → c j ^ 2 ^ (k - j) = -c k) ∧
    IsLejaCircleSet s (l - 1) ((Z.erase b).erase (starRingEnd ℂ b)) ∧
    b.re ∉ ((Z.erase b).erase (starRingEnd ℂ b)).image Complex.re := by
  classical
  have hl_lt : l < 2 ^ s := ((isLejaCircleSet_def s l Z).mp hZ).1
  have hl1 : 1 ≤ l := by rcases hl with ⟨k, rfl⟩; omega
  have hs1 : 1 ≤ s := by
    have h0 : 0 ∈ Finset.equivBitIndices l := by
      rw [(equivBitIndices_odd_eq_insert_zero hl).1]; simp
    have := equivBitIndices_lt_of_lt_two_pow hl_lt h0; omega
  set Zp := (Z.erase b).erase (starRingEnd ℂ b)
  have hc_norm : ∀ k ∈ Finset.equivBitIndices (l - 1), ‖c k‖ = 1 := fun k hk ↦ by
    have := congrArg norm (hb_rel k hk); rw [norm_pow, hb_norm, one_pow, norm_neg] at this
    exact this.symm
  have hc_top : ∀ k ∈ Finset.equivBitIndices (l - 1), c k ^ 2 ^ (s - k) = η := fun k hk ↦ by
    have hk_lt : k < s := equivBitIndices_lt_of_lt_two_pow (by omega : l - 1 < 2 ^ s) hk
    have heven : Even (2 ^ (s - k)) := even_two.pow_of_ne_zero (by omega)
    rw [← heven.neg_pow (c k), ← hb_rel k hk, ← pow_mul, ← pow_add,
      Nat.add_sub_of_le hk_lt.le, hb_top]
  have hc_rel : ∀ j ∈ Finset.equivBitIndices (l - 1), ∀ k ∈ Finset.equivBitIndices (l - 1),
      j < k → c j ^ 2 ^ (k - j) = -c k := fun j hj k hk hlt ↦ by
    have heven : Even (2 ^ (k - j)) := even_two.pow_of_ne_zero (by omega)
    rw [← heven.neg_pow (c j), ← hb_rel j hj, ← pow_mul, ← pow_add,
      Nat.add_sub_of_le hlt.le, hb_rel k hk]
  have hZp_set : IsLejaCircleSet s (l - 1) Zp :=
    (isLejaCircleSet_def s (l - 1) Zp).mpr ⟨by omega, η, c, hη, hc_norm, hc_top, hc_rel, hZp_mem⟩
  have hbre_not : b.re ∉ Zp.image Complex.re := fun h ↦ by
    have hbZp : b ∈ Zp := (isLejaCircleSet_mem_iff_re hZp_set b).mpr ⟨hb_norm, h⟩
    simp [Zp] at hbZp
  exact ⟨hl1, hs1, hc_norm, hc_top, hc_rel, hZp_set, hbre_not⟩

private lemma lejaQSum_odd_neg_split {s l m : ℕ} {Z : Finset ℂ}
    (hZ : IsLejaCircleSet s l Z) (hl : Odd l) (hm : l.popcount = m)
    {η b : ℂ} {c : ℕ → ℂ} (hη : η = Complex.I ∨ η = -Complex.I)
    (hb_norm : ‖b‖ = 1) (hb_mem : b ∈ Z) (hb_top : b ^ 2 ^ s = η)
    (hb_rel : ∀ k ∈ Finset.equivBitIndices (l - 1), b ^ 2 ^ k = -c k)
    (hZp_mem : ∀ w : ℂ, w ∈ (Z.erase b).erase (starRingEnd ℂ b) ↔
      w ^ 2 ^ (s + 1) = 1 ∨
      ∃ k ∈ Finset.equivBitIndices (l - 1), w ^ 2 ^ k = c k ∨ w ^ 2 ^ k = starRingEnd ℂ (c k)) :
    lejaQSum s l (Z.image Complex.re) (-b.re) ≤
      (2 : ℝ) ^ (-(m : ℤ)) * (2 : ℝ) ^ s +
        2 * lejaQSum (s - 1) ((l - 1) / 2)
          ((((Z.erase b).erase (starRingEnd ℂ b)).image (· ^ 2)).image Complex.re)
          (Real.cos (2 * b.arg)) := by
  classical
  obtain ⟨hl1, hs1, hc_norm, hc_top, hc_rel, hZp_set, hbre_not⟩ :=
    isLejaCircleSet_pred_of_bit_zero hZ hl hη hb_norm hb_top hb_rel hZp_mem
  have hl_lt : l < 2 ^ s := ((isLejaCircleSet_def s l Z).mp hZ).1
  set Zp := (Z.erase b).erase (starRingEnd ℂ b)
  have hZp_prod := (isLejaCircleSet_prod_eq_of_data (by omega : l - 1 < 2 ^ s) hη
    hc_norm hc_top hc_rel hZp_mem).2
  have hP_eq : Z.image Complex.re = insert b.re (Zp.image Complex.re) := by
    ext y; simp only [Finset.mem_image, Finset.mem_insert, Zp, Finset.mem_erase]
    constructor
    · rintro ⟨w, hwZ, rfl⟩
      by_cases h1 : w = b
      · exact Or.inl (by rw [h1])
      · by_cases h2 : w = starRingEnd ℂ b
        · exact Or.inl (by rw [h2, Complex.conj_re])
        · exact Or.inr ⟨w, ⟨h2, h1, hwZ⟩, rfl⟩
    · rintro (rfl | ⟨w, ⟨_, _, hwZ⟩, rfl⟩)
      · exact ⟨b, hb_mem, rfl⟩
      · exact ⟨w, hwZ, rfl⟩
  set Pp := Zp.image Complex.re
  have hexp_eq : 2 ^ s + l - 1 - l.popcount =
      2 ^ s + (l - 1) - 1 - (l - 1).popcount := by
    have := Nat.one_le_two_pow (n := s)
    have := Nat.popcount_le_self l
    have := Nat.popcount_pos_iff.mpr hl1
    rw [popcount_sub_one_of_odd hl]; omega
  rw [lejaQSum_def, hP_eq, Finset.sum_insert hbre_not]
  have hterm0 : (|-b.re - b.re| * (2 : ℝ) ^ (2 ^ s + l - 1 - l.popcount) *
      |∏ u ∈ (insert b.re Pp).erase b.re, (b.re - u)|)⁻¹ ≤
      (2 : ℝ) ^ (-(m : ℤ)) * (2 : ℝ) ^ s := by
    rw [Finset.erase_insert hbre_not, hexp_eq, show -b.re - b.re = -(2 * b.re) by ring,
      abs_neg, mul_assoc, ← normNodal_def]
    have hlb := (normNodal_double_angle_lower_bounds hZ hl hη hb_norm hb_top hb_rel
      hZp_set hZp_prod hc_norm).2
    rw [hm] at hlb
    have hpos : (0 : ℝ) < (2 : ℝ) ^ ((m : ℤ) - (s : ℤ)) := by positivity
    calc (|2 * b.re| * normNodal s (l - 1) Pp b.re)⁻¹
        ≤ ((2 : ℝ) ^ ((m : ℤ) - (s : ℤ)))⁻¹ := inv_anti₀ hpos hlb
      _ = (2 : ℝ) ^ (-(m : ℤ)) * (2 : ℝ) ^ s := by
          rw [← zpow_neg, neg_sub, ← zpow_natCast (2 : ℝ) s,
            ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), add_comm]; rfl
  set q := (l - 1) / 2
  have hq_eq : l - 1 = 2 * q := by rcases hl with ⟨k, rfl⟩; omega
  have hs_eq : s = (s - 1) + 1 := by omega
  have hZp_even : IsLejaCircleSet ((s - 1) + 1) (2 * q) Zp := by rwa [← hs_eq, ← hq_eq]
  have hrest_eq : ∑ y ∈ Pp, (|-b.re - y| * (2 : ℝ) ^ (2 ^ s + l - 1 - l.popcount) *
      |∏ u ∈ (insert b.re Pp).erase y, (y - u)|)⁻¹ =
      2 * lejaQSum (s - 1) q ((Zp.image (· ^ 2)).image Complex.re) (2 * b.re ^ 2 - 1) := by
    have hrew : ∀ y ∈ Pp, (|-b.re - y| * (2 : ℝ) ^ (2 ^ s + l - 1 - l.popcount) *
        |∏ u ∈ (insert b.re Pp).erase y, (y - u)|)⁻¹ =
        (|-b.re - y| * |y - b.re| *
          (2 : ℝ) ^ (2 ^ ((s - 1) + 1) + 2 * q - 1 - (2 * q).popcount) *
          |∏ u ∈ Pp.erase y, (y - u)|)⁻¹ := fun y hy ↦ by
      have hy_ne : y ≠ b.re := fun h ↦ hbre_not (h ▸ hy)
      rw [Finset.erase_insert_of_ne hy_ne.symm,
        Finset.prod_insert (fun h ↦ hbre_not (Finset.mem_of_mem_erase h)), abs_mul]
      congr 1; rw [hexp_eq, ← hs_eq, ← hq_eq]; ring
    rw [Finset.sum_congr rfl hrew]
    exact t2_even_qsum_exact hZp_even b.re
  set θ : ℝ := b.arg
  have hb_exp : b = Complex.exp ((θ : ℂ) * Complex.I) :=
    (exp_arg_mul_I_eq_of_norm_eq_one hb_norm).symm
  have hcos2 : 2 * b.re ^ 2 - 1 = Real.cos (2 * θ) := by
    rw [hb_exp, Complex.exp_ofReal_mul_I_re, Real.cos_two_mul]
  rw [hrest_eq, hcos2]
  exact add_le_add_left hterm0 _

private lemma lejaQSum_zero_offset_cos_le {t : ℕ} {W : Finset ℂ}
    (hW : IsLejaCircleSet t 0 W) {φ : ℝ} (hnot : Real.cos φ ∉ W.image Complex.re)
    {η : ℂ} (hη : η = Complex.I ∨ η = -Complex.I)
    (htop : Complex.exp (((((2 ^ t : ℕ) : ℝ) * φ : ℝ) : ℂ) * Complex.I) = η) :
    lejaQSum t 0 (W.image Complex.re) (Real.cos φ) ≤ (2 : ℝ) ^ t := by
  have hW0 : IsLejaCircleSet t (2 ^ t * 0) W := by simpa using hW
  have hfib := lejaQSum_fiber_two_pow_le hW0 le_rfl φ hnot
  have hZ0 : IsLejaCircleSet 0 0 (W.image (· ^ 2 ^ t)) := by
    simpa using (isLejaCircleSet_image_pow_two hW0 le_rfl).1
  have hre0 := isLejaCircleSet_zero_zero_re_eq hZ0
  have hcos_top : Real.cos (((2 ^ t : ℕ) : ℝ) * φ) = 0 := by
    have := congrArg Complex.re htop; rw [Complex.exp_ofReal_mul_I_re] at this
    rcases hη with rfl | rfl <;> simpa using this
  simpa only [mul_zero, Nat.sub_self, hre0, hcos_top, lejaQSum_zero_zero, mul_one] using hfib

/-- Exact $T_2$ recursion bound: for any odd-offset Leja circle set `IsLejaCircleSet s l Z` with
leading bit-`0` point `b`,
`lejaQSum s l (Z.image Complex.re) (-b.re) ≤ (2 - 2 ^ (-l.popcount)) * 2 ^ s`. -/
theorem lejaQSum_odd_neg_le :
    ∀ m s l : ℕ, ∀ Z : Finset ℂ,
      IsLejaCircleSet s l Z → Odd l → l.popcount = m →
      ∀ (η b : ℂ) (c : ℕ → ℂ),
        (η = Complex.I ∨ η = -Complex.I) → ‖b‖ = 1 → b ∈ Z → b ^ 2 ^ s = η →
        (∀ k ∈ Finset.equivBitIndices (l - 1), b ^ 2 ^ k = -c k) →
        (∀ w : ℂ, w ∈ (Z.erase b).erase (starRingEnd ℂ b) ↔
          w ^ 2 ^ (s + 1) = 1 ∨
          ∃ k ∈ Finset.equivBitIndices (l - 1),
            w ^ 2 ^ k = c k ∨ w ^ 2 ^ k = starRingEnd ℂ (c k)) →
        lejaQSum s l (Z.image Complex.re) (-b.re) ≤
          (2 - (2 : ℝ) ^ (-(m : ℤ))) * (2 : ℝ) ^ s := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro s l Z hZ hl hm η b c hη hb_norm hb_mem hb_top hb_rel hZp_mem
    classical
    obtain ⟨hl1, hs1, hc_norm, hc_top, hc_rel, hZp_set, hbre_not⟩ :=
      isLejaCircleSet_pred_of_bit_zero hZ hl hη hb_norm hb_top hb_rel hZp_mem
    have hm1 : 1 ≤ m := hm ▸ Nat.popcount_pos_iff.mpr hl1
    set Zp := (Z.erase b).erase (starRingEnd ℂ b)
    set q := (l - 1) / 2
    have hq_eq : l - 1 = 2 * q := by rcases hl with ⟨k, rfl⟩; omega
    have hs_eq : s = (s - 1) + 1 := by omega
    have hZp_even : IsLejaCircleSet ((s - 1) + 1) (2 * q) Zp := by rwa [← hs_eq, ← hq_eq]
    have hsplit := lejaQSum_odd_neg_split hZ hl hm hη hb_norm hb_mem hb_top hb_rel hZp_mem
    set θ : ℝ := b.arg
    have hb_exp : b = Complex.exp ((θ : ℂ) * Complex.I) :=
      (exp_arg_mul_I_eq_of_norm_eq_one hb_norm).symm
    have hbre_cos : b.re = Real.cos θ := by rw [hb_exp, Complex.exp_ofReal_mul_I_re]
    set Z_half := Zp.image (· ^ 2)
    have hnot_half : Real.cos (2 * θ) ∉ Z_half.image Complex.re := fun hmem ↦ by
      obtain ⟨_, _, _, hiff⟩ := t2_preimage_lejaCircleSet hZp_even
      exact hbre_not ((hiff b.re).mpr
        ⟨by rw [hbre_cos]; exact ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩,
         by rwa [hbre_cos, ← Real.cos_two_mul]⟩)
    rcases eq_or_ne q 0 with hq0 | hq_ne
    · have hl_one : l = 1 := by omega
      have hm_one : m = 1 := by rw [← hm, hl_one, Nat.popcount_one]
      have hZ_half0 : IsLejaCircleSet (s - 1) 0 Z_half := by
        have h1 : IsLejaCircleSet ((s - 1) + 1) (2 ^ 1 * 0) Zp := by simpa [hq0] using hZp_even
        simpa using (isLejaCircleSet_image_pow_two h1 (by omega)).1
      have h0_le := lejaQSum_zero_offset_cos_le hZ_half0 hnot_half hη (by
        rw [← hb_top, hb_exp, ← Complex.exp_nat_mul]; congr 1
        rw [show 2 ^ s = 2 ^ (s - 1) * 2 by rw [← pow_succ, Nat.sub_add_cancel hs1]]
        push_cast; ring)
      have h2_le : 2 * lejaQSum (s - 1) 0 (Z_half.image Complex.re) (Real.cos (2 * θ)) ≤
          (2 : ℝ) ^ s := by
        calc 2 * lejaQSum (s - 1) 0 (Z_half.image Complex.re) (Real.cos (2 * θ))
            ≤ 2 * (2 : ℝ) ^ (s - 1) := by linarith
          _ = (2 : ℝ) ^ s := by rw [← pow_succ', Nat.sub_add_cancel hs1]
      have hsplit0 : lejaQSum s 1 (Z.image Complex.re) (-b.re) ≤
          (2 : ℝ)⁻¹ * (2 : ℝ) ^ s +
            2 * lejaQSum (s - 1) 0 (Z_half.image Complex.re) (Real.cos (2 * θ)) := by
        simpa [hm_one, hl_one] using hsplit
      rw [hl_one, hm_one, Int.natCast_one, show (2 : ℝ) ^ (-(1 : ℤ)) = (2 : ℝ)⁻¹ by norm_num]
      linarith
    · set d := binaryTrailingZeros q
      set l_next := q / 2 ^ d
      have hq_fac : 2 ^ d * l_next = q := Nat.mul_div_cancel' (two_pow_binaryTrailingZeros_dvd q)
      have hl_next_odd : Odd l_next := odd_div_two_pow_binaryTrailingZeros hq_ne
      have hd_lt : d < s - 1 := by
        have h1 := ((isLejaCircleSet_def _ _ _).mp hZp_even).1; rw [pow_succ'] at h1
        exact binaryTrailingZeros_lt_of_lt_two_pow (Nat.pos_of_ne_zero hq_ne) (by omega)
      have hl_fac : 2 ^ (d + 1) * l_next = l - 1 := by rw [hq_eq, ← hq_fac, pow_succ', mul_assoc]
      have hZ_half_set : IsLejaCircleSet (s - 1) (2 ^ d * l_next) Z_half := by
        have h1 : IsLejaCircleSet ((s - 1) + 1) (2 ^ 1 * q) Zp := by simpa using hZp_even
        simpa [hq_fac] using (isLejaCircleSet_image_pow_two h1 (by omega)).1
      have hfib := lejaQSum_fiber_two_pow_le hZ_half_set hd_lt.le (2 * θ) hnot_half
      have hZ_next_eq : Z_half.image (· ^ 2 ^ d) = Zp.image (· ^ 2 ^ (d + 1)) := by
        dsimp only [Z_half]; rw [Finset.image_image]
        congr 1; ext w; dsimp only [Function.comp_apply]; rw [← pow_mul, ← pow_succ']
      obtain ⟨hZ_next_set, hm_next, hbn_norm, hbn_mem, hbn_top, hb_next_rel, hbn_rel,
        hZ_next_erase⟩ := odd_reduce_next_data hl hl_fac hl_next_odd (by omega)
          hη hc_norm hc_top hc_rel hb_rel hZp_mem hZp_set
      have hcos_next : Real.cos (((2 ^ d : ℕ) : ℝ) * (2 * θ)) = -(c (d + 1)).re := by
        have hce : Complex.exp (((((2 ^ d : ℕ) : ℝ) * (2 * θ) : ℝ) : ℂ) * Complex.I) =
            -c (d + 1) := by
          rw [← hb_next_rel, hb_exp, ← Complex.exp_nat_mul]; congr 1
          rw [pow_succ]; push_cast; ring
        have := congrArg Complex.re hce
        rw [Complex.exp_ofReal_mul_I_re, Complex.neg_re] at this; exact this
      have hih := ih (m - 1) (by omega) (s - (d + 1)) l_next (Zp.image (· ^ 2 ^ (d + 1)))
        hZ_next_set hl_next_odd (hm ▸ hm_next) η (c (d + 1)) (fun k ↦ c ((d + 1) + k))
        hη hbn_norm hbn_mem hbn_top hbn_rel hZ_next_erase
      rw [hZ_next_eq, hcos_next, show s - 1 - d = s - (d + 1) by omega] at hfib
      have hpow_comb : 2 * ((2 : ℝ) ^ d * (2 : ℝ) ^ (s - (d + 1))) = (2 : ℝ) ^ s := by
        rw [← pow_add, ← pow_succ', show d + (s - (d + 1)) + 1 = s by omega]
      have h2_le : 2 * lejaQSum (s - 1) q (Z_half.image Complex.re) (Real.cos (2 * θ)) ≤
          (2 - (2 : ℝ) ^ (-((m - 1 : ℕ) : ℤ))) * (2 : ℝ) ^ s := by
        rw [← hq_fac]
        calc 2 * lejaQSum (s - 1) (2 ^ d * l_next) (Z_half.image Complex.re) (Real.cos (2 * θ))
            ≤ 2 * ((2 : ℝ) ^ d * lejaQSum (s - (d + 1)) l_next
                ((Zp.image (· ^ 2 ^ (d + 1))).image Complex.re) (-(c (d + 1)).re)) :=
              mul_le_mul_of_nonneg_left hfib (by norm_num)
          _ ≤ 2 * ((2 : ℝ) ^ d * ((2 - (2 : ℝ) ^ (-((m - 1 : ℕ) : ℤ))) *
                (2 : ℝ) ^ (s - (d + 1)))) := by gcongr
          _ = (2 - (2 : ℝ) ^ (-((m - 1 : ℕ) : ℤ))) *
                (2 * ((2 : ℝ) ^ d * (2 : ℝ) ^ (s - (d + 1)))) := by ring
          _ = (2 - (2 : ℝ) ^ (-((m - 1 : ℕ) : ℤ))) * (2 : ℝ) ^ s := by rw [hpow_comb]
      have hpow_half : (2 : ℝ) ^ (-((m - 1 : ℕ) : ℤ)) = 2 * (2 : ℝ) ^ (-(m : ℤ)) := by
        rw [show (-((m - 1 : ℕ) : ℤ)) = (1 : ℤ) + (-(m : ℤ)) by omega,
          zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]
      rw [hpow_half] at h2_le; linarith

/-- Odd-offset predecessor recursion bound: for any odd-offset Leja circle set
`IsLejaCircleSet s l Z` with leading bit-`0` point `b` and `Z_prev = (Z.erase b).erase (star b)`,
`lejaQSum s (l - 1) (Z_prev.image Complex.re) b.re ≤ (2 - 2 ^ (1 - l.popcount)) * 2 ^ s`. -/
theorem lejaQSum_prev_le {s l : ℕ} {Z : Finset ℂ} (hZ : IsLejaCircleSet s l Z) (hl : Odd l)
    {η b : ℂ} {c : ℕ → ℂ} (hη : η = Complex.I ∨ η = -Complex.I)
    (hb_norm : ‖b‖ = 1) (hb_top : b ^ 2 ^ s = η)
    (hb_rel : ∀ k ∈ Finset.equivBitIndices (l - 1), b ^ 2 ^ k = -c k)
    (hZp_mem : ∀ w : ℂ, w ∈ (Z.erase b).erase (starRingEnd ℂ b) ↔
      w ^ 2 ^ (s + 1) = 1 ∨
      ∃ k ∈ Finset.equivBitIndices (l - 1), w ^ 2 ^ k = c k ∨ w ^ 2 ^ k = starRingEnd ℂ (c k)) :
    lejaQSum s (l - 1) (((Z.erase b).erase (starRingEnd ℂ b)).image Complex.re) b.re ≤
      (2 - (2 : ℝ) ^ (1 - (l.popcount : ℤ))) * (2 : ℝ) ^ s := by
  classical
  obtain ⟨hl1, _, hc_norm, hc_top, hc_rel, hZp_set, hbre_not⟩ :=
    isLejaCircleSet_pred_of_bit_zero hZ hl hη hb_norm hb_top hb_rel hZp_mem
  have hl_lt : l < 2 ^ s := ((isLejaCircleSet_def s l Z).mp hZ).1
  set Zp := (Z.erase b).erase (starRingEnd ℂ b)
  set θ : ℝ := b.arg
  have hb_exp : b = Complex.exp ((θ : ℂ) * Complex.I) :=
    (exp_arg_mul_I_eq_of_norm_eq_one hb_norm).symm
  have hbre_cos : b.re = Real.cos θ := by rw [hb_exp, Complex.exp_ofReal_mul_I_re]
  rw [hbre_cos]
  rcases eq_or_ne (l - 1) 0 with hl0 | hl_ne
  · have hl_one : l = 1 := by omega
    have hZp0 : IsLejaCircleSet s 0 Zp := by simpa [hl0] using hZp_set
    have h0 := lejaQSum_zero_offset_cos_le hZp0 (hbre_cos ▸ hbre_not) hη (by
      rw [← hb_top, hb_exp, ← Complex.exp_nat_mul]; congr 1; push_cast; ring)
    rw [hl0, hl_one, Nat.popcount_one]; norm_num; exact h0
  · set d := binaryTrailingZeros (l - 1)
    set l_next := (l - 1) / 2 ^ d
    have hl_fac : 2 ^ d * l_next = l - 1 := Nat.mul_div_cancel' (two_pow_binaryTrailingZeros_dvd _)
    have hl_next_odd : Odd l_next := odd_div_two_pow_binaryTrailingZeros hl_ne
    have hd_lt : d < s := binaryTrailingZeros_lt_of_lt_two_pow (Nat.pos_of_ne_zero hl_ne) (by omega)
    have hZp_fac : IsLejaCircleSet s (2 ^ d * l_next) Zp := by rwa [hl_fac]
    have hfib := lejaQSum_fiber_two_pow_le hZp_fac hd_lt.le θ (hbre_cos ▸ hbre_not)
    obtain ⟨hZ_next_set, hm_next, hbn_norm, hbn_mem, hbn_top, hb_next_rel, hbn_rel,
      hZ_next_erase⟩ := odd_reduce_next_data hl hl_fac hl_next_odd hd_lt
        hη hc_norm hc_top hc_rel hb_rel hZp_mem hZp_set
    have hcos_next : Real.cos (((2 ^ d : ℕ) : ℝ) * θ) = -(c d).re := by
      have hce : Complex.exp (((((2 ^ d : ℕ) : ℝ) * θ : ℝ) : ℂ) * Complex.I) = -c d := by
        rw [← hb_next_rel, hb_exp, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
      have := congrArg Complex.re hce
      rw [Complex.exp_ofReal_mul_I_re, Complex.neg_re] at this; exact this
    have hbd := lejaQSum_odd_neg_le (l.popcount - 1) (s - d) l_next (Zp.image (· ^ 2 ^ d))
      hZ_next_set hl_next_odd hm_next η (c d) (fun k ↦ c (d + k))
      hη hbn_norm hbn_mem hbn_top hbn_rel hZ_next_erase
    have hm1 : 1 ≤ l.popcount := Nat.popcount_pos_iff.mpr hl1
    rw [show -((l.popcount - 1 : ℕ) : ℤ) = 1 - (l.popcount : ℤ) by omega] at hbd
    calc lejaQSum s (l - 1) (Zp.image Complex.re) (Real.cos θ)
        = lejaQSum s (2 ^ d * l_next) (Zp.image Complex.re) (Real.cos θ) := by rw [hl_fac]
      _ ≤ (2 : ℝ) ^ d * lejaQSum (s - d) l_next ((Zp.image (· ^ 2 ^ d)).image Complex.re)
            (-(c d).re) := by rwa [hcos_next] at hfib
      _ ≤ (2 : ℝ) ^ d * ((2 - (2 : ℝ) ^ (1 - (l.popcount : ℤ))) * (2 : ℝ) ^ (s - d)) := by
          gcongr
      _ = (2 - (2 : ℝ) ^ (1 - (l.popcount : ℤ))) * ((2 : ℝ) ^ d * (2 : ℝ) ^ (s - d)) := by
          ring
      _ = (2 - (2 : ℝ) ^ (1 - (l.popcount : ℤ))) * (2 : ℝ) ^ s := by
          rw [← pow_add, Nat.add_sub_of_le hd_lt.le]

end Leja

end
