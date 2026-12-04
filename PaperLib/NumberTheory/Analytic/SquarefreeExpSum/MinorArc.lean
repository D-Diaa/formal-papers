module

public import PaperLib.NumberTheory.Analytic.SquarefreeExpSum.Basic

import PaperLib.NumberTheory.Analytic.FareyArcs.ReciprocalSum
import PaperLib.NumberTheory.Analytic.SquarefreeExpSum.SmallDivisor
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Dyadic Large-Divisor Estimate and Minor-Arc Brüdern–Perelli Bounds

This module completes the proof of the Brüdern–Perelli squarefree exponential sum estimate on
rational approximations and Farey minor arcs:

- **Dyadic large-divisor Cauchy–Schwarz dispersion (`S₂`)**: splits
  $\lfloor \sqrt{X/(4Q)} \rfloor_+ < d \le \lfloor \sqrt{X} \rfloor_+$ into dyadic blocks,
  interchanges sums, applies Cauchy–Schwarz and difference-of-squares divisor counting
  $k = d_1^2 - d_2^2 = (d_1 - d_2)(d_1 + d_2)$, and applies
  `CircleMethod.sum_Icc_expSumCap_const_le`.
- **Main theorems**:
  - `CircleMethod.norm_sqfreeExpSum_le_of_rat_approx`: rational-approximation estimate
    $\|S_{\mu^2}(X; \theta)\| \le C X^{1 + \varepsilon} / Q$ for $X \ge 1$, $1 \le Q \le X^{3/7}$.
  - `CircleMethod.norm_sqfreeExpSum_le_of_mem_minorArcs`: minor-arc cancellation bound on
    `CircleMethod.minorArcs ⌊Q⌋₊ (X / Q)` for $X \ge 0$ and $1 \le Q \le X^{3/7}$.
  - `CircleMethod.exists_mem_minorArcs_norm_sqfreeExpSum_le`: non-vacuity witness at
    $(X, Q, \theta) = (5, 1, 1/2)$.

## Main declarations

- `CircleMethod.norm_sqfreeExpSum_le_of_rat_approx`: Brüdern–Perelli rational-approximation bound.
- `CircleMethod.norm_sqfreeExpSum_le_of_mem_minorArcs`: Brüdern–Perelli minor-arc bound.
- `CircleMethod.exists_mem_minorArcs_norm_sqfreeExpSum_le`: non-vacuity witness.
-/

public section

namespace CircleMethod

/-! ### Piece `S₂`: dyadic Cauchy–Schwarz range -/

private lemma sum_Ioc_eq_sum_range_Ioc {E : Type*} [AddCommMonoid E]
    (a : ℕ → ℕ) (J : ℕ) (hmono : ∀ j < J, a j ≤ a (j + 1)) (g : ℕ → E) :
    ∑ d ∈ Finset.Ioc (a 0) (a J), g d =
      ∑ j ∈ Finset.range J, ∑ d ∈ Finset.Ioc (a j) (a (j + 1)), g d := by
  induction J with
  | zero => simp
  | succ J ih =>
    have h0J : a 0 ≤ a J := by
      clear ih
      induction J with
      | zero => exact le_rfl
      | succ k ihk => exact (ihk fun j hj ↦ hmono j (by omega)).trans (hmono k (by omega))
    rw [Finset.sum_range_succ, ← ih (fun j hj ↦ hmono j (by omega)),
      ← Finset.sum_union (Finset.Ioc_disjoint_Ioc_of_le le_rfl),
      Finset.Ioc_union_Ioc_eq_Ioc h0J (hmono J (by omega))]

private lemma dyadic_block_cs_expand {X R R' θ : ℝ}
    (hX : 0 ≤ X) (hR1 : 1 ≤ R) :
    let I_d := Finset.Ioc ⌊R⌋₊ ⌊R'⌋₊
    ‖∑ d ∈ I_d, (ArithmeticFunction.moebius d : ℂ) *
        ∑ m ∈ Finset.Icc 1 ⌊X / (d : ℝ) ^ 2⌋₊, stdExp (((d : ℝ) ^ 2 * m) * θ)‖ ^ 2 ≤
      (X / R ^ 2) *
        ∑ d₁ ∈ I_d, ∑ d₂ ∈ I_d,
          Real.expSumCap (X / R ^ 2) (((d₁ : ℝ) ^ 2 - (d₂ : ℝ) ^ 2) * θ) := by
  intro I_d
  set M : ℕ := ⌊X / R ^ 2⌋₊
  have hR_pos : 0 < R := zero_lt_one.trans_le hR1
  have hM_le : (M : ℝ) ≤ X / R ^ 2 := Nat.floor_le (div_nonneg hX (sq_nonneg R))
  have hd_gt_R : ∀ d ∈ I_d, R < (d : ℝ) := fun d hd ↦ by
    have hfl : ⌊R⌋₊ + 1 ≤ d := (Finset.mem_Ioc.mp hd).1
    exact (Nat.lt_floor_add_one R).trans_le (by exact_mod_cast hfl)
  have hsub_M : ∀ d ∈ I_d, Finset.Icc 1 ⌊X / (d : ℝ) ^ 2⌋₊ ⊆ Finset.Icc 1 M := fun d hd m hm ↦ by
    rw [Finset.mem_Icc] at hm ⊢
    have hdr := hd_gt_R d hd
    have hdiv_le : X / (d : ℝ) ^ 2 ≤ X / R ^ 2 :=
      div_le_div_of_nonneg_left hX (sq_pos_of_pos hR_pos)
        (sq_le_sq' (by linarith) hdr.le)
    exact ⟨hm.1, hm.2.trans (Nat.floor_mono hdiv_le)⟩
  have hswap :
      ∑ d ∈ I_d, (ArithmeticFunction.moebius d : ℂ) *
          ∑ m ∈ Finset.Icc 1 ⌊X / (d : ℝ) ^ 2⌋₊, stdExp (((d : ℝ) ^ 2 * m) * θ) =
        ∑ m ∈ Finset.Icc 1 M, ∑ d ∈ I_d,
          if m ≤ ⌊X / (d : ℝ) ^ 2⌋₊ then
            (ArithmeticFunction.moebius d : ℂ) * stdExp (((d : ℝ) ^ 2 * m) * θ)
          else 0 := by
    have h1 : ∀ d ∈ I_d,
        (ArithmeticFunction.moebius d : ℂ) *
            ∑ m ∈ Finset.Icc 1 ⌊X / (d : ℝ) ^ 2⌋₊, stdExp (((d : ℝ) ^ 2 * m) * θ) =
          ∑ m ∈ Finset.Icc 1 M,
            if m ≤ ⌊X / (d : ℝ) ^ 2⌋₊ then
              (ArithmeticFunction.moebius d : ℂ) * stdExp (((d : ℝ) ^ 2 * m) * θ)
            else 0 := by
      intro d hd
      rw [Finset.mul_sum, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext m
      simp only [Finset.mem_filter, Finset.mem_Icc]
      constructor
      · intro hm
        have hm' := hsub_M d hd (Finset.mem_Icc.mpr hm)
        rw [Finset.mem_Icc] at hm'
        exact ⟨hm', hm.2⟩
      · rintro ⟨⟨hm1, _⟩, hm2⟩
        exact ⟨hm1, hm2⟩
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  have hcs :
      ‖∑ m ∈ Finset.Icc 1 M, ∑ d ∈ I_d,
          if m ≤ ⌊X / (d : ℝ) ^ 2⌋₊ then
            (ArithmeticFunction.moebius d : ℂ) * stdExp (((d : ℝ) ^ 2 * m) * θ)
          else 0‖ ^ 2 ≤
        (M : ℝ) * ∑ m ∈ Finset.Icc 1 M,
          ‖∑ d ∈ I_d,
            if m ≤ ⌊X / (d : ℝ) ^ 2⌋₊ then
              (ArithmeticFunction.moebius d : ℂ) * stdExp (((d : ℝ) ^ 2 * m) * θ)
            else 0‖ ^ 2 := by
    have htri := norm_sum_le (Finset.Icc 1 M) (fun m ↦ ∑ d ∈ I_d,
      if m ≤ ⌊X / (d : ℝ) ^ 2⌋₊ then
        (ArithmeticFunction.moebius d : ℂ) * stdExp (((d : ℝ) ^ 2 * m) * θ)
      else 0)
    have hsq := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Icc 1 M) (fun _ ↦ (1 : ℝ)) fun m ↦
      ‖∑ d ∈ I_d, if m ≤ ⌊X / (d : ℝ) ^ 2⌋₊ then
        (ArithmeticFunction.moebius d : ℂ) * stdExp (((d : ℝ) ^ 2 * m) * θ) else 0‖
    simp only [one_mul, one_pow, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul,
      mul_one] at hsq
    exact (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans hsq
  have hsq_re : ∀ z : ℂ, ‖z‖ ^ 2 = (z * star z).re := fun z ↦ by
    rw [← Complex.normSq_eq_norm_sq, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
  have hexpand :
      ∑ m ∈ Finset.Icc 1 M,
        ‖∑ d ∈ I_d,
          if m ≤ ⌊X / (d : ℝ) ^ 2⌋₊ then
            (ArithmeticFunction.moebius d : ℂ) * stdExp (((d : ℝ) ^ 2 * m) * θ)
          else 0‖ ^ 2 =
      ∑ d₁ ∈ I_d, ∑ d₂ ∈ I_d,
        ((ArithmeticFunction.moebius d₁ : ℝ) * (ArithmeticFunction.moebius d₂ : ℝ)) *
          (∑ m ∈ Finset.Icc 1 (min M (min ⌊X / (d₁ : ℝ) ^ 2⌋₊ ⌊X / (d₂ : ℝ) ^ 2⌋₊)),
            stdExp ((m : ℝ) * (((d₁ : ℝ) ^ 2 - (d₂ : ℝ) ^ 2) * θ))).re := by
    have hterm : ∀ m ∈ Finset.Icc 1 M,
        ‖∑ d ∈ I_d,
          if m ≤ ⌊X / (d : ℝ) ^ 2⌋₊ then
            (ArithmeticFunction.moebius d : ℂ) * stdExp (((d : ℝ) ^ 2 * m) * θ)
          else 0‖ ^ 2 =
        ∑ d₁ ∈ I_d, ∑ d₂ ∈ I_d,
          if m ≤ ⌊X / (d₁ : ℝ) ^ 2⌋₊ ∧ m ≤ ⌊X / (d₂ : ℝ) ^ 2⌋₊ then
            ((ArithmeticFunction.moebius d₁ : ℝ) * (ArithmeticFunction.moebius d₂ : ℝ)) *
              (stdExp ((m : ℝ) * (((d₁ : ℝ) ^ 2 - (d₂ : ℝ) ^ 2) * θ))).re
          else 0 := by
      intro m _
      rw [hsq_re, star_sum, Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun d₁ _ ↦ ?_
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun d₂ _ ↦ ?_
      by_cases h1 : m ≤ ⌊X / (d₁ : ℝ) ^ 2⌋₊ <;> by_cases h2 : m ≤ ⌊X / (d₂ : ℝ) ^ 2⌋₊
      · have hstar_int : star (ArithmeticFunction.moebius d₂ : ℂ) =
            (ArithmeticFunction.moebius d₂ : ℂ) := by
          rw [← Complex.ofReal_intCast, Complex.star_def, Complex.conj_ofReal]
        simp only [h1, h2, and_self, ↓reduceIte, star_mul', hstar_int, star_stdExp]
        have hexp :
            ((ArithmeticFunction.moebius d₁ : ℂ) * stdExp (((d₁ : ℝ) ^ 2 * m) * θ)) *
              ((ArithmeticFunction.moebius d₂ : ℂ) * stdExp (-(((d₂ : ℝ) ^ 2 * m) * θ))) =
            (((ArithmeticFunction.moebius d₁ : ℝ) *
                (ArithmeticFunction.moebius d₂ : ℝ) : ℝ) : ℂ) *
              stdExp ((m : ℝ) * (((d₁ : ℝ) ^ 2 - (d₂ : ℝ) ^ 2) * θ)) := by
          calc ((ArithmeticFunction.moebius d₁ : ℂ) * stdExp (((d₁ : ℝ) ^ 2 * m) * θ)) *
                ((ArithmeticFunction.moebius d₂ : ℂ) * stdExp (-(((d₂ : ℝ) ^ 2 * m) * θ)))
              = (((ArithmeticFunction.moebius d₁ : ℝ) *
                  (ArithmeticFunction.moebius d₂ : ℝ) : ℝ) : ℂ) *
                  (stdExp (((d₁ : ℝ) ^ 2 * m) * θ) * stdExp (-(((d₂ : ℝ) ^ 2 * m) * θ))) := by
                push_cast; ring
            _ = (((ArithmeticFunction.moebius d₁ : ℝ) *
                  (ArithmeticFunction.moebius d₂ : ℝ) : ℝ) : ℂ) *
                  stdExp ((m : ℝ) * (((d₁ : ℝ) ^ 2 - (d₂ : ℝ) ^ 2) * θ)) := by
                rw [← stdExp_add]; congr 2; ring
        rw [hexp, Complex.re_ofReal_mul]
      · simp [h1, h2]
      · simp [h1, h2]
      · simp [h1, h2]
    rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun d₁ _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d₂ _ ↦ ?_
    rw [← Finset.sum_filter]
    have hfilt_m : (Finset.Icc 1 M).filter
        (fun m ↦ m ≤ ⌊X / (d₁ : ℝ) ^ 2⌋₊ ∧ m ≤ ⌊X / (d₂ : ℝ) ^ 2⌋₊) =
        Finset.Icc 1 (min M (min ⌊X / (d₁ : ℝ) ^ 2⌋₊ ⌊X / (d₂ : ℝ) ^ 2⌋₊)) := by
      ext m; simp only [Finset.mem_filter, Finset.mem_Icc, le_min_iff]; tauto
    rw [hfilt_m, ← Finset.mul_sum, ← Complex.re_sum]
  have hinner_bound : ∀ d₁ ∈ I_d, ∀ d₂ ∈ I_d,
      ((ArithmeticFunction.moebius d₁ : ℝ) * (ArithmeticFunction.moebius d₂ : ℝ)) *
        (∑ m ∈ Finset.Icc 1 (min M (min ⌊X / (d₁ : ℝ) ^ 2⌋₊ ⌊X / (d₂ : ℝ) ^ 2⌋₊)),
          stdExp ((m : ℝ) * (((d₁ : ℝ) ^ 2 - (d₂ : ℝ) ^ 2) * θ))).re ≤
      Real.expSumCap (X / R ^ 2) (((d₁ : ℝ) ^ 2 - (d₂ : ℝ) ^ 2) * θ) := by
    intro d₁ _ d₂ _
    set B : ℕ := min M (min ⌊X / (d₁ : ℝ) ^ 2⌋₊ ⌊X / (d₂ : ℝ) ^ 2⌋₊)
    have hmu1 : |(ArithmeticFunction.moebius d₁ : ℝ)| ≤ 1 := by
      exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d₁)
    have hmu2 : |(ArithmeticFunction.moebius d₂ : ℝ)| ≤ 1 := by
      exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d₂)
    have hprod_le :
        |(ArithmeticFunction.moebius d₁ : ℝ) * (ArithmeticFunction.moebius d₂ : ℝ)| ≤ 1 := by
      rw [abs_mul]
      calc |(ArithmeticFunction.moebius d₁ : ℝ)| * |(ArithmeticFunction.moebius d₂ : ℝ)|
          ≤ 1 * 1 := mul_le_mul hmu1 hmu2 (abs_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    have hbij :
        ∑ m ∈ Finset.Icc 1 B, stdExp ((m : ℝ) * (((d₁ : ℝ) ^ 2 - (d₂ : ℝ) ^ 2) * θ)) =
          ∑ m ∈ Finset.Ioc (0 : ℤ) (B : ℤ),
            stdExp (m * (((d₁ : ℝ) ^ 2 - (d₂ : ℝ) ^ 2) * θ)) := by
      refine Finset.sum_nbij (Nat.cast : ℕ → ℤ) ?_ ?_ ?_ ?_
      · intro m hm; rw [Finset.mem_Icc] at hm; rw [Finset.mem_Ioc]; omega
      · exact fun _ _ _ _ h ↦ Int.ofNat.inj h
      · intro z hz
        rw [Set.mem_image]
        rw [Finset.mem_coe, Finset.mem_Ioc] at hz
        exact ⟨z.toNat, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩),
          Int.toNat_of_nonneg (by omega)⟩
      · intro m _; rfl
    have hnorm :
        |(∑ m ∈ Finset.Icc 1 B, stdExp ((m : ℝ) * (((d₁ : ℝ) ^ 2 - (d₂ : ℝ) ^ 2) * θ))).re| ≤
          Real.expSumCap (X / R ^ 2) (((d₁ : ℝ) ^ 2 - (d₂ : ℝ) ^ 2) * θ) := by
      refine (Complex.abs_re_le_norm _).trans ?_
      rw [hbij]
      refine (norm_sum_Ioc_stdExp_le_expSumCap (by omega) _).trans (Real.expSumCap_mono_left ?_ _)
      have hBM : (B : ℝ) ≤ M := by exact_mod_cast min_le_left M _
      simpa using hBM.trans hM_le
    calc ((ArithmeticFunction.moebius d₁ : ℝ) * (ArithmeticFunction.moebius d₂ : ℝ)) *
          (∑ m ∈ Finset.Icc 1 B, stdExp ((m : ℝ) * (((d₁ : ℝ) ^ 2 - (d₂ : ℝ) ^ 2) * θ))).re
        ≤ |((ArithmeticFunction.moebius d₁ : ℝ) * (ArithmeticFunction.moebius d₂ : ℝ)) *
            (∑ m ∈ Finset.Icc 1 B,
              stdExp ((m : ℝ) * (((d₁ : ℝ) ^ 2 - (d₂ : ℝ) ^ 2) * θ))).re| := le_abs_self _
      _ = |(ArithmeticFunction.moebius d₁ : ℝ) * (ArithmeticFunction.moebius d₂ : ℝ)| *
            |(∑ m ∈ Finset.Icc 1 B,
              stdExp ((m : ℝ) * (((d₁ : ℝ) ^ 2 - (d₂ : ℝ) ^ 2) * θ))).re| := abs_mul _ _
      _ ≤ 1 * Real.expSumCap (X / R ^ 2) (((d₁ : ℝ) ^ 2 - (d₂ : ℝ) ^ 2) * θ) :=
          mul_le_mul hprod_le hnorm (abs_nonneg _) zero_le_one
      _ = Real.expSumCap (X / R ^ 2) (((d₁ : ℝ) ^ 2 - (d₂ : ℝ) ^ 2) * θ) := one_mul _
  have hsum_le :
      ∑ m ∈ Finset.Icc 1 M, ‖∑ d ∈ I_d,
        if m ≤ ⌊X / (d : ℝ) ^ 2⌋₊ then
          (ArithmeticFunction.moebius d : ℂ) * stdExp (((d : ℝ) ^ 2 * m) * θ) else 0‖ ^ 2 ≤
      ∑ d₁ ∈ I_d, ∑ d₂ ∈ I_d, Real.expSumCap (X / R ^ 2) (((d₁ : ℝ) ^ 2 - (d₂ : ℝ) ^ 2) * θ) := by
    rw [hexpand]
    exact Finset.sum_le_sum fun d₁ hd₁ ↦ Finset.sum_le_sum fun d₂ hd₂ ↦ hinner_bound d₁ hd₁ d₂ hd₂
  rw [hswap]
  refine hcs.trans ?_
  exact mul_le_mul hM_le hsum_le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)

private lemma sum_I_d_diag_off_split {X R R' θ : ℝ} :
    let I_d := Finset.Ioc ⌊R⌋₊ ⌊R'⌋₊
    ∑ d₁ ∈ I_d, ∑ d₂ ∈ I_d, Real.expSumCap (X / R ^ 2) (((d₁ : ℝ) ^ 2 - (d₂ : ℝ) ^ 2) * θ) =
      (∑ _d ∈ I_d, X / R ^ 2) +
        2 * ∑ p ∈ (I_d ×ˢ I_d).filter (fun p ↦ p.2 < p.1),
          Real.expSumCap (X / R ^ 2) (((p.1 : ℝ) ^ 2 - (p.2 : ℝ) ^ 2) * θ) := by
  intro I_d
  have hdecomp : ∀ d₁ ∈ I_d,
      ∑ d₂ ∈ I_d, Real.expSumCap (X / R ^ 2) (((d₁ : ℝ) ^ 2 - (d₂ : ℝ) ^ 2) * θ) =
        X / R ^ 2 +
          (∑ d₂ ∈ I_d with d₂ < d₁,
            Real.expSumCap (X / R ^ 2) (((d₁ : ℝ) ^ 2 - (d₂ : ℝ) ^ 2) * θ)) +
          ∑ d₂ ∈ I_d with d₁ < d₂,
            Real.expSumCap (X / R ^ 2) (((d₂ : ℝ) ^ 2 - (d₁ : ℝ) ^ 2) * θ) := by
    intro d₁ hd₁
    have hpart : I_d = insert d₁ ((I_d.filter (· < d₁)) ∪ (I_d.filter (d₁ < ·))) := by
      ext d₂
      simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro h
        rcases lt_trichotomy d₂ d₁ with hlt | rfl | hgt
        · exact Or.inr (Or.inl ⟨h, hlt⟩)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr ⟨h, hgt⟩)
      · rintro (rfl | ⟨h, _⟩ | ⟨h, _⟩) <;> assumption
    have hdisj1 : d₁ ∉ (I_d.filter (· < d₁)) ∪ (I_d.filter (d₁ < ·)) := by
      simp only [Finset.mem_union, Finset.mem_filter]; omega
    have hdisj2 : Disjoint (I_d.filter (· < d₁)) (I_d.filter (d₁ < ·)) := by
      rw [Finset.disjoint_left]; intro d₂ h1 h2; rw [Finset.mem_filter] at h1 h2; omega
    conv_lhs => rw [hpart]
    rw [Finset.sum_insert hdisj1, Finset.sum_union hdisj2]
    have hdiag : Real.expSumCap (X / R ^ 2) (((d₁ : ℝ) ^ 2 - (d₁ : ℝ) ^ 2) * θ) = X / R ^ 2 := by
      simp
    have hneg : ∀ d₂ ∈ I_d.filter (d₁ < ·),
        Real.expSumCap (X / R ^ 2) (((d₁ : ℝ) ^ 2 - (d₂ : ℝ) ^ 2) * θ) =
          Real.expSumCap (X / R ^ 2) (((d₂ : ℝ) ^ 2 - (d₁ : ℝ) ^ 2) * θ) := by
      intro d₂ _
      rw [show ((d₁ : ℝ) ^ 2 - (d₂ : ℝ) ^ 2) * θ = -(((d₂ : ℝ) ^ 2 - (d₁ : ℝ) ^ 2) * θ) by ring,
        Real.expSumCap_neg_right]
    rw [hdiag, Finset.sum_congr rfl hneg]
    ring
  rw [Finset.sum_congr rfl hdecomp]
  simp only [Finset.sum_add_distrib]
  have hlt_eq :
      ∑ d₁ ∈ I_d, ∑ d₂ ∈ I_d with d₁ < d₂,
          Real.expSumCap (X / R ^ 2) (((d₂ : ℝ) ^ 2 - (d₁ : ℝ) ^ 2) * θ) =
        ∑ d₂ ∈ I_d, ∑ d₁ ∈ I_d with d₁ < d₂,
          Real.expSumCap (X / R ^ 2) (((d₂ : ℝ) ^ 2 - (d₁ : ℝ) ^ 2) * θ) := by
    simp_rw [Finset.sum_filter]
    exact Finset.sum_comm
  have hprod_eq :
      ∑ p ∈ (I_d ×ˢ I_d).filter (fun p ↦ p.2 < p.1),
          Real.expSumCap (X / R ^ 2) (((p.1 : ℝ) ^ 2 - (p.2 : ℝ) ^ 2) * θ) =
        ∑ d₁ ∈ I_d, ∑ d₂ ∈ I_d with d₂ < d₁,
          Real.expSumCap (X / R ^ 2) (((d₁ : ℝ) ^ 2 - (d₂ : ℝ) ^ 2) * θ) := by
    rw [Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun d₁ _ ↦ ?_
    rw [Finset.sum_filter]
  rw [hlt_eq, ← hprod_eq]
  ring

private lemma dyadic_block_diag_le {X Q R R' : ℝ}
    (hX_pos : 0 < X) (hQ_pos : 0 < Q) (hQX : Q ≤ X ^ (3 / 7 : ℝ)) (hR1 : 1 ≤ R)
    (hXQ_R2 : X / (4 * Q) ≤ R ^ 2) (hR'_le_2R : R' ≤ 2 * R) :
    (X / R ^ 2) * ∑ _d ∈ Finset.Ioc ⌊R⌋₊ ⌊R'⌋₊, X / R ^ 2 ≤ 16 * (X ^ 2 / Q ^ 2) := by
  have hR_pos : 0 < R := by linarith
  have hR2_inv : 1 / R ^ 2 ≤ 4 * Q / X := by
    rw [div_le_div_iff₀ (sq_pos_of_pos hR_pos) hX_pos]
    have := mul_le_mul_of_nonneg_left hXQ_R2 (by positivity : 0 ≤ 4 * Q)
    rw [mul_div_cancel₀ _ (by positivity : 4 * Q ≠ 0)] at this
    linarith
  have hQ_pow : Q ^ (7 / 2 : ℝ) ≤ X ^ (3 / 2 : ℝ) := by
    calc Q ^ (7 / 2 : ℝ)
        ≤ (X ^ (3 / 7 : ℝ)) ^ (7 / 2 : ℝ) :=
          Real.rpow_le_rpow (by positivity) hQX (by norm_num)
      _ = X ^ (3 / 2 : ℝ) := by rw [← Real.rpow_mul hX_pos.le]; norm_num
  have hQ7_X3 : X ^ (1 / 2 : ℝ) * Q ^ (3 / 2 : ℝ) ≤ X ^ 2 / Q ^ 2 := by
    rw [le_div_iff₀ (sq_pos_of_pos hQ_pos)]
    have h1 : Q ^ (3 / 2 : ℝ) * Q ^ 2 = Q ^ (7 / 2 : ℝ) := by
      rw [← Real.rpow_natCast Q 2, ← Real.rpow_add hQ_pos]; norm_num
    have h2 : X ^ (1 / 2 : ℝ) * X ^ (3 / 2 : ℝ) = X ^ 2 := by
      rw [← Real.rpow_add hX_pos, show (1 / 2 : ℝ) + 3 / 2 = 2 by norm_num, Real.rpow_two]
    calc X ^ (1 / 2 : ℝ) * Q ^ (3 / 2 : ℝ) * Q ^ 2
        = X ^ (1 / 2 : ℝ) * (Q ^ (3 / 2 : ℝ) * Q ^ 2) := by ring
      _ = X ^ (1 / 2 : ℝ) * Q ^ (7 / 2 : ℝ) := by rw [h1]
      _ ≤ X ^ (1 / 2 : ℝ) * X ^ (3 / 2 : ℝ) := by gcongr
      _ = X ^ 2 := h2
  set I_d := Finset.Ioc ⌊R⌋₊ ⌊R'⌋₊
  have hsub_Id : I_d ⊆ Finset.Icc 1 ⌊2 * R⌋₊ := fun d hd ↦ by
    rw [Finset.mem_Ioc] at hd
    exact Finset.mem_Icc.mpr
      ⟨(Nat.floor_pos.mpr hR1).trans hd.1, hd.2.trans (Nat.floor_mono hR'_le_2R)⟩
  have hcard_Id : (I_d.card : ℝ) ≤ 2 * R := by
    calc (I_d.card : ℝ) ≤ ((Finset.Icc 1 ⌊2 * R⌋₊).card : ℝ) :=
          by exact_mod_cast Finset.card_le_card hsub_Id
      _ = (⌊2 * R⌋₊ : ℝ) := by simp
      _ ≤ 2 * R := Nat.floor_le (by positivity)
  have hR3 : 1 / R ^ 3 ≤ 8 * Q ^ (3 / 2 : ℝ) / X ^ (3 / 2 : ℝ) := by
    have hinv2 : (1 / R ^ 2) ^ (3 / 2 : ℝ) ≤ (4 * Q / X) ^ (3 / 2 : ℝ) :=
      Real.rpow_le_rpow (by positivity) hR2_inv (by norm_num)
    have hlhs : (1 / R ^ 2) ^ (3 / 2 : ℝ) = 1 / R ^ 3 := by
      rw [one_div, Real.inv_rpow (sq_nonneg R), ← Real.rpow_natCast R 2,
        ← Real.rpow_mul hR_pos.le]
      norm_num
    have h4_rpow : (4 : ℝ) ^ (3 / 2 : ℝ) = 8 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast,
        ← Real.rpow_mul (by norm_num)]
      norm_num
    have hrhs : (4 * Q / X) ^ (3 / 2 : ℝ) = 8 * Q ^ (3 / 2 : ℝ) / X ^ (3 / 2 : ℝ) := by
      rw [Real.div_rpow (by positivity) hX_pos.le, Real.mul_rpow (by positivity) hQ_pos.le, h4_rpow]
    linarith
  have hX_split : X ^ 2 / X ^ (3 / 2 : ℝ) = X ^ (1 / 2 : ℝ) := by
    rw [div_eq_iff (Real.rpow_pos_of_pos hX_pos _).ne', ← Real.rpow_add hX_pos]
    norm_num
  calc (X / R ^ 2) * ∑ _d ∈ I_d, X / R ^ 2
      = (I_d.card : ℝ) * (X ^ 2 / R ^ 4) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ (2 * R) * (X ^ 2 / R ^ 4) := mul_le_mul_of_nonneg_right hcard_Id (by positivity)
    _ = 2 * X ^ 2 * (1 / R ^ 3) := by field_simp [hR_pos.ne']
    _ ≤ 2 * X ^ 2 * (8 * Q ^ (3 / 2 : ℝ) / X ^ (3 / 2 : ℝ)) := by gcongr
    _ = 16 * (X ^ (1 / 2 : ℝ) * Q ^ (3 / 2 : ℝ)) := by
        calc 2 * X ^ 2 * (8 * Q ^ (3 / 2 : ℝ) / X ^ (3 / 2 : ℝ))
            = 16 * (X ^ 2 / X ^ (3 / 2 : ℝ)) * Q ^ (3 / 2 : ℝ) := by ring
          _ = 16 * (X ^ (1 / 2 : ℝ) * Q ^ (3 / 2 : ℝ)) := by rw [hX_split]; ring
    _ ≤ 16 * (X ^ 2 / Q ^ 2) := by gcongr

private lemma dyadic_block_offdiag_card_le {ε X R R' : ℝ}
    (hε : 0 < ε) (hX_pos : 0 < X) (hR'_le_sqrt : R' ≤ Real.sqrt X) {k : ℕ} (hk1 : 1 ≤ k) :
    let I_d := Finset.Ioc ⌊R⌋₊ ⌊R'⌋₊
    (((I_d ×ˢ I_d).filter (fun p ↦ p.2 < p.1)).filter (fun p ↦ p.1 ^ 2 - p.2 ^ 2 = k)).card ≤
      Nat.divisorRpowBoundConst ε * X ^ ε := by
  intro I_d
  set Fk := ((I_d ×ˢ I_d).filter (fun p ↦ p.2 < p.1)).filter (fun p ↦ p.1 ^ 2 - p.2 ^ 2 = k)
  by_cases h_ne : Fk.Nonempty
  swap
  · rw [Finset.not_nonempty_iff_eq_empty.mp h_ne, Finset.card_empty, Nat.cast_zero]
    have := Nat.divisorRpowBoundConst_pos hε
    positivity
  · obtain ⟨p₀, hp₀⟩ := h_ne
    rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_product] at hp₀
    have hp1_sqrt : (p₀.1 : ℝ) ≤ Real.sqrt X :=
      (Nat.cast_le.mpr ((Finset.mem_Ioc.mp hp₀.1.1.1).2.trans
        (Nat.floor_mono hR'_le_sqrt))).trans (Nat.floor_le (Real.sqrt_nonneg X))
    have hk_le_X : (k : ℝ) ≤ X := by
      have hnat : k ≤ p₀.1 ^ 2 := hp₀.2 ▸ Nat.sub_le _ _
      have hreal : (p₀.1 : ℝ) ^ 2 ≤ X := by
        have := pow_le_pow_left₀ (Nat.cast_nonneg p₀.1) hp1_sqrt 2
        rwa [Real.sq_sqrt hX_pos.le] at this
      exact (by exact_mod_cast hnat : (k : ℝ) ≤ (p₀.1 : ℝ) ^ 2).trans hreal
    have hmap_k : Set.MapsTo (fun p : ℕ × ℕ ↦ p.1 - p.2) Fk k.divisors := by
      intro p hp
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_filter, Finset.mem_product] at hp
      rw [Finset.mem_coe, Nat.mem_divisors]
      refine ⟨⟨p.1 + p.2, ?_⟩, by omega⟩
      have hmul : (p.1 - p.2) * (p.1 + p.2) = k := by
        zify [hp.1.2.le]; rw [← hp.2]; zify [Nat.pow_le_pow_left hp.1.2.le 2]; ring
      exact hmul.symm
    have hinj_k : Set.InjOn (fun p : ℕ × ℕ ↦ p.1 - p.2) Fk := by
      intro p₁ hp₁ p₂ hp₂ heq
      dsimp only at heq
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_filter, Finset.mem_product] at hp₁ hp₂
      have hd1 : p₁.1 - p₁.2 ≠ 0 := by have := hp₁.1.2; omega
      have hmul₁ : (p₁.1 - p₁.2) * (p₁.1 + p₁.2) = k := by
        zify [hp₁.1.2.le]; rw [← hp₁.2]; zify [Nat.pow_le_pow_left hp₁.1.2.le 2]; ring
      have hmul₂ : (p₂.1 - p₂.2) * (p₂.1 + p₂.2) = k := by
        zify [hp₂.1.2.le]; rw [← hp₂.2]; zify [Nat.pow_le_pow_left hp₂.1.2.le 2]; ring
      have hadd : p₁.1 + p₁.2 = p₂.1 + p₂.2 := by
        apply mul_left_cancel₀ hd1; rw [hmul₁, ← hmul₂, heq]
      ext <;> omega
    have hcard_k : Fk.card ≤ k.divisors.card := Finset.card_le_card_of_injOn _ hmap_k hinj_k
    calc (Fk.card : ℝ) ≤ (k.divisors.card : ℝ) := by exact_mod_cast hcard_k
      _ ≤ Nat.divisorRpowBoundConst ε * (k : ℝ) ^ ε :=
          Nat.card_divisors_le_divisorRpowBoundConst_mul_rpow hε k
      _ ≤ Nat.divisorRpowBoundConst ε * X ^ ε :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg k) hk_le_X hε.le)
            (Nat.divisorRpowBoundConst_pos hε).le

private lemma dyadic_block_offdiag_cap_le {X Q R θ : ℝ} {q : ℕ} {a : ℤ}
    (hX1 : 1 ≤ X) (hQ : 1 ≤ Q) (hQX : Q ≤ X ^ (3 / 7 : ℝ)) (hcop : IsCoprime a (q : ℤ))
    (hQq : Q < (q : ℝ)) (hqXQ : (q : ℝ) ≤ X / Q) (hθ : |θ - (a : ℝ) / q| ≤ Q / ((q : ℝ) * X))
    (hR1 : 1 ≤ R) (hXQ_R2 : X / (4 * Q) ≤ R ^ 2) :
    (X / R ^ 2) * ∑ k ∈ Finset.Icc 1 ⌊4 * R ^ 2⌋₊, Real.expSumCap (X / R ^ 2) ((k : ℝ) * θ) ≤
      192 * (1 + Real.log X) * (X ^ 2 / Q ^ 2) := by
  have hX_pos : 0 < X := by linarith
  have hQ_pos : 0 < Q := by linarith
  have hR_pos : 0 < R := by linarith
  have hq_pos : (0 : ℝ) < q := by linarith
  have hq1 : 1 ≤ q := by
    have : (1 : ℝ) < q := hQ.trans_lt hQq
    by_contra! h
    have hq_le : q ≤ 1 := by omega
    have : (q : ℝ) ≤ 1 := by exact_mod_cast hq_le
    linarith
  have hR2_inv : 1 / R ^ 2 ≤ 4 * Q / X := by
    rw [div_le_div_iff₀ (sq_pos_of_pos hR_pos) hX_pos]
    have := mul_le_mul_of_nonneg_left hXQ_R2 (by positivity : 0 ≤ 4 * Q)
    rw [mul_div_cancel₀ _ (by positivity : 4 * Q ≠ 0)] at this
    linarith
  have hθ_q2 : |θ - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2 := by
    refine hθ.trans ?_
    rw [div_le_div_iff₀ (by positivity) (sq_pos_of_pos hq_pos)]
    have hqQ : (q : ℝ) * Q ≤ X := (le_div_iff₀ hQ_pos).mp hqXQ
    nlinarith [mul_le_mul_of_nonneg_left hqQ hq_pos.le]
  have hM_pos : 1 ≤ ⌊4 * R ^ 2⌋₊ := Nat.floor_pos.mpr (by nlinarith [hR1])
  have hcap_sum := sum_Icc_expSumCap_const_le hq1 hM_pos (by positivity : 0 ≤ X / R ^ 2) hcop hθ_q2
  have hq_le_X : (q : ℝ) ≤ X := hqXQ.trans (div_le_self hX_pos.le hQ)
  have hlogq : 1 + Real.log q ≤ 1 + Real.log X := by linarith [Real.log_le_log hq_pos hq_le_X]
  have hfl_le : (⌊4 * R ^ 2⌋₊ : ℝ) ≤ 4 * R ^ 2 := Nat.floor_le (by positivity)
  have hstep1 :
      ∑ k ∈ Finset.Icc 1 ⌊4 * R ^ 2⌋₊, Real.expSumCap (X / R ^ 2) ((k : ℝ) * θ) ≤
        (12 * R ^ 2 / q + 1) * (2 * (X / R ^ 2) + 4 * q * (1 + Real.log X)) := by
    refine hcap_sum.trans (mul_le_mul ?_ ?_ (by positivity) (by positivity))
    · calc 3 * (⌊4 * R ^ 2⌋₊ : ℝ) / q + 1
          ≤ 3 * (4 * R ^ 2) / q + 1 := by gcongr
        _ = 12 * R ^ 2 / q + 1 := by ring
    · gcongr
  have hexp :
      (X / R ^ 2) * ((12 * R ^ 2 / q + 1) * (2 * (X / R ^ 2) + 4 * q * (1 + Real.log X))) =
        24 * X ^ 2 / (q * R ^ 2) + 48 * X * (1 + Real.log X) +
          2 * X ^ 2 / R ^ 4 + 4 * X * q * (1 + Real.log X) / R ^ 2 := by
    field_simp [hR_pos.ne', hq_pos.ne']; ring
  have hQ2_X : Q ^ 2 ≤ X := by
    have h1 : Q ^ 2 ≤ (X ^ (3 / 7 : ℝ)) ^ 2 := pow_le_pow_left₀ hQ_pos.le hQX 2
    have h2 : (X ^ (3 / 7 : ℝ)) ^ 2 = X ^ (6 / 7 : ℝ) := by
      rw [← Real.rpow_natCast (X ^ (3 / 7 : ℝ)) 2, ← Real.rpow_mul hX_pos.le]; norm_num
    have h3 : X ^ (6 / 7 : ℝ) ≤ X := by
      simpa [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num : (6 / 7 : ℝ) ≤ 1)
    linarith
  have hX_le_X2Q2 : X ≤ X ^ 2 / Q ^ 2 := by rw [le_div_iff₀ (sq_pos_of_pos hQ_pos)]; nlinarith
  have hQ2_le_X2Q2 : Q ^ 2 ≤ X ^ 2 / Q ^ 2 := by
    rw [le_div_iff₀ (sq_pos_of_pos hQ_pos)]
    have := pow_le_pow_left₀ (by positivity) hQ2_X 2; nlinarith
  have hlog_nn : 0 ≤ 1 + Real.log X := add_nonneg zero_le_one (Real.log_nonneg hX1)
  have h1_term : 24 * X ^ 2 / (q * R ^ 2) ≤ 96 * (X ^ 2 / Q ^ 2) := by
    have hq_inv : 1 / (q : ℝ) ≤ 1 / Q := one_div_le_one_div_of_le hQ_pos hQq.le
    calc 24 * X ^ 2 / (q * R ^ 2)
        = 24 * X ^ 2 * (1 / (q : ℝ)) * (1 / R ^ 2) := by ring
      _ ≤ 24 * X ^ 2 * (1 / Q) * (4 * Q / X) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hq_inv (by positivity)) hR2_inv
            (by positivity) (by positivity)
      _ = 96 * X := by field_simp [hQ_pos.ne', hX_pos.ne']; ring
      _ ≤ 96 * (X ^ 2 / Q ^ 2) := by gcongr
  have h2_term : 48 * X * (1 + Real.log X) ≤ 48 * (1 + Real.log X) * (X ^ 2 / Q ^ 2) := by
    calc 48 * X * (1 + Real.log X) = 48 * (1 + Real.log X) * X := by ring
      _ ≤ 48 * (1 + Real.log X) * (X ^ 2 / Q ^ 2) :=
          mul_le_mul_of_nonneg_left hX_le_X2Q2 (by positivity)
  have h3_term : 2 * X ^ 2 / R ^ 4 ≤ 32 * (X ^ 2 / Q ^ 2) := by
    have hR4 : 1 / R ^ 4 ≤ 16 * Q ^ 2 / X ^ 2 := by
      have hsq := pow_le_pow_left₀ (by positivity) hR2_inv 2
      rw [div_pow, one_pow, ← pow_mul, show 2 * 2 = 4 by norm_num] at hsq
      exact hsq.trans_eq (by ring)
    calc 2 * X ^ 2 / R ^ 4 = 2 * X ^ 2 * (1 / R ^ 4) := by ring
      _ ≤ 2 * X ^ 2 * (16 * Q ^ 2 / X ^ 2) := by gcongr
      _ = 32 * Q ^ 2 := by field_simp [hX_pos.ne']; ring
      _ ≤ 32 * (X ^ 2 / Q ^ 2) := by gcongr
  have h4_term : 4 * X * q * (1 + Real.log X) / R ^ 2 ≤
      16 * (1 + Real.log X) * (X ^ 2 / Q ^ 2) := by
    calc 4 * X * q * (1 + Real.log X) / R ^ 2
        = 4 * X * q * (1 + Real.log X) * (1 / R ^ 2) := by ring
      _ ≤ 4 * X * (X / Q) * (1 + Real.log X) * (4 * Q / X) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hqXQ (by positivity)) hlog_nn) hR2_inv
            (by positivity) (by positivity)
      _ = 16 * (1 + Real.log X) * X := by field_simp [hQ_pos.ne', hX_pos.ne']; ring
      _ ≤ 16 * (1 + Real.log X) * (X ^ 2 / Q ^ 2) :=
          mul_le_mul_of_nonneg_left hX_le_X2Q2 (by positivity)
  have h1_log : 1 ≤ 1 + Real.log X := by linarith [Real.log_nonneg hX1]
  have hX2Q2_nn : 0 ≤ X ^ 2 / Q ^ 2 := by positivity
  calc (X / R ^ 2) * ∑ k ∈ Finset.Icc 1 ⌊4 * R ^ 2⌋₊, Real.expSumCap (X / R ^ 2) ((k : ℝ) * θ)
      ≤ (X / R ^ 2) * ((12 * R ^ 2 / q + 1) * (2 * (X / R ^ 2) + 4 * q * (1 + Real.log X))) :=
        mul_le_mul_of_nonneg_left hstep1 (by positivity)
    _ = 24 * X ^ 2 / (q * R ^ 2) + 48 * X * (1 + Real.log X) +
          2 * X ^ 2 / R ^ 4 + 4 * X * q * (1 + Real.log X) / R ^ 2 := hexp
    _ ≤ 96 * (X ^ 2 / Q ^ 2) + 48 * (1 + Real.log X) * (X ^ 2 / Q ^ 2) +
          32 * (X ^ 2 / Q ^ 2) + 16 * (1 + Real.log X) * (X ^ 2 / Q ^ 2) := by linarith
    _ ≤ 192 * (1 + Real.log X) * (X ^ 2 / Q ^ 2) := by nlinarith

private lemma norm_dyadic_block_S2_le {ε X Q R R' θ : ℝ} {q : ℕ} {a : ℤ}
    (hε : 0 < ε) (hX : 16 ≤ X) (hQ : 1 ≤ Q) (hQX : Q ≤ X ^ (3 / 7 : ℝ))
    (hcop : IsCoprime a (q : ℤ)) (hQq : Q < (q : ℝ)) (hqXQ : (q : ℝ) ≤ X / Q)
    (hθ : |θ - (a : ℝ) / q| ≤ Q / ((q : ℝ) * X))
    (hDR : Real.sqrt (X / (4 * Q)) ≤ R) (hR' : R' = min (2 * R) (Real.sqrt X)) :
    ‖∑ d ∈ Finset.Ioc ⌊R⌋₊ ⌊R'⌋₊, (ArithmeticFunction.moebius d : ℂ) *
        ∑ m ∈ Finset.Icc 1 ⌊X / (d : ℝ) ^ 2⌋₊, stdExp (((d : ℝ) ^ 2 * m) * θ)‖ ≤
      (16 + 384 * Nat.divisorRpowBoundConst ε) * (1 + Real.log X) * X ^ (ε / 2) * (X / Q) := by
  have hX_pos : 0 < X := by linarith
  have hX1 : 1 ≤ X := by linarith
  have hQ_pos : 0 < Q := by linarith
  have h4_le : (4 : ℝ) ≤ X ^ (4 / 7 : ℝ) := by
    have h1 : (4 : ℝ) = (16 : ℝ) ^ (1 / 2 : ℝ) := by norm_num
    have h2 : (16 : ℝ) ^ (1 / 2 : ℝ) ≤ (16 : ℝ) ^ (4 / 7 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    have h3 : (16 : ℝ) ^ (4 / 7 : ℝ) ≤ X ^ (4 / 7 : ℝ) :=
      Real.rpow_le_rpow (by norm_num) hX (by norm_num)
    linarith
  have h4Q_le_X : 4 * Q ≤ X := by
    calc 4 * Q ≤ X ^ (4 / 7 : ℝ) * X ^ (3 / 7 : ℝ) :=
          mul_le_mul h4_le hQX (by positivity) (by positivity)
      _ = X := by
          rw [← Real.rpow_add hX_pos, show (4 / 7 : ℝ) + 3 / 7 = 1 by norm_num, Real.rpow_one]
  have hD1 : 1 ≤ Real.sqrt (X / (4 * Q)) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt ((one_le_div (by positivity)).mpr h4Q_le_X)
  have hR1 : 1 ≤ R := hD1.trans hDR
  have hXQ_R2 : X / (4 * Q) ≤ R ^ 2 := by
    have h1 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hDR 2
    rwa [Real.sq_sqrt (by positivity)] at h1
  set I_d := Finset.Ioc ⌊R⌋₊ ⌊R'⌋₊
  have hR'_le_2R : R' ≤ 2 * R := hR' ▸ min_le_left _ _
  have hR'_le_sqrt : R' ≤ Real.sqrt X := hR' ▸ min_le_right _ _
  have hcs := dyadic_block_cs_expand (θ := θ) hX_pos.le hR1 (R' := R')
  have hsplit_d1d2 := sum_I_d_diag_off_split (X := X) (R := R) (R' := R') (θ := θ)
  have hdiag_le := dyadic_block_diag_le hX_pos hQ_pos hQX hR1 hXQ_R2 hR'_le_2R
  have hoff_cap := dyadic_block_offdiag_cap_le hX1 hQ hQX hcop hQq hqXQ hθ hR1 hXQ_R2
  set P := (I_d ×ˢ I_d).filter (fun p ↦ p.2 < p.1)
  have hmaps_P : ∀ p ∈ P, p.1 ^ 2 - p.2 ^ 2 ∈ Finset.Icc 1 ⌊4 * R ^ 2⌋₊ := by
    intro p hp
    rw [Finset.mem_filter, Finset.mem_product] at hp
    have hp1_le : (p.1 : ℝ) ≤ 2 * R :=
      (Nat.cast_le.mpr ((Finset.mem_Ioc.mp hp.1.1).2.trans (Nat.floor_mono hR'_le_2R))).trans
        (Nat.floor_le (by positivity))
    have hk1 : 1 ≤ p.1 ^ 2 - p.2 ^ 2 := by
      have : p.2 ^ 2 < p.1 ^ 2 := Nat.pow_lt_pow_left hp.2 (by norm_num)
      omega
    have hk_le : ((p.1 ^ 2 - p.2 ^ 2 : ℕ) : ℝ) ≤ 4 * R ^ 2 := by
      have hnat : p.1 ^ 2 - p.2 ^ 2 ≤ p.1 ^ 2 := Nat.sub_le _ _
      have hreal : (p.1 : ℝ) ^ 2 ≤ (2 * R) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg p.1) hp1_le 2
      exact (by exact_mod_cast hnat : ((p.1 ^ 2 - p.2 ^ 2 : ℕ) : ℝ) ≤ (p.1 : ℝ) ^ 2).trans
        (by linarith)
    exact Finset.mem_Icc.mpr ⟨hk1, Nat.le_floor hk_le⟩
  have hP_bound :
      ∑ p ∈ P, Real.expSumCap (X / R ^ 2) (((p.1 : ℝ) ^ 2 - (p.2 : ℝ) ^ 2) * θ) ≤
        (Nat.divisorRpowBoundConst ε * X ^ ε) *
          ∑ k ∈ Finset.Icc 1 ⌊4 * R ^ 2⌋₊, Real.expSumCap (X / R ^ 2) ((k : ℝ) * θ) := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps_P _, Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hcongr : ∀ p ∈ P.filter (fun p ↦ p.1 ^ 2 - p.2 ^ 2 = k),
        Real.expSumCap (X / R ^ 2) (((p.1 : ℝ) ^ 2 - (p.2 : ℝ) ^ 2) * θ) =
          Real.expSumCap (X / R ^ 2) ((k : ℝ) * θ) := by
      intro p hp
      rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_product] at hp
      have h1 : p.2 ^ 2 ≤ p.1 ^ 2 := Nat.pow_le_pow_left hp.1.2.le 2
      have h2 : ((p.1 ^ 2 - p.2 ^ 2 : ℕ) : ℝ) = k := by exact_mod_cast hp.2
      rw [show (p.1 : ℝ) ^ 2 - (p.2 : ℝ) ^ 2 = k by simpa [Nat.cast_sub h1] using h2]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right
      (dyadic_block_offdiag_card_le hε hX_pos hR'_le_sqrt (Finset.mem_Icc.mp hk).1)
      (Real.expSumCap_nonneg (by positivity) _)
  have hC_pos := Nat.divisorRpowBoundConst_pos hε
  have hoff_le :
      (X / R ^ 2) * (2 * ∑ p ∈ P,
          Real.expSumCap (X / R ^ 2) (((p.1 : ℝ) ^ 2 - (p.2 : ℝ) ^ 2) * θ)) ≤
        384 * Nat.divisorRpowBoundConst ε * (1 + Real.log X) * X ^ ε * (X ^ 2 / Q ^ 2) := by
    calc (X / R ^ 2) * (2 * ∑ p ∈ P,
            Real.expSumCap (X / R ^ 2) (((p.1 : ℝ) ^ 2 - (p.2 : ℝ) ^ 2) * θ))
        ≤ 2 * (Nat.divisorRpowBoundConst ε * X ^ ε) * ((X / R ^ 2) *
            ∑ k ∈ Finset.Icc 1 ⌊4 * R ^ 2⌋₊, Real.expSumCap (X / R ^ 2) ((k : ℝ) * θ)) := by
          have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hP_bound zero_le_two)
            (by positivity : 0 ≤ X / R ^ 2)
          linarith
      _ ≤ 2 * (Nat.divisorRpowBoundConst ε * X ^ ε) *
            (192 * (1 + Real.log X) * (X ^ 2 / Q ^ 2)) :=
          mul_le_mul_of_nonneg_left hoff_cap (by positivity)
      _ = 384 * Nat.divisorRpowBoundConst ε * (1 + Real.log X) * X ^ ε * (X ^ 2 / Q ^ 2) := by
          ring
  set K₀ : ℝ := 16 + 384 * Nat.divisorRpowBoundConst ε
  have hK₀_ge1 : 1 ≤ K₀ := by linarith
  have h1_log : 1 ≤ 1 + Real.log X := by linarith [Real.log_nonneg hX1]
  have h1_Xe : 1 ≤ X ^ ε := Real.one_le_rpow hX1 hε.le
  have hcomb :
      ‖∑ d ∈ I_d, (ArithmeticFunction.moebius d : ℂ) *
          ∑ m ∈ Finset.Icc 1 ⌊X / (d : ℝ) ^ 2⌋₊, stdExp (((d : ℝ) ^ 2 * m) * θ)‖ ^ 2 ≤
        K₀ * (1 + Real.log X) * X ^ ε * (X ^ 2 / Q ^ 2) := by
    dsimp only at hcs hsplit_d1d2
    rw [hsplit_d1d2, mul_add] at hcs
    have h16 : 16 * (X ^ 2 / Q ^ 2) ≤ 16 * (1 + Real.log X) * X ^ ε * (X ^ 2 / Q ^ 2) := by
      have hle : 1 ≤ (1 + Real.log X) * X ^ ε := one_le_mul_of_one_le_of_one_le h1_log h1_Xe
      nlinarith [show 0 ≤ X ^ 2 / Q ^ 2 by positivity]
    have h2 := hcs.trans (add_le_add hdiag_le hoff_le)
    linarith
  have hK_le : K₀ * (1 + Real.log X) * X ^ ε * (X ^ 2 / Q ^ 2) ≤
      (K₀ * (1 + Real.log X) * X ^ (ε / 2) * (X / Q)) ^ 2 := by
    have hK_sq : K₀ ≤ K₀ ^ 2 := le_self_pow₀ hK₀_ge1 (by norm_num)
    have hL_sq : 1 + Real.log X ≤ (1 + Real.log X) ^ 2 := le_self_pow₀ h1_log (by norm_num)
    have hX_sq : X ^ ε = (X ^ (ε / 2)) ^ 2 := by
      rw [← Real.rpow_natCast (X ^ (ε / 2)) 2, ← Real.rpow_mul hX_pos.le]; congr 1; ring
    rw [hX_sq, show X ^ 2 / Q ^ 2 = (X / Q) ^ 2 by ring]
    calc K₀ * (1 + Real.log X) * (X ^ (ε / 2)) ^ 2 * (X / Q) ^ 2
        ≤ K₀ ^ 2 * (1 + Real.log X) ^ 2 * (X ^ (ε / 2)) ^ 2 * (X / Q) ^ 2 := by gcongr
      _ = (K₀ * (1 + Real.log X) * X ^ (ε / 2) * (X / Q)) ^ 2 := by ring
  have hRHS_nn : 0 ≤ K₀ * (1 + Real.log X) * X ^ (ε / 2) * (X / Q) := by positivity
  have hsq_le := hcomb.trans hK_le
  nlinarith [norm_nonneg (∑ d ∈ I_d, (ArithmeticFunction.moebius d : ℂ) *
    ∑ m ∈ Finset.Icc 1 ⌊X / (d : ℝ) ^ 2⌋₊, stdExp (((d : ℝ) ^ 2 * m) * θ))]

private lemma norm_S2_le {ε X Q θ : ℝ} {q : ℕ} {a : ℤ}
    (hε : 0 < ε) (hX : 16 ≤ X) (hQ : 1 ≤ Q) (hQX : Q ≤ X ^ (3 / 7 : ℝ))
    (hcop : IsCoprime a (q : ℤ)) (hQq : Q < (q : ℝ)) (hqXQ : (q : ℝ) ≤ X / Q)
    (hθ : |θ - (a : ℝ) / q| ≤ Q / ((q : ℝ) * X)) :
    ‖∑ d ∈ Finset.Ioc ⌊Real.sqrt (X / (4 * Q))⌋₊ ⌊Real.sqrt X⌋₊,
        (ArithmeticFunction.moebius d : ℂ) *
          ∑ m ∈ Finset.Icc 1 ⌊X / (d : ℝ) ^ 2⌋₊, stdExp (((d : ℝ) ^ 2 * m) * θ)‖ ≤
      (16 + 384 * Nat.divisorRpowBoundConst ε) * (1 + 4 / ε) ^ 2 * X ^ (1 + ε) / Q := by
  set D : ℝ := Real.sqrt (X / (4 * Q))
  have hX_pos : 0 < X := by linarith
  have hX1 : 1 ≤ X := by linarith
  have hQ_pos : 0 < Q := by linarith
  have hD_le_sqrt : D ≤ Real.sqrt X :=
    Real.sqrt_le_sqrt (div_le_self hX_pos.le (by linarith))
  have h4_le : (4 : ℝ) ≤ X ^ (4 / 7 : ℝ) := by
    have h1 : (4 : ℝ) = (16 : ℝ) ^ (1 / 2 : ℝ) := by norm_num
    have h2 : (16 : ℝ) ^ (1 / 2 : ℝ) ≤ (16 : ℝ) ^ (4 / 7 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    have h3 : (16 : ℝ) ^ (4 / 7 : ℝ) ≤ X ^ (4 / 7 : ℝ) :=
      Real.rpow_le_rpow (by norm_num) hX (by norm_num)
    linarith
  have h4Q_le_X : 4 * Q ≤ X := by
    calc 4 * Q ≤ X ^ (4 / 7 : ℝ) * X ^ (3 / 7 : ℝ) :=
          mul_le_mul h4_le hQX (by positivity) (by positivity)
      _ = X := by rw [← Real.rpow_add hX_pos, show (4 / 7 : ℝ) + 3 / 7 = 1 by norm_num,
          Real.rpow_one]
  have hD1 : 1 ≤ D := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt ((one_le_div (by positivity)).mpr h4Q_le_X)
  have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog2_pos : 0 < Real.log 2 := by linarith
  have hlogX_pos : 0 < Real.log X := Real.log_pos (by linarith)
  set J : ℕ := ⌊Real.log X / (2 * Real.log 2)⌋₊ + 1
  set bnd : ℕ → ℕ := fun j ↦ ⌊min ((2 : ℝ) ^ j * D) (Real.sqrt X)⌋₊
  have hmono : ∀ j < J, bnd j ≤ bnd (j + 1) := fun j _ ↦
    Nat.floor_mono (min_le_min_right _
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two (Nat.le_succ j)) (by positivity)))
  have hbnd0 : bnd 0 = ⌊D⌋₊ := by
    simp only [bnd, pow_zero, one_mul, min_eq_left hD_le_sqrt]
  have hbndJ : bnd J = ⌊Real.sqrt X⌋₊ := by
    have hlt_J : Real.log X / (2 * Real.log 2) < (J : ℝ) := by
      dsimp [J]; push_cast; exact Nat.lt_floor_add_one _
    have hlog_lt : (1 / 2 : ℝ) * Real.log X < Real.log ((2 : ℝ) ^ J) := by
      rw [Real.log_pow]
      have hmul := mul_lt_mul_of_pos_right hlt_J (mul_pos two_pos hlog2_pos)
      rw [div_mul_cancel₀ _ (mul_pos two_pos hlog2_pos).ne'] at hmul
      linarith
    have hrpow_lt : Real.sqrt X < (2 : ℝ) ^ J := by
      rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hX_pos, mul_comm]
      exact (Real.lt_log_iff_exp_lt (by positivity)).mp hlog_lt
    have hsqrt_le : Real.sqrt X ≤ (2 : ℝ) ^ J * D := by
      calc Real.sqrt X ≤ (2 : ℝ) ^ J := hrpow_lt.le
        _ = (2 : ℝ) ^ J * 1 := (mul_one _).symm
        _ ≤ (2 : ℝ) ^ J * D := mul_le_mul_of_nonneg_left hD1 (by positivity)
    simp only [bnd, min_eq_right hsqrt_le]
  have hJ_le : (J : ℝ) ≤ 1 + Real.log X := by
    have hfl := Nat.floor_le (div_nonneg hlogX_pos.le (by positivity : 0 ≤ 2 * Real.log 2))
    have hdiv_le : Real.log X / (2 * Real.log 2) ≤ Real.log X :=
      div_le_self hlogX_pos.le (by linarith)
    dsimp [J]; push_cast; linarith
  set F : ℕ → ℂ := fun d ↦ (ArithmeticFunction.moebius d : ℂ) *
    ∑ m ∈ Finset.Icc 1 ⌊X / (d : ℝ) ^ 2⌋₊, stdExp (((d : ℝ) ^ 2 * m) * θ)
  have hsplit := sum_Ioc_eq_sum_range_Ioc bnd J hmono F
  rw [hbnd0, hbndJ] at hsplit
  set K₀ : ℝ := 16 + 384 * Nat.divisorRpowBoundConst ε
  have hK₀_pos : 0 < K₀ := by
    have := Nat.divisorRpowBoundConst_pos hε
    positivity
  have hblock : ∀ j ∈ Finset.range J,
      ‖∑ d ∈ Finset.Ioc (bnd j) (bnd (j + 1)), F d‖ ≤
        K₀ * (1 + Real.log X) * X ^ (ε / 2) * (X / Q) := by
    intro j _
    set R : ℝ := (2 : ℝ) ^ j * D
    by_cases hR_lt : R < Real.sqrt X
    · have hbnd_j : bnd j = ⌊R⌋₊ := by simp only [bnd, R, min_eq_left hR_lt.le]
      have hbnd_succ : bnd (j + 1) = ⌊min (2 * R) (Real.sqrt X)⌋₊ := by
        simp only [bnd, R, pow_succ', mul_assoc]
      have hDR : D ≤ R := le_mul_of_one_le_left (by positivity) (one_le_pow₀ one_le_two)
      rw [hbnd_j, hbnd_succ]
      exact norm_dyadic_block_S2_le hε hX hQ hQX hcop hQq hqXQ hθ hDR rfl
    · push Not at hR_lt
      have hR_succ : Real.sqrt X ≤ (2 : ℝ) ^ (j + 1) * D :=
        hR_lt.trans (mul_le_mul_of_nonneg_right
          (pow_le_pow_right₀ one_le_two (Nat.le_succ j)) (by positivity))
      have heq : bnd j = bnd (j + 1) := by
        simp only [bnd, R] at hR_lt ⊢
        rw [min_eq_right hR_lt, min_eq_right hR_succ]
      rw [heq, Finset.Ioc_self, Finset.sum_empty, norm_zero]
      positivity
  have hlog_rpow : 1 + Real.log X ≤ (1 + 4 / ε) * X ^ (ε / 4) := by
    simpa [show 1 / (ε / 4) = 4 / ε by ring] using
      log_add_one_le_rpow hX1 (by linarith : 0 < ε / 4)
  have hlog2_rpow : (1 + Real.log X) ^ 2 ≤ (1 + 4 / ε) ^ 2 * X ^ (ε / 2) := by
    have hlog_nn : 0 ≤ 1 + Real.log X := add_nonneg zero_le_one hlogX_pos.le
    calc (1 + Real.log X) ^ 2
        ≤ ((1 + 4 / ε) * X ^ (ε / 4)) ^ 2 := pow_le_pow_left₀ hlog_nn hlog_rpow 2
      _ = (1 + 4 / ε) ^ 2 * (X ^ (ε / 4) * X ^ (ε / 4)) := by ring
      _ = (1 + 4 / ε) ^ 2 * X ^ (ε / 2) := by
          rw [← Real.rpow_add hX_pos, show ε / 4 + ε / 4 = ε / 2 by ring]
  have hX_eps : X ^ (ε / 2) * X ^ (ε / 2) * (X / Q) = X ^ (1 + ε) / Q := by
    rw [← Real.rpow_add hX_pos, add_halves, Real.rpow_add hX_pos, Real.rpow_one]
    ring
  calc ‖∑ d ∈ Finset.Ioc ⌊D⌋₊ ⌊Real.sqrt X⌋₊, F d‖
      = ‖∑ j ∈ Finset.range J, ∑ d ∈ Finset.Ioc (bnd j) (bnd (j + 1)), F d‖ := by rw [hsplit]
    _ ≤ ∑ j ∈ Finset.range J, ‖∑ d ∈ Finset.Ioc (bnd j) (bnd (j + 1)), F d‖ := norm_sum_le _ _
    _ ≤ ∑ _j ∈ Finset.range J, (K₀ * (1 + Real.log X) * X ^ (ε / 2) * (X / Q)) :=
        Finset.sum_le_sum hblock
    _ = (J : ℝ) * (K₀ * (1 + Real.log X) * X ^ (ε / 2) * (X / Q)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ (1 + Real.log X) * (K₀ * (1 + Real.log X) * X ^ (ε / 2) * (X / Q)) :=
        mul_le_mul_of_nonneg_right hJ_le (by positivity)
    _ = K₀ * (1 + Real.log X) ^ 2 * X ^ (ε / 2) * (X / Q) := by ring
    _ ≤ K₀ * ((1 + 4 / ε) ^ 2 * X ^ (ε / 2)) * X ^ (ε / 2) * (X / Q) := by
        have : 0 ≤ X ^ (ε / 2) * (X / Q) := by positivity
        gcongr
    _ = K₀ * (1 + 4 / ε) ^ 2 * (X ^ (ε / 2) * X ^ (ε / 2) * (X / Q)) := by ring
    _ = K₀ * (1 + 4 / ε) ^ 2 * X ^ (1 + ε) / Q := by rw [hX_eps]; ring

/-! ### Main rational-approximation, minor-arc, and non-vacuity theorems -/

/-- **Brüdern–Perelli Rational-Approximation Bound**: for every $\varepsilon > 0$, there exists
$C > 0$ such that whenever $X \ge 1$, $1 \le Q \le X^{3/7}$, $\gcd(a, q) = 1$, $Q < q \le X / Q$,
and $|\theta - a/q| \le Q / (q X)$, the squarefree exponential sum satisfies
$\|S_{\mu^2}(X; \theta)\| \le C X^{1 + \varepsilon} / Q$. -/
theorem norm_sqfreeExpSum_le_of_rat_approx {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∀ (X Q θ : ℝ) (q : ℕ) (a : ℤ),
      1 ≤ X → 1 ≤ Q → Q ≤ X ^ (3 / 7 : ℝ) →
      IsCoprime a (q : ℤ) → Q < (q : ℝ) → (q : ℝ) ≤ X / Q →
      |θ - (a : ℝ) / q| ≤ Q / ((q : ℝ) * X) →
      ‖sqfreeExpSum X θ‖ ≤ C * X ^ (1 + ε) / Q := by
  set C₁ : ℝ := 3 + 16 * (Nat.divisorRpowBoundConst (ε / 4)) ^ 2 * (1 + 2 / ε)
  set C₂ : ℝ := (16 + 384 * Nat.divisorRpowBoundConst ε) * (1 + 4 / ε) ^ 2
  set C : ℝ := max 16 (C₁ + C₂)
  refine ⟨C, by positivity, fun X Q θ q a hX hQ hQX hcop hQq hqXQ hθ ↦ ?_⟩
  have hX_pos : 0 < X := zero_lt_one.trans_le hX
  have hQ_pos : 0 < Q := zero_lt_one.trans_le hQ
  have hQ_le_X : Q ≤ X := hQX.trans (by
    simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hX (by norm_num : (3 / 7 : ℝ) ≤ 1))
  have h1_le_XQ : 1 ≤ X ^ (1 + ε) / Q := by
    have h1 : 1 ≤ X / Q := (one_le_div hQ_pos).mpr hQ_le_X
    have h2 : 1 ≤ X ^ ε := Real.one_le_rpow hX hε.le
    rw [Real.rpow_add hX_pos, Real.rpow_one]
    calc 1 ≤ X ^ ε * (X / Q) := one_le_mul_of_one_le_of_one_le h2 h1
      _ = X * X ^ ε / Q := by ring
  rcases lt_or_ge X 16 with hX16 | hX16
  · calc ‖sqfreeExpSum X θ‖
        ≤ X := norm_sqfreeExpSum_le hX_pos.le θ
      _ ≤ 16 := hX16.le
      _ ≤ C := le_max_left 16 (C₁ + C₂)
      _ ≤ C * (X ^ (1 + ε) / Q) := le_mul_of_one_le_right (by positivity) h1_le_XQ
      _ = C * X ^ (1 + ε) / Q := (mul_div_assoc _ _ _).symm
  · set D : ℝ := Real.sqrt (X / (4 * Q))
    have hD_le_sqrt : D ≤ Real.sqrt X :=
      Real.sqrt_le_sqrt (div_le_self hX_pos.le (by linarith))
    have hIcc : Finset.Icc 1 ⌊Real.sqrt X⌋₊ =
        Finset.Icc 1 ⌊D⌋₊ ∪ Finset.Ioc ⌊D⌋₊ ⌊Real.sqrt X⌋₊ := by
      ext d; simp only [Finset.mem_Icc, Finset.mem_Ioc, Finset.mem_union]
      have hfl : ⌊D⌋₊ ≤ ⌊Real.sqrt X⌋₊ := Nat.floor_mono hD_le_sqrt
      omega
    have hdisj : Disjoint (Finset.Icc 1 ⌊D⌋₊) (Finset.Ioc ⌊D⌋₊ ⌊Real.sqrt X⌋₊) := by
      rw [Finset.disjoint_left]; intro d h1 h2
      rw [Finset.mem_Icc] at h1; rw [Finset.mem_Ioc] at h2; omega
    rw [sqfreeExpSum_eq_sum_sqrt hX_pos.le θ, hIcc, Finset.sum_union hdisj]
    have hS1 := norm_S1_le hε hX16 hQ hQX hcop hQq hqXQ hθ
    have hS2 := norm_S2_le hε hX16 hQ hQX hcop hQq hqXQ hθ
    have hC12 : C₁ + C₂ ≤ C := le_max_right 16 (C₁ + C₂)
    calc ‖_ + _‖
        ≤ ‖∑ d ∈ Finset.Icc 1 ⌊D⌋₊, (ArithmeticFunction.moebius d : ℂ) *
              ∑ m ∈ Finset.Icc 1 ⌊X / (d : ℝ) ^ 2⌋₊, stdExp (((d : ℝ) ^ 2 * m) * θ)‖ +
            ‖∑ d ∈ Finset.Ioc ⌊D⌋₊ ⌊Real.sqrt X⌋₊, (ArithmeticFunction.moebius d : ℂ) *
              ∑ m ∈ Finset.Icc 1 ⌊X / (d : ℝ) ^ 2⌋₊, stdExp (((d : ℝ) ^ 2 * m) * θ)‖ :=
          norm_add_le _ _
      _ ≤ C₁ * X ^ (1 + ε) / Q + C₂ * X ^ (1 + ε) / Q := add_le_add hS1 hS2
      _ = (C₁ + C₂) * X ^ (1 + ε) / Q := by ring
      _ ≤ C * X ^ (1 + ε) / Q := by gcongr

/-- **Brüdern–Perelli Minor-Arc Bound**: for every $\varepsilon > 0$, there exists $C > 0$ such
that whenever $X \ge 0$, $1 \le Q \le X^{3/7}$, and $\theta \in \mathfrak{m}(\lfloor Q \rfloor_+,
X / Q)$, the squarefree exponential sum satisfies
$\|S_{\mu^2}(X; \theta)\| \le C X^{1 + \varepsilon} / Q$. -/
theorem norm_sqfreeExpSum_le_of_mem_minorArcs {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∀ (X Q θ : ℝ),
      0 ≤ X → 1 ≤ Q → Q ≤ X ^ (3 / 7 : ℝ) →
      θ ∈ minorArcs ⌊Q⌋₊ (X / Q) →
      ‖sqfreeExpSum X θ‖ ≤ C * X ^ (1 + ε) / Q := by
  obtain ⟨C₀, hC₀_pos, hrat⟩ := norm_sqfreeExpSum_le_of_rat_approx hε
  refine ⟨max C₀ 128, by positivity, fun X Q θ hX0 hQ hQX hθ ↦ ?_⟩
  have hX1 : 1 ≤ X := by
    by_contra! hlt
    rcases eq_or_lt_of_le hX0 with rfl | hX_pos
    · rw [Real.zero_rpow (by norm_num)] at hQX
      linarith
    · have := Real.rpow_lt_one hX_pos.le hlt (by norm_num : (0 : ℝ) < 3 / 7)
      linarith
  have hX_pos : 0 < X := zero_lt_one.trans_le hX1
  have hQ_pos : 0 < Q := zero_lt_one.trans_le hQ
  have hQ_le_X : Q ≤ X := hQX.trans (by
    simpa [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num : (3 / 7 : ℝ) ≤ 1))
  have h1_le_XQ : 1 ≤ X ^ (1 + ε) / Q := by
    have h1 : 1 ≤ X / Q := (one_le_div hQ_pos).mpr hQ_le_X
    have h2 : 1 ≤ X ^ ε := Real.one_le_rpow hX1 hε.le
    rw [Real.rpow_add hX_pos, Real.rpow_one]
    calc 1 ≤ X ^ ε * (X / Q) := one_le_mul_of_one_le_of_one_le h2 h1
      _ = X * X ^ ε / Q := by ring
  rcases le_or_gt X 128 with hX128 | hX128
  · calc ‖sqfreeExpSum X θ‖
        ≤ X := norm_sqfreeExpSum_le hX0 θ
      _ ≤ 128 := hX128
      _ ≤ max C₀ 128 := le_max_right _ _
      _ ≤ max C₀ 128 * (X ^ (1 + ε) / Q) := le_mul_of_one_le_right (by positivity) h1_le_XQ
      _ = max C₀ 128 * X ^ (1 + ε) / Q := (mul_div_assoc _ _ _).symm
  · have hQ_fl : 1 ≤ ⌊Q⌋₊ := Nat.floor_pos.mpr hQ
    have h2Q_lt : 2 * (⌊Q⌋₊ : ℝ) < X / Q := by
      have h2_lt : 2 < X ^ (1 / 7 : ℝ) := by
        have h128 : (2 : ℝ) = (128 : ℝ) ^ (1 / 7 : ℝ) := by
          rw [show (128 : ℝ) = (2 : ℝ) ^ (7 : ℕ) by norm_num, ← Real.rpow_natCast,
            ← Real.rpow_mul (by norm_num)]
          norm_num
        rw [h128]
        exact Real.rpow_lt_rpow (by norm_num) hX128 (by norm_num)
      have hfl_le : (⌊Q⌋₊ : ℝ) ≤ Q := Nat.floor_le hQ_pos.le
      calc 2 * (⌊Q⌋₊ : ℝ) ≤ 2 * Q := by linarith
        _ ≤ 2 * X ^ (3 / 7 : ℝ) := by linarith
        _ < X ^ (1 / 7 : ℝ) * X ^ (3 / 7 : ℝ) :=
            mul_lt_mul_of_pos_right h2_lt (Real.rpow_pos_of_pos hX_pos _)
        _ = X ^ (4 / 7 : ℝ) := by rw [← Real.rpow_add hX_pos]; norm_num
        _ = X / X ^ (3 / 7 : ℝ) := by
            rw [eq_div_iff (Real.rpow_pos_of_pos hX_pos _).ne', ← Real.rpow_add hX_pos]
            norm_num
        _ ≤ X / Q := div_le_div_of_nonneg_left hX_pos.le hQ_pos hQX
    obtain ⟨q, a, hcop, hQq_nat, hqXQ, happrox⟩ :=
      exists_rat_approx_of_mem_minorArcs hQ_fl h2Q_lt hθ
    have hQq : Q < (q : ℝ) := by
      have h1 : Q < (⌊Q⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one Q
      have h2 : (⌊Q⌋₊ : ℝ) + 1 ≤ q := by exact_mod_cast hQq_nat
      linarith
    have hθ_q : |θ - (a : ℝ) / q| ≤ Q / ((q : ℝ) * X) := by
      refine happrox.trans_eq ?_
      have hq_pos : (0 : ℝ) < q := by linarith
      field_simp [hq_pos.ne', hQ_pos.ne', hX_pos.ne']
    have hrat_bound := hrat X Q θ q a hX1 hQ hQX hcop hQq hqXQ hθ_q
    refine hrat_bound.trans ?_
    gcongr
    exact le_max_left _ _

/-- Non-vacuity witness: for any $\varepsilon > 0$,
`CircleMethod.norm_sqfreeExpSum_le_of_mem_minorArcs` is inhabited with a positive constant $C > 0$
and concrete parameters $(X, Q, \theta) = (5, 1, 1/2)$ where `0 < ‖sqfreeExpSum 5 (1 / 2)‖`. -/
theorem exists_mem_minorArcs_norm_sqfreeExpSum_le {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, (∀ (X Q θ : ℝ),
      0 ≤ X → 1 ≤ Q → Q ≤ X ^ (3 / 7 : ℝ) →
      θ ∈ minorArcs ⌊Q⌋₊ (X / Q) →
      ‖sqfreeExpSum X θ‖ ≤ C * X ^ (1 + ε) / Q) ∧
      ∃ (X Q θ : ℝ),
        0 ≤ X ∧ 1 ≤ Q ∧ Q ≤ X ^ (3 / 7 : ℝ) ∧ θ ∈ minorArcs ⌊Q⌋₊ (X / Q) ∧
        0 < ‖sqfreeExpSum X θ‖ := by
  obtain ⟨C, hC_pos, hbound⟩ := norm_sqfreeExpSum_le_of_mem_minorArcs hε
  refine ⟨C, hC_pos, hbound, 5, 1, 1 / 2, by norm_num, le_rfl, ?_, ?_, ?_⟩
  · simpa using Real.one_le_rpow (by norm_num : (1 : ℝ) ≤ 5) (by norm_num : (0 : ℝ) ≤ 3 / 7)
  · have hfl : ⌊(1 : ℝ)⌋₊ = 1 := by norm_num
    rw [hfl, div_one]
    exact half_mem_minorArcs_one (by norm_num)
  · have hval : sqfreeExpSum 5 (1 / 2) = (-2 : ℂ) := by
      rw [sqfreeExpSum_def]
      have hfl : ⌊(5 : ℝ)⌋₊ = 5 := by norm_num
      have hset : Finset.Icc 1 5 = {1, 2, 3, 4, 5} := by decide
      rw [hfl, hset]
      simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
        Nat.reduceEqDiff, or_self, not_false_eq_true, Finset.sum_singleton]
      have hmu1 : ArithmeticFunction.moebius 1 = 1 := ArithmeticFunction.moebius_apply_one
      have hmu2 : ArithmeticFunction.moebius 2 = -1 :=
        ArithmeticFunction.moebius_apply_prime Nat.prime_two
      have hmu3 : ArithmeticFunction.moebius 3 = -1 :=
        ArithmeticFunction.moebius_apply_prime Nat.prime_three
      have hmu4 : ArithmeticFunction.moebius 4 = 0 := by
        rw [show (4 : ℕ) = 2 ^ 2 by norm_num,
          ArithmeticFunction.moebius_apply_prime_pow Nat.prime_two (by norm_num)]
        norm_num
      have hmu5 : ArithmeticFunction.moebius 5 = -1 :=
        ArithmeticFunction.moebius_apply_prime (by decide)
      have he1 : stdExp (((1 : ℕ) : ℝ) * (1 / 2 : ℝ)) = -1 := by
        rw [Nat.cast_one, one_mul, stdExp_def, show 2 * (Real.pi : ℂ) * Complex.I * (1 / 2 : ℝ) =
          Real.pi * Complex.I by push_cast; ring, Complex.exp_pi_mul_I]
      have he2 : stdExp (((2 : ℕ) : ℝ) * (1 / 2 : ℝ)) = 1 := by
        rw [show ((2 : ℕ) : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, stdExp_one]
      have he3 : stdExp (((3 : ℕ) : ℝ) * (1 / 2 : ℝ)) = -1 := by
        rw [show ((3 : ℕ) : ℝ) * (1 / 2 : ℝ) = (1 / 2 : ℝ) + (1 : ℤ) by push_cast; ring,
          stdExp_add_intCast, show (1 / 2 : ℝ) = ((1 : ℕ) : ℝ) * (1 / 2 : ℝ) by norm_num, he1]
      have he4 : stdExp (((4 : ℕ) : ℝ) * (1 / 2 : ℝ)) = 1 := by
        rw [show ((4 : ℕ) : ℝ) * (1 / 2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, stdExp_natCast]
      have he5 : stdExp (((5 : ℕ) : ℝ) * (1 / 2 : ℝ)) = -1 := by
        rw [show ((5 : ℕ) : ℝ) * (1 / 2 : ℝ) = (1 / 2 : ℝ) + (2 : ℤ) by push_cast; ring,
          stdExp_add_intCast, show (1 / 2 : ℝ) = ((1 : ℕ) : ℝ) * (1 / 2 : ℝ) by norm_num, he1]
      rw [hmu1, hmu2, hmu3, hmu4, hmu5, he1, he2, he3, he4, he5]
      norm_num
    rw [hval]
    norm_num

end CircleMethod
