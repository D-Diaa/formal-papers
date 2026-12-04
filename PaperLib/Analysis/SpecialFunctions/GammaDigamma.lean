module

public import TauCeti.Analysis.SpecialFunctions.Gamma.Real

import TauCeti.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Gauss's Gamma Triplication Formula, Fractional Gamma Reductions, and Rational Digamma Values

This module develops Gauss's triplication formula for the complex and real Gamma functions, a
reusable reduction toolkit for fractional `Real.Gamma` values and products at denominators
`2, 3, 4, 6, 8, 9, 12`, the real digamma reflection, duplication, and triplication functional
equations, and Gauss's exact closed-form evaluations of `Real.digamma` and `Complex.digamma` at
rational arguments with denominator `3`, `4`, or `6` (together with paired eighth- and
twelfth-integer identities).

1. **Gauss's Gamma triplication formula**:
   `PaperLib.Complex.Gamma_mul_Gamma_add_third`, `PaperLib.Real.Gamma_mul_Gamma_add_third`, and the
   isolated form `PaperLib.Real.Gamma_three_mul_eq`, proved first on `(0, ∞)` from the
   `1 / 3`-shift invariance of the triplication quotient combined with `TauCeti`'s Euler limit
   asymptotic `Real.isEquivalent_Gamma_natCast_add_one_add` and Euler's reflection formula at
   `1 / 3`, then extended to all of `ℂ` and `ℝ` via analytic continuation of the entire reciprocal
   Gamma product.
2. **Fractional `Real.Gamma` reduction toolkit**:
   explicit half-integer values (`3 / 2`, `5 / 2`, `7 / 2`), Euler reflection products at
   denominators `3, 4, 6, 8, 12`, Legendre duplication identities at `1 / 6, 1 / 3, 1 / 8, 3 / 8,
   1 / 12, 5 / 12`, algebraic reductions `PaperLib.Real.Gamma_one_sixth_eq` and
   `PaperLib.Real.Gamma_five_sixths_eq` expressing `Γ(1 / 6)` and `Γ(5 / 6)` in terms of
   `Γ(1 / 3)²` and `Γ(2 / 3)²`, and Gauss triplication reductions at `1 / 12, 1 / 4, 1 / 9, 2 / 9`
   (including `PaperLib.Real.Gamma_one_twelfth_mul_Gamma_five_twelfths` and
   `PaperLib.Real.Gamma_seven_twelfths_mul_Gamma_eleven_twelfths`).
3. **Digamma functional equations and Gauss rational digamma values**:
   `PaperLib.Complex.digamma_three_mul`, `PaperLib.Real.digamma_nat_add_one`,
   `PaperLib.Real.digamma_one_sub_eq_cot`, `PaperLib.Real.digamma_one_sub_eq_cos_div_sin`,
   `PaperLib.Real.digamma_two_mul_eq_half`, `PaperLib.Real.digamma_three_mul`, exact evaluations of
   `Real.digamma` and `Complex.digamma` at `1 / 3, 2 / 3, 1 / 4, 3 / 4, 1 / 6, 5 / 6`, and exact
   paired sum formulas at denominators `8` and `12`.

## Main declarations

* `PaperLib.Complex.Gamma_mul_Gamma_add_third`, `PaperLib.Real.Gamma_mul_Gamma_add_third`,
  `PaperLib.Real.Gamma_three_mul_eq`:
  Gauss's Gamma triplication formula on `ℂ` and `ℝ`.
* `PaperLib.Real.Gamma_three_halves_eq`, `PaperLib.Real.Gamma_five_halves_eq`,
  `PaperLib.Real.Gamma_seven_halves_eq`, `PaperLib.Real.Gamma_one_third_mul_Gamma_two_thirds_eq`,
  `PaperLib.Real.Gamma_one_fourth_mul_Gamma_three_fourths`,
  `PaperLib.Real.Gamma_one_sixth_mul_Gamma_five_sixths`,
  `PaperLib.Real.Gamma_one_sixth_mul_Gamma_two_thirds`,
  `PaperLib.Real.Gamma_one_third_mul_Gamma_five_sixths`, `PaperLib.Real.Gamma_one_sixth_eq`,
  `PaperLib.Real.Gamma_five_sixths_eq`, `PaperLib.Real.Gamma_one_eighth_mul_Gamma_seven_eighths`,
  `PaperLib.Real.Gamma_three_eighths_mul_Gamma_five_eighths`, `PaperLib.Real.Gamma_eighths_prod`,
  `PaperLib.Real.Gamma_one_eighth_mul_Gamma_five_eighths`,
  `PaperLib.Real.Gamma_three_eighths_mul_Gamma_seven_eighths`,
  `PaperLib.Real.Gamma_one_twelfth_mul_Gamma_eleven_twelfths`,
  `PaperLib.Real.Gamma_five_twelfths_mul_Gamma_seven_twelfths`,
  `PaperLib.Real.Gamma_twelfths_prod`, `PaperLib.Real.Gamma_one_twelfth_mul_Gamma_seven_twelfths`,
  `PaperLib.Real.Gamma_five_twelfths_mul_Gamma_eleven_twelfths`,
  `PaperLib.Real.Gamma_one_twelfth_mul_Gamma_five_twelfths_mul_Gamma_three_fourths`,
  `PaperLib.Real.Gamma_one_twelfth_mul_Gamma_five_twelfths`,
  `PaperLib.Real.Gamma_one_fourth_mul_Gamma_seven_twelfths_mul_Gamma_eleven_twelfths`,
  `PaperLib.Real.Gamma_seven_twelfths_mul_Gamma_eleven_twelfths`,
  `PaperLib.Real.Gamma_one_ninth_mul_Gamma_four_ninths_mul_Gamma_seven_ninths`,
  `PaperLib.Real.Gamma_two_ninths_mul_Gamma_five_ninths_mul_Gamma_eight_ninths`:
  fractional `Real.Gamma` evaluation and reduction identities.
* `PaperLib.Complex.digamma_three_mul`, `PaperLib.Real.digamma_nat_add_one`,
  `PaperLib.Real.digamma_one_sub_eq_cot`, `PaperLib.Real.digamma_one_sub_eq_cos_div_sin`,
  `PaperLib.Real.digamma_two_mul_eq_half`, `PaperLib.Real.digamma_three_mul`:
  digamma reflection, duplication, triplication, and integer-argument formulas.
* `PaperLib.Real.digamma_one_third`, `PaperLib.Real.digamma_two_thirds`,
  `PaperLib.Real.digamma_one_fourth`, `PaperLib.Real.digamma_three_fourths`,
  `PaperLib.Real.digamma_one_sixth`, `PaperLib.Real.digamma_five_sixths`,
  `PaperLib.Complex.digamma_one_third`, `PaperLib.Complex.digamma_two_thirds`,
  `PaperLib.Complex.digamma_one_fourth`, `PaperLib.Complex.digamma_three_fourths`,
  `PaperLib.Complex.digamma_one_sixth`, `PaperLib.Complex.digamma_five_sixths`,
  `PaperLib.Real.digamma_one_eighth_add_digamma_five_eighths`,
  `PaperLib.Real.digamma_three_eighths_add_digamma_seven_eighths`,
  `PaperLib.Real.digamma_one_twelfth_add_digamma_five_twelfths`,
  `PaperLib.Real.digamma_seven_twelfths_add_digamma_eleven_twelfths`:
  Gauss rational digamma values and paired eighth/twelfth sum identities.
-/

public section

noncomputable section

open Filter Asymptotics Set
open scoped Nat Topology Real

/-! ### 1. Gauss's Gamma Triplication Formula -/

namespace PaperLib.Real

open _root_.Real

private lemma isEquivalent_Gamma_natCast_add_div (a b : ℝ) :
    (fun n : ℕ ↦ Gamma (n + a) / Gamma (n + b)) ~[atTop] fun n : ℕ ↦ (n : ℝ) ^ (a - b) := by
  have h := (isEquivalent_Gamma_natCast_add_one_add (a - 1)).div
    (isEquivalent_Gamma_natCast_add_one_add (b - 1))
  refine (h.congr_left ?_).congr_right ?_
  · refine Eventually.of_forall fun n ↦ ?_
    simp only [Pi.div_apply]
    rw [show (n : ℝ) + 1 + (a - 1) = n + a by ring, show (n : ℝ) + 1 + (b - 1) = n + b by ring]
  · filter_upwards [eventually_ne_atTop 0] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
    have hfac : (n ! : ℝ) ≠ 0 := by positivity
    simp only [Pi.div_apply]
    rw [mul_div_mul_right _ _ hfac, ← rpow_sub hn', show a - 1 - (b - 1) = a - b by ring]

private def gammaTriplicationQuotient (x : ℝ) : ℝ :=
  Gamma x * Gamma (x + 1 / 3) * Gamma (x + 2 / 3) / ((3 : ℝ) ^ (-3 * x) * Gamma (3 * x))

private lemma gammaTriplicationQuotient_pos {x : ℝ} (hx : 0 < x) :
    0 < gammaTriplicationQuotient x := by
  have hx1 : 0 < x + 1 / 3 := by linarith
  have hx2 : 0 < x + 2 / 3 := by linarith
  have hx3 : 0 < 3 * x := by linarith
  dsimp [gammaTriplicationQuotient]
  exact div_pos
    (mul_pos (mul_pos (Gamma_pos_of_pos hx) (Gamma_pos_of_pos hx1)) (Gamma_pos_of_pos hx2))
    (mul_pos (rpow_pos_of_pos (by norm_num) _) (Gamma_pos_of_pos hx3))

private lemma gammaTriplicationQuotient_add_third {x : ℝ} (hx : 0 < x) :
    gammaTriplicationQuotient (x + 1 / 3) = gammaTriplicationQuotient x := by
  have hx3 : 3 * x ≠ 0 := by positivity
  have hpow3 : (3 : ℝ) ^ (-3 * (x + 1 / 3)) = (3 : ℝ) ^ (-3 * x) / 3 := by
    rw [show -3 * (x + 1 / 3) = -3 * x - 1 by ring, rpow_sub (by norm_num : (0 : ℝ) < 3), rpow_one]
  dsimp [gammaTriplicationQuotient]
  rw [show x + 1 / 3 + 1 / 3 = x + 2 / 3 by ring,
    show x + 1 / 3 + 2 / 3 = x + 1 by ring,
    show 3 * (x + 1 / 3) = 3 * x + 1 by ring,
    Gamma_add_one hx.ne', Gamma_add_one hx3, hpow3]
  have hGx : Gamma (3 * x) ≠ 0 := (Gamma_pos_of_pos (by positivity)).ne'
  have hp : (3 : ℝ) ^ (-3 * x) ≠ 0 := (rpow_pos_of_pos (by norm_num) _).ne'
  field_simp [hx.ne', hGx, hp]

private lemma gammaTriplicationQuotient_add_nat {x : ℝ} (hx : 0 < x) (n : ℕ) :
    gammaTriplicationQuotient (x + n) = gammaTriplicationQuotient x := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hxn : 0 < x + n := by linarith [Nat.cast_nonneg (α := ℝ) n]
    rw [Nat.cast_succ,
      show x + ((n : ℝ) + 1) = (x + n + 1 / 3 + 1 / 3) + 1 / 3 by ring,
      gammaTriplicationQuotient_add_third (by linarith),
      gammaTriplicationQuotient_add_third (by linarith),
      gammaTriplicationQuotient_add_third hxn, ih]

private lemma gammaTriplicationQuotient_eq_third {s : ℝ} (hs : 0 < s) :
    gammaTriplicationQuotient s = gammaTriplicationQuotient (1 / 3) := by
  have h1 : (fun n : ℕ ↦ Gamma (n + s) / Gamma (n + 1 / 3)) ~[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ (s - 1 / 3) :=
    isEquivalent_Gamma_natCast_add_div s (1 / 3)
  have h2 : (fun n : ℕ ↦ Gamma (n + (s + 1 / 3)) / Gamma (n + 2 / 3)) ~[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ ((s + 1 / 3) - 2 / 3) :=
    isEquivalent_Gamma_natCast_add_div (s + 1 / 3) (2 / 3)
  have h3 : (fun n : ℕ ↦ Gamma (n + (s + 2 / 3)) / Gamma (n + 1)) ~[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ ((s + 2 / 3) - 1) :=
    isEquivalent_Gamma_natCast_add_div (s + 2 / 3) 1
  have h4 : (fun _ : ℕ ↦ (3 : ℝ) ^ (3 * s - 1)) ~[atTop]
      fun _ : ℕ ↦ (3 : ℝ) ^ (3 * s - 1) :=
    IsEquivalent.refl
  have ht3 : Tendsto (fun n : ℕ ↦ 3 * n) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun n hn ↦ by omega⟩
  have h5 : (fun n : ℕ ↦ Gamma ((3 * n : ℕ) + 1) / Gamma ((3 * n : ℕ) + 3 * s)) ~[atTop]
      fun n : ℕ ↦ ((3 * n : ℕ) : ℝ) ^ (1 - 3 * s) :=
    ((isEquivalent_Gamma_natCast_add_div 1 (3 * s)).isLittleO.comp_tendsto ht3).isEquivalent
  have hprod := (((h1.mul h2).mul h3).mul h4).mul h5
  have heq : (fun n : ℕ ↦
      gammaTriplicationQuotient (s + n) / gammaTriplicationQuotient (1 / 3 + n)) ~[atTop]
      fun _ : ℕ ↦ (1 : ℝ) := by
    refine (hprod.congr_left ?_).congr_right ?_
    · refine Eventually.of_forall fun n ↦ ?_
      have hG1 : Gamma (n + 1 / 3) ≠ 0 := (Gamma_pos_of_pos (by positivity)).ne'
      have hG2 : Gamma (n + 2 / 3) ≠ 0 := (Gamma_pos_of_pos (by positivity)).ne'
      have hG3 : Gamma ((n : ℝ) + 1) ≠ 0 := (Gamma_pos_of_pos (by positivity)).ne'
      have hG3s : Gamma ((3 * n : ℕ) + 3 * s) ≠ 0 :=
        (Gamma_pos_of_pos (by positivity)).ne'
      have hG31 : Gamma (((3 * n : ℕ) : ℝ) + 1) ≠ 0 :=
        (Gamma_pos_of_pos (by positivity)).ne'
      have hp1 : (3 : ℝ) ^ (-3 * ((n : ℝ) + s)) ≠ 0 := (rpow_pos_of_pos (by norm_num) _).ne'
      have hp2 : (3 : ℝ) ^ (-3 * ((n : ℝ) + 1 / 3)) ≠ 0 :=
        (rpow_pos_of_pos (by norm_num) _).ne'
      have hp_div : (3 : ℝ) ^ (-3 * ((n : ℝ) + 1 / 3)) / (3 : ℝ) ^ (-3 * ((n : ℝ) + s)) =
          (3 : ℝ) ^ (3 * s - 1) := by
        rw [← rpow_sub (by norm_num : (0 : ℝ) < 3)]
        congr 1; ring
      simp only [Pi.mul_apply, gammaTriplicationQuotient]
      rw [show s + (n : ℝ) + 1 / 3 = n + (s + 1 / 3) by ring,
        show s + (n : ℝ) + 2 / 3 = n + (s + 2 / 3) by ring,
        show s + (n : ℝ) = n + s by ring,
        show (1 / 3 : ℝ) + n + 1 / 3 = n + 2 / 3 by ring,
        show (1 / 3 : ℝ) + n + 2 / 3 = n + 1 by ring,
        show (1 / 3 : ℝ) + n = n + 1 / 3 by ring,
        show 3 * ((n : ℝ) + s) = ((3 * n : ℕ) : ℝ) + 3 * s by push_cast; ring,
        show 3 * ((n : ℝ) + 1 / 3) = ((3 * n : ℕ) : ℝ) + 1 by push_cast; ring,
        ← hp_div]
      field_simp [hG1, hG2, hG3, hG3s, hG31, hp1, hp2]
    · filter_upwards [eventually_ne_atTop 0] with n hn
      have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
      simp only [Pi.mul_apply]
      rw [← rpow_add hn', ← rpow_add hn',
        show s - 1 / 3 + (s + 1 / 3 - 2 / 3) + (s + 2 / 3 - 1) = 3 * s - 1 by ring,
        Nat.cast_mul, Nat.cast_ofNat, mul_rpow (by norm_num : (0 : ℝ) ≤ 3) hn'.le,
        show (n : ℝ) ^ (3 * s - 1) * (3 : ℝ) ^ (3 * s - 1) *
            ((3 : ℝ) ^ (1 - 3 * s) * (n : ℝ) ^ (1 - 3 * s)) =
          ((n : ℝ) ^ (3 * s - 1) * (n : ℝ) ^ (1 - 3 * s)) *
            ((3 : ℝ) ^ (3 * s - 1) * (3 : ℝ) ^ (1 - 3 * s)) by ring,
        ← rpow_add hn', ← rpow_add (by norm_num : (0 : ℝ) < 3),
        show 3 * s - 1 + (1 - 3 * s) = 0 by ring, rpow_zero, rpow_zero, mul_one]
  have hlim : Tendsto (fun _ : ℕ ↦
      gammaTriplicationQuotient s / gammaTriplicationQuotient (1 / 3)) atTop (𝓝 1) := by
    refine heq.tendsto_const.congr fun n ↦ ?_
    rw [gammaTriplicationQuotient_add_nat hs n,
      gammaTriplicationQuotient_add_nat (by norm_num : (0 : ℝ) < 1 / 3) n]
  have hdiv : gammaTriplicationQuotient s / gammaTriplicationQuotient (1 / 3) = 1 :=
    tendsto_nhds_unique tendsto_const_nhds hlim
  exact (div_eq_one_iff_eq (gammaTriplicationQuotient_pos (by norm_num)).ne').mp hdiv

private lemma Gamma_mul_Gamma_add_third_of_pos {s : ℝ} (hs : 0 < s) :
    Gamma s * Gamma (s + 1 / 3) * Gamma (s + 2 / 3) =
      2 * π * (3 : ℝ) ^ (1 / 2 - 3 * s) * Gamma (3 * s) := by
  have hQ := gammaTriplicationQuotient_eq_third hs
  have hval : gammaTriplicationQuotient (1 / 3) = 2 * π * (3 : ℝ) ^ (1 / 2 : ℝ) := by
    have href := Gamma_mul_Gamma_one_sub (1 / 3 : ℝ)
    rw [show (1 : ℝ) - 1 / 3 = 2 / 3 by ring,
      show π * (1 / 3 : ℝ) = π / 3 by ring, sin_pi_div_three] at href
    dsimp [gammaTriplicationQuotient]
    rw [show (1 / 3 : ℝ) + 1 / 3 = 2 / 3 by ring,
      show (1 / 3 : ℝ) + 2 / 3 = 1 by ring,
      show 3 * (1 / 3 : ℝ) = 1 by ring,
      show -3 * (1 / 3 : ℝ) = -1 by ring,
      Gamma_one, mul_one, mul_one, href, rpow_neg_one, ← sqrt_eq_rpow]
    have hsq3 : √3 ≠ 0 := (sqrt_pos.mpr (by norm_num)).ne'
    field_simp [hsq3]
    rw [sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  rw [hval] at hQ
  dsimp [gammaTriplicationQuotient] at hQ
  have hden : (3 : ℝ) ^ (-3 * s) * Gamma (3 * s) ≠ 0 :=
    mul_ne_zero (rpow_pos_of_pos (by norm_num) _).ne' (Gamma_pos_of_pos (by positivity)).ne'
  rw [div_eq_iff hden] at hQ
  calc
    Gamma s * Gamma (s + 1 / 3) * Gamma (s + 2 / 3)
      = 2 * π * ((3 : ℝ) ^ (1 / 2 : ℝ) * (3 : ℝ) ^ (-3 * s)) * Gamma (3 * s) := by
          linear_combination hQ
    _ = 2 * π * (3 : ℝ) ^ (1 / 2 - 3 * s) * Gamma (3 * s) := by
          congr 2; rw [← rpow_add (by norm_num : (0 : ℝ) < 3)]; congr 1; ring

end PaperLib.Real

namespace PaperLib.Complex

open _root_.Complex

/-- **Gauss's Gamma triplication formula on `ℂ`**: for every complex number `s`,
`Γ(s) * Γ(s + 1 / 3) * Γ(s + 2 / 3) = 2 * π * 3 ^ (1 / 2 - 3 * s) * Γ(3 * s)`. -/
theorem Gamma_mul_Gamma_add_third (s : ℂ) :
    Gamma s * Gamma (s + 1 / 3) * Gamma (s + 2 / 3) =
      2 * π * (3 : ℂ) ^ (1 / 2 - 3 * s) * Gamma (3 * s) := by
  suffices (fun z : ℂ ↦ (Gamma z)⁻¹ * (Gamma (z + 1 / 3))⁻¹ * (Gamma (z + 2 / 3))⁻¹) =
      fun z : ℂ ↦ (2 * (π : ℂ))⁻¹ * (3 : ℂ) ^ (3 * z - 1 / 2) * (Gamma (3 * z))⁻¹ by
    convert congr_arg Inv.inv (congr_fun this s) using 1
    · rw [mul_inv, mul_inv, inv_inv, inv_inv, inv_inv]
    · rw [mul_inv, mul_inv, inv_inv, inv_inv, ← cpow_neg, neg_sub]
  have h1 : AnalyticOnNhd ℂ
      (fun z : ℂ ↦ (Gamma z)⁻¹ * (Gamma (z + 1 / 3))⁻¹ * (Gamma (z + 2 / 3))⁻¹) univ := by
    refine DifferentiableOn.analyticOnNhd ?_ isOpen_univ
    refine ((differentiable_one_div_Gamma.mul ?_).mul ?_).differentiableOn
    · exact differentiable_one_div_Gamma.comp (differentiable_id.add (differentiable_const _))
    · exact differentiable_one_div_Gamma.comp (differentiable_id.add (differentiable_const _))
  have h2 : AnalyticOnNhd ℂ
      (fun z : ℂ ↦ (2 * (π : ℂ))⁻¹ * (3 : ℂ) ^ (3 * z - 1 / 2) * (Gamma (3 * z))⁻¹) univ := by
    refine DifferentiableOn.analyticOnNhd ?_ isOpen_univ
    refine ((Differentiable.const_mul ?_ _).mul ?_).differentiableOn
    · refine fun t ↦ DifferentiableAt.const_cpow ?_ (Or.inl (by norm_num : (3 : ℂ) ≠ 0))
      exact (differentiableAt_id.const_mul _).sub_const _
    · exact differentiable_one_div_Gamma.comp (differentiable_id.const_mul _)
  have h3 : Tendsto ((↑) : ℝ → ℂ) (𝓝[≠] 1) (𝓝[≠] 1) := by
    rw [tendsto_nhdsWithin_iff]
    exact ⟨tendsto_nhdsWithin_of_tendsto_nhds continuous_ofReal.continuousAt,
      eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun t ht ↦ ofReal_ne_one.mpr ht)⟩
  refine AnalyticOnNhd.eq_of_frequently_eq h1 h2 (h3.frequently ?_)
  refine ((Eventually.filter_mono nhdsWithin_le_nhds) ?_).frequently
  refine (eventually_gt_nhds zero_lt_one).mp (Eventually.of_forall fun t ht ↦ ?_)
  have hreal :=
    congr_arg (fun u : ℝ ↦ ((u : ℂ))⁻¹) (PaperLib.Real.Gamma_mul_Gamma_add_third_of_pos ht)
  rw [ofReal_mul, ofReal_mul, mul_inv, mul_inv, ← Gamma_ofReal, ← Gamma_ofReal, ← Gamma_ofReal,
    show ((t + 1 / 3 : ℝ) : ℂ) = (t : ℂ) + 1 / 3 by push_cast; ring,
    show ((t + 2 / 3 : ℝ) : ℂ) = (t : ℂ) + 2 / 3 by push_cast; ring] at hreal
  rw [hreal, ofReal_mul, ofReal_mul, ofReal_mul, ofReal_ofNat,
    ofReal_cpow (by norm_num : (0 : ℝ) ≤ 3), ← Gamma_ofReal,
    show ((3 * t : ℝ) : ℂ) = 3 * (t : ℂ) by push_cast; ring,
    show ((1 / 2 - 3 * t : ℝ) : ℂ) = 1 / 2 - 3 * (t : ℂ) by push_cast; ring,
    show ((3 : ℝ) : ℂ) = 3 by norm_cast, mul_inv, mul_inv, ← cpow_neg, neg_sub]

end PaperLib.Complex

namespace PaperLib.Real

open _root_.Real

/-- **Gauss's Gamma triplication formula on `ℝ`**: for every real number `s`,
`Γ(s) * Γ(s + 1 / 3) * Γ(s + 2 / 3) = 2 * π * 3 ^ (1 / 2 - 3 * s) * Γ(3 * s)`. -/
theorem Gamma_mul_Gamma_add_third (s : ℝ) :
    Gamma s * Gamma (s + 1 / 3) * Gamma (s + 2 / 3) =
      2 * π * (3 : ℝ) ^ (1 / 2 - 3 * s) * Gamma (3 * s) := by
  rw [← _root_.Complex.ofReal_inj]
  simpa only [← _root_.Complex.Gamma_ofReal, _root_.Complex.ofReal_cpow (by norm_num : (0 : ℝ) ≤ 3),
    _root_.Complex.ofReal_mul, _root_.Complex.ofReal_add, _root_.Complex.ofReal_sub,
    _root_.Complex.ofReal_div, _root_.Complex.ofReal_one, _root_.Complex.ofReal_ofNat] using
    PaperLib.Complex.Gamma_mul_Gamma_add_third (s : ℂ)

/-- **Gauss's Gamma triplication formula in isolated `Γ(3s)` form**: for every `s : ℝ`,
`Γ(3 * s) = 3 ^ (3 * s - 1 / 2) * (Γ(s) * Γ(s + 1 / 3) * Γ(s + 2 / 3) / (2 * π))`. -/
theorem Gamma_three_mul_eq (s : ℝ) :
    Gamma (3 * s) =
      (3 : ℝ) ^ (3 * s - 1 / 2) *
        (Gamma s * Gamma (s + 1 / 3) * Gamma (s + 2 / 3) / (2 * π)) := by
  have hpi : 2 * π ≠ 0 := by positivity
  have hpow : (3 : ℝ) ^ (3 * s - 1 / 2) * (3 : ℝ) ^ (1 / 2 - 3 * s) = 1 := by
    rw [← rpow_add (by norm_num : (0 : ℝ) < 3), show 3 * s - 1 / 2 + (1 / 2 - 3 * s) = 0 by ring,
      rpow_zero]
  rw [Gamma_mul_Gamma_add_third s]
  calc
    Gamma (3 * s) = Gamma (3 * s) * ((3 : ℝ) ^ (3 * s - 1 / 2) * (3 : ℝ) ^ (1 / 2 - 3 * s)) := by
      rw [hpow, mul_one]
    _ = _ := by field_simp [hpi]

/-! ### 2. Fractional `Real.Gamma` Reduction Toolkit -/

/-- Exact half-integer Gamma evaluation `Γ(3 / 2) = √π / 2`. -/
theorem Gamma_three_halves_eq : Gamma (3 / 2) = √π / 2 := by
  rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Gamma_add_one (by norm_num), Gamma_one_half_eq]
  ring

/-- Exact half-integer Gamma evaluation `Γ(5 / 2) = 3 * √π / 4`. -/
theorem Gamma_five_halves_eq : Gamma (5 / 2) = 3 * √π / 4 := by
  rw [show (5 / 2 : ℝ) = 3 / 2 + 1 by norm_num, Gamma_add_one (by norm_num), Gamma_three_halves_eq]
  ring

/-- Exact half-integer Gamma evaluation `Γ(7 / 2) = 15 * √π / 8`. -/
theorem Gamma_seven_halves_eq : Gamma (7 / 2) = 15 * √π / 8 := by
  rw [show (7 / 2 : ℝ) = 5 / 2 + 1 by norm_num, Gamma_add_one (by norm_num), Gamma_five_halves_eq]
  ring

/-- **Euler reflection at `1 / 3`**: `Γ(1 / 3) * Γ(2 / 3) = 2 * π / √3`. -/
theorem Gamma_one_third_mul_Gamma_two_thirds_eq :
    Gamma (1 / 3) * Gamma (2 / 3) = 2 * π / √3 := by
  have h := Gamma_mul_Gamma_one_sub (1 / 3 : ℝ)
  rw [show (1 : ℝ) - 1 / 3 = 2 / 3 by ring, show π * (1 / 3 : ℝ) = π / 3 by ring,
    sin_pi_div_three] at h
  rw [h, div_div_eq_mul_div, mul_comm π 2]

/-- **Euler reflection at `1 / 4`**: `Γ(1 / 4) * Γ(3 / 4) = √2 * π`. -/
theorem Gamma_one_fourth_mul_Gamma_three_fourths :
    Gamma (1 / 4) * Gamma (3 / 4) = √2 * π := by
  have h := Gamma_mul_Gamma_one_sub (1 / 4 : ℝ)
  rw [show (1 : ℝ) - 1 / 4 = 3 / 4 by ring, show π * (1 / 4 : ℝ) = π / 4 by ring,
    sin_pi_div_four] at h
  have hsq2 : √2 ≠ 0 := (sqrt_pos.mpr (by norm_num)).ne'
  rw [h]
  field_simp [hsq2]
  rw [sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

/-- **Euler reflection at `1 / 6`**: `Γ(1 / 6) * Γ(5 / 6) = 2 * π`. -/
theorem Gamma_one_sixth_mul_Gamma_five_sixths :
    Gamma (1 / 6) * Gamma (5 / 6) = 2 * π := by
  have h := Gamma_mul_Gamma_one_sub (1 / 6 : ℝ)
  rw [show (1 : ℝ) - 1 / 6 = 5 / 6 by ring, show π * (1 / 6 : ℝ) = π / 6 by ring,
    sin_pi_div_six] at h
  rw [h]; ring

/-- **Legendre duplication at `1 / 6`**:
`Γ(1 / 6) * Γ(2 / 3) = √π * 2 ^ (2 / 3) * Γ(1 / 3)`. -/
theorem Gamma_one_sixth_mul_Gamma_two_thirds :
    Gamma (1 / 6) * Gamma (2 / 3) = √π * (2 : ℝ) ^ (2 / 3 : ℝ) * Gamma (1 / 3) := by
  have h := Gamma_mul_Gamma_add_half (1 / 6 : ℝ)
  rw [show (1 / 6 : ℝ) + 1 / 2 = 2 / 3 by ring, show 2 * (1 / 6 : ℝ) = 1 / 3 by ring,
    show (1 : ℝ) - 1 / 3 = 2 / 3 by ring] at h
  linarith

/-- **Legendre duplication at `1 / 3`**:
`Γ(1 / 3) * Γ(5 / 6) = √π * 2 ^ (1 / 3) * Γ(2 / 3)`. -/
theorem Gamma_one_third_mul_Gamma_five_sixths :
    Gamma (1 / 3) * Gamma (5 / 6) = √π * (2 : ℝ) ^ (1 / 3 : ℝ) * Gamma (2 / 3) := by
  have h := Gamma_mul_Gamma_add_half (1 / 3 : ℝ)
  rw [show (1 / 3 : ℝ) + 1 / 2 = 5 / 6 by ring, show (1 : ℝ) - 2 * (1 / 3 : ℝ) = 1 / 3 by ring,
    show 2 * (1 / 3 : ℝ) = 2 / 3 by ring] at h
  linarith

/-- **Algebraic reduction of `Γ(1 / 6)` to `Γ(1 / 3)²`**:
`Γ(1 / 6) = (√3 / √π) * 2 ^ (-1 / 3) * Γ(1 / 3) ^ 2`. -/
theorem Gamma_one_sixth_eq :
    Gamma (1 / 6) = √3 / √π * (2 : ℝ) ^ (-1 / 3 : ℝ) * Gamma (1 / 3) ^ 2 := by
  have hdup := Gamma_one_sixth_mul_Gamma_two_thirds
  have href := Gamma_one_third_mul_Gamma_two_thirds_eq
  have hsqpi : √π ≠ 0 := (sqrt_pos.mpr pi_pos).ne'
  have hsq3 : √3 ≠ 0 := (sqrt_pos.mpr (by norm_num)).ne'
  have hpow : (2 : ℝ) ^ (2 / 3 : ℝ) = 2 * (2 : ℝ) ^ (-1 / 3 : ℝ) := by
    rw [← rpow_one_add' (by norm_num : (0 : ℝ) ≤ 2) (by norm_num)]; congr 1; ring
  have hmul : Gamma (1 / 6) * (Gamma (1 / 3) * Gamma (2 / 3)) =
      √π * (2 : ℝ) ^ (2 / 3 : ℝ) * Gamma (1 / 3) ^ 2 := by
    calc
      Gamma (1 / 6) * (Gamma (1 / 3) * Gamma (2 / 3))
        = (Gamma (1 / 6) * Gamma (2 / 3)) * Gamma (1 / 3) := by ring
      _ = √π * (2 : ℝ) ^ (2 / 3 : ℝ) * Gamma (1 / 3) ^ 2 := by rw [hdup]; ring
  rw [href, hpow] at hmul
  field_simp [hsqpi, hsq3] at hmul ⊢
  refine mul_right_cancel₀ hsqpi ?_
  calc
    Gamma (1 / 6) * √π * √π = Gamma (1 / 6) * π := by rw [mul_assoc, mul_self_sqrt pi_pos.le]
    _ = √3 * 2 ^ (-(1 / 3 : ℝ)) * Gamma (1 / 3) ^ 2 * √π := by rw [hmul]; ring

/-- **Algebraic reduction of `Γ(5 / 6)` to `Γ(2 / 3)²`**:
`Γ(5 / 6) = (√3 / √π) * 2 ^ (-2 / 3) * Γ(2 / 3) ^ 2`. -/
theorem Gamma_five_sixths_eq :
    Gamma (5 / 6) = √3 / √π * (2 : ℝ) ^ (-2 / 3 : ℝ) * Gamma (2 / 3) ^ 2 := by
  have hdup := Gamma_one_third_mul_Gamma_five_sixths
  have href := Gamma_one_third_mul_Gamma_two_thirds_eq
  have hsqpi : √π ≠ 0 := (sqrt_pos.mpr pi_pos).ne'
  have hsq3 : √3 ≠ 0 := (sqrt_pos.mpr (by norm_num)).ne'
  have hpow : (2 : ℝ) ^ (1 / 3 : ℝ) = 2 * (2 : ℝ) ^ (-2 / 3 : ℝ) := by
    rw [← rpow_one_add' (by norm_num : (0 : ℝ) ≤ 2) (by norm_num)]; congr 1; ring
  have hmul : Gamma (5 / 6) * (Gamma (1 / 3) * Gamma (2 / 3)) =
      √π * (2 : ℝ) ^ (1 / 3 : ℝ) * Gamma (2 / 3) ^ 2 := by
    calc
      Gamma (5 / 6) * (Gamma (1 / 3) * Gamma (2 / 3))
        = (Gamma (1 / 3) * Gamma (5 / 6)) * Gamma (2 / 3) := by ring
      _ = √π * (2 : ℝ) ^ (1 / 3 : ℝ) * Gamma (2 / 3) ^ 2 := by rw [hdup]; ring
  rw [href, hpow] at hmul
  field_simp [hsqpi, hsq3] at hmul ⊢
  refine mul_right_cancel₀ hsqpi ?_
  calc
    Gamma (5 / 6) * √π * √π = Gamma (5 / 6) * π := by rw [mul_assoc, mul_self_sqrt pi_pos.le]
    _ = √3 * 2 ^ (-(2 / 3 : ℝ)) * Gamma (2 / 3) ^ 2 * √π := by rw [hmul]; ring

private lemma sin_three_pi_div_eight : sin (3 * π / 8) = √(2 + √2) / 2 := by
  rw [show 3 * π / 8 = π / 2 - π / 8 by ring, sin_pi_div_two_sub, cos_pi_div_eight]

private lemma sqrt_two_sub_mul_sqrt_two_add : √(2 - √2) * √(2 + √2) = √2 := by
  have h2 : √2 ≤ 2 := by
    rw [← sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact sqrt_le_sqrt (by norm_num)
  rw [← sqrt_mul (by linarith)]
  congr 1
  have hsq : √2 * √2 = 2 := mul_self_sqrt (by norm_num)
  linear_combination -hsq

/-- **Euler reflection at `1 / 8`**: `Γ(1 / 8) * Γ(7 / 8) = √2 * √(2 + √2) * π`. -/
theorem Gamma_one_eighth_mul_Gamma_seven_eighths :
    Gamma (1 / 8) * Gamma (7 / 8) = √2 * √(2 + √2) * π := by
  have h := Gamma_mul_Gamma_one_sub (1 / 8 : ℝ)
  rw [show (1 : ℝ) - 1 / 8 = 7 / 8 by ring, show π * (1 / 8 : ℝ) = π / 8 by ring,
    sin_pi_div_eight] at h
  have hsub_pos : 0 < 2 - √2 := by
    have : √2 < 2 := by
      rw [← sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      exact sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  have hne : √(2 - √2) ≠ 0 := (sqrt_pos.mpr hsub_pos).ne'
  rw [h, div_eq_iff (div_ne_zero hne two_ne_zero)]
  calc
    π = √2 * √2 * (π / 2) := by rw [mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; ring
    _ = √2 * (√(2 - √2) * √(2 + √2)) * (π / 2) := by rw [sqrt_two_sub_mul_sqrt_two_add]
    _ = √2 * √(2 + √2) * π * (√(2 - √2) / 2) := by ring

/-- **Euler reflection at `3 / 8`**: `Γ(3 / 8) * Γ(5 / 8) = √2 * √(2 - √2) * π`. -/
theorem Gamma_three_eighths_mul_Gamma_five_eighths :
    Gamma (3 / 8) * Gamma (5 / 8) = √2 * √(2 - √2) * π := by
  have h := Gamma_mul_Gamma_one_sub (3 / 8 : ℝ)
  rw [show (1 : ℝ) - 3 / 8 = 5 / 8 by ring, show π * (3 / 8 : ℝ) = 3 * π / 8 by ring,
    sin_three_pi_div_eight] at h
  have hne : √(2 + √2) ≠ 0 := (sqrt_pos.mpr (by positivity)).ne'
  rw [h, div_eq_iff (div_ne_zero hne two_ne_zero)]
  calc
    π = √2 * √2 * (π / 2) := by rw [mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; ring
    _ = √2 * (√(2 - √2) * √(2 + √2)) * (π / 2) := by rw [sqrt_two_sub_mul_sqrt_two_add]
    _ = √2 * √(2 - √2) * π * (√(2 + √2) / 2) := by ring

/-- **Product of `Γ` over primitive eighth-integers**:
`Γ(1 / 8) * Γ(3 / 8) * Γ(5 / 8) * Γ(7 / 8) = 2 * √2 * π ^ 2`. -/
theorem Gamma_eighths_prod :
    Gamma (1 / 8) * Gamma (3 / 8) * Gamma (5 / 8) * Gamma (7 / 8) = 2 * √2 * π ^ 2 := by
  calc
    Gamma (1 / 8) * Gamma (3 / 8) * Gamma (5 / 8) * Gamma (7 / 8)
      = (Gamma (1 / 8) * Gamma (7 / 8)) * (Gamma (3 / 8) * Gamma (5 / 8)) := by ring
    _ = (√2 * √(2 + √2) * π) * (√2 * √(2 - √2) * π) := by
          rw [Gamma_one_eighth_mul_Gamma_seven_eighths, Gamma_three_eighths_mul_Gamma_five_eighths]
    _ = (√2 * √2) * (√(2 - √2) * √(2 + √2)) * π ^ 2 := by ring
    _ = 2 * √2 * π ^ 2 := by
          rw [mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2), sqrt_two_sub_mul_sqrt_two_add]

/-- **Legendre duplication at `1 / 8`**:
`Γ(1 / 8) * Γ(5 / 8) = √π * 2 ^ (3 / 4) * Γ(1 / 4)`. -/
theorem Gamma_one_eighth_mul_Gamma_five_eighths :
    Gamma (1 / 8) * Gamma (5 / 8) = √π * (2 : ℝ) ^ (3 / 4 : ℝ) * Gamma (1 / 4) := by
  have h := Gamma_mul_Gamma_add_half (1 / 8 : ℝ)
  rw [show (1 / 8 : ℝ) + 1 / 2 = 5 / 8 by ring, show 2 * (1 / 8 : ℝ) = 1 / 4 by ring,
    show (1 : ℝ) - 1 / 4 = 3 / 4 by ring] at h
  linarith

/-- **Legendre duplication at `3 / 8`**:
`Γ(3 / 8) * Γ(7 / 8) = √π * 2 ^ (1 / 4) * Γ(3 / 4)`. -/
theorem Gamma_three_eighths_mul_Gamma_seven_eighths :
    Gamma (3 / 8) * Gamma (7 / 8) = √π * (2 : ℝ) ^ (1 / 4 : ℝ) * Gamma (3 / 4) := by
  have h := Gamma_mul_Gamma_add_half (3 / 8 : ℝ)
  rw [show (3 / 8 : ℝ) + 1 / 2 = 7 / 8 by ring, show (1 : ℝ) - 2 * (3 / 8 : ℝ) = 1 / 4 by ring,
    show 2 * (3 / 8 : ℝ) = 3 / 4 by ring] at h
  linarith

private lemma sin_pi_div_twelve : sin (π / 12) = (√6 - √2) / 4 := by
  have h32 : √3 * √2 = √6 := by rw [← sqrt_mul (by norm_num : (0 : ℝ) ≤ 3) 2]; norm_num
  rw [show π / 12 = π / 3 - π / 4 by ring, sin_sub, sin_pi_div_three, cos_pi_div_four,
    cos_pi_div_three, sin_pi_div_four]
  linear_combination (1 / 4 : ℝ) * h32

private lemma sin_five_pi_div_twelve : sin (5 * π / 12) = (√6 + √2) / 4 := by
  have h32 : √3 * √2 = √6 := by
    rw [← sqrt_mul (by norm_num : (0 : ℝ) ≤ 3) 2]; norm_num
  rw [show 5 * π / 12 = π / 6 + π / 4 by ring, sin_add, sin_pi_div_six, cos_pi_div_four,
    cos_pi_div_six, sin_pi_div_four]
  linear_combination (1 / 4 : ℝ) * h32

private lemma sqrt_six_sub_sqrt_two_mul_add : (√6 - √2) * (√6 + √2) = 4 := by
  have h6 : √6 * √6 = 6 := mul_self_sqrt (by norm_num)
  have h2 : √2 * √2 = 2 := mul_self_sqrt (by norm_num)
  linear_combination h6 - h2

/-- **Euler reflection at `1 / 12`**: `Γ(1 / 12) * Γ(11 / 12) = (√6 + √2) * π`. -/
theorem Gamma_one_twelfth_mul_Gamma_eleven_twelfths :
    Gamma (1 / 12) * Gamma (11 / 12) = (√6 + √2) * π := by
  have h := Gamma_mul_Gamma_one_sub (1 / 12 : ℝ)
  rw [show (1 : ℝ) - 1 / 12 = 11 / 12 by ring, show π * (1 / 12 : ℝ) = π / 12 by ring,
    sin_pi_div_twelve] at h
  have hne : √6 - √2 ≠ 0 := sub_ne_zero.mpr (sqrt_lt_sqrt (by norm_num) (by norm_num)).ne'
  rw [h, div_eq_iff (div_ne_zero hne (by norm_num))]
  linear_combination -(π / 4) * sqrt_six_sub_sqrt_two_mul_add

/-- **Euler reflection at `5 / 12`**: `Γ(5 / 12) * Γ(7 / 12) = (√6 - √2) * π`. -/
theorem Gamma_five_twelfths_mul_Gamma_seven_twelfths :
    Gamma (5 / 12) * Gamma (7 / 12) = (√6 - √2) * π := by
  have h := Gamma_mul_Gamma_one_sub (5 / 12 : ℝ)
  rw [show (1 : ℝ) - 5 / 12 = 7 / 12 by ring, show π * (5 / 12 : ℝ) = 5 * π / 12 by ring,
    sin_five_pi_div_twelve] at h
  have hne : √6 + √2 ≠ 0 := by positivity
  rw [h, div_eq_iff (div_ne_zero hne (by norm_num))]
  linear_combination -(π / 4) * sqrt_six_sub_sqrt_two_mul_add

/-- **Product of `Γ` over primitive twelfth-integers**:
`Γ(1 / 12) * Γ(5 / 12) * Γ(7 / 12) * Γ(11 / 12) = 4 * π ^ 2`. -/
theorem Gamma_twelfths_prod :
    Gamma (1 / 12) * Gamma (5 / 12) * Gamma (7 / 12) * Gamma (11 / 12) = 4 * π ^ 2 := by
  calc
    Gamma (1 / 12) * Gamma (5 / 12) * Gamma (7 / 12) * Gamma (11 / 12)
      = (Gamma (1 / 12) * Gamma (11 / 12)) * (Gamma (5 / 12) * Gamma (7 / 12)) := by ring
    _ = ((√6 + √2) * π) * ((√6 - √2) * π) := by
          rw [Gamma_one_twelfth_mul_Gamma_eleven_twelfths,
            Gamma_five_twelfths_mul_Gamma_seven_twelfths]
    _ = ((√6 - √2) * (√6 + √2)) * π ^ 2 := by ring
    _ = 4 * π ^ 2 := by rw [sqrt_six_sub_sqrt_two_mul_add]

/-- **Legendre duplication at `1 / 12`**:
`Γ(1 / 12) * Γ(7 / 12) = √π * 2 ^ (5 / 6) * Γ(1 / 6)`. -/
theorem Gamma_one_twelfth_mul_Gamma_seven_twelfths :
    Gamma (1 / 12) * Gamma (7 / 12) = √π * (2 : ℝ) ^ (5 / 6 : ℝ) * Gamma (1 / 6) := by
  have h := Gamma_mul_Gamma_add_half (1 / 12 : ℝ)
  rw [show (1 / 12 : ℝ) + 1 / 2 = 7 / 12 by ring, show 2 * (1 / 12 : ℝ) = 1 / 6 by ring,
    show (1 : ℝ) - 1 / 6 = 5 / 6 by ring] at h
  linarith

/-- **Legendre duplication at `5 / 12`**:
`Γ(5 / 12) * Γ(11 / 12) = √π * 2 ^ (1 / 6) * Γ(5 / 6)`. -/
theorem Gamma_five_twelfths_mul_Gamma_eleven_twelfths :
    Gamma (5 / 12) * Gamma (11 / 12) = √π * (2 : ℝ) ^ (1 / 6 : ℝ) * Gamma (5 / 6) := by
  have h := Gamma_mul_Gamma_add_half (5 / 12 : ℝ)
  rw [show (5 / 12 : ℝ) + 1 / 2 = 11 / 12 by ring, show (1 : ℝ) - 2 * (5 / 12 : ℝ) = 1 / 6 by ring,
    show 2 * (5 / 12 : ℝ) = 5 / 6 by ring] at h
  linarith

/-- **Gauss triplication at `1 / 12`**:
`Γ(1 / 12) * Γ(5 / 12) * Γ(3 / 4) = 2 * π * 3 ^ (1 / 4) * Γ(1 / 4)`. -/
theorem Gamma_one_twelfth_mul_Gamma_five_twelfths_mul_Gamma_three_fourths :
    Gamma (1 / 12) * Gamma (5 / 12) * Gamma (3 / 4) =
      2 * π * (3 : ℝ) ^ (1 / 4 : ℝ) * Gamma (1 / 4) := by
  have h := Gamma_mul_Gamma_add_third (1 / 12 : ℝ)
  rw [show (1 / 12 : ℝ) + 1 / 3 = 5 / 12 by ring, show (1 / 12 : ℝ) + 2 / 3 = 3 / 4 by ring,
    show (1 / 2 : ℝ) - 3 * (1 / 12 : ℝ) = 1 / 4 by ring, show 3 * (1 / 12 : ℝ) = 1 / 4 by ring] at h
  exact h

/-- **Algebraic reduction of `Γ(1 / 12) * Γ(5 / 12)` to `Γ(1 / 4)²`**:
`Γ(1 / 12) * Γ(5 / 12) = √2 * 3 ^ (1 / 4) * Γ(1 / 4) ^ 2`. -/
theorem Gamma_one_twelfth_mul_Gamma_five_twelfths :
    Gamma (1 / 12) * Gamma (5 / 12) = √2 * (3 : ℝ) ^ (1 / 4 : ℝ) * Gamma (1 / 4) ^ 2 := by
  have htrip := Gamma_one_twelfth_mul_Gamma_five_twelfths_mul_Gamma_three_fourths
  have href := Gamma_one_fourth_mul_Gamma_three_fourths
  have hpi : π ≠ 0 := pi_ne_zero
  have hsq2 : √2 ≠ 0 := (sqrt_pos.mpr (by norm_num)).ne'
  have hsq : √2 * √2 = 2 := mul_self_sqrt (by norm_num)
  have hmul : (Gamma (1 / 12) * Gamma (5 / 12)) * (Gamma (1 / 4) * Gamma (3 / 4)) =
      2 * π * (3 : ℝ) ^ (1 / 4 : ℝ) * Gamma (1 / 4) ^ 2 := by
    calc
      (Gamma (1 / 12) * Gamma (5 / 12)) * (Gamma (1 / 4) * Gamma (3 / 4))
        = (Gamma (1 / 12) * Gamma (5 / 12) * Gamma (3 / 4)) * Gamma (1 / 4) := by ring
      _ = 2 * π * (3 : ℝ) ^ (1 / 4 : ℝ) * Gamma (1 / 4) ^ 2 := by rw [htrip]; ring
  rw [href] at hmul
  have hdiv : (Gamma (1 / 12) * Gamma (5 / 12)) * (√2 * π) =
      (√2 * (3 : ℝ) ^ (1 / 4 : ℝ) * Gamma (1 / 4) ^ 2) * (√2 * π) := by
    linear_combination hmul - (3 : ℝ) ^ (1 / 4 : ℝ) * Gamma (1 / 4) ^ 2 * π * hsq
  exact mul_right_cancel₀ (mul_ne_zero hsq2 hpi) hdiv

/-- **Gauss triplication at `1 / 4`**:
`Γ(1 / 4) * Γ(7 / 12) * Γ(11 / 12) = 2 * π * 3 ^ (-1 / 4) * Γ(3 / 4)`. -/
theorem Gamma_one_fourth_mul_Gamma_seven_twelfths_mul_Gamma_eleven_twelfths :
    Gamma (1 / 4) * Gamma (7 / 12) * Gamma (11 / 12) =
      2 * π * (3 : ℝ) ^ (-1 / 4 : ℝ) * Gamma (3 / 4) := by
  have h := Gamma_mul_Gamma_add_third (1 / 4 : ℝ)
  rw [show (1 / 4 : ℝ) + 1 / 3 = 7 / 12 by ring, show (1 / 4 : ℝ) + 2 / 3 = 11 / 12 by ring,
    show (1 / 2 : ℝ) - 3 * (1 / 4 : ℝ) = -1 / 4 by ring, show 3 * (1 / 4 : ℝ) = 3 / 4 by ring] at h
  exact h

/-- **Algebraic reduction of `Γ(7 / 12) * Γ(11 / 12)` to `Γ(3 / 4)²`**:
`Γ(7 / 12) * Γ(11 / 12) = √2 * 3 ^ (-1 / 4) * Γ(3 / 4) ^ 2`. -/
theorem Gamma_seven_twelfths_mul_Gamma_eleven_twelfths :
    Gamma (7 / 12) * Gamma (11 / 12) = √2 * (3 : ℝ) ^ (-1 / 4 : ℝ) * Gamma (3 / 4) ^ 2 := by
  have htrip := Gamma_one_fourth_mul_Gamma_seven_twelfths_mul_Gamma_eleven_twelfths
  have href := Gamma_one_fourth_mul_Gamma_three_fourths
  have hpi : π ≠ 0 := pi_ne_zero
  have hsq2 : √2 ≠ 0 := (sqrt_pos.mpr (by norm_num)).ne'
  have hsq : √2 * √2 = 2 := mul_self_sqrt (by norm_num)
  have hmul : (Gamma (7 / 12) * Gamma (11 / 12)) * (Gamma (1 / 4) * Gamma (3 / 4)) =
      2 * π * (3 : ℝ) ^ (-1 / 4 : ℝ) * Gamma (3 / 4) ^ 2 := by
    calc
      (Gamma (7 / 12) * Gamma (11 / 12)) * (Gamma (1 / 4) * Gamma (3 / 4))
        = (Gamma (1 / 4) * Gamma (7 / 12) * Gamma (11 / 12)) * Gamma (3 / 4) := by ring
      _ = 2 * π * (3 : ℝ) ^ (-1 / 4 : ℝ) * Gamma (3 / 4) ^ 2 := by rw [htrip]; ring
  rw [href] at hmul
  have hdiv : (Gamma (7 / 12) * Gamma (11 / 12)) * (√2 * π) =
      (√2 * (3 : ℝ) ^ (-1 / 4 : ℝ) * Gamma (3 / 4) ^ 2) * (√2 * π) := by
    linear_combination hmul - (3 : ℝ) ^ (-1 / 4 : ℝ) * Gamma (3 / 4) ^ 2 * π * hsq
  exact mul_right_cancel₀ (mul_ne_zero hsq2 hpi) hdiv

/-- **Gauss triplication at `1 / 9`**:
`Γ(1 / 9) * Γ(4 / 9) * Γ(7 / 9) = 2 * π * 3 ^ (1 / 6) * Γ(1 / 3)`. -/
theorem Gamma_one_ninth_mul_Gamma_four_ninths_mul_Gamma_seven_ninths :
    Gamma (1 / 9) * Gamma (4 / 9) * Gamma (7 / 9) =
      2 * π * (3 : ℝ) ^ (1 / 6 : ℝ) * Gamma (1 / 3) := by
  have h := Gamma_mul_Gamma_add_third (1 / 9 : ℝ)
  rw [show (1 / 9 : ℝ) + 1 / 3 = 4 / 9 by ring, show (1 / 9 : ℝ) + 2 / 3 = 7 / 9 by ring,
    show (1 / 2 : ℝ) - 3 * (1 / 9 : ℝ) = 1 / 6 by ring, show 3 * (1 / 9 : ℝ) = 1 / 3 by ring] at h
  exact h

/-- **Gauss triplication at `2 / 9`**:
`Γ(2 / 9) * Γ(5 / 9) * Γ(8 / 9) = 2 * π * 3 ^ (-1 / 6) * Γ(2 / 3)`. -/
theorem Gamma_two_ninths_mul_Gamma_five_ninths_mul_Gamma_eight_ninths :
    Gamma (2 / 9) * Gamma (5 / 9) * Gamma (8 / 9) =
      2 * π * (3 : ℝ) ^ (-1 / 6 : ℝ) * Gamma (2 / 3) := by
  have h := Gamma_mul_Gamma_add_third (2 / 9 : ℝ)
  rw [show (2 / 9 : ℝ) + 1 / 3 = 5 / 9 by ring, show (2 / 9 : ℝ) + 2 / 3 = 8 / 9 by ring,
    show (1 / 2 : ℝ) - 3 * (2 / 9 : ℝ) = -1 / 6 by ring, show 3 * (2 / 9 : ℝ) = 2 / 3 by ring] at h
  exact h

end PaperLib.Real

/-! ### 3. Digamma Functional Equations and Gauss Rational Digamma Values -/

namespace PaperLib.Complex

open _root_.Complex

/-- **Gauss's digamma triplication formula on `ℂ`**: for `3 * s ∉ {0, -1, -2, …}`,
`ψ(3 * s) = (1 / 3) * (ψ(s) + ψ(s + 1 / 3) + ψ(s + 2 / 3)) + log 3`. -/
theorem digamma_three_mul {s : ℂ} (hs : ∀ m : ℕ, 3 * s ≠ -(m : ℂ)) :
    digamma (3 * s) = (1 / 3) * (digamma s + digamma (s + 1 / 3) + digamma (s + 2 / 3)) +
      log 3 := by
  have hs₀ (m : ℕ) : s ≠ -(m : ℂ) := fun h ↦
    hs (3 * m) (by push_cast; linear_combination 3 * h)
  have hs₁ (m : ℕ) : s + 1 / 3 ≠ -(m : ℂ) := fun h ↦
    hs (3 * m + 1) (by push_cast; linear_combination 3 * h)
  have hs₂ (m : ℕ) : s + 2 / 3 ≠ -(m : ℂ) := fun h ↦
    hs (3 * m + 2) (by push_cast; linear_combination 3 * h)
  have hpow : (3 : ℂ) ^ (1 / 2 - 3 * s) ≠ 0 := by simp [cpow_eq_zero_iff]
  have hd3 := hasDerivAt_id' s |>.const_mul 3 |>.const_sub (1 / 2) |>.const_cpow <|
    .inl (by norm_num : (3 : ℂ) ≠ 0)
  have hpi : 2 * (π : ℂ) ≠ 0 :=
    mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr _root_.Real.pi_ne_zero)
  suffices key :
      digamma s + digamma (s + 1 / 3) + digamma (s + 2 / 3) =
        3 * digamma (3 * s) - 3 * log 3 by
    linear_combination (-1 / 3 : ℂ) * key
  calc
    digamma s + digamma (s + 1 / 3) + digamma (s + 2 / 3)
      = logDeriv (fun z ↦ Gamma z * Gamma (z + 1 / 3) * Gamma (z + 2 / 3)) s := by
          rw [logDeriv_fun_mul (f := fun z ↦ Gamma z * Gamma (z + 1 / 3))
              (g := fun z ↦ Gamma (z + 2 / 3)) s
              (mul_ne_zero (Gamma_ne_zero hs₀) (Gamma_ne_zero hs₁))
              (Gamma_ne_zero hs₂) (by fun_prop) (by fun_prop),
            logDeriv_fun_mul (f := Gamma) (g := fun z ↦ Gamma (z + 1 / 3)) s
              (Gamma_ne_zero hs₀) (Gamma_ne_zero hs₁) (by fun_prop) (by fun_prop),
            ((hasDerivAt_id' s).add_const (1 / 3)).logDeriv_Gamma hs₁,
            ((hasDerivAt_id' s).add_const (2 / 3)).logDeriv_Gamma hs₂, ← digamma_def]
          ring
    _ = logDeriv (fun z ↦ 2 * (π : ℂ) * (3 : ℂ) ^ (1 / 2 - 3 * z) * Gamma (3 * z)) s := by
          rw [funext Gamma_mul_Gamma_add_third]
    _ = 3 * digamma (3 * s) - 3 * log 3 := by
          rw [logDeriv_fun_mul (f := fun z ↦ 2 * (π : ℂ) * (3 : ℂ) ^ (1 / 2 - 3 * z))
              (g := fun z ↦ Gamma (3 * z)) s
              (mul_ne_zero hpi hpow) (Gamma_ne_zero hs) (by fun_prop) (by fun_prop),
            logDeriv_const_mul s (2 * (π : ℂ)) hpi,
            ((hasDerivAt_id' s).const_mul 3).logDeriv_Gamma hs]
          have hd_pow : logDeriv (fun z : ℂ ↦ (3 : ℂ) ^ (1 / 2 - 3 * z)) s = -3 * log 3 := by
            rw [logDeriv_apply, hd3.deriv, div_eq_iff hpow]
            ring
          rw [hd_pow]
          ring

end PaperLib.Complex

namespace PaperLib.Real

open _root_.Real

/-- **Real digamma at positive integers**: for every `n : ℕ`,
`ψ(n + 1) = harmonic n - eulerMascheroniConstant`. -/
theorem digamma_nat_add_one (n : ℕ) :
    digamma (n + 1) = harmonic n - eulerMascheroniConstant := by
  apply _root_.Complex.ofReal_injective
  rw [← _root_.Complex.digamma_ofReal]
  push_cast
  exact _root_.Complex.digamma_nat_add_one n

/-- **Euler's reflection formula for `Real.digamma`**: for `s ∉ ℤ`,
`ψ(1 - s) = ψ(s) + π * cot(π * s)`. -/
theorem digamma_one_sub_eq_cot {s : ℝ} (hs : ∀ n : ℤ, s ≠ n) :
    digamma (1 - s) = digamma s + π * cot (π * s) := by
  have hsC (n : ℤ) : (s : ℂ) ≠ n := fun h ↦ hs n (by exact_mod_cast h)
  apply _root_.Complex.ofReal_injective
  rw [← _root_.Complex.digamma_ofReal]
  push_cast
  rw [← _root_.Complex.digamma_ofReal]
  exact _root_.Complex.digamma_one_sub hsC

/-- **Euler's reflection formula for `Real.digamma` in `cos / sin` form**: for `s ∉ ℤ`,
`ψ(1 - s) = ψ(s) + π * cos(π * s) / sin(π * s)`. -/
theorem digamma_one_sub_eq_cos_div_sin {s : ℝ} (hs : ∀ n : ℤ, s ≠ n) :
    digamma (1 - s) = digamma s + π * cos (π * s) / sin (π * s) := by
  rw [digamma_one_sub_eq_cot hs, cot_eq_cos_div_sin, mul_div_assoc]

/-- **Legendre's duplication formula for `Real.digamma`**: for `2 * s ∉ {0, -1, -2, …}`,
`ψ(2 * s) = (1 / 2) * (ψ(s) + ψ(s + 1 / 2)) + log 2`. -/
theorem digamma_two_mul_eq_half {s : ℝ} (hs : ∀ m : ℕ, 2 * s ≠ -(m : ℝ)) :
    digamma (2 * s) = (1 / 2) * (digamma s + digamma (s + 1 / 2)) + log 2 := by
  have hsC (m : ℕ) : 2 * (s : ℂ) ≠ -(m : ℂ) := fun h ↦ hs m (by exact_mod_cast h)
  apply _root_.Complex.ofReal_injective
  push_cast
  have h := _root_.Complex.digamma_two_mul hsC
  rw [show 2 * (s : ℂ) = ((2 * s : ℝ) : ℂ) by push_cast; ring,
    show (s : ℂ) + 1 / 2 = ((s + 1 / 2 : ℝ) : ℂ) by push_cast; ring,
    _root_.Complex.digamma_ofReal, _root_.Complex.digamma_ofReal, _root_.Complex.digamma_ofReal,
    show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_cast,
    ← _root_.Complex.ofReal_log (by norm_num : (0 : ℝ) ≤ 2)] at h
  simpa using h

/-- **Gauss's triplication formula for `Real.digamma`**: for `3 * s ∉ {0, -1, -2, …}`,
`ψ(3 * s) = (1 / 3) * (ψ(s) + ψ(s + 1 / 3) + ψ(s + 2 / 3)) + log 3`. -/
theorem digamma_three_mul {s : ℝ} (hs : ∀ m : ℕ, 3 * s ≠ -(m : ℝ)) :
    digamma (3 * s) =
      (1 / 3) * (digamma s + digamma (s + 1 / 3) + digamma (s + 2 / 3)) + log 3 := by
  have hsC (m : ℕ) : 3 * (s : ℂ) ≠ -(m : ℂ) := fun h ↦ hs m (by exact_mod_cast h)
  apply _root_.Complex.ofReal_injective
  push_cast
  have h := PaperLib.Complex.digamma_three_mul hsC
  rw [show 3 * (s : ℂ) = ((3 * s : ℝ) : ℂ) by push_cast; ring,
    show (s : ℂ) + 1 / 3 = ((s + 1 / 3 : ℝ) : ℂ) by push_cast; ring,
    show (s : ℂ) + 2 / 3 = ((s + 2 / 3 : ℝ) : ℂ) by push_cast; ring,
    _root_.Complex.digamma_ofReal, _root_.Complex.digamma_ofReal, _root_.Complex.digamma_ofReal,
    _root_.Complex.digamma_ofReal, show (3 : ℂ) = ((3 : ℝ) : ℂ) by norm_cast,
    ← _root_.Complex.ofReal_log (by norm_num : (0 : ℝ) ≤ 3)] at h
  simpa using h

private lemma rat_not_int {a : ℝ} (h0 : 0 < a) (h1 : a < 1) (n : ℤ) : a ≠ n := by
  intro h
  rcases le_or_gt n 0 with hn | hn
  · have : (n : ℝ) ≤ 0 := by exact_mod_cast hn
    linarith
  · have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith

private lemma pos_ne_neg_nat {a : ℝ} (ha : 0 < a) (m : ℕ) : a ≠ -(m : ℝ) := by
  linarith [Nat.cast_nonneg (α := ℝ) m]

/-- **Gauss rational digamma evaluation at `1 / 3`**:
`ψ(1 / 3) = -eulerMascheroniConstant - π / (2 * √3) - (3 / 2) * log 3`. -/
theorem digamma_one_third :
    digamma (1 / 3) = -eulerMascheroniConstant - π / (2 * √3) - (3 / 2) * log 3 := by
  have htrip := digamma_three_mul (s := 1 / 3) (pos_ne_neg_nat (by norm_num))
  rw [show 3 * (1 / 3 : ℝ) = 1 by ring, show (1 / 3 : ℝ) + 1 / 3 = 2 / 3 by ring,
    show (1 / 3 : ℝ) + 2 / 3 = 1 by ring, digamma_one] at htrip
  have href := digamma_one_sub_eq_cos_div_sin (s := 1 / 3) (rat_not_int (by norm_num) (by norm_num))
  rw [show (1 : ℝ) - 1 / 3 = 2 / 3 by ring, show π * (1 / 3 : ℝ) = π / 3 by ring,
    cos_pi_div_three, sin_pi_div_three,
    show π * (1 / 2 : ℝ) / (√3 / 2) = π / √3 by ring] at href
  have hsq3 : √3 ≠ 0 := (sqrt_pos.mpr (by norm_num)).ne'
  have hhalf : π / √3 = 2 * (π / (2 * √3)) := by field_simp [hsq3]
  rw [hhalf] at href
  linarith

/-- **Gauss rational digamma evaluation at `2 / 3`**:
`ψ(2 / 3) = -eulerMascheroniConstant + π / (2 * √3) - (3 / 2) * log 3`. -/
theorem digamma_two_thirds :
    digamma (2 / 3) = -eulerMascheroniConstant + π / (2 * √3) - (3 / 2) * log 3 := by
  have href := digamma_one_sub_eq_cos_div_sin (s := 1 / 3) (rat_not_int (by norm_num) (by norm_num))
  rw [show (1 : ℝ) - 1 / 3 = 2 / 3 by ring, show π * (1 / 3 : ℝ) = π / 3 by ring,
    cos_pi_div_three, sin_pi_div_three,
    show π * (1 / 2 : ℝ) / (√3 / 2) = π / √3 by ring, digamma_one_third] at href
  have hsq3 : √3 ≠ 0 := (sqrt_pos.mpr (by norm_num)).ne'
  have hhalf : π / √3 = 2 * (π / (2 * √3)) := by field_simp [hsq3]
  rw [hhalf] at href
  linarith

/-- **Gauss rational digamma evaluation at `1 / 4`**:
`ψ(1 / 4) = -eulerMascheroniConstant - π / 2 - 3 * log 2`. -/
theorem digamma_one_fourth :
    digamma (1 / 4) = -eulerMascheroniConstant - π / 2 - 3 * log 2 := by
  have hdup := digamma_two_mul_eq_half (s := 1 / 4) (pos_ne_neg_nat (by norm_num))
  rw [show 2 * (1 / 4 : ℝ) = 1 / 2 by ring, show (1 / 4 : ℝ) + 1 / 2 = 3 / 4 by ring,
    digamma_one_half] at hdup
  have href := digamma_one_sub_eq_cos_div_sin (s := 1 / 4) (rat_not_int (by norm_num) (by norm_num))
  rw [show (1 : ℝ) - 1 / 4 = 3 / 4 by ring, show π * (1 / 4 : ℝ) = π / 4 by ring,
    cos_pi_div_four, sin_pi_div_four] at href
  have hsq2 : √2 / 2 ≠ 0 := by positivity
  rw [mul_div_cancel_right₀ π hsq2] at href
  linarith

/-- **Gauss rational digamma evaluation at `3 / 4`**:
`ψ(3 / 4) = -eulerMascheroniConstant + π / 2 - 3 * log 2`. -/
theorem digamma_three_fourths :
    digamma (3 / 4) = -eulerMascheroniConstant + π / 2 - 3 * log 2 := by
  have href := digamma_one_sub_eq_cos_div_sin (s := 1 / 4) (rat_not_int (by norm_num) (by norm_num))
  rw [show (1 : ℝ) - 1 / 4 = 3 / 4 by ring, show π * (1 / 4 : ℝ) = π / 4 by ring,
    cos_pi_div_four, sin_pi_div_four, digamma_one_fourth] at href
  have hsq2 : √2 / 2 ≠ 0 := by positivity
  rw [mul_div_cancel_right₀ π hsq2] at href
  linarith

/-- **Gauss rational digamma evaluation at `1 / 6`**:
`ψ(1 / 6) = -eulerMascheroniConstant - √3 * π / 2 - 2 * log 2 - (3 / 2) * log 3`. -/
theorem digamma_one_sixth :
    digamma (1 / 6) =
      -eulerMascheroniConstant - √3 * π / 2 - 2 * log 2 - (3 / 2) * log 3 := by
  have hdup := digamma_two_mul_eq_half (s := 1 / 6) (pos_ne_neg_nat (by norm_num))
  rw [show 2 * (1 / 6 : ℝ) = 1 / 3 by ring, show (1 / 6 : ℝ) + 1 / 2 = 2 / 3 by ring,
    digamma_one_third, digamma_two_thirds] at hdup
  have hsq3 : √3 ≠ 0 := (sqrt_pos.mpr (by norm_num)).ne'
  have hpi3 : 3 * (π / (2 * √3)) = √3 * π / 2 := by
    field_simp [hsq3]
    rw [sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  linarith

/-- **Gauss rational digamma evaluation at `5 / 6`**:
`ψ(5 / 6) = -eulerMascheroniConstant + √3 * π / 2 - 2 * log 2 - (3 / 2) * log 3`. -/
theorem digamma_five_sixths :
    digamma (5 / 6) =
      -eulerMascheroniConstant + √3 * π / 2 - 2 * log 2 - (3 / 2) * log 3 := by
  have href := digamma_one_sub_eq_cos_div_sin (s := 1 / 6) (rat_not_int (by norm_num) (by norm_num))
  rw [show (1 : ℝ) - 1 / 6 = 5 / 6 by ring, show π * (1 / 6 : ℝ) = π / 6 by ring,
    cos_pi_div_six, sin_pi_div_six,
    show π * (√3 / 2) / (1 / 2 : ℝ) = √3 * π by ring, digamma_one_sixth] at href
  linarith

/-- **Paired eighth-integer digamma sum**:
`ψ(1 / 8) + ψ(5 / 8) = -2 * eulerMascheroniConstant - π - 8 * log 2`. -/
theorem digamma_one_eighth_add_digamma_five_eighths :
    digamma (1 / 8) + digamma (5 / 8) = -2 * eulerMascheroniConstant - π - 8 * log 2 := by
  have hdup := digamma_two_mul_eq_half (s := 1 / 8) (pos_ne_neg_nat (by norm_num))
  rw [show 2 * (1 / 8 : ℝ) = 1 / 4 by ring, show (1 / 8 : ℝ) + 1 / 2 = 5 / 8 by ring,
    digamma_one_fourth] at hdup
  linarith

/-- **Paired eighth-integer digamma sum**:
`ψ(3 / 8) + ψ(7 / 8) = -2 * eulerMascheroniConstant + π - 8 * log 2`. -/
theorem digamma_three_eighths_add_digamma_seven_eighths :
    digamma (3 / 8) + digamma (7 / 8) = -2 * eulerMascheroniConstant + π - 8 * log 2 := by
  have hdup := digamma_two_mul_eq_half (s := 3 / 8) (pos_ne_neg_nat (by norm_num))
  rw [show 2 * (3 / 8 : ℝ) = 3 / 4 by ring, show (3 / 8 : ℝ) + 1 / 2 = 7 / 8 by ring,
    digamma_three_fourths] at hdup
  linarith

/-- **Paired twelfth-integer digamma sum**:
`ψ(1 / 12) + ψ(5 / 12) = -2 * eulerMascheroniConstant - 2 * π - 6 * log 2 - 3 * log 3`. -/
theorem digamma_one_twelfth_add_digamma_five_twelfths :
    digamma (1 / 12) + digamma (5 / 12) =
      -2 * eulerMascheroniConstant - 2 * π - 6 * log 2 - 3 * log 3 := by
  have htrip := digamma_three_mul (s := 1 / 12) (pos_ne_neg_nat (by norm_num))
  rw [show 3 * (1 / 12 : ℝ) = 1 / 4 by ring, show (1 / 12 : ℝ) + 1 / 3 = 5 / 12 by ring,
    show (1 / 12 : ℝ) + 2 / 3 = 3 / 4 by ring, digamma_one_fourth, digamma_three_fourths] at htrip
  linarith

/-- **Paired twelfth-integer digamma sum**:
`ψ(7 / 12) + ψ(11 / 12) = -2 * eulerMascheroniConstant + 2 * π - 6 * log 2 - 3 * log 3`. -/
theorem digamma_seven_twelfths_add_digamma_eleven_twelfths :
    digamma (7 / 12) + digamma (11 / 12) =
      -2 * eulerMascheroniConstant + 2 * π - 6 * log 2 - 3 * log 3 := by
  have htrip := digamma_three_mul (s := 1 / 4) (pos_ne_neg_nat (by norm_num))
  rw [show 3 * (1 / 4 : ℝ) = 3 / 4 by ring, show (1 / 4 : ℝ) + 1 / 3 = 7 / 12 by ring,
    show (1 / 4 : ℝ) + 2 / 3 = 11 / 12 by ring, digamma_one_fourth, digamma_three_fourths] at htrip
  linarith

end PaperLib.Real

namespace PaperLib.Complex

open _root_.Complex

/-- **Complex Gauss rational digamma evaluation at `1 / 3`**. -/
theorem digamma_one_third :
    digamma (1 / 3) =
      -_root_.Real.eulerMascheroniConstant - π / (2 * (√3 : ℂ)) - (3 / 2) * log 3 := by
  have h := congr_arg ((↑) : ℝ → ℂ) PaperLib.Real.digamma_one_third
  rw [← digamma_ofReal] at h; push_cast at h
  rw [h, ofReal_log (by norm_num : (0 : ℝ) ≤ 3)]; norm_num

/-- **Complex Gauss rational digamma evaluation at `2 / 3`**. -/
theorem digamma_two_thirds :
    digamma (2 / 3) =
      -_root_.Real.eulerMascheroniConstant + π / (2 * (√3 : ℂ)) - (3 / 2) * log 3 := by
  have h := congr_arg ((↑) : ℝ → ℂ) PaperLib.Real.digamma_two_thirds
  rw [← digamma_ofReal] at h; push_cast at h
  rw [h, ofReal_log (by norm_num : (0 : ℝ) ≤ 3)]; norm_num

/-- **Complex Gauss rational digamma evaluation at `1 / 4`**. -/
theorem digamma_one_fourth :
    digamma (1 / 4) = -_root_.Real.eulerMascheroniConstant - π / 2 - 3 * log 2 := by
  have h := congr_arg ((↑) : ℝ → ℂ) PaperLib.Real.digamma_one_fourth
  rw [← digamma_ofReal] at h; push_cast at h
  rw [h, ofReal_log (by norm_num : (0 : ℝ) ≤ 2)]; norm_num

/-- **Complex Gauss rational digamma evaluation at `3 / 4`**. -/
theorem digamma_three_fourths :
    digamma (3 / 4) = -_root_.Real.eulerMascheroniConstant + π / 2 - 3 * log 2 := by
  have h := congr_arg ((↑) : ℝ → ℂ) PaperLib.Real.digamma_three_fourths
  rw [← digamma_ofReal] at h; push_cast at h
  rw [h, ofReal_log (by norm_num : (0 : ℝ) ≤ 2)]; norm_num

/-- **Complex Gauss rational digamma evaluation at `1 / 6`**. -/
theorem digamma_one_sixth :
    digamma (1 / 6) =
      -_root_.Real.eulerMascheroniConstant - (√3 : ℂ) * π / 2 - 2 * log 2 - (3 / 2) * log 3 := by
  have h := congr_arg ((↑) : ℝ → ℂ) PaperLib.Real.digamma_one_sixth
  rw [← digamma_ofReal] at h; push_cast at h
  rw [h, ofReal_log (by norm_num : (0 : ℝ) ≤ 2), ofReal_log (by norm_num : (0 : ℝ) ≤ 3)]; norm_num

/-- **Complex Gauss rational digamma evaluation at `5 / 6`**. -/
theorem digamma_five_sixths :
    digamma (5 / 6) =
      -_root_.Real.eulerMascheroniConstant + (√3 : ℂ) * π / 2 - 2 * log 2 - (3 / 2) * log 3 := by
  have h := congr_arg ((↑) : ℝ → ℂ) PaperLib.Real.digamma_five_sixths
  rw [← digamma_ofReal] at h; push_cast at h
  rw [h, ofReal_log (by norm_num : (0 : ℝ) ≤ 2), ofReal_log (by norm_num : (0 : ℝ) ≤ 3)]; norm_num

end PaperLib.Complex

end
