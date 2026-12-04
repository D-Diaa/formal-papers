module

public import PaperLib.NumberTheory.Frobenian.ModelAlgebra
public import PaperLib.NumberTheory.Frobenian.ModelHolomorphic

import PaperLib.NumberTheory.Frobenian.ModelContour
import PaperLib.NumberTheory.Frobenian.ModelDifference
import PaperLib.NumberTheory.Frobenian.PiltzShortInterval
import PaperLib.NumberTheory.SelbergDelange.DivisorPower
import PaperLib.NumberTheory.SelbergDelange.HankelContour
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.NumberTheory.LSeries.RiemannZeta

/-!
# Selberg–Delange Asymptotic for Brauer–Hecke Model Functions

This module proves the unconditional Selberg–Delange summatory asymptotic under standard Lean
axioms for the Brauer–Hecke complex-power model arithmetic function
`NumberTheory.rayClassModelArith L` attached to any finite list
`L : List NumberTheory.RayClassPowerFactor`:
\[
  \sum_{1 \le n \le x} F_L(n)
  = c_L\, x (\log x)^{w - 1} + O_L\!\left(x (\log x)^{\mathrm{Re}(w) - 2}\right)
  \qquad (x \ge 2),
\]
where `w = NumberTheory.rayClassModelExponent L` and
`c_L = NumberTheory.rayClassModelLeadingConst L`.

The proof combines the holomorphic factorization and Borel–Carathéodory polynomial growth bounds
of `PaperLib.NumberTheory.Frobenian.ModelHolomorphic`, the truncated Cesàro–Perron formula and
Hankel keyhole contour deformation of `PaperLib.NumberTheory.Frobenian.ModelContour`, the
Hankel singularity expansion of `PaperLib.NumberTheory.SelbergDelange.HankelContour`, the
polynomial Piltz short-interval majorant of
`PaperLib.NumberTheory.Frobenian.PiltzShortInterval`, and the forward-difference operator
machinery of `PaperLib.NumberTheory.Frobenian.ModelDifference`.

## Main declarations

- `NumberTheory.exists_norm_sum_Icc_rayClassModelArith_sub_le`
-/

public noncomputable section

open Complex Filter MeasureTheory Set Topology
open scoped BigOperators

namespace NumberTheory

/-! ### Auxiliary Real Growth, Zeta, and Combinatorial Lemmas -/

private lemma exists_rpow_log_mul_rpow_neg_le {α : ℝ} (hα : 0 < α) (A B : ℝ) :
    ∃ C > (0 : ℝ), ∀ x : ℝ, Real.exp 2 ≤ x →
      x ^ (-α) * (Real.log x) ^ A ≤ C * (Real.log x) ^ B := by
  let D : ℝ := max 1 (A - B)
  have hD1 : 1 ≤ D := le_max_left 1 (A - B)
  have hD_pos : 0 < D := zero_lt_one.trans_le hD1
  let ε : ℝ := α / D
  have hε : 0 < ε := div_pos hα hD_pos
  let C : ℝ := 1 / ε ^ D
  have hC : 0 < C := one_div_pos.mpr (Real.rpow_pos_of_pos hε D)
  refine ⟨C, hC, fun x hx ↦ ?_⟩
  have hx_pos : 0 < x := (Real.exp_pos 2).trans_le hx
  have hlogx_ge2 : 2 ≤ Real.log x := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 2) hx
  have hlogx_ge1 : 1 ≤ Real.log x := by linarith
  have hlogx_nonneg : 0 ≤ Real.log x := by linarith
  have hlog_pow : (Real.log x) ^ A ≤ (Real.log x) ^ D * (Real.log x) ^ B := by
    rw [← Real.rpow_add (by linarith : 0 < Real.log x)]
    exact Real.rpow_le_rpow_of_exponent_le hlogx_ge1 (by linarith [le_max_right 1 (A - B)])
  have hlog_le : Real.log x ≤ x ^ ε / ε := Real.log_le_rpow_div hx_pos.le hε
  have hlogD_le : (Real.log x) ^ D ≤ x ^ α / ε ^ D := by
    calc (Real.log x) ^ D
      _ ≤ (x ^ ε / ε) ^ D := Real.rpow_le_rpow hlogx_nonneg hlog_le hD_pos.le
      _ = (x ^ ε) ^ D / ε ^ D := Real.div_rpow (Real.rpow_nonneg hx_pos.le ε) hε.le D
      _ = x ^ (ε * D) / ε ^ D := by rw [← Real.rpow_mul hx_pos.le]
      _ = x ^ α / ε ^ D := by
          congr 2; dsimp only [ε]; exact div_mul_cancel₀ α hD_pos.ne'
  have hx_mul : x ^ (-α) * (Real.log x) ^ D ≤ C := by
    calc x ^ (-α) * (Real.log x) ^ D
      _ ≤ x ^ (-α) * (x ^ α / ε ^ D) :=
          mul_le_mul_of_nonneg_left hlogD_le (Real.rpow_nonneg hx_pos.le (-α))
      _ = (x ^ (-α) * x ^ α) / ε ^ D := by ring
      _ = (x ^ (-α + α)) / ε ^ D := by rw [← Real.rpow_add hx_pos]
      _ = C := by simp [C]
  calc x ^ (-α) * (Real.log x) ^ A
    _ ≤ x ^ (-α) * ((Real.log x) ^ D * (Real.log x) ^ B) :=
        mul_le_mul_of_nonneg_left hlog_pow (Real.rpow_nonneg hx_pos.le (-α))
    _ = (x ^ (-α) * (Real.log x) ^ D) * (Real.log x) ^ B := by ring
    _ ≤ C * (Real.log x) ^ B :=
        mul_le_mul_of_nonneg_right hx_mul (Real.rpow_nonneg hlogx_nonneg B)

private lemma exists_rpow_log_mul_exp_neg_sqrt_le {κ : ℝ} (hκ : 0 < κ) (A B : ℝ) :
    ∃ C > (0 : ℝ), ∀ x : ℝ, Real.exp 2 ≤ x →
      (Real.log x) ^ A * Real.exp (-κ * Real.sqrt (Real.log x)) ≤ C * (Real.log x) ^ B := by
  let D : ℝ := max 1 (A - B)
  have hD1 : 1 ≤ D := le_max_left 1 (A - B)
  let m : ℕ := Nat.ceil (2 * D)
  have hm_ge : 2 * D ≤ (m : ℝ) := Nat.le_ceil (2 * D)
  let C : ℝ := (m.factorial : ℝ) / κ ^ m
  have hC : 0 < C := div_pos (Nat.cast_pos.mpr m.factorial_pos) (pow_pos hκ m)
  refine ⟨C, hC, fun x hx ↦ ?_⟩
  have hlogx_ge2 : 2 ≤ Real.log x := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 2) hx
  have hlogx_ge1 : 1 ≤ Real.log x := by linarith
  have hlogx_pos : 0 < Real.log x := by linarith
  have hlog_pow : (Real.log x) ^ A ≤ (Real.log x) ^ D * (Real.log x) ^ B := by
    rw [← Real.rpow_add hlogx_pos]
    exact Real.rpow_le_rpow_of_exponent_le hlogx_ge1 (by linarith [le_max_right 1 (A - B)])
  have hsqrt_ge1 : 1 ≤ Real.sqrt (Real.log x) := Real.one_le_sqrt.mpr hlogx_ge1
  have hD_le_pow : (Real.log x) ^ D ≤ (Real.sqrt (Real.log x)) ^ m := by
    calc (Real.log x) ^ D
      _ = ((Real.log x) ^ ((1 / 2 : ℝ))) ^ (2 * D) := by
          rw [← Real.rpow_mul hlogx_pos.le]; congr 1; ring
      _ = (Real.sqrt (Real.log x)) ^ (2 * D) := by rw [Real.sqrt_eq_rpow]
      _ ≤ (Real.sqrt (Real.log x)) ^ (m : ℝ) := Real.rpow_le_rpow_of_exponent_le hsqrt_ge1 hm_ge
      _ = (Real.sqrt (Real.log x)) ^ m := Real.rpow_natCast _ m
  let u : ℝ := κ * Real.sqrt (Real.log x)
  have hu_nn : 0 ≤ u := mul_nonneg hκ.le (Real.sqrt_nonneg _)
  have hexp_bd : (Real.sqrt (Real.log x)) ^ m * Real.exp (-κ * Real.sqrt (Real.log x)) ≤ C := by
    have hpow := Real.pow_div_factorial_le_exp u hu_nn m
    have hpow_mul : u ^ m ≤ Real.exp u * (m.factorial : ℝ) :=
      (div_le_iff₀ (Nat.cast_pos.mpr m.factorial_pos)).mp hpow
    have hexp_pos : 0 < Real.exp u := Real.exp_pos u
    have hκm_pos : 0 < κ ^ m := pow_pos hκ m
    have hu_pow : u ^ m = κ ^ m * (Real.sqrt (Real.log x)) ^ m := mul_pow _ _ m
    rw [show -κ * Real.sqrt (Real.log x) = -u by ring, Real.exp_neg, ← div_eq_mul_inv,
      div_le_iff₀ hexp_pos]
    dsimp only [C]
    rw [div_mul_eq_mul_div, le_div_iff₀ hκm_pos]
    calc (Real.sqrt (Real.log x)) ^ m * κ ^ m
      _ = u ^ m := by rw [hu_pow]; ring
      _ ≤ Real.exp u * (m.factorial : ℝ) := hpow_mul
      _ = (m.factorial : ℝ) * Real.exp u := mul_comm _ _
  calc (Real.log x) ^ A * Real.exp (-κ * Real.sqrt (Real.log x))
    _ ≤ ((Real.log x) ^ D * (Real.log x) ^ B) * Real.exp (-κ * Real.sqrt (Real.log x)) :=
        mul_le_mul_of_nonneg_right hlog_pow (Real.exp_pos _).le
    _ = ((Real.log x) ^ D * Real.exp (-κ * Real.sqrt (Real.log x))) * (Real.log x) ^ B := by ring
    _ ≤ ((Real.sqrt (Real.log x)) ^ m * Real.exp (-κ * Real.sqrt (Real.log x))) *
          (Real.log x) ^ B :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hD_le_pow (Real.exp_pos _).le)
          (Real.rpow_nonneg hlogx_pos.le B)
    _ ≤ C * (Real.log x) ^ B :=
        mul_le_mul_of_nonneg_right hexp_bd (Real.rpow_nonneg hlogx_pos.le B)

private lemma exists_norm_riemannZeta_le_div_sub_one :
    ∃ C_ζ > (0 : ℝ), ∀ c : ℝ, 1 < c → c ≤ 2 → ‖riemannZeta (c : ℂ)‖ ≤ C_ζ / (c - 1) := by
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    Metric.tendsto_nhdsWithin_nhds.mp riemannZeta_residue_one 1 zero_lt_one
  let δ₀ : ℝ := min (1 / 2 : ℝ) (δ / 2)
  have hδ₀_pos : 0 < δ₀ := lt_min (by norm_num) (by linarith)
  have hcont : ContinuousOn (fun t : ℝ ↦ riemannZeta (t : ℂ)) (Set.Icc (1 + δ₀) 2) := by
    intro t ht
    have ht1 : (t : ℂ) ≠ 1 := by
      intro h
      have hre : t = 1 := by simpa using congrArg Complex.re h
      linarith [ht.1]
    exact ((differentiableAt_riemannZeta ht1).continuousAt.comp
      Complex.continuous_ofReal.continuousAt).continuousWithinAt
  obtain ⟨B, hB⟩ := isCompact_Icc.bddAbove_image hcont.norm
  let C_ζ : ℝ := max 2 (max B 1)
  have hCζ_pos : 0 < C_ζ := by positivity
  refine ⟨C_ζ, hCζ_pos, fun c hc1 hc2 ↦ ?_⟩
  rcases le_or_gt c (1 + δ₀) with hc_le | hc_gt
  · have hne : (c : ℂ) ≠ 1 := by
      intro h
      have hre : c = 1 := by simpa using congrArg Complex.re h
      linarith
    have hdist : dist (c : ℂ) 1 < δ := by
      rw [Complex.dist_eq, show (c : ℂ) - 1 = ((c - 1 : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr hc1.le)]
      have hδ₀_lt : δ₀ < δ := (min_le_right _ _).trans_lt (by linarith)
      linarith
    have hres := hδ hne hdist
    rw [dist_eq_norm] at hres
    have hmul_bd : ‖((c : ℂ) - 1) * riemannZeta (c : ℂ)‖ ≤ 2 := by
      have h1 : ‖((c : ℂ) - 1) * riemannZeta (c : ℂ)‖ ≤
          ‖((c : ℂ) - 1) * riemannZeta (c : ℂ) - 1‖ + ‖(1 : ℂ)‖ := by
        simpa using norm_add_le (((c : ℂ) - 1) * riemannZeta (c : ℂ) - 1) 1
      linarith [show ‖(1 : ℂ)‖ = 1 by simp]
    have hnorm_sub : ‖(c : ℂ) - 1‖ = c - 1 := by
      rw [show (c : ℂ) - 1 = ((c - 1 : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr hc1.le)]
    rw [norm_mul, hnorm_sub] at hmul_bd
    have hdiv : ‖riemannZeta (c : ℂ)‖ ≤ 2 / (c - 1) :=
      (le_div_iff₀ (sub_pos.mpr hc1)).mpr (by linarith)
    exact hdiv.trans (div_le_div_of_nonneg_right (le_max_left _ _) (sub_nonneg.mpr hc1.le))
  · have hmem : c ∈ Set.Icc (1 + δ₀) 2 := ⟨hc_gt.le, hc2⟩
    have hBc : ‖riemannZeta (c : ℂ)‖ ≤ B := hB ⟨c, hmem, rfl⟩
    have hc_sub_pos : 0 < c - 1 := sub_pos.mpr hc1
    have hc_sub_le : c - 1 ≤ 1 := by linarith
    have hCζ_geB : B ≤ C_ζ := (le_max_left _ _).trans (le_max_right _ _)
    calc ‖riemannZeta (c : ℂ)‖
      _ ≤ B := hBc
      _ ≤ C_ζ := hCζ_geB
      _ = C_ζ / 1 := (div_one C_ζ).symm
      _ ≤ C_ζ / (c - 1) :=
          div_le_div_of_nonneg_left hCζ_pos.le hc_sub_pos hc_sub_le

private lemma tsum_norm_LSeries_term_rayClassModelArith_le (L : List RayClassPowerFactor)
    {M_div : ℕ}
    (hdiv : ∀ n : ℕ, ‖rayClassModelArith L n‖ ≤ ArithmeticFunction.divisorPow (M_div : ℝ) n)
    {C_ζ : ℝ}
    (hζ : ∀ c : ℝ, 1 < c → c ≤ 2 → ‖riemannZeta (c : ℂ)‖ ≤ C_ζ / (c - 1))
    {c : ℝ} (hc1 : 1 < c) (hc2 : c ≤ 2) :
    ∑' n : ℕ, ‖LSeries.term (rayClassModelArith L) (c : ℂ) n‖ ≤
      C_ζ ^ M_div * (c - 1)⁻¹ ^ M_div := by
  have hc_re : 1 < (c : ℂ).re := by simpa using hc1
  have hsumL : Summable fun n : ℕ ↦ ‖LSeries.term (rayClassModelArith L) (c : ℂ) n‖ :=
    (LSeriesSummable_rayClassModelArith L hc_re).norm
  have hsumDiv :
      LSeriesSummable (fun n ↦ ArithmeticFunction.divisorPow (M_div : ℂ) n) (c : ℂ) := by
    simpa [Complex.ofReal_natCast] using
      ArithmeticFunction.LSeriesSummable_divisorPow (M_div : ℂ) hc_re
  have hsumRe :
      Summable fun n : ℕ ↦
        (LSeries.term (ArithmeticFunction.divisorPow (M_div : ℂ) ·) (c : ℂ) n).re :=
    Complex.reCLM.summable hsumDiv
  have hterm_le : ∀ n : ℕ,
      ‖LSeries.term (rayClassModelArith L) (c : ℂ) n‖ ≤
        (LSeries.term (ArithmeticFunction.divisorPow (M_div : ℂ) ·) (c : ℂ) n).re := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · have hnorm_lhs :
          ‖LSeries.term (rayClassModelArith L) (c : ℂ) n‖ =
            ‖rayClassModelArith L n‖ / (n : ℝ) ^ c := by
        rw [LSeries.norm_term_eq, ite_eq_right_iff.mpr (fun h ↦ absurd h hn), Complex.ofReal_re]
      have hterm_rhs :
          LSeries.term (ArithmeticFunction.divisorPow (M_div : ℂ) ·) (c : ℂ) n =
            ((ArithmeticFunction.divisorPow (M_div : ℝ) n / (n : ℝ) ^ c : ℝ) : ℂ) := by
        rw [LSeries.term_of_ne_zero hn, ← Complex.ofReal_natCast M_div,
          ← ArithmeticFunction.ofReal_divisorPow (M_div : ℝ) n,
          ← Complex.ofReal_natCast n, ← Complex.ofReal_cpow (Nat.cast_nonneg n),
          Complex.ofReal_div]
      rw [hnorm_lhs, hterm_rhs, Complex.ofReal_re]
      exact div_le_div_of_nonneg_right (hdiv n) (Real.rpow_nonneg (Nat.cast_nonneg n) c)
  have hre_tsum :
      ∑' n : ℕ, (LSeries.term (ArithmeticFunction.divisorPow (M_div : ℂ) ·) (c : ℂ) n).re =
        (LSeries (ArithmeticFunction.divisorPow (M_div : ℂ) ·) (c : ℂ)).re := by
    simpa [LSeries] using (Complex.reCLM.map_tsum hsumDiv).symm
  have hzeta_eq :
      (LSeries (ArithmeticFunction.divisorPow (M_div : ℂ) ·) (c : ℂ)).re =
        (riemannZeta (c : ℂ)).re ^ M_div := by
    have heq := ArithmeticFunction.re_LSeries_divisorPow_ofReal (M_div : ℝ) hc1
    simpa [Complex.ofReal_natCast, Real.rpow_natCast] using heq
  have hpow_le : (riemannZeta (c : ℂ)).re ^ M_div ≤ ‖riemannZeta (c : ℂ)‖ ^ M_div := by
    calc (riemannZeta (c : ℂ)).re ^ M_div
      _ ≤ |(riemannZeta (c : ℂ)).re ^ M_div| := le_abs_self _
      _ = |(riemannZeta (c : ℂ)).re| ^ M_div := abs_pow _ _
      _ ≤ ‖riemannZeta (c : ℂ)‖ ^ M_div :=
          pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) M_div
  have hzeta_bd := hζ c hc1 hc2
  have hpow_bd : ‖riemannZeta (c : ℂ)‖ ^ M_div ≤ (C_ζ / (c - 1)) ^ M_div :=
    pow_le_pow_left₀ (norm_nonneg _) hzeta_bd M_div
  calc ∑' n : ℕ, ‖LSeries.term (rayClassModelArith L) (c : ℂ) n‖
    _ ≤ ∑' n : ℕ,
          (LSeries.term (ArithmeticFunction.divisorPow (M_div : ℂ) ·) (c : ℂ) n).re :=
        hsumL.tsum_le_tsum hterm_le hsumRe
    _ = (riemannZeta (c : ℂ)).re ^ M_div := hre_tsum.trans hzeta_eq
    _ ≤ ‖riemannZeta (c : ℂ)‖ ^ M_div := hpow_le
    _ ≤ (C_ζ / (c - 1)) ^ M_div := hpow_bd
    _ = C_ζ ^ M_div * (c - 1)⁻¹ ^ M_div := by rw [div_eq_mul_inv, mul_pow]

private lemma rpow_le_max_one_two_rpow_mul {a b : ℝ} (ha : 0 < a) (hb : a ≤ b)
    (hb2 : b ≤ 2 * a) (s : ℝ) :
    b ^ s ≤ max 1 ((2 : ℝ) ^ s) * a ^ s := by
  have ha_nn : 0 ≤ a := ha.le
  rcases le_total 0 s with hs | hs
  · have h1 : b ^ s ≤ (2 * a) ^ s := Real.rpow_le_rpow (ha_nn.trans hb) hb2 hs
    rw [Real.mul_rpow two_pos.le ha_nn] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg ha_nn s))
  · have h1 : b ^ s ≤ a ^ s := Real.rpow_le_rpow_of_nonpos ha hb hs
    calc b ^ s
      _ ≤ 1 * a ^ s := by simpa using h1
      _ ≤ max 1 ((2 : ℝ) ^ s) * a ^ s :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg ha_nn s)

private lemma prod_one_add_natCast_range (K : ℕ) :
    ∏ j ∈ Finset.range (K + 1), ((1 : ℂ) + (j : ℂ)) = ((K + 1).factorial : ℂ) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.prod_range_succ, ih, show K + 1 + 1 = (K + 1).succ from rfl,
      Nat.factorial_succ (K + 1)]
    push_cast
    ring

private lemma forwardDiff_finset_sum {ι : Type*} (s : Finset ι) (K : ℕ) (h : ℝ)
    (f : ι → ℝ → ℂ) (x : ℝ) :
    forwardDiff K h (fun y ↦ ∑ i ∈ s, f i y) x = ∑ i ∈ s, forwardDiff K h (f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [forwardDiff_def]
  | @insert i s his ih =>
    simp only [Finset.sum_insert his]
    rw [forwardDiff_add, ih]

private lemma norm_inv_fac_pow_mul_forwardDiff_le (K : ℕ) {h : ℝ} (hh : 0 < h)
    (g : ℝ → ℂ) (x E : ℝ)
    (hg : ∀ j ∈ Finset.range (K + 1), ‖g (x + (j : ℝ) * h)‖ ≤ E) :
    ‖((K.factorial : ℂ) * (h : ℂ) ^ K)⁻¹ * forwardDiff K h g x‖ ≤
      ((2 : ℝ) ^ K / (K.factorial : ℝ)) * (h ^ K)⁻¹ * E := by
  rw [norm_mul, norm_inv, Complex.norm_mul, Complex.norm_natCast, Complex.norm_pow,
    Complex.norm_of_nonneg hh.le, forwardDiff_def]
  have hsum_le :
      ‖∑ j ∈ Finset.range (K + 1),
          (-1 : ℂ) ^ (K - j) * (K.choose j : ℂ) * g (x + (j : ℝ) * h)‖ ≤
        (2 : ℝ) ^ K * E := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ j ∈ Finset.range (K + 1),
          ‖(-1 : ℂ) ^ (K - j) * (K.choose j : ℂ) * g (x + (j : ℝ) * h)‖
      _ ≤ ∑ j ∈ Finset.range (K + 1), (K.choose j : ℝ) * E := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
            Complex.norm_natCast]
          exact mul_le_mul_of_nonneg_left (hg j hj) (Nat.cast_nonneg _)
      _ = (∑ j ∈ Finset.range (K + 1), (K.choose j : ℝ)) * E := by rw [← Finset.sum_mul]
      _ = (2 : ℝ) ^ K * E := by
          have hbin : ∑ j ∈ Finset.range (K + 1), K.choose j = 2 ^ K := Nat.sum_range_choose K
          exact congrArg (· * E) (by exact_mod_cast hbin)
  refine (mul_le_mul_of_nonneg_left hsum_le (by positivity)).trans_eq ?_
  rw [mul_inv]
  ring

private lemma analyticOnNhd_div_prod_add {H₀ : ℂ → ℂ} {ρ₀ : ℝ}
    (hρ₀_le : ρ₀ ≤ 1 / 4)
    (hH₀_ball : AnalyticOnNhd ℂ H₀ (Metric.closedBall 1 ρ₀)) (K : ℕ) :
    AnalyticOnNhd ℂ (fun s ↦ H₀ s / ∏ j ∈ Finset.range (K + 1), (s + (j : ℂ)))
      (Metric.closedBall 1 (ρ₀ / 2)) := by
  intro s hs
  have hs₀ : s ∈ Metric.closedBall (1 : ℂ) ρ₀ :=
    Metric.closedBall_subset_closedBall (half_le_self (by
      have := Metric.mem_closedBall.mp hs
      linarith [dist_nonneg (x := s) (y := (1 : ℂ))])) hs
  have hP_an : ∀ m : ℕ, AnalyticAt ℂ (fun z : ℂ ↦ ∏ j ∈ Finset.range m, (z + (j : ℂ))) s := by
    intro m
    induction m with
    | zero => simpa using analyticAt_const
    | succ m ih =>
      simp_rw [Finset.prod_range_succ]
      exact ih.mul (analyticAt_id.add analyticAt_const)
  have hρ_eighth : ρ₀ / 2 ≤ 1 / 8 := by linarith
  have hs_re : 7 / 8 ≤ s.re := by
    have hd : ‖s - 1‖ ≤ ρ₀ / 2 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hs
    have hre : |s.re - 1| ≤ 1 / 8 := by
      have := (Complex.abs_re_le_norm (s - 1)).trans (hd.trans hρ_eighth)
      simpa [sub_re, one_re] using this
    linarith [(abs_le.mp hre).1]
  have hP_ne : ∏ j ∈ Finset.range (K + 1), (s + (j : ℂ)) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun j _ ↦ ?_
    intro h0
    have hre := congrArg Complex.re h0
    simp only [add_re, natCast_re, zero_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) j]
  exact (hH₀_ball s hs₀).div (hP_an (K + 1)) hP_ne

/-! ### Modular Steps of the Large-`x` Selberg–Delange Estimate -/

private lemma rayClassModelArith_short_interval_error_le (L : List RayClassPowerFactor)
    {M_div : ℕ} (hM_div : 1 ≤ M_div)
    (hdiv : ∀ n : ℕ, ‖rayClassModelArith L n‖ ≤ ArithmeticFunction.divisorPow (M_div : ℝ) n)
    (w : ℂ) {K R : ℕ} (hR_ge2 : 2 ≤ R)
    (hR_exp : (M_div : ℝ) - 1 - (R : ℝ) ≤ w.re - 2) :
    ∃ C_si > (0 : ℝ), ∀ x : ℝ, Real.exp 2 ≤ x → (K : ℝ) ≤ Real.log x →
      let h : ℝ := x / (Real.log x) ^ R
      ‖((K.factorial : ℂ) * (h : ℂ) ^ K)⁻¹ *
            forwardDiff K h (cesaroSum K (rayClassModelArith L)) x -
          ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, rayClassModelArith L n‖ ≤
        C_si * x * (Real.log x) ^ (w.re - 2) := by
  obtain ⟨C_p, hCp_pos, hPiltz⟩ :=
    ArithmeticFunction.exists_sum_Ioc_divisorPow_natCast_le M_div hM_div
  obtain ⟨C_α, hCα_pos, hα_bd⟩ :=
    exists_rpow_log_mul_rpow_neg_le (pow_pos (by norm_num : (0 : ℝ) < 1 / 2) M_div)
      (M_div : ℝ) (w.re - 2)
  let C_si_base : ℝ := C_p * (2 ^ M_div * (K : ℝ) +
    2 ^ (1 - (1 / 2 : ℝ) ^ M_div) * 2 ^ M_div * C_α)
  let C_si : ℝ := ((2 * (K : ℝ)) ^ K / (K.factorial : ℝ)) * C_si_base + 1
  have hCsi_pos : 0 < C_si := by positivity
  refine ⟨C_si, hCsi_pos, fun x hx hlogx_ge_K ↦ ?_⟩
  dsimp only
  have hx_ge2 : 2 ≤ x := (by linarith [Real.add_one_le_exp 2] : 2 ≤ Real.exp 2).trans hx
  have hx_pos : 0 < x := by linarith
  have hlogx_ge2 : 2 ≤ Real.log x := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 2) hx
  have hlogx_ge1 : 1 ≤ Real.log x := by linarith
  have hlogx_pos : 0 < Real.log x := by linarith
  let h : ℝ := x / (Real.log x) ^ R
  have hh_pos : 0 < h := div_pos hx_pos (pow_pos hlogx_pos R)
  have hfd_si := forwardDiff_cesaroSum_sub_sum_le K (rayClassModelArith L) hx_pos.le hh_pos
  let u : ℝ := (K : ℝ) / (Real.log x) ^ R
  let X : ℝ := x + (K : ℝ) * h
  have hu_nn : 0 ≤ u := by positivity
  have hu_le_inv : u ≤ (Real.log x)⁻¹ := by
    have hpow2 : (Real.log x) ^ 2 ≤ (Real.log x) ^ R := pow_le_pow_right₀ hlogx_ge1 hR_ge2
    have hdiv1 : (K : ℝ) / (Real.log x) ^ R ≤ (Real.log x) / (Real.log x) ^ 2 :=
      div_le_div₀ hlogx_pos.le hlogx_ge_K (pow_pos hlogx_pos 2) hpow2
    have hdiv2 : (Real.log x) / (Real.log x) ^ 2 = (Real.log x)⁻¹ := by field_simp [hlogx_pos.ne']
    exact hdiv1.trans_eq hdiv2
  have hu_le_half : u ≤ 1 / 2 := hu_le_inv.trans (inv_le_of_inv_le₀ (by norm_num) (by linarith))
  have hX_eq : X = x * (1 + u) := by dsimp only [X, u, h]; ring
  have hX_ge2 : 2 ≤ X :=
    hx_ge2.trans (by dsimp only [X]; linarith [mul_nonneg (Nat.cast_nonneg K) hh_pos.le])
  have hX_le2x : X ≤ 2 * x := by rw [hX_eq]; nlinarith
  have hX_pos : 0 < X := by linarith
  have hXe_le_x : X * Real.exp (-u) ≤ x := by
    rw [hX_eq, mul_assoc]
    refine mul_le_of_le_one_right hx_pos.le ?_
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos u)]
    linarith [Real.add_one_le_exp u]
  have hsub_Ioc : Finset.Ioc ⌊x⌋₊ ⌊X⌋₊ ⊆ Finset.Ioc ⌊X * Real.exp (-u)⌋₊ ⌊X⌋₊ := by
    intro n hn
    simp only [Finset.mem_Ioc] at hn ⊢
    exact ⟨(Nat.floor_mono hXe_le_x).trans_lt hn.1, hn.2⟩
  have hsum_Ioc :
      ∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + (K : ℝ) * h⌋₊, ‖rayClassModelArith L n‖ ≤
        ∑ n ∈ Finset.Ioc ⌊X * Real.exp (-u)⌋₊ ⌊X⌋₊,
          ArithmeticFunction.divisorPow (M_div : ℝ) n := by
    calc ∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊X⌋₊, ‖rayClassModelArith L n‖
      _ ≤ ∑ n ∈ Finset.Ioc ⌊X * Real.exp (-u)⌋₊ ⌊X⌋₊, ‖rayClassModelArith L n‖ :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_Ioc fun _ _ _ ↦ norm_nonneg _
      _ ≤ ∑ n ∈ Finset.Ioc ⌊X * Real.exp (-u)⌋₊ ⌊X⌋₊,
            ArithmeticFunction.divisorPow (M_div : ℝ) n :=
          Finset.sum_le_sum fun n _ ↦ hdiv n
  have hpiltz_bd := hPiltz X u u hX_ge2 hu_nn hu_le_half hu_nn le_rfl
  have hlogX_le : Real.log X ≤ 2 * Real.log x := by
    have h1 : Real.log X ≤ Real.log (2 * x) := Real.log_le_log hX_pos hX_le2x
    rw [Real.log_mul two_ne_zero hx_pos.ne'] at h1
    have hlog2 : Real.log 2 ≤ 1 := by
      rw [Real.log_le_iff_le_exp zero_lt_two]
      linarith [Real.exp_one_gt_d9]
    linarith
  have hlogX_nn : 0 ≤ Real.log X := Real.log_nonneg (by linarith)
  have hterm1 :
      X * u * (Real.log X) ^ (M_div - 1) ≤
        2 ^ M_div * (K : ℝ) * x * (Real.log x) ^ (w.re - 2) := by
    have hlogpow : (Real.log X) ^ (M_div - 1) ≤ 2 ^ (M_div - 1) * (Real.log x) ^ (M_div - 1) := by
      calc (Real.log X) ^ (M_div - 1)
        _ ≤ (2 * Real.log x) ^ (M_div - 1) := pow_le_pow_left₀ hlogX_nn hlogX_le _
        _ = 2 ^ (M_div - 1) * (Real.log x) ^ (M_div - 1) := mul_pow _ _ _
    have hrpow_log :
        ((Real.log x) ^ (M_div - 1) / (Real.log x) ^ R) ≤ (Real.log x) ^ (w.re - 2) := by
      rw [← Real.rpow_natCast (Real.log x) (M_div - 1), ← Real.rpow_natCast (Real.log x) R,
        ← Real.rpow_sub hlogx_pos, Nat.cast_sub hM_div, Nat.cast_one]
      exact Real.rpow_le_rpow_of_exponent_le hlogx_ge1 hR_exp
    calc X * u * (Real.log X) ^ (M_div - 1)
      _ ≤ (2 * x) * u * (2 ^ (M_div - 1) * (Real.log x) ^ (M_div - 1)) := by gcongr
      _ = 2 * 2 ^ (M_div - 1) * (K : ℝ) * x *
            ((Real.log x) ^ (M_div - 1) / (Real.log x) ^ R) := by
          dsimp only [u]; ring
      _ = 2 ^ M_div * (K : ℝ) * x * ((Real.log x) ^ (M_div - 1) / (Real.log x) ^ R) := by
          congr 3; rw [← pow_succ', Nat.sub_add_cancel hM_div]
      _ ≤ 2 ^ M_div * (K : ℝ) * x * (Real.log x) ^ (w.re - 2) := by gcongr
  have hterm2 :
      X ^ (1 - (1 / 2 : ℝ) ^ M_div) * (Real.log X) ^ M_div ≤
        2 ^ (1 - (1 / 2 : ℝ) ^ M_div) * 2 ^ M_div * C_α * x * (Real.log x) ^ (w.re - 2) := by
    let α : ℝ := (1 / 2 : ℝ) ^ M_div
    have hα_pos : 0 < α := by positivity
    have hα_le1 : α ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hXrpow : X ^ (1 - α) ≤ 2 ^ (1 - α) * (x * x ^ (-α)) := by
      calc X ^ (1 - α)
        _ ≤ (2 * x) ^ (1 - α) := Real.rpow_le_rpow hX_pos.le hX_le2x (by linarith)
        _ = 2 ^ (1 - α) * x ^ (1 - α) := Real.mul_rpow two_pos.le hx_pos.le
        _ = 2 ^ (1 - α) * (x ^ (1 : ℝ) * x ^ (-α)) := by
            congr 1; rw [← Real.rpow_add hx_pos, sub_eq_add_neg]
        _ = 2 ^ (1 - α) * (x * x ^ (-α)) := by rw [Real.rpow_one]
    have hlogpow : (Real.log X) ^ M_div ≤ 2 ^ M_div * (Real.log x) ^ (M_div : ℝ) := by
      calc (Real.log X) ^ M_div
        _ ≤ (2 * Real.log x) ^ M_div := pow_le_pow_left₀ hlogX_nn hlogX_le _
        _ = 2 ^ M_div * (Real.log x) ^ M_div := mul_pow _ _ _
        _ = 2 ^ M_div * (Real.log x) ^ (M_div : ℝ) := by rw [Real.rpow_natCast]
    have hα_x := hα_bd x hx
    calc X ^ (1 - α) * (Real.log X) ^ M_div
      _ ≤ (2 ^ (1 - α) * (x * x ^ (-α))) * (2 ^ M_div * (Real.log x) ^ (M_div : ℝ)) :=
          mul_le_mul hXrpow hlogpow (by positivity) (by positivity)
      _ = 2 ^ (1 - α) * 2 ^ M_div * x * (x ^ (-α) * (Real.log x) ^ (M_div : ℝ)) := by ring
      _ ≤ 2 ^ (1 - α) * 2 ^ M_div * x * (C_α * (Real.log x) ^ (w.re - 2)) := by gcongr
      _ = 2 ^ (1 - α) * 2 ^ M_div * C_α * x * (Real.log x) ^ (w.re - 2) := by ring
  have hpiltz_x :
      C_p * (X * u * (Real.log X) ^ (M_div - 1) +
          X ^ (1 - (1 / 2 : ℝ) ^ M_div) * (Real.log X) ^ M_div) ≤
        C_si_base * x * (Real.log x) ^ (w.re - 2) := by
    dsimp only [C_si_base]
    calc C_p * (X * u * (Real.log X) ^ (M_div - 1) +
            X ^ (1 - (1 / 2 : ℝ) ^ M_div) * (Real.log X) ^ M_div)
      _ ≤ C_p * (2 ^ M_div * (K : ℝ) * x * (Real.log x) ^ (w.re - 2) +
            2 ^ (1 - (1 / 2 : ℝ) ^ M_div) * 2 ^ M_div * C_α * x * (Real.log x) ^ (w.re - 2)) :=
          mul_le_mul_of_nonneg_left (add_le_add hterm1 hterm2) hCp_pos.le
      _ = (C_p * (2 ^ M_div * (K : ℝ) +
            2 ^ (1 - (1 / 2 : ℝ) ^ M_div) * 2 ^ M_div * C_α)) *
            x * (Real.log x) ^ (w.re - 2) := by ring
  have h1_nn : 0 ≤ 1 * x * (Real.log x) ^ (w.re - 2) := by positivity
  calc ‖((K.factorial : ℂ) * (h : ℂ) ^ K)⁻¹ *
          forwardDiff K h (cesaroSum K (rayClassModelArith L)) x -
        ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, rayClassModelArith L n‖
    _ ≤ ((2 * (K : ℝ)) ^ K / (K.factorial : ℝ)) *
          ∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + (K : ℝ) * h⌋₊, ‖rayClassModelArith L n‖ := hfd_si
    _ ≤ ((2 * (K : ℝ)) ^ K / (K.factorial : ℝ)) *
          (C_si_base * x * (Real.log x) ^ (w.re - 2)) :=
        mul_le_mul_of_nonneg_left ((hsum_Ioc.trans hpiltz_bd).trans hpiltz_x) (by positivity)
    _ ≤ C_si * x * (Real.log x) ^ (w.re - 2) := by
        dsimp only [C_si]; linarith [h1_nn]

private lemma rayClassModelArith_cesaroPerron_pointwise_le (L : List RayClassPowerFactor)
    {M_div : ℕ}
    (hdiv : ∀ n : ℕ, ‖rayClassModelArith L n‖ ≤ ArithmeticFunction.divisorPow (M_div : ℝ) n)
    {K : ℕ} (hK_pos : 1 ≤ K) {κ : ℝ} (hκ_pos : 0 < κ) :
    ∃ C_cp > (0 : ℝ), ∀ x y : ℝ, Real.exp 2 ≤ x → x ≤ y → y ≤ 2 * x →
      let T : ℝ := Real.exp (κ * Real.sqrt (Real.log x))
      let c : ℝ := 1 + (Real.log y)⁻¹
      ‖cesaroSum K (rayClassModelArith L) y -
          ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
            ∫ t in -T..T, LSeries (rayClassModelArith L) ((c : ℂ) + t * I) *
              cesaroKernel K y ((c : ℂ) + t * I)‖ ≤
        C_cp * x ^ (K + 1) * (Real.log x) ^ M_div * Real.exp (-κ * Real.sqrt (Real.log x)) := by
  obtain ⟨C_ζ, hCζ_pos, hζ_bd⟩ := exists_norm_riemannZeta_le_div_sub_one
  let C_cp : ℝ := ((K - 1).factorial : ℝ) * 2 ^ (K + 1) * Real.exp 1 *
    Real.pi⁻¹ * C_ζ ^ M_div * 2 ^ M_div
  have hCcp_pos : 0 < C_cp := by positivity
  refine ⟨C_cp, hCcp_pos, fun x y hx hxy hy2x ↦ ?_⟩
  dsimp only
  have hx_pos : 0 < x := (Real.exp_pos 2).trans_le hx
  have hlogx_ge2 : 2 ≤ Real.log x := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 2) hx
  have hlogx_pos : 0 < Real.log x := by linarith
  have hy_pos : 0 < y := hx_pos.trans_le hxy
  have hlogy_ge2 : 2 ≤ Real.log y := hlogx_ge2.trans (Real.log_le_log hx_pos hxy)
  have hlogy_ge1 : 1 ≤ Real.log y := by linarith
  have hlogy_pos : 0 < Real.log y := by linarith
  have hlogy_le : Real.log y ≤ 2 * Real.log x := by
    have h1 : Real.log y ≤ Real.log (2 * x) := Real.log_le_log hy_pos hy2x
    rw [Real.log_mul two_ne_zero hx_pos.ne'] at h1
    have hlog2 : Real.log 2 ≤ 1 := by
      rw [Real.log_le_iff_le_exp zero_lt_two]
      linarith [Real.exp_one_gt_d9]
    linarith
  let S : ℝ := Real.sqrt (Real.log x)
  let T : ℝ := Real.exp (κ * S)
  have hT_ge1 : 1 ≤ T := Real.one_le_exp (mul_nonneg hκ_pos.le (Real.sqrt_nonneg _))
  have hT_pos : 0 < T := Real.exp_pos _
  let c : ℝ := 1 + (Real.log y)⁻¹
  have hc_gt1 : 1 < c := by dsimp only [c]; linarith [inv_pos.mpr hlogy_pos]
  have hc_le2 : c ≤ 2 := by
    have hinv : (Real.log y)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hlogy_ge1
    dsimp only [c]; linarith
  have hc_pos : 0 < c := by linarith
  have ha_sum : LSeriesSummable (rayClassModelArith L ·) (c : ℂ) :=
    LSeriesSummable_rayClassModelArith L (by simpa using hc_gt1)
  have hcp := norm_cesaroPerron_sub_cesaroSum_le hK_pos hy_pos hc_pos hT_pos ha_sum
  rw [norm_sub_rev] at hcp
  have htsum_bd := tsum_norm_LSeries_term_rayClassModelArith_le L hdiv hζ_bd hc_gt1 hc_le2
  have hc_sub_inv : (c - 1)⁻¹ = Real.log y := by dsimp only [c]; simp
  rw [hc_sub_inv] at htsum_bd
  have hy_pow : y ^ (K + 1) ≤ 2 ^ (K + 1) * x ^ (K + 1) := by
    calc y ^ (K + 1)
      _ ≤ (2 * x) ^ (K + 1) := pow_le_pow_left₀ hy_pos.le hy2x _
      _ = 2 ^ (K + 1) * x ^ (K + 1) := mul_pow 2 x (K + 1)
  have hy_cpow : y ^ (c + (K : ℝ)) = Real.exp 1 * y ^ (K + 1) := by
    have hsum_exp : c + (K : ℝ) = ((K + 1 : ℕ) : ℝ) + (Real.log y)⁻¹ := by
      dsimp only [c]; push_cast; ring
    rw [hsum_exp, Real.rpow_add hy_pos, Real.rpow_natCast, Real.rpow_def_of_pos hy_pos,
      mul_inv_cancel₀ hlogy_pos.ne']
    ring
  have hT_pow : (T ^ K)⁻¹ ≤ Real.exp (-κ * S) := by
    calc (T ^ K)⁻¹
      _ = T ^ (-(K : ℝ)) := by rw [Real.rpow_neg hT_pos.le, Real.rpow_natCast]
      _ ≤ T ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hT_ge1
          (by linarith [show (1 : ℝ) ≤ K by exact_mod_cast hK_pos])
      _ = Real.exp (-κ * S) := by
          rw [Real.rpow_neg_one, ← Real.exp_neg]; congr 1; ring
  have hlogpow : (Real.log y) ^ M_div ≤ 2 ^ M_div * (Real.log x) ^ M_div := by
    calc (Real.log y) ^ M_div
      _ ≤ (2 * Real.log x) ^ M_div := pow_le_pow_left₀ hlogy_pos.le hlogy_le _
      _ = 2 ^ M_div * (Real.log x) ^ M_div := mul_pow _ _ _
  have htsum_bd' :
      ∑' n : ℕ, ‖LSeries.term (rayClassModelArith L) (c : ℂ) n‖ ≤
        C_ζ ^ M_div * (2 ^ M_div * (Real.log x) ^ M_div) :=
    htsum_bd.trans (mul_le_mul_of_nonneg_left hlogpow (by positivity))
  refine hcp.trans ?_
  rw [hy_cpow, div_eq_mul_inv, mul_inv, ← mul_assoc]
  calc ((K - 1).factorial : ℝ) * (Real.exp 1 * y ^ (K + 1)) * Real.pi⁻¹ * (T ^ K)⁻¹ *
        ∑' n : ℕ, ‖LSeries.term (rayClassModelArith L) (c : ℂ) n‖
    _ ≤ ((K - 1).factorial : ℝ) * (Real.exp 1 * (2 ^ (K + 1) * x ^ (K + 1))) *
          Real.pi⁻¹ * Real.exp (-κ * S) * (C_ζ ^ M_div * (2 ^ M_div * (Real.log x) ^ M_div)) := by
        gcongr
    _ = C_cp * x ^ (K + 1) * (Real.log x) ^ M_div * Real.exp (-κ * S) := by
        dsimp only [C_cp]; ring

private lemma rayClassModelArith_contour_radius_pointwise_le
    {H₀ F : ℂ → ℂ} {w : ℂ} {ρ₀ c_L C_L M_L : ℝ}
    (hρ₀_pos : 0 < ρ₀) (hρ₀_le : ρ₀ ≤ 1 / 4) (hcL_pos : 0 < c_L) (hCL_pos : 0 < C_L)
    (hML_ge1 : 1 ≤ M_L) (hH₀_ball : AnalyticOnNhd ℂ H₀ (Metric.closedBall 1 ρ₀))
    (hF_eq : ∀ s : ℂ, 1 < s.re → F s = H₀ s * (s - 1) ^ (-w))
    (hH₀_T : ∀ T : ℝ, 2 ≤ T →
      let η := min (ρ₀ / 2) (c_L / Real.log (2 * T + 3))
      DifferentiableOn ℂ H₀ {s : ℂ | 1 - η < s.re ∧ |s.im| < 2 * T} ∧
      ∀ s : ℂ, 1 - η / 2 ≤ s.re → s.re ≤ 2 → |s.im| ≤ T → ‖H₀ s‖ ≤ C_L * T ^ M_L)
    {K : ℕ} (hK_exp : M_L + |w.re| - (K : ℝ) - 1 ≤ -3)
    {κ : ℝ} (hκ_pos : 0 < κ) (hκ_margin : κ ≤ c_L / (4 * κ) - (M_L + |w.re| + 1) * κ) :
    ∃ C_cont > (0 : ℝ), ∀ x y : ℝ, Real.exp 2 ≤ x → x ≤ y → y ≤ 2 * x →
      let S : ℝ := Real.sqrt (Real.log x)
      let T : ℝ := Real.exp (κ * S)
      let η : ℝ := min (ρ₀ / 2) (c_L / Real.log (2 * T + 3))
      let δ : ℝ := η / 2
      Real.log 4 ≤ κ * S → c_L / Real.log (2 * T + 3) ≤ ρ₀ / 2 → Real.exp (2 / δ) ≤ x →
        let c : ℝ := 1 + (Real.log y)⁻¹
        let H_K : ℂ → ℂ := fun s ↦ H₀ s / ∏ j ∈ Finset.range (K + 1), (s + (j : ℂ))
        ‖(((2 * Real.pi : ℝ) : ℂ)⁻¹ *
              ∫ t in -T..T, F ((c : ℂ) + t * I) * cesaroKernel K y ((c : ℂ) + t * I)) -
            (K.factorial : ℂ) * (y : ℂ) ^ ((K : ℂ) + 1) *
              Complex.hankelSingularityIntegral (ρ₀ / 2) H_K w y‖ ≤
          C_cont * x ^ (K + 1) * (Real.log x) ^ |w.re| * Real.exp (-κ * S) := by
  let ρ₁ : ℝ := ρ₀ / 2
  have hρ₁_pos : 0 < ρ₁ := by positivity
  have hρ₁_le_one : ρ₁ ≤ 1 := by dsimp only [ρ₁]; linarith
  let H_K : ℂ → ℂ := fun s ↦ H₀ s / ∏ j ∈ Finset.range (K + 1), (s + (j : ℂ))
  have hH_K_an : AnalyticOnNhd ℂ H_K (Metric.closedBall 1 ρ₁) :=
    analyticOnNhd_div_prod_add hρ₀_le hH₀_ball K
  obtain ⟨A_hc, hAhc_pos, hContour⟩ := hankel_contour_deformation K hρ₀_pos hρ₀_le hcL_pos
    hCL_pos hML_ge1 hH₀_ball hF_eq hH₀_T
  obtain ⟨C_cmp, hCcmp_pos, hCmp⟩ := exists_norm_hankelSingularityIntegral_sub_of_le
    hρ₁_pos hρ₁_le_one hH_K_an.continuousOn w
  let C_cont : ℝ := A_hc * 2 ^ (K + 1) * (1 + (4 * κ / c_L) ^ |w.re|) +
    (K.factorial : ℝ) * 2 ^ (K + 1) * C_cmp * (4 * κ / c_L) ^ |w.re|
  have hCcont_pos : 0 < C_cont := by positivity
  refine ⟨C_cont, hCcont_pos, ?_⟩
  intro x y hx hxy hy2x
  dsimp only
  intro hlog4 hcL_le hδ_exp
  let S : ℝ := Real.sqrt (Real.log x)
  let T : ℝ := Real.exp (κ * S)
  let η : ℝ := min (ρ₀ / 2) (c_L / Real.log (2 * T + 3))
  let δ : ℝ := η / 2
  have hx_pos : 0 < x := (Real.exp_pos 2).trans_le hx
  have hy_pos : 0 < y := hx_pos.trans_le hxy
  have hlogx_ge2 : 2 ≤ Real.log x := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 2) hx
  have hlogx_ge1 : 1 ≤ Real.log x := by linarith
  have hlogx_eq_Ssq : Real.log x = S ^ 2 := (Real.sq_sqrt (by linarith)).symm
  have hS_ge1 : 1 ≤ S := Real.one_le_sqrt.mpr hlogx_ge1
  have hS_pos : 0 < S := by linarith
  have hlogx_ge_S : S ≤ Real.log x := by rw [hlogx_eq_Ssq]; nlinarith
  have hT_ge4 : 4 ≤ T := by
    calc (4 : ℝ)
      _ = Real.exp (Real.log 4) := (Real.exp_log (by norm_num)).symm
      _ ≤ Real.exp (κ * S) := Real.exp_le_exp.mpr hlog4
  have hT_ge2 : 2 ≤ T := by linarith
  have hlogT_le : Real.log (2 * T + 3) ≤ 2 * κ * S := by
    have h1 : 2 * T + 3 ≤ 4 * T := by linarith
    have h2 : Real.log (2 * T + 3) ≤ Real.log (4 * T) := Real.log_le_log (by linarith) h1
    rw [Real.log_mul (by norm_num) (by linarith), Real.log_exp] at h2
    linarith
  have hlogT_pos : 0 < Real.log (2 * T + 3) := Real.log_pos (by linarith)
  have hη_eq : η = c_L / Real.log (2 * T + 3) := min_eq_right hcL_le
  have hδ_pos : 0 < δ := by
    dsimp only [δ]; rw [hη_eq]; exact div_pos (div_pos hcL_pos hlogT_pos) two_pos
  have hδ_le_ρ1 : δ ≤ ρ₁ := by
    have h1 : η ≤ ρ₀ / 2 := min_le_left _ _
    dsimp only [δ, ρ₁]; linarith
  have hδ_ge : c_L / (4 * κ * S) ≤ δ := by
    dsimp only [δ]; rw [hη_eq]
    have hdiv : c_L / (2 * κ * S) ≤ c_L / Real.log (2 * T + 3) :=
      div_le_div_of_nonneg_left hcL_pos.le hlogT_pos hlogT_le
    calc c_L / (4 * κ * S)
      _ = (c_L / (2 * κ * S)) / 2 := by ring
      _ ≤ (c_L / Real.log (2 * T + 3)) / 2 := div_le_div_of_nonneg_right hdiv zero_le_two
  have hy_expδ : Real.exp (2 / δ) ≤ y := hδ_exp.trans hxy
  have hdeform := hContour T hT_ge2 y hy_expδ
  have hcmp := hCmp δ y hδ_pos hδ_le_ρ1 hy_expδ
  have hy_pow : y ^ (K + 1) ≤ 2 ^ (K + 1) * x ^ (K + 1) := by
    calc y ^ (K + 1)
      _ ≤ (2 * x) ^ (K + 1) := pow_le_pow_left₀ hy_pos.le hy2x _
      _ = 2 ^ (K + 1) * x ^ (K + 1) := mul_pow 2 x (K + 1)
  have hT_k : T ^ (M_L + |w.re| - (K : ℝ) - 1) ≤ Real.exp (-κ * S) := by
    have hT_ge1 : 1 ≤ T := by linarith
    calc T ^ (M_L + |w.re| - (K : ℝ) - 1)
      _ ≤ T ^ (-3 : ℝ) := Real.rpow_le_rpow_of_exponent_le hT_ge1 hK_exp
      _ ≤ T ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hT_ge1 (by norm_num)
      _ = Real.exp (-κ * S) := by rw [Real.rpow_neg_one, ← Real.exp_neg]; congr 1; ring
  have hT_pos_pow : 1 ≤ T ^ (M_L + |w.re| + 1) :=
    Real.one_le_rpow (by linarith) (by positivity)
  have hy_negδ : y ^ (-δ) ≤ x ^ (-δ) :=
    Real.rpow_le_rpow_of_nonpos hx_pos hxy (neg_nonpos.mpr hδ_pos.le)
  have hT_xδ : T ^ (M_L + |w.re| + 1) * y ^ (-δ) ≤ Real.exp (-κ * S) := by
    have h1 : T ^ (M_L + |w.re| + 1) * x ^ (-δ) ≤ Real.exp (-κ * S) := by
      rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp,
        Real.rpow_def_of_pos hx_pos, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hδ_logx : (c_L / (4 * κ)) * S ≤ δ * Real.log x := by
        calc (c_L / (4 * κ)) * S
          _ = (c_L / (4 * κ * S)) * S ^ 2 := by field_simp [hS_pos.ne']
          _ ≤ δ * S ^ 2 := mul_le_mul_of_nonneg_right hδ_ge (sq_nonneg S)
          _ = δ * Real.log x := by rw [← hlogx_eq_Ssq]
      have hκS_le : κ * S ≤ (c_L / (4 * κ) - (M_L + |w.re| + 1) * κ) * S := by
        nlinarith [hκ_margin, hS_pos]
      linarith
    exact (mul_le_mul_of_nonneg_left hy_negδ (by positivity)).trans h1
  have hδ_pow : δ ^ (-|w.re|) ≤ (4 * κ / c_L) ^ |w.re| * (Real.log x) ^ |w.re| := by
    have hinv : δ ^ (-|w.re|) ≤ (c_L / (4 * κ * S)) ^ (-|w.re|) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hδ_ge (neg_nonpos.mpr (abs_nonneg _))
    have heq : (c_L / (4 * κ * S)) ^ (-|w.re|) = (4 * κ / c_L) ^ |w.re| * S ^ |w.re| := by
      rw [Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity), inv_div,
        show 4 * κ * S / c_L = (4 * κ / c_L) * S by ring,
        Real.mul_rpow (by positivity) hS_pos.le]
    have hS_pow : S ^ |w.re| ≤ (Real.log x) ^ |w.re| :=
      Real.rpow_le_rpow hS_pos.le hlogx_ge_S (abs_nonneg _)
    exact hinv.trans (heq ▸ mul_le_mul_of_nonneg_left hS_pow (by positivity))
  have h1_le_log : 1 ≤ (Real.log x) ^ |w.re| := Real.one_le_rpow hlogx_ge1 (abs_nonneg _)
  let I_cp : ℂ := ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
    ∫ t in -T..T, F ((1 + (Real.log y)⁻¹ : ℝ) + t * I) *
      cesaroKernel K y ((1 + (Real.log y)⁻¹ : ℝ) + t * I)
  let I_δ : ℂ := (K.factorial : ℂ) * (y : ℂ) ^ ((K : ℂ) + 1) *
    Complex.hankelSingularityIntegral δ H_K w y
  let I_ρ : ℂ := (K.factorial : ℂ) * (y : ℂ) ^ ((K : ℂ) + 1) *
    Complex.hankelSingularityIntegral ρ₁ H_K w y
  have hI_δρ : ‖I_δ - I_ρ‖ ≤
      (K.factorial : ℝ) * y ^ (K + 1) * (C_cmp * δ ^ (-|w.re|) * y ^ (-δ)) := by
    rw [norm_sub_rev]
    have hsub_eq : I_ρ - I_δ = (K.factorial : ℂ) * (y : ℂ) ^ ((K : ℂ) + 1) *
        (Complex.hankelSingularityIntegral ρ₁ H_K w y -
          Complex.hankelSingularityIntegral δ H_K w y) := by
      dsimp only [I_ρ, I_δ]; ring
    rw [hsub_eq, norm_mul, norm_mul, Complex.norm_natCast,
      Complex.norm_cpow_eq_rpow_re_of_pos hy_pos,
      show ((K : ℂ) + 1).re = ((K + 1 : ℕ) : ℝ) by simp, Real.rpow_natCast]
    exact mul_le_mul_of_nonneg_left hcmp (by positivity)
  have hdeform' : ‖I_cp - I_δ‖ ≤ A_hc * y ^ (K + 1) *
      (T ^ (M_L + |w.re| - (K : ℝ) - 1) + δ ^ (-|w.re|) * T ^ (M_L + |w.re| + 1) * y ^ (-δ)) := by
    simpa [I_cp, I_δ, S, T, η, δ, H_K] using hdeform
  have htri : I_cp - I_ρ = (I_cp - I_δ) + (I_δ - I_ρ) := by ring
  have hmain :
      ‖I_cp - I_ρ‖ ≤ C_cont * x ^ (K + 1) * (Real.log x) ^ |w.re| * Real.exp (-κ * S) := by
    rw [htri]
    calc ‖(I_cp - I_δ) + (I_δ - I_ρ)‖
      _ ≤ ‖I_cp - I_δ‖ + ‖I_δ - I_ρ‖ := norm_add_le _ _
      _ ≤ A_hc * y ^ (K + 1) *
            (T ^ (M_L + |w.re| - (K : ℝ) - 1) +
              δ ^ (-|w.re|) * T ^ (M_L + |w.re| + 1) * y ^ (-δ)) +
          (K.factorial : ℝ) * y ^ (K + 1) * (C_cmp * δ ^ (-|w.re|) * y ^ (-δ)) :=
          add_le_add hdeform' hI_δρ
      _ ≤ A_hc * (2 ^ (K + 1) * x ^ (K + 1)) *
            ((Real.log x) ^ |w.re| * Real.exp (-κ * S) +
              ((4 * κ / c_L) ^ |w.re| * (Real.log x) ^ |w.re|) * Real.exp (-κ * S)) +
          (K.factorial : ℝ) * (2 ^ (K + 1) * x ^ (K + 1)) *
            (C_cmp * ((4 * κ / c_L) ^ |w.re| * (Real.log x) ^ |w.re|) *
              (T ^ (M_L + |w.re| + 1) * y ^ (-δ))) := by
          have hT_k' : T ^ (M_L + |w.re| - (K : ℝ) - 1) ≤
              (Real.log x) ^ |w.re| * Real.exp (-κ * S) :=
            hT_k.trans (le_mul_of_one_le_left (Real.exp_pos _).le h1_le_log)
          have hB1 : δ ^ (-|w.re|) * T ^ (M_L + |w.re| + 1) * y ^ (-δ) ≤
              (4 * κ / c_L) ^ |w.re| * (Real.log x) ^ |w.re| * Real.exp (-κ * S) := by
            rw [mul_assoc (δ ^ (-|w.re|))]
            exact mul_le_mul hδ_pow hT_xδ (by positivity) (by positivity)
          have hB2 : C_cmp * δ ^ (-|w.re|) * y ^ (-δ) ≤
              C_cmp * ((4 * κ / c_L) ^ |w.re| * (Real.log x) ^ |w.re|) *
                (T ^ (M_L + |w.re| + 1) * y ^ (-δ)) := by
            have hle : y ^ (-δ) ≤ T ^ (M_L + |w.re| + 1) * y ^ (-δ) :=
              le_mul_of_one_le_left (Real.rpow_nonneg hy_pos.le (-δ)) hT_pos_pow
            calc C_cmp * δ ^ (-|w.re|) * y ^ (-δ)
              _ ≤ C_cmp * ((4 * κ / c_L) ^ |w.re| * (Real.log x) ^ |w.re|) * y ^ (-δ) := by
                  gcongr
              _ ≤ C_cmp * ((4 * κ / c_L) ^ |w.re| * (Real.log x) ^ |w.re|) *
                    (T ^ (M_L + |w.re| + 1) * y ^ (-δ)) := by gcongr
          gcongr
      _ ≤ A_hc * (2 ^ (K + 1) * x ^ (K + 1)) *
            ((1 + (4 * κ / c_L) ^ |w.re|) * (Real.log x) ^ |w.re| * Real.exp (-κ * S)) +
          (K.factorial : ℝ) * (2 ^ (K + 1) * x ^ (K + 1)) *
            (C_cmp * ((4 * κ / c_L) ^ |w.re| * (Real.log x) ^ |w.re|) *
              Real.exp (-κ * S)) := by
          gcongr
          exact le_of_eq (by ring)
      _ = C_cont * x ^ (K + 1) * (Real.log x) ^ |w.re| * Real.exp (-κ * S) := by
          dsimp only [C_cont]; ring
  simpa only [I_cp, I_ρ, T, S, ρ₁, H_K] using hmain

private lemma hankel_singularity_grid_error_le {H_K : ℂ → ℂ} {ρ₁ : ℝ} (hρ₁_pos : 0 < ρ₁)
    (hH_K : AnalyticOnNhd ℂ H_K (Metric.closedBall 1 ρ₁)) (w : ℂ) (K N : ℕ) :
    ∃ C_hk' > (0 : ℝ), ∀ x y : ℝ, Real.exp 2 ≤ x → max 2 (Real.exp (2 / ρ₁)) ≤ x →
      x ≤ y → y ≤ 2 * x →
      ‖(K.factorial : ℂ) * (y : ℂ) ^ ((K : ℂ) + 1) *
            Complex.hankelSingularityIntegral ρ₁ H_K w y -
          (K.factorial : ℂ) * ∑ k ∈ Finset.range (N + 1),
            (iteratedDeriv k H_K 1 / ((k.factorial : ℂ) * Complex.Gamma (w - (k : ℂ)))) *
              ((y : ℂ) ^ (K + 1) * ((Real.log y : ℝ) : ℂ) ^ (w - 1 - (k : ℂ)))‖ ≤
        C_hk' * x ^ (K + 1) * (Real.log x) ^ (w.re - N - 2) := by
  obtain ⟨C_hk, hChk_pos, hHk⟩ :=
    Complex.exists_norm_hankelSingularityIntegral_sub_sum_le hρ₁_pos hH_K w N
  let C_hk' : ℝ := (K.factorial : ℝ) * 2 ^ (K + 1) * C_hk * max 1 ((2 : ℝ) ^ (w.re - N - 2))
  have hChk'_pos : 0 < C_hk' := by positivity
  refine ⟨C_hk', hChk'_pos, fun x y hx hxρ₁ hxy hy2x ↦ ?_⟩
  have hx_pos : 0 < x := (Real.exp_pos 2).trans_le hx
  have hlogx_ge2 : 2 ≤ Real.log x := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 2) hx
  have hlogx_pos : 0 < Real.log x := by linarith
  have hy_pos : 0 < y := hx_pos.trans_le hxy
  have hlogy_pos : 0 < Real.log y := hlogx_pos.trans_le (Real.log_le_log hx_pos hxy)
  have hlogy_le : Real.log y ≤ 2 * Real.log x := by
    have h1 : Real.log y ≤ Real.log (2 * x) := Real.log_le_log hy_pos hy2x
    rw [Real.log_mul two_ne_zero hx_pos.ne'] at h1
    have hlog2 : Real.log 2 ≤ 1 := by
      rw [Real.log_le_iff_le_exp zero_lt_two]
      linarith [Real.exp_one_gt_d9]
    linarith
  have hsum_eq :
      (K.factorial : ℂ) * (y : ℂ) ^ ((K : ℂ) + 1) *
          (((Real.log y : ℝ) : ℂ) ^ (w - 1) *
            ∑ k ∈ Finset.range (N + 1),
              (iteratedDeriv k H_K 1 / ((k.factorial : ℂ) * Complex.Gamma (w - (k : ℂ)))) *
                (((Real.log y : ℝ) : ℂ) ^ k)⁻¹) =
        (K.factorial : ℂ) * ∑ k ∈ Finset.range (N + 1),
          (iteratedDeriv k H_K 1 / ((k.factorial : ℂ) * Complex.Gamma (w - (k : ℂ)))) *
            ((y : ℂ) ^ (K + 1) * ((Real.log y : ℝ) : ℂ) ^ (w - 1 - (k : ℂ))) := by
    have hy_cpow : (y : ℂ) ^ ((K : ℂ) + 1) = (y : ℂ) ^ (K + 1) := by
      rw [show (K : ℂ) + 1 = ((K + 1 : ℕ) : ℂ) by push_cast; ring, Complex.cpow_natCast]
    have hlog_ne : ((Real.log y : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlogy_pos.ne'
    rw [hy_cpow, mul_assoc, Finset.mul_sum, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hlog_cpow :
        ((Real.log y : ℝ) : ℂ) ^ (w - 1) * (((Real.log y : ℝ) : ℂ) ^ k)⁻¹ =
          ((Real.log y : ℝ) : ℂ) ^ (w - 1 - (k : ℂ)) := by
      rw [← Complex.cpow_natCast ((Real.log y : ℝ) : ℂ) k, ← Complex.cpow_neg,
        ← Complex.cpow_add _ _ hlog_ne, ← sub_eq_add_neg]
    calc (y : ℂ) ^ (K + 1) *
          (((Real.log y : ℝ) : ℂ) ^ (w - 1) *
            ((iteratedDeriv k H_K 1 / ((k.factorial : ℂ) * Complex.Gamma (w - (k : ℂ)))) *
              (((Real.log y : ℝ) : ℂ) ^ k)⁻¹))
      _ = (iteratedDeriv k H_K 1 / ((k.factorial : ℂ) * Complex.Gamma (w - (k : ℂ)))) *
            ((y : ℂ) ^ (K + 1) *
              (((Real.log y : ℝ) : ℂ) ^ (w - 1) * (((Real.log y : ℝ) : ℂ) ^ k)⁻¹)) := by ring
      _ = (iteratedDeriv k H_K 1 / ((k.factorial : ℂ) * Complex.Gamma (w - (k : ℂ)))) *
            ((y : ℂ) ^ (K + 1) * ((Real.log y : ℝ) : ℂ) ^ (w - 1 - (k : ℂ))) := by rw [hlog_cpow]
  rw [← hsum_eq, ← mul_sub, norm_mul, norm_mul, Complex.norm_natCast,
    Complex.norm_cpow_eq_rpow_re_of_pos hy_pos,
    show ((K : ℂ) + 1).re = ((K + 1 : ℕ) : ℝ) by simp, Real.rpow_natCast]
  have hy_pow : y ^ (K + 1) ≤ 2 ^ (K + 1) * x ^ (K + 1) := by
    calc y ^ (K + 1)
      _ ≤ (2 * x) ^ (K + 1) := pow_le_pow_left₀ hy_pos.le hy2x _
      _ = 2 ^ (K + 1) * x ^ (K + 1) := mul_pow 2 x (K + 1)
  have hlog_bd :
      (Real.log y) ^ (w.re - N - 2) ≤
        max 1 ((2 : ℝ) ^ (w.re - N - 2)) * (Real.log x) ^ (w.re - N - 2) :=
    rpow_le_max_one_two_rpow_mul hlogx_pos (Real.log_le_log hx_pos hxy) hlogy_le _
  have hhk_bd := hHk y (hxρ₁.trans hxy)
  calc (K.factorial : ℝ) * y ^ (K + 1) *
        ‖Complex.hankelSingularityIntegral ρ₁ H_K w y -
          ((Real.log y : ℝ) : ℂ) ^ (w - 1) *
            ∑ k ∈ Finset.range (N + 1),
              iteratedDeriv k H_K 1 / ((k.factorial : ℂ) * Complex.Gamma (w - (k : ℂ))) *
                (((Real.log y : ℝ) : ℂ) ^ k)⁻¹‖
    _ ≤ (K.factorial : ℝ) * (2 ^ (K + 1) * x ^ (K + 1)) *
          (C_hk * (Real.log y) ^ (w.re - N - 2)) := by
        gcongr
    _ ≤ (K.factorial : ℝ) * (2 ^ (K + 1) * x ^ (K + 1)) *
          (C_hk * (max 1 ((2 : ℝ) ^ (w.re - N - 2)) * (Real.log x) ^ (w.re - N - 2))) := by
        gcongr
    _ = C_hk' * x ^ (K + 1) * (Real.log x) ^ (w.re - N - 2) := by dsimp only [C_hk']; ring

private lemma hankel_forwardDiff_expansion_le (c_coeff : ℕ → ℂ) (lead w : ℂ) (K N : ℕ)
    (hc0 : c_coeff 0 * ((K + 1).factorial : ℂ) = lead) :
    ∃ C_fd > (0 : ℝ), ∀ x h : ℝ, Real.exp 2 ≤ x → 0 < h → (K : ℝ) * h ≤ x * (Real.log x)⁻¹ →
      ‖((K.factorial : ℂ) * (h : ℂ) ^ K)⁻¹ *
            forwardDiff K h (fun y ↦ (K.factorial : ℂ) * ∑ k ∈ Finset.range (N + 1),
              c_coeff k * ((y : ℂ) ^ (K + 1) * ((Real.log y : ℝ) : ℂ) ^ (w - 1 - (k : ℂ)))) x -
          lead * (x : ℂ) * ((Real.log x : ℝ) : ℂ) ^ (w - 1)‖ ≤
        C_fd * x * (Real.log x) ^ (w.re - 2) := by
  obtain ⟨C_sub, hCsub_pos, hSub_bd⟩ := exists_norm_forwardDiff_hankelPoly_sub_le K w
  let C_tail : ℕ → ℝ := fun k ↦
    (exists_norm_forwardDiff_hankelPoly_tail_le K (w - 1 - ((k + 1 : ℕ) : ℂ))).choose
  have hCtail_spec : ∀ k : ℕ, 0 < C_tail k ∧ ∀ x h : ℝ, Real.exp 2 ≤ x → 0 < h →
      (K : ℝ) * h ≤ x →
      ‖((h : ℂ) ^ K)⁻¹ * forwardDiff K h
          (fun y ↦ (y : ℂ) ^ (K + 1) * ((Real.log y : ℝ) : ℂ) ^ (w - 1 - ((k + 1 : ℕ) : ℂ))) x‖ ≤
        C_tail k * x * (Real.log x) ^ ((w - 1 - ((k + 1 : ℕ) : ℂ)).re) :=
    fun k ↦ (exists_norm_forwardDiff_hankelPoly_tail_le K
      (w - 1 - ((k + 1 : ℕ) : ℂ))).choose_spec
  let C_fd_tail : ℝ := ∑ k ∈ Finset.range N, ‖c_coeff (k + 1)‖ * C_tail k
  let C_fd : ℝ := ‖c_coeff 0‖ * C_sub + C_fd_tail + 1
  have hCfd_pos : 0 < C_fd := by
    have h1 : 0 ≤ C_fd_tail := Finset.sum_nonneg fun k _ ↦
      mul_nonneg (norm_nonneg _) (hCtail_spec k).1.le
    dsimp only [C_fd]
    positivity
  refine ⟨C_fd, hCfd_pos, fun x h hx hh hKh_div ↦ ?_⟩
  have hx_pos : 0 < x := (Real.exp_pos 2).trans_le hx
  have hlogx_ge2 : 2 ≤ Real.log x := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 2) hx
  have hlogx_ge1 : 1 ≤ Real.log x := by linarith
  have hKh_x : (K : ℝ) * h ≤ x :=
    hKh_div.trans (mul_le_of_le_one_right hx_pos.le (inv_le_one_of_one_le₀ hlogx_ge1))
  let term : ℕ → ℂ := fun k ↦
    c_coeff k * (((h : ℂ) ^ K)⁻¹ *
      forwardDiff K h (fun y ↦ (y : ℂ) ^ (K + 1) * ((Real.log y : ℝ) : ℂ) ^ (w - 1 - (k : ℂ))) x)
  have hfac_ne : (K.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero K)
  have hfd_eq :
      ((K.factorial : ℂ) * (h : ℂ) ^ K)⁻¹ *
          forwardDiff K h (fun y ↦ (K.factorial : ℂ) * ∑ k ∈ Finset.range (N + 1),
            c_coeff k * ((y : ℂ) ^ (K + 1) * ((Real.log y : ℝ) : ℂ) ^ (w - 1 - (k : ℂ)))) x =
        ∑ k ∈ Finset.range (N + 1), term k := by
    rw [forwardDiff_const_mul, mul_inv, mul_comm ((K.factorial : ℂ)⁻¹), mul_assoc,
      ← mul_assoc (K.factorial : ℂ)⁻¹, inv_mul_cancel₀ hfac_ne, one_mul,
      forwardDiff_finset_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [forwardDiff_const_mul]
    dsimp only [term]
    ring
  rw [hfd_eq, Finset.sum_range_succ', add_sub_assoc]
  have hterm0 :
      ‖term 0 - lead * (x : ℂ) * ((Real.log x : ℝ) : ℂ) ^ (w - 1)‖ ≤
        ‖c_coeff 0‖ * C_sub * x * (Real.log x) ^ (w.re - 2) := by
    have heq :
        term 0 - lead * (x : ℂ) * ((Real.log x : ℝ) : ℂ) ^ (w - 1) =
          c_coeff 0 *
            (((h : ℂ) ^ K)⁻¹ * forwardDiff K h
                (fun y ↦ (y : ℂ) ^ (K + 1) * ((Real.log y : ℝ) : ℂ) ^ (w - 1)) x -
              ((K + 1).factorial : ℂ) * (x : ℂ) * ((Real.log x : ℝ) : ℂ) ^ (w - 1)) := by
      dsimp only [term]
      simp only [Nat.cast_zero, sub_zero]
      rw [← hc0]
      ring
    rw [heq, norm_mul]
    exact (mul_le_mul_of_nonneg_left (hSub_bd x h hx hh hKh_div)
      (norm_nonneg _)).trans_eq (by ring)
  have htail_sum :
      ‖∑ k ∈ Finset.range N, term (k + 1)‖ ≤ C_fd_tail * x * (Real.log x) ^ (w.re - 2) := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ k ∈ Finset.range N, ‖term (k + 1)‖
      _ ≤ ∑ k ∈ Finset.range N,
            ‖c_coeff (k + 1)‖ * C_tail k * x * (Real.log x) ^ (w.re - 2) := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          dsimp only [term]
          rw [norm_mul]
          have hbd := (hCtail_spec k).2 x h hx hh hKh_x
          have hre_le : (w - 1 - ((k + 1 : ℕ) : ℂ)).re ≤ w.re - 2 := by
            simp only [sub_re, one_re, natCast_re]
            push_cast
            linarith [Nat.cast_nonneg (α := ℝ) k]
          have hrpow_le :
              (Real.log x) ^ (w - 1 - ((k + 1 : ℕ) : ℂ)).re ≤ (Real.log x) ^ (w.re - 2) :=
            Real.rpow_le_rpow_of_exponent_le hlogx_ge1 hre_le
          calc ‖c_coeff (k + 1)‖ *
                ‖((h : ℂ) ^ K)⁻¹ * forwardDiff K h (fun y ↦
                  (y : ℂ) ^ (K + 1) * ((Real.log y : ℝ) : ℂ) ^ (w - 1 - ((k + 1 : ℕ) : ℂ))) x‖
            _ ≤ ‖c_coeff (k + 1)‖ *
                  (C_tail k * x * (Real.log x) ^ (w - 1 - ((k + 1 : ℕ) : ℂ)).re) :=
                mul_le_mul_of_nonneg_left hbd (norm_nonneg _)
            _ ≤ ‖c_coeff (k + 1)‖ * (C_tail k * x * (Real.log x) ^ (w.re - 2)) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left hrpow_le
                    (mul_nonneg (hCtail_spec k).1.le hx_pos.le))
                  (norm_nonneg _)
            _ = ‖c_coeff (k + 1)‖ * C_tail k * x * (Real.log x) ^ (w.re - 2) := by ring
      _ = C_fd_tail * x * (Real.log x) ^ (w.re - 2) := by
          dsimp only [C_fd_tail]; simp_rw [← Finset.sum_mul]
  have h1_nn : 0 ≤ 1 * x * (Real.log x) ^ (w.re - 2) := by positivity
  calc ‖∑ k ∈ Finset.range N, term (k + 1) +
          (term 0 - lead * (x : ℂ) * ((Real.log x : ℝ) : ℂ) ^ (w - 1))‖
    _ ≤ ‖∑ k ∈ Finset.range N, term (k + 1)‖ +
          ‖term 0 - lead * (x : ℂ) * ((Real.log x : ℝ) : ℂ) ^ (w - 1)‖ := norm_add_le _ _
    _ ≤ C_fd_tail * x * (Real.log x) ^ (w.re - 2) +
          ‖c_coeff 0‖ * C_sub * x * (Real.log x) ^ (w.re - 2) +
          1 * x * (Real.log x) ^ (w.re - 2) := by
        linarith [htail_sum, hterm0, h1_nn]
    _ = C_fd * x * (Real.log x) ^ (w.re - 2) := by dsimp only [C_fd]; ring

/-! ### Large-`x` Assembly and Full Selberg–Delange Asymptotic -/

private lemma exists_norm_sum_Icc_rayClassModelArith_sub_le_large
    (L : List RayClassPowerFactor) :
    ∃ X₀ C : ℝ, Real.exp 2 ≤ X₀ ∧ 0 < C ∧ ∀ x : ℝ, X₀ ≤ x →
      ‖(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, rayClassModelArith L n) -
        rayClassModelLeadingConst L * (x : ℂ) *
          ((Real.log x : ℝ) : ℂ) ^ (rayClassModelExponent L - 1)‖ ≤
        C * x * (Real.log x) ^ ((rayClassModelExponent L).re - 2) := by
  let w : ℂ := rayClassModelExponent L
  obtain ⟨H₀, ρ₀, c_L, C_L, M_L, hρ₀_pos, hρ₀_le, hcL_pos, hCL_pos, hML_ge1,
    hH₀_ball, hH₀_one, hL_eq, hH₀_T⟩ := exists_model_holomorphic_factor L
  obtain ⟨M_div, hM_div, hdiv⟩ := exists_norm_rayClassModelArith_le_divisorPow L
  let K : ℕ := Nat.ceil (M_L + |w.re|) + 2
  have hK_pos : 1 ≤ K := by omega
  have hK_exp : M_L + |w.re| - (K : ℝ) - 1 ≤ -3 := by
    have hceil : M_L + |w.re| ≤ (Nat.ceil (M_L + |w.re|) : ℝ) := Nat.le_ceil _
    have hK_eq : (K : ℝ) = (Nat.ceil (M_L + |w.re|) : ℝ) + 2 := by simp [K]
    linarith
  let R : ℕ := M_div + Nat.ceil |w.re| + 2
  have hR_ge2 : 2 ≤ R := by omega
  have hR_exp : (M_div : ℝ) - 1 - (R : ℝ) ≤ w.re - 2 := by
    have hceil : |w.re| ≤ (Nat.ceil |w.re| : ℝ) := Nat.le_ceil _
    have hneg : -|w.re| ≤ w.re := neg_abs_le w.re
    have hR_eq : (R : ℝ) = (M_div : ℝ) + (Nat.ceil |w.re| : ℝ) + 2 := by simp [R, Nat.cast_add]
    linarith
  let N : ℕ := K * R + 1
  let ρ₁ : ℝ := ρ₀ / 2
  have hρ₁_pos : 0 < ρ₁ := by positivity
  let H_K : ℂ → ℂ := fun s ↦ H₀ s / ∏ j ∈ Finset.range (K + 1), (s + (j : ℂ))
  have hH_K_an : AnalyticOnNhd ℂ H_K (Metric.closedBall 1 ρ₁) :=
    analyticOnNhd_div_prod_add hρ₀_le hH₀_ball K
  have hH_K_one : H_K 1 = H₀ 1 / ((K + 1).factorial : ℂ) := by
    dsimp only [H_K]; rw [prod_one_add_natCast_range K]
  let c_coeff : ℕ → ℂ := fun k ↦
    iteratedDeriv k H_K 1 / ((k.factorial : ℂ) * Complex.Gamma (w - (k : ℂ)))
  have hc0 : c_coeff 0 * ((K + 1).factorial : ℂ) = rayClassModelLeadingConst L := by
    have hfac_ne : ((K + 1).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    dsimp only [c_coeff]
    simp only [iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one, one_mul, Nat.cast_zero,
      sub_zero, hH_K_one]
    rw [rayClassModelLeadingConst_def, ← hH₀_one]
    change (H₀ 1 / ((K + 1).factorial : ℂ)) / Complex.Gamma w * ((K + 1).factorial : ℂ) =
      (Complex.Gamma w)⁻¹ * H₀ 1
    rw [div_eq_mul_inv, div_eq_mul_inv, mul_assoc (H₀ 1 * ((K + 1).factorial : ℂ)⁻¹),
      mul_comm (Complex.Gamma w)⁻¹, ← mul_assoc, mul_assoc (H₀ 1), inv_mul_cancel₀ hfac_ne,
      mul_one, mul_comm]
  let κ : ℝ := min 1 (Real.sqrt (c_L / (8 * (M_L + |w.re| + 2))))
  have hκ_pos : 0 < κ := lt_min zero_lt_one (Real.sqrt_pos.mpr (by positivity))
  have hκ_sq : κ ^ 2 ≤ c_L / (8 * (M_L + |w.re| + 2)) := by
    have h1 : κ ≤ Real.sqrt (c_L / (8 * (M_L + |w.re| + 2))) := min_le_right _ _
    calc κ ^ 2
      _ ≤ (Real.sqrt (c_L / (8 * (M_L + |w.re| + 2)))) ^ 2 := pow_le_pow_left₀ hκ_pos.le h1 2
      _ = c_L / (8 * (M_L + |w.re| + 2)) := Real.sq_sqrt (by positivity)
  have hκ_margin : κ ≤ c_L / (4 * κ) - (M_L + |w.re| + 1) * κ := by
    have hden : 0 < 8 * (M_L + |w.re| + 2) := by positivity
    have hmul : 4 * (M_L + |w.re| + 2) * κ ^ 2 ≤ c_L / 2 := by
      calc 4 * (M_L + |w.re| + 2) * κ ^ 2
        _ ≤ 4 * (M_L + |w.re| + 2) * (c_L / (8 * (M_L + |w.re| + 2))) :=
            mul_le_mul_of_nonneg_left hκ_sq (by positivity)
        _ = c_L / 2 := by field_simp; ring
    have hdiv : (M_L + |w.re| + 2) * κ ≤ c_L / (8 * κ) := by
      rw [le_div_iff₀ (by positivity)]
      linarith [show (M_L + |w.re| + 2) * κ * (8 * κ) =
        2 * (4 * (M_L + |w.re| + 2) * κ ^ 2) by ring]
    have hcL_pos' : c_L / (8 * κ) ≤ c_L / (4 * κ) :=
      div_le_div_of_nonneg_left hcL_pos.le (by positivity) (by linarith)
    linarith
  obtain ⟨C_si, hCsi_pos, hSI⟩ :=
    rayClassModelArith_short_interval_error_le L hM_div hdiv w hR_ge2 hR_exp
  obtain ⟨C_cp, hCcp_pos, hCP⟩ :=
    rayClassModelArith_cesaroPerron_pointwise_le L hdiv hK_pos hκ_pos
  obtain ⟨C_cont, hCcont_pos, hCont⟩ :=
    rayClassModelArith_contour_radius_pointwise_le hρ₀_pos hρ₀_le hcL_pos hCL_pos hML_ge1
      hH₀_ball (fun s hs ↦ hL_eq s hs) hH₀_T hK_exp hκ_pos hκ_margin
  obtain ⟨C_hk', hChk'_pos, hHK⟩ :=
    hankel_singularity_grid_error_le hρ₁_pos hH_K_an w K N
  obtain ⟨C_fd, hCfd_pos, hFD⟩ :=
    hankel_forwardDiff_expansion_le c_coeff (rayClassModelLeadingConst L) w K N hc0
  let expPower : ℝ := max (M_div : ℝ) |w.re|
  obtain ⟨C_exp, hCexp_pos, hExp_bd⟩ :=
    exists_rpow_log_mul_exp_neg_sqrt_le hκ_pos ((K * R : ℕ) + expPower) (w.re - 2)
  let S₀ : ℝ := max 2 (max (Real.log 4 / κ) (max (c_L / ((ρ₀ / 2) * κ))
    (max (8 * κ / c_L) (max (2 / ρ₁) (K : ℝ)))))
  have hS₀_ge2 : 2 ≤ S₀ := le_max_left _ _
  have hS₀_pos : 0 < S₀ := lt_of_lt_of_le zero_lt_two hS₀_ge2
  let X₀ : ℝ := Real.exp (S₀ ^ 2)
  have hX₀_ge : Real.exp 2 ≤ X₀ := Real.exp_le_exp.mpr (by nlinarith)
  let C_pt : ℝ := ((2 : ℝ) ^ K / (K.factorial : ℝ)) * (C_cp + C_cont)
  let C_hk_tot : ℝ := ((2 : ℝ) ^ K / (K.factorial : ℝ)) * C_hk'
  let C_tot : ℝ := C_si + C_pt * C_exp + C_hk_tot + C_fd
  refine ⟨X₀, C_tot, hX₀_ge, by positivity, fun x hx ↦ ?_⟩
  have hx_ge_exp2 : Real.exp 2 ≤ x := hX₀_ge.trans hx
  have hx_ge2 : 2 ≤ x := (by linarith [Real.add_one_le_exp 2] : 2 ≤ Real.exp 2).trans hx_ge_exp2
  have hx_pos : 0 < x := by linarith
  have hlogx_ge2 : 2 ≤ Real.log x := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 2) hx_ge_exp2
  have hlogx_ge1 : 1 ≤ Real.log x := by linarith
  have hlogx_pos : 0 < Real.log x := by linarith
  have hlogx_ge_S0sq : S₀ ^ 2 ≤ Real.log x := by
    simpa [X₀, Real.log_exp] using Real.log_le_log (Real.exp_pos _) hx
  have hS_ge_S0 : S₀ ≤ Real.sqrt (Real.log x) :=
    (Real.le_sqrt hS₀_pos.le hlogx_pos.le).mpr hlogx_ge_S0sq
  let S : ℝ := Real.sqrt (Real.log x)
  have hlogx_eq_Ssq : Real.log x = S ^ 2 := (Real.sq_sqrt hlogx_pos.le).symm
  have hS0_le_sq : S₀ ≤ S₀ ^ 2 := by nlinarith
  have hlogx_ge_K : (K : ℝ) ≤ Real.log x := by
    have h1 : (K : ℝ) ≤ S₀ :=
      (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans (le_max_right _ _))))
    exact h1.trans (hS0_le_sq.trans hlogx_ge_S0sq)
  have hlogx_ge_rho1 : 2 / ρ₁ ≤ Real.log x := by
    have h1 : 2 / ρ₁ ≤ S₀ :=
      (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans (le_max_right _ _))))
    exact h1.trans (hS0_le_sq.trans hlogx_ge_S0sq)
  have hx_max_rho1 : max 2 (Real.exp (2 / ρ₁)) ≤ x :=
    max_le hx_ge2 ((Real.exp_le_exp.mpr hlogx_ge_rho1).trans_eq (Real.exp_log hx_pos))
  let h : ℝ := x / (Real.log x) ^ R
  have hh_pos : 0 < h := div_pos hx_pos (pow_pos hlogx_pos R)
  have hKh_le_div : (K : ℝ) * h ≤ x * (Real.log x)⁻¹ := by
    have hpow2 : (Real.log x) ^ 2 ≤ (Real.log x) ^ R := pow_le_pow_right₀ hlogx_ge1 hR_ge2
    have hdiv1 : (K : ℝ) / (Real.log x) ^ R ≤ (Real.log x) / (Real.log x) ^ 2 :=
      div_le_div₀ hlogx_pos.le hlogx_ge_K (pow_pos hlogx_pos 2) hpow2
    have hdiv2 : (Real.log x) / (Real.log x) ^ 2 = (Real.log x)⁻¹ := by field_simp [hlogx_pos.ne']
    calc (K : ℝ) * h
      _ = x * ((K : ℝ) / (Real.log x) ^ R) := by dsimp only [h]; ring
      _ ≤ x * (Real.log x)⁻¹ := mul_le_mul_of_nonneg_left (hdiv1.trans_eq hdiv2) hx_pos.le
  let T : ℝ := Real.exp (κ * S)
  let η : ℝ := min (ρ₀ / 2) (c_L / Real.log (2 * T + 3))
  let δ : ℝ := η / 2
  have hlog4 : Real.log 4 ≤ κ * S := by
    have h1 : Real.log 4 / κ ≤ S :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans hS_ge_S0
    exact ((div_le_iff₀ hκ_pos).mp h1).trans_eq (mul_comm S κ)
  have hT_ge4 : 4 ≤ T := by
    calc (4 : ℝ)
      _ = Real.exp (Real.log 4) := (Real.exp_log (by norm_num)).symm
      _ ≤ Real.exp (κ * S) := Real.exp_le_exp.mpr hlog4
  have hlogT_le : Real.log (2 * T + 3) ≤ 2 * κ * S := by
    have h1 : 2 * T + 3 ≤ 4 * T := by linarith
    have h2 : Real.log (2 * T + 3) ≤ Real.log (4 * T) := Real.log_le_log (by linarith) h1
    rw [Real.log_mul (by norm_num) (by linarith), Real.log_exp] at h2
    linarith
  have hlogT_ge : κ * S ≤ Real.log (2 * T + 3) := by
    calc κ * S
      _ = Real.log T := (Real.log_exp _).symm
      _ ≤ Real.log (2 * T + 3) := Real.log_le_log (by linarith) (by linarith)
  have hlogT_pos : 0 < Real.log (2 * T + 3) := Real.log_pos (by linarith)
  have hcL_le : c_L / Real.log (2 * T + 3) ≤ ρ₀ / 2 := by
    have h1 : c_L / ((ρ₀ / 2) * κ) ≤ S :=
      ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hS_ge_S0
    have h2 : c_L / (ρ₀ / 2) ≤ κ * S := by
      rw [div_le_iff₀ (by positivity)]
      have := (div_le_iff₀ (by positivity : 0 < (ρ₀ / 2) * κ)).mp h1
      linarith
    refine (div_le_iff₀ hlogT_pos).mpr ?_
    exact ((div_le_iff₀ (by positivity : 0 < ρ₀ / 2)).mp
      (h2.trans hlogT_ge)).trans_eq (mul_comm _ _)
  have hδ_ge : c_L / (4 * κ * S) ≤ δ := by
    dsimp only [δ, η]; rw [min_eq_right hcL_le]
    have hdiv : c_L / (2 * κ * S) ≤ c_L / Real.log (2 * T + 3) :=
      div_le_div_of_nonneg_left hcL_pos.le hlogT_pos hlogT_le
    calc c_L / (4 * κ * S)
      _ = (c_L / (2 * κ * S)) / 2 := by ring
      _ ≤ (c_L / Real.log (2 * T + 3)) / 2 := div_le_div_of_nonneg_right hdiv zero_le_two
  have hδ_exp : Real.exp (2 / δ) ≤ x := by
    rw [← Real.exp_log hx_pos]
    refine Real.exp_le_exp.mpr ?_
    have h1 : 8 * κ / c_L ≤ S :=
      ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
        (le_max_right _ _)))).trans hS_ge_S0
    have h2 : (8 * κ / c_L) * S ≤ S ^ 2 := by nlinarith
    have h3 : 2 / δ ≤ 2 / (c_L / (4 * κ * S)) :=
      div_le_div_of_nonneg_left zero_le_two (by positivity) hδ_ge
    have h4 : 2 / (c_L / (4 * κ * S)) = (8 * κ / c_L) * S := by field_simp; ring
    linarith [hlogx_eq_Ssq]
  let f₀ : ℝ → ℂ := cesaroSum K (rayClassModelArith L)
  let f₃ : ℝ → ℂ := fun y ↦
    (K.factorial : ℂ) * (y : ℂ) ^ ((K : ℂ) + 1) * Complex.hankelSingularityIntegral ρ₁ H_K w y
  let f₅ : ℝ → ℂ := fun y ↦
    (K.factorial : ℂ) * ∑ k ∈ Finset.range (N + 1),
      c_coeff k * ((y : ℂ) ^ (K + 1) * ((Real.log y : ℝ) : ℂ) ^ (w - 1 - (k : ℂ)))
  have hgrid : ∀ j ∈ Finset.range (K + 1), x ≤ x + (j : ℝ) * h ∧ x + (j : ℝ) * h ≤ 2 * x := by
    intro j hj
    have hj_le : j ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hKh_le_x : (K : ℝ) * h ≤ x :=
      hKh_le_div.trans (mul_le_of_le_one_right hx_pos.le (inv_le_one_of_one_le₀ hlogx_ge1))
    have hjh_le : (j : ℝ) * h ≤ (K : ℝ) * h :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj_le) hh_pos.le
    exact ⟨le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg j) hh_pos.le), by linarith⟩
  have hhK_inv : (h ^ K)⁻¹ * x ^ (K + 1) = x * (Real.log x) ^ (K * R) := by
    dsimp only [h]
    rw [div_pow, inv_div, ← pow_mul]
    field_simp [hx_pos.ne']
    ring
  have herr_si :
      ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊, rayClassModelArith L n -
          ((K.factorial : ℂ) * (h : ℂ) ^ K)⁻¹ * forwardDiff K h f₀ x‖ ≤
        C_si * x * (Real.log x) ^ (w.re - 2) := by
    rw [norm_sub_rev]
    exact hSI x hx_ge_exp2 hlogx_ge_K
  have herr_fd_exp :
      ‖((K.factorial : ℂ) * (h : ℂ) ^ K)⁻¹ * forwardDiff K h (fun y ↦ f₀ y - f₃ y) x‖ ≤
        C_pt * C_exp * x * (Real.log x) ^ (w.re - 2) := by
    let E : ℝ := (C_cp + C_cont) * x ^ (K + 1) * (Real.log x) ^ expPower * Real.exp (-κ * S)
    have hpt : ∀ j ∈ Finset.range (K + 1), ‖f₀ (x + (j : ℝ) * h) - f₃ (x + (j : ℝ) * h)‖ ≤ E := by
      intro j hj
      obtain ⟨hy_ge, hy_le⟩ := hgrid j hj
      set y : ℝ := x + (j : ℝ) * h
      let I_y : ℂ := ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        ∫ t in -T..T, LSeries (rayClassModelArith L) ((1 + (Real.log y)⁻¹ : ℝ) + t * I) *
          cesaroKernel K y ((1 + (Real.log y)⁻¹ : ℝ) + t * I)
      have h1 :
          ‖f₀ y - I_y‖ ≤ C_cp * x ^ (K + 1) * (Real.log x) ^ expPower * Real.exp (-κ * S) := by
        refine (hCP x y hx_ge_exp2 hy_ge hy_le).trans ?_
        have hexp : (Real.log x) ^ M_div ≤ (Real.log x) ^ expPower := by
          rw [← Real.rpow_natCast (Real.log x) M_div]
          exact Real.rpow_le_rpow_of_exponent_le hlogx_ge1 (le_max_left _ _)
        gcongr
      have h2 :
          ‖I_y - f₃ y‖ ≤ C_cont * x ^ (K + 1) * (Real.log x) ^ expPower * Real.exp (-κ * S) := by
        refine (hCont x y hx_ge_exp2 hy_ge hy_le hlog4 hcL_le hδ_exp).trans ?_
        have hexp : (Real.log x) ^ |w.re| ≤ (Real.log x) ^ expPower :=
          Real.rpow_le_rpow_of_exponent_le hlogx_ge1 (le_max_right _ _)
        gcongr
      calc ‖f₀ y - f₃ y‖
        _ = ‖(f₀ y - I_y) + (I_y - f₃ y)‖ := by ring_nf
        _ ≤ ‖f₀ y - I_y‖ + ‖I_y - f₃ y‖ := norm_add_le _ _
        _ ≤ E := by dsimp only [E]; linarith [h1, h2]
    have hexp_mul :
        (Real.log x) ^ (K * R) * (Real.log x) ^ expPower * Real.exp (-κ * S) ≤
          C_exp * (Real.log x) ^ (w.re - 2) := by
      rw [← Real.rpow_natCast (Real.log x) (K * R), ← Real.rpow_add hlogx_pos]
      exact hExp_bd x hx_ge_exp2
    refine (norm_inv_fac_pow_mul_forwardDiff_le K hh_pos (fun y ↦ f₀ y - f₃ y) x E hpt).trans ?_
    calc ((2 : ℝ) ^ K / (K.factorial : ℝ)) * (h ^ K)⁻¹ * E
      _ = C_pt * ((h ^ K)⁻¹ * x ^ (K + 1)) * (Real.log x) ^ expPower * Real.exp (-κ * S) := by
          dsimp only [C_pt, E]; ring
      _ = C_pt * x * ((Real.log x) ^ (K * R) * (Real.log x) ^ expPower * Real.exp (-κ * S)) := by
          rw [hhK_inv]; ring
      _ ≤ C_pt * x * (C_exp * (Real.log x) ^ (w.re - 2)) :=
          mul_le_mul_of_nonneg_left hexp_mul (by positivity)
      _ = C_pt * C_exp * x * (Real.log x) ^ (w.re - 2) := by ring
  have herr_fd_hk :
      ‖((K.factorial : ℂ) * (h : ℂ) ^ K)⁻¹ * forwardDiff K h (fun y ↦ f₃ y - f₅ y) x‖ ≤
        C_hk_tot * x * (Real.log x) ^ (w.re - 2) := by
    let E : ℝ := C_hk' * x ^ (K + 1) * (Real.log x) ^ (w.re - N - 2)
    have hpt : ∀ j ∈ Finset.range (K + 1), ‖f₃ (x + (j : ℝ) * h) - f₅ (x + (j : ℝ) * h)‖ ≤ E :=
      fun j hj ↦ hHK x (x + (j : ℝ) * h) hx_ge_exp2 hx_max_rho1 (hgrid j hj).1 (hgrid j hj).2
    have hlog_N :
        (Real.log x) ^ (K * R) * (Real.log x) ^ (w.re - N - 2) ≤ (Real.log x) ^ (w.re - 2) := by
      rw [← Real.rpow_natCast (Real.log x) (K * R), ← Real.rpow_add hlogx_pos]
      refine Real.rpow_le_rpow_of_exponent_le hlogx_ge1 ?_
      have hN_eq : (N : ℝ) = ((K * R : ℕ) : ℝ) + 1 := by simp [N]
      linarith
    refine (norm_inv_fac_pow_mul_forwardDiff_le K hh_pos (fun y ↦ f₃ y - f₅ y) x E hpt).trans ?_
    calc ((2 : ℝ) ^ K / (K.factorial : ℝ)) * (h ^ K)⁻¹ * E
      _ = C_hk_tot * ((h ^ K)⁻¹ * x ^ (K + 1)) * (Real.log x) ^ (w.re - N - 2) := by
          dsimp only [C_hk_tot, E]; ring
      _ = C_hk_tot * x * ((Real.log x) ^ (K * R) * (Real.log x) ^ (w.re - N - 2)) := by
          rw [hhK_inv]; ring
      _ ≤ C_hk_tot * x * (Real.log x) ^ (w.re - 2) :=
          mul_le_mul_of_nonneg_left hlog_N (by positivity)
  have herr_fd_f5 := hFD x h hx_ge_exp2 hh_pos hKh_le_div
  have hcombine :
      (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, rayClassModelArith L n) -
        rayClassModelLeadingConst L * (x : ℂ) * ((Real.log x : ℝ) : ℂ) ^ (w - 1) =
        (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, rayClassModelArith L n -
          ((K.factorial : ℂ) * (h : ℂ) ^ K)⁻¹ * forwardDiff K h f₀ x) +
        ((K.factorial : ℂ) * (h : ℂ) ^ K)⁻¹ * forwardDiff K h (fun y ↦ f₀ y - f₃ y) x +
        ((K.factorial : ℂ) * (h : ℂ) ^ K)⁻¹ * forwardDiff K h (fun y ↦ f₃ y - f₅ y) x +
        (((K.factorial : ℂ) * (h : ℂ) ^ K)⁻¹ * forwardDiff K h f₅ x -
          rayClassModelLeadingConst L * (x : ℂ) * ((Real.log x : ℝ) : ℂ) ^ (w - 1)) := by
    rw [forwardDiff_sub, forwardDiff_sub]
    ring
  rw [hcombine]
  calc ‖(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, rayClassModelArith L n -
          ((K.factorial : ℂ) * (h : ℂ) ^ K)⁻¹ * forwardDiff K h f₀ x) +
        ((K.factorial : ℂ) * (h : ℂ) ^ K)⁻¹ * forwardDiff K h (fun y ↦ f₀ y - f₃ y) x +
        ((K.factorial : ℂ) * (h : ℂ) ^ K)⁻¹ * forwardDiff K h (fun y ↦ f₃ y - f₅ y) x +
        (((K.factorial : ℂ) * (h : ℂ) ^ K)⁻¹ * forwardDiff K h f₅ x -
          rayClassModelLeadingConst L * (x : ℂ) * ((Real.log x : ℝ) : ℂ) ^ (w - 1))‖
    _ ≤ ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊, rayClassModelArith L n -
            ((K.factorial : ℂ) * (h : ℂ) ^ K)⁻¹ * forwardDiff K h f₀ x‖ +
          ‖((K.factorial : ℂ) * (h : ℂ) ^ K)⁻¹ * forwardDiff K h (fun y ↦ f₀ y - f₃ y) x‖ +
          ‖((K.factorial : ℂ) * (h : ℂ) ^ K)⁻¹ * forwardDiff K h (fun y ↦ f₃ y - f₅ y) x‖ +
          ‖((K.factorial : ℂ) * (h : ℂ) ^ K)⁻¹ * forwardDiff K h f₅ x -
            rayClassModelLeadingConst L * (x : ℂ) * ((Real.log x : ℝ) : ℂ) ^ (w - 1)‖ := by
        grw [norm_add_le, norm_add_le, norm_add_le]
    _ ≤ C_si * x * (Real.log x) ^ (w.re - 2) +
          C_pt * C_exp * x * (Real.log x) ^ (w.re - 2) +
          C_hk_tot * x * (Real.log x) ^ (w.re - 2) +
          C_fd * x * (Real.log x) ^ (w.re - 2) := by
        linarith [herr_si, herr_fd_exp, herr_fd_hk, herr_fd_f5]
    _ = C_tot * x * (Real.log x) ^ (w.re - 2) := by dsimp only [C_tot]; ring

/-! ### Full Selberg–Delange Asymptotic (`x ≥ 2`) -/

/-- **Selberg–Delange asymptotic for Brauer–Hecke model functions**: for every finite list
`L : List RayClassPowerFactor`, there exists `C > 0` such that for all `x ≥ 2`,
`‖∑_{1 ≤ n ≤ x} rayClassModelArith L n - c_L x (log x)^{w - 1}‖ ≤ C x (log x)^{Re(w) - 2}`. -/
theorem exists_norm_sum_Icc_rayClassModelArith_sub_le
    (L : List RayClassPowerFactor) :
    ∃ C > (0 : ℝ), ∀ x : ℝ, 2 ≤ x →
      ‖(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, rayClassModelArith L n) -
        rayClassModelLeadingConst L * (x : ℂ) *
          ((Real.log x : ℝ) : ℂ) ^ (rayClassModelExponent L - 1)‖ ≤
        C * x * (Real.log x) ^ ((rayClassModelExponent L).re - 2) := by
  obtain ⟨X₀, C_hi, hX₀_ge, hChi_pos, hhi⟩ :=
    exists_norm_sum_Icc_rayClassModelArith_sub_le_large L
  let w : ℂ := rayClassModelExponent L
  have hX₀_ge2 : 2 ≤ X₀ := (by linarith [Real.add_one_le_exp 2] : 2 ≤ Real.exp 2).trans hX₀_ge
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogX₀_pos : 0 < Real.log X₀ := hlog2_pos.trans_le (Real.log_le_log zero_lt_two hX₀_ge2)
  let B_sum : ℝ := ∑ n ∈ Finset.Icc 1 ⌊X₀⌋₊, ‖rayClassModelArith L n‖
  let B_main : ℝ := ‖rayClassModelLeadingConst L‖ * X₀ *
    max ((Real.log 2) ^ (w.re - 1)) ((Real.log X₀) ^ (w.re - 1))
  let B₀ : ℝ := B_sum + B_main
  let low : ℝ := 2 * min ((Real.log 2) ^ (w.re - 2)) ((Real.log X₀) ^ (w.re - 2))
  have hlow_pos : 0 < low :=
    mul_pos two_pos (lt_min (Real.rpow_pos_of_pos hlog2_pos _)
      (Real.rpow_pos_of_pos hlogX₀_pos _))
  have hB₀_nn : 0 ≤ B₀ := by
    have h1 : 0 ≤ B_sum := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    have h2 : 0 ≤ B_main := mul_nonneg (mul_nonneg (norm_nonneg _) (by linarith))
      (le_max_of_le_left (Real.rpow_nonneg hlog2_pos.le _))
    dsimp only [B₀]; linarith
  let C : ℝ := max C_hi (B₀ / low + 1)
  have hC_pos : 0 < C := hChi_pos.trans_le (le_max_left _ _)
  refine ⟨C, hC_pos, fun x hx ↦ ?_⟩
  rcases le_or_gt X₀ x with hx_hi | hx_lo
  · exact (hhi x hx_hi).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith))
      (Real.rpow_nonneg (Real.log_nonneg (by linarith)) _))
  · have hx_pos : 0 < x := by linarith
    have hlogx_pos : 0 < Real.log x := hlog2_pos.trans_le (Real.log_le_log zero_lt_two hx)
    have hlogx_le : Real.log x ≤ Real.log X₀ := Real.log_le_log hx_pos hx_lo.le
    have hlog2_le : Real.log 2 ≤ Real.log x := Real.log_le_log zero_lt_two hx
    have hsum_bd : ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊, rayClassModelArith L n‖ ≤ B_sum := by
      refine (norm_sum_le _ _).trans ?_
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ norm_nonneg _)
      intro n hn
      simp only [Finset.mem_Icc] at hn ⊢
      exact ⟨hn.1, hn.2.trans (Nat.floor_mono hx_lo.le)⟩
    have hlog_main_bd :
        (Real.log x) ^ (w.re - 1) ≤
          max ((Real.log 2) ^ (w.re - 1)) ((Real.log X₀) ^ (w.re - 1)) := by
      rcases le_total 0 (w.re - 1) with h | h
      · exact (Real.rpow_le_rpow hlogx_pos.le hlogx_le h).trans (le_max_right _ _)
      · exact (Real.rpow_le_rpow_of_nonpos hlog2_pos hlog2_le h).trans (le_max_left _ _)
    have hmain_bd :
        ‖rayClassModelLeadingConst L * (x : ℂ) * ((Real.log x : ℝ) : ℂ) ^ (w - 1)‖ ≤
          B_main := by
      rw [norm_mul, norm_mul, Complex.norm_of_nonneg hx_pos.le,
        Complex.norm_cpow_eq_rpow_re_of_pos hlogx_pos, sub_re, one_re]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hx_lo.le (norm_nonneg _)) hlog_main_bd
        (Real.rpow_nonneg hlogx_pos.le _) (by positivity)
    have hlow_bd : low ≤ x * (Real.log x) ^ (w.re - 2) := by
      have hlog_low :
          min ((Real.log 2) ^ (w.re - 2)) ((Real.log X₀) ^ (w.re - 2)) ≤
            (Real.log x) ^ (w.re - 2) := by
        rcases le_total 0 (w.re - 2) with h | h
        · exact (min_le_left _ _).trans (Real.rpow_le_rpow hlog2_pos.le hlog2_le h)
        · exact (min_le_right _ _).trans (Real.rpow_le_rpow_of_nonpos hlogx_pos hlogx_le h)
      exact mul_le_mul hx hlog_low (lt_min (Real.rpow_pos_of_pos hlog2_pos _)
        (Real.rpow_pos_of_pos hlogX₀_pos _)).le hx_pos.le
    have hC_ge : B₀ / low + 1 ≤ C := le_max_right _ _
    calc ‖(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, rayClassModelArith L n) -
            rayClassModelLeadingConst L * (x : ℂ) * ((Real.log x : ℝ) : ℂ) ^ (w - 1)‖
      _ ≤ ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊, rayClassModelArith L n‖ +
            ‖rayClassModelLeadingConst L * (x : ℂ) * ((Real.log x : ℝ) : ℂ) ^ (w - 1)‖ :=
          norm_sub_le _ _
      _ ≤ B₀ := add_le_add hsum_bd hmain_bd
      _ = (B₀ / low) * low := by field_simp [hlow_pos.ne']
      _ ≤ C * low := mul_le_mul_of_nonneg_right (by linarith) hlow_pos.le
      _ ≤ C * (x * (Real.log x) ^ (w.re - 2)) :=
          mul_le_mul_of_nonneg_left hlow_bd hC_pos.le
      _ = C * x * (Real.log x) ^ (w.re - 2) := by ring

end NumberTheory

end
