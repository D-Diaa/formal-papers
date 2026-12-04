module

public import PaperLib.Analysis.PDE.RarefactionWave.Burgers
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Scale-Invariant Decay Estimates for Smooth Burgers Rarefaction Waves

This module establishes universal pointwise and integral master bounds for damped Cauchy profile
weights, characteristic change-of-variables identities, scale-invariant $L^\infty$ and $L^r$
($1 \le r < \infty$) decay estimates for derivatives up to fourth order of
`PaperLib.PDE.smoothBurgersRarefaction`, and canonical `MeasureTheory.MemLp` memberships.

## Main declarations

* `PaperLib.PDE.cauchyProfileWeight_ratio_le`:
  pointwise $L^\infty$ master bound $(1 + y^2)^{-q\alpha} / (1 + A(1 + y^2)^{-q})^m \le
  (1 + A)^{-\min(\alpha, m)}$.
* `PaperLib.PDE.integrable_cauchyProfileWeight_ratio`,
  `PaperLib.PDE.exists_integral_cauchyProfileWeight_ratio_le`:
  universal $L^1$ master integral decay estimate $\int_{\mathbb{R}} (1 + y^2)^{-q\alpha} /
  (1 + A(1 + y^2)^{-q})^m\,dy \le C\,(1 + A)^{-(\alpha - 1/(2q))}$ for $q > 0$,
  $\alpha > 1/(2q)$, $m > \alpha - 1/(2q)$.
* `PaperLib.PDE.integrable_comp_mul_smoothBurgersCharMap_iff`,
  `PaperLib.PDE.integral_comp_mul_smoothBurgersCharMap`:
  change-of-variables identity along the characteristic map $x = x_0 + w_0(x_0)\,t$.
* `PaperLib.PDE.deriv_smoothBurgersRarefaction_x_le_inv_t`,
  `PaperLib.PDE.exists_abs_deriv_smoothBurgersRarefaction_x_le`,
  `PaperLib.PDE.exists_abs_deriv_smoothBurgersRarefaction_t_le`,
  `PaperLib.PDE.exists_abs_iteratedDeriv_two_smoothBurgersRarefaction_le`,
  `PaperLib.PDE.exists_abs_iteratedDeriv_three_smoothBurgersRarefaction_le`,
  `PaperLib.PDE.exists_abs_iteratedDeriv_four_smoothBurgersRarefaction_le`:
  scale-invariant $L^\infty$ decay bounds with constants $C(q)$ independent of
  $(\varepsilon, w_-, w_+, t)$.
* `PaperLib.PDE.integral_deriv_smoothBurgersRarefaction_x`,
  `PaperLib.PDE.exists_integral_rpow_deriv_smoothBurgersRarefaction_x_le`,
  `PaperLib.PDE.exists_integral_rpow_deriv_smoothBurgersRarefaction_t_le`,
  `PaperLib.PDE.exists_integral_rpow_iteratedDeriv_two_smoothBurgersRarefaction_le`,
  `PaperLib.PDE.exists_integral_rpow_iteratedDeriv_three_smoothBurgersRarefaction_le`,
  `PaperLib.PDE.exists_integral_rpow_iteratedDeriv_four_smoothBurgersRarefaction_le`:
  exact $L^1$ integral and scale-invariant $L^r$ ($1 \le r < \infty$) decay bounds with constants
  $C(q, r)$ independent of $(\varepsilon, w_-, w_+, t)$.
* `PaperLib.PDE.memLp_deriv_smoothBurgersRarefaction_x`,
  `PaperLib.PDE.memLp_deriv_smoothBurgersRarefaction_t`,
  `PaperLib.PDE.memLp_iteratedDeriv_two_smoothBurgersRarefaction`,
  `PaperLib.PDE.memLp_iteratedDeriv_three_smoothBurgersRarefaction`,
  `PaperLib.PDE.memLp_iteratedDeriv_four_smoothBurgersRarefaction` (and `top` variants):
  canonical `MemLp` membership in $L^r(\mathbb{R})$ ($1 \le r < \infty$) and $L^\infty(\mathbb{R})$.
-/

open Filter Set Topology MeasureTheory

namespace PaperLib.PDE

public section

/-! ### 1. Universal pointwise and integral master bounds -/

/-- Pointwise $L^\infty$ master bound for the damped Cauchy weight kernel:
for `q ≥ 0`, `α ≥ 0`, `m ≥ 0`, and `A ≥ 0`,
`(1 + y^2)^(-q * α) / (1 + A * (1 + y^2)^(-q))^m ≤ (1 + A)^(-min α m)`. -/
theorem cauchyProfileWeight_ratio_le {q α m A : ℝ}
    (hq : 0 ≤ q) (hα : 0 ≤ α) (hm : 0 ≤ m) (hA : 0 ≤ A) (y : ℝ) :
    (1 + y ^ 2) ^ (-q * α) / (1 + A * (1 + y ^ 2) ^ (-q)) ^ m ≤ (1 + A) ^ (-min α m) := by
  let u : ℝ := (1 + y ^ 2) ^ (-q)
  let s : ℝ := min α m
  have hu_pos : 0 < u := Real.rpow_pos_of_pos (by positivity) _
  have hu_le : u ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith [sq_nonneg y]) (by linarith)
  have hs_nn : 0 ≤ s := le_min hα hm
  have h1Au : 1 ≤ 1 + A * u := by linarith [mul_nonneg hA hu_pos.le]
  have hnum : (1 + y ^ 2) ^ (-q * α) ≤ u ^ s := by
    rw [Real.rpow_mul (by positivity)]
    exact Real.rpow_le_rpow_of_exponent_ge hu_pos hu_le (min_le_left α m)
  have hden : (1 + A * u) ^ s ≤ (1 + A * u) ^ m :=
    Real.rpow_le_rpow_of_exponent_le h1Au (min_le_right α m)
  have hratio : u ^ s / (1 + A * u) ^ s = (u⁻¹ + A) ^ (-s) := by
    rw [← Real.div_rpow hu_pos.le (by linarith), Real.rpow_neg (by positivity),
      ← Real.inv_rpow (by positivity)]
    congr 1; field_simp [hu_pos.ne']
  calc (1 + y ^ 2) ^ (-q * α) / (1 + A * u) ^ m
      ≤ u ^ s / (1 + A * u) ^ s :=
        div_le_div₀ (by positivity) hnum (Real.rpow_pos_of_pos (by linarith) _) hden
    _ = (u⁻¹ + A) ^ (-s) := hratio
    _ ≤ (1 + A) ^ (-s) := Real.rpow_le_rpow_of_nonpos (by linarith)
        (by linarith [(one_le_inv₀ hu_pos).mpr hu_le]) (neg_nonpos.mpr hs_nn)

/-- Integrability of `(1 + y^2)^(-q * α) / (1 + A * (1 + y^2)^(-q))^m` on `ℝ` for `q > 0`,
`α > 1 / (2 * q)`, `m ≥ 0`, `A ≥ 0`. -/
theorem integrable_cauchyProfileWeight_ratio {q α m A : ℝ}
    (hq : 0 < q) (hα : 1 / (2 * q) < α) (hm : 0 ≤ m) (hA : 0 ≤ A) :
    Integrable (fun y : ℝ ↦ (1 + y ^ 2) ^ (-q * α) / (1 + A * (1 + y ^ 2) ^ (-q)) ^ m) := by
  have hint : Integrable (cauchyProfileWeight (q * α)) :=
    integrable_cauchyProfileWeight (by
      have := (div_lt_iff₀ (show 0 < 2 * q by positivity)).mp hα; linarith)
  have h1sq : ∀ y : ℝ, (0 : ℝ) < 1 + y ^ 2 := fun y ↦ by positivity
  have hden_pos : ∀ y : ℝ, (0 : ℝ) < 1 + A * (1 + y ^ 2) ^ (-q) := fun y ↦ by
    have : 0 ≤ A * (1 + y ^ 2) ^ (-q) := mul_nonneg hA (Real.rpow_pos_of_pos (h1sq y) _).le
    linarith
  have hcont : Continuous
      (fun y : ℝ ↦ (1 + y ^ 2) ^ (-q * α) / (1 + A * (1 + y ^ 2) ^ (-q)) ^ m) := by
    have hc1 : Continuous (fun y : ℝ ↦ (1 + y ^ 2) ^ (-q * α)) :=
      (continuous_const.add (continuous_pow 2)).rpow_const fun y ↦ Or.inl (h1sq y).ne'
    have hc2 : Continuous (fun y : ℝ ↦ (1 + A * (1 + y ^ 2) ^ (-q)) ^ m) :=
      (continuous_const.add (continuous_const.mul
        ((continuous_const.add (continuous_pow 2)).rpow_const fun y ↦ Or.inl (h1sq y).ne'))
      ).rpow_const fun y ↦ Or.inl (hden_pos y).ne'
    exact hc1.div hc2 fun y ↦ (Real.rpow_pos_of_pos (hden_pos y) m).ne'
  refine hint.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun y ↦ ?_)
  have h1le : 1 ≤ 1 + A * (1 + y ^ 2) ^ (-q) := by
    have : 0 ≤ A * (1 + y ^ 2) ^ (-q) := mul_nonneg hA (Real.rpow_pos_of_pos (h1sq y) _).le
    linarith
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), cauchyProfileWeight_def, neg_mul]
  exact div_le_self (by positivity) (Real.one_le_rpow h1le hm)

/-- Universal $L^1$ master integral bound: for `q > 0`, `α > 1 / (2 * q)`, and
`m > α - 1 / (2 * q)` (with `m ≥ 0`), there exists `C > 0` depending only on `(q, α, m)` such that
`∫ y : ℝ, (1 + y^2)^(-q * α) / (1 + A * (1 + y^2)^(-q))^m ≤ C * (1 + A)^(-(α - 1 / (2 * q)))`
for every `A ≥ 0`. -/
theorem exists_integral_cauchyProfileWeight_ratio_le {q α m : ℝ}
    (hq : 0 < q) (hα : 1 / (2 * q) < α) (hm0 : 0 ≤ m) (hm : α - 1 / (2 * q) < m) :
    ∃ C > 0, ∀ A ≥ 0,
      ∫ y : ℝ, (1 + y ^ 2) ^ (-q * α) / (1 + A * (1 + y ^ 2) ^ (-q)) ^ m ≤
        C * (1 + A) ^ (-(α - 1 / (2 * q))) := by
  have h2q : 0 < 2 * q := by positivity
  have hqα : 1 / 2 < q * α := by have := (div_lt_iff₀ h2q).mp hα; linarith
  have hγ_pos : 0 < α - 1 / (2 * q) := by linarith
  have h2α : 1 < 2 * q * α := by linarith
  have h2m_sub : 0 < 1 - 2 * q * (α - m) := by
    have := mul_lt_mul_of_pos_left (show α - m < 1 / (2 * q) by linarith) h2q
    rw [mul_one_div_cancel h2q.ne'] at this; linarith
  let I₀ : ℝ := ∫ y : ℝ, cauchyProfileWeight (q * α) y
  have hI₀_nn : 0 ≤ I₀ := integral_nonneg fun y ↦ (cauchyProfileWeight_pos _ y).le
  let K₁ : ℝ := 2 ^ (q * m) + 2 ^ (q * m) / (1 - 2 * q * (α - m)) + 1 / (2 * q * α - 1)
  let C : ℝ := max (2 ^ (α - 1 / (2 * q)) * (I₀ + 1)) (2 ^ (α - 1 / (2 * q)) * (2 * K₁))
  refine ⟨C, lt_of_lt_of_le (by positivity) (le_max_left _ _), fun A hA ↦ ?_⟩
  by_cases hA1 : A ≤ 1
  · have hleI₀ : ∫ y : ℝ, (1 + y ^ 2) ^ (-q * α) / (1 + A * (1 + y ^ 2) ^ (-q)) ^ m ≤ I₀ := by
      refine integral_mono (integrable_cauchyProfileWeight_ratio hq hα hm0 hA)
        (integrable_cauchyProfileWeight hqα) fun y ↦ ?_
      have h1le : 1 ≤ 1 + A * (1 + y ^ 2) ^ (-q) := by
        have : 0 ≤ A * (1 + y ^ 2) ^ (-q) :=
          mul_nonneg hA (Real.rpow_pos_of_pos (by positivity) _).le
        linarith
      rw [cauchyProfileWeight_def, neg_mul]
      exact div_le_self (by positivity) (Real.one_le_rpow h1le hm0)
    have hpow : (2 : ℝ) ^ (-(α - 1 / (2 * q))) ≤ (1 + A) ^ (-(α - 1 / (2 * q))) :=
      Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by linarith)
    have h2inv : (2 : ℝ) ^ (α - 1 / (2 * q)) * (2 : ℝ) ^ (-(α - 1 / (2 * q))) = 1 := by
      rw [← Real.rpow_add zero_lt_two, add_neg_cancel, Real.rpow_zero]
    calc ∫ y : ℝ, (1 + y ^ 2) ^ (-q * α) / (1 + A * (1 + y ^ 2) ^ (-q)) ^ m
        ≤ I₀ + 1 := by linarith
      _ = (2 ^ (α - 1 / (2 * q)) * (I₀ + 1)) * 2 ^ (-(α - 1 / (2 * q))) := by
          rw [mul_right_comm, h2inv, one_mul]
      _ ≤ C * (1 + A) ^ (-(α - 1 / (2 * q))) :=
          mul_le_mul (le_max_left _ _) hpow (by positivity) (by positivity)
  · push Not at hA1
    have hApos : 0 < A := by linarith
    let R : ℝ := A ^ (1 / (2 * q))
    have hRpos : 0 < R := Real.rpow_pos_of_pos hApos _
    have hR1 : 1 ≤ R := Real.one_le_rpow hA1.le (by positivity)
    let f : ℝ → ℝ := fun y ↦ (1 + y ^ 2) ^ (-q * α) / (1 + A * (1 + y ^ 2) ^ (-q)) ^ m
    have hint_f : Integrable f := integrable_cauchyProfileWeight_ratio hq hα hm0 hA
    have hsym : ∫ y : ℝ, f y = 2 * ∫ y in Ioi (0 : ℝ), f y := by
      have hunion : (∫ y in Iic (0 : ℝ), f y) + (∫ y in Ioi (0 : ℝ), f y) = ∫ y : ℝ, f y := by
        rw [← setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
          hint_f.integrableOn hint_f.integrableOn, Iic_union_Ioi, setIntegral_univ]
      have hIic : ∫ y in Iic (0 : ℝ), f y = ∫ y in Ioi (0 : ℝ), f y := by
        have h := integral_comp_neg_Ioi (0 : ℝ) f
        simp only [neg_zero, show ∀ y : ℝ, f (-y) = f y from fun y ↦ by simp [f]] at h
        exact h.symm
      linarith
    have hsplit : ∫ y in Ioi (0 : ℝ), f y =
        (∫ y in Ioc (0 : ℝ) 1, f y) + (∫ y in Ioc (1 : ℝ) R, f y) + ∫ y in Ioi R, f y := by
      have h1 : ∫ y in Ioi (0 : ℝ), f y =
          (∫ y in Ioc (0 : ℝ) R, f y) + ∫ y in Ioi R, f y := by
        rw [← setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
          hint_f.integrableOn hint_f.integrableOn, Ioc_union_Ioi_eq_Ioi hRpos.le]
      have h2 : ∫ y in Ioc (0 : ℝ) R, f y =
          (∫ y in Ioc (0 : ℝ) 1, f y) + ∫ y in Ioc (1 : ℝ) R, f y := by
        rw [← setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
          hint_f.integrableOn hint_f.integrableOn, Ioc_union_Ioc_eq_Ioc zero_le_one hR1]
      linarith
    have hstep1 : ∀ y : ℝ, f y ≤ A ^ (-m) * (1 + y ^ 2) ^ (-q * (α - m)) := fun y ↦ by
      have hden : (A * (1 + y ^ 2) ^ (-q)) ^ m ≤ (1 + A * (1 + y ^ 2) ^ (-q)) ^ m :=
        Real.rpow_le_rpow (by positivity) (by linarith) hm0
      calc f y ≤ (1 + y ^ 2) ^ (-q * α) / (A * (1 + y ^ 2) ^ (-q)) ^ m :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hden
        _ = A ^ (-m) * (1 + y ^ 2) ^ (-q * (α - m)) := by
            rw [Real.mul_rpow hApos.le (by positivity), ← Real.rpow_mul (by positivity),
              div_eq_mul_inv, mul_inv, ← Real.rpow_neg hApos.le,
              ← Real.rpow_neg (by positivity), mul_left_comm, ← Real.rpow_add (by positivity)]
            congr 2; ring
    -- Region 1: (0, 1]
    have hreg1 : ∫ y in Ioc (0 : ℝ) 1, f y ≤ 2 ^ (q * m) * A ^ (-(α - 1 / (2 * q))) := by
      have hbd : ∀ y ∈ Ioc (0 : ℝ) 1, f y ≤ 2 ^ (q * m) * A ^ (-m) := fun y hy ↦ by
        have h1 : (1 + y ^ 2) ^ (-q * (α - m)) ≤ 2 ^ (q * m) := by
          have h2 : (1 + y ^ 2) ^ (-q * α) ≤ 1 :=
            Real.rpow_le_one_of_one_le_of_nonpos (by linarith [sq_nonneg y]) (by nlinarith)
          have h3 : (1 + y ^ 2) ^ (q * m) ≤ 2 ^ (q * m) :=
            Real.rpow_le_rpow (by positivity) (by nlinarith [hy.1, hy.2]) (by positivity)
          rw [show -q * (α - m) = -q * α + q * m by ring, Real.rpow_add (by positivity)]
          nlinarith [Real.rpow_pos_of_pos (show (0 : ℝ) < 1 + y ^ 2 by positivity) (q * m)]
        calc f y ≤ A ^ (-m) * (1 + y ^ 2) ^ (-q * (α - m)) := hstep1 y
          _ ≤ A ^ (-m) * 2 ^ (q * m) := mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = 2 ^ (q * m) * A ^ (-m) := by ring
      have hint1 : ∫ y in Ioc (0 : ℝ) 1, f y ≤ 2 ^ (q * m) * A ^ (-m) := by
        rw [← show ∫ _ in Ioc (0 : ℝ) 1, 2 ^ (q * m) * A ^ (-m) = 2 ^ (q * m) * A ^ (-m) by simp]
        exact setIntegral_mono_on hint_f.integrableOn (integrableOn_const (by simp))
          measurableSet_Ioc hbd
      have hApow : A ^ (-m) ≤ A ^ (-(α - 1 / (2 * q))) :=
        Real.rpow_le_rpow_of_exponent_le hA1.le (by linarith)
      exact hint1.trans (mul_le_mul_of_nonneg_left hApow (by positivity))
    -- Region 2: (1, R]
    have hreg2 : ∫ y in Ioc (1 : ℝ) R, f y ≤
        (2 ^ (q * m) / (1 - 2 * q * (α - m))) * A ^ (-(α - 1 / (2 * q))) := by
      have hbd : ∀ y ∈ Ioc (1 : ℝ) R,
          f y ≤ (2 ^ (q * m) * A ^ (-m)) * y ^ (-(2 * q * (α - m))) := fun y hy ↦ by
        have hy1 : 1 < y := hy.1
        have hy2 : y ^ (-(2 * q * (α - m))) = (y ^ 2) ^ (-q * (α - m)) := by
          rw [← Real.rpow_natCast y 2, ← Real.rpow_mul (by linarith)]; push_cast; ring_nf
        have hcomp : (1 + y ^ 2) ^ (-q * (α - m)) ≤ 2 ^ (q * m) * (y ^ 2) ^ (-q * (α - m)) := by
          rw [show -q * (α - m) = -q * α + q * m by ring,
            Real.rpow_add (by positivity), Real.rpow_add (by positivity)]
          have h1 : (1 + y ^ 2) ^ (-q * α) ≤ (y ^ 2) ^ (-q * α) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by nlinarith)
          have h2 : (1 + y ^ 2) ^ (q * m) ≤ 2 ^ (q * m) * (y ^ 2) ^ (q * m) := by
            rw [← Real.mul_rpow zero_le_two (sq_nonneg y)]
            exact Real.rpow_le_rpow (by positivity) (by nlinarith) (by positivity)
          have hmul := mul_le_mul h1 h2 (by positivity) (by positivity)
          linarith
        calc f y ≤ A ^ (-m) * (1 + y ^ 2) ^ (-q * (α - m)) := hstep1 y
          _ ≤ A ^ (-m) * (2 ^ (q * m) * y ^ (-(2 * q * (α - m)))) := by
              rw [hy2]; exact mul_le_mul_of_nonneg_left hcomp (by positivity)
          _ = (2 ^ (q * m) * A ^ (-m)) * y ^ (-(2 * q * (α - m))) := by ring
      have hpow_int : ∫ y in Ioc (1 : ℝ) R, y ^ (-(2 * q * (α - m))) ≤
          R ^ (1 - 2 * q * (α - m)) / (1 - 2 * q * (α - m)) := by
        rw [← intervalIntegral.integral_of_le hR1,
          integral_rpow (Or.inr ⟨by linarith, fun h ↦ by
            rw [uIcc_of_le hR1] at h; linarith [h.1]⟩)]
        rw [show -(2 * q * (α - m)) + 1 = 1 - 2 * q * (α - m) by ring, Real.one_rpow]
        have : 0 ≤ (1 : ℝ) / (1 - 2 * q * (α - m)) := by positivity
        linarith [sub_div (R ^ (1 - 2 * q * (α - m))) 1 (1 - 2 * q * (α - m))]
      have hRpow : A ^ (-m) * R ^ (1 - 2 * q * (α - m)) = A ^ (-(α - 1 / (2 * q))) := by
        dsimp [R]
        rw [← Real.rpow_mul hApos.le, ← Real.rpow_add hApos]
        congr 1; field_simp [hq.ne']; ring
      have hint_y : IntegrableOn (fun y : ℝ ↦ y ^ (-(2 * q * (α - m)))) (Ioc 1 R) :=
        ((continuousOn_id.rpow_const fun y hy ↦
          Or.inl (show (id y : ℝ) ≠ 0 by dsimp; linarith [hy.1])).integrableOn_Icc).mono_set
          Ioc_subset_Icc_self
      calc ∫ y in Ioc (1 : ℝ) R, f y
          ≤ ∫ y in Ioc (1 : ℝ) R, (2 ^ (q * m) * A ^ (-m)) * y ^ (-(2 * q * (α - m))) :=
            setIntegral_mono_on hint_f.integrableOn (hint_y.const_mul _) measurableSet_Ioc hbd
        _ = (2 ^ (q * m) * A ^ (-m)) * ∫ y in Ioc (1 : ℝ) R, y ^ (-(2 * q * (α - m))) :=
            integral_const_mul _ _
        _ ≤ (2 ^ (q * m) * A ^ (-m)) * (R ^ (1 - 2 * q * (α - m)) / (1 - 2 * q * (α - m))) :=
            mul_le_mul_of_nonneg_left hpow_int (by positivity)
        _ = (2 ^ (q * m) / (1 - 2 * q * (α - m))) * (A ^ (-m) * R ^ (1 - 2 * q * (α - m))) := by
            ring
        _ = (2 ^ (q * m) / (1 - 2 * q * (α - m))) * A ^ (-(α - 1 / (2 * q))) := by rw [hRpow]
    -- Region 3: (R, ∞)
    have hreg3 : ∫ y in Ioi R, f y ≤ (1 / (2 * q * α - 1)) * A ^ (-(α - 1 / (2 * q))) := by
      have hbd : ∀ y ∈ Ioi R, f y ≤ y ^ (-(2 * q * α)) := fun y hy ↦ by
        have hypos : 0 < y := lt_trans hRpos hy
        have h1le : 1 ≤ 1 + A * (1 + y ^ 2) ^ (-q) := by
          have : 0 ≤ A * (1 + y ^ 2) ^ (-q) :=
            mul_nonneg hA (Real.rpow_pos_of_pos (by positivity) _).le
          linarith
        have h1 : f y ≤ (1 + y ^ 2) ^ (-q * α) :=
          div_le_self (by positivity) (Real.one_le_rpow h1le hm0)
        have h2 : (1 + y ^ 2) ^ (-q * α) ≤ (y ^ 2) ^ (-q * α) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by nlinarith)
        have h3 : (y ^ 2) ^ (-q * α) = y ^ (-(2 * q * α)) := by
          rw [← Real.rpow_natCast y 2, ← Real.rpow_mul hypos.le]; push_cast; ring_nf
        exact h1.trans (h2.trans_eq h3)
      have hval : ∫ y in Ioi R, y ^ (-(2 * q * α)) =
          (1 / (2 * q * α - 1)) * A ^ (-(α - 1 / (2 * q))) := by
        rw [integral_Ioi_rpow_of_lt (by linarith) hRpos]
        have hRpow : R ^ (-(2 * q * α) + 1) = A ^ (-(α - 1 / (2 * q))) := by
          dsimp [R]; rw [← Real.rpow_mul hApos.le]; congr 1; field_simp [hq.ne']; ring
        rw [hRpow, show -(2 * q * α) + 1 = -(2 * q * α - 1) by ring, div_neg]
        ring
      exact (setIntegral_mono_on hint_f.integrableOn
        (integrableOn_Ioi_rpow_of_lt (by linarith) hRpos) measurableSet_Ioi hbd).trans_eq hval
    have hsum : ∫ y : ℝ, f y ≤ (2 * K₁) * A ^ (-(α - 1 / (2 * q))) := by
      rw [hsym, hsplit]; dsimp [K₁]; linarith
    have hA_cmp : A ^ (-(α - 1 / (2 * q))) ≤
        2 ^ (α - 1 / (2 * q)) * (1 + A) ^ (-(α - 1 / (2 * q))) := by
      have h1 : (2 * A) ^ (-(α - 1 / (2 * q))) ≤ (1 + A) ^ (-(α - 1 / (2 * q))) :=
        Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by linarith)
      rw [Real.mul_rpow zero_le_two hApos.le] at h1
      have h2inv : (2 : ℝ) ^ (α - 1 / (2 * q)) * (2 : ℝ) ^ (-(α - 1 / (2 * q))) = 1 := by
        rw [← Real.rpow_add zero_lt_two, add_neg_cancel, Real.rpow_zero]
      calc A ^ (-(α - 1 / (2 * q)))
          = 2 ^ (α - 1 / (2 * q)) * (2 ^ (-(α - 1 / (2 * q))) * A ^ (-(α - 1 / (2 * q)))) := by
            rw [← mul_assoc, h2inv, one_mul]
        _ ≤ 2 ^ (α - 1 / (2 * q)) * (1 + A) ^ (-(α - 1 / (2 * q))) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
    calc ∫ y : ℝ, f y
        ≤ (2 * K₁) * A ^ (-(α - 1 / (2 * q))) := hsum
      _ ≤ (2 * K₁) * (2 ^ (α - 1 / (2 * q)) * (1 + A) ^ (-(α - 1 / (2 * q)))) :=
          mul_le_mul_of_nonneg_left hA_cmp (by positivity)
      _ = (2 ^ (α - 1 / (2 * q)) * (2 * K₁)) * (1 + A) ^ (-(α - 1 / (2 * q))) := by ring
      _ ≤ C * (1 + A) ^ (-(α - 1 / (2 * q))) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

/-! ### 2. Change of variables along characteristics -/

private lemma charScaledForward_spec {q ε wMinus wPlus t : ℝ}
    (hq : 1 / 2 < q) (hε : 0 < ε) (hw : wMinus < wPlus) (ht : 0 ≤ t) :
    let φ : ℝ → ℝ := fun y ↦ y / ε + smoothBurgersInit q ε wMinus wPlus (y / ε) * t
    let A : ℝ := ε * ((wPlus - wMinus) / 2) * cauchyProfileNormConst q * t
    (φ '' univ = univ) ∧
    InjOn φ univ ∧
    (∀ y : ℝ, HasDerivWithinAt φ (ε⁻¹ * (1 + A * cauchyProfileWeight q y)) univ y) ∧
    (∀ y : ℝ, ε * smoothBurgersCharMap q ε wMinus wPlus t (φ y) = y) := by
  intro φ A
  have hφ_eq : ∀ y : ℝ, ε * smoothBurgersCharMap q ε wMinus wPlus t (φ y) = y := fun y ↦ by
    dsimp [φ]; rw [smoothBurgersCharMap_apply_forward hq hε hw ht (y / ε)]; field_simp [hε.ne']
  have hsurj : φ '' univ = univ := eq_univ_iff_forall.mpr fun x ↦
    ⟨ε * smoothBurgersCharMap q ε wMinus wPlus t x, trivial, by
      dsimp [φ]; rw [mul_div_cancel_left₀ _ hε.ne']; exact smoothBurgersCharMap_spec hq hε hw ht x⟩
  have hinj : InjOn φ univ := fun y₁ _ y₂ _ h ↦ by
    have := congrArg (fun x ↦ ε * smoothBurgersCharMap q ε wMinus wPlus t x) h
    rwa [hφ_eq y₁, hφ_eq y₂] at this
  have hderiv : ∀ y : ℝ, HasDerivWithinAt φ (ε⁻¹ * (1 + A * cauchyProfileWeight q y)) univ y := by
    intro y
    have hdiv : HasDerivAt (fun u : ℝ ↦ u / ε) ε⁻¹ y := by
      simpa using (hasDerivAt_id y).div_const ε
    have hw0 := (hasDerivAt_smoothBurgersInit q ε wMinus wPlus (y / ε)).comp y hdiv
    refine (hdiv.add (hw0.mul_const t)).hasDerivWithinAt.congr_deriv ?_
    rw [mul_div_cancel₀ y hε.ne']; dsimp [A]; field_simp [hε.ne']
  exact ⟨hsurj, hinj, hderiv, hφ_eq⟩

/-- Integrability change-of-variables equivalence along `x ↦ ε * x₀(t, x)`. -/
theorem integrable_comp_mul_smoothBurgersCharMap_iff {q ε wMinus wPlus t : ℝ}
    (hq : 1 / 2 < q) (hε : 0 < ε) (hw : wMinus < wPlus) (ht : 0 ≤ t) (F : ℝ → ℝ) :
    Integrable (fun x : ℝ ↦ F (ε * smoothBurgersCharMap q ε wMinus wPlus t x)) ↔
      Integrable (fun y : ℝ ↦
        (1 + ε * ((wPlus - wMinus) / 2) * cauchyProfileNormConst q * t *
          cauchyProfileWeight q y) * F y) := by
  obtain ⟨hsurj, hinj, hderiv, hφ_eq⟩ := charScaledForward_spec hq hε hw ht
  have hiff := integrableOn_image_iff_integrableOn_abs_deriv_smul MeasurableSet.univ
    (fun y _ ↦ hderiv y) hinj (fun x ↦ F (ε * smoothBurgersCharMap q ε wMinus wPlus t x))
  rw [hsurj, integrableOn_univ, integrableOn_univ] at hiff
  have hEq : (fun y : ℝ ↦ |ε⁻¹ * (1 + ε * ((wPlus - wMinus) / 2) * cauchyProfileNormConst q * t *
      cauchyProfileWeight q y)| •
      F (ε * smoothBurgersCharMap q ε wMinus wPlus t
        (y / ε + smoothBurgersInit q ε wMinus wPlus (y / ε) * t))) =
      fun y : ℝ ↦ ε⁻¹ * ((1 + ε * ((wPlus - wMinus) / 2) * cauchyProfileNormConst q * t *
        cauchyProfileWeight q y) * F y) := funext fun y ↦ by
    have hpos : 0 < ε⁻¹ * (1 + ε * ((wPlus - wMinus) / 2) * cauchyProfileNormConst q * t *
        cauchyProfileWeight q y) := by
      have := cauchyProfileNormConst_pos hq; have := cauchyProfileWeight_pos q y
      have : 0 < (wPlus - wMinus) / 2 := by linarith
      positivity
    rw [smul_eq_mul, abs_of_pos hpos, hφ_eq y, mul_assoc]
  rw [hiff, hEq, integrable_const_mul_iff (isUnit_iff_ne_zero.mpr (inv_ne_zero hε.ne'))]

/-- Exact change-of-variables integral identity along `x ↦ ε * x₀(t, x)`:
`∫ x : ℝ, F (ε * x₀(t, x)) = ε⁻¹ * ∫ y : ℝ, F y * (1 + A * g_q(y))`. -/
theorem integral_comp_mul_smoothBurgersCharMap {q ε wMinus wPlus t : ℝ}
    (hq : 1 / 2 < q) (hε : 0 < ε) (hw : wMinus < wPlus) (ht : 0 ≤ t) (F : ℝ → ℝ) :
    ∫ x : ℝ, F (ε * smoothBurgersCharMap q ε wMinus wPlus t x) =
      ε⁻¹ * ∫ y : ℝ, F y *
        (1 + ε * ((wPlus - wMinus) / 2) * cauchyProfileNormConst q * t *
          cauchyProfileWeight q y) := by
  obtain ⟨hsurj, hinj, hderiv, hφ_eq⟩ := charScaledForward_spec hq hε hw ht
  have heq := integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
    (fun y _ ↦ hderiv y) hinj (fun x ↦ F (ε * smoothBurgersCharMap q ε wMinus wPlus t x))
  rw [hsurj, setIntegral_univ, setIntegral_univ] at heq
  rw [heq, ← integral_const_mul]
  congr 1; ext y
  have hpos : 0 < ε⁻¹ * (1 + ε * ((wPlus - wMinus) / 2) * cauchyProfileNormConst q * t *
      cauchyProfileWeight q y) := by
    have := cauchyProfileNormConst_pos hq; have := cauchyProfileWeight_pos q y
    have : 0 < (wPlus - wMinus) / 2 := by linarith
    positivity
  rw [smul_eq_mul, abs_of_pos hpos, hφ_eq y]; ring

/-! ### 3. Pointwise derivative kernel bounds for `g_q` and `∂_x^k w` -/

private lemma abs_y_le_sqrt_one_add_sq (y : ℝ) : |y| ≤ (1 + y ^ 2) ^ ((1 : ℝ) / 2) := by
  have h1 : |y| ^ 2 ≤ 1 + y ^ 2 := by rw [sq_abs]; linarith
  have h2 := Real.rpow_le_rpow (sq_nonneg |y|) h1 (show (0 : ℝ) ≤ 1 / 2 by norm_num)
  rwa [← Real.rpow_natCast |y| 2, ← Real.rpow_mul (abs_nonneg y),
    show ((2 : ℕ) : ℝ) * ((1 : ℝ) / 2) = 1 by norm_num, Real.rpow_one] at h2

private lemma abs_deriv_cauchyProfileWeight_le {q : ℝ} (hq : 0 < q) (y : ℝ) :
    |deriv (cauchyProfileWeight q) y| ≤ 2 * q * (1 + y ^ 2) ^ (-q - 1 / 2) := by
  rw [(hasDerivAt_cauchyProfileWeight q y).deriv, abs_mul, abs_mul, abs_mul, abs_neg,
    abs_of_pos zero_lt_two, abs_of_pos hq, abs_of_pos (Real.rpow_pos_of_pos (by positivity) _)]
  calc 2 * q * |y| * (1 + y ^ 2) ^ (-q - 1)
      ≤ 2 * q * (1 + y ^ 2) ^ ((1 : ℝ) / 2) * (1 + y ^ 2) ^ (-q - 1) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (abs_y_le_sqrt_one_add_sq y) (by positivity)) (by positivity)
    _ = 2 * q * (1 + y ^ 2) ^ (-q - 1 / 2) := by
        rw [mul_assoc, ← Real.rpow_add (by positivity)]; congr 2; ring

private lemma abs_iteratedDeriv_two_cauchyProfileWeight_le {q : ℝ} (hq : 0 < q) (y : ℝ) :
    |iteratedDeriv 2 (cauchyProfileWeight q) y| ≤
      (2 * q + 4 * q * (q + 1)) * (1 + y ^ 2) ^ (-q - 1) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one, (hasDerivAt_deriv_cauchyProfileWeight q y).deriv]
  have hy2 : y ^ 2 * (1 + y ^ 2) ^ (-q - 2) ≤ (1 + y ^ 2) ^ (-q - 1) := by
    calc y ^ 2 * (1 + y ^ 2) ^ (-q - 2)
        ≤ (1 + y ^ 2) * (1 + y ^ 2) ^ (-q - 2) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = (1 + y ^ 2) ^ (1 : ℝ) * (1 + y ^ 2) ^ (-q - 2) := by rw [Real.rpow_one]
      _ = (1 + y ^ 2) ^ (-q - 1) := by rw [← Real.rpow_add (by positivity)]; congr 1; ring
  have h1 : |-2 * q * (1 + y ^ 2) ^ (-q - 1)| = 2 * q * (1 + y ^ 2) ^ (-q - 1) := by
    rw [abs_mul, abs_mul, abs_neg, abs_of_pos zero_lt_two, abs_of_pos hq,
      abs_of_pos (Real.rpow_pos_of_pos (by positivity) _)]
  have h2 : |4 * q * (q + 1) * y ^ 2 * (1 + y ^ 2) ^ (-q - 2)| =
      4 * q * (q + 1) * (y ^ 2 * (1 + y ^ 2) ^ (-q - 2)) := by
    rw [abs_of_nonneg (by positivity)]; ring
  calc |-2 * q * (1 + y ^ 2) ^ (-q - 1) + 4 * q * (q + 1) * y ^ 2 * (1 + y ^ 2) ^ (-q - 2)|
      ≤ |-2 * q * (1 + y ^ 2) ^ (-q - 1)| + |4 * q * (q + 1) * y ^ 2 * (1 + y ^ 2) ^ (-q - 2)| :=
        abs_add_le _ _
    _ = 2 * q * (1 + y ^ 2) ^ (-q - 1) + 4 * q * (q + 1) * (y ^ 2 * (1 + y ^ 2) ^ (-q - 2)) := by
        rw [h1, h2]
    _ ≤ 2 * q * (1 + y ^ 2) ^ (-q - 1) + 4 * q * (q + 1) * (1 + y ^ 2) ^ (-q - 1) := by
        gcongr
    _ = (2 * q + 4 * q * (q + 1)) * (1 + y ^ 2) ^ (-q - 1) := by ring

private lemma abs_iteratedDeriv_three_cauchyProfileWeight_le {q : ℝ} (hq : 0 < q) (y : ℝ) :
    |iteratedDeriv 3 (cauchyProfileWeight q) y| ≤
      (12 * q * (q + 1) + 8 * q * (q + 1) * (q + 2)) * (1 + y ^ 2) ^ (-q - 3 / 2) := by
  rw [iteratedDeriv_succ, (hasDerivAt_iteratedDeriv_two_cauchyProfileWeight q y).deriv]
  have hy1 : |y| * (1 + y ^ 2) ^ (-q - 2) ≤ (1 + y ^ 2) ^ (-q - 3 / 2) := by
    calc |y| * (1 + y ^ 2) ^ (-q - 2)
        ≤ (1 + y ^ 2) ^ ((1 : ℝ) / 2) * (1 + y ^ 2) ^ (-q - 2) :=
          mul_le_mul_of_nonneg_right (abs_y_le_sqrt_one_add_sq y) (by positivity)
      _ = (1 + y ^ 2) ^ (-q - 3 / 2) := by
          rw [← Real.rpow_add (by positivity)]; congr 1; ring
  have hy3 : |y| ^ 3 * (1 + y ^ 2) ^ (-q - 3) ≤ (1 + y ^ 2) ^ (-q - 3 / 2) := by
    have hpow : |y| ^ 3 ≤ (1 + y ^ 2) ^ ((3 : ℝ) / 2) := by
      calc |y| ^ 3 ≤ ((1 + y ^ 2) ^ ((1 : ℝ) / 2)) ^ 3 :=
            pow_le_pow_left₀ (abs_nonneg y) (abs_y_le_sqrt_one_add_sq y) 3
        _ = (1 + y ^ 2) ^ ((3 : ℝ) / 2) := by
            rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul (by positivity)]; push_cast; ring_nf
    calc |y| ^ 3 * (1 + y ^ 2) ^ (-q - 3)
        ≤ (1 + y ^ 2) ^ ((3 : ℝ) / 2) * (1 + y ^ 2) ^ (-q - 3) :=
          mul_le_mul_of_nonneg_right hpow (by positivity)
      _ = (1 + y ^ 2) ^ (-q - 3 / 2) := by
          rw [← Real.rpow_add (by positivity)]; congr 1; ring
  have h1 : |12 * q * (q + 1) * y * (1 + y ^ 2) ^ (-q - 2)| =
      12 * q * (q + 1) * (|y| * (1 + y ^ 2) ^ (-q - 2)) := by
    rw [abs_mul, abs_mul, abs_of_pos (show 0 < 12 * q * (q + 1) by positivity),
      abs_of_pos (Real.rpow_pos_of_pos (by positivity) _)]; ring
  have h2 : |8 * q * (q + 1) * (q + 2) * y ^ 3 * (1 + y ^ 2) ^ (-q - 3)| =
      8 * q * (q + 1) * (q + 2) * (|y| ^ 3 * (1 + y ^ 2) ^ (-q - 3)) := by
    rw [abs_mul, abs_mul, abs_pow,
      abs_of_pos (show 0 < 8 * q * (q + 1) * (q + 2) by positivity),
      abs_of_pos (Real.rpow_pos_of_pos (by positivity) _)]; ring
  calc |12 * q * (q + 1) * y * (1 + y ^ 2) ^ (-q - 2) -
        8 * q * (q + 1) * (q + 2) * y ^ 3 * (1 + y ^ 2) ^ (-q - 3)|
      ≤ |12 * q * (q + 1) * y * (1 + y ^ 2) ^ (-q - 2)| +
        |8 * q * (q + 1) * (q + 2) * y ^ 3 * (1 + y ^ 2) ^ (-q - 3)| := abs_sub _ _
    _ = 12 * q * (q + 1) * (|y| * (1 + y ^ 2) ^ (-q - 2)) +
        8 * q * (q + 1) * (q + 2) * (|y| ^ 3 * (1 + y ^ 2) ^ (-q - 3)) := by rw [h1, h2]
    _ ≤ 12 * q * (q + 1) * (1 + y ^ 2) ^ (-q - 3 / 2) +
        8 * q * (q + 1) * (q + 2) * (1 + y ^ 2) ^ (-q - 3 / 2) :=
        add_le_add (mul_le_mul_of_nonneg_left hy1 (by positivity))
          (mul_le_mul_of_nonneg_left hy3 (by positivity))
    _ = (12 * q * (q + 1) + 8 * q * (q + 1) * (q + 2)) * (1 + y ^ 2) ^ (-q - 3 / 2) := by ring

private lemma rpow_scale_one_add_mul {K s γ : ℝ} (hK : 0 < K) (hs : 0 ≤ s) (hγ : 0 ≤ γ) :
    (1 + K * s) ^ (-γ) ≤ (min 1 K) ^ (-γ) * (1 + s) ^ (-γ) := by
  have hm : 0 < min 1 K := lt_min zero_lt_one hK
  have hle : min 1 K * (1 + s) ≤ 1 + K * s := by
    have h1 : min 1 K ≤ 1 := min_le_left 1 K
    have h2 : min 1 K ≤ K := min_le_right 1 K
    nlinarith
  rw [← Real.mul_rpow hm.le (by linarith)]
  exact Real.rpow_le_rpow_of_nonpos (by positivity) hle (by linarith)

private lemma abs_smoothBurgersRarefaction_le_max {q ε wMinus wPlus t : ℝ}
    (hq : 1 / 2 < q) (hε : 0 < ε) (hw : wMinus < wPlus) (x : ℝ) :
    |smoothBurgersRarefaction q ε wMinus wPlus t x| ≤ max |wMinus| |wPlus| := by
  have hmem := smoothBurgersRarefaction_mem_Ioo hq hε hw (t := t) x
  exact abs_le.mpr ⟨by linarith [hmem.1, neg_abs_le wMinus, le_max_left |wMinus| |wPlus|],
    by linarith [hmem.2, le_abs_self wPlus, le_max_right |wMinus| |wPlus|]⟩

private lemma burgersJacobianDenom_pos {q ε wMinus wPlus t : ℝ}
    (hq : 1 / 2 < q) (hε : 0 < ε) (hw : wMinus < wPlus) (ht : 0 ≤ t) (y : ℝ) :
    0 < 1 + ε * ((wPlus - wMinus) / 2) * cauchyProfileNormConst q * t * (1 + y ^ 2) ^ (-q) := by
  have hwH : 0 < (wPlus - wMinus) / 2 := by linarith
  have hK : 0 < cauchyProfileNormConst q := cauchyProfileNormConst_pos hq
  positivity

private lemma abs_iteratedDeriv_two_kernel_le {q ε wMinus wPlus t : ℝ}
    (hq : 1 / 2 < q) (hε : 0 < ε) (hw : wMinus < wPlus) (ht : 0 ≤ t) (x : ℝ) :
    |iteratedDeriv 2 (smoothBurgersRarefaction q ε wMinus wPlus t) x| ≤
      (2 * q * cauchyProfileNormConst q) * (ε ^ 2 * ((wPlus - wMinus) / 2)) *
        ((1 + (ε * smoothBurgersCharMap q ε wMinus wPlus t x) ^ 2) ^ (-q * (1 + 1 / (2 * q))) /
          (1 + ε * ((wPlus - wMinus) / 2) * cauchyProfileNormConst q * t *
            (1 + (ε * smoothBurgersCharMap q ε wMinus wPlus t x) ^ 2) ^ (-q)) ^ (3 : ℝ)) := by
  have hq0 : 0 < q := by linarith
  have hwH : 0 < (wPlus - wMinus) / 2 := by linarith
  have hK : 0 < cauchyProfileNormConst q := cauchyProfileNormConst_pos hq
  set wH := (wPlus - wMinus) / 2
  set A := ε * wH * cauchyProfileNormConst q * t
  set y := ε * smoothBurgersCharMap q ε wMinus wPlus t x
  have hDpos : 0 < 1 + A * (1 + y ^ 2) ^ (-q) := burgersJacobianDenom_pos hq hε hw ht y
  rw [iteratedDeriv_two_smoothBurgersRarefaction hq hε hw ht x, cauchyProfileWeight_def]
  change |ε ^ 2 * wH * cauchyProfileNormConst q * deriv (cauchyProfileWeight q) y /
      (1 + A * (1 + y ^ 2) ^ (-q)) ^ 3| ≤
    (2 * q * cauchyProfileNormConst q) * (ε ^ 2 * wH) *
      ((1 + y ^ 2) ^ (-q * (1 + 1 / (2 * q))) / (1 + A * (1 + y ^ 2) ^ (-q)) ^ (3 : ℝ))
  rw [abs_div, abs_of_pos (pow_pos hDpos 3), abs_mul, abs_of_pos (by positivity)]
  have hexp : -q - 1 / 2 = -q * (1 + 1 / (2 * q)) := by field_simp [hq0.ne']; ring
  have hpow3 : (1 + A * (1 + y ^ 2) ^ (-q)) ^ (3 : ℕ) =
      (1 + A * (1 + y ^ 2) ^ (-q)) ^ (3 : ℝ) := by norm_cast
  rw [hpow3]
  calc ε ^ 2 * wH * cauchyProfileNormConst q * |deriv (cauchyProfileWeight q) y| /
        (1 + A * (1 + y ^ 2) ^ (-q)) ^ (3 : ℝ)
      ≤ ε ^ 2 * wH * cauchyProfileNormConst q * (2 * q * (1 + y ^ 2) ^ (-q - 1 / 2)) /
          (1 + A * (1 + y ^ 2) ^ (-q)) ^ (3 : ℝ) :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (abs_deriv_cauchyProfileWeight_le hq0 y) (by positivity))
          (by positivity)
    _ = (2 * q * cauchyProfileNormConst q) * (ε ^ 2 * wH) *
          ((1 + y ^ 2) ^ (-q * (1 + 1 / (2 * q))) / (1 + A * (1 + y ^ 2) ^ (-q)) ^ (3 : ℝ)) := by
        rw [hexp]; ring

private lemma abs_iteratedDeriv_three_kernel_le {q ε wMinus wPlus t : ℝ}
    (hq : 1 / 2 < q) (hε : 0 < ε) (hw : wMinus < wPlus) (ht : 0 ≤ t) (x : ℝ) :
    |iteratedDeriv 3 (smoothBurgersRarefaction q ε wMinus wPlus t) x| ≤
      ((2 * q + 4 * q * (q + 1) + 12 * q ^ 2) * cauchyProfileNormConst q) *
        (ε ^ 3 * ((wPlus - wMinus) / 2)) *
        ((1 + (ε * smoothBurgersCharMap q ε wMinus wPlus t x) ^ 2) ^ (-q * (1 + 1 / q)) /
          (1 + ε * ((wPlus - wMinus) / 2) * cauchyProfileNormConst q * t *
            (1 + (ε * smoothBurgersCharMap q ε wMinus wPlus t x) ^ 2) ^ (-q)) ^ (4 : ℝ)) := by
  have hq0 : 0 < q := by linarith
  let wH := (wPlus - wMinus) / 2
  have hwH : 0 < wH := by dsimp [wH]; linarith
  have hK : 0 < cauchyProfileNormConst q := cauchyProfileNormConst_pos hq
  let A := ε * wH * cauchyProfileNormConst q * t
  have hA : 0 ≤ A := by dsimp [A]; positivity
  let y := ε * smoothBurgersCharMap q ε wMinus wPlus t x
  let B₃ := (2 * q + 4 * q * (q + 1) + 12 * q ^ 2) * cauchyProfileNormConst q
  let D : ℝ := 1 + A * (1 + y ^ 2) ^ (-q)
  have hDpos : 0 < D := by dsimp [D]; positivity
  have hAg_le_D : A * (1 + y ^ 2) ^ (-q) ≤ D := by dsimp [D]; linarith
  have hexp : -q - 1 = -q * (1 + 1 / q) := by field_simp [hq0.ne']; ring
  have h1 : |iteratedDeriv 2 (cauchyProfileWeight q) y / D ^ 4| ≤
      (2 * q + 4 * q * (q + 1)) * ((1 + y ^ 2) ^ (-q - 1) / D ^ 4) := by
    rw [abs_div, abs_of_pos (pow_pos hDpos 4), ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (abs_iteratedDeriv_two_cauchyProfileWeight_le hq0 y)
      (by positivity)
  have h2 : |3 * A * (deriv (cauchyProfileWeight q) y) ^ 2 / D ^ 5| ≤
      12 * q ^ 2 * ((1 + y ^ 2) ^ (-q - 1) / D ^ 4) := by
    rw [abs_div, abs_of_pos (pow_pos hDpos 5), abs_mul, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 3), abs_of_nonneg hA, abs_pow]
    have hsq : |deriv (cauchyProfileWeight q) y| ^ 2 ≤
        4 * q ^ 2 * (1 + y ^ 2) ^ (-q) * (1 + y ^ 2) ^ (-q - 1) := by
      have hrr : (1 + y ^ 2) ^ (-q - 1 / 2) * (1 + y ^ 2) ^ (-q - 1 / 2) =
          (1 + y ^ 2) ^ (-q) * (1 + y ^ 2) ^ (-q - 1) := by
        rw [← Real.rpow_add (by positivity), ← Real.rpow_add (by positivity)]; congr 1; ring
      calc |deriv (cauchyProfileWeight q) y| ^ 2
          ≤ (2 * q * (1 + y ^ 2) ^ (-q - 1 / 2)) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) (abs_deriv_cauchyProfileWeight_le hq0 y) 2
        _ = 4 * q ^ 2 * ((1 + y ^ 2) ^ (-q - 1 / 2) * (1 + y ^ 2) ^ (-q - 1 / 2)) := by ring
        _ = 4 * q ^ 2 * (1 + y ^ 2) ^ (-q) * (1 + y ^ 2) ^ (-q - 1) := by rw [hrr]; ring
    have hnum : 3 * A * |deriv (cauchyProfileWeight q) y| ^ 2 ≤
        12 * q ^ 2 * D * (1 + y ^ 2) ^ (-q - 1) := by
      calc 3 * A * |deriv (cauchyProfileWeight q) y| ^ 2
          ≤ 3 * A * (4 * q ^ 2 * (1 + y ^ 2) ^ (-q) * (1 + y ^ 2) ^ (-q - 1)) :=
            mul_le_mul_of_nonneg_left hsq (by positivity)
        _ = 12 * q ^ 2 * (A * (1 + y ^ 2) ^ (-q)) * (1 + y ^ 2) ^ (-q - 1) := by ring
        _ ≤ 12 * q ^ 2 * D * (1 + y ^ 2) ^ (-q - 1) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hAg_le_D (by positivity)) (by positivity)
    calc 3 * A * |deriv (cauchyProfileWeight q) y| ^ 2 / D ^ 5
        ≤ 12 * q ^ 2 * D * (1 + y ^ 2) ^ (-q - 1) / D ^ 5 :=
          div_le_div_of_nonneg_right hnum (by positivity)
      _ = 12 * q ^ 2 * ((1 + y ^ 2) ^ (-q - 1) / D ^ 4) := by field_simp [hDpos.ne']
  rw [iteratedDeriv_three_smoothBurgersRarefaction hq hε hw ht x,
    cauchyProfileWeight_def (q := q) (y := y)]
  change |ε ^ 3 * wH * cauchyProfileNormConst q *
      (iteratedDeriv 2 (cauchyProfileWeight q) y / D ^ 4 -
        3 * A * (deriv (cauchyProfileWeight q) y) ^ 2 / D ^ 5)| ≤
    B₃ * (ε ^ 3 * wH) * ((1 + y ^ 2) ^ (-q * (1 + 1 / q)) / D ^ (4 : ℝ))
  rw [abs_mul, abs_of_pos (by positivity)]
  have hpow4 : D ^ (4 : ℕ) = D ^ (4 : ℝ) := by norm_cast
  calc ε ^ 3 * wH * cauchyProfileNormConst q *
        |iteratedDeriv 2 (cauchyProfileWeight q) y / D ^ 4 -
          3 * A * (deriv (cauchyProfileWeight q) y) ^ 2 / D ^ 5|
      ≤ ε ^ 3 * wH * cauchyProfileNormConst q *
          (|iteratedDeriv 2 (cauchyProfileWeight q) y / D ^ 4| +
            |3 * A * (deriv (cauchyProfileWeight q) y) ^ 2 / D ^ 5|) :=
        mul_le_mul_of_nonneg_left (abs_sub _ _) (by positivity)
    _ ≤ ε ^ 3 * wH * cauchyProfileNormConst q *
          ((2 * q + 4 * q * (q + 1)) * ((1 + y ^ 2) ^ (-q - 1) / D ^ 4) +
            12 * q ^ 2 * ((1 + y ^ 2) ^ (-q - 1) / D ^ 4)) :=
        mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by positivity)
    _ = B₃ * (ε ^ 3 * wH) * ((1 + y ^ 2) ^ (-q * (1 + 1 / q)) / D ^ (4 : ℝ)) := by
        dsimp [B₃]; rw [← hpow4, ← hexp]; ring

private lemma abs_iteratedDeriv_four_kernel_le {q ε wMinus wPlus t : ℝ}
    (hq : 1 / 2 < q) (hε : 0 < ε) (hw : wMinus < wPlus) (ht : 0 ≤ t) (x : ℝ) :
    |iteratedDeriv 4 (smoothBurgersRarefaction q ε wMinus wPlus t) x| ≤
      ((12 * q * (q + 1) + 8 * q * (q + 1) * (q + 2) +
          20 * q * (2 * q + 4 * q * (q + 1)) + 120 * q ^ 3) * cauchyProfileNormConst q) *
        (ε ^ 4 * ((wPlus - wMinus) / 2)) *
        ((1 + (ε * smoothBurgersCharMap q ε wMinus wPlus t x) ^ 2) ^ (-q * (1 + 3 / (2 * q))) /
          (1 + ε * ((wPlus - wMinus) / 2) * cauchyProfileNormConst q * t *
            (1 + (ε * smoothBurgersCharMap q ε wMinus wPlus t x) ^ 2) ^ (-q)) ^ (5 : ℝ)) := by
  have hq0 : 0 < q := by linarith
  let wH := (wPlus - wMinus) / 2
  have hwH : 0 < wH := by dsimp [wH]; linarith
  have hK : 0 < cauchyProfileNormConst q := cauchyProfileNormConst_pos hq
  let A := ε * wH * cauchyProfileNormConst q * t
  have hA : 0 ≤ A := by dsimp [A]; positivity
  let y := ε * smoothBurgersCharMap q ε wMinus wPlus t x
  let B₄ := (12 * q * (q + 1) + 8 * q * (q + 1) * (q + 2) +
    20 * q * (2 * q + 4 * q * (q + 1)) + 120 * q ^ 3) * cauchyProfileNormConst q
  let D : ℝ := 1 + A * (1 + y ^ 2) ^ (-q)
  have hDpos : 0 < D := by dsimp [D]; positivity
  have hAg_le_D : A * (1 + y ^ 2) ^ (-q) ≤ D := by dsimp [D]; linarith
  have hexp : -q - 3 / 2 = -q * (1 + 3 / (2 * q)) := by field_simp [hq0.ne']; ring
  have h1 : |iteratedDeriv 3 (cauchyProfileWeight q) y / D ^ 5| ≤
      (12 * q * (q + 1) + 8 * q * (q + 1) * (q + 2)) * ((1 + y ^ 2) ^ (-q - 3 / 2) / D ^ 5) := by
    rw [abs_div, abs_of_pos (pow_pos hDpos 5), ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (abs_iteratedDeriv_three_cauchyProfileWeight_le hq0 y)
      (by positivity)
  have h2 : |10 * A * deriv (cauchyProfileWeight q) y *
        iteratedDeriv 2 (cauchyProfileWeight q) y / D ^ 6| ≤
      20 * q * (2 * q + 4 * q * (q + 1)) * ((1 + y ^ 2) ^ (-q - 3 / 2) / D ^ 5) := by
    rw [abs_div, abs_of_pos (pow_pos hDpos 6), abs_mul, abs_mul, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 10), abs_of_nonneg hA]
    have hprod : |deriv (cauchyProfileWeight q) y| * |iteratedDeriv 2 (cauchyProfileWeight q) y| ≤
        2 * q * (2 * q + 4 * q * (q + 1)) * (1 + y ^ 2) ^ (-q) * (1 + y ^ 2) ^ (-q - 3 / 2) := by
      have hrr : (1 + y ^ 2) ^ (-q - 1 / 2) * (1 + y ^ 2) ^ (-q - 1) =
          (1 + y ^ 2) ^ (-q) * (1 + y ^ 2) ^ (-q - 3 / 2) := by
        rw [← Real.rpow_add (by positivity), ← Real.rpow_add (by positivity)]; congr 1; ring
      calc |deriv (cauchyProfileWeight q) y| * |iteratedDeriv 2 (cauchyProfileWeight q) y|
          ≤ (2 * q * (1 + y ^ 2) ^ (-q - 1 / 2)) *
              ((2 * q + 4 * q * (q + 1)) * (1 + y ^ 2) ^ (-q - 1)) :=
            mul_le_mul (abs_deriv_cauchyProfileWeight_le hq0 y)
              (abs_iteratedDeriv_two_cauchyProfileWeight_le hq0 y) (abs_nonneg _) (by positivity)
        _ = 2 * q * (2 * q + 4 * q * (q + 1)) *
              ((1 + y ^ 2) ^ (-q - 1 / 2) * (1 + y ^ 2) ^ (-q - 1)) := by ring
        _ = 2 * q * (2 * q + 4 * q * (q + 1)) * (1 + y ^ 2) ^ (-q) *
              (1 + y ^ 2) ^ (-q - 3 / 2) := by rw [hrr]; ring
    have hnum : 10 * A * |deriv (cauchyProfileWeight q) y| *
          |iteratedDeriv 2 (cauchyProfileWeight q) y| ≤
        20 * q * (2 * q + 4 * q * (q + 1)) * D * (1 + y ^ 2) ^ (-q - 3 / 2) := by
      calc 10 * A * |deriv (cauchyProfileWeight q) y| * |iteratedDeriv 2 (cauchyProfileWeight q) y|
          = 10 * A * (|deriv (cauchyProfileWeight q) y| *
              |iteratedDeriv 2 (cauchyProfileWeight q) y|) := by ring
        _ ≤ 10 * A * (2 * q * (2 * q + 4 * q * (q + 1)) * (1 + y ^ 2) ^ (-q) *
              (1 + y ^ 2) ^ (-q - 3 / 2)) := mul_le_mul_of_nonneg_left hprod (by positivity)
        _ = 20 * q * (2 * q + 4 * q * (q + 1)) * (A * (1 + y ^ 2) ^ (-q)) *
              (1 + y ^ 2) ^ (-q - 3 / 2) := by ring
        _ ≤ 20 * q * (2 * q + 4 * q * (q + 1)) * D * (1 + y ^ 2) ^ (-q - 3 / 2) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hAg_le_D (by positivity)) (by positivity)
    calc 10 * A * |deriv (cauchyProfileWeight q) y| *
          |iteratedDeriv 2 (cauchyProfileWeight q) y| / D ^ 6
        ≤ 20 * q * (2 * q + 4 * q * (q + 1)) * D * (1 + y ^ 2) ^ (-q - 3 / 2) / D ^ 6 :=
          div_le_div_of_nonneg_right hnum (by positivity)
      _ = 20 * q * (2 * q + 4 * q * (q + 1)) * ((1 + y ^ 2) ^ (-q - 3 / 2) / D ^ 5) := by
          field_simp [hDpos.ne']
  have h3 : |15 * A ^ 2 * (deriv (cauchyProfileWeight q) y) ^ 3 / D ^ 7| ≤
      120 * q ^ 3 * ((1 + y ^ 2) ^ (-q - 3 / 2) / D ^ 5) := by
    rw [abs_div, abs_of_pos (pow_pos hDpos 7), abs_mul, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 15), abs_of_nonneg (sq_nonneg A), abs_pow]
    have hcub : |deriv (cauchyProfileWeight q) y| ^ 3 ≤
        8 * q ^ 3 * ((1 + y ^ 2) ^ (-q)) ^ 2 * (1 + y ^ 2) ^ (-q - 3 / 2) := by
      have hrr : (1 + y ^ 2) ^ (-q - 1 / 2) *
            ((1 + y ^ 2) ^ (-q - 1 / 2) * (1 + y ^ 2) ^ (-q - 1 / 2)) =
          ((1 + y ^ 2) ^ (-q)) ^ 2 * (1 + y ^ 2) ^ (-q - 3 / 2) := by
        rw [sq ((1 + y ^ 2) ^ (-q)), ← Real.rpow_add (by positivity),
          ← Real.rpow_add (by positivity), ← Real.rpow_add (by positivity),
          ← Real.rpow_add (by positivity)]
        congr 1; ring
      calc |deriv (cauchyProfileWeight q) y| ^ 3
          ≤ (2 * q * (1 + y ^ 2) ^ (-q - 1 / 2)) ^ 3 :=
            pow_le_pow_left₀ (abs_nonneg _) (abs_deriv_cauchyProfileWeight_le hq0 y) 3
        _ = 8 * q ^ 3 * ((1 + y ^ 2) ^ (-q - 1 / 2) *
              ((1 + y ^ 2) ^ (-q - 1 / 2) * (1 + y ^ 2) ^ (-q - 1 / 2))) := by ring
        _ = 8 * q ^ 3 * ((1 + y ^ 2) ^ (-q)) ^ 2 * (1 + y ^ 2) ^ (-q - 3 / 2) := by rw [hrr]; ring
    have hnum : 15 * A ^ 2 * |deriv (cauchyProfileWeight q) y| ^ 3 ≤
        120 * q ^ 3 * D ^ 2 * (1 + y ^ 2) ^ (-q - 3 / 2) := by
      calc 15 * A ^ 2 * |deriv (cauchyProfileWeight q) y| ^ 3
          ≤ 15 * A ^ 2 * (8 * q ^ 3 * ((1 + y ^ 2) ^ (-q)) ^ 2 * (1 + y ^ 2) ^ (-q - 3 / 2)) :=
            mul_le_mul_of_nonneg_left hcub (by positivity)
        _ = 120 * q ^ 3 * (A * (1 + y ^ 2) ^ (-q)) ^ 2 * (1 + y ^ 2) ^ (-q - 3 / 2) := by ring
        _ ≤ 120 * q ^ 3 * D ^ 2 * (1 + y ^ 2) ^ (-q - 3 / 2) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ (by positivity) hAg_le_D 2) (by positivity)) (by positivity)
    calc 15 * A ^ 2 * |deriv (cauchyProfileWeight q) y| ^ 3 / D ^ 7
        ≤ 120 * q ^ 3 * D ^ 2 * (1 + y ^ 2) ^ (-q - 3 / 2) / D ^ 7 :=
          div_le_div_of_nonneg_right hnum (by positivity)
      _ = 120 * q ^ 3 * ((1 + y ^ 2) ^ (-q - 3 / 2) / D ^ 5) := by field_simp [hDpos.ne']
  rw [iteratedDeriv_four_smoothBurgersRarefaction hq hε hw ht x,
    cauchyProfileWeight_def (q := q) (y := y)]
  change |ε ^ 4 * wH * cauchyProfileNormConst q *
      (iteratedDeriv 3 (cauchyProfileWeight q) y / D ^ 5 -
        10 * A * deriv (cauchyProfileWeight q) y *
          iteratedDeriv 2 (cauchyProfileWeight q) y / D ^ 6 +
        15 * A ^ 2 * (deriv (cauchyProfileWeight q) y) ^ 3 / D ^ 7)| ≤
    B₄ * (ε ^ 4 * wH) * ((1 + y ^ 2) ^ (-q * (1 + 3 / (2 * q))) / D ^ (5 : ℝ))
  rw [abs_mul, abs_of_pos (by positivity)]
  have hpow5 : D ^ (5 : ℕ) = D ^ (5 : ℝ) := by norm_cast
  have htri : ∀ a b c : ℝ, |a - b + c| ≤ |a| + |b| + |c| := fun a b c ↦ by
    linarith [abs_add_le (a - b) c, abs_sub a b]
  calc ε ^ 4 * wH * cauchyProfileNormConst q *
        |iteratedDeriv 3 (cauchyProfileWeight q) y / D ^ 5 -
          10 * A * deriv (cauchyProfileWeight q) y *
            iteratedDeriv 2 (cauchyProfileWeight q) y / D ^ 6 +
          15 * A ^ 2 * (deriv (cauchyProfileWeight q) y) ^ 3 / D ^ 7|
      ≤ ε ^ 4 * wH * cauchyProfileNormConst q *
          (|iteratedDeriv 3 (cauchyProfileWeight q) y / D ^ 5| +
            |10 * A * deriv (cauchyProfileWeight q) y *
              iteratedDeriv 2 (cauchyProfileWeight q) y / D ^ 6| +
            |15 * A ^ 2 * (deriv (cauchyProfileWeight q) y) ^ 3 / D ^ 7|) :=
        mul_le_mul_of_nonneg_left (htri _ _ _) (by positivity)
    _ ≤ ε ^ 4 * wH * cauchyProfileNormConst q *
          ((12 * q * (q + 1) + 8 * q * (q + 1) * (q + 2)) * ((1 + y ^ 2) ^ (-q - 3 / 2) / D ^ 5) +
            20 * q * (2 * q + 4 * q * (q + 1)) * ((1 + y ^ 2) ^ (-q - 3 / 2) / D ^ 5) +
            120 * q ^ 3 * ((1 + y ^ 2) ^ (-q - 3 / 2) / D ^ 5)) :=
        mul_le_mul_of_nonneg_left (add_le_add (add_le_add h1 h2) h3) (by positivity)
    _ = B₄ * (ε ^ 4 * wH) * ((1 + y ^ 2) ^ (-q * (1 + 3 / (2 * q))) / D ^ (5 : ℝ)) := by
        dsimp [B₄]; rw [← hpow5, ← hexp]; ring

/-! ### 4. Scale-invariant $L^\infty$ decay bounds -/

/-- Universal Oleinik upper bound `∂_x w(t, x) ≤ 1 / t` for every `t > 0` and `x ∈ ℝ`. -/
theorem deriv_smoothBurgersRarefaction_x_le_inv_t {q ε wMinus wPlus t : ℝ}
    (hq : 1 / 2 < q) (hε : 0 < ε) (hw : wMinus < wPlus) (ht : 0 < t) (x : ℝ) :
    deriv (smoothBurgersRarefaction q ε wMinus wPlus t) x ≤ 1 / t := by
  rw [deriv_smoothBurgersRarefaction_x hq hε hw ht.le x]
  have hd : 0 < deriv (smoothBurgersInit q ε wMinus wPlus)
      (smoothBurgersCharMap q ε wMinus wPlus t x) := deriv_smoothBurgersInit_pos hq hε hw _
  rw [div_le_div_iff₀ (by positivity) ht]; linarith

private lemma abs_kernel_Linfty_le {q γ m B : ℝ} {k : ℕ}
    (hq : 1 / 2 < q) (hγ0 : 0 ≤ γ) (hγm : γ ≤ m) (hB : 0 < B)
    {ε wMinus wPlus t : ℝ} (hε : 0 < ε) (hw : wMinus < wPlus) (ht : 0 ≤ t)
    {val : ℝ} (x : ℝ)
    (hk : |val| ≤ B * (ε ^ k * ((wPlus - wMinus) / 2)) *
      ((1 + (ε * smoothBurgersCharMap q ε wMinus wPlus t x) ^ 2) ^ (-q * γ) /
        (1 + ε * ((wPlus - wMinus) / 2) * cauchyProfileNormConst q * t *
          (1 + (ε * smoothBurgersCharMap q ε wMinus wPlus t x) ^ 2) ^ (-q)) ^ m)) :
    |val| ≤ B * (min 1 (cauchyProfileNormConst q)) ^ (-γ) * ε ^ k * ((wPlus - wMinus) / 2) *
      (1 + ε * ((wPlus - wMinus) / 2) * t) ^ (-γ) := by
  have hK : 0 < cauchyProfileNormConst q := cauchyProfileNormConst_pos hq
  let wH := (wPlus - wMinus) / 2
  have hwH : 0 < wH := by dsimp [wH]; linarith
  let A := ε * wH * cauchyProfileNormConst q * t
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hr := cauchyProfileWeight_ratio_le (q := q) (α := γ) (m := m) (A := A)
    (by linarith) hγ0 (hγ0.trans hγm) hA (ε * smoothBurgersCharMap q ε wMinus wPlus t x)
  rw [min_eq_left hγm] at hr
  have hs := rpow_scale_one_add_mul (K := cauchyProfileNormConst q) (s := ε * wH * t) (γ := γ)
    hK (by positivity) hγ0
  have hAeq : A = cauchyProfileNormConst q * (ε * wH * t) := by dsimp [A]; ring
  calc |val| ≤ B * (ε ^ k * wH) * (1 + A) ^ (-γ) :=
        hk.trans (mul_le_mul_of_nonneg_left hr (by positivity))
    _ ≤ B * (ε ^ k * wH) *
          ((min 1 (cauchyProfileNormConst q)) ^ (-γ) * (1 + ε * wH * t) ^ (-γ)) := by
        rw [hAeq]; exact mul_le_mul_of_nonneg_left hs (by positivity)
    _ = B * (min 1 (cauchyProfileNormConst q)) ^ (-γ) * ε ^ k * wH *
          (1 + ε * wH * t) ^ (-γ) := by ring

/-- Scale-invariant $L^\infty$ decay bound for `∂_x w(t, x)`. -/
theorem exists_abs_deriv_smoothBurgersRarefaction_x_le {q : ℝ} (hq : 1 / 2 < q) :
    ∃ C > 0, ∀ {ε wMinus wPlus t : ℝ}, 0 < ε → wMinus < wPlus → 0 ≤ t → ∀ x : ℝ,
      |deriv (smoothBurgersRarefaction q ε wMinus wPlus t) x| ≤
        C * ε * ((wPlus - wMinus) / 2) * (1 + ε * ((wPlus - wMinus) / 2) * t) ^ (-1 : ℝ) := by
  have hK : 0 < cauchyProfileNormConst q := cauchyProfileNormConst_pos hq
  refine ⟨cauchyProfileNormConst q * (min 1 (cauchyProfileNormConst q)) ^ (-1 : ℝ),
    by positivity, fun {ε wMinus wPlus t} hε hw ht x ↦ ?_⟩
  have hk : |deriv (smoothBurgersRarefaction q ε wMinus wPlus t) x| ≤
      cauchyProfileNormConst q * (ε ^ 1 * ((wPlus - wMinus) / 2)) *
        ((1 + (ε * smoothBurgersCharMap q ε wMinus wPlus t x) ^ 2) ^ (-q * 1) /
          (1 + ε * ((wPlus - wMinus) / 2) * cauchyProfileNormConst q * t *
            (1 + (ε * smoothBurgersCharMap q ε wMinus wPlus t x) ^ 2) ^ (-q)) ^ (1 : ℝ)) := by
    rw [abs_of_pos (deriv_smoothBurgersRarefaction_x_pos hq hε hw ht x),
      deriv_smoothBurgersRarefaction_eq_weight hq hε hw ht x, cauchyProfileWeight_def,
      Real.rpow_one, mul_one, pow_one]; ring_nf; rfl
  simpa only [pow_one] using
    abs_kernel_Linfty_le (γ := 1) (m := 1) (k := 1) hq zero_le_one le_rfl hK hε hw ht x hk

/-- Scale-invariant $L^\infty$ decay bound for `∂_t w(t, x)` for `t > 0`. -/
theorem exists_abs_deriv_smoothBurgersRarefaction_t_le {q : ℝ} (hq : 1 / 2 < q) :
    ∃ C > 0, ∀ {ε wMinus wPlus t : ℝ}, 0 < ε → wMinus < wPlus → 0 < t → ∀ x : ℝ,
      |deriv (fun s ↦ smoothBurgersRarefaction q ε wMinus wPlus s x) t| ≤
        C * max |wMinus| |wPlus| * ε * ((wPlus - wMinus) / 2) *
          (1 + ε * ((wPlus - wMinus) / 2) * t) ^ (-1 : ℝ) := by
  obtain ⟨C, hC, hbd⟩ := exists_abs_deriv_smoothBurgersRarefaction_x_le hq
  refine ⟨C, hC, fun {ε wMinus wPlus t} hε hw ht x ↦ ?_⟩
  rw [(hasDerivAt_smoothBurgersRarefaction_t hq hε hw ht x).deriv, abs_mul, abs_neg]
  calc |smoothBurgersRarefaction q ε wMinus wPlus t x| *
        |deriv (smoothBurgersRarefaction q ε wMinus wPlus t) x|
      ≤ max |wMinus| |wPlus| *
          (C * ε * ((wPlus - wMinus) / 2) * (1 + ε * ((wPlus - wMinus) / 2) * t) ^ (-1 : ℝ)) :=
        mul_le_mul (abs_smoothBurgersRarefaction_le_max hq hε hw x) (hbd hε hw ht.le x)
          (abs_nonneg _) (le_trans (abs_nonneg _) (le_max_left _ _))
    _ = C * max |wMinus| |wPlus| * ε * ((wPlus - wMinus) / 2) *
          (1 + ε * ((wPlus - wMinus) / 2) * t) ^ (-1 : ℝ) := by ring

/-- Scale-invariant $L^\infty$ decay bound for `∂_x^2 w(t, x)`. -/
theorem exists_abs_iteratedDeriv_two_smoothBurgersRarefaction_le {q : ℝ} (hq : 1 / 2 < q) :
    ∃ C > 0, ∀ {ε wMinus wPlus t : ℝ}, 0 < ε → wMinus < wPlus → 0 ≤ t → ∀ x : ℝ,
      |iteratedDeriv 2 (smoothBurgersRarefaction q ε wMinus wPlus t) x| ≤
        C * ε ^ 2 * ((wPlus - wMinus) / 2) *
          (1 + ε * ((wPlus - wMinus) / 2) * t) ^ (-(1 + 1 / (2 * q))) := by
  have hq0 : 0 < q := by linarith
  have hK : 0 < cauchyProfileNormConst q := cauchyProfileNormConst_pos hq
  have hγ_le3 : 1 + 1 / (2 * q) ≤ 3 := by
    have : 1 / (2 * q) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    linarith
  refine ⟨(2 * q * cauchyProfileNormConst q) *
      (min 1 (cauchyProfileNormConst q)) ^ (-(1 + 1 / (2 * q))),
    by positivity, fun {ε wMinus wPlus t} hε hw ht x ↦
      abs_kernel_Linfty_le (γ := 1 + 1 / (2 * q)) (m := 3) (k := 2) hq (by positivity) hγ_le3
        (by positivity) hε hw ht x (abs_iteratedDeriv_two_kernel_le hq hε hw ht x)⟩

/-- Scale-invariant $L^\infty$ decay bound for `∂_x^3 w(t, x)`. -/
theorem exists_abs_iteratedDeriv_three_smoothBurgersRarefaction_le {q : ℝ} (hq : 1 / 2 < q) :
    ∃ C > 0, ∀ {ε wMinus wPlus t : ℝ}, 0 < ε → wMinus < wPlus → 0 ≤ t → ∀ x : ℝ,
      |iteratedDeriv 3 (smoothBurgersRarefaction q ε wMinus wPlus t) x| ≤
        C * ε ^ 3 * ((wPlus - wMinus) / 2) *
          (1 + ε * ((wPlus - wMinus) / 2) * t) ^ (-(1 + 1 / q)) := by
  have hq0 : 0 < q := by linarith
  have hK : 0 < cauchyProfileNormConst q := cauchyProfileNormConst_pos hq
  have hγ_le4 : 1 + 1 / q ≤ 4 := by
    have : 1 / q < 2 := by rw [div_lt_iff₀ hq0]; linarith
    linarith
  refine ⟨((2 * q + 4 * q * (q + 1) + 12 * q ^ 2) * cauchyProfileNormConst q) *
      (min 1 (cauchyProfileNormConst q)) ^ (-(1 + 1 / q)),
    by positivity, fun {ε wMinus wPlus t} hε hw ht x ↦
      abs_kernel_Linfty_le (γ := 1 + 1 / q) (m := 4) (k := 3) hq (by positivity) hγ_le4
        (by positivity) hε hw ht x (abs_iteratedDeriv_three_kernel_le hq hε hw ht x)⟩

/-- Scale-invariant $L^\infty$ decay bound for `∂_x^4 w(t, x)`. -/
theorem exists_abs_iteratedDeriv_four_smoothBurgersRarefaction_le {q : ℝ} (hq : 1 / 2 < q) :
    ∃ C > 0, ∀ {ε wMinus wPlus t : ℝ}, 0 < ε → wMinus < wPlus → 0 ≤ t → ∀ x : ℝ,
      |iteratedDeriv 4 (smoothBurgersRarefaction q ε wMinus wPlus t) x| ≤
        C * ε ^ 4 * ((wPlus - wMinus) / 2) *
          (1 + ε * ((wPlus - wMinus) / 2) * t) ^ (-(1 + 3 / (2 * q))) := by
  have hq0 : 0 < q := by linarith
  have hK : 0 < cauchyProfileNormConst q := cauchyProfileNormConst_pos hq
  have hγ_le5 : 1 + 3 / (2 * q) ≤ 5 := by
    have : 3 / (2 * q) < 3 := by rw [div_lt_iff₀ (by positivity)]; linarith
    linarith
  refine ⟨((12 * q * (q + 1) + 8 * q * (q + 1) * (q + 2) +
        20 * q * (2 * q + 4 * q * (q + 1)) + 120 * q ^ 3) * cauchyProfileNormConst q) *
      (min 1 (cauchyProfileNormConst q)) ^ (-(1 + 3 / (2 * q))),
    by positivity, fun {ε wMinus wPlus t} hε hw ht x ↦
      abs_kernel_Linfty_le (γ := 1 + 3 / (2 * q)) (m := 5) (k := 4) hq (by positivity) hγ_le5
        (by positivity) hε hw ht x (abs_iteratedDeriv_four_kernel_le hq hε hw ht x)⟩

/-! ### 5. Scale-invariant $L^r$ ($1 \le r < \infty$) decay bounds and `MemLp` membership -/

private lemma integrable_deriv_smoothBurgersRarefaction_x {q ε wMinus wPlus t : ℝ}
    (hq : 1 / 2 < q) (hε : 0 < ε) (hw : wMinus < wPlus) (ht : 0 ≤ t) :
    Integrable (deriv (smoothBurgersRarefaction q ε wMinus wPlus t)) := by
  let wH := (wPlus - wMinus) / 2
  have hwH : 0 < wH := by dsimp [wH]; linarith
  let A := ε * wH * cauchyProfileNormConst q * t
  let F : ℝ → ℝ := fun y ↦ ε * wH * cauchyProfileNormConst q *
    cauchyProfileWeight q y / (1 + A * cauchyProfileWeight q y)
  rw [show deriv (smoothBurgersRarefaction q ε wMinus wPlus t) =
      fun x ↦ F (ε * smoothBurgersCharMap q ε wMinus wPlus t x) from
    funext fun x ↦ deriv_smoothBurgersRarefaction_eq_weight hq hε hw ht x,
    integrable_comp_mul_smoothBurgersCharMap_iff hq hε hw ht F]
  have hEq : (fun y : ℝ ↦ (1 + A * cauchyProfileWeight q y) * F y) =
      fun y ↦ (ε * wH * cauchyProfileNormConst q) * cauchyProfileWeight q y := funext fun y ↦ by
    have hD : 1 + A * cauchyProfileWeight q y ≠ 0 := by
      have := cauchyProfileNormConst_pos hq; have := cauchyProfileWeight_pos q y
      have : 0 ≤ A := by dsimp [A]; positivity
      positivity
    dsimp [F]; exact mul_div_cancel₀ _ hD
  rw [hEq]; exact (integrable_cauchyProfileWeight hq).const_mul _

private lemma integrable_rpow_deriv_smoothBurgersRarefaction_x {q ε wMinus wPlus t r : ℝ}
    (hq : 1 / 2 < q) (hε : 0 < ε) (hw : wMinus < wPlus) (ht : 0 ≤ t) (hr : 1 ≤ r) :
    Integrable (fun x : ℝ ↦ |deriv (smoothBurgersRarefaction q ε wMinus wPlus t) x| ^ r) := by
  obtain ⟨C0, _, h0⟩ := exists_abs_deriv_smoothBurgersRarefaction_x_le hq
  have hcont := (contDiff_smoothBurgersRarefaction hq hε hw ht).continuous_deriv (by simp)
  let B := C0 * ε * ((wPlus - wMinus) / 2) * (1 + ε * ((wPlus - wMinus) / 2) * t) ^ (-1 : ℝ)
  refine ((integrable_deriv_smoothBurgersRarefaction_x hq hε hw ht).const_mul (B ^ (r - 1))).mono'
    (hcont.abs.rpow_const fun _ ↦ Or.inr (by linarith)).aestronglyMeasurable
    (Eventually.of_forall fun x ↦ ?_)
  have hdpos := deriv_smoothBurgersRarefaction_x_pos hq hε hw ht x
  have hsplit : deriv (smoothBurgersRarefaction q ε wMinus wPlus t) x ^ r =
      deriv (smoothBurgersRarefaction q ε wMinus wPlus t) x ^ (r - 1) *
        deriv (smoothBurgersRarefaction q ε wMinus wPlus t) x := by
    conv_lhs => rw [show r = (r - 1) + 1 by ring, Real.rpow_add hdpos, Real.rpow_one]
  have hdle : deriv (smoothBurgersRarefaction q ε wMinus wPlus t) x ≤ B := by
    have := h0 hε hw ht x; rwa [abs_of_pos hdpos] at this
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), abs_of_pos hdpos, hsplit]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hdpos.le hdle (by linarith)) hdpos.le

/-- Exact $L^1$ integral of `∂_x w(t, ·)`: `∫ x : ℝ, ∂_x w(t, x) = wPlus - wMinus`. -/
theorem integral_deriv_smoothBurgersRarefaction_x {q ε wMinus wPlus t : ℝ}
    (hq : 1 / 2 < q) (hε : 0 < ε) (hw : wMinus < wPlus) (ht : 0 ≤ t) :
    ∫ x : ℝ, deriv (smoothBurgersRarefaction q ε wMinus wPlus t) x = wPlus - wMinus := by
  let wH := (wPlus - wMinus) / 2
  let A := ε * wH * cauchyProfileNormConst q * t
  let F : ℝ → ℝ := fun y ↦ ε * wH * cauchyProfileNormConst q *
    cauchyProfileWeight q y / (1 + A * cauchyProfileWeight q y)
  have hfun : deriv (smoothBurgersRarefaction q ε wMinus wPlus t) =
      fun x ↦ F (ε * smoothBurgersCharMap q ε wMinus wPlus t x) :=
    funext fun x ↦ deriv_smoothBurgersRarefaction_eq_weight hq hε hw ht x
  rw [hfun, integral_comp_mul_smoothBurgersCharMap hq hε hw ht F]
  have hsimp : (fun y : ℝ ↦ F y * (1 + A * cauchyProfileWeight q y)) =
      fun y ↦ ε * wH * cauchyProfileNormConst q * cauchyProfileWeight q y := funext fun y ↦ by
    have hD : 1 + A * cauchyProfileWeight q y ≠ 0 := by
      have : 0 < wH := by dsimp [wH]; linarith
      have := cauchyProfileNormConst_pos hq; have := cauchyProfileWeight_pos q y
      have : 0 ≤ A := by dsimp [A]; positivity
      positivity
    dsimp [F]; exact div_mul_cancel₀ _ hD
  rw [hsimp, integral_const_mul]
  have hint_w := integrable_cauchyProfileWeight hq
  have hfull : ∫ y : ℝ, cauchyProfileWeight q y =
      2 * ∫ y in Ioi (0 : ℝ), cauchyProfileWeight q y := by
    have hunion : (∫ y in Iic (0 : ℝ), cauchyProfileWeight q y) +
        (∫ y in Ioi (0 : ℝ), cauchyProfileWeight q y) = ∫ y : ℝ, cauchyProfileWeight q y := by
      rw [← setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
        hint_w.integrableOn hint_w.integrableOn, Iic_union_Ioi, setIntegral_univ]
    linarith [integral_Iic_cauchyProfileWeight_eq_Ioi q]
  rw [hfull]
  have hnorm := cauchyProfileNormConst_mul_integral_Ioi hq
  calc ε⁻¹ * (ε * wH * cauchyProfileNormConst q *
        (2 * ∫ y in Ioi (0 : ℝ), cauchyProfileWeight q y))
      = (ε⁻¹ * ε) * (2 * wH) *
          (cauchyProfileNormConst q * ∫ y in Ioi (0 : ℝ), cauchyProfileWeight q y) := by ring
    _ = 1 * (wPlus - wMinus) * 1 := by
        rw [inv_mul_cancel₀ hε.ne', hnorm]; dsimp [wH]; ring
    _ = wPlus - wMinus := by ring

/-- Scale-invariant $L^r$ decay bound for `∂_x w(t, ·)` ($1 \le r < \infty$). -/
theorem exists_integral_rpow_deriv_smoothBurgersRarefaction_x_le {q r : ℝ}
    (hq : 1 / 2 < q) (hr : 1 ≤ r) :
    ∃ C > 0, ∀ {ε wMinus wPlus t : ℝ}, 0 < ε → wMinus < wPlus → 0 ≤ t →
      ∫ x : ℝ, |deriv (smoothBurgersRarefaction q ε wMinus wPlus t) x| ^ r ≤
        C * ε ^ (r - 1) * ((wPlus - wMinus) / 2) ^ r *
          (1 + ε * ((wPlus - wMinus) / 2) * t) ^ (-(r - 1)) := by
  obtain ⟨C0, hC0, h0⟩ := exists_abs_deriv_smoothBurgersRarefaction_x_le hq
  refine ⟨2 * C0 ^ (r - 1), by positivity, fun {ε wMinus wPlus t} hε hw ht ↦ ?_⟩
  let wH := (wPlus - wMinus) / 2
  have hwH : 0 < wH := by dsimp [wH]; linarith
  let M : ℝ := C0 * ε * wH * (1 + ε * wH * t) ^ (-1 : ℝ)
  have hM : 0 < M := by dsimp [M]; positivity
  have hint1 := integrable_deriv_smoothBurgersRarefaction_x hq hε hw ht
  have hint_r := integrable_rpow_deriv_smoothBurgersRarefaction_x hq hε hw ht hr
  have hpt : ∀ x : ℝ, |deriv (smoothBurgersRarefaction q ε wMinus wPlus t) x| ^ r ≤
      M ^ (r - 1) * deriv (smoothBurgersRarefaction q ε wMinus wPlus t) x := fun x ↦ by
    have hdpos := deriv_smoothBurgersRarefaction_x_pos hq hε hw ht x
    have hsplit : deriv (smoothBurgersRarefaction q ε wMinus wPlus t) x ^ r =
        deriv (smoothBurgersRarefaction q ε wMinus wPlus t) x ^ (r - 1) *
          deriv (smoothBurgersRarefaction q ε wMinus wPlus t) x := by
      conv_lhs => rw [show r = (r - 1) + 1 by ring, Real.rpow_add hdpos, Real.rpow_one]
    have hdle : deriv (smoothBurgersRarefaction q ε wMinus wPlus t) x ≤ M := by
      have := h0 hε hw ht x; rwa [abs_of_pos hdpos] at this
    rw [abs_of_pos hdpos, hsplit]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hdpos.le hdle (by linarith)) hdpos.le
  have hMpow : M ^ (r - 1) =
      C0 ^ (r - 1) * ε ^ (r - 1) * wH ^ (r - 1) * (1 + ε * wH * t) ^ (-(r - 1)) := by
    dsimp [M]
    rw [Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) hwH.le, Real.mul_rpow hC0.le hε.le,
      ← Real.rpow_mul (by positivity)]; ring_nf
  have hwHr : wH ^ (r - 1) * wH = wH ^ r := by
    conv_rhs => rw [show r = (r - 1) + 1 by ring, Real.rpow_add hwH, Real.rpow_one]
  calc ∫ x : ℝ, |deriv (smoothBurgersRarefaction q ε wMinus wPlus t) x| ^ r
      ≤ ∫ x : ℝ, M ^ (r - 1) * deriv (smoothBurgersRarefaction q ε wMinus wPlus t) x :=
        integral_mono hint_r (hint1.const_mul _) hpt
    _ = M ^ (r - 1) * (wPlus - wMinus) := by
        rw [integral_const_mul, integral_deriv_smoothBurgersRarefaction_x hq hε hw ht]
    _ = (2 * C0 ^ (r - 1)) * ε ^ (r - 1) * (wH ^ (r - 1) * wH) *
          (1 + ε * wH * t) ^ (-(r - 1)) := by
        rw [hMpow, show wPlus - wMinus = 2 * wH by dsimp [wH]; ring]; ring
    _ = (2 * C0 ^ (r - 1)) * ε ^ (r - 1) * wH ^ r * (1 + ε * wH * t) ^ (-(r - 1)) := by
        rw [hwHr]

/-- Scale-invariant $L^r$ decay bound for `∂_t w(t, ·)` ($1 \le r < \infty$, `t > 0`). -/
theorem exists_integral_rpow_deriv_smoothBurgersRarefaction_t_le {q r : ℝ}
    (hq : 1 / 2 < q) (hr : 1 ≤ r) :
    ∃ C > 0, ∀ {ε wMinus wPlus t : ℝ}, 0 < ε → wMinus < wPlus → 0 < t →
      ∫ x : ℝ, |deriv (fun s ↦ smoothBurgersRarefaction q ε wMinus wPlus s x) t| ^ r ≤
        C * (max |wMinus| |wPlus|) ^ r * ε ^ (r - 1) * ((wPlus - wMinus) / 2) ^ r *
          (1 + ε * ((wPlus - wMinus) / 2) * t) ^ (-(r - 1)) := by
  obtain ⟨C, hC, hbd⟩ := exists_integral_rpow_deriv_smoothBurgersRarefaction_x_le hq hr
  refine ⟨C, hC, fun {ε wMinus wPlus t} hε hw ht ↦ ?_⟩
  let M : ℝ := max |wMinus| |wPlus|
  have hM : 0 ≤ M := le_trans (abs_nonneg wMinus) (le_max_left _ _)
  have hint_x := integrable_rpow_deriv_smoothBurgersRarefaction_x hq hε hw ht.le hr
  have hpt : ∀ x : ℝ, |deriv (fun s ↦ smoothBurgersRarefaction q ε wMinus wPlus s x) t| ^ r ≤
      M ^ r * |deriv (smoothBurgersRarefaction q ε wMinus wPlus t) x| ^ r := fun x ↦ by
    rw [(hasDerivAt_smoothBurgersRarefaction_t hq hε hw ht x).deriv, abs_mul, abs_neg,
      Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (abs_nonneg _) (abs_smoothBurgersRarefaction_le_max hq hε hw x)
        (by linarith)) (by positivity)
  have hcont_t : Continuous (fun x ↦
      |deriv (fun s ↦ smoothBurgersRarefaction q ε wMinus wPlus s x) t| ^ r) := by
    rw [show (fun x ↦ |deriv (fun s ↦ smoothBurgersRarefaction q ε wMinus wPlus s x) t| ^ r) =
        fun x ↦ |(-smoothBurgersRarefaction q ε wMinus wPlus t x) *
          deriv (smoothBurgersRarefaction q ε wMinus wPlus t) x| ^ r from
      funext fun x ↦ by rw [(hasDerivAt_smoothBurgersRarefaction_t hq hε hw ht x).deriv]]
    exact ((((contDiff_smoothBurgersRarefaction hq hε hw ht.le).continuous.neg.mul
      ((contDiff_smoothBurgersRarefaction hq hε hw ht.le).continuous_deriv
        (by simp))).abs).rpow_const (fun _ ↦ Or.inr (by linarith)))
  have hint_t : Integrable (fun x ↦
      |deriv (fun s ↦ smoothBurgersRarefaction q ε wMinus wPlus s x) t| ^ r) :=
    (hint_x.const_mul (M ^ r)).mono' hcont_t.aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; exact hpt x)
  calc ∫ x : ℝ, |deriv (fun s ↦ smoothBurgersRarefaction q ε wMinus wPlus s x) t| ^ r
      ≤ ∫ x : ℝ, M ^ r * |deriv (smoothBurgersRarefaction q ε wMinus wPlus t) x| ^ r :=
        integral_mono hint_t (hint_x.const_mul _) hpt
    _ = M ^ r * ∫ x : ℝ, |deriv (smoothBurgersRarefaction q ε wMinus wPlus t) x| ^ r :=
        integral_const_mul _ _
    _ ≤ M ^ r * (C * ε ^ (r - 1) * ((wPlus - wMinus) / 2) ^ r *
          (1 + ε * ((wPlus - wMinus) / 2) * t) ^ (-(r - 1))) :=
        mul_le_mul_of_nonneg_left (hbd hε hw ht.le) (by positivity)
    _ = _ := by ring

private lemma exists_iteratedDeriv_rpow_and_integrable {q r α m B : ℝ} {k : ℕ}
    (hq : 1 / 2 < q) (hr : 1 ≤ r) (hB : 0 < B)
    (hα : 1 / (2 * q) < r * α) (hm0 : 0 ≤ r * m - 1) (hm : r * α - 1 / (2 * q) < r * m - 1)
    (hpt_all : ∀ {ε wMinus wPlus t : ℝ}, 0 < ε → wMinus < wPlus → 0 ≤ t → ∀ x : ℝ,
      |iteratedDeriv k (smoothBurgersRarefaction q ε wMinus wPlus t) x| ≤
        B * (ε ^ k * ((wPlus - wMinus) / 2)) *
          ((1 + (ε * smoothBurgersCharMap q ε wMinus wPlus t x) ^ 2) ^ (-q * α) /
            (1 + ε * ((wPlus - wMinus) / 2) * cauchyProfileNormConst q * t *
              (1 + (ε * smoothBurgersCharMap q ε wMinus wPlus t x) ^ 2) ^ (-q)) ^ m)) :
    ∃ C > 0, ∀ {ε wMinus wPlus t : ℝ}, 0 < ε → wMinus < wPlus → 0 ≤ t →
      Integrable (fun x : ℝ ↦
        |iteratedDeriv k (smoothBurgersRarefaction q ε wMinus wPlus t) x| ^ r) ∧
      ∫ x : ℝ, |iteratedDeriv k (smoothBurgersRarefaction q ε wMinus wPlus t) x| ^ r ≤
        C * ε ^ ((k : ℝ) * r - 1) * ((wPlus - wMinus) / 2) ^ r *
          (1 + ε * ((wPlus - wMinus) / 2) * t) ^ (-(r * α - 1 / (2 * q))) := by
  have hq0 : 0 < q := by linarith
  have hK : 0 < cauchyProfileNormConst q := cauchyProfileNormConst_pos hq
  obtain ⟨C_int, hC_int, hmaster⟩ := exists_integral_cauchyProfileWeight_ratio_le hq0 hα hm0 hm
  refine ⟨B ^ r * C_int * (min 1 (cauchyProfileNormConst q)) ^ (-(r * α - 1 / (2 * q))),
    by positivity, fun {ε wMinus wPlus t} hε hw ht ↦ ?_⟩
  let g := iteratedDeriv k (smoothBurgersRarefaction q ε wMinus wPlus t)
  have hg_cont : Continuous g :=
    (contDiff_smoothBurgersRarefaction hq hε hw ht).continuous_iteratedDeriv k (by simp)
  let wH := (wPlus - wMinus) / 2
  have hwH : 0 < wH := by dsimp [wH]; linarith
  let A := ε * wH * cauchyProfileNormConst q * t
  have hA : 0 ≤ A := by dsimp [A]; positivity
  let F : ℝ → ℝ := fun y ↦ (1 + y ^ 2) ^ (-q * (r * α)) / (1 + A * (1 + y ^ 2) ^ (-q)) ^ (r * m)
  have hF_mul : (fun y : ℝ ↦ (1 + A * cauchyProfileWeight q y) * F y) =
      fun y ↦ (1 + y ^ 2) ^ (-q * (r * α)) / (1 + A * (1 + y ^ 2) ^ (-q)) ^ (r * m - 1) :=
    funext fun y ↦ by
      have hD : 0 < 1 + A * (1 + y ^ 2) ^ (-q) := by positivity
      dsimp [F]; rw [cauchyProfileWeight_def, Real.rpow_sub hD, Real.rpow_one]
      field_simp [hD.ne', (Real.rpow_pos_of_pos hD (r * m)).ne']
  have hint_F : Integrable (fun x ↦ F (ε * smoothBurgersCharMap q ε wMinus wPlus t x)) := by
    rw [integrable_comp_mul_smoothBurgersCharMap_iff hq hε hw ht F, hF_mul]
    exact integrable_cauchyProfileWeight_ratio hq0 hα hm0 hA
  have hpt : ∀ x : ℝ, |g x| ^ r ≤
      (B * (ε ^ k * wH)) ^ r * F (ε * smoothBurgersCharMap q ε wMinus wPlus t x) := fun x ↦ by
    let y := ε * smoothBurgersCharMap q ε wMinus wPlus t x
    calc |g x| ^ r
        ≤ (B * (ε ^ k * wH) * ((1 + y ^ 2) ^ (-q * α) / (1 + A * (1 + y ^ 2) ^ (-q)) ^ m)) ^ r :=
          Real.rpow_le_rpow (abs_nonneg _) (hpt_all hε hw ht x) (by linarith)
      _ = (B * (ε ^ k * wH)) ^ r * F y := by
          dsimp [F]
          rw [Real.mul_rpow (by positivity) (by positivity),
            Real.div_rpow (by positivity) (by positivity),
            ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity)]
          congr 2 <;> congr 1 <;> ring
  have hint_g : Integrable (fun x ↦ |g x| ^ r) :=
    (hint_F.const_mul _).mono'
      (hg_cont.abs.rpow_const fun _ ↦ Or.inr (by linarith)).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; exact hpt x)
  refine ⟨hint_g, ?_⟩
  have hint_eval : ∫ x : ℝ, F (ε * smoothBurgersCharMap q ε wMinus wPlus t x) =
      ε⁻¹ * ∫ y : ℝ, (1 + y ^ 2) ^ (-q * (r * α)) / (1 + A * (1 + y ^ 2) ^ (-q)) ^ (r * m - 1) := by
    rw [integral_comp_mul_smoothBurgersCharMap hq hε hw ht F]
    congr 1; refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    change F y * (1 + A * cauchyProfileWeight q y) =
      (1 + y ^ 2) ^ (-q * (r * α)) / (1 + A * (1 + y ^ 2) ^ (-q)) ^ (r * m - 1)
    rw [mul_comm]; exact congrFun hF_mul y
  have hscale := rpow_scale_one_add_mul (K := cauchyProfileNormConst q) (s := ε * wH * t)
    (γ := r * α - 1 / (2 * q)) hK (by positivity) (by linarith)
  have hAeq : A = cauchyProfileNormConst q * (ε * wH * t) := by dsimp [A]; ring
  have hpref : (B * (ε ^ k * wH)) ^ r * ε⁻¹ = B ^ r * ε ^ ((k : ℝ) * r - 1) * wH ^ r := by
    rw [Real.mul_rpow hB.le (by positivity), Real.mul_rpow (by positivity) hwH.le,
      ← Real.rpow_natCast ε k, ← Real.rpow_mul hε.le, Real.rpow_sub hε, Real.rpow_one]
    ring
  calc ∫ x : ℝ, |g x| ^ r
      ≤ ∫ x : ℝ, (B * (ε ^ k * wH)) ^ r * F (ε * smoothBurgersCharMap q ε wMinus wPlus t x) :=
        integral_mono hint_g (hint_F.const_mul _) hpt
    _ = (B * (ε ^ k * wH)) ^ r * ε⁻¹ *
          ∫ y : ℝ, (1 + y ^ 2) ^ (-q * (r * α)) / (1 + A * (1 + y ^ 2) ^ (-q)) ^ (r * m - 1) := by
        rw [integral_const_mul, hint_eval, mul_assoc]
    _ ≤ (B ^ r * ε ^ ((k : ℝ) * r - 1) * wH ^ r) *
          (C_int * (1 + A) ^ (-(r * α - 1 / (2 * q)))) := by
        rw [hpref]; exact mul_le_mul_of_nonneg_left (hmaster A hA) (by positivity)
    _ ≤ (B ^ r * ε ^ ((k : ℝ) * r - 1) * wH ^ r) *
          (C_int * ((min 1 (cauchyProfileNormConst q)) ^ (-(r * α - 1 / (2 * q))) *
            (1 + ε * wH * t) ^ (-(r * α - 1 / (2 * q))))) := by
        rw [hAeq]; exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hscale hC_int.le) (by positivity)
    _ = _ := by ring

private lemma one_div_two_mul_lt_mul_add {q r c : ℝ} (hq : 1 / 2 < q) (hr : 1 ≤ r) (hc : 0 ≤ c) :
    1 / (2 * q) < r * (1 + c / (2 * q)) := by
  have hq0 : 0 < q := by linarith
  have h12q : 1 / (2 * q) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have h1le : 1 ≤ 1 + c / (2 * q) := by linarith [div_nonneg hc (show 0 ≤ 2 * q by positivity)]
  nlinarith

private lemma iteratedDeriv_two_rpow_spec {q r : ℝ} (hq : 1 / 2 < q) (hr : 1 ≤ r) :
    ∃ C > 0, ∀ {ε wMinus wPlus t : ℝ}, 0 < ε → wMinus < wPlus → 0 ≤ t →
      Integrable (fun x : ℝ ↦
        |iteratedDeriv 2 (smoothBurgersRarefaction q ε wMinus wPlus t) x| ^ r) ∧
      ∫ x : ℝ, |iteratedDeriv 2 (smoothBurgersRarefaction q ε wMinus wPlus t) x| ^ r ≤
        C * ε ^ (2 * r - 1) * ((wPlus - wMinus) / 2) ^ r *
          (1 + ε * ((wPlus - wMinus) / 2) * t) ^ (-(r + (r - 1) / (2 * q))) := by
  have h12q : 1 / (2 * q) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  obtain ⟨C, hC, h⟩ := exists_iteratedDeriv_rpow_and_integrable
    (q := q) (r := r) (α := 1 + 1 / (2 * q)) (m := 3)
    (B := 2 * q * cauchyProfileNormConst q) (k := 2) hq hr
    (mul_pos (by positivity) (cauchyProfileNormConst_pos hq))
    (one_div_two_mul_lt_mul_add hq hr zero_le_one) (by linarith) (by nlinarith)
    (fun hε hw ht x ↦ abs_iteratedDeriv_two_kernel_le hq hε hw ht x)
  have hexp : r * (1 + 1 / (2 * q)) - 1 / (2 * q) = r + (r - 1) / (2 * q) := by ring
  exact ⟨C, hC, fun hε hw ht ↦ ⟨(h hε hw ht).1,
    by simpa only [Nat.cast_ofNat, hexp] using (h hε hw ht).2⟩⟩

private lemma iteratedDeriv_three_rpow_spec {q r : ℝ} (hq : 1 / 2 < q) (hr : 1 ≤ r) :
    ∃ C > 0, ∀ {ε wMinus wPlus t : ℝ}, 0 < ε → wMinus < wPlus → 0 ≤ t →
      Integrable (fun x : ℝ ↦
        |iteratedDeriv 3 (smoothBurgersRarefaction q ε wMinus wPlus t) x| ^ r) ∧
      ∫ x : ℝ, |iteratedDeriv 3 (smoothBurgersRarefaction q ε wMinus wPlus t) x| ^ r ≤
        C * ε ^ (3 * r - 1) * ((wPlus - wMinus) / 2) ^ r *
          (1 + ε * ((wPlus - wMinus) / 2) * t) ^ (-(r + (2 * r - 1) / (2 * q))) := by
  have hq0 : 0 < q := by linarith
  have h12q : 1 / (2 * q) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have hαeq : 1 + 1 / q = 1 + 2 / (2 * q) := by field_simp [hq0.ne']
  have hm : r * (1 + 1 / q) - 1 / (2 * q) < r * 4 - 1 := by
    have : 1 / q = 2 * (1 / (2 * q)) := by field_simp [hq0.ne']
    nlinarith
  obtain ⟨C, hC, h⟩ := exists_iteratedDeriv_rpow_and_integrable
    (q := q) (r := r) (α := 1 + 1 / q) (m := 4)
    (B := (2 * q + 4 * q * (q + 1) + 12 * q ^ 2) * cauchyProfileNormConst q) (k := 3)
    hq hr (mul_pos (by positivity) (cauchyProfileNormConst_pos hq))
    (by rw [hαeq]; exact one_div_two_mul_lt_mul_add hq hr zero_le_two) (by linarith) hm
    (fun hε hw ht x ↦ abs_iteratedDeriv_three_kernel_le hq hε hw ht x)
  have hexp : r * (1 + 1 / q) - 1 / (2 * q) = r + (2 * r - 1) / (2 * q) := by
    field_simp [hq0.ne']; ring
  exact ⟨C, hC, fun hε hw ht ↦ ⟨(h hε hw ht).1,
    by simpa only [Nat.cast_ofNat, hexp] using (h hε hw ht).2⟩⟩

private lemma iteratedDeriv_four_rpow_spec {q r : ℝ} (hq : 1 / 2 < q) (hr : 1 ≤ r) :
    ∃ C > 0, ∀ {ε wMinus wPlus t : ℝ}, 0 < ε → wMinus < wPlus → 0 ≤ t →
      Integrable (fun x : ℝ ↦
        |iteratedDeriv 4 (smoothBurgersRarefaction q ε wMinus wPlus t) x| ^ r) ∧
      ∫ x : ℝ, |iteratedDeriv 4 (smoothBurgersRarefaction q ε wMinus wPlus t) x| ^ r ≤
        C * ε ^ (4 * r - 1) * ((wPlus - wMinus) / 2) ^ r *
          (1 + ε * ((wPlus - wMinus) / 2) * t) ^ (-(r + (3 * r - 1) / (2 * q))) := by
  have hq0 : 0 < q := by linarith
  have h12q : 1 / (2 * q) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have hm : r * (1 + 3 / (2 * q)) - 1 / (2 * q) < r * 5 - 1 := by
    have : 3 / (2 * q) = 3 * (1 / (2 * q)) := by ring
    nlinarith
  obtain ⟨C, hC, h⟩ := exists_iteratedDeriv_rpow_and_integrable
    (q := q) (r := r) (α := 1 + 3 / (2 * q)) (m := 5)
    (B := (12 * q * (q + 1) + 8 * q * (q + 1) * (q + 2) +
      20 * q * (2 * q + 4 * q * (q + 1)) + 120 * q ^ 3) * cauchyProfileNormConst q) (k := 4)
    hq hr (mul_pos (by positivity) (cauchyProfileNormConst_pos hq))
    (one_div_two_mul_lt_mul_add hq hr (by norm_num)) (by linarith) hm
    (fun hε hw ht x ↦ abs_iteratedDeriv_four_kernel_le hq hε hw ht x)
  have hexp : r * (1 + 3 / (2 * q)) - 1 / (2 * q) = r + (3 * r - 1) / (2 * q) := by
    field_simp [hq0.ne']; ring
  exact ⟨C, hC, fun hε hw ht ↦ ⟨(h hε hw ht).1,
    by simpa only [Nat.cast_ofNat, hexp] using (h hε hw ht).2⟩⟩

/-- Scale-invariant $L^r$ decay bound for `∂_x^2 w(t, ·)` ($1 \le r < \infty$). -/
theorem exists_integral_rpow_iteratedDeriv_two_smoothBurgersRarefaction_le {q r : ℝ}
    (hq : 1 / 2 < q) (hr : 1 ≤ r) :
    ∃ C > 0, ∀ {ε wMinus wPlus t : ℝ}, 0 < ε → wMinus < wPlus → 0 ≤ t →
      ∫ x : ℝ, |iteratedDeriv 2 (smoothBurgersRarefaction q ε wMinus wPlus t) x| ^ r ≤
        C * ε ^ (2 * r - 1) * ((wPlus - wMinus) / 2) ^ r *
          (1 + ε * ((wPlus - wMinus) / 2) * t) ^ (-(r + (r - 1) / (2 * q))) := by
  obtain ⟨C, hC, h⟩ := iteratedDeriv_two_rpow_spec hq hr
  exact ⟨C, hC, fun hε hw ht ↦ (h hε hw ht).2⟩

/-- Scale-invariant $L^r$ decay bound for `∂_x^3 w(t, ·)` ($1 \le r < \infty$). -/
theorem exists_integral_rpow_iteratedDeriv_three_smoothBurgersRarefaction_le {q r : ℝ}
    (hq : 1 / 2 < q) (hr : 1 ≤ r) :
    ∃ C > 0, ∀ {ε wMinus wPlus t : ℝ}, 0 < ε → wMinus < wPlus → 0 ≤ t →
      ∫ x : ℝ, |iteratedDeriv 3 (smoothBurgersRarefaction q ε wMinus wPlus t) x| ^ r ≤
        C * ε ^ (3 * r - 1) * ((wPlus - wMinus) / 2) ^ r *
          (1 + ε * ((wPlus - wMinus) / 2) * t) ^ (-(r + (2 * r - 1) / (2 * q))) := by
  obtain ⟨C, hC, h⟩ := iteratedDeriv_three_rpow_spec hq hr
  exact ⟨C, hC, fun hε hw ht ↦ (h hε hw ht).2⟩

/-- Scale-invariant $L^r$ decay bound for `∂_x^4 w(t, ·)` ($1 \le r < \infty$). -/
theorem exists_integral_rpow_iteratedDeriv_four_smoothBurgersRarefaction_le {q r : ℝ}
    (hq : 1 / 2 < q) (hr : 1 ≤ r) :
    ∃ C > 0, ∀ {ε wMinus wPlus t : ℝ}, 0 < ε → wMinus < wPlus → 0 ≤ t →
      ∫ x : ℝ, |iteratedDeriv 4 (smoothBurgersRarefaction q ε wMinus wPlus t) x| ^ r ≤
        C * ε ^ (4 * r - 1) * ((wPlus - wMinus) / 2) ^ r *
          (1 + ε * ((wPlus - wMinus) / 2) * t) ^ (-(r + (3 * r - 1) / (2 * q))) := by
  obtain ⟨C, hC, h⟩ := iteratedDeriv_four_rpow_spec hq hr
  exact ⟨C, hC, fun hε hw ht ↦ (h hε hw ht).2⟩

/-! ### 6. Canonical `MemLp` membership ($1 \le r \le \infty$) -/

private lemma memLp_of_continuous_integrable_rpow {f : ℝ → ℝ} {r : ℝ}
    (hr : 1 ≤ r) (hcont : Continuous f) (hint : Integrable (fun x ↦ |f x| ^ r)) :
    MemLp f (ENNReal.ofReal r) volume := by
  have hrpos : 0 < r := by linarith
  have hp0 : ENNReal.ofReal r ≠ 0 := by simp [hrpos]
  have hp_top : ENNReal.ofReal r ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [← integrable_norm_rpow_iff hcont.aestronglyMeasurable hp0 hp_top,
    ENNReal.toReal_ofReal hrpos.le]
  simpa only [Real.norm_eq_abs] using hint

/-- `∂_x w(t, ·) ∈ L^r(ℝ)` for all `1 ≤ r < ∞` and `t ≥ 0`. -/
theorem memLp_deriv_smoothBurgersRarefaction_x {q ε wMinus wPlus t r : ℝ}
    (hq : 1 / 2 < q) (hε : 0 < ε) (hw : wMinus < wPlus) (ht : 0 ≤ t) (hr : 1 ≤ r) :
    MemLp (deriv (smoothBurgersRarefaction q ε wMinus wPlus t)) (ENNReal.ofReal r) volume :=
  memLp_of_continuous_integrable_rpow hr
    ((contDiff_smoothBurgersRarefaction hq hε hw ht).continuous_deriv (by simp))
    (integrable_rpow_deriv_smoothBurgersRarefaction_x hq hε hw ht hr)

/-- `∂_x w(t, ·) ∈ L^∞(ℝ)` for all `t ≥ 0`. -/
theorem memLp_top_deriv_smoothBurgersRarefaction_x {q ε wMinus wPlus t : ℝ}
    (hq : 1 / 2 < q) (hε : 0 < ε) (hw : wMinus < wPlus) (ht : 0 ≤ t) :
    MemLp (deriv (smoothBurgersRarefaction q ε wMinus wPlus t)) ⊤ volume := by
  obtain ⟨C, _, hbd⟩ := exists_abs_deriv_smoothBurgersRarefaction_x_le hq
  have hcont := (contDiff_smoothBurgersRarefaction hq hε hw ht).continuous_deriv (by simp)
  exact memLp_top_of_bound hcont.aestronglyMeasurable _
    (Eventually.of_forall fun x ↦ by simpa only [Real.norm_eq_abs] using hbd hε hw ht x)

/-- `∂_t w(t, ·) ∈ L^r(ℝ)` for all `1 ≤ r < ∞` and `t > 0`. -/
theorem memLp_deriv_smoothBurgersRarefaction_t {q ε wMinus wPlus t r : ℝ}
    (hq : 1 / 2 < q) (hε : 0 < ε) (hw : wMinus < wPlus) (ht : 0 < t) (hr : 1 ≤ r) :
    MemLp (fun x ↦ deriv (fun s ↦ smoothBurgersRarefaction q ε wMinus wPlus s x) t)
      (ENNReal.ofReal r) volume := by
  have hmem := memLp_deriv_smoothBurgersRarefaction_x hq hε hw ht.le hr
  have hcont : Continuous (fun x ↦
      deriv (fun s ↦ smoothBurgersRarefaction q ε wMinus wPlus s x) t) := by
    rw [show (fun x ↦ deriv (fun s ↦ smoothBurgersRarefaction q ε wMinus wPlus s x) t) =
        fun x ↦ -smoothBurgersRarefaction q ε wMinus wPlus t x *
          deriv (smoothBurgersRarefaction q ε wMinus wPlus t) x from
      funext fun x ↦ (hasDerivAt_smoothBurgersRarefaction_t hq hε hw ht x).deriv]
    exact (contDiff_smoothBurgersRarefaction hq hε hw ht.le).continuous.neg.mul
      ((contDiff_smoothBurgersRarefaction hq hε hw ht.le).continuous_deriv (by simp))
  refine (hmem.const_mul (max |wMinus| |wPlus|)).mono hcont.aestronglyMeasurable
    (Eventually.of_forall fun x ↦ ?_)
  have hdpos := deriv_smoothBurgersRarefaction_x_pos hq hε hw ht.le x
  have hMnn : 0 ≤ max |wMinus| |wPlus| * deriv (smoothBurgersRarefaction q ε wMinus wPlus t) x :=
    mul_nonneg (le_trans (abs_nonneg wMinus) (le_max_left _ _)) hdpos.le
  change |deriv (fun s ↦ smoothBurgersRarefaction q ε wMinus wPlus s x) t| ≤
    |max |wMinus| |wPlus| * deriv (smoothBurgersRarefaction q ε wMinus wPlus t) x|
  rw [(hasDerivAt_smoothBurgersRarefaction_t hq hε hw ht x).deriv,
    abs_mul, abs_neg, abs_of_pos hdpos, abs_of_nonneg hMnn]
  exact mul_le_mul_of_nonneg_right (abs_smoothBurgersRarefaction_le_max hq hε hw x) hdpos.le

/-- `∂_t w(t, ·) ∈ L^∞(ℝ)` for all `t > 0`. -/
theorem memLp_top_deriv_smoothBurgersRarefaction_t {q ε wMinus wPlus t : ℝ}
    (hq : 1 / 2 < q) (hε : 0 < ε) (hw : wMinus < wPlus) (ht : 0 < t) :
    MemLp (fun x ↦ deriv (fun s ↦ smoothBurgersRarefaction q ε wMinus wPlus s x) t) ⊤ volume := by
  obtain ⟨C, _, hbd⟩ := exists_abs_deriv_smoothBurgersRarefaction_t_le hq
  have hcont : Continuous (fun x ↦
      deriv (fun s ↦ smoothBurgersRarefaction q ε wMinus wPlus s x) t) := by
    rw [show (fun x ↦ deriv (fun s ↦ smoothBurgersRarefaction q ε wMinus wPlus s x) t) =
        fun x ↦ -smoothBurgersRarefaction q ε wMinus wPlus t x *
          deriv (smoothBurgersRarefaction q ε wMinus wPlus t) x from
      funext fun x ↦ (hasDerivAt_smoothBurgersRarefaction_t hq hε hw ht x).deriv]
    exact (contDiff_smoothBurgersRarefaction hq hε hw ht.le).continuous.neg.mul
      ((contDiff_smoothBurgersRarefaction hq hε hw ht.le).continuous_deriv (by simp))
  exact memLp_top_of_bound hcont.aestronglyMeasurable _
    (Eventually.of_forall fun x ↦ by simpa only [Real.norm_eq_abs] using hbd hε hw ht x)

/-- `∂_x^2 w(t, ·) ∈ L^r(ℝ)` for all `1 ≤ r < ∞` and `t ≥ 0`. -/
theorem memLp_iteratedDeriv_two_smoothBurgersRarefaction {q ε wMinus wPlus t r : ℝ}
    (hq : 1 / 2 < q) (hε : 0 < ε) (hw : wMinus < wPlus) (ht : 0 ≤ t) (hr : 1 ≤ r) :
    MemLp (iteratedDeriv 2 (smoothBurgersRarefaction q ε wMinus wPlus t))
      (ENNReal.ofReal r) volume := by
  obtain ⟨_, _, h⟩ := iteratedDeriv_two_rpow_spec hq hr
  exact memLp_of_continuous_integrable_rpow hr
    ((contDiff_smoothBurgersRarefaction hq hε hw ht).continuous_iteratedDeriv 2 (by simp))
    (h hε hw ht).1

/-- `∂_x^2 w(t, ·) ∈ L^∞(ℝ)` for all `t ≥ 0`. -/
theorem memLp_top_iteratedDeriv_two_smoothBurgersRarefaction {q ε wMinus wPlus t : ℝ}
    (hq : 1 / 2 < q) (hε : 0 < ε) (hw : wMinus < wPlus) (ht : 0 ≤ t) :
    MemLp (iteratedDeriv 2 (smoothBurgersRarefaction q ε wMinus wPlus t)) ⊤ volume := by
  obtain ⟨C, _, hbd⟩ := exists_abs_iteratedDeriv_two_smoothBurgersRarefaction_le hq
  exact memLp_top_of_bound
    ((contDiff_smoothBurgersRarefaction hq hε hw ht).continuous_iteratedDeriv 2
      (by simp)).aestronglyMeasurable _
    (Eventually.of_forall fun x ↦ by simpa only [Real.norm_eq_abs] using hbd hε hw ht x)

/-- `∂_x^3 w(t, ·) ∈ L^r(ℝ)` for all `1 ≤ r < ∞` and `t ≥ 0`. -/
theorem memLp_iteratedDeriv_three_smoothBurgersRarefaction {q ε wMinus wPlus t r : ℝ}
    (hq : 1 / 2 < q) (hε : 0 < ε) (hw : wMinus < wPlus) (ht : 0 ≤ t) (hr : 1 ≤ r) :
    MemLp (iteratedDeriv 3 (smoothBurgersRarefaction q ε wMinus wPlus t))
      (ENNReal.ofReal r) volume := by
  obtain ⟨_, _, h⟩ := iteratedDeriv_three_rpow_spec hq hr
  exact memLp_of_continuous_integrable_rpow hr
    ((contDiff_smoothBurgersRarefaction hq hε hw ht).continuous_iteratedDeriv 3 (by simp))
    (h hε hw ht).1

/-- `∂_x^3 w(t, ·) ∈ L^∞(ℝ)` for all `t ≥ 0`. -/
theorem memLp_top_iteratedDeriv_three_smoothBurgersRarefaction {q ε wMinus wPlus t : ℝ}
    (hq : 1 / 2 < q) (hε : 0 < ε) (hw : wMinus < wPlus) (ht : 0 ≤ t) :
    MemLp (iteratedDeriv 3 (smoothBurgersRarefaction q ε wMinus wPlus t)) ⊤ volume := by
  obtain ⟨C, _, hbd⟩ := exists_abs_iteratedDeriv_three_smoothBurgersRarefaction_le hq
  exact memLp_top_of_bound
    ((contDiff_smoothBurgersRarefaction hq hε hw ht).continuous_iteratedDeriv 3
      (by simp)).aestronglyMeasurable _
    (Eventually.of_forall fun x ↦ by simpa only [Real.norm_eq_abs] using hbd hε hw ht x)

/-- `∂_x^4 w(t, ·) ∈ L^r(ℝ)` for all `1 ≤ r < ∞` and `t ≥ 0`. -/
theorem memLp_iteratedDeriv_four_smoothBurgersRarefaction {q ε wMinus wPlus t r : ℝ}
    (hq : 1 / 2 < q) (hε : 0 < ε) (hw : wMinus < wPlus) (ht : 0 ≤ t) (hr : 1 ≤ r) :
    MemLp (iteratedDeriv 4 (smoothBurgersRarefaction q ε wMinus wPlus t))
      (ENNReal.ofReal r) volume := by
  obtain ⟨_, _, h⟩ := iteratedDeriv_four_rpow_spec hq hr
  exact memLp_of_continuous_integrable_rpow hr
    ((contDiff_smoothBurgersRarefaction hq hε hw ht).continuous_iteratedDeriv 4 (by simp))
    (h hε hw ht).1

/-- `∂_x^4 w(t, ·) ∈ L^∞(ℝ)` for all `t ≥ 0`. -/
theorem memLp_top_iteratedDeriv_four_smoothBurgersRarefaction {q ε wMinus wPlus t : ℝ}
    (hq : 1 / 2 < q) (hε : 0 < ε) (hw : wMinus < wPlus) (ht : 0 ≤ t) :
    MemLp (iteratedDeriv 4 (smoothBurgersRarefaction q ε wMinus wPlus t)) ⊤ volume := by
  obtain ⟨C, _, hbd⟩ := exists_abs_iteratedDeriv_four_smoothBurgersRarefaction_le hq
  exact memLp_top_of_bound
    ((contDiff_smoothBurgersRarefaction hq hε hw ht).continuous_iteratedDeriv 4
      (by simp)).aestronglyMeasurable _
    (Eventually.of_forall fun x ↦ by simpa only [Real.norm_eq_abs] using hbd hε hw ht x)

end

end PaperLib.PDE
