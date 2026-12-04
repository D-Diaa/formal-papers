module

public import PaperLib.NumericalAnalysis.RootFinding.ThreePoint

import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-!
# Multiple-Zero Three-Point Schröder Root-Ratio Transfer

This module transfers the simple-zero two-weight three-point iteration theory from
`PaperLib.NumericalAnalysis.RootFinding.ThreePoint` to analytic zeros of arbitrary
known multiplicity `m ≥ 1` via Schröder `m`-th root branches:

1. **Branch-parametric step and eighth-order error constant**: `schroederThreePointBranchStep` and
   `schroederThreePointErrorConst`.
2. **Branch reduction and lower- and eighth-order error cascade**: neighborhood agreement with
   `threePointWeightStep P Q F` (handling `F y = 0` without auxiliary assumptions on `P` or `Q`),
   `IsMultipleZero.simpleThreePointErrorConst_eq_schroederThreePointErrorConst`, sixth- and
   seventh-order error constants, and sharp eighth-order convergence and ball contraction.
3. **Canonical complex step and principal-root realization**: `schroederThreePointStep` on
   `schroederRoot f α m`, branch-independence near `α`, `principalThreePointStep` on `ℂ`, global
   agreement at `m = 1`, and half-open and open principal-sector agreement.
4. **Real signed odd-root step**: `oddRealThreePointStep` on `ℝ` and unconditional sixth-,
   seventh-, and eighth-order convergence on two-sided real neighborhoods for odd `m`.

## Main declarations

- **Branch-parametric step and error constant**: `schroederThreePointBranchStep`,
  `schroederThreePointBranchStep_def`, `schroederThreePointBranchStep_eq_twoPoint`,
  `schroederThreePointBranchStep_of_map_eq_zero`, `schroederThreePointErrorConst`,
  `schroederThreePointErrorConst_def`.
- **Branch reduction and cascade**: `schroederThreePointBranchStep_eq_threePointWeightStep`,
  `IsMultipleZero.simpleThreePointErrorConst_eq_schroederThreePointErrorConst`,
  `IsMultipleZero.hasAsymptoticErrorConst_schroederThreePointBranchStep_six`,
  `IsMultipleZero.hasAsymptoticErrorConst_schroederThreePointBranchStep_seven`,
  `IsMultipleZero.hasConvergenceOrderAt_schroederThreePointBranchStep_seven`,
  `IsMultipleZero.hasAsymptoticErrorConst_schroederThreePointBranchStep_seven_of_eq`,
  `IsMultipleZero.hasAsymptoticErrorConst_schroederThreePointBranchStep`,
  `IsMultipleZero.hasConvergenceOrderAt_schroederThreePointBranchStep`,
  `IsMultipleZero.exists_ball_iterate_tendsto_schroederThreePointBranchStep`.
- **Complex and principal-root steps**: `schroederThreePointStep`, `schroederThreePointStep_def`,
  `schroederThreePointStep_of_map_eq_zero`,
  `IsMultipleZero.eventually_schroederThreePointBranchStep_eq`,
  `IsMultipleZero.hasAsymptoticErrorConst_schroederThreePointStep_six`,
  `IsMultipleZero.hasAsymptoticErrorConst_schroederThreePointStep_seven`,
  `IsMultipleZero.hasConvergenceOrderAt_schroederThreePointStep_seven`,
  `IsMultipleZero.hasAsymptoticErrorConst_schroederThreePointStep_seven_of_eq`,
  `IsMultipleZero.hasAsymptoticErrorConst_schroederThreePointStep`,
  `IsMultipleZero.hasConvergenceOrderAt_schroederThreePointStep`,
  `IsMultipleZero.exists_ball_iterate_tendsto_schroederThreePointStep`, `principalThreePointStep`,
  `principalThreePointStep_def`, `principalThreePointStep_of_map_eq_zero`,
  `IsMultipleZero.principalThreePointStep_one_eq_schroederThreePointStep`,
  `IsMultipleZero.principalThreePointStep_eq_schroederThreePointStep_of_mem_sector`,
  `IsMultipleZero.principalThreePointStep_eq_schroederThreePointStep_of_abs_arg_lt`,
  `IsMultipleZero.principalRoot_three_point_div_eq`.
- **Real odd-multiplicity step**: `oddRealThreePointStep`, `oddRealThreePointStep_def`,
  `oddRealThreePointStep_of_map_eq_zero`,
  `IsMultipleZero.hasAsymptoticErrorConst_oddRealThreePointStep_six`,
  `IsMultipleZero.hasAsymptoticErrorConst_oddRealThreePointStep_seven_of_eq`,
  `IsMultipleZero.hasAsymptoticErrorConst_oddRealThreePointStep`,
  `IsMultipleZero.hasConvergenceOrderAt_oddRealThreePointStep`,
  `IsMultipleZero.exists_ball_iterate_tendsto_oddRealThreePointStep`.
-/

public section

open Asymptotics Filter Function Metric Polynomial Topology

namespace PaperLib.NumericalAnalysis

/-! ### 1. Branch-Parametric Multiple-Zero Three-Point Step and Error Constant -/

section SchroederThreePointDefs

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]

/-- Branch-parametric multiple-zero three-point Schröder root-ratio step
`z - m * u * v * Q (u, v) * (f x / deriv f x)` where `y = schroederStep m f x`, `u = F y / F x`,
`z = y - m * u * P u * (f x / deriv f x)`, and `v = F z / F y` (`0` when `F y = 0`). -/
noncomputable def schroederThreePointBranchStep (m : ℕ) (P : 𝕜 → 𝕜) (Q : 𝕜 × 𝕜 → 𝕜)
    (F f : 𝕜 → 𝕜) (x : 𝕜) : 𝕜 :=
  let y := schroederStep m f x; let u := F y / F x
  let z := y - (m : 𝕜) * u * P u * (f x / deriv f x); let v := F z / F y
  z - (m : 𝕜) * u * v * Q (u, v) * (f x / deriv f x)

/-- Unfolding equation for `schroederThreePointBranchStep`. -/
theorem schroederThreePointBranchStep_def (m : ℕ) (P : 𝕜 → 𝕜) (Q : 𝕜 × 𝕜 → 𝕜) (F f : 𝕜 → 𝕜)
    (x : 𝕜) : schroederThreePointBranchStep m P Q F f x =
      let y := schroederStep m f x; let u := F y / F x
      let z := y - (m : 𝕜) * u * P u * (f x / deriv f x); let v := F z / F y
      z - (m : 𝕜) * u * v * Q (u, v) * (f x / deriv f x) := by rfl

/-- Corrector-step representation from `z = schroederTwoPointBranchStep m P F f x`. -/
theorem schroederThreePointBranchStep_eq_twoPoint (m : ℕ) (P : 𝕜 → 𝕜) (Q : 𝕜 × 𝕜 → 𝕜)
    (F f : 𝕜 → 𝕜) (x : 𝕜) : schroederThreePointBranchStep m P Q F f x =
      let y := schroederStep m f x; let u := F y / F x
      let z := schroederTwoPointBranchStep m P F f x; let v := F z / F y
      z - (m : 𝕜) * u * v * Q (u, v) * (f x / deriv f x) := by
  rw [schroederThreePointBranchStep_def, schroederTwoPointBranchStep_def]

@[simp, grind =]
theorem schroederThreePointBranchStep_of_map_eq_zero (m : ℕ) (P : 𝕜 → 𝕜) (Q : 𝕜 × 𝕜 → 𝕜)
    (F : 𝕜 → 𝕜) {f : 𝕜 → 𝕜} {x : 𝕜} (hx : f x = 0) :
    schroederThreePointBranchStep m P Q F f x = x := by
  simp [schroederThreePointBranchStep_def, hx]

/-- Exact eighth-order asymptotic error constant of the multiple-zero three-point Schröder
root-ratio family in terms of `(C₁, C₂, C₃)`, `(P₂, P₃, P₄)`, and `(Q₀₂, Q₂₁, Q₄₀)`. -/
noncomputable def schroederThreePointErrorConst (m : ℕ) (P : 𝕜 → 𝕜) (Q : 𝕜 × 𝕜 → 𝕜)
    (f : 𝕜 → 𝕜) (α : 𝕜) : 𝕜 :=
  let C₁ := multipleTaylorRatio f α m 1; let C₂ := multipleTaylorRatio f α m 2
  let C₃ := multipleTaylorRatio f α m 3; let P₂ := iteratedDeriv 2 P 0
  let P₃ := iteratedDeriv 3 P 0; let P₄ := iteratedDeriv 4 P 0
  let Q₀₂ := bivarPartialDeriv 0 2 Q (0, 0); let Q₂₁ := bivarPartialDeriv 2 1 Q (0, 0)
  let Q₄₀ := bivarPartialDeriv 4 0 Q (0, 0);
  -(C₁ * ((9 + (m : 𝕜) - P₂) * C₁ ^ 2 - 2 * (m : 𝕜) * C₂) / (48 * (m : 𝕜) ^ 7)) *
    ((3 * Q₀₂ * (9 + (m : 𝕜) - P₂) ^ 2 + 6 * Q₂₁ * (9 + (m : 𝕜) - P₂) + Q₄₀ - P₄ - 8 * P₃ -
        14 * (m : 𝕜) ^ 2 + (6 * P₂ - 204) * (m : 𝕜) + 102 * P₂ - 862) * C₁ ^ 4 -
      12 * (m : 𝕜) * (Q₀₂ * (9 + (m : 𝕜) - P₂) + Q₂₁ - 4 * (m : 𝕜) + P₂ - 34) * C₁ ^ 2 * C₂ -
      24 * (m : 𝕜) ^ 2 * C₁ * C₃ + 12 * (m : 𝕜) ^ 2 * (Q₀₂ - 2) * C₂ ^ 2)

/-- Unfolding equation for `schroederThreePointErrorConst`. -/
theorem schroederThreePointErrorConst_def (m : ℕ) (P : 𝕜 → 𝕜) (Q : 𝕜 × 𝕜 → 𝕜) (f : 𝕜 → 𝕜)
    (α : 𝕜) : schroederThreePointErrorConst m P Q f α =
      let C₁ := multipleTaylorRatio f α m 1; let C₂ := multipleTaylorRatio f α m 2
      let C₃ := multipleTaylorRatio f α m 3; let P₂ := iteratedDeriv 2 P 0
      let P₃ := iteratedDeriv 3 P 0; let P₄ := iteratedDeriv 4 P 0
      let Q₀₂ := bivarPartialDeriv 0 2 Q (0, 0); let Q₂₁ := bivarPartialDeriv 2 1 Q (0, 0)
      let Q₄₀ := bivarPartialDeriv 4 0 Q (0, 0);
      -(C₁ * ((9 + (m : 𝕜) - P₂) * C₁ ^ 2 - 2 * (m : 𝕜) * C₂) / (48 * (m : 𝕜) ^ 7)) *
        ((3 * Q₀₂ * (9 + (m : 𝕜) - P₂) ^ 2 + 6 * Q₂₁ * (9 + (m : 𝕜) - P₂) + Q₄₀ - P₄ - 8 * P₃ -
            14 * (m : 𝕜) ^ 2 + (6 * P₂ - 204) * (m : 𝕜) + 102 * P₂ - 862) * C₁ ^ 4 -
          12 * (m : 𝕜) * (Q₀₂ * (9 + (m : 𝕜) - P₂) + Q₂₁ - 4 * (m : 𝕜) + P₂ - 34) * C₁ ^ 2 * C₂ -
          24 * (m : 𝕜) ^ 2 * C₁ * C₃ + 12 * (m : 𝕜) ^ 2 * (Q₀₂ - 2) * C₂ ^ 2) := by rfl

end SchroederThreePointDefs

/-! ### 2. Branch Reduction, Error-Constant Identity, and Cascade Transfer -/

section SchroederThreePointTransfer

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [CharZero 𝕜]

/-- If `α` is a zero of `f` of multiplicity `m` and `F` is an analytic `m`-th root germ (`F^m = f`
near `α`), then `schroederThreePointBranchStep m P Q F f` agrees with `threePointWeightStep P Q F`
on a full neighborhood of `α` without regularity hypotheses on `P` or `Q`. -/
theorem schroederThreePointBranchStep_eq_threePointWeightStep (P : 𝕜 → 𝕜) (Q : 𝕜 × 𝕜 → 𝕜)
    {F f : 𝕜 → 𝕜} {α : 𝕜} {m : ℕ} (hf : IsMultipleZero f α m) (hF : AnalyticAt 𝕜 F α)
    (hpow : ∀ᶠ z in 𝓝 α, (F z) ^ m = f z) :
    ∀ᶠ x in 𝓝 α, schroederThreePointBranchStep m P Q F f x = threePointWeightStep P Q F x := by
  have hFs : IsSimpleZero F α := hf.isSimpleZero_of_pow_eq hF hpow
  filter_upwards [schroederStep_eq_newtonStep_of_pow_eq hf hF hpow,
    schroederTwoPointBranchStep_eq_twoPointWeightStep P hf hF hpow,
    hF.eventually_analyticAt, hF.deriv.continuousAt.eventually_ne hFs.deriv_ne_zero,
    hpow.eventually_nhds, eventually_nhdsWithin_iff.mp hFs.eventually_ne_zero_nhdsNE]
    with x hy hz hFx_an hdFx hpow_x hFx_ne
  rcases eq_or_ne x α with rfl | hxα
  · simp [hf.map_eq_zero, hFs.map_eq_zero]
  · rw [schroederThreePointBranchStep_eq_twoPoint, threePointWeightStep_eq_twoPointWeightStep_sub]
    dsimp only; rw [hy, hz]
    rcases eq_or_ne (F (newtonStep F x)) 0 with hFy0 | hFy_ne
    · have hz_eq : twoPointWeightStep P F x = newtonStep F x := by
        rw [twoPointWeightStep_def]; simp [hFy0]
      simp [hz_eq, hFy0]
    · rw [schroeder_three_point_div_deriv_eq (twoPointWeightStep P F x) hf.one_le
        hFx_an.differentiableAt hpow_x (hFx_ne hxα) hdFx hFy_ne]; ring

private lemma simpleThreePointK_eq (P : 𝕜 → 𝕜) {F f : 𝕜 → 𝕜} {α : 𝕜} {m : ℕ}
    (hf : IsMultipleZero f α m) (hFs : IsSimpleZero F α) (hpow : ∀ᶠ z in 𝓝 α, (F z) ^ m = f z) :
    (10 - iteratedDeriv 2 P 0) * simpleTaylorRatio F α 1 ^ 2 - 2 * simpleTaylorRatio F α 2 =
      ((9 + (m : 𝕜) - iteratedDeriv 2 P 0) * multipleTaylorRatio f α m 1 ^ 2 -
        2 * (m : 𝕜) * multipleTaylorRatio f α m 2) / (m : 𝕜) ^ 2 := by
  have hm0 : (m : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr hf.ne_zero
  rw [hf.simpleTaylorRatio_one_of_pow_eq hFs hpow, hf.simpleTaylorRatio_two_of_pow_eq hFs hpow]
  field_simp [hm0]; ring

private lemma transfer_threePoint_errorConst (P : 𝕜 → 𝕜) (Q : 𝕜 × 𝕜 → 𝕜) {F f : 𝕜 → 𝕜}
    {α T₁ T₂ : 𝕜} {m p : ℕ} (hf : IsMultipleZero f α m) (hF : AnalyticAt 𝕜 F α)
    (hpow : ∀ᶠ z in 𝓝 α, (F z) ^ m = f z)
    (hF_err : HasAsymptoticErrorConst (threePointWeightStep P Q F) α p T₁) (hT : T₁ = T₂) :
    HasAsymptoticErrorConst (schroederThreePointBranchStep m P Q F f) α p T₂ := by
  rw [hasAsymptoticErrorConst_iff] at hF_err ⊢
  refine hF_err.congr' ?_ EventuallyEq.rfl
  filter_upwards [schroederThreePointBranchStep_eq_threePointWeightStep P Q hf hF hpow] with x hx
  rw [hx, hT]

/-- Algebraic error-constant transfer identity: for any analytic `m`-th root branch `F` (`F^m = f`
near `α`) at a zero `α` of multiplicity `m`, `simpleThreePointErrorConst P Q F α` equals
`schroederThreePointErrorConst m P Q f α`. -/
theorem IsMultipleZero.simpleThreePointErrorConst_eq_schroederThreePointErrorConst
    (P : 𝕜 → 𝕜) (Q : 𝕜 × 𝕜 → 𝕜) {F f : 𝕜 → 𝕜} {α : 𝕜} {m : ℕ}
    (hf : IsMultipleZero f α m) (hF : AnalyticAt 𝕜 F α) (hpow : ∀ᶠ z in 𝓝 α, (F z) ^ m = f z) :
    simpleThreePointErrorConst P Q F α = schroederThreePointErrorConst m P Q f α := by
  have hFs : IsSimpleZero F α := hf.isSimpleZero_of_pow_eq hF hpow
  have hm0 : (m : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr hf.ne_zero
  have h48 : (48 : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr (by decide)
  have h6 : (6 : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr (by decide)
  rw [simpleThreePointErrorConst_def, schroederThreePointErrorConst_def]; dsimp only
  rw [hf.simpleTaylorRatio_one_of_pow_eq hFs hpow, hf.simpleTaylorRatio_two_of_pow_eq hFs hpow,
    hf.simpleTaylorRatio_three_of_pow_eq hFs hpow]
  field_simp [hm0, two_ne_zero, h6, h48]; ring

section BranchCascade

variable {P : 𝕜 → 𝕜} {Q : 𝕜 × 𝕜 → 𝕜} {F f : 𝕜 → 𝕜} {α : 𝕜} {m : ℕ}

/-- Sixth-order asymptotic error constant of `schroederThreePointBranchStep m P Q F f` under
`P 0 = 1`, `deriv P 0 = 2`, `Q (0, 0) = 1`, and `Q_{1,0} = 2`. -/
theorem IsMultipleZero.hasAsymptoticErrorConst_schroederThreePointBranchStep_six
    (hf : IsMultipleZero f α m) (hF : AnalyticAt 𝕜 F α) (hpow : ∀ᶠ z in 𝓝 α, (F z) ^ m = f z)
    (hP : AnalyticAt 𝕜 P 0) (hQ : AnalyticAt 𝕜 Q (0, 0)) (hP₀ : P 0 = 1) (hP₁ : deriv P 0 = 2)
    (hQ₀₀ : Q (0, 0) = 1) (hQ₁₀ : bivarPartialDeriv 1 0 Q (0, 0) = 2) :
    let C₁ := multipleTaylorRatio f α m 1; let C₂ := multipleTaylorRatio f α m 2
    let P₂ := iteratedDeriv 2 P 0; let K := (9 + (m : 𝕜) - P₂) * C₁ ^ 2 - 2 * (m : 𝕜) * C₂
    HasAsymptoticErrorConst (schroederThreePointBranchStep m P Q F f) α 6
      (C₁ * K * ((1 - bivarPartialDeriv 0 1 Q (0, 0)) * K -
        (bivarPartialDeriv 2 0 Q (0, 0) - P₂ - 2) * C₁ ^ 2) / (4 * (m : 𝕜) ^ 5)) := by
  intro C₁ C₂ P₂ K; have hFs : IsSimpleZero F α := hf.isSimpleZero_of_pow_eq hF hpow
  have hm0 : (m : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr hf.ne_zero
  have h4 : (4 : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr (by decide)
  refine transfer_threePoint_errorConst P Q hf hF hpow
    (hFs.hasAsymptoticErrorConst_threePointWeightStep_six hP hQ hP₀ hP₁ hQ₀₀ hQ₁₀) ?_
  dsimp only [C₁, C₂, P₂, K]
  rw [simpleThreePointK_eq P hf hFs hpow, hf.simpleTaylorRatio_one_of_pow_eq hFs hpow]
  field_simp [hm0, h4]

/-- Seventh-order asymptotic error constant of `schroederThreePointBranchStep m P Q F f` under
`P 0 = 1`, `deriv P 0 = 2`, `Q (0, 0) = 1`, `Q_{1,0} = 2`, `Q_{0,1} = 1`, and `Q_{2,0} = P₂ + 2`. -/
theorem IsMultipleZero.hasAsymptoticErrorConst_schroederThreePointBranchStep_seven
    (hf : IsMultipleZero f α m) (hF : AnalyticAt 𝕜 F α) (hpow : ∀ᶠ z in 𝓝 α, (F z) ^ m = f z)
    (hP : AnalyticAt 𝕜 P 0) (hQ : AnalyticAt 𝕜 Q (0, 0)) (hP₀ : P 0 = 1) (hP₁ : deriv P 0 = 2)
    (hQ₀₀ : Q (0, 0) = 1) (hQ₁₀ : bivarPartialDeriv 1 0 Q (0, 0) = 2)
    (hQ₀₁ : bivarPartialDeriv 0 1 Q (0, 0) = 1)
    (hQ₂₀ : bivarPartialDeriv 2 0 Q (0, 0) = iteratedDeriv 2 P 0 + 2) :
    let C₁ := multipleTaylorRatio f α m 1; let C₂ := multipleTaylorRatio f α m 2
    let P₂ := iteratedDeriv 2 P 0; let P₃ := iteratedDeriv 3 P 0
    let K := (9 + (m : 𝕜) - P₂) * C₁ ^ 2 - 2 * (m : 𝕜) * C₂
    HasAsymptoticErrorConst (schroederThreePointBranchStep m P Q F f) α 7
      (C₁ ^ 2 * K * (3 * (4 - bivarPartialDeriv 1 1 Q (0, 0)) * K -
        (bivarPartialDeriv 3 0 Q (0, 0) - 6 * P₂ - P₃ + 24) * C₁ ^ 2) / (12 * (m : 𝕜) ^ 6)) := by
  intro C₁ C₂ P₂ P₃ K; have hFs : IsSimpleZero F α := hf.isSimpleZero_of_pow_eq hF hpow
  have hm0 : (m : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr hf.ne_zero
  have h12 : (12 : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr (by decide)
  refine transfer_threePoint_errorConst P Q hf hF hpow
    (hFs.hasAsymptoticErrorConst_threePointWeightStep_seven hP hQ hP₀ hP₁ hQ₀₀ hQ₁₀ hQ₀₁ hQ₂₀) ?_
  dsimp only [C₁, C₂, P₂, P₃, K]
  rw [simpleThreePointK_eq P hf hFs hpow, hf.simpleTaylorRatio_one_of_pow_eq hFs hpow]
  field_simp [hm0, h12]

/-- Local convergence order at least `7` of `schroederThreePointBranchStep m P Q F f` under
`P 0 = 1`, `deriv P 0 = 2`, `Q (0, 0) = 1`, `Q_{1,0} = 2`, `Q_{0,1} = 1`, and `Q_{2,0} = P₂ + 2`. -/
theorem IsMultipleZero.hasConvergenceOrderAt_schroederThreePointBranchStep_seven
    (hf : IsMultipleZero f α m) (hF : AnalyticAt 𝕜 F α) (hpow : ∀ᶠ z in 𝓝 α, (F z) ^ m = f z)
    (hP : AnalyticAt 𝕜 P 0) (hQ : AnalyticAt 𝕜 Q (0, 0)) (hP₀ : P 0 = 1) (hP₁ : deriv P 0 = 2)
    (hQ₀₀ : Q (0, 0) = 1) (hQ₁₀ : bivarPartialDeriv 1 0 Q (0, 0) = 2)
    (hQ₀₁ : bivarPartialDeriv 0 1 Q (0, 0) = 1)
    (hQ₂₀ : bivarPartialDeriv 2 0 Q (0, 0) = iteratedDeriv 2 P 0 + 2) :
    HasConvergenceOrderAt (schroederThreePointBranchStep m P Q F f) α 7 :=
  (hf.hasAsymptoticErrorConst_schroederThreePointBranchStep_seven
    hF hpow hP hQ hP₀ hP₁ hQ₀₀ hQ₁₀ hQ₀₁ hQ₂₀).hasConvergenceOrderAt

/-- Seventh-order error constant of `schroederThreePointBranchStep m P Q F f` when `Q_{1,1} = 4`. -/
theorem IsMultipleZero.hasAsymptoticErrorConst_schroederThreePointBranchStep_seven_of_eq
    (hf : IsMultipleZero f α m) (hF : AnalyticAt 𝕜 F α) (hpow : ∀ᶠ z in 𝓝 α, (F z) ^ m = f z)
    (hP : AnalyticAt 𝕜 P 0) (hQ : AnalyticAt 𝕜 Q (0, 0)) (hP₀ : P 0 = 1) (hP₁ : deriv P 0 = 2)
    (hQ₀₀ : Q (0, 0) = 1) (hQ₁₀ : bivarPartialDeriv 1 0 Q (0, 0) = 2)
    (hQ₀₁ : bivarPartialDeriv 0 1 Q (0, 0) = 1)
    (hQ₂₀ : bivarPartialDeriv 2 0 Q (0, 0) = iteratedDeriv 2 P 0 + 2)
    (hQ₁₁ : bivarPartialDeriv 1 1 Q (0, 0) = 4) :
    let C₁ := multipleTaylorRatio f α m 1; let C₂ := multipleTaylorRatio f α m 2
    let P₂ := iteratedDeriv 2 P 0; let P₃ := iteratedDeriv 3 P 0
    HasAsymptoticErrorConst (schroederThreePointBranchStep m P Q F f) α 7
      (-(C₁ ^ 4 * ((9 + (m : 𝕜) - P₂) * C₁ ^ 2 - 2 * (m : 𝕜) * C₂) *
        (bivarPartialDeriv 3 0 Q (0, 0) - 6 * P₂ - P₃ + 24) / (12 * (m : 𝕜) ^ 6))) := by
  intro C₁ C₂ P₂ P₃
  have h7 := hf.hasAsymptoticErrorConst_schroederThreePointBranchStep_seven
    hF hpow hP hQ hP₀ hP₁ hQ₀₀ hQ₁₀ hQ₀₁ hQ₂₀
  dsimp only at h7; rw [hQ₁₁] at h7; convert h7 using 1; dsimp only [C₁, C₂, P₂, P₃]; ring

/-- Eighth-order asymptotic error constant `schroederThreePointErrorConst m P Q f α` of
`schroederThreePointBranchStep m P Q F f` under the sharp eighth-order weight conditions. -/
theorem IsMultipleZero.hasAsymptoticErrorConst_schroederThreePointBranchStep
    (hf : IsMultipleZero f α m) (hF : AnalyticAt 𝕜 F α) (hpow : ∀ᶠ z in 𝓝 α, (F z) ^ m = f z)
    (hP : AnalyticAt 𝕜 P 0) (hQ : AnalyticAt 𝕜 Q (0, 0)) (hP₀ : P 0 = 1) (hP₁ : deriv P 0 = 2)
    (hQ₀₀ : Q (0, 0) = 1) (hQ₁₀ : bivarPartialDeriv 1 0 Q (0, 0) = 2)
    (hQ₀₁ : bivarPartialDeriv 0 1 Q (0, 0) = 1)
    (hQ₂₀ : bivarPartialDeriv 2 0 Q (0, 0) = iteratedDeriv 2 P 0 + 2)
    (hQ₁₁ : bivarPartialDeriv 1 1 Q (0, 0) = 4)
    (hQ₃₀ : bivarPartialDeriv 3 0 Q (0, 0) = 6 * iteratedDeriv 2 P 0 + iteratedDeriv 3 P 0 - 24) :
    HasAsymptoticErrorConst (schroederThreePointBranchStep m P Q F f) α 8
      (schroederThreePointErrorConst m P Q f α) :=
  transfer_threePoint_errorConst P Q hf hF hpow
    ((hf.isSimpleZero_of_pow_eq hF hpow).hasAsymptoticErrorConst_threePointWeightStep
      hP hQ hP₀ hP₁ hQ₀₀ hQ₁₀ hQ₀₁ hQ₂₀ hQ₁₁ hQ₃₀)
    (hf.simpleThreePointErrorConst_eq_schroederThreePointErrorConst P Q hF hpow)

/-- Local convergence order at least `8` of `schroederThreePointBranchStep m P Q F f`. -/
theorem IsMultipleZero.hasConvergenceOrderAt_schroederThreePointBranchStep
    (hf : IsMultipleZero f α m) (hF : AnalyticAt 𝕜 F α) (hpow : ∀ᶠ z in 𝓝 α, (F z) ^ m = f z)
    (hP : AnalyticAt 𝕜 P 0) (hQ : AnalyticAt 𝕜 Q (0, 0)) (hP₀ : P 0 = 1) (hP₁ : deriv P 0 = 2)
    (hQ₀₀ : Q (0, 0) = 1) (hQ₁₀ : bivarPartialDeriv 1 0 Q (0, 0) = 2)
    (hQ₀₁ : bivarPartialDeriv 0 1 Q (0, 0) = 1)
    (hQ₂₀ : bivarPartialDeriv 2 0 Q (0, 0) = iteratedDeriv 2 P 0 + 2)
    (hQ₁₁ : bivarPartialDeriv 1 1 Q (0, 0) = 4)
    (hQ₃₀ : bivarPartialDeriv 3 0 Q (0, 0) = 6 * iteratedDeriv 2 P 0 + iteratedDeriv 3 P 0 - 24) :
    HasConvergenceOrderAt (schroederThreePointBranchStep m P Q F f) α 8 :=
  (hf.hasAsymptoticErrorConst_schroederThreePointBranchStep
    hF hpow hP hQ hP₀ hP₁ hQ₀₀ hQ₁₀ hQ₀₁ hQ₂₀ hQ₁₁ hQ₃₀).hasConvergenceOrderAt

/-- Local ball invariance and eighth-order iterate convergence of
`schroederThreePointBranchStep m P Q F f` around `α`. -/
theorem IsMultipleZero.exists_ball_iterate_tendsto_schroederThreePointBranchStep
    (hf : IsMultipleZero f α m) (hF : AnalyticAt 𝕜 F α) (hpow : ∀ᶠ z in 𝓝 α, (F z) ^ m = f z)
    (hP : AnalyticAt 𝕜 P 0) (hQ : AnalyticAt 𝕜 Q (0, 0)) (hP₀ : P 0 = 1) (hP₁ : deriv P 0 = 2)
    (hQ₀₀ : Q (0, 0) = 1) (hQ₁₀ : bivarPartialDeriv 1 0 Q (0, 0) = 2)
    (hQ₀₁ : bivarPartialDeriv 0 1 Q (0, 0) = 1)
    (hQ₂₀ : bivarPartialDeriv 2 0 Q (0, 0) = iteratedDeriv 2 P 0 + 2)
    (hQ₁₁ : bivarPartialDeriv 1 1 Q (0, 0) = 4)
    (hQ₃₀ : bivarPartialDeriv 3 0 Q (0, 0) = 6 * iteratedDeriv 2 P 0 + iteratedDeriv 3 P 0 - 24) :
    ∃ δ > 0, ∃ C ≥ 0, ∀ x₀, ‖x₀ - α‖ < δ →
      (∀ k, ‖(schroederThreePointBranchStep m P Q F f)^[k] x₀ - α‖ < δ) ∧
      (∀ k, ‖(schroederThreePointBranchStep m P Q F f)^[k + 1] x₀ - α‖ ≤
        C * ‖(schroederThreePointBranchStep m P Q F f)^[k] x₀ - α‖ ^ 8) ∧
      Filter.Tendsto (fun k ↦ (schroederThreePointBranchStep m P Q F f)^[k] x₀)
        Filter.atTop (𝓝 α) :=
  (hf.hasConvergenceOrderAt_schroederThreePointBranchStep
    hF hpow hP hQ hP₀ hP₁ hQ₀₀ hQ₁₀ hQ₀₁ hQ₂₀ hQ₁₁ hQ₃₀).exists_ball_iterate_tendsto (by decide)

end BranchCascade

end SchroederThreePointTransfer

/-! ### 3. Canonical Complex Schröder Step and Principal-Root Realization -/

section ComplexSchroederThreePoint

/-- Canonical complex three-point Schröder root-ratio step on `schroederRoot f α m`. -/
noncomputable def schroederThreePointStep (m : ℕ) (P : ℂ → ℂ) (Q : ℂ × ℂ → ℂ) (f : ℂ → ℂ)
    (α x : ℂ) : ℂ := schroederThreePointBranchStep m P Q (schroederRoot f α m) f x

/-- Unfolding equation for `schroederThreePointStep`. -/
theorem schroederThreePointStep_def (m : ℕ) (P : ℂ → ℂ) (Q : ℂ × ℂ → ℂ) (f : ℂ → ℂ) (α x : ℂ) :
    schroederThreePointStep m P Q f α x =
      schroederThreePointBranchStep m P Q (schroederRoot f α m) f x := by rfl

@[simp, grind =]
theorem schroederThreePointStep_of_map_eq_zero (m : ℕ) (P : ℂ → ℂ) (Q : ℂ × ℂ → ℂ) {f : ℂ → ℂ}
    (α : ℂ) {x : ℂ} (hx : f x = 0) : schroederThreePointStep m P Q f α x = x := by
  simp [schroederThreePointStep_def, hx]

/-- Branch-independence of `schroederThreePointBranchStep`: when `P` is continuous at `0`, any
analytic `m`-th root germ `F` (`F^m = f` near `α`) produces the exact same three-point iteration
map near `α` as `schroederThreePointStep m P Q f α`. -/
theorem IsMultipleZero.eventually_schroederThreePointBranchStep_eq
    {P F f : ℂ → ℂ} (Q : ℂ × ℂ → ℂ) {α : ℂ} {m : ℕ} (h : IsMultipleZero f α m)
    (hF : AnalyticAt ℂ F α) (hpow : ∀ᶠ z in 𝓝 α, (F z) ^ m = f z) (hP : ContinuousAt P 0) :
    ∀ᶠ x in 𝓝 α, schroederThreePointBranchStep m P Q F f x =
      schroederThreePointStep m P Q f α x := by
  obtain ⟨U, hU_nhds, hdiv⟩ := h.exists_nhds_div_eq_div_schroederRoot hF hpow
  have hFs : IsSimpleZero F α := h.isSimpleZero_of_pow_eq hF hpow
  have hN_cont : ContinuousAt (newtonStep F) α := by
    rw [funext (newtonStep_def F)]
    exact continuousAt_id.sub (hF.continuousAt.div hF.deriv.continuousAt hFs.deriv_ne_zero)
  have hN_tendsto : Tendsto (newtonStep F) (𝓝 α) (𝓝 α) := by
    simpa [hFs.newtonStep_self] using hN_cont.tendsto
  have hu_tendsto : Tendsto (fun x ↦ F (newtonStep F x) / F x) (𝓝 α) (𝓝 0) := by
    simpa [coeff_monomial] using hFs.hasJetAt_newtonRatio.tendsto_coeff_zero
  have hz_tendsto : Tendsto (twoPointWeightStep P F) (𝓝 α) (𝓝 α) := by
    have hFy0 : Tendsto (fun x ↦ F (newtonStep F x)) (𝓝 α) (𝓝 0) := by
      rw [← hFs.map_eq_zero]; exact hF.continuousAt.tendsto.comp hN_tendsto
    have hquot0 : Tendsto (fun x ↦ F (newtonStep F x) / deriv F x) (𝓝 α) (𝓝 0) := by
      rw [show (0 : ℂ) = 0 / deriv F α by simp]
      exact Tendsto.div hFy0 hF.deriv.continuousAt.tendsto hFs.deriv_ne_zero
    have hsub : Tendsto (fun x ↦ newtonStep F x -
        P (F (newtonStep F x) / F x) * (F (newtonStep F x) / deriv F x))
        (𝓝 α) (𝓝 (α - P 0 * 0)) := hN_tendsto.sub ((hP.tendsto.comp hu_tendsto).mul hquot0)
    rw [mul_zero, sub_zero] at hsub; exact (funext (twoPointWeightStep_def P F)).symm ▸ hsub
  filter_upwards [hU_nhds, schroederStep_eq_newtonStep_of_pow_eq h hF hpow,
    hN_tendsto.eventually hU_nhds, schroederTwoPointBranchStep_eq_twoPointWeightStep P h hF hpow,
    hz_tendsto.eventually hU_nhds, h.eventually_schroederTwoPointBranchStep_eq hF hpow (P := P)]
    with x hxU hy hyU hzF hzU hz_eq
  rw [schroederThreePointStep_def, schroederThreePointBranchStep_eq_twoPoint,
    schroederThreePointBranchStep_eq_twoPoint]; dsimp only
  rw [← schroederTwoPointStep_def, ← hz_eq, hdiv x hxU (schroederStep m f x) (hy ▸ hyU),
    hdiv (schroederStep m f x) (hy ▸ hyU) (schroederTwoPointBranchStep m P F f x) (hzF ▸ hzU)]

section ComplexCascade

variable {P : ℂ → ℂ} {Q : ℂ × ℂ → ℂ} {f : ℂ → ℂ} {α : ℂ} {m : ℕ}

/-- Sixth-order asymptotic error constant of `schroederThreePointStep m P Q f α`. -/
theorem IsMultipleZero.hasAsymptoticErrorConst_schroederThreePointStep_six
    (h : IsMultipleZero f α m)
    (hP : AnalyticAt ℂ P 0) (hQ : AnalyticAt ℂ Q (0, 0)) (hP₀ : P 0 = 1) (hP₁ : deriv P 0 = 2)
    (hQ₀₀ : Q (0, 0) = 1) (hQ₁₀ : bivarPartialDeriv 1 0 Q (0, 0) = 2) :
    let C₁ := multipleTaylorRatio f α m 1; let C₂ := multipleTaylorRatio f α m 2
    let P₂ := iteratedDeriv 2 P 0; let K := (9 + (m : ℂ) - P₂) * C₁ ^ 2 - 2 * (m : ℂ) * C₂
    HasAsymptoticErrorConst (schroederThreePointStep m P Q f α) α 6
      (C₁ * K * ((1 - bivarPartialDeriv 0 1 Q (0, 0)) * K -
        (bivarPartialDeriv 2 0 Q (0, 0) - P₂ - 2) * C₁ ^ 2) / (4 * (m : ℂ) ^ 5)) :=
  h.hasAsymptoticErrorConst_schroederThreePointBranchStep_six h.analyticAt_schroederRoot
    h.schroederRoot_pow_eq hP hQ hP₀ hP₁ hQ₀₀ hQ₁₀

/-- Seventh-order asymptotic error constant of `schroederThreePointStep m P Q f α`. -/
theorem IsMultipleZero.hasAsymptoticErrorConst_schroederThreePointStep_seven
    (h : IsMultipleZero f α m)
    (hP : AnalyticAt ℂ P 0) (hQ : AnalyticAt ℂ Q (0, 0)) (hP₀ : P 0 = 1) (hP₁ : deriv P 0 = 2)
    (hQ₀₀ : Q (0, 0) = 1) (hQ₁₀ : bivarPartialDeriv 1 0 Q (0, 0) = 2)
    (hQ₀₁ : bivarPartialDeriv 0 1 Q (0, 0) = 1)
    (hQ₂₀ : bivarPartialDeriv 2 0 Q (0, 0) = iteratedDeriv 2 P 0 + 2) :
    let C₁ := multipleTaylorRatio f α m 1; let C₂ := multipleTaylorRatio f α m 2
    let P₂ := iteratedDeriv 2 P 0; let P₃ := iteratedDeriv 3 P 0
    let K := (9 + (m : ℂ) - P₂) * C₁ ^ 2 - 2 * (m : ℂ) * C₂
    HasAsymptoticErrorConst (schroederThreePointStep m P Q f α) α 7
      (C₁ ^ 2 * K * (3 * (4 - bivarPartialDeriv 1 1 Q (0, 0)) * K -
        (bivarPartialDeriv 3 0 Q (0, 0) - 6 * P₂ - P₃ + 24) * C₁ ^ 2) / (12 * (m : ℂ) ^ 6)) :=
  h.hasAsymptoticErrorConst_schroederThreePointBranchStep_seven h.analyticAt_schroederRoot
    h.schroederRoot_pow_eq hP hQ hP₀ hP₁ hQ₀₀ hQ₁₀ hQ₀₁ hQ₂₀

/-- Local convergence order at least `7` of `schroederThreePointStep m P Q f α`. -/
theorem IsMultipleZero.hasConvergenceOrderAt_schroederThreePointStep_seven
    (h : IsMultipleZero f α m)
    (hP : AnalyticAt ℂ P 0) (hQ : AnalyticAt ℂ Q (0, 0)) (hP₀ : P 0 = 1) (hP₁ : deriv P 0 = 2)
    (hQ₀₀ : Q (0, 0) = 1) (hQ₁₀ : bivarPartialDeriv 1 0 Q (0, 0) = 2)
    (hQ₀₁ : bivarPartialDeriv 0 1 Q (0, 0) = 1)
    (hQ₂₀ : bivarPartialDeriv 2 0 Q (0, 0) = iteratedDeriv 2 P 0 + 2) :
    HasConvergenceOrderAt (schroederThreePointStep m P Q f α) α 7 :=
  (h.hasAsymptoticErrorConst_schroederThreePointStep_seven
    hP hQ hP₀ hP₁ hQ₀₀ hQ₁₀ hQ₀₁ hQ₂₀).hasConvergenceOrderAt

/-- Seventh-order asymptotic error constant of `schroederThreePointStep m P Q f α` when
`Q_{1,1} = 4`. -/
theorem IsMultipleZero.hasAsymptoticErrorConst_schroederThreePointStep_seven_of_eq
    (h : IsMultipleZero f α m)
    (hP : AnalyticAt ℂ P 0) (hQ : AnalyticAt ℂ Q (0, 0)) (hP₀ : P 0 = 1) (hP₁ : deriv P 0 = 2)
    (hQ₀₀ : Q (0, 0) = 1) (hQ₁₀ : bivarPartialDeriv 1 0 Q (0, 0) = 2)
    (hQ₀₁ : bivarPartialDeriv 0 1 Q (0, 0) = 1)
    (hQ₂₀ : bivarPartialDeriv 2 0 Q (0, 0) = iteratedDeriv 2 P 0 + 2)
    (hQ₁₁ : bivarPartialDeriv 1 1 Q (0, 0) = 4) :
    let C₁ := multipleTaylorRatio f α m 1; let C₂ := multipleTaylorRatio f α m 2
    let P₂ := iteratedDeriv 2 P 0; let P₃ := iteratedDeriv 3 P 0
    HasAsymptoticErrorConst (schroederThreePointStep m P Q f α) α 7
      (-(C₁ ^ 4 * ((9 + (m : ℂ) - P₂) * C₁ ^ 2 - 2 * (m : ℂ) * C₂) *
        (bivarPartialDeriv 3 0 Q (0, 0) - 6 * P₂ - P₃ + 24) / (12 * (m : ℂ) ^ 6))) :=
  h.hasAsymptoticErrorConst_schroederThreePointBranchStep_seven_of_eq h.analyticAt_schroederRoot
    h.schroederRoot_pow_eq hP hQ hP₀ hP₁ hQ₀₀ hQ₁₀ hQ₀₁ hQ₂₀ hQ₁₁

/-- Exact eighth-order asymptotic error constant `schroederThreePointErrorConst m P Q f α` of
`schroederThreePointStep m P Q f α`. -/
theorem IsMultipleZero.hasAsymptoticErrorConst_schroederThreePointStep
    (h : IsMultipleZero f α m)
    (hP : AnalyticAt ℂ P 0) (hQ : AnalyticAt ℂ Q (0, 0)) (hP₀ : P 0 = 1) (hP₁ : deriv P 0 = 2)
    (hQ₀₀ : Q (0, 0) = 1) (hQ₁₀ : bivarPartialDeriv 1 0 Q (0, 0) = 2)
    (hQ₀₁ : bivarPartialDeriv 0 1 Q (0, 0) = 1)
    (hQ₂₀ : bivarPartialDeriv 2 0 Q (0, 0) = iteratedDeriv 2 P 0 + 2)
    (hQ₁₁ : bivarPartialDeriv 1 1 Q (0, 0) = 4)
    (hQ₃₀ : bivarPartialDeriv 3 0 Q (0, 0) = 6 * iteratedDeriv 2 P 0 + iteratedDeriv 3 P 0 - 24) :
    HasAsymptoticErrorConst (schroederThreePointStep m P Q f α) α 8
      (schroederThreePointErrorConst m P Q f α) :=
  h.hasAsymptoticErrorConst_schroederThreePointBranchStep h.analyticAt_schroederRoot
    h.schroederRoot_pow_eq hP hQ hP₀ hP₁ hQ₀₀ hQ₁₀ hQ₀₁ hQ₂₀ hQ₁₁ hQ₃₀

/-- Local convergence order at least `8` of `schroederThreePointStep m P Q f α`. -/
theorem IsMultipleZero.hasConvergenceOrderAt_schroederThreePointStep
    (h : IsMultipleZero f α m)
    (hP : AnalyticAt ℂ P 0) (hQ : AnalyticAt ℂ Q (0, 0)) (hP₀ : P 0 = 1) (hP₁ : deriv P 0 = 2)
    (hQ₀₀ : Q (0, 0) = 1) (hQ₁₀ : bivarPartialDeriv 1 0 Q (0, 0) = 2)
    (hQ₀₁ : bivarPartialDeriv 0 1 Q (0, 0) = 1)
    (hQ₂₀ : bivarPartialDeriv 2 0 Q (0, 0) = iteratedDeriv 2 P 0 + 2)
    (hQ₁₁ : bivarPartialDeriv 1 1 Q (0, 0) = 4)
    (hQ₃₀ : bivarPartialDeriv 3 0 Q (0, 0) = 6 * iteratedDeriv 2 P 0 + iteratedDeriv 3 P 0 - 24) :
    HasConvergenceOrderAt (schroederThreePointStep m P Q f α) α 8 :=
  (h.hasAsymptoticErrorConst_schroederThreePointStep
    hP hQ hP₀ hP₁ hQ₀₀ hQ₁₀ hQ₀₁ hQ₂₀ hQ₁₁ hQ₃₀).hasConvergenceOrderAt

/-- Local ball invariance and eighth-order iterate convergence of
`schroederThreePointStep m P Q f α` around a complex multiple zero `α`. -/
theorem IsMultipleZero.exists_ball_iterate_tendsto_schroederThreePointStep
    (h : IsMultipleZero f α m)
    (hP : AnalyticAt ℂ P 0) (hQ : AnalyticAt ℂ Q (0, 0)) (hP₀ : P 0 = 1) (hP₁ : deriv P 0 = 2)
    (hQ₀₀ : Q (0, 0) = 1) (hQ₁₀ : bivarPartialDeriv 1 0 Q (0, 0) = 2)
    (hQ₀₁ : bivarPartialDeriv 0 1 Q (0, 0) = 1)
    (hQ₂₀ : bivarPartialDeriv 2 0 Q (0, 0) = iteratedDeriv 2 P 0 + 2)
    (hQ₁₁ : bivarPartialDeriv 1 1 Q (0, 0) = 4)
    (hQ₃₀ : bivarPartialDeriv 3 0 Q (0, 0) = 6 * iteratedDeriv 2 P 0 + iteratedDeriv 3 P 0 - 24) :
    ∃ δ > 0, ∃ C ≥ 0, ∀ x₀, ‖x₀ - α‖ < δ →
      (∀ k, ‖(schroederThreePointStep m P Q f α)^[k] x₀ - α‖ < δ) ∧
      (∀ k, ‖(schroederThreePointStep m P Q f α)^[k + 1] x₀ - α‖ ≤
        C * ‖(schroederThreePointStep m P Q f α)^[k] x₀ - α‖ ^ 8) ∧
      Filter.Tendsto (fun k ↦ (schroederThreePointStep m P Q f α)^[k] x₀) Filter.atTop (𝓝 α) :=
  (h.hasConvergenceOrderAt_schroederThreePointStep
    hP hQ hP₀ hP₁ hQ₀₀ hQ₁₀ hQ₀₁ hQ₂₀ hQ₁₁ hQ₃₀).exists_ball_iterate_tendsto (by decide)

end ComplexCascade

/-- `α`-free principal-root multiple-zero three-point step on `ℂ`, computing both root ratios via
`principalRoot m (f y / f x)` and `principalRoot m (f z / f y)`. -/
noncomputable def principalThreePointStep (m : ℕ) (P : ℂ → ℂ) (Q : ℂ × ℂ → ℂ) (f : ℂ → ℂ)
    (x : ℂ) : ℂ :=
  let y := schroederStep m f x; let u := principalRoot m (f y / f x)
  let z := y - (m : ℂ) * u * P u * (f x / deriv f x); let v := principalRoot m (f z / f y)
  z - (m : ℂ) * u * v * Q (u, v) * (f x / deriv f x)

/-- Unfolding equation for `principalThreePointStep`. -/
theorem principalThreePointStep_def (m : ℕ) (P : ℂ → ℂ) (Q : ℂ × ℂ → ℂ) (f : ℂ → ℂ) (x : ℂ) :
    principalThreePointStep m P Q f x =
      let y := schroederStep m f x; let u := principalRoot m (f y / f x)
      let z := y - (m : ℂ) * u * P u * (f x / deriv f x); let v := principalRoot m (f z / f y)
      z - (m : ℂ) * u * v * Q (u, v) * (f x / deriv f x) := by rfl

@[simp, grind =]
theorem principalThreePointStep_of_map_eq_zero (m : ℕ) (P : ℂ → ℂ) (Q : ℂ × ℂ → ℂ) {f : ℂ → ℂ}
    {x : ℂ} (hx : f x = 0) : principalThreePointStep m P Q f x = x := by
  simp [principalThreePointStep_def, hx]

/-- At multiplicity `m = 1`, `principalThreePointStep 1 P Q f` coincides identically with
`schroederThreePointStep 1 P Q f α` everywhere on `ℂ`. -/
theorem IsMultipleZero.principalThreePointStep_one_eq_schroederThreePointStep {f : ℂ → ℂ}
    {α : ℂ} (h : IsMultipleZero f α 1) (P : ℂ → ℂ) (Q : ℂ × ℂ → ℂ) (x : ℂ) :
    principalThreePointStep 1 P Q f x = schroederThreePointStep 1 P Q f α x := by
  have hS (z : ℂ) : schroederRoot f α 1 z = f z := by simpa using h.schroederRoot_pow_eq_apply z
  simp [principalThreePointStep_def, schroederThreePointStep_def,
    schroederThreePointBranchStep_def, hS]

/-- Pointwise sectorial agreement on the half-open principal sector `(-π / m, π / m]` for both
`S y / S x` and `S z / S y` (`S = schroederRoot f α m`, `y = schroederStep m f x`,
`z = schroederTwoPointStep m P f α x`). -/
theorem IsMultipleZero.principalThreePointStep_eq_schroederThreePointStep_of_mem_sector
    {f : ℂ → ℂ} {α : ℂ} {m : ℕ} (h : IsMultipleZero f α m) (P : ℂ → ℂ) (Q : ℂ × ℂ → ℂ) {x : ℂ}
    (hu_lo : -Real.pi / (m : ℝ) <
      Complex.arg (schroederRoot f α m (schroederStep m f x) / schroederRoot f α m x))
    (hu_hi : Complex.arg (schroederRoot f α m (schroederStep m f x) / schroederRoot f α m x) ≤
      Real.pi / (m : ℝ))
    (hv_lo : -Real.pi / (m : ℝ) <
      Complex.arg (schroederRoot f α m (schroederTwoPointStep m P f α x) /
        schroederRoot f α m (schroederStep m f x)))
    (hv_hi : Complex.arg (schroederRoot f α m (schroederTwoPointStep m P f α x) /
        schroederRoot f α m (schroederStep m f x)) ≤ Real.pi / (m : ℝ)) :
    principalThreePointStep m P Q f x = schroederThreePointStep m P Q f α x := by
  set y := schroederStep m f x; set z := schroederTwoPointStep m P f α x
  have hz : principalTwoPointStep m P f x = z :=
    h.principalTwoPointStep_eq_schroederTwoPointStep_of_mem_sector P hu_lo hu_hi
  have hu : principalRoot m (f y / f x) = schroederRoot f α m y / schroederRoot f α m x := by
    rw [← schroeder_div_pow_eq (h.schroederRoot_pow_eq_apply y) (h.schroederRoot_pow_eq_apply x)]
    exact principalRoot_pow_of_mem_sector h.one_le hu_lo hu_hi
  have hv : principalRoot m (f z / f y) = schroederRoot f α m z / schroederRoot f α m y := by
    rw [← schroeder_div_pow_eq (h.schroederRoot_pow_eq_apply z) (h.schroederRoot_pow_eq_apply y)]
    exact principalRoot_pow_of_mem_sector h.one_le hv_lo hv_hi
  rw [principalThreePointStep_def, schroederThreePointStep_def,
    schroederThreePointBranchStep_eq_twoPoint]; dsimp only
  rw [show y - (m : ℂ) * principalRoot m (f y / f x) * P (principalRoot m (f y / f x)) *
      (f x / deriv f x) = principalTwoPointStep m P f x by rw [principalTwoPointStep_def],
    hz, ← schroederTwoPointStep_def, show schroederStep m f x = y from rfl,
    show schroederTwoPointStep m P f α x = z from rfl, hu, hv]

/-- Pointwise open-sector agreement when both `|Complex.arg (S y / S x)| < π / m` and
`|Complex.arg (S z / S y)| < π / m`. -/
theorem IsMultipleZero.principalThreePointStep_eq_schroederThreePointStep_of_abs_arg_lt
    {f : ℂ → ℂ} {α : ℂ} {m : ℕ} (h : IsMultipleZero f α m) (P : ℂ → ℂ) (Q : ℂ × ℂ → ℂ) {x : ℂ}
    (hu_arg : |Complex.arg (schroederRoot f α m (schroederStep m f x) /
      schroederRoot f α m x)| < Real.pi / (m : ℝ))
    (hv_arg : |Complex.arg (schroederRoot f α m (schroederTwoPointStep m P f α x) /
      schroederRoot f α m (schroederStep m f x))| < Real.pi / (m : ℝ)) :
    principalThreePointStep m P Q f x = schroederThreePointStep m P Q f α x := by
  obtain ⟨hu_lo, hu_hi⟩ := abs_lt.mp hu_arg; obtain ⟨hv_lo, hv_hi⟩ := abs_lt.mp hv_arg
  exact h.principalThreePointStep_eq_schroederThreePointStep_of_mem_sector P Q
    (by rwa [neg_div]) hu_hi.le (by rwa [neg_div]) hv_hi.le

/-- Principal-root product identity: when `schroederRoot f α m y ≠ 0` and the composite ratio
`(S y / S x) * (S z / S y)` lies in `(-π / m, π / m]`,
`principalRoot m (f z / f x) = (S y / S x) * (S z / S y)`. -/
theorem IsMultipleZero.principalRoot_three_point_div_eq
    {f : ℂ → ℂ} {α : ℂ} {m : ℕ} (h : IsMultipleZero f α m) (x : ℂ) {y : ℂ} (z : ℂ)
    (hSy : schroederRoot f α m y ≠ 0)
    (hlo : -Real.pi / (m : ℝ) <
      Complex.arg ((schroederRoot f α m y / schroederRoot f α m x) *
        (schroederRoot f α m z / schroederRoot f α m y)))
    (hhi : Complex.arg ((schroederRoot f α m y / schroederRoot f α m x) *
        (schroederRoot f α m z / schroederRoot f α m y)) ≤ Real.pi / (m : ℝ)) :
    principalRoot m (f z / f x) =
      (schroederRoot f α m y / schroederRoot f α m x) *
        (schroederRoot f α m z / schroederRoot f α m y) := by
  rw [← schroeder_three_point_div_eq (schroederRoot f α m) x z hSy] at hlo hhi ⊢
  rw [← schroeder_div_pow_eq (h.schroederRoot_pow_eq_apply z) (h.schroederRoot_pow_eq_apply x)]
  exact principalRoot_pow_of_mem_sector h.one_le hlo hhi

end ComplexSchroederThreePoint

/-! ### 4. Real Odd-Multiplicity Three-Point Step -/

section OddRealThreePoint

/-- `α`-free signed odd-root multiple-zero three-point step on `ℝ`, computing both root ratios via
`oddRealRoot m (f y / f x)` and `oddRealRoot m (f z / f y)`. -/
noncomputable def oddRealThreePointStep (m : ℕ) (P : ℝ → ℝ) (Q : ℝ × ℝ → ℝ) (f : ℝ → ℝ)
    (x : ℝ) : ℝ :=
  let y := schroederStep m f x; let u := oddRealRoot m (f y / f x)
  let z := y - (m : ℝ) * u * P u * (f x / deriv f x); let v := oddRealRoot m (f z / f y)
  z - (m : ℝ) * u * v * Q (u, v) * (f x / deriv f x)

/-- Unfolding equation for `oddRealThreePointStep`. -/
theorem oddRealThreePointStep_def (m : ℕ) (P : ℝ → ℝ) (Q : ℝ × ℝ → ℝ) (f : ℝ → ℝ) (x : ℝ) :
    oddRealThreePointStep m P Q f x =
      let y := schroederStep m f x; let u := oddRealRoot m (f y / f x)
      let z := y - (m : ℝ) * u * P u * (f x / deriv f x); let v := oddRealRoot m (f z / f y)
      z - (m : ℝ) * u * v * Q (u, v) * (f x / deriv f x) := by rfl

@[simp, grind =]
theorem oddRealThreePointStep_of_map_eq_zero (m : ℕ) (P : ℝ → ℝ) (Q : ℝ × ℝ → ℝ) {f : ℝ → ℝ}
    {x : ℝ} (hx : f x = 0) : oddRealThreePointStep m P Q f x = x := by
  simp [oddRealThreePointStep_def, hx]

private lemma analyticAt_oddRealRoot_comp {g : ℝ → ℝ} {α : ℝ} (m : ℕ)
    (hg : AnalyticAt ℝ g α) (hg0 : g α ≠ 0) :
    AnalyticAt ℝ (fun x ↦ oddRealRoot m (g x)) α := by
  rcases lt_or_gt_of_ne hg0 with hneg | hpos
  · have han : AnalyticAt ℝ (fun x ↦ -Real.exp (Real.log (-g x) * (1 / (m : ℝ)))) α :=
      (((hg.neg.log (neg_pos.mpr hneg)).mul analyticAt_const).rexp').neg
    refine han.congr ?_
    filter_upwards [hg.continuousAt.eventually (gt_mem_nhds hneg)] with x hx
    rw [oddRealRoot_of_neg hx, Real.rpow_def_of_pos (neg_pos.mpr hx)]
  · have han : AnalyticAt ℝ (fun x ↦ Real.exp (Real.log (g x) * (1 / (m : ℝ)))) α :=
      ((hg.log hpos).mul analyticAt_const).rexp'
    refine han.congr ?_
    filter_upwards [hg.continuousAt.eventually (lt_mem_nhds hpos)] with x hx
    rw [oddRealRoot_of_nonneg hx.le, Real.rpow_def_of_pos hx]

private lemma oddRealSchroederThreePoint_props {f : ℝ → ℝ} {α : ℝ} {m : ℕ}
    (hm : Odd m) (h : IsMultipleZero f α m) (P : ℝ → ℝ) (Q : ℝ × ℝ → ℝ) :
    let F : ℝ → ℝ := fun z ↦ (z - α) * oddRealRoot m (multipleZeroCofactor f α m z)
    AnalyticAt ℝ F α ∧ (∀ z, (F z) ^ m = f z) ∧
      oddRealThreePointStep m P Q f = schroederThreePointBranchStep m P Q F f := by
  intro F
  have hF_an : AnalyticAt ℝ F α := (analyticAt_id.sub analyticAt_const).mul
    (analyticAt_oddRealRoot_comp m h.analyticAt_cofactor h.cofactor_ne_zero)
  have hF_pow : ∀ z, (F z) ^ m = f z := fun z ↦ by
    rw [mul_pow, pow_oddRealRoot hm, ← h.eq_pow_mul_cofactor z]
  refine ⟨hF_an, hF_pow, ?_⟩; ext x
  simp only [oddRealThreePointStep_def, schroederThreePointBranchStep_def]
  have hu : oddRealRoot m (f (schroederStep m f x) / f x) = F (schroederStep m f x) / F x := by
    rw [← schroeder_div_pow_eq (hF_pow _) (hF_pow _), oddRealRoot_pow hm]
  rw [hu]
  set z := schroederStep m f x - (m : ℝ) * (F (schroederStep m f x) / F x) *
    P (F (schroederStep m f x) / F x) * (f x / deriv f x)
  rw [← schroeder_div_pow_eq (hF_pow z) (hF_pow (schroederStep m f x)), oddRealRoot_pow hm]

section OddRealCascade

variable {P : ℝ → ℝ} {Q : ℝ × ℝ → ℝ} {f : ℝ → ℝ} {α : ℝ} {m : ℕ}

/-- Sixth-order asymptotic error constant of `oddRealThreePointStep m P Q f` on `ℝ` for odd `m`. -/
theorem IsMultipleZero.hasAsymptoticErrorConst_oddRealThreePointStep_six
    (hm : Odd m) (h : IsMultipleZero f α m)
    (hP : AnalyticAt ℝ P 0) (hQ : AnalyticAt ℝ Q (0, 0)) (hP₀ : P 0 = 1) (hP₁ : deriv P 0 = 2)
    (hQ₀₀ : Q (0, 0) = 1) (hQ₁₀ : bivarPartialDeriv 1 0 Q (0, 0) = 2) :
    let C₁ := multipleTaylorRatio f α m 1; let C₂ := multipleTaylorRatio f α m 2
    let P₂ := iteratedDeriv 2 P 0; let K := (9 + (m : ℝ) - P₂) * C₁ ^ 2 - 2 * (m : ℝ) * C₂
    HasAsymptoticErrorConst (oddRealThreePointStep m P Q f) α 6
      (C₁ * K * ((1 - bivarPartialDeriv 0 1 Q (0, 0)) * K -
        (bivarPartialDeriv 2 0 Q (0, 0) - P₂ - 2) * C₁ ^ 2) / (4 * (m : ℝ) ^ 5)) := by
  obtain ⟨hF_an, hF_pow, hstep_eq⟩ := oddRealSchroederThreePoint_props hm h P Q; rw [hstep_eq]
  exact h.hasAsymptoticErrorConst_schroederThreePointBranchStep_six hF_an
    (Eventually.of_forall hF_pow) hP hQ hP₀ hP₁ hQ₀₀ hQ₁₀

/-- Seventh-order asymptotic error constant of `oddRealThreePointStep m P Q f` on `ℝ` for odd `m`
when `Q_{1,1} = 4`. -/
theorem IsMultipleZero.hasAsymptoticErrorConst_oddRealThreePointStep_seven_of_eq
    (hm : Odd m) (h : IsMultipleZero f α m)
    (hP : AnalyticAt ℝ P 0) (hQ : AnalyticAt ℝ Q (0, 0)) (hP₀ : P 0 = 1) (hP₁ : deriv P 0 = 2)
    (hQ₀₀ : Q (0, 0) = 1) (hQ₁₀ : bivarPartialDeriv 1 0 Q (0, 0) = 2)
    (hQ₀₁ : bivarPartialDeriv 0 1 Q (0, 0) = 1)
    (hQ₂₀ : bivarPartialDeriv 2 0 Q (0, 0) = iteratedDeriv 2 P 0 + 2)
    (hQ₁₁ : bivarPartialDeriv 1 1 Q (0, 0) = 4) :
    let C₁ := multipleTaylorRatio f α m 1; let C₂ := multipleTaylorRatio f α m 2
    let P₂ := iteratedDeriv 2 P 0; let P₃ := iteratedDeriv 3 P 0
    HasAsymptoticErrorConst (oddRealThreePointStep m P Q f) α 7
      (-(C₁ ^ 4 * ((9 + (m : ℝ) - P₂) * C₁ ^ 2 - 2 * (m : ℝ) * C₂) *
        (bivarPartialDeriv 3 0 Q (0, 0) - 6 * P₂ - P₃ + 24) / (12 * (m : ℝ) ^ 6))) := by
  obtain ⟨hF_an, hF_pow, hstep_eq⟩ := oddRealSchroederThreePoint_props hm h P Q; rw [hstep_eq]
  exact h.hasAsymptoticErrorConst_schroederThreePointBranchStep_seven_of_eq hF_an
    (Eventually.of_forall hF_pow) hP hQ hP₀ hP₁ hQ₀₀ hQ₁₀ hQ₀₁ hQ₂₀ hQ₁₁

/-- Eighth-order asymptotic error constant `schroederThreePointErrorConst m P Q f α` of
`oddRealThreePointStep m P Q f` on the two-sided real neighborhood `𝓝 α` for odd `m`. -/
theorem IsMultipleZero.hasAsymptoticErrorConst_oddRealThreePointStep
    (hm : Odd m) (h : IsMultipleZero f α m)
    (hP : AnalyticAt ℝ P 0) (hQ : AnalyticAt ℝ Q (0, 0)) (hP₀ : P 0 = 1) (hP₁ : deriv P 0 = 2)
    (hQ₀₀ : Q (0, 0) = 1) (hQ₁₀ : bivarPartialDeriv 1 0 Q (0, 0) = 2)
    (hQ₀₁ : bivarPartialDeriv 0 1 Q (0, 0) = 1)
    (hQ₂₀ : bivarPartialDeriv 2 0 Q (0, 0) = iteratedDeriv 2 P 0 + 2)
    (hQ₁₁ : bivarPartialDeriv 1 1 Q (0, 0) = 4)
    (hQ₃₀ : bivarPartialDeriv 3 0 Q (0, 0) = 6 * iteratedDeriv 2 P 0 + iteratedDeriv 3 P 0 - 24) :
    HasAsymptoticErrorConst (oddRealThreePointStep m P Q f) α 8
      (schroederThreePointErrorConst m P Q f α) := by
  obtain ⟨hF_an, hF_pow, hstep_eq⟩ := oddRealSchroederThreePoint_props hm h P Q; rw [hstep_eq]
  exact h.hasAsymptoticErrorConst_schroederThreePointBranchStep hF_an
    (Eventually.of_forall hF_pow) hP hQ hP₀ hP₁ hQ₀₀ hQ₁₀ hQ₀₁ hQ₂₀ hQ₁₁ hQ₃₀

/-- Local convergence order at least `8` of `oddRealThreePointStep m P Q f` on `𝓝 α` for odd `m`. -/
theorem IsMultipleZero.hasConvergenceOrderAt_oddRealThreePointStep
    (hm : Odd m) (h : IsMultipleZero f α m)
    (hP : AnalyticAt ℝ P 0) (hQ : AnalyticAt ℝ Q (0, 0)) (hP₀ : P 0 = 1) (hP₁ : deriv P 0 = 2)
    (hQ₀₀ : Q (0, 0) = 1) (hQ₁₀ : bivarPartialDeriv 1 0 Q (0, 0) = 2)
    (hQ₀₁ : bivarPartialDeriv 0 1 Q (0, 0) = 1)
    (hQ₂₀ : bivarPartialDeriv 2 0 Q (0, 0) = iteratedDeriv 2 P 0 + 2)
    (hQ₁₁ : bivarPartialDeriv 1 1 Q (0, 0) = 4)
    (hQ₃₀ : bivarPartialDeriv 3 0 Q (0, 0) = 6 * iteratedDeriv 2 P 0 + iteratedDeriv 3 P 0 - 24) :
    HasConvergenceOrderAt (oddRealThreePointStep m P Q f) α 8 :=
  (h.hasAsymptoticErrorConst_oddRealThreePointStep
    hm hP hQ hP₀ hP₁ hQ₀₀ hQ₁₀ hQ₀₁ hQ₂₀ hQ₁₁ hQ₃₀).hasConvergenceOrderAt

/-- Local two-sided real interval invariance and eighth-order iterate convergence of
`oddRealThreePointStep m P Q f` around an odd-multiplicity real zero `α`. -/
theorem IsMultipleZero.exists_ball_iterate_tendsto_oddRealThreePointStep
    (hm : Odd m) (h : IsMultipleZero f α m)
    (hP : AnalyticAt ℝ P 0) (hQ : AnalyticAt ℝ Q (0, 0)) (hP₀ : P 0 = 1) (hP₁ : deriv P 0 = 2)
    (hQ₀₀ : Q (0, 0) = 1) (hQ₁₀ : bivarPartialDeriv 1 0 Q (0, 0) = 2)
    (hQ₀₁ : bivarPartialDeriv 0 1 Q (0, 0) = 1)
    (hQ₂₀ : bivarPartialDeriv 2 0 Q (0, 0) = iteratedDeriv 2 P 0 + 2)
    (hQ₁₁ : bivarPartialDeriv 1 1 Q (0, 0) = 4)
    (hQ₃₀ : bivarPartialDeriv 3 0 Q (0, 0) = 6 * iteratedDeriv 2 P 0 + iteratedDeriv 3 P 0 - 24) :
    ∃ δ > 0, ∃ C ≥ 0, ∀ x₀, ‖x₀ - α‖ < δ →
      (∀ k, ‖(oddRealThreePointStep m P Q f)^[k] x₀ - α‖ < δ) ∧
      (∀ k, ‖(oddRealThreePointStep m P Q f)^[k + 1] x₀ - α‖ ≤
        C * ‖(oddRealThreePointStep m P Q f)^[k] x₀ - α‖ ^ 8) ∧
      Filter.Tendsto (fun k ↦ (oddRealThreePointStep m P Q f)^[k] x₀) Filter.atTop (𝓝 α) :=
  (h.hasConvergenceOrderAt_oddRealThreePointStep
    hm hP hQ hP₀ hP₁ hQ₀₀ hQ₁₀ hQ₀₁ hQ₂₀ hQ₁₁ hQ₃₀).exists_ball_iterate_tendsto (by decide)

end OddRealCascade

end OddRealThreePoint

end PaperLib.NumericalAnalysis
