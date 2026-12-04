module

public import PaperLib.Probability.BrownianMotion.IteratedLogarithm
public import PaperLib.Probability.GaussianTail.MillsRatio
public import Mathlib.Probability.BrownianMotion.Basic

import PaperLib.Probability.Independence.BorelCantelli
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Paley–Zygmund Double-Exponential Block Lower Bound for Brownian LIL

This module sets up the double-exponential time blocks `b(v) = exp(exp(v - 1))`,
`b^+(v) = exp(exp(v + 1))`, interior grid points `t_{v,i} = exp(exp v + 16 (i + 1) / v)` for
`0 ≤ i < M(v) = ⌊v exp v / 16⌋`, threshold `λ(v) = √(2 v) (1 + c₂ (log v) / v)`, and standardized
Gaussian increments `Z_{v,i} = (W_{t_{v,i}} - W_{b(v)}) / √(t_{v,i} - b(v))`, and proves the
Paley–Zygmund lower bound
`c₀ v^(-1 + 2 δ / 3) ≤ P(⋃ i < M(v), {λ(v) < Z_{v,i}})` for large `v` under standard Lean
axioms.

## Main declarations

* `ProbabilityTheory.lilBlockCoeff`, `ProbabilityTheory.lilBlockCount`,
  `ProbabilityTheory.lilBlockStart`, `ProbabilityTheory.lilBlockEnd`,
  `ProbabilityTheory.lilBlockGrid`, `ProbabilityTheory.lilBlockThreshold`,
  `ProbabilityTheory.lilBlockIncr`: double-exponential KLS block parameters and normalized
  increments, with `_def` and `_apply` API lemmas.
* `ProbabilityTheory.lilBlockStart_lt_lilBlockGrid`,
  `ProbabilityTheory.lilBlockGrid_strictMono`,
  `ProbabilityTheory.lilBlockGrid_lt_lilBlockEnd`: ordering of block endpoints and interior grid
  points.
* `ProbabilityTheory.IsBrownianReal.hasLaw_sub_nnreal`,
  `ProbabilityTheory.IsBrownianReal.measureReal_normIncr_gt_eq_gaussianQ`,
  `ProbabilityTheory.IsBrownianReal.measureReal_lilBlock_ge`: Gaussian increment laws and
  Paley–Zygmund lower bound for the block exceedance probability.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Analytic, Gaussian Tail, and Combinatorial Helpers -/

section BlockHelpers

private lemma one_sub_exp_neg_div_add_ge {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    x / 4 ≤ (1 - Real.exp (-x)) / (1 + Real.exp (-x)) := by
  have hconv := convexOn_exp.2 (mem_univ (0 : ℝ)) (mem_univ (-1 : ℝ))
    (sub_nonneg.mpr hx1) hx0 (sub_add_cancel 1 x)
  simp only [smul_eq_mul, mul_zero, zero_add, mul_neg, mul_one, Real.exp_zero] at hconv
  have he_neg_lt : Real.exp (-1) < 1 / 2 := by
    rw [Real.exp_neg, one_div]; exact inv_strictAnti₀ zero_lt_two (by linarith [Real.exp_one_gt_d9])
  have hmul := mul_le_mul_of_nonneg_left he_neg_lt.le hx0
  have hexp_le1 : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  exact (le_div_iff₀ (by positivity : 0 < 1 + Real.exp (-x))).mpr (by nlinarith)

private lemma gaussianQ_lt_inv_mul_exp {x : ℝ} (hx : 0 < x) :
    gaussianQ x < (x * √(2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) := by
  have hmg := mul_gaussianQ_lt_gaussianPDFReal x
  rw [gaussianPDFReal_def] at hmg
  simp only [NNReal.coe_one, mul_one, sub_zero] at hmg
  calc gaussianQ x < (√(2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) / x := (lt_div_iff₀' hx).mpr hmg
    _ = (x * √(2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) := by rw [div_eq_mul_inv, mul_inv]; ring

private lemma inv_mul_exp_le_gaussianQ {x : ℝ} (hx : 1 ≤ x) :
    (2 * x * √(2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) ≤ gaussianQ x := by
  have hrat : (2 * x)⁻¹ ≤ x / (x ^ 2 + 1) := by
    rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  rw [gaussianQ_eq_millsRatio_mul_gaussianPDFReal, gaussianPDFReal_def]
  simp only [NNReal.coe_one, mul_one, sub_zero]
  exact (by rw [mul_inv]; ring : (2 * x * √(2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) =
    (2 * x)⁻¹ * ((√(2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2))) ▸
    mul_le_mul_of_nonneg_right (hrat.trans (div_add_one_lt_millsRatio x).le) (by positivity)

private lemma gaussianQ_le_two_mul_ratio {lam y : ℝ} (hlam : 1 ≤ lam) (hy : lam ≤ y) :
    gaussianQ y ≤ 2 * gaussianQ lam * Real.exp (-(y ^ 2 - lam ^ 2) / 2) := by
  have hinv : (y * √(2 * Real.pi))⁻¹ ≤ (lam * √(2 * Real.pi))⁻¹ :=
    inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_right hy (by positivity))
  have hexp : Real.exp (-y ^ 2 / 2) =
      Real.exp (-(y ^ 2 - lam ^ 2) / 2) * Real.exp (-lam ^ 2 / 2) := by
    rw [← Real.exp_add]; congr 1; ring
  calc gaussianQ y ≤ (y * √(2 * Real.pi))⁻¹ * Real.exp (-y ^ 2 / 2) :=
        (gaussianQ_lt_inv_mul_exp ((zero_lt_one.trans_le hlam).trans_le hy)).le
    _ ≤ (lam * √(2 * Real.pi))⁻¹ *
          (Real.exp (-(y ^ 2 - lam ^ 2) / 2) * Real.exp (-lam ^ 2 / 2)) :=
        mul_le_mul hinv hexp.le (Real.exp_pos _).le (by positivity)
    _ = 2 * ((2 * lam * √(2 * Real.pi))⁻¹ * Real.exp (-lam ^ 2 / 2)) *
          Real.exp (-(y ^ 2 - lam ^ 2) / 2) := by rw [mul_inv (2 * lam), mul_inv 2 lam]; ring
    _ ≤ 2 * gaussianQ lam * Real.exp (-(y ^ 2 - lam ^ 2) / 2) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (inv_mul_exp_le_gaussianQ hlam) zero_le_two)
          (Real.exp_pos _).le

private lemma sum_lt_sub_le_mul_sum (M : ℕ) {g : ℕ → ℝ} (hg : ∀ k, 0 ≤ g k) :
    ∑ i : Fin M, ∑ j : Fin M, (if (i : ℕ) < (j : ℕ) then g ((j : ℕ) - (i : ℕ)) else 0) ≤
      (M : ℝ) * ∑ k ∈ Finset.Icc 1 M, g k := by
  have hrow : ∀ i : Fin M,
      ∑ j : Fin M, (if (i : ℕ) < (j : ℕ) then g ((j : ℕ) - (i : ℕ)) else 0) ≤
        ∑ k ∈ Finset.Icc 1 M, g k := fun i ↦ by
    let S := (Finset.univ : Finset (Fin M)).filter fun j : Fin M ↦ (i : ℕ) < (j : ℕ)
    have hinj : Set.InjOn (fun j : Fin M ↦ (j : ℕ) - (i : ℕ)) (S : Set (Fin M)) := by
      intro j₁ hj₁ j₂ hj₂ heq
      simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj₁ hj₂
      exact Fin.ext (by dsimp only at heq; omega)
    have hsub : S.image (fun j : Fin M ↦ (j : ℕ) - (i : ℕ)) ⊆ Finset.Icc 1 M := fun k hk ↦ by
      rcases Finset.mem_image.mp hk with ⟨j, hj, rfl⟩
      exact Finset.mem_Icc.mpr ⟨Nat.sub_pos_of_lt (Finset.mem_filter.mp hj).2,
        (Nat.sub_le _ _).trans j.2.le⟩
    calc ∑ j : Fin M, (if (i : ℕ) < (j : ℕ) then g ((j : ℕ) - (i : ℕ)) else 0)
        = ∑ j ∈ S, g ((j : ℕ) - (i : ℕ)) := by rw [← Finset.sum_filter]
      _ = ∑ k ∈ S.image (fun j : Fin M ↦ (j : ℕ) - (i : ℕ)), g k :=
          (Finset.sum_image (fun _ h₁ _ h₂ heq ↦ hinj h₁ h₂ heq)).symm
      _ ≤ ∑ k ∈ Finset.Icc 1 M, g k :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ hg _
  calc ∑ i : Fin M, ∑ j : Fin M, (if (i : ℕ) < (j : ℕ) then g ((j : ℕ) - (i : ℕ)) else 0)
      ≤ ∑ _i : Fin M, ∑ k ∈ Finset.Icc 1 M, g k := Finset.sum_le_sum fun i _ ↦ hrow i
    _ = (M : ℝ) * ∑ k ∈ Finset.Icc 1 M, g k := by simp [Finset.sum_const, nsmul_eq_mul]

private lemma log_sq_div_le_one {v : ℝ} (hv : 256 ≤ v) : (Real.log v) ^ 2 / v ≤ 1 := by
  have hv_pos : 0 < v := by linarith
  have hu_pos : 0 < v ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hv_pos _
  have hlog : Real.log v = 4 * Real.log (v ^ (1 / 4 : ℝ)) := by rw [Real.log_rpow hv_pos]; ring
  have hlog_le : Real.log v ≤ 4 * v ^ (1 / 4 : ℝ) := by
    rw [hlog]; linarith [Real.log_le_sub_one_of_pos hu_pos]
  have h2 : (4 * v ^ (1 / 4 : ℝ)) ^ 2 = 16 * √v := by
    rw [mul_pow, ← Real.rpow_natCast (v ^ (1 / 4 : ℝ)) 2, ← Real.rpow_mul hv_pos.le,
      Real.sqrt_eq_rpow]
    norm_num
  have hsq : (Real.log v) ^ 2 ≤ 16 * √v :=
    (pow_le_pow_left₀ (Real.log_nonneg (by linarith)) hlog_le 2).trans_eq h2
  have hsqrt : 16 ≤ √v :=
    (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 16)).symm ▸ Real.sqrt_le_sqrt (by linarith)
  exact (div_le_one hv_pos).mpr (hsq.trans (by nlinarith [Real.sq_sqrt hv_pos.le]))

end BlockHelpers

/-! ### 2. Double-Exponential Block Definitions and Grid Ordering -/

section BlockSetup

/-- Second-order coefficient `3 / 4 - δ / 3` used in the KLS lower-rate Paley–Zygmund blocks. -/
@[expose] def lilBlockCoeff (δ : ℝ) : ℝ := 3 / 4 - δ / 3

/-- Defining formula for `ProbabilityTheory.lilBlockCoeff`. -/
theorem lilBlockCoeff_def : lilBlockCoeff = fun δ : ℝ ↦ 3 / 4 - δ / 3 := rfl

/-- Pointwise evaluation of `ProbabilityTheory.lilBlockCoeff`. -/
@[simp]
theorem lilBlockCoeff_apply (δ : ℝ) : lilBlockCoeff δ = 3 / 4 - δ / 3 := rfl

/-- Number of interior grid samples `⌊v * exp v / 16⌋₊` inside KLS block `v`. -/
@[expose] def lilBlockCount (v : ℝ) : ℕ := ⌊v * Real.exp v / 16⌋₊

/-- Defining formula for `ProbabilityTheory.lilBlockCount`. -/
theorem lilBlockCount_def : lilBlockCount = fun v : ℝ ↦ ⌊v * Real.exp v / 16⌋₊ := rfl

/-- Pointwise evaluation of `ProbabilityTheory.lilBlockCount`. -/
@[simp]
theorem lilBlockCount_apply (v : ℝ) : lilBlockCount v = ⌊v * Real.exp v / 16⌋₊ := rfl

/-- Left endpoint `exp (exp (v - 1))` of KLS block `v`. -/
@[expose] def lilBlockStart (v : ℝ) : ℝ≥0 := ⟨Real.exp (Real.exp (v - 1)), (Real.exp_pos _).le⟩

/-- Defining formula for `ProbabilityTheory.lilBlockStart`. -/
theorem lilBlockStart_def :
    lilBlockStart = fun v : ℝ ↦ (⟨Real.exp (Real.exp (v - 1)), (Real.exp_pos _).le⟩ : ℝ≥0) := rfl

/-- Real-valued coercion of `ProbabilityTheory.lilBlockStart`. -/
@[simp]
theorem lilBlockStart_apply (v : ℝ) : (lilBlockStart v : ℝ) = Real.exp (Real.exp (v - 1)) := rfl

/-- Right endpoint `exp (exp (v + 1))` of KLS block `v`. -/
@[expose] def lilBlockEnd (v : ℝ) : ℝ≥0 := ⟨Real.exp (Real.exp (v + 1)), (Real.exp_pos _).le⟩

/-- Defining formula for `ProbabilityTheory.lilBlockEnd`. -/
theorem lilBlockEnd_def :
    lilBlockEnd = fun v : ℝ ↦ (⟨Real.exp (Real.exp (v + 1)), (Real.exp_pos _).le⟩ : ℝ≥0) := rfl

/-- Real-valued coercion of `ProbabilityTheory.lilBlockEnd`. -/
@[simp]
theorem lilBlockEnd_apply (v : ℝ) : (lilBlockEnd v : ℝ) = Real.exp (Real.exp (v + 1)) := rfl

/-- Interior grid time `exp (exp v + 16 * (i + 1) / v)` in KLS block `v`. -/
@[expose] def lilBlockGrid (v : ℝ) (i : ℕ) : ℝ≥0 :=
  ⟨Real.exp (Real.exp v + 16 * ((i + 1 : ℕ) : ℝ) / v), (Real.exp_pos _).le⟩

/-- Defining formula for `ProbabilityTheory.lilBlockGrid`. -/
theorem lilBlockGrid_def :
    lilBlockGrid = fun (v : ℝ) (i : ℕ) ↦
      (⟨Real.exp (Real.exp v + 16 * ((i + 1 : ℕ) : ℝ) / v), (Real.exp_pos _).le⟩ : ℝ≥0) := rfl

/-- Real-valued coercion of `ProbabilityTheory.lilBlockGrid`. -/
@[simp]
theorem lilBlockGrid_apply (v : ℝ) (i : ℕ) :
    (lilBlockGrid v i : ℝ) = Real.exp (Real.exp v + 16 * ((i + 1 : ℕ) : ℝ) / v) := rfl

/-- Normalized threshold `√(2 * v) * (1 + lilBlockCoeff δ * log v / v)` on KLS block `v`. -/
@[expose] def lilBlockThreshold (δ v : ℝ) : ℝ := √(2 * v) * (1 + lilBlockCoeff δ * Real.log v / v)

/-- Defining formula for `ProbabilityTheory.lilBlockThreshold`. -/
theorem lilBlockThreshold_def :
    lilBlockThreshold = fun δ v : ℝ ↦ √(2 * v) * (1 + lilBlockCoeff δ * Real.log v / v) := rfl

/-- Pointwise evaluation of `ProbabilityTheory.lilBlockThreshold`. -/
@[simp]
theorem lilBlockThreshold_apply (δ v : ℝ) :
    lilBlockThreshold δ v = √(2 * v) * (1 + lilBlockCoeff δ * Real.log v / v) := rfl

/-- Standardized Brownian increment `(W (lilBlockGrid v i) ω - W (lilBlockStart v) ω) / √(Δt)`. -/
@[expose] def lilBlockIncr {Ω : Type*} (W : ℝ≥0 → Ω → ℝ) (v : ℝ) (i : ℕ) (ω : Ω) : ℝ :=
  (W (lilBlockGrid v i) ω - W (lilBlockStart v) ω) /
    √((lilBlockGrid v i : ℝ) - (lilBlockStart v : ℝ))

/-- Defining formula for `ProbabilityTheory.lilBlockIncr`. -/
theorem lilBlockIncr_def {Ω : Type*} :
    (lilBlockIncr : (ℝ≥0 → Ω → ℝ) → ℝ → ℕ → Ω → ℝ) = fun W v i ω ↦
      (W (lilBlockGrid v i) ω - W (lilBlockStart v) ω) /
        √((lilBlockGrid v i : ℝ) - (lilBlockStart v : ℝ)) := rfl

/-- Pointwise evaluation of `ProbabilityTheory.lilBlockIncr`. -/
@[simp]
theorem lilBlockIncr_apply {Ω : Type*} (W : ℝ≥0 → Ω → ℝ) (v : ℝ) (i : ℕ) (ω : Ω) :
    lilBlockIncr W v i ω =
      (W (lilBlockGrid v i) ω - W (lilBlockStart v) ω) /
        √((lilBlockGrid v i : ℝ) - (lilBlockStart v : ℝ)) := rfl

/-- Every interior grid time strictly follows the block start when `0 < v`. -/
theorem lilBlockStart_lt_lilBlockGrid {v : ℝ} (hv : 0 < v) (i : ℕ) :
    lilBlockStart v < lilBlockGrid v i := by
  rw [← NNReal.coe_lt_coe, lilBlockStart_apply, lilBlockGrid_apply]
  exact Real.exp_lt_exp.mpr ((Real.exp_lt_exp.mpr (by linarith)).trans_le
    (le_add_of_nonneg_right (by positivity)))

/-- The interior grid times `i ↦ lilBlockGrid v i` are strictly increasing for `0 < v`. -/
theorem lilBlockGrid_strictMono {v : ℝ} (hv : 0 < v) : StrictMono (lilBlockGrid v) :=
  fun i j hij ↦ by
  rw [← NNReal.coe_lt_coe, lilBlockGrid_apply, lilBlockGrid_apply]
  refine Real.exp_lt_exp.mpr (add_lt_add_right ?_ _)
  have hij_r : ((i + 1 : ℕ) : ℝ) < ((j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_lt_succ hij
  exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hij_r (by norm_num)) hv

/-- Every interior grid time `i < lilBlockCount v` precedes the block end `lilBlockEnd v`. -/
theorem lilBlockGrid_lt_lilBlockEnd {v : ℝ} (hv : 0 < v) {i : ℕ} (hi : i < lilBlockCount v) :
    lilBlockGrid v i < lilBlockEnd v := by
  rw [← NNReal.coe_lt_coe, lilBlockGrid_apply, lilBlockEnd_apply]
  refine Real.exp_lt_exp.mpr ?_
  have hi1 : ((i + 1 : ℕ) : ℝ) ≤ (lilBlockCount v : ℝ) := by exact_mod_cast hi
  have hM_le : (lilBlockCount v : ℝ) ≤ v * Real.exp v / 16 := Nat.floor_le (by positivity)
  have h1 : 16 * ((i + 1 : ℕ) : ℝ) / v ≤ Real.exp v :=
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hi1.trans hM_le) (by norm_num))
      hv.le).trans_eq (by field_simp [hv.ne'])
  calc Real.exp v + 16 * ((i + 1 : ℕ) : ℝ) / v ≤ 2 * Real.exp v := by linarith
    _ < Real.exp 1 * Real.exp v :=
        mul_lt_mul_of_pos_right (by linarith [Real.exp_one_gt_d9]) (Real.exp_pos v)
    _ = Real.exp (v + 1) := by rw [← Real.exp_add, add_comm 1 v]

end BlockSetup

/-! ### 3. Gaussian Increments and Block Paley–Zygmund Lower Bound -/

section BlockPaleyZygmund

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}

/-- Increment `W b - W a` for `a ≤ b : ℝ≥0` has law `N(0, b - a)`. -/
theorem IsBrownianReal.hasLaw_sub_nnreal (hW : IsBrownianReal W P) {a b : ℝ≥0} (hab : a ≤ b) :
    HasLaw (fun ω ↦ W b ω - W a ω) (gaussianReal 0 (b - a)) P := by
  convert hW.toIsPreBrownianReal.hasLaw_sub b a using 2
  apply NNReal.eq; rw [coe_nndist, Real.dist_eq, NNReal.coe_sub hab]
  exact (abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hab))).symm

/-- Standardized Brownian increment `(W t - W b) / √(t - b)` for `b < t` has standard normal law
`N(0, 1)` and tail probability `gaussianQ lam`. -/
theorem IsBrownianReal.measureReal_normIncr_gt_eq_gaussianQ (hW : IsBrownianReal W P)
    {b t : ℝ≥0} (hbt : b < t) (lam : ℝ) :
    HasLaw (fun ω ↦ (W t ω - W b ω) / √((t : ℝ) - (b : ℝ))) (gaussianReal 0 1) P ∧
      P.real {ω | lam < (W t ω - W b ω) / √((t : ℝ) - (b : ℝ))} = gaussianQ lam := by
  have hsub_pos : 0 < (t : ℝ) - (b : ℝ) := sub_pos.mpr (NNReal.coe_lt_coe.mpr hbt)
  have hnorm_law :
      HasLaw (fun ω ↦ (W t ω - W b ω) / √((t : ℝ) - (b : ℝ))) (gaussianReal 0 1) P := by
    convert gaussianReal_div_const (hW.hasLaw_sub_nnreal hbt.le) √((t : ℝ) - (b : ℝ)) using 2
    · simp
    · apply NNReal.eq
      simp [NNReal.coe_sub hbt.le, Real.sq_sqrt hsub_pos.le, div_self hsub_pos.ne']
  refine ⟨hnorm_law, ?_⟩
  rw [show {ω | lam < (W t ω - W b ω) / √((t : ℝ) - (b : ℝ))} =
      (fun ω ↦ (W t ω - W b ω) / √((t : ℝ) - (b : ℝ))) ⁻¹' Ioi lam from rfl,
    measureReal_def, ← Measure.map_apply_of_aemeasurable hnorm_law.aemeasurable measurableSet_Ioi,
    hnorm_law.map_eq, ← measureReal_def, gaussianQ_eq_measureReal_Ioi]

private lemma measureReal_inter_gt_le_gaussianQ (hW : IsBrownianReal W P)
    {b t₁ t₂ : ℝ≥0} (hb : b < t₁) (ht : t₁ < t₂) {lam : ℝ} (hlam : 0 ≤ lam) :
    P.real ({ω | lam < (W t₁ ω - W b ω) / √((t₁ : ℝ) - (b : ℝ))} ∩
        {ω | lam < (W t₂ ω - W b ω) / √((t₂ : ℝ) - (b : ℝ))}) ≤
      gaussianQ (√2 * lam / √(1 + √((t₁ : ℝ) / (t₂ : ℝ)))) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let s₁ : ℝ := (t₁ : ℝ) - (b : ℝ); let s₂ : ℝ := (t₂ : ℝ) - (b : ℝ)
  have hs₁_pos : 0 < s₁ := sub_pos.mpr (NNReal.coe_lt_coe.mpr hb)
  have hΔ_pos : 0 < (t₂ : ℝ) - (t₁ : ℝ) := sub_pos.mpr (NNReal.coe_lt_coe.mpr ht)
  have hs₂_pos : 0 < s₂ := by dsimp [s₁, s₂] at *; linarith
  let X : Ω → ℝ := fun ω ↦ W t₁ ω - W b ω; let Y : Ω → ℝ := fun ω ↦ W t₂ ω - W t₁ ω
  let a₁ : ℝ := (√s₁)⁻¹ + (√s₂)⁻¹; let a₂ : ℝ := (√s₂)⁻¹
  have hcomb_indep : (fun ω ↦ a₁ * X ω) ⟂ᵢ[P] (fun ω ↦ a₂ * Y ω) :=
    (hW.toIsPreBrownianReal.hasIndepIncrements.indepFun_sub_sub hb.le ht.le).comp
      (measurable_const_mul a₁) (measurable_const_mul a₂)
  have haX_law := gaussianReal_const_mul (hW.hasLaw_sub_nnreal hb.le) a₁
  have haY_law := gaussianReal_const_mul (hW.hasLaw_sub_nnreal ht.le) a₂
  let ρ : ℝ := √(s₁ / s₂); let v₁₂ : ℝ≥0 := ⟨2 * (1 + ρ), by positivity⟩
  have hsum_map : P.map (fun ω ↦ a₁ * X ω + a₂ * Y ω) = gaussianReal 0 v₁₂ := by
    convert gaussianReal_add_gaussianReal_of_indepFun hcomb_indep haX_law haY_law using 2
    · simp
    · apply NNReal.eq
      rw [show (v₁₂ : ℝ) = 2 * (1 + ρ) from rfl]
      simp only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_mk, NNReal.coe_sub hb.le,
        NNReal.coe_sub ht.le]
      have h1 : s₁ * (√s₁)⁻¹ ^ 2 = 1 := by
        rw [inv_pow, Real.sq_sqrt hs₁_pos.le, mul_inv_cancel₀ hs₁_pos.ne']
      have h2 : s₂ * (√s₂)⁻¹ ^ 2 = 1 := by
        rw [inv_pow, Real.sq_sqrt hs₂_pos.le, mul_inv_cancel₀ hs₂_pos.ne']
      have h3 : s₁ * ((√s₁)⁻¹ * (√s₂)⁻¹) = ρ := by
        dsimp [ρ]; rw [Real.sqrt_div hs₁_pos.le, div_eq_mul_inv]
        calc s₁ * ((√s₁)⁻¹ * (√s₂)⁻¹)
            = (√s₁ * √s₁) * (√s₁)⁻¹ * (√s₂)⁻¹ := by rw [Real.mul_self_sqrt hs₁_pos.le]; ring
          _ = √s₁ * (√s₂)⁻¹ := by field_simp [(Real.sqrt_pos.mpr hs₁_pos).ne']
      have h4 : s₂ - s₁ = (t₂ : ℝ) - (t₁ : ℝ) := by dsimp [s₁, s₂]; ring
      rw [← h4]; linear_combination -h1 - 2 * h3 - h2
  have hsum_eq : (fun ω ↦ (W t₁ ω - W b ω) / √s₁ + (W t₂ ω - W b ω) / √s₂) =
      fun ω ↦ a₁ * X ω + a₂ * Y ω := by ext ω; dsimp [a₁, a₂, X, Y]; ring
  have hsum_law : HasLaw (fun ω ↦ (W t₁ ω - W b ω) / √s₁ + (W t₂ ω - W b ω) / √s₂)
      (gaussianReal 0 v₁₂) P :=
    ⟨hsum_eq ▸ haX_law.aemeasurable.add haY_law.aemeasurable, hsum_eq ▸ hsum_map⟩
  have hsub_set :
      ({ω | lam < (W t₁ ω - W b ω) / √s₁} ∩ {ω | lam < (W t₂ ω - W b ω) / √s₂}) ⊆
        (fun ω ↦ (W t₁ ω - W b ω) / √s₁ + (W t₂ ω - W b ω) / √s₂) ⁻¹' Ioi (2 * lam) := by
    rintro ω ⟨h1, h2⟩
    rw [mem_ofPred_eq] at h1 h2; exact mem_preimage.mpr (mem_Ioi.mpr (by linarith))
  have hv₁₂_pos : (0 : ℝ) < (v₁₂ : ℝ) := by change 0 < 2 * (1 + ρ); positivity
  have hnorm_sum : HasLaw (fun ω ↦ ((W t₁ ω - W b ω) / √s₁ + (W t₂ ω - W b ω) / √s₂) /
      √(v₁₂ : ℝ)) (gaussianReal 0 1) P := by
    convert gaussianReal_div_const hsum_law √(v₁₂ : ℝ) using 2
    · simp
    · apply NNReal.eq; simp [Real.sq_sqrt hv₁₂_pos.le, div_self hv₁₂_pos.ne']
  have hpre_eq :
      (fun ω ↦ (W t₁ ω - W b ω) / √s₁ + (W t₂ ω - W b ω) / √s₂) ⁻¹' Ioi (2 * lam) =
        (fun ω ↦ ((W t₁ ω - W b ω) / √s₁ + (W t₂ ω - W b ω) / √s₂) / √(v₁₂ : ℝ)) ⁻¹'
          Ioi (2 * lam / √(v₁₂ : ℝ)) := by
    ext ω; simp only [mem_preimage, mem_Ioi]
    exact (div_lt_div_iff_of_pos_right (Real.sqrt_pos.mpr hv₁₂_pos)).symm
  have hprob_eq :
      P.real ((fun ω ↦ (W t₁ ω - W b ω) / √s₁ + (W t₂ ω - W b ω) / √s₂) ⁻¹' Ioi (2 * lam)) =
        gaussianQ (2 * lam / √(v₁₂ : ℝ)) := by
    rw [hpre_eq, measureReal_def, ← Measure.map_apply_of_aemeasurable hnorm_sum.aemeasurable
      measurableSet_Ioi, hnorm_sum.map_eq, ← measureReal_def, gaussianQ_eq_measureReal_Ioi]
  have ht₂_pos : (0 : ℝ) < (t₂ : ℝ) := NNReal.coe_pos.mpr (lt_of_le_of_lt bot_le (hb.trans ht))
  have hfrac_le : s₁ / s₂ ≤ (t₁ : ℝ) / (t₂ : ℝ) := by
    rw [div_le_div_iff₀ hs₂_pos ht₂_pos]
    have hb_nn : 0 ≤ (b : ℝ) := b.2
    have h12 : (t₁ : ℝ) ≤ (t₂ : ℝ) := (NNReal.coe_lt_coe.mpr ht).le
    dsimp [s₁, s₂]; nlinarith
  have harg_le : √2 * lam / √(1 + √((t₁ : ℝ) / (t₂ : ℝ))) ≤ 2 * lam / √(v₁₂ : ℝ) := by
    have hsq_eq : √(v₁₂ : ℝ) = √2 * √(1 + ρ) := Real.sqrt_mul zero_le_two _
    have hnum_eq : 2 * lam / (√2 * √(1 + ρ)) = √2 * lam / √(1 + ρ) := by
      calc 2 * lam / (√2 * √(1 + ρ))
          = (√2 * √2) * lam / (√2 * √(1 + ρ)) := by rw [Real.mul_self_sqrt zero_le_two]
        _ = √2 * lam / √(1 + ρ) := by field_simp [(Real.sqrt_pos.mpr zero_lt_two).ne']
    rw [hsq_eq, hnum_eq]
    exact div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.mpr (by positivity))
      (Real.sqrt_le_sqrt (by linarith [Real.sqrt_le_sqrt hfrac_le]))
  exact (measureReal_mono hsub_set).trans (hprob_eq ▸ antitone_gaussianQ harg_le)

private lemma kls_gaussianQ_bounds {δ v : ℝ} (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1 / 4) (hv : 256 ≤ v) :
    let c₂ : ℝ := lilBlockCoeff δ; let lam : ℝ := lilBlockThreshold δ v
    let p : ℝ := gaussianQ lam; let M : ℕ := lilBlockCount v
    1 ≤ lam ∧ √(2 * v) ≤ lam ∧ lam ≤ 2 * √(2 * v) ∧
      v + 2 * c₂ * Real.log v ≤ lam ^ 2 / 2 ∧ lam ^ 2 / 2 ≤ v + 2 * c₂ * Real.log v + 1 ∧
      0 < M ∧ (8 * √Real.pi * Real.exp 1)⁻¹ / 32 * v ^ (-1 + 2 * δ / 3) ≤ (M : ℝ) * p ∧
      (M : ℝ) * p ≤ (2 * √Real.pi)⁻¹ / 16 * v ^ (-1 + 2 * δ / 3) := by
  intro c₂ lam p M
  have hc₂_pos : 0 < c₂ := by dsimp [c₂, lilBlockCoeff]; linarith
  have hc₂_le1 : c₂ ≤ 1 := by dsimp [c₂, lilBlockCoeff]; linarith
  have hv_pos : 0 < v := by linarith
  have hlogv_nn : 0 ≤ Real.log v := Real.log_nonneg (by linarith)
  have hlogv_le : Real.log v ≤ v := by linarith [Real.log_le_sub_one_of_pos hv_pos]
  have hlam_ge : √(2 * v) ≤ lam := by
    dsimp only [lam]; rw [lilBlockThreshold_apply]
    exact le_mul_of_one_le_right (Real.sqrt_nonneg _)
      (by linarith [show 0 ≤ lilBlockCoeff δ * Real.log v / v by positivity])
  have hlam_le : lam ≤ 2 * √(2 * v) := by
    dsimp only [lam, c₂]; rw [lilBlockThreshold_apply]
    have hfrac : lilBlockCoeff δ * Real.log v / v ≤ 1 := by
      rw [mul_div_assoc]; exact (mul_le_mul hc₂_le1 ((div_le_one hv_pos).mpr hlogv_le)
        (by positivity) zero_le_one).trans_eq (one_mul 1)
    nlinarith [Real.sqrt_nonneg (2 * v)]
  have hlam_ge1 : 1 ≤ lam :=
    (by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith) : 1 ≤ √(2 * v)).trans hlam_ge
  have hlam_pos : 0 < lam := zero_lt_one.trans_le hlam_ge1
  have hlam2_ge : v + 2 * c₂ * Real.log v ≤ lam ^ 2 / 2 := by
    dsimp only [lam, c₂]; rw [lilBlockThreshold_apply, mul_pow, Real.sq_sqrt (by positivity)]
    have h1 : 1 + 2 * lilBlockCoeff δ * Real.log v / v ≤
        (1 + lilBlockCoeff δ * Real.log v / v) ^ 2 := by
      linarith [sq_nonneg (lilBlockCoeff δ * Real.log v / v),
        show (1 + lilBlockCoeff δ * Real.log v / v) ^ 2 =
          1 + 2 * lilBlockCoeff δ * Real.log v / v +
            (lilBlockCoeff δ * Real.log v / v) ^ 2 by ring]
    have h2 : 2 * v * (1 + 2 * lilBlockCoeff δ * Real.log v / v) / 2 =
        v + 2 * lilBlockCoeff δ * Real.log v := by field_simp [hv_pos.ne']
    nlinarith
  have hlam2_le : lam ^ 2 / 2 ≤ v + 2 * c₂ * Real.log v + 1 := by
    dsimp only [lam, c₂]; rw [lilBlockThreshold_apply, mul_pow, Real.sq_sqrt (by positivity)]
    have hsq_le : v * (lilBlockCoeff δ * Real.log v / v) ^ 2 ≤ 1 :=
      (show v * (lilBlockCoeff δ * Real.log v / v) ^ 2 =
          (lilBlockCoeff δ) ^ 2 * ((Real.log v) ^ 2 / v) by
        field_simp [hv_pos.ne']).trans_le ((mul_le_mul (by nlinarith [hc₂_pos, hc₂_le1] :
        (lilBlockCoeff δ) ^ 2 ≤ 1) (log_sq_div_le_one hv) (by positivity) zero_le_one).trans_eq
        (one_mul 1))
    have hident : 2 * v * (1 + lilBlockCoeff δ * Real.log v / v) ^ 2 / 2 =
        v + 2 * lilBlockCoeff δ * Real.log v + v * (lilBlockCoeff δ * Real.log v / v) ^ 2 := by
      field_simp [hv_pos.ne']; ring
    linarith
  let αp : ℝ := 2 * c₂ + 1 / 2
  have hexp_lam : Real.exp (-v - 2 * c₂ * Real.log v) = Real.exp (-v) * v ^ (-2 * c₂) := by
    rw [show (-v - 2 * c₂ * Real.log v) = -v + Real.log v * (-2 * c₂) by ring, Real.exp_add,
      Real.rpow_def_of_pos hv_pos]
  have h2rt2 : √(2 * v) * √(2 * Real.pi) = 2 * √Real.pi * √v := by
    rw [Real.sqrt_mul zero_le_two, Real.sqrt_mul zero_le_two]
    linear_combination √Real.pi * √v * (Real.mul_self_sqrt zero_le_two)
  have hrpow : v ^ (-(1 / 2 : ℝ)) * v ^ (-2 * c₂) = v ^ (-αp) := by
    rw [← Real.rpow_add hv_pos]; congr 1; dsimp [αp]; ring
  have hp_ub : p ≤ (2 * √Real.pi)⁻¹ * Real.exp (-v) * v ^ (-αp) := by
    have hpre : (lam * √(2 * Real.pi))⁻¹ ≤ (2 * √Real.pi)⁻¹ * v ^ (-(1 / 2 : ℝ)) := by
      calc (lam * √(2 * Real.pi))⁻¹
          ≤ (2 * √Real.pi * √v)⁻¹ := inv_anti₀ (by positivity)
            (h2rt2 ▸ mul_le_mul_of_nonneg_right hlam_ge (Real.sqrt_nonneg _))
        _ = (2 * √Real.pi)⁻¹ * v ^ (-(1 / 2 : ℝ)) := by
            rw [mul_inv, Real.sqrt_eq_rpow v, Real.rpow_neg hv_pos.le]
    have hexp : Real.exp (-lam ^ 2 / 2) ≤ Real.exp (-v) * v ^ (-2 * c₂) :=
      hexp_lam ▸ Real.exp_le_exp.mpr (by linarith)
    calc p ≤ (lam * √(2 * Real.pi))⁻¹ * Real.exp (-lam ^ 2 / 2) :=
          (gaussianQ_lt_inv_mul_exp hlam_pos).le
      _ ≤ ((2 * √Real.pi)⁻¹ * v ^ (-(1 / 2 : ℝ))) * (Real.exp (-v) * v ^ (-2 * c₂)) :=
          mul_le_mul hpre hexp (Real.exp_pos _).le (by positivity)
      _ = (2 * √Real.pi)⁻¹ * Real.exp (-v) * v ^ (-αp) := by rw [← hrpow]; ring
  have hp_lb : (8 * √Real.pi * Real.exp 1)⁻¹ * Real.exp (-v) * v ^ (-αp) ≤ p := by
    have hle : 2 * lam * √(2 * Real.pi) ≤ 8 * √Real.pi * √v :=
      calc 2 * lam * √(2 * Real.pi) ≤ 2 * (2 * √(2 * v)) * √(2 * Real.pi) := by gcongr
        _ = 8 * √Real.pi * √v := by
            calc 2 * (2 * √(2 * v)) * √(2 * Real.pi) =
                4 * (√(2 * v) * √(2 * Real.pi)) := by ring
              _ = 8 * √Real.pi * √v := by rw [h2rt2]; ring
    have hpre : (8 * √Real.pi)⁻¹ * v ^ (-(1 / 2 : ℝ)) ≤ (2 * lam * √(2 * Real.pi))⁻¹ := by
      rw [Real.rpow_neg hv_pos.le, ← Real.sqrt_eq_rpow v, ← mul_inv]
      exact inv_anti₀ (by positivity) hle
    have hexp : (Real.exp 1)⁻¹ * (Real.exp (-v) * v ^ (-2 * c₂)) ≤ Real.exp (-lam ^ 2 / 2) := by
      rw [← hexp_lam, ← Real.exp_neg, ← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
    calc (8 * √Real.pi * Real.exp 1)⁻¹ * Real.exp (-v) * v ^ (-αp)
        = ((8 * √Real.pi)⁻¹ * v ^ (-(1 / 2 : ℝ))) *
            ((Real.exp 1)⁻¹ * (Real.exp (-v) * v ^ (-2 * c₂))) := by
          rw [mul_inv (8 * √Real.pi) (Real.exp 1), ← hrpow]; ring
      _ ≤ (2 * lam * √(2 * Real.pi))⁻¹ * Real.exp (-lam ^ 2 / 2) :=
          mul_le_mul hpre hexp (by positivity) (by positivity)
      _ ≤ p := inv_mul_exp_le_gaussianQ hlam_ge1
  have hq_ge2 : 2 ≤ v * Real.exp v / 16 := by nlinarith [Real.add_one_le_exp v]
  have hM_ge : v * Real.exp v / 32 ≤ (M : ℝ) := by
    have hflt : v * Real.exp v / 16 < (M : ℝ) + 1 := Nat.lt_floor_add_one _
    linarith
  have hM_le : (M : ℝ) ≤ v * Real.exp v / 16 := Nat.floor_le (by positivity)
  have hM_pos : 0 < M := Nat.floor_pos.mpr (by linarith)
  have hpow_M : v * Real.exp v * (Real.exp (-v) * v ^ (-αp)) = v ^ (-1 + 2 * δ / 3) := by
    have h1 : Real.exp v * Real.exp (-v) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have h2 : v * v ^ (-αp) = v ^ (-1 + 2 * δ / 3) := by
      conv_lhs => arg 1; rw [← Real.rpow_one v]
      rw [← Real.rpow_add hv_pos]; congr 1; dsimp [αp, c₂, lilBlockCoeff]; ring
    calc v * Real.exp v * (Real.exp (-v) * v ^ (-αp))
        = (Real.exp v * Real.exp (-v)) * (v * v ^ (-αp)) := by ring
      _ = v ^ (-1 + 2 * δ / 3) := by rw [h1, h2, one_mul]
  refine ⟨hlam_ge1, hlam_ge, hlam_le, hlam2_ge, hlam2_le, hM_pos, ?_, ?_⟩
  · calc (8 * √Real.pi * Real.exp 1)⁻¹ / 32 * v ^ (-1 + 2 * δ / 3)
        = (v * Real.exp v / 32) * ((8 * √Real.pi * Real.exp 1)⁻¹ * Real.exp (-v) * v ^ (-αp)) := by
          rw [← hpow_M]; ring
      _ ≤ (M : ℝ) * p := mul_le_mul hM_ge hp_lb (by positivity) (by positivity)
  · calc (M : ℝ) * p
        ≤ (v * Real.exp v / 16) * ((2 * √Real.pi)⁻¹ * Real.exp (-v) * v ^ (-αp)) :=
          mul_le_mul hM_le hp_ub (gaussianQ_pos _).le (by positivity)
      _ = (2 * √Real.pi)⁻¹ / 16 * v ^ (-1 + 2 * δ / 3) := by rw [← hpow_M]; ring

private lemma kls_point_pair_bound {v lam : ℝ} (hv : 1536 ≤ v) (hlam1 : 1 ≤ lam)
    (hlam2_ge : v ≤ lam ^ 2 / 2) (hlam2_le : lam ^ 2 ≤ 4 * v) {k K2 : ℕ} (hk : 0 < k)
    (hK2 : v * Real.log v / 2 < (K2 : ℝ) + 1) :
    let p : ℝ := gaussianQ lam; let e : ℝ := Real.exp (-8 * (k : ℝ) / v)
    let y : ℝ := √2 * lam / √(1 + e)
    let g₁ : ℝ := if 8 * (k : ℝ) ≤ v then 2 * p * Real.exp (-2 * (k : ℝ)) else 0
    let g₂ : ℝ := if v < 8 * (k : ℝ) ∧ k ≤ K2 then 2 * p * Real.exp (-v / 4) else 0
    let g₃ : ℝ := 4 * Real.exp 1 * √(2 * Real.pi) * lam * p ^ 2
    gaussianQ y ≤ g₁ + g₂ + g₃ := by
  intro p e y g₁ g₂ g₃
  have hv_pos : 0 < v := by linarith
  have hlam_pos : 0 < lam := zero_lt_one.trans_le hlam1
  have hp_nn : 0 ≤ p := (gaussianQ_pos lam).le
  have hk_r : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have he_pos : 0 < e := Real.exp_pos _
  have he_lt1 : e < 1 := Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by linarith) hv_pos)
  have hy_ge : lam ≤ y := by
    dsimp [y]; rw [le_div_iff₀ (Real.sqrt_pos.mpr (by positivity))]
    exact (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) hlam_pos.le).trans_eq
      (mul_comm _ _)
  have hpb := gaussianQ_le_two_mul_ratio hlam1 hy_ge
  have hdiff_sq : (y ^ 2 - lam ^ 2) / 2 = (lam ^ 2 / 2) * ((1 - e) / (1 + e)) := by
    dsimp [y]; rw [div_pow, mul_pow, Real.sq_sqrt zero_le_two, Real.sq_sqrt (by positivity)]
    field_simp [show (1 + e : ℝ) ≠ 0 by positivity]; ring
  have hy_ge_exp_lb : v * ((1 - e) / (1 + e)) ≤ (y ^ 2 - lam ^ 2) / 2 :=
    hdiff_sq ▸ mul_le_mul_of_nonneg_right hlam2_ge (div_nonneg (by linarith) (by positivity))
  have hnn1 : 0 ≤ g₁ := by dsimp [g₁]; split_ifs <;> positivity
  have hnn2 : 0 ≤ g₂ := by dsimp [g₂]; split_ifs <;> positivity
  have hnn3 : 0 ≤ g₃ := by positivity
  rcases le_or_gt (8 * (k : ℝ)) v with hkx1 | hkx1
  · have harg := one_sub_exp_neg_div_add_ge (x := 8 * (k : ℝ) / v) (by positivity)
      ((div_le_one hv_pos).mpr hkx1)
    rw [show -(8 * (k : ℝ) / v) = -8 * (k : ℝ) / v by ring] at harg
    have h1_ratio : (2 * (k : ℝ)) / v ≤ (1 - e) / (1 + e) :=
      (by ring : (2 * (k : ℝ)) / v = (8 * (k : ℝ) / v) / 4) ▸ harg
    have hmul : 2 * (k : ℝ) ≤ v * ((1 - e) / (1 + e)) := by
      calc 2 * (k : ℝ) = v * ((2 * (k : ℝ)) / v) := by field_simp [hv_pos.ne']
        _ ≤ v * ((1 - e) / (1 + e)) := mul_le_mul_of_nonneg_left h1_ratio hv_pos.le
    have hterm1 : gaussianQ y ≤ g₁ := by
      rw [show g₁ = 2 * p * Real.exp (-2 * (k : ℝ)) by simp [g₁, hkx1]]
      exact hpb.trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (by linarith)) (by positivity))
    linarith
  · rcases le_or_gt k K2 with hkx2 | hkx2
    · have he_lt_half : e ≤ 1 / 2 := by
        have h2 : Real.exp (-1 : ℝ) ≤ 1 / 2 := by
          rw [Real.exp_neg, one_div]
          exact (inv_strictAnti₀ zero_lt_two (by linarith [Real.exp_one_gt_d9])).le
        exact (Real.exp_le_exp.mpr ((div_le_iff₀ hv_pos).mpr (by linarith))).trans h2
      have hratio_lb : 1 / 4 ≤ (1 - e) / (1 + e) := (le_div_iff₀ (by positivity)).mpr (by linarith)
      have hterm2 : gaussianQ y ≤ g₂ := by
        rw [show g₂ = 2 * p * Real.exp (-v / 4) by simp [g₂, hkx1, hkx2]]
        exact hpb.trans (mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (by linarith [show v / 4 ≤ v * ((1 - e) / (1 + e)) by nlinarith]))
          (by positivity))
      linarith
    · have hk_ge : (K2 : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hkx2
      have h4log : 4 * Real.log v ≤ 8 * (k : ℝ) / v := (le_div_iff₀ hv_pos).mpr (by linarith)
      have he_le_v4 : e ≤ v ^ (-4 : ℝ) := by
        have hneg : -8 * (k : ℝ) / v ≤ -4 * Real.log v := by
          rw [show -8 * (k : ℝ) / v = -(8 * (k : ℝ) / v) by ring]; linarith
        calc e ≤ Real.exp (-4 * Real.log v) := Real.exp_le_exp.mpr hneg
          _ = v ^ (-4 : ℝ) := by rw [mul_comm (-4), Real.rpow_def_of_pos hv_pos]
      have hv4_le1 : v ^ (-4 : ℝ) ≤ 1 := by
        rw [Real.rpow_neg hv_pos.le]
        exact inv_le_one_of_one_le₀ (by
          rw [show v ^ (4 : ℝ) = v ^ 4 by norm_cast]; exact one_le_pow₀ (by linarith))
      have hinv_ge : 1 - v ^ (-4 : ℝ) ≤ (1 + e)⁻¹ := by
        rw [inv_eq_one_div, le_div_iff₀ (by positivity)]
        have hmul_le : (1 - v ^ (-4 : ℝ)) * (1 + e) ≤ (1 - v ^ (-4 : ℝ)) * (1 + v ^ (-4 : ℝ)) :=
          mul_le_mul_of_nonneg_left (by linarith) (sub_nonneg.mpr hv4_le1)
        nlinarith [sq_nonneg (v ^ (-4 : ℝ))]
      have hlam2_v4 : lam ^ 2 * v ^ (-4 : ℝ) ≤ 1 := by
        have hv3_le : (4 * v) * v ^ (-4 : ℝ) ≤ 1 := by
          rw [Real.rpow_neg hv_pos.le, show v ^ (4 : ℝ) = v ^ 4 by norm_cast,
            ← div_eq_mul_inv, div_le_one (pow_pos hv_pos 4)]
          have hv2 : 4 ≤ v ^ 2 := by nlinarith [hv]
          have hv3 : 4 * v ≤ v ^ 3 := (mul_le_mul_of_nonneg_right hv2 hv_pos.le).trans_eq (by ring)
          nlinarith
        exact (mul_le_mul_of_nonneg_right hlam2_le (by positivity)).trans hv3_le
      have hy2_lb : lam ^ 2 - 1 ≤ y ^ 2 / 2 := by
        have hy_half : y ^ 2 / 2 = lam ^ 2 * (1 + e)⁻¹ := by
          dsimp [y]; rw [div_pow, mul_pow, Real.sq_sqrt zero_le_two, Real.sq_sqrt (by positivity),
            div_eq_mul_inv]; ring
        rw [hy_half]
        exact (by linarith : lam ^ 2 - 1 ≤ lam ^ 2 * (1 - v ^ (-4 : ℝ))).trans
          (mul_le_mul_of_nonneg_left hinv_ge (sq_nonneg _))
      have hexp_p : Real.exp (-lam ^ 2 / 2) ≤ 2 * lam * √(2 * Real.pi) * p :=
        (inv_mul_le_iff₀ (by positivity)).mp (inv_mul_exp_le_gaussianQ hlam1)
      have hq_range3 : gaussianQ y ≤ g₃ :=
        calc gaussianQ y ≤ 2 * p * Real.exp (-(y ^ 2 - lam ^ 2) / 2) := hpb
          _ ≤ 2 * p * (Real.exp 1 * Real.exp (-lam ^ 2 / 2)) := by
              rw [← Real.exp_add]
              exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)
          _ ≤ 2 * p * (Real.exp 1 * (2 * lam * √(2 * Real.pi) * p)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp_p (Real.exp_pos _).le)
                (by positivity)
          _ = g₃ := by dsimp [g₃]; ring
      linarith

private lemma kls_paley_zygmund_union {P : Measure Ω}
    [IsProbabilityMeasure P] {M : ℕ} (hM : 0 < M) {p : ℝ} (hp : 0 < p)
    {F F' : Fin M → Set Ω} (hF_prob : ∀ i, P.real (F i) = p)
    (hF'_meas : ∀ i, MeasurableSet (F' i)) (hF'_ae : ∀ i, F i =ᵐ[P] F' i)
    {g₁ g₂ : ℕ → ℝ} {g₃ : ℝ} (hg₁_nn : ∀ k, 0 ≤ g₁ k) (hg₂_nn : ∀ k, 0 ≤ g₂ k) (hg₃_nn : 0 ≤ g₃)
    (hpair : ∀ ⦃i j : Fin M⦄, (i : ℕ) < (j : ℕ) →
      P.real (F i ∩ F j) ≤ g₁ ((j : ℕ) - (i : ℕ)) + g₂ ((j : ℕ) - (i : ℕ)) + g₃)
    (hg₁_sum : (M : ℝ) * ∑ k ∈ Finset.Icc 1 M, g₁ k ≤ (1 / 2) * (M : ℝ) * p)
    (hg₂_sum : (M : ℝ) * ∑ k ∈ Finset.Icc 1 M, g₂ k ≤ (1 / 2) * (M : ℝ) * p)
    (hg₃_sum : (M : ℝ) * (M : ℝ) * g₃ ≤ (1 / 2) * (M : ℝ) * p) :
    (M : ℝ) * p / 4 ≤ P.real (⋃ i : Fin M, F i) := by
  have hF'_prob : ∀ i : Fin M, P.real (F' i) = p := fun i ↦
    (measureReal_congr (hF'_ae i).symm).trans (hF_prob i)
  have hsum_inter_lt :
      ∑ i : Fin M, ∑ j : Fin M, (if (i : ℕ) < (j : ℕ) then P.real (F i ∩ F j) else 0) ≤
        (3 / 2) * (M : ℝ) * p := by
    have hsum_eq :
        ∑ i : Fin M, ∑ j : Fin M,
            ((if (i : ℕ) < (j : ℕ) then g₁ ((j : ℕ) - (i : ℕ)) else 0) +
              (if (i : ℕ) < (j : ℕ) then g₂ ((j : ℕ) - (i : ℕ)) else 0) + g₃) =
          (∑ i : Fin M, ∑ j : Fin M,
            (if (i : ℕ) < (j : ℕ) then g₁ ((j : ℕ) - (i : ℕ)) else 0)) +
          (∑ i : Fin M, ∑ j : Fin M,
            (if (i : ℕ) < (j : ℕ) then g₂ ((j : ℕ) - (i : ℕ)) else 0)) +
          (M : ℝ) * (M : ℝ) * g₃ := by
      simp [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_assoc]
    have h1 :
        ∑ i : Fin M, ∑ j : Fin M, (if (i : ℕ) < (j : ℕ) then P.real (F i ∩ F j) else 0) ≤
          (∑ i : Fin M, ∑ j : Fin M, (if (i : ℕ) < (j : ℕ) then g₁ ((j : ℕ) - (i : ℕ)) else 0)) +
          (∑ i : Fin M, ∑ j : Fin M, (if (i : ℕ) < (j : ℕ) then g₂ ((j : ℕ) - (i : ℕ)) else 0)) +
          (M : ℝ) * (M : ℝ) * g₃ := by
      rw [← hsum_eq]
      refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
      split_ifs with hij <;> [exact hpair hij; positivity]
    linarith [sum_lt_sub_le_mul_sum M hg₁_nn, sum_lt_sub_le_mul_sum M hg₂_nn]
  have hsum_all_F' :
      ∑ i : Fin M, ∑ j : Fin M, P.real (F' i ∩ F' j) ≤ 4 * (M : ℝ) * p := by
    have hsplit : ∀ i j : Fin M, P.real (F i ∩ F j) =
        (if i = j then P.real (F i) else 0) +
        (if (i : ℕ) < (j : ℕ) then P.real (F i ∩ F j) else 0) +
        (if (j : ℕ) < (i : ℕ) then P.real (F j ∩ F i) else 0) := fun i j ↦ by
      rcases lt_trichotomy (i : ℕ) (j : ℕ) with hij | hij | hij
      · simp [Fin.ne_of_lt hij, hij, not_lt_of_gt hij]
      · obtain rfl := Fin.ext hij; simp
      · simp [Fin.ne_of_gt hij, hij, not_lt_of_gt hij, Set.inter_comm]
    have hF_sum : ∑ i : Fin M, ∑ j : Fin M, P.real (F i ∩ F j) ≤ 4 * (M : ℝ) * p := by
      rw [Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hsplit i j]
      simp_rw [Finset.sum_add_distrib]
      have hdiag : ∑ i : Fin M, ∑ j : Fin M, (if i = j then P.real (F i) else 0) = (M : ℝ) * p := by
        simp [hF_prob, Finset.sum_const, nsmul_eq_mul]
      have hsym : ∑ i : Fin M, ∑ j : Fin M,
          (if (j : ℕ) < (i : ℕ) then P.real (F j ∩ F i) else 0) =
          ∑ i : Fin M, ∑ j : Fin M,
            (if (i : ℕ) < (j : ℕ) then P.real (F i ∩ F j) else 0) := Finset.sum_comm
      linarith
    exact (Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      measureReal_congr ((hF'_ae i).inter (hF'_ae j)).symm).trans_le hF_sum
  have hMp_pos : 0 < (M : ℝ) * p := mul_pos (Nat.cast_pos.mpr hM) hp
  have hnum_eq : ∑ i ∈ (Finset.univ : Finset (Fin M)), P.real (F' i) = (M : ℝ) * p := by
    simp [hF'_prob, Finset.sum_const, nsmul_eq_mul]
  have hpz := div_le_measureReal_biUnion_of_sum_pos P (Finset.univ : Finset (Fin M)) F'
    (fun i _ ↦ hF'_meas i) (hnum_eq ▸ hMp_pos)
  rw [hnum_eq] at hpz
  have hdiag : (M : ℝ) * p ≤ ∑ i : Fin M, ∑ j : Fin M, P.real (F' i ∩ F' j) := by
    rw [← hnum_eq]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    simpa only [Set.inter_self] using Finset.single_le_sum
      (f := fun j ↦ P.real (F' i ∩ F' j)) (fun _ _ ↦ measureReal_nonneg) hi
  have hdiv_ge : (M : ℝ) * p / 4 ≤
      ((M : ℝ) * p) ^ 2 / ∑ i : Fin M, ∑ j : Fin M, P.real (F' i ∩ F' j) := by
    rw [div_le_div_iff₀ (by norm_num) (hMp_pos.trans_le hdiag)]
    exact (mul_le_mul_of_nonneg_left hsum_all_F' hMp_pos.le).trans_eq (by ring)
  have hunion_eq : P.real (⋃ i ∈ (Finset.univ : Finset (Fin M)), F' i) =
      P.real (⋃ i : Fin M, F i) := by
    rw [show (⋃ i ∈ (Finset.univ : Finset (Fin M)), F' i) = ⋃ i : Fin M, F' i by ext ω; simp]
    exact measureReal_congr (EventuallyEqSet.countable_iUnion fun i ↦ (hF'_ae i).symm)
  exact hdiv_ge.trans (hunion_eq ▸ hpz)

private lemma kls_sum_bounds {v δ lam p c_hi C3 : ℝ} {M K2 : ℕ}
    (hv_1536 : 1536 ≤ v) (hδ_le : δ ≤ 1 / 4) (hp_pos : 0 < p) (hc_hi_pos : 0 < c_hi)
    (hC3_def : C3 = 4 * Real.exp 1 * √(2 * Real.pi) * (2 * √2) * c_hi)
    (hv_C3 : (2 * C3) ^ 3 < v) (hlam_le : lam ≤ 2 * √(2 * v))
    (hMp_ub : (M : ℝ) * p ≤ c_hi * v ^ (-1 + 2 * δ / 3))
    (hK2_le : (K2 : ℝ) ≤ v * Real.log v / 2) :
    let g₁ : ℕ → ℝ := fun k ↦ if 8 * (k : ℝ) ≤ v then 2 * p * Real.exp (-2 * (k : ℝ)) else 0
    let g₂ : ℕ → ℝ := fun k ↦
      if v < 8 * (k : ℝ) ∧ k ≤ K2 then 2 * p * Real.exp (-v / 4) else 0
    let g₃ : ℝ := 4 * Real.exp 1 * √(2 * Real.pi) * lam * p ^ 2
    ((M : ℝ) * ∑ k ∈ Finset.Icc 1 M, g₁ k ≤ (1 / 2) * (M : ℝ) * p) ∧
      ((M : ℝ) * ∑ k ∈ Finset.Icc 1 M, g₂ k ≤ (1 / 2) * (M : ℝ) * p) ∧
      ((M : ℝ) * (M : ℝ) * g₃ ≤ (1 / 2) * (M : ℝ) * p) := by
  intro g₁ g₂ g₃
  have hv_pos : 0 < v := by linarith
  have hp_nn : 0 ≤ p := hp_pos.le
  have hlogv_le : Real.log v ≤ v := by linarith [Real.log_le_sub_one_of_pos hv_pos]
  have hC3_pos : 0 < C3 := hC3_def ▸ by positivity
  refine ⟨?_, ?_, ?_⟩
  · have hgeom : ∑ k ∈ Finset.Icc 1 M, (Real.exp (-2 : ℝ)) ^ k ≤ 1 / 4 := by
      have hpos5 : (5 : ℝ) ≤ Real.exp 2 := by
        linarith [Real.quadratic_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      have hlt1 : Real.exp (-2 : ℝ) ≤ 1 / 5 := by
        rw [Real.exp_neg, one_div]; exact inv_anti₀ (by norm_num) hpos5
      have hsum_ico : ∑ k ∈ Finset.Icc 1 M, (Real.exp (-2 : ℝ)) ^ k ≤
          Real.exp (-2 : ℝ) * (((Real.exp (-2 : ℝ)) ^ M - 1) / (Real.exp (-2 : ℝ) - 1)) := by
        rw [← geom_sum_eq (by linarith : Real.exp (-2 : ℝ) ≠ 1), Finset.mul_sum,
          ← Finset.Ico_succ_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
        exact Finset.sum_le_sum fun k _ ↦ by simp [pow_succ', add_comm]
      have hdiv_le : ((Real.exp (-2 : ℝ)) ^ M - 1) / (Real.exp (-2 : ℝ) - 1) ≤ 5 / 4 := by
        rw [← neg_div_neg_eq, div_le_iff₀ (by linarith)]
        nlinarith [pow_nonneg (Real.exp_pos (-2 : ℝ)).le M]
      have hdiv_nn : 0 ≤ ((Real.exp (-2 : ℝ)) ^ M - 1) / (Real.exp (-2 : ℝ) - 1) :=
        div_nonneg_of_nonpos
          (sub_nonpos.mpr (pow_le_one₀ (Real.exp_pos (-2 : ℝ)).le (by linarith))) (by linarith)
      exact hsum_ico.trans ((mul_le_mul hlt1 hdiv_le hdiv_nn (by norm_num)).trans_eq (by norm_num))
    have hsum_k : ∑ k ∈ Finset.Icc 1 M, g₁ k ≤ (1 / 2) * p :=
      calc ∑ k ∈ Finset.Icc 1 M, g₁ k
          ≤ ∑ k ∈ Finset.Icc 1 M, 2 * p * (Real.exp (-2 : ℝ)) ^ k :=
            Finset.sum_le_sum fun k _ ↦ by
              dsimp [g₁]; split_ifs
              · rw [show (-2 : ℝ) * (k : ℝ) = (k : ℕ) * (-2 : ℝ) by ring, Real.exp_nat_mul]
              · positivity
        _ = 2 * p * ∑ k ∈ Finset.Icc 1 M, (Real.exp (-2 : ℝ)) ^ k := (Finset.mul_sum _ _ _).symm
        _ ≤ (1 / 2) * p := by linarith [mul_le_mul_of_nonneg_left hgeom (by positivity : 0 ≤ 2 * p)]
    nlinarith [Nat.cast_nonneg (α := ℝ) M]
  · let S2 : Finset ℕ := (Finset.Icc 1 M).filter fun k ↦ v < 8 * (k : ℝ) ∧ k ≤ K2
    have hcard : (S2.card : ℝ) ≤ v ^ 2 := by
      have hc : S2.card ≤ (Finset.Icc 1 K2).card := Finset.card_le_card fun k hk ↦
        Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).1,
          (Finset.mem_filter.mp hk).2.2⟩
      have hc2 : (S2.card : ℝ) ≤ (K2 : ℝ) := by
        exact_mod_cast hc.trans (by simp : (Finset.Icc 1 K2).card ≤ K2)
      exact hc2.trans (hK2_le.trans (by nlinarith [hlogv_le]))
    have hev_le : v ^ 2 * Real.exp (-v / 4) ≤ 1 / 4 := by
      have hexp_ge := Real.pow_div_factorial_le_exp (v / 4) (by positivity) 3
      rw [show ((3 : ℕ).factorial : ℝ) = 6 by norm_num] at hexp_ge
      rw [show -v / 4 = -(v / 4) by ring, Real.exp_neg, ← div_eq_mul_inv,
        div_le_iff₀ (Real.exp_pos _)]
      nlinarith [show v ^ 2 ≤ 1 / 4 * ((v / 4) ^ 3 / 6) by nlinarith [hv_1536]]
    have hsum_k : ∑ k ∈ Finset.Icc 1 M, g₂ k ≤ (1 / 2) * p := by
      rw [show ∑ k ∈ Finset.Icc 1 M, g₂ k = ∑ _k ∈ S2, (2 * p * Real.exp (-v / 4)) from
        (Finset.sum_filter _ _).symm, Finset.sum_const, nsmul_eq_mul]
      have hm1 := mul_le_mul_of_nonneg_right hcard (by positivity : 0 ≤ 2 * p * Real.exp (-v / 4))
      have hm2 := mul_le_mul_of_nonneg_left hev_le (by positivity : 0 ≤ 2 * p)
      linarith
    nlinarith [Nat.cast_nonneg (α := ℝ) M]
  · have hv_neg_third : v ^ (-(1 / 3 : ℝ)) ≤ (2 * C3)⁻¹ := by
      rw [Real.rpow_neg hv_pos.le]; refine inv_anti₀ (by positivity) ?_
      have h1 : (2 * C3 : ℝ) = ((2 * C3) ^ 3) ^ (1 / 3 : ℝ) := by
        rw [← Real.rpow_natCast (2 * C3) 3, ← Real.rpow_mul (by positivity)]; norm_num
      exact h1 ▸ Real.rpow_le_rpow (by positivity) hv_C3.le (by norm_num)
    have hsqrt2v : √(2 * v) = √2 * v ^ (1 / 2 : ℝ) := by
      rw [Real.sqrt_mul zero_le_two, Real.sqrt_eq_rpow v]
    have hlam_Mp : lam * ((M : ℝ) * p) ≤ (2 * √2 * c_hi) * v ^ (-1 + 2 * δ / 3 + 1 / 2) :=
      calc lam * ((M : ℝ) * p)
          ≤ (2 * √(2 * v)) * (c_hi * v ^ (-1 + 2 * δ / 3)) :=
            mul_le_mul hlam_le hMp_ub (mul_nonneg (Nat.cast_nonneg _) hp_nn) (by positivity)
        _ = (2 * √2 * c_hi) * (v ^ (1 / 2 : ℝ) * v ^ (-1 + 2 * δ / 3)) := by rw [hsqrt2v]; ring
        _ = (2 * √2 * c_hi) * v ^ (-1 + 2 * δ / 3 + 1 / 2) := by
            rw [← Real.rpow_add hv_pos]; congr 2; ring
    have hC3_le := mul_le_mul_of_nonneg_left hlam_Mp (by positivity :
      0 ≤ 4 * Real.exp 1 * √(2 * Real.pi))
    have hcoeff : 4 * Real.exp 1 * √(2 * Real.pi) * lam * (M : ℝ) * p ≤ 1 / 2 :=
      calc 4 * Real.exp 1 * √(2 * Real.pi) * lam * (M : ℝ) * p
          = 4 * Real.exp 1 * √(2 * Real.pi) * (lam * ((M : ℝ) * p)) := by ring
        _ ≤ C3 * v ^ (-1 + 2 * δ / 3 + 1 / 2) := by rw [hC3_def]; linarith
        _ ≤ C3 * v ^ (-(1 / 3 : ℝ)) := mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)) hC3_pos.le
        _ ≤ C3 * (2 * C3)⁻¹ := mul_le_mul_of_nonneg_left hv_neg_third hC3_pos.le
        _ = 1 / 2 := by field_simp [hC3_pos.ne']
    calc (M : ℝ) * (M : ℝ) * g₃
        = (4 * Real.exp 1 * √(2 * Real.pi) * lam * (M : ℝ) * p) * ((M : ℝ) * p) := by
          dsimp [g₃]; ring
      _ ≤ (1 / 2) * (M : ℝ) * p := by nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) M) hp_nn]

/-- Paley–Zygmund lower bound on the probability that at least one standardized increment in KLS
block `v` exceeds `lilBlockThreshold δ v`. -/
theorem IsBrownianReal.measureReal_lilBlock_ge (hW : IsBrownianReal W P)
    {δ : ℝ} (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1 / 4) :
    ∃ V₀ : ℝ, 256 ≤ V₀ ∧ ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ v ≥ V₀,
      c₀ * v ^ (-1 + 2 * δ / 3) ≤
        P.real (⋃ i : Fin (lilBlockCount v),
          {ω | lilBlockThreshold δ v < lilBlockIncr W v i ω}) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let c_lo : ℝ := (8 * √Real.pi * Real.exp 1)⁻¹ / 32
  let c_hi : ℝ := (2 * √Real.pi)⁻¹ / 16
  let C3 : ℝ := 4 * Real.exp 1 * √(2 * Real.pi) * (2 * √2) * c_hi
  let V₀ : ℝ := max 1536 ((2 * C3) ^ 3 + 1)
  refine ⟨V₀, (by norm_num : (256 : ℝ) ≤ 1536).trans (le_max_left _ _),
    c_lo / 4, by positivity, fun v hv ↦ ?_⟩
  have hv_1536 : 1536 ≤ v := (le_max_left _ _).trans hv
  have hv_pos : 0 < v := by linarith
  have hv_C3 : (2 * C3) ^ 3 < v := lt_of_lt_of_le (lt_add_one _) ((le_max_right _ _).trans hv)
  have hlogv_nn : 0 ≤ Real.log v := Real.log_nonneg (by linarith)
  obtain ⟨hlam1, _, hlam_le, hlam2_ge, hlam2_le, hM_pos, hMp_lb, hMp_ub⟩ :=
    kls_gaussianQ_bounds hδ_pos hδ_le (by linarith : 256 ≤ v)
  let lam : ℝ := lilBlockThreshold δ v; let p : ℝ := gaussianQ lam; let M : ℕ := lilBlockCount v
  have hp_pos : 0 < p := gaussianQ_pos lam
  have hlam2_v : v ≤ lam ^ 2 / 2 := by
    have hc2_nn : 0 ≤ lilBlockCoeff δ := by dsimp [lilBlockCoeff]; linarith
    linarith [hlam2_ge, mul_nonneg (mul_nonneg zero_le_two hc2_nn) hlogv_nn]
  have hlam2_4v : lam ^ 2 ≤ 4 * v := by
    have hc2_lt : lilBlockCoeff δ < 1 := by dsimp [lilBlockCoeff]; linarith
    have hlog_sq : (Real.log v) ^ 2 ≤ v :=
      (div_le_one hv_pos).mp (log_sq_div_le_one (by linarith))
    have hlog_sqrt : Real.log v ≤ √v := by
      rw [← Real.sqrt_sq hlogv_nn]; exact Real.sqrt_le_sqrt hlog_sq
    have h16 : (16 : ℝ) ≤ √v := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 16)]; exact Real.sqrt_le_sqrt (by linarith)
    have hlog_v16 : 16 * Real.log v ≤ v := by nlinarith [Real.sq_sqrt hv_pos.le]
    have hclog : lilBlockCoeff δ * Real.log v ≤ Real.log v :=
      mul_le_of_le_one_left hlogv_nn hc2_lt.le
    linarith [hlam2_le]
  let F : Fin M → Set Ω := fun i ↦ {ω | lam < lilBlockIncr W v i ω}
  have hZ_ae : ∀ i : Fin M, AEMeasurable (lilBlockIncr W v i) P := fun i ↦
    ((hW.toIsPreBrownianReal.aemeasurable _).sub
      (hW.toIsPreBrownianReal.aemeasurable _)).div_const _
  let Z' : Fin M → Ω → ℝ := fun i ↦ (hZ_ae i).mk (lilBlockIncr W v i)
  let F' : Fin M → Set Ω := fun i ↦ Z' i ⁻¹' Ioi lam
  have hF_prob : ∀ i : Fin M, P.real (F i) = p := fun i ↦
    (hW.measureReal_normIncr_gt_eq_gaussianQ (lilBlockStart_lt_lilBlockGrid hv_pos i) lam).2
  let K2 : ℕ := ⌊v * Real.log v / 2⌋₊
  let g₁ : ℕ → ℝ := fun k ↦ if 8 * (k : ℝ) ≤ v then 2 * p * Real.exp (-2 * (k : ℝ)) else 0
  let g₂ : ℕ → ℝ := fun k ↦ if v < 8 * (k : ℝ) ∧ k ≤ K2 then 2 * p * Real.exp (-v / 4) else 0
  let g₃ : ℝ := 4 * Real.exp 1 * √(2 * Real.pi) * lam * p ^ 2
  obtain ⟨hg₁_sum, hg₂_sum, hg₃_sum⟩ := kls_sum_bounds hv_1536 hδ_le hp_pos (by positivity)
    rfl hv_C3 hlam_le hMp_ub (Nat.floor_le (by positivity))
  have hpoint_pair : ∀ ⦃i j : Fin M⦄, (i : ℕ) < (j : ℕ) →
      P.real (F i ∩ F j) ≤ g₁ ((j : ℕ) - (i : ℕ)) + g₂ ((j : ℕ) - (i : ℕ)) + g₃ := fun i j hij ↦ by
    have hlt := measureReal_inter_gt_le_gaussianQ hW (lilBlockStart_lt_lilBlockGrid hv_pos i)
      (lilBlockGrid_strictMono hv_pos hij) (zero_le_one.trans hlam1)
    have hsqrt_ratio : √((lilBlockGrid v i : ℝ) / (lilBlockGrid v j : ℝ)) =
        Real.exp (-8 * ((j - i : ℕ) : ℝ) / v) := by
      rw [lilBlockGrid_apply, lilBlockGrid_apply, ← Real.exp_sub]
      have harg : (Real.exp v + 16 * ((i + 1 : ℕ) : ℝ) / v) -
          (Real.exp v + 16 * ((j + 1 : ℕ) : ℝ) / v) = (-8 * ((j - i : ℕ) : ℝ) / v) * 2 := by
        rw [Nat.cast_sub hij.le]; push_cast; ring
      rw [harg, Real.exp_mul, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
        Real.sqrt_sq (Real.exp_pos _).le]
    exact (hsqrt_ratio ▸ hlt).trans (kls_point_pair_bound hv_1536 hlam1 hlam2_v hlam2_4v
      (Nat.sub_pos_of_lt hij) (Nat.lt_floor_add_one _))
  have hpz_union := kls_paley_zygmund_union hM_pos hp_pos hF_prob
    (fun i ↦ (hZ_ae i).measurable_mk measurableSet_Ioi)
    (fun i ↦ (hZ_ae i).ae_eq_mk.mono fun ω hω ↦ by
      change (lam < lilBlockIncr W v i ω) ↔ (lam < Z' i ω); dsimp only [Z']; rw [hω])
    (fun k ↦ by dsimp [g₁]; split_ifs <;> positivity)
    (fun k ↦ by dsimp [g₂]; split_ifs <;> positivity)
    (by positivity) hpoint_pair hg₁_sum hg₂_sum hg₃_sum
  calc c_lo / 4 * v ^ (-1 + 2 * δ / 3)
      = (c_lo * v ^ (-1 + 2 * δ / 3)) / 4 := by ring
    _ ≤ ((M : ℝ) * p) / 4 := div_le_div_of_nonneg_right hMp_lb (by norm_num)
    _ ≤ P.real (⋃ i : Fin M, F i) := hpz_union

end BlockPaleyZygmund

end ProbabilityTheory

end
