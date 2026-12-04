/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.FormalizedPaper.FirmlyNonexpansive
public import Mathlib.Topology.MetricSpace.Contracting

/-!
# Geometric Halpern Iteration and Cocoercive–Contractive Reductions

Reusable first-order fixed-point and monotone-inclusion theory on real inner product and vector
spaces, bridging cocoercive and nonexpansive operators, Tikhonov contraction regularization,
general anchored Halpern vs. Nesterov three-term recurrences, and Park–Ryu (2022) geometric Halpern
iteration:

1. **Cocoercive–nonexpansive & Tikhonov contraction bridges**: explicit `Real.toNNReal`
   Lipschitz equivalence (`Optimization.lipschitzWith_toNNReal_iff`), fixed-point vs. residual-zero
   identifications (`Optimization.isFixedPt_iff_sub_eq_zero`,
   `Optimization.eq_zero_iff_isFixedPt_sub_smul`), equivalence between `β`-cocoercivity of `G` and
   `1`-Lipschitzness of `x ↦ x - (2 * β) • G x`
   (`Optimization.isCocoercive_iff_lipschitzWith_one_sub_two_smul`), dual characterization of
   `1`-Lipschitz maps via `(1 / 2)`-cocoercivity of `x ↦ x - T x`
   (`Optimization.lipschitzWith_one_iff_isCocoercive_half`), and Tikhonov regularization contraction
   bounds (`IsCocoercive.lipschitzWith_tikhonov`, `IsCocoercive.contractingWith_tikhonov`).
2. **General anchored Halpern and Nesterov three-term equivalence**:
   `Optimization.anchoredHalpernIter`, bidirectional equivalence with the Nesterov three-term
   recurrence and Krasnoselskii–Mann-plus-correction decomposition
   (`Optimization.nesterovStep_eq_km_add`, `Optimization.anchoredHalpernIter_eq_nesterov`,
   `Optimization.eq_anchoredHalpernIter_of_nesterov`).
3. **Park–Ryu geometric Halpern iteration, Lyapunov identity, and tight linear rate**:
   geometric weight schedule `Optimization.geomHalpernPhi`, anchor stepsizes
   `Optimization.geomHalpernLambda`, iterates `Optimization.geomHalpernIter`, Lyapunov sequence
   `Optimization.geomHalpernLyapunov`, exact Lyapunov step identity and nonpositivity
   (`Optimization.geomHalpernLyapunov_step_eq`, `Optimization.geomHalpernLyapunov_nonpos`), tight
   sum-of-squares fixed-point residual bound `Optimization.geomHalpernIter_residual_le`, explicit
   geometric-sum formulas (`Optimization.geomHalpernBound_eq_of_lt_one`,
   `Optimization.geomHalpernBound_le`, `Optimization.geomHalpernBound_one`), and linear iterate
   convergence (`Optimization.geomHalpernIter_dist_le`, `Optimization.tendsto_geomHalpernIter`).
4. **Nontrivial tightness, sharpness, and non-vacuity witnesses**: exact equality attainment for
   `T x = (-ρ) • x` at `k = 1` and `k = 3` (`Optimization.geomHalpernIter_neg_smul_one`,
   `Optimization.geomHalpernIter_neg_smul_three`,
   `Optimization.exists_geomHalpernIter_neg_smul_three_sharp`), sharpness of `2 / k` against
   `2 / (k + 1)` at `k = 1`, `ρ = 1` (`Optimization.exists_geomHalpernIter_neg_id_one_sharp`), and
   a `1`-cocoercive Tikhonov contraction witness
   (`Optimization.exists_isCocoercive_tikhonov_contracting_witness`).

## Main declarations

- **Cocoercive–nonexpansive & Tikhonov bridges**: `Optimization.lipschitzWith_toNNReal_iff`,
  `Optimization.isFixedPt_iff_sub_eq_zero`, `Optimization.eq_zero_iff_isFixedPt_sub_smul`,
  `Optimization.isCocoercive_iff_lipschitzWith_one_sub_two_smul`,
  `Optimization.lipschitzWith_one_iff_isCocoercive_half`, `Optimization.tikhonovFactor_pos`,
  `Optimization.tikhonovFactor_mem_Ioo`, `IsCocoercive.lipschitzWith_tikhonov`,
  `IsCocoercive.contractingWith_tikhonov`.
- **Anchored Halpern & Nesterov equivalence**: `Optimization.anchoredHalpernIter`,
  `Optimization.anchoredHalpernIter_def`, `Optimization.anchoredHalpernIter_zero`,
  `Optimization.anchoredHalpernIter_succ`, `Optimization.nesterovStep_eq_km_add`,
  `Optimization.anchoredHalpernIter_eq_nesterov`, `Optimization.eq_anchoredHalpernIter_of_nesterov`.
- **Geometric Halpern schedule, iterates & convergence**: `Optimization.geomHalpernPhi`,
  `Optimization.geomHalpernPhi_def`, `Optimization.geomHalpernPhi_zero`,
  `Optimization.geomHalpernPhi_succ`, `Optimization.geomHalpernPhi_nonneg`,
  `Optimization.geomHalpernPhi_pos`, `Optimization.sq_mul_geomHalpernPhi_succ`,
  `Optimization.geomHalpernPhi_one`, `Optimization.geomHalpernLambda`,
  `Optimization.geomHalpernLambda_def`, `Optimization.geomHalpernLambda_zero`,
  `Optimization.geomHalpernLambda_pos`, `Optimization.geomHalpernLambda_le_one`,
  `Optimization.geomHalpernIter`, `Optimization.geomHalpernIter_def`,
  `Optimization.geomHalpernIter_zero`, `Optimization.geomHalpernIter_succ`,
  `Optimization.geomHalpernIter_one`, `Optimization.geomHalpernLyapunov`,
  `Optimization.geomHalpernLyapunov_def`, `Optimization.geomHalpernLyapunov_zero`,
  `Optimization.geomHalpernLyapunov_one`, `Optimization.geomHalpernLyapunov_step_eq`,
  `Optimization.geomHalpernLyapunov_nonpos`, `Optimization.geomHalpernIter_residual_le`,
  `Optimization.geomHalpernBound_eq_of_lt_one`, `Optimization.geomHalpernBound_le`,
  `Optimization.geomHalpernBound_one`, `Optimization.geomHalpernIter_dist_le`,
  `Optimization.tendsto_geomHalpernIter`.
- **Witnesses**: `Optimization.geomHalpernIter_neg_smul_one`,
  `Optimization.geomHalpernIter_neg_smul_three`,
  `Optimization.exists_geomHalpernIter_neg_smul_three_sharp`,
  `Optimization.exists_geomHalpernIter_neg_id_one_sharp`,
  `Optimization.exists_isCocoercive_tikhonov_contracting_witness`.
-/

@[expose] public section

open Filter Topology
open scoped InnerProductSpace

namespace Optimization

/-! ### 1. Cocoercive–Nonexpansive & Tikhonov Contraction Bridges -/

section LipschitzNorm
variable {H : Type*} [SeminormedAddCommGroup H]

/-- A map `T : H → H` is `Real.toNNReal ρ`-Lipschitz (for `0 ≤ ρ`) if and only if
`‖T x - T y‖ ≤ ρ * ‖x - y‖` for all `x, y : H`. -/
theorem lipschitzWith_toNNReal_iff {ρ : ℝ} (hρ : 0 ≤ ρ) {T : H → H} :
    LipschitzWith (Real.toNNReal ρ) T ↔ ∀ x y : H, ‖T x - T y‖ ≤ ρ * ‖x - y‖ := by
  rw [lipschitzWith_iff_dist_le_mul, Real.coe_toNNReal ρ hρ]
  simp only [dist_eq_norm]

end LipschitzNorm

section FixedPtZero
variable {H : Type*} [AddCommGroup H]

/-- Fixed points of `T : H → H` coincide with zeros of the residual `x ↦ x - T x`. -/
theorem isFixedPt_iff_sub_eq_zero (T : H → H) (x : H) :
    Function.IsFixedPt T x ↔ x - T x = 0 := by
  rw [Function.IsFixedPt, sub_eq_zero, eq_comm]

variable [Module ℝ H]

/-- For any `η ≠ 0`, zeros of `G : H → H` coincide with fixed points of `y ↦ y - η • G y`. -/
theorem eq_zero_iff_isFixedPt_sub_smul {η : ℝ} (hη : η ≠ 0) (G : H → H) (x : H) :
    G x = 0 ↔ Function.IsFixedPt (fun y ↦ y - η • G y) x := by
  rw [Function.IsFixedPt, sub_eq_self, smul_eq_zero, or_iff_right hη]

end FixedPtZero

section CocoerciveTikhonov

/-- Strict positivity of the Tikhonov contraction factor `1 - μ * η` whenever `0 < β`, `0 ≤ μ`,
and `η ≤ 2 * β / (1 + 2 * μ * β)`. -/
theorem tikhonovFactor_pos {β μ η : ℝ} (hβ : 0 < β) (hμ : 0 ≤ μ)
    (hη : η ≤ 2 * β / (1 + 2 * μ * β)) : 0 < 1 - μ * η := by
  have hden : 0 < 1 + 2 * μ * β := by positivity
  have hmul : μ * η ≤ (2 * μ * β) / (1 + 2 * μ * β) := by
    calc μ * η ≤ μ * (2 * β / (1 + 2 * μ * β)) := mul_le_mul_of_nonneg_left hη hμ
      _ = (2 * μ * β) / (1 + 2 * μ * β) := by ring
  have hlt : (2 * μ * β) / (1 + 2 * μ * β) < 1 := by rw [div_lt_one hden]; linarith
  linarith

/-- Open unit-interval membership `1 - μ * η ∈ (0, 1)` for the Tikhonov contraction factor under
`0 < β`, `0 < μ`, `0 < η`, and `η ≤ 2 * β / (1 + 2 * μ * β)`. -/
theorem tikhonovFactor_mem_Ioo {β μ η : ℝ} (hβ : 0 < β) (hμ : 0 < μ) (hη0 : 0 < η)
    (hη1 : η ≤ 2 * β / (1 + 2 * μ * β)) : 1 - μ * η ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨tikhonovFactor_pos hβ hμ.le hη1, sub_lt_self 1 (mul_pos hμ hη0)⟩

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- An operator `G : H → H` is `β`-cocoercive (`0 < β`) if and only if the forward step
`x ↦ x - (2 * β) • G x` is `1`-Lipschitz. -/
theorem isCocoercive_iff_lipschitzWith_one_sub_two_smul {β : ℝ} (hβ : 0 < β) {G : H → H} :
    IsCocoercive β G ↔ LipschitzWith 1 (fun x ↦ x - (2 * β) • G x) := by
  rw [isCocoercive_iff, lipschitzWith_iff_dist_le_mul]
  simp only [NNReal.coe_one, one_mul, dist_eq_norm]
  refine forall₂_congr fun x y ↦ ?_
  have hsub : (x - (2 * β) • G x) - (y - (2 * β) • G y) = (x - y) - (2 * β) • (G x - G y) := by
    rw [smul_sub]; abel
  have hsq_iff : ‖(x - y) - (2 * β) • (G x - G y)‖ ≤ ‖x - y‖ ↔
      ‖(x - y) - (2 * β) • (G x - G y)‖ ^ 2 ≤ ‖x - y‖ ^ 2 :=
    ⟨fun h ↦ pow_le_pow_left₀ (norm_nonneg _) h 2, fun h ↦ by
      have habs := sq_le_sq.mp h
      rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)] at habs⟩
  have hexp : ‖(x - y) - (2 * β) • (G x - G y)‖ ^ 2 =
      ‖x - y‖ ^ 2 - 4 * β * ⟪G x - G y, x - y⟫_ℝ + 4 * β ^ 2 * ‖G x - G y‖ ^ 2 := by
    rw [norm_sub_sq_real (x - y) ((2 * β) • (G x - G y)), real_inner_smul_right, norm_smul,
      Real.norm_of_nonneg (by positivity), real_inner_comm]
    ring
  rw [hsub, hsq_iff, hexp]
  have h4β : 0 < 4 * β := by positivity
  constructor <;> intro h <;> nlinarith

/-- An operator `T : H → H` is `1`-Lipschitz if and only if its residual `x ↦ x - T x` is
`(1 / 2)`-cocoercive. -/
theorem lipschitzWith_one_iff_isCocoercive_half {T : H → H} :
    LipschitzWith 1 T ↔ IsCocoercive (1 / 2) (fun x ↦ x - T x) := by
  have h := isCocoercive_iff_lipschitzWith_one_sub_two_smul (H := H) (G := fun x ↦ x - T x)
    (by norm_num : (0 : ℝ) < 1 / 2)
  have hfun : (fun x : H ↦ x - (2 * (1 / 2 : ℝ)) • (x - T x)) = T := by ext x; norm_num
  rw [hfun] at h
  exact h.symm

/-- **Tikhonov Lipschitz bound**: if `G : H → H` is `β`-cocoercive (`0 < β`), `0 ≤ μ`, `0 ≤ η`,
and `η ≤ 2 * β / (1 + 2 * μ * β)`, then `x ↦ x - η • (G x + μ • x)` is
`Real.toNNReal (1 - μ * η)`-Lipschitz. -/
theorem _root_.IsCocoercive.lipschitzWith_tikhonov {β μ η : ℝ} {G : H → H}
    (hG : IsCocoercive β G) (hβ : 0 < β) (hμ : 0 ≤ μ) (hη0 : 0 ≤ η)
    (hη1 : η ≤ 2 * β / (1 + 2 * μ * β)) :
    LipschitzWith (Real.toNNReal (1 - μ * η)) (fun x ↦ x - η • (G x + μ • x)) := by
  set c : ℝ := 1 - μ * η
  have hc_pos : 0 < c := tikhonovFactor_pos hβ hμ hη1
  rw [lipschitzWith_toNNReal_iff hc_pos.le]
  intro x y
  have hsub : (x - η • (G x + μ • x)) - (y - η • (G y + μ • y)) =
      c • (x - y) - η • (G x - G y) := by
    simp only [c, smul_add, smul_sub, sub_smul, one_smul, smul_smul]; rw [mul_comm μ η]; abel
  have hden : 0 < 1 + 2 * μ * β := by positivity
  have hstep : η * (1 + 2 * μ * β) ≤ 2 * β := (le_div_iff₀ hden).mp hη1
  have hslack : 0 ≤ 2 * c * β - η := by dsimp only [c]; linarith
  have hcoc : β * ‖G x - G y‖ ^ 2 ≤ ⟪G x - G y, x - y⟫_ℝ := hG x y
  have hexp : ‖c • (x - y) - η • (G x - G y)‖ ^ 2 =
      c ^ 2 * ‖x - y‖ ^ 2 - 2 * c * η * ⟪G x - G y, x - y⟫_ℝ + η ^ 2 * ‖G x - G y‖ ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg hc_pos.le,
      Real.norm_of_nonneg hη0, real_inner_smul_left, real_inner_smul_right, real_inner_comm]
    ring
  have hsq : ‖(x - η • (G x + μ • x)) - (y - η • (G y + μ • y))‖ ^ 2 ≤ (c * ‖x - y‖) ^ 2 := by
    rw [hsub, hexp]
    have hinner : 2 * c * η * (β * ‖G x - G y‖ ^ 2) ≤ 2 * c * η * ⟪G x - G y, x - y⟫_ℝ :=
      mul_le_mul_of_nonneg_left hcoc (by positivity)
    have htail : 0 ≤ η * (2 * c * β - η) * ‖G x - G y‖ ^ 2 :=
      mul_nonneg (mul_nonneg hη0 hslack) (sq_nonneg _)
    linarith [show (c * ‖x - y‖) ^ 2 = c ^ 2 * ‖x - y‖ ^ 2 by ring,
      show 2 * c * η * (β * ‖G x - G y‖ ^ 2) - η ^ 2 * ‖G x - G y‖ ^ 2 =
        η * (2 * c * β - η) * ‖G x - G y‖ ^ 2 by ring]
  have habs := sq_le_sq.mp hsq
  rwa [abs_of_nonneg (norm_nonneg _),
    abs_of_nonneg (mul_nonneg hc_pos.le (norm_nonneg _))] at habs

/-- **Tikhonov contraction theorem**: if `G : H → H` is `β`-cocoercive (`0 < β`), `0 < μ`, `0 < η`,
and `η ≤ 2 * β / (1 + 2 * μ * β)`, then `x ↦ x - η • (G x + μ • x)` is `ContractingWith` constant
`Real.toNNReal (1 - μ * η)`. -/
theorem _root_.IsCocoercive.contractingWith_tikhonov {β μ η : ℝ} {G : H → H}
    (hG : IsCocoercive β G) (hβ : 0 < β) (hμ : 0 < μ) (hη0 : 0 < η)
    (hη1 : η ≤ 2 * β / (1 + 2 * μ * β)) :
    ContractingWith (Real.toNNReal (1 - μ * η)) (fun x ↦ x - η • (G x + μ • x)) := by
  refine ⟨?_, hG.lipschitzWith_tikhonov hβ hμ.le hη0.le hη1⟩
  have hmem := tikhonovFactor_mem_Ioo hβ hμ hη0 hη1
  exact_mod_cast (show ((Real.toNNReal (1 - μ * η) : NNReal) : ℝ) < 1 by
    rw [Real.coe_toNNReal _ hmem.1.le]; exact hmem.2)

end CocoerciveTikhonov

/-! ### 2. General Anchored Halpern & Nesterov Three-Term Equivalence -/

section AnchoredHalpern

section Defs
variable {H : Type*} [AddCommMonoid H] [Module ℝ H]

/-- General anchored Halpern iteration generated by `T : H → H`, anchor weight schedule
`lam : ℕ → ℝ`, anchor point `u : H`, and initial point `x₀ : H`:
`x 0 = x₀` and `x (k + 1) = lam k • u + (1 - lam k) • T (x k)`. -/
def anchoredHalpernIter (T : H → H) (lam : ℕ → ℝ) (u x₀ : H) : ℕ → H
  | 0 => x₀
  | k + 1 => lam k • u + (1 - lam k) • T (anchoredHalpernIter T lam u x₀ k)

/-- Stepwise definitional equation for `anchoredHalpernIter`. -/
theorem anchoredHalpernIter_def (T : H → H) (lam : ℕ → ℝ) (u x₀ : H) :
    ∀ k : ℕ, anchoredHalpernIter T lam u x₀ k =
      match k with
      | 0 => x₀
      | m + 1 => lam m • u + (1 - lam m) • T (anchoredHalpernIter T lam u x₀ m)
  | 0 => rfl | _ + 1 => rfl

@[simp, grind =]
theorem anchoredHalpernIter_zero (T : H → H) (lam : ℕ → ℝ) (u x₀ : H) :
    anchoredHalpernIter T lam u x₀ 0 = x₀ := rfl

@[simp, grind =]
theorem anchoredHalpernIter_succ (T : H → H) (lam : ℕ → ℝ) (u x₀ : H) (k : ℕ) :
    anchoredHalpernIter T lam u x₀ (k + 1) =
      lam k • u + (1 - lam k) • T (anchoredHalpernIter T lam u x₀ k) := rfl

end Defs

section NesterovEquiv
variable {H : Type*} [AddCommGroup H] [Module ℝ H]

/-- Algebraic identity equating a Nesterov three-term step to a Krasnoselskii–Mann step plus
operator-difference momentum correction whenever `b + 1 ≠ 0`. -/
theorem nesterovStep_eq_km_add {a b : ℝ} (hb : b + 1 ≠ 0) (xk txk txprev : H) :
    ((a + 1) / (b + 1)) • xk + (b / (b + 1)) • txk - (a / (b + 1)) • txprev =
      (1 - (b - a) / (b + 1)) • xk + ((b - a) / (b + 1)) • txk +
        (a / (b + 1)) • (txk - txprev) := by
  have h1 : 1 - (b - a) / (b + 1) = (a + 1) / (b + 1) := by field_simp [hb]; ring
  have h2 : (b - a) / (b + 1) + a / (b + 1) = b / (b + 1) := by field_simp [hb]; ring
  rw [h1, smul_sub]
  calc ((a + 1) / (b + 1)) • xk + (b / (b + 1)) • txk - (a / (b + 1)) • txprev
      = ((a + 1) / (b + 1)) • xk + (((b - a) / (b + 1) + a / (b + 1)) • txk) -
          (a / (b + 1)) • txprev := by rw [h2]
    _ = ((a + 1) / (b + 1)) • xk + ((b - a) / (b + 1)) • txk +
          ((a / (b + 1)) • txk - (a / (b + 1)) • txprev) := by rw [add_smul]; abel

/-- **Anchored Halpern to Nesterov three-term equivalence**: if `φ : ℕ → ℝ` satisfies
`∀ k, φ k + 1 ≠ 0`, then `x := anchoredHalpernIter T (fun k ↦ 1 / (1 + φ k)) x₀ x₀` satisfies the
initial Nesterov step at `k = 0` and, for every `k ≥ 1`, both the Nesterov three-term recurrence and
its Krasnoselskii–Mann-plus-correction form. -/
theorem anchoredHalpernIter_eq_nesterov (T : H → H) {φ : ℕ → ℝ} (hφ : ∀ k : ℕ, φ k + 1 ≠ 0)
    (x₀ : H) :
    anchoredHalpernIter T (fun k ↦ 1 / (1 + φ k)) x₀ x₀ 1 =
        (1 / (φ 0 + 1)) • x₀ + (φ 0 / (φ 0 + 1)) • T x₀ ∧
      ∀ k : ℕ, 1 ≤ k →
        anchoredHalpernIter T (fun k ↦ 1 / (1 + φ k)) x₀ x₀ (k + 1) =
          ((φ (k - 1) + 1) / (φ k + 1)) •
              anchoredHalpernIter T (fun k ↦ 1 / (1 + φ k)) x₀ x₀ k +
            (φ k / (φ k + 1)) •
              T (anchoredHalpernIter T (fun k ↦ 1 / (1 + φ k)) x₀ x₀ k) -
            (φ (k - 1) / (φ k + 1)) •
              T (anchoredHalpernIter T (fun k ↦ 1 / (1 + φ k)) x₀ x₀ (k - 1)) ∧
        ((φ (k - 1) + 1) / (φ k + 1)) •
            anchoredHalpernIter T (fun k ↦ 1 / (1 + φ k)) x₀ x₀ k +
          (φ k / (φ k + 1)) •
            T (anchoredHalpernIter T (fun k ↦ 1 / (1 + φ k)) x₀ x₀ k) -
          (φ (k - 1) / (φ k + 1)) •
            T (anchoredHalpernIter T (fun k ↦ 1 / (1 + φ k)) x₀ x₀ (k - 1)) =
          (1 - (φ k - φ (k - 1)) / (φ k + 1)) •
              anchoredHalpernIter T (fun k ↦ 1 / (1 + φ k)) x₀ x₀ k +
            ((φ k - φ (k - 1)) / (φ k + 1)) •
              T (anchoredHalpernIter T (fun k ↦ 1 / (1 + φ k)) x₀ x₀ k) +
            (φ (k - 1) / (φ k + 1)) •
              (T (anchoredHalpernIter T (fun k ↦ 1 / (1 + φ k)) x₀ x₀ k) -
                T (anchoredHalpernIter T (fun k ↦ 1 / (1 + φ k)) x₀ x₀ (k - 1))) := by
  let x := anchoredHalpernIter T (fun k ↦ 1 / (1 + φ k)) x₀ x₀
  have h1m : ∀ n : ℕ, 1 - 1 / (1 + φ n) = φ n / (φ n + 1) := fun n ↦ by
    have hn : φ n + 1 ≠ 0 := hφ n
    rw [add_comm (1 : ℝ) (φ n)]
    field_simp [hn]; ring
  refine ⟨?_, fun k hk ↦ ?_⟩
  · change x 1 = (1 / (φ 0 + 1)) • x₀ + (φ 0 / (φ 0 + 1)) • T x₀
    rw [show x 1 = (1 / (1 + φ 0)) • x₀ + (1 - 1 / (1 + φ 0)) • T x₀ from rfl, h1m 0,
      add_comm (1 : ℝ) (φ 0)]
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    simp only [Nat.add_sub_cancel]
    have hm1 : φ m + 1 ≠ 0 := hφ m
    have hm2 : φ (m + 1) + 1 ≠ 0 := hφ (m + 1)
    have hx_prev : x (m + 1) = (1 / (φ m + 1)) • x₀ + (φ m / (φ m + 1)) • T (x m) := by
      change (1 / (1 + φ m)) • x₀ + (1 - 1 / (1 + φ m)) • T (x m) = _
      rw [h1m m, add_comm (1 : ℝ) (φ m)]
    have hx_anchor :
        (1 / (φ (m + 1) + 1)) • x₀ =
          ((φ m + 1) / (φ (m + 1) + 1)) • x (m + 1) -
            (φ m / (φ (m + 1) + 1)) • T (x m) := by
      rw [hx_prev, smul_add, smul_smul, smul_smul]
      have hc1 : ((φ m + 1) / (φ (m + 1) + 1)) * (1 / (φ m + 1)) = 1 / (φ (m + 1) + 1) := by
        field_simp [hm1, hm2]
      have hc2 : ((φ m + 1) / (φ (m + 1) + 1)) * (φ m / (φ m + 1)) = φ m / (φ (m + 1) + 1) := by
        field_simp [hm1, hm2]
      rw [hc1, hc2]; abel
    have hx_succ : x (m + 2) =
        ((φ m + 1) / (φ (m + 1) + 1)) • x (m + 1) +
          (φ (m + 1) / (φ (m + 1) + 1)) • T (x (m + 1)) -
          (φ m / (φ (m + 1) + 1)) • T (x m) := by
      change (1 / (1 + φ (m + 1))) • x₀ + (1 - 1 / (1 + φ (m + 1))) • T (x (m + 1)) = _
      rw [h1m (m + 1), add_comm (1 : ℝ) (φ (m + 1)), hx_anchor]; abel
    exact ⟨hx_succ, nesterovStep_eq_km_add hm2 (x (m + 1)) (T (x (m + 1))) (T (x m))⟩

/-- **Nesterov three-term uniqueness converse**: any sequence `y : ℕ → H` matching `y 0 = x₀`,
the initial step `y 1`, and the Nesterov three-term recurrence for `k ≥ 1` (assuming
`∀ k, φ k + 1 ≠ 0`) coincides with `anchoredHalpernIter T (fun n ↦ 1 / (1 + φ n)) x₀ x₀`
everywhere. -/
theorem eq_anchoredHalpernIter_of_nesterov (T : H → H) {φ : ℕ → ℝ}
    (hφ : ∀ k : ℕ, φ k + 1 ≠ 0) (x₀ : H) {y : ℕ → H}
    (hy0 : y 0 = x₀)
    (hy1 : y 1 = (1 / (φ 0 + 1)) • x₀ + (φ 0 / (φ 0 + 1)) • T x₀)
    (hy_succ : ∀ k : ℕ, 1 ≤ k →
      y (k + 1) =
        ((φ (k - 1) + 1) / (φ k + 1)) • y k +
          (φ k / (φ k + 1)) • T (y k) -
          (φ (k - 1) / (φ k + 1)) • T (y (k - 1))) (k : ℕ) :
    y k = anchoredHalpernIter T (fun n ↦ 1 / (1 + φ n)) x₀ x₀ k := by
  let x := anchoredHalpernIter T (fun n ↦ 1 / (1 + φ n)) x₀ x₀
  obtain ⟨hx1, hx_step⟩ := anchoredHalpernIter_eq_nesterov T hφ x₀
  suffices hpair : ∀ n : ℕ, y n = x n ∧ y (n + 1) = x (n + 1) from (hpair k).1
  intro n
  induction n with
  | zero => exact ⟨hy0, hy1.trans hx1.symm⟩
  | succ m ihm =>
    refine ⟨ihm.2, ?_⟩
    have hm1 : 1 ≤ m + 1 := Nat.succ_le_succ (Nat.zero_le m)
    have hstep := (hx_step (m + 1) hm1).1
    change x (m + 1 + 1) = _ at hstep
    rw [hy_succ (m + 1) hm1, hstep]
    simp only [Nat.add_sub_cancel, ihm.1, ihm.2]
    rfl

end NesterovEquiv
end AnchoredHalpern

/-! ### 3. Park & Ryu (2022) Geometric Halpern Iteration & Tight Linear Rate -/

section GeometricHalpernSchedule

/-- Geometric Halpern denominator weight sequence
`geomHalpernPhi ρ k = ∑ i ∈ Finset.range k, ((ρ ^ 2)⁻¹) ^ (i + 1)`. -/
noncomputable def geomHalpernPhi (ρ : ℝ) (k : ℕ) : ℝ :=
  ∑ i ∈ Finset.range k, ((ρ ^ 2)⁻¹) ^ (i + 1)

/-- Defining formula for `geomHalpernPhi`. -/
theorem geomHalpernPhi_def (ρ : ℝ) (k : ℕ) :
    geomHalpernPhi ρ k = ∑ i ∈ Finset.range k, ((ρ ^ 2)⁻¹) ^ (i + 1) := rfl

@[simp, grind =]
theorem geomHalpernPhi_zero (ρ : ℝ) : geomHalpernPhi ρ 0 = 0 := by
  simp [geomHalpernPhi_def]

@[simp, grind =]
theorem geomHalpernPhi_succ (ρ : ℝ) (k : ℕ) :
    geomHalpernPhi ρ (k + 1) = geomHalpernPhi ρ k + ((ρ ^ 2)⁻¹) ^ (k + 1) := by
  simp [geomHalpernPhi_def, Finset.sum_range_succ]

/-- Nonnegativity of `geomHalpernPhi ρ k` for all `ρ : ℝ` and `k : ℕ`. -/
theorem geomHalpernPhi_nonneg (ρ : ℝ) (k : ℕ) : 0 ≤ geomHalpernPhi ρ k := by
  rw [geomHalpernPhi_def]
  exact Finset.sum_nonneg fun _ _ ↦ pow_nonneg (inv_nonneg.mpr (sq_nonneg ρ)) _

/-- Strict positivity of `geomHalpernPhi ρ k` when `0 < ρ` and `1 ≤ k`. -/
theorem geomHalpernPhi_pos {ρ : ℝ} (hρ : 0 < ρ) {k : ℕ} (hk : 1 ≤ k) :
    0 < geomHalpernPhi ρ k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [geomHalpernPhi_succ]
  have hterm : 0 < ((ρ ^ 2)⁻¹) ^ (m + 1) := pow_pos (inv_pos.mpr (sq_pos_of_pos hρ)) _
  linarith [geomHalpernPhi_nonneg ρ m]

/-- Scaling recurrence `ρ ^ 2 * geomHalpernPhi ρ (k + 1) = 1 + geomHalpernPhi ρ k` for `ρ ≠ 0`. -/
theorem sq_mul_geomHalpernPhi_succ {ρ : ℝ} (hρ : ρ ≠ 0) (k : ℕ) :
    ρ ^ 2 * geomHalpernPhi ρ (k + 1) = 1 + geomHalpernPhi ρ k := by
  rw [geomHalpernPhi_def, Finset.sum_range_succ', mul_add, Finset.mul_sum]
  have hshift :
      ∑ i ∈ Finset.range k, ρ ^ 2 * ((ρ ^ 2)⁻¹) ^ (i + 1 + 1) = geomHalpernPhi ρ k := by
    rw [geomHalpernPhi_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [pow_succ' ((ρ ^ 2)⁻¹) (i + 1), ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hρ), one_mul]
  rw [hshift, pow_one, mul_inv_cancel₀ (pow_ne_zero 2 hρ), add_comm]

/-- Specialization `geomHalpernPhi 1 k = k` at `ρ = 1`. -/
theorem geomHalpernPhi_one (k : ℕ) : geomHalpernPhi 1 k = k := by
  simp [geomHalpernPhi_def]

private lemma one_add_geomHalpernPhi_pred {ρ : ℝ} {k : ℕ} (hk : 1 ≤ k) :
    1 + geomHalpernPhi ρ (k - 1) = ∑ i ∈ Finset.range k, ((ρ ^ 2)⁻¹) ^ i := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [Nat.add_sub_cancel, geomHalpernPhi_def, Finset.sum_range_succ', pow_zero, add_comm]

/-- Geometric Halpern anchor stepsize `geomHalpernLambda ρ k = 1 / (1 + geomHalpernPhi ρ k)`. -/
noncomputable def geomHalpernLambda (ρ : ℝ) (k : ℕ) : ℝ :=
  1 / (1 + geomHalpernPhi ρ k)

/-- Defining formula for `geomHalpernLambda`. -/
theorem geomHalpernLambda_def (ρ : ℝ) (k : ℕ) :
    geomHalpernLambda ρ k = 1 / (1 + geomHalpernPhi ρ k) := rfl

@[simp, grind =]
theorem geomHalpernLambda_zero (ρ : ℝ) : geomHalpernLambda ρ 0 = 1 := by
  simp [geomHalpernLambda_def]

/-- Strict positivity of `geomHalpernLambda ρ k` for all `ρ : ℝ` and `k : ℕ`. -/
theorem geomHalpernLambda_pos (ρ : ℝ) (k : ℕ) : 0 < geomHalpernLambda ρ k := by
  rw [geomHalpernLambda_def]
  have hden : 0 < 1 + geomHalpernPhi ρ k := by linarith [geomHalpernPhi_nonneg ρ k]
  exact div_pos one_pos hden

/-- Unit upper bound `geomHalpernLambda ρ k ≤ 1` for all `ρ : ℝ` and `k : ℕ`. -/
theorem geomHalpernLambda_le_one (ρ : ℝ) (k : ℕ) : geomHalpernLambda ρ k ≤ 1 := by
  rw [geomHalpernLambda_def]
  have hden : 1 ≤ 1 + geomHalpernPhi ρ k := by linarith [geomHalpernPhi_nonneg ρ k]
  exact div_le_one_of_le₀ hden (by positivity)

/-- Closed-form ratio identity for `geomHalpernIter_residual_le` when `0 < ρ < 1` and `1 ≤ k`:
`(1 + ρ) / ∑ i ∈ Finset.range k, (ρ⁻¹) ^ i = (1 - ρ ^ 2) * ρ ^ (k - 1) / (1 - ρ ^ k)`. -/
theorem geomHalpernBound_eq_of_lt_one {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) {k : ℕ} (hk : 1 ≤ k) :
    (1 + ρ) / (∑ i ∈ Finset.range k, (ρ⁻¹) ^ i) =
      (1 - ρ ^ 2) * ρ ^ (k - 1) / (1 - ρ ^ k) := by
  have hsum_pos : 0 < ∑ i ∈ Finset.range k, (ρ⁻¹) ^ i := by
    have h0 : (0 : ℕ) ∈ Finset.range k := Finset.mem_range.mpr hk
    have hterm : 1 ≤ ∑ i ∈ Finset.range k, (ρ⁻¹) ^ i := by
      simpa using Finset.single_le_sum (fun i _ ↦ pow_nonneg (inv_nonneg.mpr hρ0.le) i) h0
    linarith
  have h1mρk_ne : 1 - ρ ^ k ≠ 0 := sub_ne_zero.mpr (pow_lt_one₀ hρ0.le hρ1 (by omega)).ne'
  have hgeom : (∑ i ∈ Finset.range k, (ρ⁻¹) ^ i) * (ρ⁻¹ - 1) = (ρ⁻¹) ^ k - 1 :=
    geom_sum_mul (ρ⁻¹) k
  have hprod : (∑ i ∈ Finset.range k, (ρ⁻¹) ^ i) * (1 - ρ) * ρ ^ (k - 1) = 1 - ρ ^ k := by
    have hmul := congrArg (fun t : ℝ ↦ t * ρ ^ k) hgeom
    have hpow : ρ ^ k = ρ * ρ ^ (k - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ']
    have hL : (ρ⁻¹ - 1) * ρ ^ k = (1 - ρ) * ρ ^ (k - 1) := by
      rw [hpow]; field_simp [hρ0.ne']
    have hR : ((ρ⁻¹) ^ k - 1) * ρ ^ k = 1 - ρ ^ k := by
      rw [sub_mul, one_mul, inv_pow, inv_mul_cancel₀ (pow_ne_zero k hρ0.ne')]
    rw [mul_assoc, hL, hR] at hmul
    simpa [mul_assoc] using hmul
  rw [div_eq_div_iff hsum_pos.ne' h1mρk_ne, ← hprod]
  ring

/-- Envelope upper bound `(1 + ρ) / ∑ i ∈ Finset.range k, (ρ⁻¹) ^ i ≤ (1 + ρ) * ρ ^ (k - 1)`
for `0 < ρ ≤ 1` and `1 ≤ k`. -/
theorem geomHalpernBound_le {ρ : ℝ} (hρ0 : 0 < ρ) {k : ℕ} (hk : 1 ≤ k) :
    (1 + ρ) / (∑ i ∈ Finset.range k, (ρ⁻¹) ^ i) ≤ (1 + ρ) * ρ ^ (k - 1) := by
  have hk_mem : k - 1 ∈ Finset.range k := Finset.mem_range.mpr (Nat.sub_lt hk one_pos)
  have hsingle : (ρ⁻¹) ^ (k - 1) ≤ ∑ i ∈ Finset.range k, (ρ⁻¹) ^ i :=
    Finset.single_le_sum (fun i _ ↦ pow_nonneg (inv_nonneg.mpr hρ0.le) i) hk_mem
  have hpos : 0 < (ρ⁻¹) ^ (k - 1) := pow_pos (inv_pos.mpr hρ0) _
  calc (1 + ρ) / (∑ i ∈ Finset.range k, (ρ⁻¹) ^ i)
      ≤ (1 + ρ) / (ρ⁻¹) ^ (k - 1) := div_le_div_of_nonneg_left (by positivity) hpos hsingle
    _ = (1 + ρ) * ρ ^ (k - 1) := by rw [inv_pow, div_inv_eq_mul]

/-- Specialization `(1 + 1) / ∑ i ∈ Finset.range k, (1⁻¹) ^ i = 2 / k` at `ρ = 1`. -/
theorem geomHalpernBound_one (k : ℕ) :
    (1 + (1 : ℝ)) / (∑ i ∈ Finset.range k, ((1 : ℝ)⁻¹) ^ i) = 2 / k := by
  simp only [inv_one, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  ring

end GeometricHalpernSchedule

section GeometricHalpernIter
variable {H : Type*} [AddCommMonoid H] [Module ℝ H]

/-- Park–Ryu geometric Halpern iteration generated by `T : H → H` with Lipschitz parameter
`ρ : ℝ` and initial anchor `x₀ : H`. -/
noncomputable def geomHalpernIter (T : H → H) (ρ : ℝ) (x₀ : H) (k : ℕ) : H :=
  anchoredHalpernIter T (geomHalpernLambda ρ) x₀ x₀ k

/-- Definitional formula for `geomHalpernIter`. -/
theorem geomHalpernIter_def (T : H → H) (ρ : ℝ) (x₀ : H) (k : ℕ) :
    geomHalpernIter T ρ x₀ k = anchoredHalpernIter T (geomHalpernLambda ρ) x₀ x₀ k := rfl

@[simp, grind =]
theorem geomHalpernIter_zero (T : H → H) (ρ : ℝ) (x₀ : H) :
    geomHalpernIter T ρ x₀ 0 = x₀ := rfl

/-- Recursive step of `geomHalpernIter` at index `k + 1`. -/
theorem geomHalpernIter_succ (T : H → H) (ρ : ℝ) (x₀ : H) (k : ℕ) :
    geomHalpernIter T ρ x₀ (k + 1) =
      geomHalpernLambda ρ k • x₀ +
        (1 - geomHalpernLambda ρ k) • T (geomHalpernIter T ρ x₀ k) := rfl

@[simp]
theorem geomHalpernIter_one (T : H → H) (ρ : ℝ) (x₀ : H) :
    geomHalpernIter T ρ x₀ 1 = x₀ := by
  rw [show (1 : ℕ) = 0 + 1 from rfl, geomHalpernIter_succ, geomHalpernLambda_zero, sub_self,
    one_smul, zero_smul, add_zero]

end GeometricHalpernIter

section GeometricHalpernConvergence
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Park–Ryu Lyapunov sequence for the geometric Halpern iteration:
`V_k = φ_{k - 1} ‖x_k - T x_k‖^2 + 2 ⟪x_k - T x_k, x_k - x₀⟫ - (1 - ρ^2) ‖x_k - x₀‖^2`. -/
noncomputable def geomHalpernLyapunov (T : H → H) (ρ : ℝ) (x₀ : H) (k : ℕ) : ℝ :=
  geomHalpernPhi ρ (k - 1) *
      ‖geomHalpernIter T ρ x₀ k - T (geomHalpernIter T ρ x₀ k)‖ ^ 2 +
    2 * ⟪geomHalpernIter T ρ x₀ k - T (geomHalpernIter T ρ x₀ k),
      geomHalpernIter T ρ x₀ k - x₀⟫_ℝ -
    (1 - ρ ^ 2) * ‖geomHalpernIter T ρ x₀ k - x₀‖ ^ 2

/-- Defining formula for `geomHalpernLyapunov`. -/
theorem geomHalpernLyapunov_def (T : H → H) (ρ : ℝ) (x₀ : H) (k : ℕ) :
    geomHalpernLyapunov T ρ x₀ k =
      geomHalpernPhi ρ (k - 1) *
          ‖geomHalpernIter T ρ x₀ k - T (geomHalpernIter T ρ x₀ k)‖ ^ 2 +
        2 * ⟪geomHalpernIter T ρ x₀ k - T (geomHalpernIter T ρ x₀ k),
          geomHalpernIter T ρ x₀ k - x₀⟫_ℝ -
        (1 - ρ ^ 2) * ‖geomHalpernIter T ρ x₀ k - x₀‖ ^ 2 := rfl

@[simp, grind =]
theorem geomHalpernLyapunov_zero (T : H → H) (ρ : ℝ) (x₀ : H) :
    geomHalpernLyapunov T ρ x₀ 0 = 0 := by simp [geomHalpernLyapunov_def]

@[simp, grind =]
theorem geomHalpernLyapunov_one (T : H → H) (ρ : ℝ) (x₀ : H) :
    geomHalpernLyapunov T ρ x₀ 1 = 0 := by simp [geomHalpernLyapunov_def]

/-- **Exact geometric Halpern Lyapunov identity** for every `k ≥ 1` and `0 < ρ`:
`V_{k + 1} + φ_k (ρ^2 ‖x_k - x_{k + 1}‖^2 - ‖T x_k - T x_{k + 1}‖^2) = (φ_k / (1 + φ_k)) V_k`. -/
theorem geomHalpernLyapunov_step_eq (T : H → H) {ρ : ℝ} (hρ : 0 < ρ) (x₀ : H)
    {k : ℕ} (hk : 1 ≤ k) :
    geomHalpernLyapunov T ρ x₀ (k + 1) +
        geomHalpernPhi ρ k *
          (ρ ^ 2 * ‖geomHalpernIter T ρ x₀ k - geomHalpernIter T ρ x₀ (k + 1)‖ ^ 2 -
            ‖T (geomHalpernIter T ρ x₀ k) - T (geomHalpernIter T ρ x₀ (k + 1))‖ ^ 2) =
      (geomHalpernPhi ρ k / (1 + geomHalpernPhi ρ k)) * geomHalpernLyapunov T ρ x₀ k := by
  set x := geomHalpernIter T ρ x₀
  set r : ℕ → H := fun j ↦ x j - T (x j)
  set e : ℕ → H := fun j ↦ x j - x₀
  set φk : ℝ := geomHalpernPhi ρ k
  set φp : ℝ := geomHalpernPhi ρ (k - 1)
  have hφk_pos : 0 < φk := geomHalpernPhi_pos hρ hk
  have hφk_ne : φk ≠ 0 := hφk_pos.ne'
  have h1pφk_pos : 0 < 1 + φk := by positivity
  have h1pφk_ne : 1 + φk ≠ 0 := h1pφk_pos.ne'
  have hsq_phi : ρ ^ 2 * φk = 1 + φp := by
    have hsub := sq_mul_geomHalpernPhi_succ hρ.ne' (k - 1)
    rwa [Nat.sub_add_cancel hk] at hsub
  have h1mlam : 1 - geomHalpernLambda ρ k = φk / (1 + φk) := by
    rw [geomHalpernLambda_def]; change 1 - 1 / (1 + φk) = φk / (1 + φk)
    field_simp [h1pφk_ne]; ring
  have hcoeff : 1 / (1 + φk) + φk / (1 + φk) = 1 := by field_simp [h1pφk_ne]
  have hx_succ_eq : x (k + 1) = (1 / (1 + φk)) • x₀ + (φk / (1 + φk)) • T (x k) := by
    rw [show x (k + 1) = geomHalpernLambda ρ k • x₀ + (1 - geomHalpernLambda ρ k) • T (x k)
      from rfl, h1mlam, geomHalpernLambda_def]
  have he_succ : e (k + 1) = (φk / (1 + φk)) • (e k - r k) := by
    calc e (k + 1)
        = (1 / (1 + φk)) • x₀ + (φk / (1 + φk)) • T (x k) -
            ((1 / (1 + φk)) • x₀ + (φk / (1 + φk)) • x₀) := by
          dsimp only [e]; rw [hx_succ_eq, ← add_smul, hcoeff, one_smul]
      _ = (φk / (1 + φk)) • (T (x k) - x₀) := by rw [smul_sub]; abel
      _ = (φk / (1 + φk)) • (e k - r k) := by dsimp only [e, r]; congr 1; abel
  have hTx_sub : T (x k) - x (k + 1) = φk⁻¹ • e (k + 1) := by
    have hprod : φk⁻¹ * (φk / (1 + φk)) = 1 / (1 + φk) := by field_simp [hφk_ne, h1pφk_ne]
    calc T (x k) - x (k + 1)
        = ((1 / (1 + φk)) • T (x k) + (φk / (1 + φk)) • T (x k)) -
            ((1 / (1 + φk)) • x₀ + (φk / (1 + φk)) • T (x k)) := by
          rw [hx_succ_eq, ← add_smul, hcoeff, one_smul]
      _ = (1 / (1 + φk)) • (T (x k) - x₀) := by rw [smul_sub]; abel
      _ = φk⁻¹ • e (k + 1) := by
          rw [he_succ, smul_smul, hprod]; dsimp only [e, r]; congr 1; abel
  have hx_diff : x k - x (k + 1) = r k + φk⁻¹ • e (k + 1) := by
    calc x k - x (k + 1) = (x k - T (x k)) + (T (x k) - x (k + 1)) := by abel
      _ = r k + φk⁻¹ • e (k + 1) := by rw [hTx_sub]
  have hT_diff : T (x k) - T (x (k + 1)) = r (k + 1) + φk⁻¹ • e (k + 1) := by
    calc T (x k) - T (x (k + 1)) = (x (k + 1) - T (x (k + 1))) + (T (x k) - x (k + 1)) := by abel
      _ = r (k + 1) + φk⁻¹ • e (k + 1) := by rw [hTx_sub]
  have hnx_sq : ‖x k - x (k + 1)‖ ^ 2 =
      ‖r k‖ ^ 2 + 2 * φk⁻¹ * ⟪r k, e (k + 1)⟫_ℝ + (φk⁻¹) ^ 2 * ‖e (k + 1)‖ ^ 2 := by
    rw [hx_diff, norm_add_sq_real (r k) _, real_inner_smul_right, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hφk_pos.le)]
    ring
  have hnT_sq : ‖T (x k) - T (x (k + 1))‖ ^ 2 =
      ‖r (k + 1)‖ ^ 2 + 2 * φk⁻¹ * ⟪r (k + 1), e (k + 1)⟫_ℝ + (φk⁻¹) ^ 2 * ‖e (k + 1)‖ ^ 2 := by
    rw [hT_diff, norm_add_sq_real (r (k + 1)) _, real_inner_smul_right, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hφk_pos.le)]
    ring
  have hin_rk : ⟪r k, e (k + 1)⟫_ℝ =
      (φk / (1 + φk)) * ⟪r k, e k⟫_ℝ - (φk / (1 + φk)) * ‖r k‖ ^ 2 := by
    rw [he_succ, real_inner_smul_right, inner_sub_right, real_inner_self_eq_norm_sq]; ring
  have hne_succ_sq : ‖e (k + 1)‖ ^ 2 =
      (φk / (1 + φk)) ^ 2 * (‖e k‖ ^ 2 - 2 * ⟪r k, e k⟫_ℝ + ‖r k‖ ^ 2) := by
    rw [he_succ, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow,
      norm_sub_sq_real (e k) (r k), real_inner_comm (e k) (r k)]
  have hV_succ : geomHalpernLyapunov T ρ x₀ (k + 1) =
      φk * ‖r (k + 1)‖ ^ 2 + 2 * ⟪r (k + 1), e (k + 1)⟫_ℝ - (1 - ρ ^ 2) * ‖e (k + 1)‖ ^ 2 := by
    rw [geomHalpernLyapunov_def, Nat.add_sub_cancel]
  have hV_k : geomHalpernLyapunov T ρ x₀ k =
      φp * ‖r k‖ ^ 2 + 2 * ⟪r k, e k⟫_ℝ - (1 - ρ ^ 2) * ‖e k‖ ^ 2 :=
    geomHalpernLyapunov_def T ρ x₀ k
  rw [hV_succ, hV_k, hnx_sq, hnT_sq, hin_rk, hne_succ_sq, show φp = ρ ^ 2 * φk - 1 by linarith]
  field_simp [hφk_ne, h1pφk_ne]
  ring

/-- Nonpositivity of `geomHalpernLyapunov T ρ x₀ k` for `0 < ρ`, `ρ`-Lipschitz `T`, and `k ≥ 1`. -/
theorem geomHalpernLyapunov_nonpos {T : H → H} {ρ : ℝ} (hρ : 0 < ρ)
    (hT : LipschitzWith (Real.toNNReal ρ) T) (x₀ : H) {k : ℕ} (hk : 1 ≤ k) :
    geomHalpernLyapunov T ρ x₀ k ≤ 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  induction m with
  | zero => simp
  | succ n ihn =>
    have hn1 : 1 ≤ n + 1 := by omega
    have ih := ihn hn1
    have hstep := geomHalpernLyapunov_step_eq T hρ x₀ hn1
    have hLip : ‖T (geomHalpernIter T ρ x₀ (n + 1)) - T (geomHalpernIter T ρ x₀ (n + 2))‖ ≤
        ρ * ‖geomHalpernIter T ρ x₀ (n + 1) - geomHalpernIter T ρ x₀ (n + 2)‖ :=
      (lipschitzWith_toNNReal_iff hρ.le).mp hT _ _
    have hLip_sq :
        0 ≤ ρ ^ 2 * ‖geomHalpernIter T ρ x₀ (n + 1) - geomHalpernIter T ρ x₀ (n + 2)‖ ^ 2 -
          ‖T (geomHalpernIter T ρ x₀ (n + 1)) - T (geomHalpernIter T ρ x₀ (n + 2))‖ ^ 2 := by
      have hsq := pow_le_pow_left₀ (norm_nonneg _) hLip 2
      linarith [show (ρ * ‖geomHalpernIter T ρ x₀ (n + 1) -
          geomHalpernIter T ρ x₀ (n + 2)‖) ^ 2 =
        ρ ^ 2 * ‖geomHalpernIter T ρ x₀ (n + 1) - geomHalpernIter T ρ x₀ (n + 2)‖ ^ 2 by ring]
    have hφ_nn : 0 ≤ geomHalpernPhi ρ (n + 1) := geomHalpernPhi_nonneg ρ (n + 1)
    have hcoeff_nn : 0 ≤ geomHalpernPhi ρ (n + 1) / (1 + geomHalpernPhi ρ (n + 1)) :=
      div_nonneg hφ_nn (by linarith)
    have hmul_nonpos := mul_nonpos_of_nonneg_of_nonpos hcoeff_nn ih
    have hdiss_nn := mul_nonneg hφ_nn hLip_sq
    change geomHalpernLyapunov T ρ x₀ (n + 1 + 1) ≤ 0
    linarith

private lemma geomHalpern_sos_coeff_eq {ρ : ℝ} (hρ : ρ ≠ 0) {k : ℕ} (hk : 1 ≤ k) :
    (1 + ρ) ^ 2 * (∑ i ∈ Finset.range k, ((ρ ^ 2)⁻¹) ^ i) =
      2 * ρ * (1 + ρ) * (∑ i ∈ Finset.range k, (ρ⁻¹) ^ i) +
        (1 - ρ ^ 2) * (∑ i ∈ Finset.range k, (ρ⁻¹) ^ i) ^ 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  induction m with
  | zero => simp; ring
  | succ n ihn =>
    have ih := ihn (by omega)
    set S : ℝ := ∑ i ∈ Finset.range (n + 1), (ρ⁻¹) ^ i
    set P : ℝ := ∑ i ∈ Finset.range (n + 1), ((ρ ^ 2)⁻¹) ^ i
    have hS_succ : ∑ i ∈ Finset.range (n + 1 + 1), (ρ⁻¹) ^ i = 1 + ρ⁻¹ * S := by
      rw [Finset.sum_range_succ', pow_zero, Finset.mul_sum]
      have hsum : ∑ i ∈ Finset.range (n + 1), ρ⁻¹ * (ρ⁻¹) ^ i =
          ∑ i ∈ Finset.range (n + 1), (ρ⁻¹) ^ (i + 1) :=
        Finset.sum_congr rfl fun i _ ↦ (pow_succ' (ρ⁻¹) i).symm
      rw [hsum, add_comm]
    have hP_succ : ∑ i ∈ Finset.range (n + 1 + 1), ((ρ ^ 2)⁻¹) ^ i = 1 + (ρ ^ 2)⁻¹ * P := by
      rw [Finset.sum_range_succ', pow_zero, Finset.mul_sum]
      have hsum : ∑ i ∈ Finset.range (n + 1), (ρ ^ 2)⁻¹ * ((ρ ^ 2)⁻¹) ^ i =
          ∑ i ∈ Finset.range (n + 1), ((ρ ^ 2)⁻¹) ^ (i + 1) :=
        Finset.sum_congr rfl fun i _ ↦ (pow_succ' ((ρ ^ 2)⁻¹) i).symm
      rw [hsum, add_comm]
    rw [hS_succ, hP_succ]
    calc (1 + ρ) ^ 2 * (1 + (ρ ^ 2)⁻¹ * P)
        = (1 + ρ) ^ 2 + (ρ ^ 2)⁻¹ * ((1 + ρ) ^ 2 * P) := by ring
      _ = (1 + ρ) ^ 2 + (ρ ^ 2)⁻¹ * (2 * ρ * (1 + ρ) * S + (1 - ρ ^ 2) * S ^ 2) := by rw [ih]
      _ = 2 * ρ * (1 + ρ) * (1 + ρ⁻¹ * S) + (1 - ρ ^ 2) * (1 + ρ⁻¹ * S) ^ 2 := by
          field_simp [hρ]; ring

/-- **Park–Ryu tight fixed-point residual rate**: for `0 < ρ ≤ 1`, a `ρ`-Lipschitz operator
`T : H → H`, a fixed point `xStar ∈ Function.fixedPoints T`, and every `k ≥ 1`,
`‖geomHalpernIter T ρ x₀ k - T (geomHalpernIter T ρ x₀ k)‖ ≤
  ((1 + ρ) / ∑ i ∈ Finset.range k, (ρ⁻¹) ^ i) * ‖x₀ - xStar‖`. -/
theorem geomHalpernIter_residual_le {T : H → H} {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hT : LipschitzWith (Real.toNNReal ρ) T) (x₀ : H) {xStar : H}
    (hxStar : xStar ∈ Function.fixedPoints T) {k : ℕ} (hk : 1 ≤ k) :
    ‖geomHalpernIter T ρ x₀ k - T (geomHalpernIter T ρ x₀ k)‖ ≤
      ((1 + ρ) / (∑ i ∈ Finset.range k, (ρ⁻¹) ^ i)) * ‖x₀ - xStar‖ := by
  set x := geomHalpernIter T ρ x₀
  set r : H := x k - T (x k)
  set e : H := x k - x₀
  set u : H := x₀ - xStar
  set S : ℝ := ∑ i ∈ Finset.range k, (ρ⁻¹) ^ i
  set P : ℝ := ∑ i ∈ Finset.range k, ((ρ ^ 2)⁻¹) ^ i
  have hS_pos : 0 < S := by
    have h0 : (0 : ℕ) ∈ Finset.range k := Finset.mem_range.mpr hk
    have h1 : 1 ≤ S := by
      simpa [S] using Finset.single_le_sum (fun i _ ↦ pow_nonneg (inv_nonneg.mpr hρ0.le) i) h0
    linarith
  set bnd : ℝ := (1 + ρ) / S
  set a : ℝ := bnd / ρ
  set cu : ℝ := bnd ^ 2 + a * (1 - ρ ^ 2)
  have hbnd_pos : 0 < bnd := div_pos (by linarith) hS_pos
  have ha_pos : 0 < a := div_pos hbnd_pos hρ0
  have h1mρ2_nn : 0 ≤ 1 - ρ ^ 2 := by nlinarith
  have hcu_pos : 0 < cu := by positivity
  have hP_eq : 1 + geomHalpernPhi ρ (k - 1) = P := one_add_geomHalpernPhi_pred hk
  have hcoeff : (1 + ρ) ^ 2 * P = 2 * ρ * (1 + ρ) * S + (1 - ρ ^ 2) * S ^ 2 :=
    geomHalpern_sos_coeff_eq hρ0.ne' hk
  have hFk_nn : 0 ≤ ρ ^ 2 * ‖e + u‖ ^ 2 - ‖e + u - r‖ ^ 2 := by
    have heu : e + u = x k - xStar := by dsimp only [e, u]; abel
    have heur : e + u - r = T (x k) - T xStar := by
      dsimp only [e, u, r]; rw [Function.mem_fixedPoints_iff.mp hxStar]; abel
    have hlip := (lipschitzWith_toNNReal_iff hρ0.le).mp hT (x k) xStar
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hlip 2
    rw [heur, heu]
    linarith [show (ρ * ‖x k - xStar‖) ^ 2 = ρ ^ 2 * ‖x k - xStar‖ ^ 2 by ring]
  have hVk_np : geomHalpernLyapunov T ρ x₀ k ≤ 0 := geomHalpernLyapunov_nonpos hρ0 hT x₀ hk
  set w : H := u + (a * (1 - ρ ^ 2) / cu) • e - (a / cu) • r
  have hFk_exp : ρ ^ 2 * ‖e + u‖ ^ 2 - ‖e + u - r‖ ^ 2 =
      -(1 - ρ ^ 2) * (‖e‖ ^ 2 + 2 * ⟪e, u⟫_ℝ + ‖u‖ ^ 2) +
        2 * ⟪e, r⟫_ℝ + 2 * ⟪u, r⟫_ℝ - ‖r‖ ^ 2 := by
    rw [norm_sub_sq_real (e + u) r, norm_add_sq_real e u, inner_add_left]; ring
  have hw_exp : ‖w‖ ^ 2 =
      ‖u‖ ^ 2 + 2 * (a * (1 - ρ ^ 2) / cu) * ⟪e, u⟫_ℝ - 2 * (a / cu) * ⟪u, r⟫_ℝ +
        (a * (1 - ρ ^ 2) / cu) ^ 2 * ‖e‖ ^ 2 -
        2 * (a * (1 - ρ ^ 2) / cu) * (a / cu) * ⟪e, r⟫_ℝ + (a / cu) ^ 2 * ‖r‖ ^ 2 := by
    dsimp only [w]
    rw [norm_sub_sq_real (u + (a * (1 - ρ ^ 2) / cu) • e) ((a / cu) • r),
      norm_add_sq_real u ((a * (1 - ρ ^ 2) / cu) • e)]
    simp only [inner_add_left, real_inner_smul_left, real_inner_smul_right, norm_smul,
      Real.norm_eq_abs, mul_pow, sq_abs]
    rw [real_inner_comm u e]; ring
  have hVk_exp : geomHalpernLyapunov T ρ x₀ k =
      (P - 1) * ‖r‖ ^ 2 + 2 * ⟪e, r⟫_ℝ - (1 - ρ ^ 2) * ‖e‖ ^ 2 := by
    rw [geomHalpernLyapunov_def, show geomHalpernPhi ρ (k - 1) = P - 1 by linarith [hP_eq],
      real_inner_comm r e]
  have h1pρ_ne : 1 + ρ ≠ 0 := by positivity
  have hP_sub : P = (2 * ρ * (1 + ρ) * S + (1 - ρ ^ 2) * S ^ 2) / (1 + ρ) ^ 2 := by
    rw [eq_div_iff (pow_ne_zero 2 h1pρ_ne), mul_comm]; exact hcoeff
  have hsos : bnd ^ 2 * ‖u‖ ^ 2 - ‖r‖ ^ 2 =
      a * (ρ ^ 2 * ‖e + u‖ ^ 2 - ‖e + u - r‖ ^ 2) -
        (a * bnd ^ 2 / cu) * geomHalpernLyapunov T ρ x₀ k + cu * ‖w‖ ^ 2 := by
    rw [hFk_exp, hVk_exp, hw_exp, hP_sub]
    dsimp only [cu, a, bnd]
    field_simp [hρ0.ne', hS_pos.ne', h1pρ_ne, hcu_pos.ne']
    ring
  have h1 : 0 ≤ a * (ρ ^ 2 * ‖e + u‖ ^ 2 - ‖e + u - r‖ ^ 2) := mul_nonneg ha_pos.le hFk_nn
  have h2 : 0 ≤ -(a * bnd ^ 2 / cu) * geomHalpernLyapunov T ρ x₀ k :=
    mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (by positivity)) hVk_np
  have h3 : 0 ≤ cu * ‖w‖ ^ 2 := mul_nonneg hcu_pos.le (sq_nonneg _)
  have hsq : ‖r‖ ^ 2 ≤ (bnd * ‖u‖) ^ 2 := by
    nlinarith [show (bnd * ‖u‖) ^ 2 = bnd ^ 2 * ‖u‖ ^ 2 by ring]
  have habs := sq_le_sq.mp hsq
  rwa [abs_of_nonneg (norm_nonneg r),
    abs_of_nonneg (mul_nonneg hbnd_pos.le (norm_nonneg u))] at habs

/-- **Linear iterate convergence bound** for `geomHalpernIter` on `ρ`-contractions (`0 < ρ < 1`):
`‖geomHalpernIter T ρ x₀ k - xStar‖ ≤ ((1 + ρ) * ρ ^ (k - 1) / (1 - ρ)) * ‖x₀ - xStar‖`
for all `k ≥ 1`. -/
theorem geomHalpernIter_dist_le {T : H → H} {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hT : LipschitzWith (Real.toNNReal ρ) T) (x₀ : H) {xStar : H}
    (hxStar : xStar ∈ Function.fixedPoints T) {k : ℕ} (hk : 1 ≤ k) :
    ‖geomHalpernIter T ρ x₀ k - xStar‖ ≤
      ((1 + ρ) * ρ ^ (k - 1) / (1 - ρ)) * ‖x₀ - xStar‖ := by
  set x := geomHalpernIter T ρ x₀
  have h1mρ : 0 < 1 - ρ := sub_pos.mpr hρ1
  have hlip : ‖T (x k) - T xStar‖ ≤ ρ * ‖x k - xStar‖ :=
    (lipschitzWith_toNNReal_iff hρ0.le).mp hT (x k) xStar
  rw [Function.mem_fixedPoints_iff.mp hxStar] at hlip
  have htri : ‖x k - xStar‖ ≤ ‖x k - T (x k)‖ + ‖T (x k) - xStar‖ := by
    simpa [sub_add_sub_cancel] using norm_add_le (x k - T (x k)) (T (x k) - xStar)
  have hres : ‖x k - T (x k)‖ ≤ (1 + ρ) * ρ ^ (k - 1) * ‖x₀ - xStar‖ :=
    (geomHalpernIter_residual_le hρ0 hρ1.le hT x₀ hxStar hk).trans
      (mul_le_mul_of_nonneg_right (geomHalpernBound_le hρ0 hk) (norm_nonneg _))
  have hmul : (1 - ρ) * ‖x k - xStar‖ ≤ (1 + ρ) * ρ ^ (k - 1) * ‖x₀ - xStar‖ := by linarith
  rw [← le_div_iff₀' h1mρ] at hmul
  linarith [show ((1 + ρ) * ρ ^ (k - 1) * ‖x₀ - xStar‖) / (1 - ρ) =
    ((1 + ρ) * ρ ^ (k - 1) / (1 - ρ)) * ‖x₀ - xStar‖ by ring]

/-- **Norm convergence of geometric Halpern iterates** for any `ρ`-contraction (`0 < ρ < 1`)
with fixed point `xStar`. -/
theorem tendsto_geomHalpernIter {T : H → H} {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hT : LipschitzWith (Real.toNNReal ρ) T) (x₀ : H) {xStar : H}
    (hxStar : xStar ∈ Function.fixedPoints T) :
    Tendsto (geomHalpernIter T ρ x₀) atTop (𝓝 xStar) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hpow : Tendsto (fun k : ℕ ↦ ρ ^ (k - 1)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0.le hρ1).comp (tendsto_sub_atTop_nat 1)
  have hbound : Tendsto (fun k : ℕ ↦ ((1 + ρ) * ‖x₀ - xStar‖ / (1 - ρ)) * ρ ^ (k - 1))
      atTop (𝓝 0) := by
    simpa using hpow.const_mul ((1 + ρ) * ‖x₀ - xStar‖ / (1 - ρ))
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hbound
  filter_upwards [eventually_ge_atTop 1] with k hk
  have hdist := geomHalpernIter_dist_le hρ0 hρ1 hT x₀ hxStar hk
  linarith [show ((1 + ρ) * ρ ^ (k - 1) / (1 - ρ)) * ‖x₀ - xStar‖ =
    ((1 + ρ) * ‖x₀ - xStar‖ / (1 - ρ)) * ρ ^ (k - 1) by ring]

end GeometricHalpernConvergence

/-! ### 4. Tightness, Separation, and Non-Vacuity Witnesses -/

section Witnesses

section NormedWitnesses
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Exact evaluation and residual equality at `k = 1` for `T x = (-ρ) • x` (`0 < ρ`), showing
exact attainment of `geomHalpernIter_residual_le` at `k = 1`. -/
theorem geomHalpernIter_neg_smul_one {ρ : ℝ} (hρ : 0 < ρ) (x₀ : H) :
    geomHalpernIter (fun x ↦ (-ρ) • x) ρ x₀ 1 = x₀ ∧
      ‖geomHalpernIter (fun x ↦ (-ρ) • x) ρ x₀ 1 -
          (-ρ) • geomHalpernIter (fun x ↦ (-ρ) • x) ρ x₀ 1‖ =
        ((1 + ρ) / (∑ i ∈ Finset.range 1, (ρ⁻¹) ^ i)) * ‖x₀ - 0‖ := by
  refine ⟨geomHalpernIter_one _ ρ x₀, ?_⟩
  rw [geomHalpernIter_one, Finset.range_one, Finset.sum_singleton, pow_zero, div_one, sub_zero]
  have hvec : x₀ - (-ρ) • x₀ = (1 + ρ) • x₀ := by
    rw [neg_smul, sub_neg_eq_add, add_smul, one_smul]
  rw [hvec, norm_smul, Real.norm_of_nonneg (by positivity)]

/-- Exact evaluation and residual equality at `k = 3` for `T x = (-ρ) • x` (`0 < ρ`), showing
exact attainment of `geomHalpernIter_residual_le` at `k = 3`. -/
theorem geomHalpernIter_neg_smul_three {ρ : ℝ} (hρ : 0 < ρ) (x₀ : H) :
    geomHalpernIter (fun x ↦ (-ρ) • x) ρ x₀ 3 = (ρ ^ 2 / (ρ ^ 2 + ρ + 1)) • x₀ ∧
      ‖geomHalpernIter (fun x ↦ (-ρ) • x) ρ x₀ 3 -
          (-ρ) • geomHalpernIter (fun x ↦ (-ρ) • x) ρ x₀ 3‖ =
        ((1 + ρ) / (∑ i ∈ Finset.range 3, (ρ⁻¹) ^ i)) * ‖x₀ - 0‖ := by
  let T : H → H := fun x ↦ (-ρ) • x
  have hlam1 : geomHalpernLambda ρ 1 = ρ ^ 2 / (ρ ^ 2 + 1) := by
    rw [geomHalpernLambda_def, geomHalpernPhi_succ, geomHalpernPhi_zero, zero_add, pow_one]
    field_simp [hρ.ne']
  have hx2 : geomHalpernIter T ρ x₀ 2 = ((ρ ^ 2 - ρ) / (ρ ^ 2 + 1)) • x₀ := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, geomHalpernIter_succ, geomHalpernIter_one, hlam1]
    dsimp only [T]
    rw [smul_smul, ← add_smul]
    congr 1
    have hden : ρ ^ 2 + 1 ≠ 0 := by positivity
    field_simp [hden]; ring
  have hφ2 : geomHalpernPhi ρ 2 = (ρ ^ 2 + 1) / ρ ^ 4 := by
    rw [geomHalpernPhi_succ, geomHalpernPhi_succ, geomHalpernPhi_zero, zero_add]
    simp only [inv_pow]
    field_simp [hρ.ne']; ring
  have hlam2 : geomHalpernLambda ρ 2 = ρ ^ 4 / (ρ ^ 4 + ρ ^ 2 + 1) := by
    rw [geomHalpernLambda_def, hφ2]; field_simp [hρ.ne']; ring
  have hx3 : geomHalpernIter T ρ x₀ 3 = (ρ ^ 2 / (ρ ^ 2 + ρ + 1)) • x₀ := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, geomHalpernIter_succ, hx2, hlam2]
    dsimp only [T]
    rw [smul_smul, smul_smul, ← add_smul]
    congr 1
    have hden1 : ρ ^ 4 + ρ ^ 2 + 1 ≠ 0 := by positivity
    have hden2 : ρ ^ 2 + 1 ≠ 0 := by positivity
    have hden3 : ρ ^ 2 + ρ + 1 ≠ 0 := by positivity
    field_simp [hden1, hden2, hden3]; ring
  refine ⟨hx3, ?_⟩
  rw [hx3, sub_zero]
  have hvec : (ρ ^ 2 / (ρ ^ 2 + ρ + 1)) • x₀ - (-ρ) • (ρ ^ 2 / (ρ ^ 2 + ρ + 1)) • x₀ =
      ((1 + ρ) * ρ ^ 2 / (ρ ^ 2 + ρ + 1)) • x₀ := by
    rw [neg_smul, sub_neg_eq_add, smul_smul, ← add_smul]; congr 1; ring
  have hsum3 : (1 + ρ) / (∑ i ∈ Finset.range 3, (ρ⁻¹) ^ i) =
      (1 + ρ) * ρ ^ 2 / (ρ ^ 2 + ρ + 1) := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    have hden : ρ ^ 2 + ρ + 1 ≠ 0 := by positivity
    field_simp [hρ.ne', hden]
  rw [hvec, hsum3, norm_smul, Real.norm_of_nonneg (by positivity)]

/-- **Nontrivial exact tightness witness at `k = 3`**: on any `[Nontrivial H]` normed space and
any `0 < ρ`, `T x = (-ρ) • x` is `ρ`-Lipschitz with fixed point `0`, `0 < ‖x₀ - 0‖`, and exact
equality holds in `geomHalpernIter_residual_le` at `k = 3`. -/
theorem exists_geomHalpernIter_neg_smul_three_sharp [Nontrivial H] {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ (T : H → H) (x₀ xStar : H),
      LipschitzWith (Real.toNNReal ρ) T ∧
      xStar ∈ Function.fixedPoints T ∧
      0 < ‖x₀ - xStar‖ ∧
      ‖geomHalpernIter T ρ x₀ 3 - T (geomHalpernIter T ρ x₀ 3)‖ =
        ((1 + ρ) / (∑ i ∈ Finset.range 3, (ρ⁻¹) ^ i)) * ‖x₀ - xStar‖ := by
  obtain ⟨x₀, hx₀⟩ := exists_ne (0 : H)
  let T : H → H := fun x ↦ (-ρ) • x
  have hLip : LipschitzWith (Real.toNNReal ρ) T :=
    (lipschitzWith_toNNReal_iff hρ.le).mpr fun x y ↦ by
      dsimp only [T]
      rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hρ]
  refine ⟨T, x₀, 0, hLip, by simp [T, Function.IsFixedPt], ?_,
    (geomHalpernIter_neg_smul_three hρ x₀).2⟩
  simpa using norm_pos_iff.mpr hx₀

/-- **Nontrivial sharpness witness at `ρ = 1`, `k = 1`**: on any `[Nontrivial H]` normed space,
the nonexpansive map `T x = -x` has `0 ∈ Function.fixedPoints T`, `0 < ‖x₀ - 0‖`, and satisfies
`‖x₁ - T x₁‖ = 2 * ‖x₀ - 0‖ > (2 / (1 + 1)) * ‖x₀ - 0‖`, separating the `1`-based `2 / k` rate
from `2 / (k + 1)` at `k = 1`. -/
theorem exists_geomHalpernIter_neg_id_one_sharp [Nontrivial H] :
    ∃ (T : H → H) (x₀ xStar : H),
      LipschitzWith (Real.toNNReal 1) T ∧
      xStar ∈ Function.fixedPoints T ∧
      0 < ‖x₀ - xStar‖ ∧
      ‖geomHalpernIter T 1 x₀ 1 - T (geomHalpernIter T 1 x₀ 1)‖ = 2 * ‖x₀ - xStar‖ ∧
      (2 / ((1 : ℝ) + 1)) * ‖x₀ - xStar‖ <
        ‖geomHalpernIter T 1 x₀ 1 - T (geomHalpernIter T 1 x₀ 1)‖ := by
  obtain ⟨x₀, hx₀⟩ := exists_ne (0 : H)
  let T : H → H := fun x ↦ -x
  have hx₀_pos : 0 < ‖x₀ - 0‖ := by simpa using norm_pos_iff.mpr hx₀
  have hres : ‖geomHalpernIter T 1 x₀ 1 - T (geomHalpernIter T 1 x₀ 1)‖ = 2 * ‖x₀ - 0‖ := by
    rw [geomHalpernIter_one, sub_zero]
    dsimp only [T]
    rw [sub_neg_eq_add, ← two_smul ℝ x₀, norm_smul, Real.norm_ofNat]
  refine ⟨T, x₀, 0, ?_, by simp [T, Function.IsFixedPt], hx₀_pos, hres, ?_⟩
  · simpa using (lipschitzWith_one_neg_id : LipschitzWith 1 (fun x : H ↦ -x))
  · rw [hres]; linarith

end NormedWitnesses

section InnerProductWitnesses
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **Nontrivial Tikhonov contraction and geometric Halpern convergence witness**: on any
`[Nontrivial H]` real inner product space, `G = id` is a nonzero `1`-cocoercive operator, its
Tikhonov map `S x = x - (1 / 4) • (G x + 1 • x)` is `ContractingWith (Real.toNNReal (3 / 4))`,
and `geomHalpernIter S (3 / 4) x₀` converges to `0 ∈ Function.fixedPoints S` for a nonzero `x₀`. -/
theorem exists_isCocoercive_tikhonov_contracting_witness [Nontrivial H] :
    ∃ (G : H → H) (x₀ : H),
      G ≠ 0 ∧
      IsCocoercive 1 G ∧
      ContractingWith (Real.toNNReal (1 - 1 * (1 / 4)))
        (fun x ↦ x - (1 / 4 : ℝ) • (G x + (1 : ℝ) • x)) ∧
      (0 : H) ∈ Function.fixedPoints (fun x ↦ x - (1 / 4 : ℝ) • (G x + (1 : ℝ) • x)) ∧
      0 < ‖x₀‖ ∧
      Tendsto (geomHalpernIter (fun x ↦ x - (1 / 4 : ℝ) • (G x + (1 : ℝ) • x)) (3 / 4) x₀)
        atTop (𝓝 0) := by
  obtain ⟨x₀, hx₀⟩ := exists_ne (0 : H)
  have hG : IsCocoercive (1 : ℝ) (id : H → H) := fun x y ↦ by
    rw [one_mul, id_eq, id_eq, real_inner_self_eq_norm_sq]
  have hC : ContractingWith (Real.toNNReal (1 - 1 * (1 / 4)))
      (fun x : H ↦ x - (1 / 4 : ℝ) • (id x + (1 : ℝ) • x)) :=
    hG.contractingWith_tikhonov one_pos one_pos (by norm_num) (by norm_num)
  have hLip : LipschitzWith (Real.toNNReal (3 / 4))
      (fun x : H ↦ x - (1 / 4 : ℝ) • (id x + (1 : ℝ) • x)) := by
    convert hC.toLipschitzWith using 2
    norm_num
  refine ⟨id, x₀, fun h0 ↦ hx₀ (congrFun h0 x₀), hG, hC, ?_, norm_pos_iff.mpr hx₀, ?_⟩
  · simp [Function.IsFixedPt]
  · exact tendsto_geomHalpernIter (by norm_num) (by norm_num) hLip x₀
      (by simp [Function.IsFixedPt])

end InnerProductWitnesses

end Witnesses

end Optimization
