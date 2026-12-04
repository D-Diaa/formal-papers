module

public import PaperLib.Optimization.Control.DiscreteLyapunov.Basic
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Basic.Real.Sign
public import Mathlib.LinearAlgebra.Matrix.DotProduct

import PaperLib.Optimization.Control.DiscreteLyapunov.Stein
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Discrete-Time Quasi-Sliding Mode Reaching, Band Invariance, and Ultimate Boundedness

This module develops discrete-time quasi-sliding mode (QSM) reaching laws, positive band
invariance, uncertain estimated-surface QSM bounds, and reduced-order ultimate boundedness for
sampled-data control systems:

1. **Quasi-sliding mode band predicate and general step-decrease reaching**:
   the predicate `SlidingMode.IsQuasiSlidingBand` capturing monotone non-crossing approach outside
   `[-ξ, ξ]` and positive invariance inside `[-ξ, ξ]`, quadratic Lyapunov decrease
   `IsQuasiSlidingBand.sq_lt_sq`, band invariance `IsQuasiSlidingBand.abs_le_of_le`, and
   finite-time band entry `SlidingMode.exists_abs_le_of_step_decrease` (and
   `SlidingMode.isQuasiSlidingBand_and_exists_abs_le_of_step_decrease`).
2. **Gao–Wang–Homaifa (GWH) reaching law and state-feedback DSMC**:
   the reaching update `SlidingMode.gwhReachingNext` and single-input state-feedback controller
   `SlidingMode.stateFeedbackDSMC`, closed-loop reaching law identities
   (`SlidingMode.dotProduct_stateFeedbackDSMC_step`,
   `SlidingMode.dotProduct_stateFeedbackDSMC_disturbance_step`,
   `SlidingMode.dotProduct_stateFeedbackDSMC_matched_step`), and QSM band reaching and invariance
   `SlidingMode.gwhReaching_isQuasiSlidingBand`.
3. **Uncertain estimated-surface QSM reaching and invariance**:
   `SlidingMode.uncertainQSM_reaching_and_invariance`, establishing quadratic Lyapunov decrease,
   `IsQuasiSlidingBand ξ s_tilde`, and finite-time entry with ultimate band bounds `|s_tilde k| ≤ ξ`
   and `|s k| ≤ ξ + γ_s` under interval-bounded delayed parameter and disturbance uncertainties.
4. **Reduced-order ideal sliding matrix and uniform ultimate boundedness**:
   the equivalent-control closed-loop matrix `SlidingMode.idealSlidingMatrix`, exact matched ideal
   sliding step and trajectory identities (`SlidingMode.idealSlidingMatrix_step_eq`,
   `SlidingMode.equivalentControl_eq_of_idealSliding`, `SlidingMode.idealSlidingMatrix_iter_eq`),
   uniform ultimate boundedness `SlidingMode.ultimately_bounded_of_isSchurStable_idealSliding`
   via Stein/Schur Euclidean norm contraction, and concrete `Fin 2` positive and sharpness
   witnesses.

## Main declarations

- `SlidingMode.IsQuasiSlidingBand`, `SlidingMode.isQuasiSlidingBand_def`,
  `SlidingMode.isQuasiSlidingBand_iff`, `SlidingMode.IsQuasiSlidingBand.sq_lt_sq`,
  `SlidingMode.IsQuasiSlidingBand.abs_le_of_le`, `SlidingMode.exists_abs_le_of_step_decrease`,
  `SlidingMode.isQuasiSlidingBand_of_step_decrease`,
  `SlidingMode.isQuasiSlidingBand_and_exists_abs_le_of_step_decrease`.
- `SlidingMode.gwhReachingNext`, `SlidingMode.gwhReachingNext_def`,
  `SlidingMode.gwhReachingNext_zero`, `SlidingMode.stateFeedbackDSMC`,
  `SlidingMode.stateFeedbackDSMC_def`, `SlidingMode.stateFeedbackDSMC_apply`,
  `SlidingMode.dotProduct_stateFeedbackDSMC_step`,
  `SlidingMode.dotProduct_stateFeedbackDSMC_disturbance_step`,
  `SlidingMode.dotProduct_stateFeedbackDSMC_matched_step`,
  `SlidingMode.gwhReaching_isQuasiSlidingBand`.
- `SlidingMode.uncertainQSM_reaching_and_invariance`.
- `SlidingMode.idealSlidingMatrix`, `SlidingMode.idealSlidingMatrix_def`,
  `SlidingMode.idealSlidingMatrix_apply`, `SlidingMode.idealSlidingMatrix_mulVec`,
  `SlidingMode.dotProduct_idealSlidingMatrix_mulVec`, `SlidingMode.idealSlidingMatrix_step_eq`,
  `SlidingMode.equivalentControl_eq_of_idealSliding`, `SlidingMode.idealSlidingMatrix_iter_eq`,
  `SlidingMode.ultimately_bounded_of_isSchurStable_idealSliding`.
- `SlidingMode.finTwo_qsm_positive_witness`, `SlidingMode.finTwo_qsm_band_sharpness_witness`,
  `SlidingMode.finTwo_idealSliding_unstable_witness`,
  `SlidingMode.uncertainQSM_gain_sharpness_witness`.
-/

@[expose] public section

open Filter
open scoped Topology Matrix

namespace SlidingMode

/-! ### Quasi-sliding mode band and finite-time reaching -/

section QuasiSlidingBand

/-- A sequence `s : ℕ → ℝ` satisfies the discrete-time **quasi-sliding mode (QSM) band**
property with half-width `ξ` if outside `[-ξ, ξ]` it moves strictly toward `0` without crossing
`0` (`0 < s (k + 1) < s k` when `s k > ξ`, and `s k < s (k + 1) < 0` when `s k < -ξ`), and
once inside `[-ξ, ξ]` it remains in `[-ξ, ξ]` (`|s k| ≤ ξ → |s (k + 1)| ≤ ξ`). -/
def IsQuasiSlidingBand (ξ : ℝ) (s : ℕ → ℝ) : Prop :=
  (∀ k : ℕ, s k > ξ → 0 < s (k + 1) ∧ s (k + 1) < s k) ∧
  (∀ k : ℕ, s k < -ξ → 0 > s (k + 1) ∧ s (k + 1) > s k) ∧
  (∀ k : ℕ, |s k| ≤ ξ → |s (k + 1)| ≤ ξ)

/-- Definitional unfolding of `SlidingMode.IsQuasiSlidingBand`. -/
theorem isQuasiSlidingBand_def (ξ : ℝ) (s : ℕ → ℝ) :
    IsQuasiSlidingBand ξ s =
      ((∀ k : ℕ, s k > ξ → 0 < s (k + 1) ∧ s (k + 1) < s k) ∧
        (∀ k : ℕ, s k < -ξ → 0 > s (k + 1) ∧ s (k + 1) > s k) ∧
        (∀ k : ℕ, |s k| ≤ ξ → |s (k + 1)| ≤ ξ)) := rfl

/-- Characterization of `SlidingMode.IsQuasiSlidingBand`. -/
@[simp, grind =]
theorem isQuasiSlidingBand_iff {ξ : ℝ} {s : ℕ → ℝ} :
    IsQuasiSlidingBand ξ s ↔
      (∀ k : ℕ, s k > ξ → 0 < s (k + 1) ∧ s (k + 1) < s k) ∧
      (∀ k : ℕ, s k < -ξ → 0 > s (k + 1) ∧ s (k + 1) > s k) ∧
      (∀ k : ℕ, |s k| ≤ ξ → |s (k + 1)| ≤ ξ) := Iff.rfl

/-- Outside the QSM band (`|s k| > ξ`), the quadratic Lyapunov function `s ^ 2` decreases
strictly in one step: `(s (k + 1)) ^ 2 < (s k) ^ 2`. -/
theorem IsQuasiSlidingBand.sq_lt_sq {ξ : ℝ} {s : ℕ → ℝ}
    (h : IsQuasiSlidingBand ξ s) {k : ℕ} (hk : |s k| > ξ) :
    (s (k + 1)) ^ 2 < (s k) ^ 2 := by
  rcases h with ⟨hpos, hneg, -⟩
  rcases lt_abs.mp hk with hgt | hlt
  · obtain ⟨h0, hlt'⟩ := hpos k hgt
    nlinarith
  · obtain ⟨h0, hgt'⟩ := hneg k (by linarith)
    nlinarith

/-- Positive invariance of the QSM band `[-ξ, ξ]`: if `|s k₀| ≤ ξ`, then `|s k| ≤ ξ` for all
`k ≥ k₀`. -/
theorem IsQuasiSlidingBand.abs_le_of_le {ξ : ℝ} {s : ℕ → ℝ}
    (h : IsQuasiSlidingBand ξ s) {k₀ : ℕ} (hk₀ : |s k₀| ≤ ξ)
    {k : ℕ} (hk : k₀ ≤ k) :
    |s k| ≤ ξ := by
  rcases h with ⟨-, -, hband⟩
  induction k, hk using Nat.le_induction with
  | base => exact hk₀
  | succ m _ ih => exact hband m ih

private lemma exists_abs_le_of_pos_step_decrease {ξ δ : ℝ} {s : ℕ → ℝ}
    (hξ : 0 ≤ ξ) (hδ : 0 < δ) (hs0 : s 0 > ξ)
    (hpos : ∀ k, s k > ξ → -ξ ≤ s (k + 1) ∧ s (k + 1) ≤ s k - δ) :
    ∃ kStar : ℕ, |s kStar| ≤ ξ := by
  by_contra hno
  push Not at hno
  have hchain : ∀ k : ℕ, s k > ξ ∧ s k ≤ s 0 - (k : ℝ) * δ := by
    intro k
    induction k with
    | zero => exact ⟨hs0, by simp⟩
    | succ k ih =>
      obtain ⟨hlow, hstep⟩ := hpos k ih.1
      have hgt : s (k + 1) > ξ := by
        by_contra hle
        exact absurd (abs_le.mpr ⟨hlow, not_lt.mp hle⟩) (hno (k + 1)).not_ge
      refine ⟨hgt, ?_⟩
      push_cast
      linarith
  obtain ⟨N, hN⟩ := exists_nat_gt (s 0 / δ)
  have hNδ : s 0 < (N : ℝ) * δ := (div_lt_iff₀ hδ).mp hN
  have hSN := hchain N
  linarith

/-- **Finite-time band entry and invariance from uniform step decrease**: if `0 ≤ ξ`, `0 < δ`,
outside `[-ξ, ξ]` each step moves toward the band by at least `δ` without overshooting the
opposite band boundary (`-ξ` or `ξ`), and `[-ξ, ξ]` is positively invariant, then the
trajectory enters `[-ξ, ξ]` in finite time and remains there for all subsequent steps. -/
theorem exists_abs_le_of_step_decrease {ξ δ : ℝ} {s : ℕ → ℝ}
    (hξ : 0 ≤ ξ) (hδ : 0 < δ)
    (hpos : ∀ k, s k > ξ → -ξ ≤ s (k + 1) ∧ s (k + 1) ≤ s k - δ)
    (hneg : ∀ k, s k < -ξ → s k + δ ≤ s (k + 1) ∧ s (k + 1) ≤ ξ)
    (hband : ∀ k, |s k| ≤ ξ → |s (k + 1)| ≤ ξ) :
    ∃ kStar : ℕ, ∀ k ≥ kStar, |s k| ≤ ξ := by
  have hex : ∃ kStar : ℕ, |s kStar| ≤ ξ := by
    by_cases h0 : |s 0| ≤ ξ
    · exact ⟨0, h0⟩
    · rcases lt_abs.mp (not_le.mp h0) with hs0 | hs0
      · exact exists_abs_le_of_pos_step_decrease hξ hδ hs0 hpos
      · have hneg' : ∀ k, -s k > ξ → -ξ ≤ -s (k + 1) ∧ -s (k + 1) ≤ -s k - δ := by
          intro k hk
          obtain ⟨h1, h2⟩ := hneg k (by linarith)
          exact ⟨by linarith, by linarith⟩
        simpa using exists_abs_le_of_pos_step_decrease (s := fun k ↦ -s k) hξ hδ hs0 hneg'
  obtain ⟨kStar, hkStar⟩ := hex
  refine ⟨kStar, fun k hk ↦ ?_⟩
  induction k, hk using Nat.le_induction with
  | base => exact hkStar
  | succ m _ ih => exact hband m ih

/-- When the outside-band step decrease also avoids crossing `0`, `IsQuasiSlidingBand ξ s`
holds. -/
theorem isQuasiSlidingBand_of_step_decrease {ξ δ : ℝ} {s : ℕ → ℝ}
    (hδ : 0 < δ)
    (hpos : ∀ k, s k > ξ → 0 < s (k + 1) ∧ s (k + 1) ≤ s k - δ)
    (hneg : ∀ k, s k < -ξ → s k + δ ≤ s (k + 1) ∧ s (k + 1) < 0)
    (hband : ∀ k, |s k| ≤ ξ → |s (k + 1)| ≤ ξ) :
    IsQuasiSlidingBand ξ s := by
  refine ⟨fun k hk ↦ ?_, fun k hk ↦ ?_, hband⟩
  · obtain ⟨h0, hle⟩ := hpos k hk
    exact ⟨h0, by linarith⟩
  · obtain ⟨hle, h0⟩ := hneg k hk
    exact ⟨h0, by linarith⟩

/-- Combined QSM band reaching and finite-time entry under no-zero-crossing uniform step
decrease outside `[-ξ, ξ]`. -/
theorem isQuasiSlidingBand_and_exists_abs_le_of_step_decrease {ξ δ : ℝ} {s : ℕ → ℝ}
    (hξ : 0 ≤ ξ) (hδ : 0 < δ)
    (hpos : ∀ k, s k > ξ → 0 < s (k + 1) ∧ s (k + 1) ≤ s k - δ)
    (hneg : ∀ k, s k < -ξ → s k + δ ≤ s (k + 1) ∧ s (k + 1) < 0)
    (hband : ∀ k, |s k| ≤ ξ → |s (k + 1)| ≤ ξ) :
    IsQuasiSlidingBand ξ s ∧ ∃ kStar : ℕ, ∀ k ≥ kStar, |s k| ≤ ξ :=
  ⟨isQuasiSlidingBand_of_step_decrease hδ hpos hneg hband,
    exists_abs_le_of_step_decrease hξ hδ
      (fun k hk ↦ ⟨by linarith [(hpos k hk).1], (hpos k hk).2⟩)
      (fun k hk ↦ ⟨(hneg k hk).1, by linarith [(hneg k hk).2]⟩)
      hband⟩

end QuasiSlidingBand

/-! ### Gao–Wang–Homaifa reaching law and state-feedback DSMC -/

section GWHReaching

private lemma abs_sub_midpoint_le {a b m w x : ℝ}
    (ha : a ≤ x) (hb : x ≤ b) (hm : m = (a + b) / 2) (hw : w = (b - a) / 2) :
    |x - m| ≤ w := by
  rw [abs_le, hm, hw]
  constructor <;> linarith

/-- One-step update of the **Gao–Wang–Homaifa (GWH) discrete-time reaching law** with
exponential reaching rate `q`, sampling period `τ`, switching gain `ε`, disturbance midpoint
`d_m`, disturbance half-width `d_s`, current sliding variable `s`, and disturbance `d_tilde`:
`s_{k+1} = (1 - q τ) s_k - (ε τ + d_s) sign(s_k) + (d_tilde - d_m)`. -/
noncomputable def gwhReachingNext (q τ ε d_m d_s s d_tilde : ℝ) : ℝ :=
  (1 - q * τ) * s - (ε * τ + d_s) * Real.sign s + (d_tilde - d_m)

/-- Definitional unfolding of `SlidingMode.gwhReachingNext`. -/
theorem gwhReachingNext_def (q τ ε d_m d_s s d_tilde : ℝ) :
    gwhReachingNext q τ ε d_m d_s s d_tilde =
      (1 - q * τ) * s - (ε * τ + d_s) * Real.sign s + (d_tilde - d_m) := rfl

/-- Evaluation of `SlidingMode.gwhReachingNext` on the sliding surface `s = 0`. -/
@[simp, grind =]
theorem gwhReachingNext_zero (q τ ε d_m d_s d_tilde : ℝ) :
    gwhReachingNext q τ ε d_m d_s 0 d_tilde = d_tilde - d_m := by
  rw [gwhReachingNext_def]; simp

/-- Single-input **state-feedback discrete sliding mode control (DSMC) law** implementing the
Gao–Wang–Homaifa reaching law for the linear discrete-time plant
`z_{k+1} = Φ z_k + Γ u_k + d_k` with sliding surface `s(z) = M ⬝ᵥ z`. -/
noncomputable def stateFeedbackDSMC {n : Type*} [Fintype n]
    (Φ : Matrix n n ℝ) (Γ : Matrix n (Fin 1) ℝ) (M : n → ℝ)
    (q τ ε d_m d_s : ℝ) (z : n → ℝ) : Fin 1 → ℝ :=
  fun _ ↦
    ((1 - q * τ) * (M ⬝ᵥ z) - M ⬝ᵥ (Φ *ᵥ z) -
      (ε * τ + d_s) * Real.sign (M ⬝ᵥ z) - d_m) /
      (M ⬝ᵥ (Γ *ᵥ fun _ ↦ 1))

/-- Definitional unfolding of `SlidingMode.stateFeedbackDSMC`. -/
theorem stateFeedbackDSMC_def {n : Type*} [Fintype n]
    (Φ : Matrix n n ℝ) (Γ : Matrix n (Fin 1) ℝ) (M : n → ℝ)
    (q τ ε d_m d_s : ℝ) (z : n → ℝ) :
    stateFeedbackDSMC Φ Γ M q τ ε d_m d_s z =
      fun _ ↦
        ((1 - q * τ) * (M ⬝ᵥ z) - M ⬝ᵥ (Φ *ᵥ z) -
          (ε * τ + d_s) * Real.sign (M ⬝ᵥ z) - d_m) /
          (M ⬝ᵥ (Γ *ᵥ fun _ ↦ 1)) := rfl

/-- Entrywise evaluation of `SlidingMode.stateFeedbackDSMC`. -/
@[simp, grind =]
theorem stateFeedbackDSMC_apply {n : Type*} [Fintype n]
    (Φ : Matrix n n ℝ) (Γ : Matrix n (Fin 1) ℝ) (M : n → ℝ)
    (q τ ε d_m d_s : ℝ) (z : n → ℝ) (i : Fin 1) :
    stateFeedbackDSMC Φ Γ M q τ ε d_m d_s z i =
      ((1 - q * τ) * (M ⬝ᵥ z) - M ⬝ᵥ (Φ *ᵥ z) -
        (ε * τ + d_s) * Real.sign (M ⬝ᵥ z) - d_m) /
        (M ⬝ᵥ (Γ *ᵥ fun _ ↦ 1)) := rfl

private lemma mulVec_finOne_eq_smul {n : Type*}
    (Γ : Matrix n (Fin 1) ℝ) (u : Fin 1 → ℝ) :
    Γ *ᵥ u = u 0 • (Γ *ᵥ fun _ ↦ 1) := by
  have hu : u = u 0 • (fun _ : Fin 1 ↦ 1) := by
    ext i; rw [Fin.eq_zero i]; simp
  conv_lhs => rw [hu, Matrix.mulVec_smul]

/-- **Closed-loop GWH reaching law identity**: whenever `M ⬝ᵥ (Γ *ᵥ fun _ ↦ 1) ≠ 0`, applying
`stateFeedbackDSMC` to `z_{k+1} = Φ z_k + Γ u_k + d_vec` reduces the sliding variable
`s(z) = M ⬝ᵥ z` to `gwhReachingNext q τ ε d_m d_s (M ⬝ᵥ z) (M ⬝ᵥ d_vec)`. -/
theorem dotProduct_stateFeedbackDSMC_step {n : Type*} [Fintype n]
    {Φ : Matrix n n ℝ} {Γ : Matrix n (Fin 1) ℝ} {M : n → ℝ}
    (hmΓ : M ⬝ᵥ (Γ *ᵥ fun _ ↦ 1) ≠ 0)
    (q τ ε d_m d_s : ℝ) (z d_vec : n → ℝ) :
    M ⬝ᵥ (Φ *ᵥ z + Γ *ᵥ stateFeedbackDSMC Φ Γ M q τ ε d_m d_s z + d_vec) =
      gwhReachingNext q τ ε d_m d_s (M ⬝ᵥ z) (M ⬝ᵥ d_vec) := by
  rw [dotProduct_add, dotProduct_add, mulVec_finOne_eq_smul, stateFeedbackDSMC_apply,
    dotProduct_smul, smul_eq_mul, div_mul_cancel₀ _ hmΓ, gwhReachingNext_def]
  ring

/-- Closed-loop GWH reaching law identity with structured disturbance input `D *ᵥ d`. -/
theorem dotProduct_stateFeedbackDSMC_disturbance_step {n p : Type*} [Fintype n] [Fintype p]
    {Φ : Matrix n n ℝ} {Γ : Matrix n (Fin 1) ℝ} {M : n → ℝ}
    (hmΓ : M ⬝ᵥ (Γ *ᵥ fun _ ↦ 1) ≠ 0)
    (q τ ε d_m d_s : ℝ) (z : n → ℝ) (D : Matrix n p ℝ) (d : p → ℝ) :
    M ⬝ᵥ (Φ *ᵥ z + Γ *ᵥ stateFeedbackDSMC Φ Γ M q τ ε d_m d_s z + D *ᵥ d) =
      gwhReachingNext q τ ε d_m d_s (M ⬝ᵥ z) (M ⬝ᵥ (D *ᵥ d)) :=
  dotProduct_stateFeedbackDSMC_step hmΓ q τ ε d_m d_s z (D *ᵥ d)

/-- Closed-loop GWH reaching law identity under matched input disturbance `Γ *ᵥ d_in`. -/
theorem dotProduct_stateFeedbackDSMC_matched_step {n : Type*} [Fintype n]
    {Φ : Matrix n n ℝ} {Γ : Matrix n (Fin 1) ℝ} {M : n → ℝ}
    (hmΓ : M ⬝ᵥ (Γ *ᵥ fun _ ↦ 1) ≠ 0)
    (q τ ε d_m d_s : ℝ) (z : n → ℝ) (d_in : Fin 1 → ℝ) :
    M ⬝ᵥ (Φ *ᵥ z + Γ *ᵥ (stateFeedbackDSMC Φ Γ M q τ ε d_m d_s z + d_in)) =
      gwhReachingNext q τ ε d_m d_s (M ⬝ᵥ z) (M ⬝ᵥ (Γ *ᵥ d_in)) := by
  rw [Matrix.mulVec_add, ← add_assoc]
  exact dotProduct_stateFeedbackDSMC_step hmΓ q τ ε d_m d_s z (Γ *ᵥ d_in)

/-- **Gao–Wang–Homaifa QSM reaching and band invariance theorem**: under `0 < q * τ < 1`,
`0 < ε`, `0 < τ`, interval disturbance bounds `d_l ≤ d_tilde k ≤ d_u` with midpoint `d_m` and
half-width `d_s`, and QSM band half-width `(2 * d_s + ε * τ) / (1 - q * τ) ≤ ξ`, every
trajectory of `s (k + 1) = gwhReachingNext q τ ε d_m d_s (s k) (d_tilde k)` satisfies
`IsQuasiSlidingBand ξ s` and enters `[-ξ, ξ]` in finite time. -/
theorem gwhReaching_isQuasiSlidingBand
    {q τ ε d_l d_u d_m d_s ξ : ℝ} {s d_tilde : ℕ → ℝ}
    (hqτ_pos : 0 < q * τ) (hqτ_lt : q * τ < 1)
    (hε : 0 < ε) (hτ : 0 < τ)
    (hd_bounds : ∀ k : ℕ, d_l ≤ d_tilde k ∧ d_tilde k ≤ d_u)
    (hd_m : d_m = (d_l + d_u) / 2) (hd_s : d_s = (d_u - d_l) / 2)
    (hξ : (2 * d_s + ε * τ) / (1 - q * τ) ≤ ξ)
    (hs : ∀ k : ℕ, s (k + 1) = gwhReachingNext q τ ε d_m d_s (s k) (d_tilde k)) :
    IsQuasiSlidingBand ξ s ∧ ∃ kStar : ℕ, ∀ k ≥ kStar, |s k| ≤ ξ := by
  have h1mqτ : 0 < 1 - q * τ := sub_pos.mpr hqτ_lt
  have hd_diff : ∀ k : ℕ, -d_s ≤ d_tilde k - d_m ∧ d_tilde k - d_m ≤ d_s := fun k ↦
    abs_le.mp (abs_sub_midpoint_le (hd_bounds k).1 (hd_bounds k).2 hd_m hd_s)
  have hd_s_nonneg : 0 ≤ d_s := by obtain ⟨hl, hu⟩ := hd_bounds 0; linarith
  have hετ : 0 < ε * τ := mul_pos hε hτ
  have hband_ineq : 2 * d_s + ε * τ ≤ (1 - q * τ) * ξ := by
    rw [mul_comm (1 - q * τ) ξ]
    exact (div_le_iff₀ h1mqτ).mp hξ
  have hξ_pos : 0 < ξ := lt_of_lt_of_le (div_pos (by linarith) h1mqτ) hξ
  refine isQuasiSlidingBand_and_exists_abs_le_of_step_decrease hξ_pos.le hετ ?_ ?_ ?_
  · intro k hk
    have hsk_pos : 0 < s k := hξ_pos.trans hk
    rw [hs k, gwhReachingNext_def, Real.sign_of_pos hsk_pos]
    obtain ⟨hd_lo, hd_hi⟩ := hd_diff k
    have hmul_gt : (1 - q * τ) * ξ < (1 - q * τ) * s k := mul_lt_mul_of_pos_left hk h1mqτ
    have hqτs : 0 < q * τ * s k := mul_pos hqτ_pos hsk_pos
    exact ⟨by linarith, by linarith⟩
  · intro k hk
    have hsk_neg : s k < 0 := by linarith
    rw [hs k, gwhReachingNext_def, Real.sign_of_neg hsk_neg]
    obtain ⟨hd_lo, hd_hi⟩ := hd_diff k
    have hmul_lt : (1 - q * τ) * s k < (1 - q * τ) * (-ξ) := mul_lt_mul_of_pos_left hk h1mqτ
    have hqτs : q * τ * s k < 0 := mul_neg_of_pos_of_neg hqτ_pos hsk_neg
    exact ⟨by linarith, by linarith⟩
  · intro k hk
    obtain ⟨hk_lo, hk_hi⟩ := abs_le.mp hk
    obtain ⟨hd_lo, hd_hi⟩ := hd_diff k
    rw [hs k, gwhReachingNext_def]
    have hqτξ : 0 < q * τ * ξ := mul_pos hqτ_pos hξ_pos
    rcases lt_trichotomy (s k) 0 with hneg | hzero | hpos
    · rw [Real.sign_of_neg hneg]
      have h1 : (1 - q * τ) * (-ξ) ≤ (1 - q * τ) * s k :=
        mul_le_mul_of_nonneg_left hk_lo h1mqτ.le
      have h2 : (1 - q * τ) * s k < 0 := mul_neg_of_pos_of_neg h1mqτ hneg
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    · rw [hzero, Real.sign_zero]
      simp only [mul_zero, sub_zero, zero_add]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    · rw [Real.sign_of_pos hpos]
      have h1 : (1 - q * τ) * s k ≤ (1 - q * τ) * ξ :=
        mul_le_mul_of_nonneg_left hk_hi h1mqτ.le
      have h2 : 0 < (1 - q * τ) * s k := mul_pos h1mqτ hpos
      exact abs_le.mpr ⟨by linarith, by linarith⟩

end GWHReaching

/-! ### Uncertain estimated-surface QSM reaching and invariance -/

section UncertainQSM

private lemma abs_delayed_sub_midpoint_le {a b m w x₀ : ℝ} {x x_prev : ℕ → ℝ}
    (h0 : x_prev 0 = x₀) (hsucc : ∀ k, x_prev (k + 1) = x k)
    (hx₀ : a ≤ x₀ ∧ x₀ ≤ b) (hx : ∀ k, a ≤ x k ∧ x k ≤ b)
    (hm : m = (a + b) / 2) (hw : w = (b - a) / 2) (k : ℕ) :
    |x_prev k - m| ≤ w := by
  cases k with
  | zero => rw [h0]; exact abs_sub_midpoint_le hx₀.1 hx₀.2 hm hw
  | succ k => rw [hsucc k]; exact abs_sub_midpoint_le (hx k).1 (hx k).2 hm hw

/-- **Uncertain estimated-surface QSM reaching and invariance theorem**: when the actual sliding
variable `s` and estimated sliding variable `s_tilde` satisfy `s k - s_tilde k = γ_prev k - γ_m`
with delayed interval-bounded uncertainties `θ_prev k ∈ [θ_l, θ_u]`, `γ_prev k ∈ [γ_l, γ_u]`,
`γ k ∈ [γ_l, γ_u]`, `d_tilde k ∈ [d_l, d_u]`, switching gain `p_s ≥ θ_s + γ_s + d_s + σ_s`
with `σ_s > r_m > 0`, and band half-width `ξ ≥ p_s + r_m + θ_s + γ_s + d_s`:
1. `(s_tilde (k + 1)) ^ 2 < (s_tilde k) ^ 2` whenever `|s_tilde k| > ξ`;
2. `IsQuasiSlidingBand ξ s_tilde` holds;
3. there exists `kStar : ℕ` such that `|s_tilde k| ≤ ξ` and `|s k| ≤ ξ + γ_s` for all
   `k ≥ kStar`. -/
theorem uncertainQSM_reaching_and_invariance
    {s s_tilde θ γ θ_prev γ_prev d_tilde : ℕ → ℝ}
    {θ₀ γ₀ θ_l θ_u γ_l γ_u d_l d_u θ_m γ_m d_m θ_s γ_s d_s p_s σ_s r_m ξ : ℝ}
    (hs_rel : ∀ k, s k - s_tilde k = γ_prev k - γ_m)
    (hγ_prev0 : γ_prev 0 = γ₀) (hγ_prev_succ : ∀ k, γ_prev (k + 1) = γ k)
    (hθ_prev0 : θ_prev 0 = θ₀) (hθ_prev_succ : ∀ k, θ_prev (k + 1) = θ k)
    (hθ_bounds : ∀ k, θ_l ≤ θ k ∧ θ k ≤ θ_u) (hθ₀_bounds : θ_l ≤ θ₀ ∧ θ₀ ≤ θ_u)
    (hγ_bounds : ∀ k, γ_l ≤ γ k ∧ γ k ≤ γ_u) (hγ₀_bounds : γ_l ≤ γ₀ ∧ γ₀ ≤ γ_u)
    (hd_bounds : ∀ k, d_l ≤ d_tilde k ∧ d_tilde k ≤ d_u)
    (hθ_m : θ_m = (θ_l + θ_u) / 2) (hγ_m : γ_m = (γ_l + γ_u) / 2)
    (hd_m : d_m = (d_l + d_u) / 2)
    (hθ_s : θ_s = (θ_u - θ_l) / 2) (hγ_s : γ_s = (γ_u - γ_l) / 2)
    (hd_s : d_s = (d_u - d_l) / 2)
    (hs_tilde : ∀ k, s_tilde (k + 1) - s_tilde k =
      (θ_prev k - θ_m) + (γ_m - γ k) + (d_tilde k - d_m) -
        p_s * Real.sign (s_tilde k) - r_m)
    (hp_s : p_s ≥ θ_s + γ_s + d_s + σ_s)
    (hσ_s : σ_s > r_m) (hr_m : r_m > 0)
    (hξ : p_s + r_m + θ_s + γ_s + d_s ≤ ξ) :
    (∀ k, |s_tilde k| > ξ → (s_tilde (k + 1)) ^ 2 < (s_tilde k) ^ 2) ∧
    IsQuasiSlidingBand ξ s_tilde ∧
    ∃ kStar : ℕ, ∀ k ≥ kStar, |s_tilde k| ≤ ξ ∧ |s k| ≤ ξ + γ_s := by
  have hθ_prev_abs : ∀ k, |θ_prev k - θ_m| ≤ θ_s :=
    abs_delayed_sub_midpoint_le hθ_prev0 hθ_prev_succ hθ₀_bounds hθ_bounds hθ_m hθ_s
  have hγ_prev_abs : ∀ k, |γ_prev k - γ_m| ≤ γ_s :=
    abs_delayed_sub_midpoint_le hγ_prev0 hγ_prev_succ hγ₀_bounds hγ_bounds hγ_m hγ_s
  have hΔ : ∀ k, -(θ_s + γ_s + d_s) ≤
      (θ_prev k - θ_m) + (γ_m - γ k) + (d_tilde k - d_m) ∧
      (θ_prev k - θ_m) + (γ_m - γ k) + (d_tilde k - d_m) ≤ θ_s + γ_s + d_s := by
    intro k
    obtain ⟨hθ1, hθ2⟩ := abs_le.mp (hθ_prev_abs k)
    obtain ⟨hγ1, hγ2⟩ := abs_le.mp
      (abs_sub_midpoint_le (hγ_bounds k).1 (hγ_bounds k).2 hγ_m hγ_s)
    obtain ⟨hd1, hd2⟩ := abs_le.mp
      (abs_sub_midpoint_le (hd_bounds k).1 (hd_bounds k).2 hd_m hd_s)
    exact ⟨by linarith, by linarith⟩
  have hθ_s_nonneg : 0 ≤ θ_s := by linarith [hθ₀_bounds.1, hθ₀_bounds.2]
  have hγ_s_nonneg : 0 ≤ γ_s := by linarith [hγ₀_bounds.1, hγ₀_bounds.2]
  have hd_s_nonneg : 0 ≤ d_s := by linarith [(hd_bounds 0).1, (hd_bounds 0).2]
  have hξ_pos : 0 < ξ := by linarith
  have hδ_pos : 0 < σ_s - r_m := sub_pos.mpr hσ_s
  obtain ⟨hqsm, ⟨kStar, hkStar⟩⟩ :=
    isQuasiSlidingBand_and_exists_abs_le_of_step_decrease hξ_pos.le hδ_pos
      (s := s_tilde)
      (fun k hk ↦ by
        have hpos : 0 < s_tilde k := hξ_pos.trans hk
        have hstep := hs_tilde k
        rw [Real.sign_of_pos hpos] at hstep
        obtain ⟨hΔ_lo, hΔ_hi⟩ := hΔ k
        exact ⟨by linarith, by linarith⟩)
      (fun k hk ↦ by
        have hneg : s_tilde k < 0 := by linarith
        have hstep := hs_tilde k
        rw [Real.sign_of_neg hneg] at hstep
        obtain ⟨hΔ_lo, hΔ_hi⟩ := hΔ k
        exact ⟨by linarith, by linarith⟩)
      (fun k hk ↦ by
        obtain ⟨hk_lo, hk_hi⟩ := abs_le.mp hk
        obtain ⟨hΔ_lo, hΔ_hi⟩ := hΔ k
        have hstep := hs_tilde k
        rcases lt_trichotomy (s_tilde k) 0 with hneg | hzero | hpos
        · rw [Real.sign_of_neg hneg] at hstep
          exact abs_le.mpr ⟨by linarith, by linarith⟩
        · rw [hzero, Real.sign_zero] at hstep
          exact abs_le.mpr ⟨by linarith, by linarith⟩
        · rw [Real.sign_of_pos hpos] at hstep
          exact abs_le.mpr ⟨by linarith, by linarith⟩)
  refine ⟨fun k hk ↦ hqsm.sq_lt_sq hk, hqsm, ⟨kStar, fun k hk ↦ ?_⟩⟩
  have hk_tilde := hkStar k hk
  refine ⟨hk_tilde, ?_⟩
  have hsk_eq : s k = s_tilde k + (γ_prev k - γ_m) := by linarith [hs_rel k]
  rw [hsk_eq]
  exact (abs_add_le _ _).trans (add_le_add hk_tilde (hγ_prev_abs k))

end UncertainQSM

/-! ### Reduced-order ideal sliding matrix and uniform ultimate boundedness -/

section UltimateBoundedness

private lemma norm_toLp_two_mulVec_le {n p : Type*} [Fintype n] [Fintype p]
    (A : Matrix n p ℝ) (x : p → ℝ) :
    ‖WithLp.toLp 2 (A *ᵥ x)‖ ≤
      √(∑ i : n, ∑ j : p, (A i j) ^ 2) * ‖WithLp.toLp 2 x‖ := by
  rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
  simp only [Real.norm_eq_abs, sq_abs]
  have hF : 0 ≤ ∑ i : n, ∑ j : p, (A i j) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [← Real.sqrt_mul hF]
  refine Real.sqrt_le_sqrt ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  simpa [Matrix.mulVec, dotProduct] using
    (Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset p) (fun j ↦ A i j) x)

private lemma vecMulVec_mulVec {n : Type*} [Fintype n] (b M v : n → ℝ) :
    Matrix.vecMulVec b M *ᵥ v = (M ⬝ᵥ v) • b := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul,
    mul_assoc, ← Finset.mul_sum]
  ring

/-- Reduced-order **ideal sliding-mode closed-loop matrix** obtained by substituting the
equivalent control keeping `M ⬝ᵥ z_{k+1} = 0` into the nominal plant `z_{k+1} = Φ z_k + Γ w_k`:
`Φ_eq = (I - (M ⬝ᵥ (Γ *ᵥ 1))⁻¹ (Γ *ᵥ 1) Mᵀ) Φ`. -/
noncomputable def idealSlidingMatrix {n : Type*} [Fintype n] [DecidableEq n]
    (Φ : Matrix n n ℝ) (Γ : Matrix n (Fin 1) ℝ) (M : n → ℝ) : Matrix n n ℝ :=
  (1 - (M ⬝ᵥ (Γ *ᵥ fun _ ↦ 1))⁻¹ • Matrix.vecMulVec (Γ *ᵥ fun _ ↦ 1) M) * Φ

/-- Definitional unfolding of `SlidingMode.idealSlidingMatrix`. -/
theorem idealSlidingMatrix_def {n : Type*} [Fintype n] [DecidableEq n]
    (Φ : Matrix n n ℝ) (Γ : Matrix n (Fin 1) ℝ) (M : n → ℝ) :
    idealSlidingMatrix Φ Γ M =
      (1 - (M ⬝ᵥ (Γ *ᵥ fun _ ↦ 1))⁻¹ • Matrix.vecMulVec (Γ *ᵥ fun _ ↦ 1) M) * Φ := rfl

/-- Entrywise evaluation of `SlidingMode.idealSlidingMatrix`. -/
@[simp, grind =]
theorem idealSlidingMatrix_apply {n : Type*} [Fintype n] [DecidableEq n]
    (Φ : Matrix n n ℝ) (Γ : Matrix n (Fin 1) ℝ) (M : n → ℝ) (i j : n) :
    idealSlidingMatrix Φ Γ M i j =
      Φ i j - (M ⬝ᵥ (Γ *ᵥ fun _ ↦ 1))⁻¹ * (Γ i 0 * (M ⬝ᵥ fun r ↦ Φ r j)) := by
  rw [idealSlidingMatrix_def, Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul]
  simp [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct,
    Finset.mul_sum, mul_assoc]

/-- Action of `SlidingMode.idealSlidingMatrix Φ Γ M` on a state vector `z : n → ℝ`. -/
theorem idealSlidingMatrix_mulVec {n : Type*} [Fintype n] [DecidableEq n]
    (Φ : Matrix n n ℝ) (Γ : Matrix n (Fin 1) ℝ) (M z : n → ℝ) :
    idealSlidingMatrix Φ Γ M *ᵥ z =
      Φ *ᵥ z -
        ((M ⬝ᵥ (Γ *ᵥ fun _ ↦ 1))⁻¹ * (M ⬝ᵥ (Φ *ᵥ z))) • (Γ *ᵥ fun _ ↦ 1) := by
  rw [idealSlidingMatrix_def, ← Matrix.mulVec_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec,
    Matrix.smul_mulVec, vecMulVec_mulVec, smul_smul]

/-- Whenever `M ⬝ᵥ (Γ *ᵥ fun _ ↦ 1) ≠ 0`, `idealSlidingMatrix Φ Γ M` maps every state `z` into
the ideal sliding manifold `{v | M ⬝ᵥ v = 0}`. -/
theorem dotProduct_idealSlidingMatrix_mulVec {n : Type*} [Fintype n] [DecidableEq n]
    {Φ : Matrix n n ℝ} {Γ : Matrix n (Fin 1) ℝ} {M : n → ℝ}
    (hmΓ : M ⬝ᵥ (Γ *ᵥ fun _ ↦ 1) ≠ 0) (z : n → ℝ) :
    M ⬝ᵥ (idealSlidingMatrix Φ Γ M *ᵥ z) = 0 := by
  rw [idealSlidingMatrix_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]
  field_simp [hmΓ]
  ring

private lemma dotProduct_add_mulVec_finOne_eq_zero {n : Type*} [Fintype n]
    {Φ : Matrix n n ℝ} {Γ : Matrix n (Fin 1) ℝ} {M : n → ℝ}
    {z_k z_next : n → ℝ} {w_k : Fin 1 → ℝ}
    (hdyn : z_next = Φ *ᵥ z_k + Γ *ᵥ w_k) (hnext : M ⬝ᵥ z_next = 0) :
    M ⬝ᵥ (Φ *ᵥ z_k) + w_k 0 * (M ⬝ᵥ (Γ *ᵥ fun _ ↦ 1)) = 0 := by
  have h1 := hnext
  rw [hdyn, dotProduct_add, mulVec_finOne_eq_smul, dotProduct_smul, smul_eq_mul] at h1
  exact h1

/-- **Matched ideal QSM step identity**: along a nominal trajectory
`z (k + 1) = Φ *ᵥ z k + Γ *ᵥ w k` satisfying `M ⬝ᵥ z (k + 1) = 0` with
`M ⬝ᵥ (Γ *ᵥ fun _ ↦ 1) ≠ 0`, the closed-loop state evolves via
`z (k + 1) = idealSlidingMatrix Φ Γ M *ᵥ z k`. -/
theorem idealSlidingMatrix_step_eq {n : Type*} [Fintype n] [DecidableEq n]
    {Φ : Matrix n n ℝ} {Γ : Matrix n (Fin 1) ℝ} {M : n → ℝ}
    (hmΓ : M ⬝ᵥ (Γ *ᵥ fun _ ↦ 1) ≠ 0)
    {z : ℕ → n → ℝ} {w : ℕ → Fin 1 → ℝ} {k : ℕ}
    (hdyn : z (k + 1) = Φ *ᵥ z k + Γ *ᵥ w k) (hzk1 : M ⬝ᵥ z (k + 1) = 0) :
    z (k + 1) = idealSlidingMatrix Φ Γ M *ᵥ z k := by
  have hdot := dotProduct_add_mulVec_finOne_eq_zero hdyn hzk1
  have hw0 : w k 0 = -((M ⬝ᵥ (Γ *ᵥ fun _ ↦ 1))⁻¹ * (M ⬝ᵥ (Φ *ᵥ z k))) := by
    have h2 : w k 0 * (M ⬝ᵥ (Γ *ᵥ fun _ ↦ 1)) = -(M ⬝ᵥ (Φ *ᵥ z k)) := by linarith
    calc w k 0 = (w k 0 * (M ⬝ᵥ (Γ *ᵥ fun _ ↦ 1))) * (M ⬝ᵥ (Γ *ᵥ fun _ ↦ 1))⁻¹ := by
            field_simp [hmΓ]
      _ = -(M ⬝ᵥ (Φ *ᵥ z k)) * (M ⬝ᵥ (Γ *ᵥ fun _ ↦ 1))⁻¹ := by rw [h2]
      _ = -((M ⬝ᵥ (Γ *ᵥ fun _ ↦ 1))⁻¹ * (M ⬝ᵥ (Φ *ᵥ z k))) := by ring
  rw [hdyn, mulVec_finOne_eq_smul, hw0, neg_smul, ← sub_eq_add_neg, idealSlidingMatrix_mulVec]

/-- **Equivalent control formula on the ideal sliding manifold**: when `M ⬝ᵥ z k = 0` and
`M ⬝ᵥ z (k + 1) = 0` along `z (k + 1) = Φ *ᵥ z k + Γ *ᵥ w k` with `M ⬝ᵥ (Γ *ᵥ fun _ ↦ 1) ≠ 0`,
`w k = fun _ ↦ -(M ⬝ᵥ ((Φ - 1) *ᵥ z k)) / (M ⬝ᵥ (Γ *ᵥ fun _ ↦ 1))`. -/
theorem equivalentControl_eq_of_idealSliding {n : Type*} [Fintype n] [DecidableEq n]
    {Φ : Matrix n n ℝ} {Γ : Matrix n (Fin 1) ℝ} {M : n → ℝ}
    (hmΓ : M ⬝ᵥ (Γ *ᵥ fun _ ↦ 1) ≠ 0)
    {z : ℕ → n → ℝ} {w : ℕ → Fin 1 → ℝ} {k : ℕ}
    (hdyn : z (k + 1) = Φ *ᵥ z k + Γ *ᵥ w k)
    (hzk : M ⬝ᵥ z k = 0) (hzk1 : M ⬝ᵥ z (k + 1) = 0) :
    w k = fun _ ↦ -(M ⬝ᵥ ((Φ - 1) *ᵥ z k)) / (M ⬝ᵥ (Γ *ᵥ fun _ ↦ 1)) := by
  have hsub : M ⬝ᵥ ((Φ - 1) *ᵥ z k) = M ⬝ᵥ (Φ *ᵥ z k) := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, hzk, sub_zero]
  have hdot := dotProduct_add_mulVec_finOne_eq_zero hdyn hzk1
  ext i
  rw [Fin.eq_zero i, hsub]
  exact (eq_div_iff hmΓ).mpr (by linarith)

/-- Multi-step exact ideal sliding trajectory: if `z (k + 1) = Φ *ᵥ z k + Γ *ᵥ w k` and
`M ⬝ᵥ z k = 0` for all `k`, then `z k = (idealSlidingMatrix Φ Γ M ^ k) *ᵥ z 0`. -/
theorem idealSlidingMatrix_iter_eq {n : Type*} [Fintype n] [DecidableEq n]
    {Φ : Matrix n n ℝ} {Γ : Matrix n (Fin 1) ℝ} {M : n → ℝ}
    (hmΓ : M ⬝ᵥ (Γ *ᵥ fun _ ↦ 1) ≠ 0)
    {z : ℕ → n → ℝ} {w : ℕ → Fin 1 → ℝ}
    (hdyn : ∀ k, z (k + 1) = Φ *ᵥ z k + Γ *ᵥ w k)
    (hideal : ∀ k, M ⬝ᵥ z k = 0) (k : ℕ) :
    z k = (idealSlidingMatrix Φ Γ M ^ k) *ᵥ z 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [idealSlidingMatrix_step_eq hmΓ (hdyn k) (hideal (k + 1)), ih,
      Matrix.mulVec_mulVec, ← pow_succ']

/-- **Uniform ultimate boundedness under Schur-stable ideal sliding dynamics**: if
`M ⬝ᵥ (Γ *ᵥ fun _ ↦ 1) ≠ 0`, `Matrix.IsSchurStable (idealSlidingMatrix Φ Γ M)`, the plant
evolves via `z (k + 1) = Φ *ᵥ z k + Γ *ᵥ w k + D *ᵥ d k`, `|M ⬝ᵥ z k| ≤ ξ_s` for all `k ≥ k₀`,
and `‖WithLp.toLp 2 (d k)‖ ≤ D_max` for all `k ≥ k₀`, then there exist `R > 0` and `k₁ ≥ k₀`
such that `‖WithLp.toLp 2 (z k)‖ ≤ R` for all `k ≥ k₁`. -/
theorem ultimately_bounded_of_isSchurStable_idealSliding
    {n p : Type*} [Fintype n] [DecidableEq n] [Fintype p]
    {Φ : Matrix n n ℝ} {Γ : Matrix n (Fin 1) ℝ} {M : n → ℝ}
    {D : Matrix n p ℝ} {z : ℕ → n → ℝ} {w : ℕ → Fin 1 → ℝ}
    {d : ℕ → p → ℝ} {k₀ : ℕ} {ξ_s D_max : ℝ}
    (hmΓ : M ⬝ᵥ (Γ *ᵥ fun _ ↦ 1) ≠ 0)
    (hSchur : Matrix.IsSchurStable (idealSlidingMatrix Φ Γ M))
    (hdyn : ∀ k, z (k + 1) = Φ *ᵥ z k + Γ *ᵥ w k + D *ᵥ d k)
    (hband : ∀ k ≥ k₀, |M ⬝ᵥ z k| ≤ ξ_s)
    (hdist : ∀ k ≥ k₀, ‖WithLp.toLp 2 (d k)‖ ≤ D_max) :
    ∃ R > 0, ∃ k₁ ≥ k₀, ∀ k ≥ k₁, ‖WithLp.toLp 2 (z k)‖ ≤ R := by
  let b : n → ℝ := Γ *ᵥ fun _ ↦ 1
  let mΓ : ℝ := M ⬝ᵥ b
  let P_M : Matrix n n ℝ := 1 - mΓ⁻¹ • Matrix.vecMulVec b M
  let Φ_eq : Matrix n n ℝ := idealSlidingMatrix Φ Γ M
  have hPM_mulVec : ∀ v : n → ℝ, P_M *ᵥ v = v - (mΓ⁻¹ * (M ⬝ᵥ v)) • b := fun v ↦ by
    dsimp [P_M]
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, vecMulVec_mulVec, smul_smul]
  have hv_decomp : ∀ v : n → ℝ, v = P_M *ᵥ v + (mΓ⁻¹ * (M ⬝ᵥ v)) • b := fun v ↦ by
    rw [hPM_mulVec v, sub_add_cancel]
  have hPM_Γ : ∀ u : Fin 1 → ℝ, P_M *ᵥ (Γ *ᵥ u) = 0 := fun u ↦ by
    rw [hPM_mulVec, mulVec_finOne_eq_smul, dotProduct_smul, smul_eq_mul]
    have hcancel : mΓ⁻¹ * (u 0 * mΓ) = u 0 := by
      change (M ⬝ᵥ (Γ *ᵥ fun _ ↦ 1))⁻¹ * (u 0 * (M ⬝ᵥ (Γ *ᵥ fun _ ↦ 1))) = u 0
      field_simp [hmΓ]
    rw [hcancel, sub_self]
  have hPM_Φ : ∀ v : n → ℝ, P_M *ᵥ (Φ *ᵥ v) = Φ_eq *ᵥ v := fun v ↦ by
    rw [Matrix.mulVec_mulVec]
    rfl
  let y : ℕ → n → ℝ := fun k ↦ P_M *ᵥ z k
  let η : ℕ → n → ℝ := fun k ↦ (mΓ⁻¹ * (M ⬝ᵥ z k)) • (Φ_eq *ᵥ b) + P_M *ᵥ (D *ᵥ d k)
  have hy_step : ∀ k : ℕ, y (k + 1) = Φ_eq *ᵥ y k + η k := by
    intro k
    dsimp only [y, η]
    rw [hdyn k, Matrix.mulVec_add, Matrix.mulVec_add, hPM_Γ (w k), add_zero, hPM_Φ (z k)]
    conv_lhs => lhs; rw [hv_decomp (z k)]
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, add_assoc]
  have hy_duhamel : ∀ m : ℕ,
      y (k₀ + m) =
        (Φ_eq ^ m) *ᵥ y k₀ +
          ∑ j ∈ Finset.range m, (Φ_eq ^ j) *ᵥ η (k₀ + m - 1 - j) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hsucc : k₀ + (m + 1) = (k₀ + m) + 1 := by omega
      rw [hsucc, hy_step (k₀ + m), ih, Matrix.mulVec_add, Matrix.mulVec_mulVec, ← pow_succ',
        Matrix.mulVec_sum]
      simp_rw [Matrix.mulVec_mulVec, ← pow_succ']
      have hsplit :
          (∑ j ∈ Finset.range (m + 1), (Φ_eq ^ j) *ᵥ η (k₀ + m + 1 - 1 - j)) =
            (∑ j ∈ Finset.range m, (Φ_eq ^ (j + 1)) *ᵥ η (k₀ + m - 1 - j)) + η (k₀ + m) := by
        rw [Finset.sum_range_succ']
        simp only [pow_zero, Matrix.one_mulVec]
        congr 1
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        congr 2
        omega
      rw [hsplit]
      abel
  obtain ⟨C, hC, γ, hγ, hbound⟩ :=
    Matrix.isSchurStable_iff_exists_mulVec_norm_bound.mp hSchur
  have h1mγ : 0 < 1 - γ := sub_pos.mpr hγ.2
  let C_PM : ℝ := √(∑ i : n, ∑ j : n, (P_M i j) ^ 2)
  let C_D : ℝ := √(∑ i : n, ∑ j : p, (D i j) ^ 2)
  let E : ℝ := |mΓ⁻¹| * ξ_s * ‖WithLp.toLp 2 (Φ_eq *ᵥ b)‖ + C_PM * (C_D * D_max)
  have hξ_nonneg : 0 ≤ ξ_s := (abs_nonneg _).trans (hband k₀ le_rfl)
  have hD_nonneg : 0 ≤ D_max := (norm_nonneg _).trans (hdist k₀ le_rfl)
  have hE_nonneg : 0 ≤ E := by positivity
  have hη_bound : ∀ k ≥ k₀, ‖WithLp.toLp 2 (η k)‖ ≤ E := by
    intro k hk
    change ‖WithLp.toLp 2 ((mΓ⁻¹ * (M ⬝ᵥ z k)) • (Φ_eq *ᵥ b)) +
        WithLp.toLp 2 (P_M *ᵥ (D *ᵥ d k))‖ ≤ E
    refine (norm_add_le _ _).trans ?_
    have hterm1 : ‖WithLp.toLp 2 ((mΓ⁻¹ * (M ⬝ᵥ z k)) • (Φ_eq *ᵥ b))‖ ≤
        |mΓ⁻¹| * ξ_s * ‖WithLp.toLp 2 (Φ_eq *ᵥ b)‖ := by
      change ‖(mΓ⁻¹ * (M ⬝ᵥ z k)) • WithLp.toLp 2 (Φ_eq *ᵥ b)‖ ≤ _
      rw [norm_smul, Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hband k hk) (abs_nonneg _)) (norm_nonneg _)
    have hterm2 : ‖WithLp.toLp 2 (P_M *ᵥ (D *ᵥ d k))‖ ≤ C_PM * (C_D * D_max) := by
      refine (norm_toLp_two_mulVec_le P_M (D *ᵥ d k)).trans ?_
      refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
      exact (norm_toLp_two_mulVec_le D (d k)).trans
        (mul_le_mul_of_nonneg_left (hdist k hk) (Real.sqrt_nonneg _))
    exact add_le_add hterm1 hterm2
  have hy_bound : ∀ m : ℕ,
      ‖WithLp.toLp 2 (y (k₀ + m))‖ ≤
        C * γ ^ m * ‖WithLp.toLp 2 (y k₀)‖ + C * E / (1 - γ) := by
    intro m
    rw [hy_duhamel m]
    change ‖WithLp.toLp 2 ((Φ_eq ^ m) *ᵥ y k₀) +
        WithLp.toLp 2 (∑ j ∈ Finset.range m, (Φ_eq ^ j) *ᵥ η (k₀ + m - 1 - j))‖ ≤ _
    refine (norm_add_le _ _).trans (add_le_add (hbound m (y k₀)) ?_)
    have hsum_lp :
        WithLp.toLp 2 (∑ j ∈ Finset.range m, (Φ_eq ^ j) *ᵥ η (k₀ + m - 1 - j)) =
          ∑ j ∈ Finset.range m, WithLp.toLp 2 ((Φ_eq ^ j) *ᵥ η (k₀ + m - 1 - j)) := by
      ext i; simp
    rw [hsum_lp]
    refine (norm_sum_le _ _).trans ?_
    have hterm_le : ∀ j ∈ Finset.range m,
        ‖WithLp.toLp 2 ((Φ_eq ^ j) *ᵥ η (k₀ + m - 1 - j))‖ ≤ C * E * γ ^ j := fun j hj ↦ by
      have hj_lt : j < m := Finset.mem_range.mp hj
      calc ‖WithLp.toLp 2 ((Φ_eq ^ j) *ᵥ η (k₀ + m - 1 - j))‖
          ≤ C * γ ^ j * ‖WithLp.toLp 2 (η (k₀ + m - 1 - j))‖ := hbound j _
        _ ≤ C * γ ^ j * E :=
          mul_le_mul_of_nonneg_left (hη_bound (k₀ + m - 1 - j) (by omega))
            (mul_nonneg hC.le (pow_nonneg hγ.1.le j))
        _ = C * E * γ ^ j := by ring
    refine (Finset.sum_le_sum hterm_le).trans ?_
    rw [← Finset.mul_sum, geom_sum_eq hγ.2.ne, ← neg_div_neg_eq, mul_div_assoc']
    simp only [neg_sub]
    have hnum : 1 - γ ^ m ≤ 1 := by linarith [pow_nonneg hγ.1.le m]
    exact div_le_div_of_nonneg_right
      ((mul_le_mul_of_nonneg_left hnum (mul_nonneg hC.le hE_nonneg)).trans_eq (mul_one _)) h1mγ.le
  have htend : Tendsto (fun m : ℕ ↦ C * γ ^ m * ‖WithLp.toLp 2 (y k₀)‖) atTop (𝓝 0) := by
    have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one hγ.1.le hγ.2
    simpa using (hpow.const_mul C).mul_const ‖WithLp.toLp 2 (y k₀)‖
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp (htend.eventually (eventually_le_nhds zero_lt_one))
  let R : ℝ := 1 + C * E / (1 - γ) + |mΓ⁻¹| * ξ_s * ‖WithLp.toLp 2 b‖
  have hR_pos : 0 < R := by
    have hCE : 0 ≤ C * E / (1 - γ) := div_nonneg (mul_nonneg hC.le hE_nonneg) h1mγ.le
    positivity
  refine ⟨R, hR_pos, k₀ + M₀, Nat.le_add_right k₀ M₀, fun k hk ↦ ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  have hm_ge : M₀ ≤ M₀ + m := Nat.le_add_right M₀ m
  rw [Nat.add_assoc k₀ M₀ m]
  conv_lhs => rw [hv_decomp (z (k₀ + (M₀ + m)))]
  change ‖WithLp.toLp 2 (y (k₀ + (M₀ + m))) +
      (mΓ⁻¹ * (M ⬝ᵥ z (k₀ + (M₀ + m)))) • WithLp.toLp 2 b‖ ≤ R
  refine (norm_add_le _ _).trans ?_
  have hy_le : ‖WithLp.toLp 2 (y (k₀ + (M₀ + m)))‖ ≤ 1 + C * E / (1 - γ) :=
    (hy_bound (M₀ + m)).trans (add_le_add_left (hM₀ (M₀ + m) hm_ge) _)
  have hb_le : ‖(mΓ⁻¹ * (M ⬝ᵥ z (k₀ + (M₀ + m)))) • WithLp.toLp 2 b‖ ≤
      |mΓ⁻¹| * ξ_s * ‖WithLp.toLp 2 b‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hband (k₀ + (M₀ + m)) (by omega)) (abs_nonneg _))
      (norm_nonneg _)
  exact add_le_add hy_le hb_le

end UltimateBoundedness

/-! ### Concrete `Fin 2` positive QSM and sharpness witnesses -/

section FinTwoWitnesses

private noncomputable def witnessPhi : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 then (if j = 0 then 1 / 2 else 0) else 1

@[simp, grind =]
private lemma witnessPhi_apply (i j : Fin 2) :
    witnessPhi i j = if i = 0 then (if j = 0 then 1 / 2 else 0) else 1 := rfl

private def witnessGamma : Matrix (Fin 2) (Fin 1) ℝ :=
  Matrix.of fun i _ ↦ if i = 0 then 0 else 1

@[simp, grind =]
private lemma witnessGamma_apply (i : Fin 2) (j : Fin 1) :
    witnessGamma i j = if i = 0 then 0 else 1 := rfl

private def witnessM : Fin 2 → ℝ := fun _ ↦ 1

@[simp, grind =]
private lemma witnessM_apply (i : Fin 2) : witnessM i = 1 := rfl

private lemma witness_mGamma : witnessM ⬝ᵥ (witnessGamma *ᵥ fun _ ↦ 1) = 1 := by
  simp [dotProduct, Matrix.mulVec]

private noncomputable def witnessIdealEq : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if j = 0 then (if i = 0 then 1 / 2 else -(1 / 2)) else 0

private lemma witness_idealSlidingMatrix_eq :
    idealSlidingMatrix witnessPhi witnessGamma witnessM = witnessIdealEq := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [witnessIdealEq, dotProduct, Matrix.mulVec]

private lemma witness_idealSlidingMatrix_pow (k : ℕ) :
    idealSlidingMatrix witnessPhi witnessGamma witnessM ^ (k + 1) =
      (1 / 2 : ℝ) ^ k • witnessIdealEq := by
  induction k with
  | zero => simp [witness_idealSlidingMatrix_eq]
  | succ k ih =>
    have hmul : witnessIdealEq * witnessIdealEq = (1 / 2 : ℝ) • witnessIdealEq := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [witnessIdealEq, Matrix.mul_apply]
    rw [pow_succ, ih, witness_idealSlidingMatrix_eq, Matrix.smul_mul, hmul, smul_smul,
      mul_comm, pow_succ']

private lemma witness_isSchurStable :
    Matrix.IsSchurStable (idealSlidingMatrix witnessPhi witnessGamma witnessM) := by
  rw [Matrix.isSchurStable_iff]
  refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
  have hpow : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hshift : Tendsto (fun k : ℕ ↦ ((1 / 2 : ℝ) ^ k • witnessIdealEq) i j) atTop (𝓝 0) := by
    simpa using hpow.mul_const (witnessIdealEq i j)
  exact (tendsto_add_atTop_iff_nat 1).mp <|
    hshift.congr fun k ↦ by rw [witness_idealSlidingMatrix_pow k]

private lemma witness_mGamma_ne_zero : witnessM ⬝ᵥ (witnessGamma *ᵥ fun _ ↦ 1) ≠ 0 := by
  rw [witness_mGamma]; exact one_ne_zero

/-- **Positive `Fin 2` closed-loop QSM and ultimate boundedness witness**: for the two-dimensional
plant `Φ = [[1/2, 0], [1, 1]]`, `Γ = [0, 1]ᵀ`, `M = [1, 1]`, and GWH parameters
`q = 1/2, τ = 1, ε = 1/4, d_l = -1/8, d_u = 1/8, ξ = 1`, for every bounded disturbance sequence
`d : ℕ → Fin 2 → ℝ` with `|M ⬝ᵥ d k| ≤ 1 / 8` and `‖WithLp.toLp 2 (d k)‖ ≤ 1 / 8`, the
closed-loop trajectory under `stateFeedbackDSMC` satisfies
`IsQuasiSlidingBand 1 (fun k ↦ M ⬝ᵥ z k)`, enters `[-1, 1]` in finite time, and is uniformly
ultimately bounded in `EuclideanSpace ℝ (Fin 2)`. -/
theorem finTwo_qsm_positive_witness
    (z₀ : Fin 2 → ℝ) (d : ℕ → Fin 2 → ℝ) :
    let Φ : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ if i = 0 then (if j = 0 then 1 / 2 else 0) else 1
    let Γ : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 0 else 1
    let M : Fin 2 → ℝ := fun _ ↦ 1
    (∀ k, -(1 / 8 : ℝ) ≤ M ⬝ᵥ d k ∧ M ⬝ᵥ d k ≤ 1 / 8) →
    (∀ k, ‖WithLp.toLp 2 (d k)‖ ≤ 1 / 8) →
    ∀ z : ℕ → Fin 2 → ℝ, z 0 = z₀ →
      (∀ k, z (k + 1) = Φ *ᵥ z k +
        Γ *ᵥ stateFeedbackDSMC Φ Γ M (1 / 2) 1 (1 / 4) 0 (1 / 8) (z k) + d k) →
      IsQuasiSlidingBand 1 (fun k ↦ M ⬝ᵥ z k) ∧
      (∃ kStar : ℕ, ∀ k ≥ kStar, |M ⬝ᵥ z k| ≤ 1) ∧
      (∃ R > 0, ∃ k₁ : ℕ, ∀ k ≥ k₁, ‖WithLp.toLp 2 (z k)‖ ≤ R) := by
  intro Φ Γ M hd_s hd_norm z _ hdyn
  change ∀ k, -(1 / 8 : ℝ) ≤ witnessM ⬝ᵥ d k ∧ witnessM ⬝ᵥ d k ≤ 1 / 8 at hd_s
  change ∀ k, z (k + 1) = witnessPhi *ᵥ z k +
    witnessGamma *ᵥ stateFeedbackDSMC witnessPhi witnessGamma witnessM
      (1 / 2) 1 (1 / 4) 0 (1 / 8) (z k) + d k at hdyn
  change IsQuasiSlidingBand 1 (fun k ↦ witnessM ⬝ᵥ z k) ∧
    (∃ kStar : ℕ, ∀ k ≥ kStar, |witnessM ⬝ᵥ z k| ≤ 1) ∧
    (∃ R > 0, ∃ k₁ : ℕ, ∀ k ≥ k₁, ‖WithLp.toLp 2 (z k)‖ ≤ R)
  have hs_step : ∀ k, witnessM ⬝ᵥ z (k + 1) =
      gwhReachingNext (1 / 2) 1 (1 / 4) 0 (1 / 8) (witnessM ⬝ᵥ z k) (witnessM ⬝ᵥ d k) := by
    intro k; rw [hdyn k]
    exact dotProduct_stateFeedbackDSMC_step witness_mGamma_ne_zero
      (1 / 2) 1 (1 / 4) 0 (1 / 8) (z k) (d k)
  obtain ⟨hqsm, ⟨kStar, hkStar⟩⟩ :=
    gwhReaching_isQuasiSlidingBand (s := fun k ↦ witnessM ⬝ᵥ z k)
      (q := 1 / 2) (τ := 1) (ε := 1 / 4) (d_l := -(1 / 8)) (d_u := 1 / 8)
      (d_m := 0) (d_s := 1 / 8) (ξ := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hd_s (by norm_num) (by norm_num) (by norm_num) hs_step
  obtain ⟨R, hR, k₁, _, hk₁⟩ :=
    ultimately_bounded_of_isSchurStable_idealSliding (D := (1 : Matrix (Fin 2) (Fin 2) ℝ))
      witness_mGamma_ne_zero witness_isSchurStable (fun k ↦ by simpa using hdyn k) hkStar
      (fun k _ ↦ hd_norm k)
  exact ⟨hqsm, ⟨kStar, hkStar⟩, ⟨R, hR, k₁, hk₁⟩⟩

/-- **Sharpness of the GWH QSM band width on `Fin 2`**: with the plant
`Φ = [[1/2, 0], [1, 1]]`, `Γ = [0, 1]ᵀ`, `M = [1, 1]` and GWH parameters
`q = 1/2, τ = 1, ε = 1/4, d_l = -1/8, d_u = 1/8` (critical band half-width `1`), for the narrower
band `ξ = 1 / 4 < 1`, a trajectory starting inside `[-1/4, 1/4]` at `z₀ = [1/10, 0]` under
constant admissible disturbance `d k = [-1/8, 0]` exits `[-1/4, 1/4]` in one step and violates
`IsQuasiSlidingBand (1 / 4)`. -/
theorem finTwo_qsm_band_sharpness_witness :
    let Φ : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ if i = 0 then (if j = 0 then 1 / 2 else 0) else 1
    let Γ : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 0 else 1
    let M : Fin 2 → ℝ := fun _ ↦ 1
    let d : ℕ → Fin 2 → ℝ := fun _ i ↦ if i = 0 then -(1 / 8) else 0
    ∃ z : ℕ → Fin 2 → ℝ,
      (∀ k, -(1 / 8 : ℝ) ≤ M ⬝ᵥ d k ∧ M ⬝ᵥ d k ≤ 1 / 8) ∧
      (∀ k, z (k + 1) = Φ *ᵥ z k +
        Γ *ᵥ stateFeedbackDSMC Φ Γ M (1 / 2) 1 (1 / 4) 0 (1 / 8) (z k) + d k) ∧
      |M ⬝ᵥ z 0| ≤ 1 / 4 ∧ ¬ IsQuasiSlidingBand (1 / 4) (fun k ↦ M ⬝ᵥ z k) := by
  intro Φ Γ M d
  change ∃ z : ℕ → Fin 2 → ℝ,
    (∀ k, -(1 / 8 : ℝ) ≤ witnessM ⬝ᵥ d k ∧ witnessM ⬝ᵥ d k ≤ 1 / 8) ∧
    (∀ k, z (k + 1) = witnessPhi *ᵥ z k +
      witnessGamma *ᵥ stateFeedbackDSMC witnessPhi witnessGamma witnessM
        (1 / 2) 1 (1 / 4) 0 (1 / 8) (z k) + d k) ∧
    |witnessM ⬝ᵥ z 0| ≤ 1 / 4 ∧ ¬ IsQuasiSlidingBand (1 / 4) (fun k ↦ witnessM ⬝ᵥ z k)
  let z : ℕ → Fin 2 → ℝ :=
    Nat.rec (fun i ↦ if i = 0 then 1 / 10 else 0) fun _ zk ↦
      witnessPhi *ᵥ zk +
        witnessGamma *ᵥ stateFeedbackDSMC witnessPhi witnessGamma witnessM
          (1 / 2) 1 (1 / 4) 0 (1 / 8) zk + d 0
  have hd_bounds : ∀ k, -(1 / 8 : ℝ) ≤ witnessM ⬝ᵥ d k ∧ witnessM ⬝ᵥ d k ≤ 1 / 8 := fun k ↦ by
    have hmd : witnessM ⬝ᵥ d k = -(1 / 8 : ℝ) := by simp [d, dotProduct]
    rw [hmd]; norm_num
  have hdyn : ∀ k, z (k + 1) = witnessPhi *ᵥ z k +
      witnessGamma *ᵥ stateFeedbackDSMC witnessPhi witnessGamma witnessM
        (1 / 2) 1 (1 / 4) 0 (1 / 8) (z k) + d k := fun _ ↦ rfl
  have hz0_dot : witnessM ⬝ᵥ z 0 = 1 / 10 := by simp [z, dotProduct]
  have hz0_abs : |witnessM ⬝ᵥ z 0| ≤ 1 / 4 := by rw [hz0_dot]; norm_num
  have hz1_dot : witnessM ⬝ᵥ z 1 = -(9 / 20 : ℝ) := by
    have h0 : (1 : ℕ) = 0 + 1 := rfl
    rw [h0, hdyn 0, dotProduct_stateFeedbackDSMC_step witness_mGamma_ne_zero
      (1 / 2) 1 (1 / 4) 0 (1 / 8) (z 0) (d 0)]
    have hmd : witnessM ⬝ᵥ d 0 = -(1 / 8 : ℝ) := by simp [d, dotProduct]
    rw [hz0_dot, hmd, gwhReachingNext_def, Real.sign_of_pos (by norm_num)]; norm_num
  refine ⟨z, hd_bounds, hdyn, hz0_abs, fun hqsm ↦ ?_⟩
  have h1 := hqsm.2.2 0 hz0_abs
  change |witnessM ⬝ᵥ z 1| ≤ 1 / 4 at h1
  rw [hz1_dot] at h1; norm_num at h1

/-- **Sharpness of Schur stability of `idealSlidingMatrix` on `Fin 2`**: for
`Φ_bad = [[2, 0], [1, 1]]`, `Γ = [0, 1]ᵀ`, and `M = [1, 1]`, the ideal sliding matrix is
`[[2, 0], [-2, 0]]` (not Schur stable), and the disturbance-free trajectory
`z k = [2 ^ k, -(2 ^ k)]` with `w k = [-(2 ^ (k + 1))]` satisfies `M ⬝ᵥ z k = 0` for all `k` yet
diverges exponentially (`‖WithLp.toLp 2 (z k)‖ ≥ 2 ^ k`), so uniform ultimate boundedness fails. -/
theorem finTwo_idealSliding_unstable_witness :
    let Φ_bad : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ if i = 0 then (if j = 0 then 2 else 0) else 1
    let Γ : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 0 else 1
    let M : Fin 2 → ℝ := fun _ ↦ 1
    let z : ℕ → Fin 2 → ℝ := fun k i ↦ if i = 0 then (2 : ℝ) ^ k else -((2 : ℝ) ^ k)
    let w : ℕ → Fin 1 → ℝ := fun k _ ↦ -((2 : ℝ) ^ (k + 1))
    M ⬝ᵥ (Γ *ᵥ fun _ ↦ 1) ≠ 0 ∧
    ¬ Matrix.IsSchurStable (idealSlidingMatrix Φ_bad Γ M) ∧
    (∀ k, z (k + 1) = Φ_bad *ᵥ z k + Γ *ᵥ w k) ∧
    (∀ k, M ⬝ᵥ z k = 0) ∧
    ¬ (∃ R > 0, ∃ k₁ : ℕ, ∀ k ≥ k₁, ‖WithLp.toLp 2 (z k)‖ ≤ R) := by
  intro Φ_bad Γ M z w
  change witnessM ⬝ᵥ (witnessGamma *ᵥ fun _ ↦ 1) ≠ 0 ∧
    ¬ Matrix.IsSchurStable (idealSlidingMatrix Φ_bad witnessGamma witnessM) ∧
    (∀ k, z (k + 1) = Φ_bad *ᵥ z k + witnessGamma *ᵥ w k) ∧
    (∀ k, witnessM ⬝ᵥ z k = 0) ∧
    ¬ (∃ R > 0, ∃ k₁ : ℕ, ∀ k ≥ k₁, ‖WithLp.toLp 2 (z k)‖ ≤ R)
  let A_bad : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if j = 0 then (if i = 0 then 2 else -2) else 0
  have hbad_eq : idealSlidingMatrix Φ_bad witnessGamma witnessM = A_bad := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Φ_bad, A_bad, dotProduct, Matrix.mulVec]
  have hbad_pow : ∀ k : ℕ,
      idealSlidingMatrix Φ_bad witnessGamma witnessM ^ (k + 1) = (2 : ℝ) ^ k • A_bad := by
    intro k
    induction k with
    | zero => simp [hbad_eq]
    | succ k ih =>
      have hmul : A_bad * A_bad = (2 : ℝ) • A_bad := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [A_bad, Matrix.mul_apply]
      rw [pow_succ, ih, hbad_eq, Matrix.smul_mul, hmul, smul_smul, mul_comm, pow_succ']
  have hnot_schur : ¬ Matrix.IsSchurStable (idealSlidingMatrix Φ_bad witnessGamma witnessM) := by
    rw [Matrix.isSchurStable_iff]
    intro htend
    have h00 := tendsto_pi_nhds.mp (tendsto_pi_nhds.mp htend 0) 0
    have hge : ∀ k : ℕ,
        (2 : ℝ) ≤ (idealSlidingMatrix Φ_bad witnessGamma witnessM ^ (k + 1)) 0 0 := by
      intro k; rw [hbad_pow k]
      simp only [Matrix.smul_apply, smul_eq_mul, A_bad, Matrix.of_apply, ↓reduceIte]
      linarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := k)]
    have hlim := ge_of_tendsto (h00.comp (tendsto_add_atTop_nat 1)) (Eventually.of_forall hge)
    norm_num at hlim
  have hdyn : ∀ k, z (k + 1) = Φ_bad *ᵥ z k + witnessGamma *ᵥ w k := by
    intro k; rw [funext_iff, Fin.forall_fin_two]; dsimp only [Φ_bad, z, w]
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton, witnessGamma_apply, Matrix.of_apply,
      ite_true, eq_false (by simp : ¬ ((1 : Fin 2) = 0)), ite_false, pow_succ']
    constructor <;> ring
  have hslide : ∀ k, witnessM ⬝ᵥ z k = 0 := fun k ↦ by
    dsimp only [z]; simp [dotProduct, Fin.sum_univ_two]
  have hunb : ¬ (∃ R > 0, ∃ k₁ : ℕ, ∀ k ≥ k₁, ‖WithLp.toLp 2 (z k)‖ ≤ R) := by
    rintro ⟨R, -, k₁, hk₁⟩
    obtain ⟨N, hN⟩ := exists_nat_gt R
    let k := max k₁ N
    have hk_norm : (2 : ℝ) ^ k ≤ ‖WithLp.toLp 2 (z k)‖ := by
      simpa [z, Real.norm_eq_abs, abs_of_pos (pow_pos (by norm_num : (0 : ℝ) < 2) k)] using
        PiLp.norm_apply_le (WithLp.toLp 2 (z k)) 0
    have hk_pow : (k : ℝ) < (2 : ℝ) ^ k := by exact_mod_cast Nat.lt_two_pow_self
    have hk_ge_N : (N : ℝ) ≤ (k : ℝ) := by exact_mod_cast le_max_right k₁ N
    linarith [hk₁ k (le_max_left k₁ N)]
  exact ⟨witness_mGamma_ne_zero, hnot_schur, hdyn, hslide, hunb⟩

/-- **Sharpness of `σ_s > r_m` in `uncertainQSM_reaching_and_invariance`**: when `σ_s = r_m = 1`
(with zero uncertainty widths `θ_s = γ_s = d_s = 0` and `p_s = 1, ξ = 2`), the trajectory
`s_tilde k = -3` satisfies all equality/non-strict inequalities yet stays outside `[-2, 2]`
forever. -/
theorem uncertainQSM_gain_sharpness_witness :
    let s_tilde : ℕ → ℝ := fun _ ↦ -3
    (∀ k, s_tilde (k + 1) - s_tilde k =
      (0 - 0) + (0 - 0) + (0 - 0) - 1 * Real.sign (s_tilde k) - 1) ∧
    (1 : ℝ) ≥ 0 + 0 + 0 + 1 ∧ (1 : ℝ) + 1 + 0 + 0 + 0 ≤ 2 ∧ ∀ k, |s_tilde k| > 2 := by
  intro s_tilde
  refine ⟨fun k ↦ ?_, by norm_num, by norm_num, fun k ↦ by norm_num [s_tilde]⟩
  rw [Real.sign_of_neg (by norm_num [s_tilde])]; norm_num [s_tilde]

end FinTwoWitnesses
end SlidingMode
