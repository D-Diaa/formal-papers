/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.Topology.MetricSpace.Lipschitz

import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Generalized Play Clamp, Local Modulus of Continuity, Dyadic Interpolation, and Play Operator

This module defines the fundamental building blocks of the scalar generalized play operator: the
play clamping map `PaperLib.Hysteresis.playClamp`, local moduli of continuity
`PaperLib.Hysteresis.localModulus` and `PaperLib.Hysteresis.playModulus`, piecewise-affine dyadic
interpolation `PaperLib.Hysteresis.dyadicInterp`, discrete dyadic play approximations
`PaperLib.Hysteresis.playDyadicNodes` and `PaperLib.Hysteresis.playDyadic`, and the canonical
generalized play operator `PaperLib.Hysteresis.generalizedPlay`.

## Main declarations

* `PaperLib.Hysteresis.playClamp`, `PaperLib.Hysteresis.playClamp_def`,
  `PaperLib.Hysteresis.playClamp_apply`, `PaperLib.Hysteresis.mem_Icc_playClamp`,
  `PaperLib.Hysteresis.playClamp_eq_self`, `PaperLib.Hysteresis.playClamp_mono`,
  `PaperLib.Hysteresis.abs_playClamp_sub_le`, `PaperLib.Hysteresis.playClamp_comp_of_le`,
  `PaperLib.Hysteresis.playClamp_comp_of_ge`: two-sided threshold clamping map and its order,
  Lipschitz, and semigroup-composition properties.
* `PaperLib.Hysteresis.localModulus`, `PaperLib.Hysteresis.playModulus`,
  `PaperLib.Hysteresis.abs_sub_le_localModulus`,
  `PaperLib.Hysteresis.localModulus_le_mul_of_lipschitzWith`,
  `PaperLib.Hysteresis.tendsto_localModulus_zero`, `PaperLib.Hysteresis.tendsto_playModulus_zero`:
  local moduli of continuity on symmetric compact intervals `[-M, M]`.
* `PaperLib.Hysteresis.dyadicStep`, `PaperLib.Hysteresis.dyadicNode`,
  `PaperLib.Hysteresis.dyadicInterp`, `PaperLib.Hysteresis.dyadicInterp_of_nonpos`,
  `PaperLib.Hysteresis.dyadicInterp_node`, `PaperLib.Hysteresis.dyadicInterp_mem_uIcc`,
  `PaperLib.Hysteresis.continuous_dyadicInterp`,
  `PaperLib.Hysteresis.tendstoUniformlyOn_dyadicInterp`: dyadic grid and uniform approximation by
  piecewise-affine interpolants on `[0, ∞)`.
* `PaperLib.Hysteresis.playDyadicNodes`, `PaperLib.Hysteresis.playDyadic`,
  `PaperLib.Hysteresis.playDyadic_of_nonpos`, `PaperLib.Hysteresis.playDyadic_node`,
  `PaperLib.Hysteresis.mem_Icc_playDyadic`, `PaperLib.Hysteresis.continuous_playDyadic`,
  `PaperLib.Hysteresis.playDyadic_refinement_eq`,
  `PaperLib.Hysteresis.playDyadic_visintin_bound_of_mem_Icc`,
  `PaperLib.Hysteresis.uniformCauchySeqOn_playDyadic`: discrete dyadic play scheme, exact
  dyadic-refinement invariance, Visintin's discrete stability estimate, and uniform Cauchy
  convergence.
* `PaperLib.Hysteresis.generalizedPlay`, `PaperLib.Hysteresis.generalizedPlay_def`,
  `PaperLib.Hysteresis.tendstoUniformlyOn_playDyadic`,
  `PaperLib.Hysteresis.continuousOn_generalizedPlay`,
  `PaperLib.Hysteresis.continuous_generalizedPlay`: canonical generalized play operator and
  continuity.
-/

public section

namespace PaperLib.Hysteresis

open Filter Set
open scoped NNReal Topology

/-! ### 1. Play clamping map -/

section PlayClamp

/-- The two-sided **play clamp** of `w` onto the threshold interval `[γr x, γl x]`, given by
`min (γl x) (max (γr x) w)`. -/
def playClamp (γr γl : ℝ → ℝ) (x w : ℝ) : ℝ :=
  min (γl x) (max (γr x) w)

/-- Definitional expansion of `PaperLib.Hysteresis.playClamp`. -/
theorem playClamp_def (γr γl : ℝ → ℝ) (x w : ℝ) :
    playClamp γr γl x w = min (γl x) (max (γr x) w) := by
  rfl

/-- Evaluation of `PaperLib.Hysteresis.playClamp`. -/
@[simp, grind =]
theorem playClamp_apply (γr γl : ℝ → ℝ) (x w : ℝ) :
    playClamp γr γl x w = min (γl x) (max (γr x) w) := by
  rfl

/-- When `γr x ≤ γl x`, the clamped value `playClamp γr γl x w` belongs to `[γr x, γl x]`. -/
theorem mem_Icc_playClamp {γr γl : ℝ → ℝ} {x w : ℝ} (hγ : γr x ≤ γl x) :
    playClamp γr γl x w ∈ Set.Icc (γr x) (γl x) :=
  ⟨le_min hγ (le_max_left _ _), min_le_left _ _⟩

/-- If `w ∈ [γr x, γl x]`, clamping `w` at `x` leaves `w` unchanged. -/
theorem playClamp_eq_self {γr γl : ℝ → ℝ} {x w : ℝ} (hw : w ∈ Set.Icc (γr x) (γl x)) :
    playClamp γr γl x w = w := by
  rw [playClamp_apply, max_eq_right hw.1, min_eq_right hw.2]

/-- Clamping twice at the same threshold input `x` is idempotent. -/
theorem playClamp_idem (γr γl : ℝ → ℝ) (x w : ℝ) :
    playClamp γr γl x (playClamp γr γl x w) = playClamp γr γl x w := by
  rcases le_total (γr x) (γl x) with hγ | hγ
  · exact playClamp_eq_self (mem_Icc_playClamp hγ)
  · rw [playClamp_apply, playClamp_apply, min_eq_left (hγ.trans (le_max_left _ _)),
      min_eq_left (hγ.trans (le_max_left _ _))]

/-- When `γr` and `γl` are monotone, `playClamp γr γl` is monotone in both `x` and `w`. -/
theorem playClamp_mono {γr γl : ℝ → ℝ} (hγr : Monotone γr) (hγl : Monotone γl)
    {x₁ x₂ w₁ w₂ : ℝ} (hx : x₁ ≤ x₂) (hw : w₁ ≤ w₂) :
    playClamp γr γl x₁ w₁ ≤ playClamp γr γl x₂ w₂ :=
  min_le_min (hγl hx) (max_le_max (hγr hx) hw)

private theorem abs_min_sub_min_le (a₁ a₂ b₁ b₂ : ℝ) :
    |min a₁ b₁ - min a₂ b₂| ≤ max |a₁ - a₂| |b₁ - b₂| := by
  rw [abs_sub_le_iff]
  refine ⟨?_, ?_⟩
  · have ha : a₁ ≤ a₂ + max |a₁ - a₂| |b₁ - b₂| := by
      linarith [le_abs_self (a₁ - a₂), le_max_left |a₁ - a₂| |b₁ - b₂|]
    have hb : b₁ ≤ b₂ + max |a₁ - a₂| |b₁ - b₂| := by
      linarith [le_abs_self (b₁ - b₂), le_max_right |a₁ - a₂| |b₁ - b₂|]
    linarith [min_le_min ha hb, min_add_add_right a₂ b₂ (max |a₁ - a₂| |b₁ - b₂|)]
  · have ha : a₂ ≤ a₁ + max |a₁ - a₂| |b₁ - b₂| := by
      linarith [neg_le_abs (a₁ - a₂), le_max_left |a₁ - a₂| |b₁ - b₂|]
    have hb : b₂ ≤ b₁ + max |a₁ - a₂| |b₁ - b₂| := by
      linarith [neg_le_abs (b₁ - b₂), le_max_right |a₁ - a₂| |b₁ - b₂|]
    linarith [min_le_min ha hb, min_add_add_right a₁ b₁ (max |a₁ - a₂| |b₁ - b₂|)]

private theorem abs_max_sub_max_le (a₁ a₂ b₁ b₂ : ℝ) :
    |max a₁ b₁ - max a₂ b₂| ≤ max |a₁ - a₂| |b₁ - b₂| := by
  rw [abs_sub_le_iff]
  refine ⟨?_, ?_⟩
  · have ha : a₁ ≤ a₂ + max |a₁ - a₂| |b₁ - b₂| := by
      linarith [le_abs_self (a₁ - a₂), le_max_left |a₁ - a₂| |b₁ - b₂|]
    have hb : b₁ ≤ b₂ + max |a₁ - a₂| |b₁ - b₂| := by
      linarith [le_abs_self (b₁ - b₂), le_max_right |a₁ - a₂| |b₁ - b₂|]
    linarith [max_le_max ha hb, max_add_add_right a₂ b₂ (max |a₁ - a₂| |b₁ - b₂|)]
  · have ha : a₂ ≤ a₁ + max |a₁ - a₂| |b₁ - b₂| := by
      linarith [neg_le_abs (a₁ - a₂), le_max_left |a₁ - a₂| |b₁ - b₂|]
    have hb : b₂ ≤ b₁ + max |a₁ - a₂| |b₁ - b₂| := by
      linarith [neg_le_abs (b₁ - b₂), le_max_right |a₁ - a₂| |b₁ - b₂|]
    linarith [max_le_max ha hb, max_add_add_right a₁ b₁ (max |a₁ - a₂| |b₁ - b₂|)]

/-- Quantitative stability bound for `playClamp` under simultaneous perturbation of `x` and `w`. -/
theorem abs_playClamp_sub_le (γr γl : ℝ → ℝ) (x₁ x₂ w₁ w₂ : ℝ) :
    |playClamp γr γl x₁ w₁ - playClamp γr γl x₂ w₂| ≤
      max |w₁ - w₂| (max |γl x₁ - γl x₂| |γr x₁ - γr x₂|) := by
  calc
    |playClamp γr γl x₁ w₁ - playClamp γr γl x₂ w₂|
      ≤ max |γl x₁ - γl x₂| |max (γr x₁) w₁ - max (γr x₂) w₂| :=
        abs_min_sub_min_le _ _ _ _
    _ ≤ max |γl x₁ - γl x₂| (max |γr x₁ - γr x₂| |w₁ - w₂|) :=
        max_le_max_left _ (abs_max_sub_max_le _ _ _ _)
    _ = max |w₁ - w₂| (max |γl x₁ - γl x₂| |γr x₁ - γr x₂|) := by
        simp only [max_left_comm, max_comm]

/-- For monotone thresholds `γr ≤ γl`, clamping at an intermediate point `x₂ ∈ [x₁, x₃]` when
`w ∈ [γr x₁, γl x₁]` leaves `playClamp γr γl x₃ ...` unchanged. -/
theorem playClamp_comp_of_le {γr γl : ℝ → ℝ} (hγr : Monotone γr) (hγl : Monotone γl)
    (hγ : γr ≤ γl) {x₁ x₂ x₃ w : ℝ} (hx₁₂ : x₁ ≤ x₂) (hx₂₃ : x₂ ≤ x₃)
    (hw : w ∈ Set.Icc (γr x₁) (γl x₁)) :
    playClamp γr γl x₃ (playClamp γr γl x₂ w) = playClamp γr γl x₃ w := by
  have hw_le : max (γr x₂) w ≤ γl x₂ := max_le (hγ x₂) (hw.2.trans (hγl hx₁₂))
  have hr₂₃ : γr x₂ ≤ γr x₃ := hγr hx₂₃
  simp only [playClamp_apply, min_eq_right hw_le]
  rw [← max_assoc, max_eq_left hr₂₃]

/-- For monotone thresholds `γr ≤ γl`, clamping at an intermediate point `x₂ ∈ [x₃, x₁]` when
`w ∈ [γr x₁, γl x₁]` leaves `playClamp γr γl x₃ ...` unchanged. -/
theorem playClamp_comp_of_ge {γr γl : ℝ → ℝ} (hγr : Monotone γr) (hγl : Monotone γl)
    (hγ : γr ≤ γl) {x₁ x₂ x₃ w : ℝ} (hx₃₂ : x₃ ≤ x₂) (hx₂₁ : x₂ ≤ x₁)
    (hw : w ∈ Set.Icc (γr x₁) (γl x₁)) :
    playClamp γr γl x₃ (playClamp γr γl x₂ w) = playClamp γr γl x₃ w := by
  have hr₂_le : γr x₂ ≤ w := (hγr hx₂₁).trans hw.1
  simp only [playClamp_apply, max_eq_right hr₂_le]
  rcases le_total w (γl x₂) with hwl | hlw
  · rw [min_eq_right hwl]
  · have hl₃₂ : γl x₃ ≤ γl x₂ := hγl hx₃₂
    have hr₃₂ : γr x₃ ≤ γl x₂ := (hγ x₃).trans hl₃₂
    have hr₃w : γr x₃ ≤ w := hr₃₂.trans hlw
    rw [min_eq_left hlw, max_eq_right hr₃₂, min_eq_left hl₃₂,
      max_eq_right hr₃w, min_eq_left (hl₃₂.trans hlw)]

end PlayClamp

/-! ### 2. Local moduli of continuity -/

section Modulus

/-- The **local modulus of continuity** of `f : ℝ → ℝ` on `[-M, M]` at step `h`:
`sup {|f y₁ - f y₂| : y₁, y₂ ∈ [-M, M], |y₁ - y₂| ≤ h}`. -/
noncomputable def localModulus (f : ℝ → ℝ) (M h : ℝ) : ℝ :=
  sSup {d : ℝ | ∃ y₁ ∈ Set.Icc (-M) M, ∃ y₂ ∈ Set.Icc (-M) M,
    |y₁ - y₂| ≤ h ∧ d = |f y₁ - f y₂|}

/-- Definitional expansion of `PaperLib.Hysteresis.localModulus`. -/
theorem localModulus_def (f : ℝ → ℝ) (M h : ℝ) :
    localModulus f M h =
      sSup {d : ℝ | ∃ y₁ ∈ Set.Icc (-M) M, ∃ y₂ ∈ Set.Icc (-M) M,
        |y₁ - y₂| ≤ h ∧ d = |f y₁ - f y₂|} := by
  rfl

/-- `localModulus f M h` is always nonnegative. -/
theorem localModulus_nonneg (f : ℝ → ℝ) (M h : ℝ) : 0 ≤ localModulus f M h := by
  refine Real.sSup_nonneg ?_
  rintro d ⟨y₁, -, y₂, -, -, rfl⟩
  exact abs_nonneg _

private lemma continuousOn_abs_comp {f : ℝ → ℝ} {s : Set ℝ} (hf : ContinuousOn f s) :
    ContinuousOn (fun y ↦ |f y|) s := by
  have heq : (fun y ↦ |f y|) = fun y ↦ max (f y) (-f y) := by
    ext y
    rcases le_total (f y) 0 with hy | hy
    · simp [abs_of_nonpos hy, max_eq_right (by linarith : f y ≤ -f y)]
    · simp [abs_of_nonneg hy, max_eq_left (by linarith : -f y ≤ f y)]
  rw [heq]
  exact (continuous_id.max continuous_id.neg).comp_continuousOn hf

private lemma bddAbove_localModulusSet_of_continuousOn {f : ℝ → ℝ} {M : ℝ} (h : ℝ)
    (hf : ContinuousOn f (Set.Icc (-M) M)) :
    BddAbove {d : ℝ | ∃ y₁ ∈ Set.Icc (-M) M, ∃ y₂ ∈ Set.Icc (-M) M,
      |y₁ - y₂| ≤ h ∧ d = |f y₁ - f y₂|} := by
  obtain ⟨C, hC⟩ := isCompact_Icc.bddAbove_image (continuousOn_abs_comp hf)
  refine ⟨C + C, ?_⟩
  rintro d ⟨y₁, hy₁, y₂, hy₂, -, rfl⟩
  exact (abs_sub _ _).trans (add_le_add (hC ⟨y₁, hy₁, rfl⟩) (hC ⟨y₂, hy₂, rfl⟩))

private lemma localModulus_empty_of_lt_zero {f : ℝ → ℝ} {M h : ℝ} (h_neg : M < 0 ∨ h < 0) :
    localModulus f M h = 0 := by
  have h_empty : {d : ℝ | ∃ y₁ ∈ Set.Icc (-M) M, ∃ y₂ ∈ Set.Icc (-M) M,
      |y₁ - y₂| ≤ h ∧ d = |f y₁ - f y₂|} = ∅ := by
    ext d
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
    intro y₁ hy₁ y₂ _ hy _
    rcases h_neg with hM | hh
    · linarith [hy₁.1, hy₁.2]
    · linarith [abs_nonneg (y₁ - y₂)]
  rw [localModulus_def, h_empty, Real.sSup_empty]

/-- `localModulus f M` is monotone in the step size `h`. -/
theorem localModulus_mono_h (f : ℝ → ℝ) (M : ℝ) {h₁ h₂ : ℝ} (hh : h₁ ≤ h₂) :
    localModulus f M h₁ ≤ localModulus f M h₂ := by
  rcases lt_or_ge M 0 with hM | hM
  · rw [localModulus_empty_of_lt_zero (Or.inl hM)]
    exact localModulus_nonneg f M h₂
  · rcases lt_trichotomy h₁ 0 with hh₁ | rfl | hh₁
    · rw [localModulus_empty_of_lt_zero (Or.inr hh₁)]
      exact localModulus_nonneg f M h₂
    · have h_le0 : localModulus f M 0 ≤ 0 := by
        refine Real.sSup_le ?_ le_rfl
        rintro d ⟨y₁, -, y₂, -, hy, rfl⟩
        have hy0 : y₁ = y₂ := sub_eq_zero.mp (abs_nonpos_iff.mp hy)
        simp [hy0]
      exact h_le0.trans (localModulus_nonneg f M h₂)
    · let S₁ := {d : ℝ | ∃ y₁ ∈ Set.Icc (-M) M, ∃ y₂ ∈ Set.Icc (-M) M,
        |y₁ - y₂| ≤ h₁ ∧ d = |f y₁ - f y₂|}
      let S₂ := {d : ℝ | ∃ y₁ ∈ Set.Icc (-M) M, ∃ y₂ ∈ Set.Icc (-M) M,
        |y₁ - y₂| ≤ h₂ ∧ d = |f y₁ - f y₂|}
      change sSup S₁ ≤ sSup S₂
      by_cases hB₂ : BddAbove S₂
      · refine csSup_le_csSup hB₂ ?_ ?_
        · exact ⟨0, 0, ⟨neg_nonpos.mpr hM, hM⟩, 0, ⟨neg_nonpos.mpr hM, hM⟩,
            by simpa using hh₁.le, by simp⟩
        · rintro d ⟨y₁, hy₁, y₂, hy₂, hy, rfl⟩
          exact ⟨y₁, hy₁, y₂, hy₂, hy.trans hh, rfl⟩
      · rw [Real.sSup_of_not_bddAbove hB₂]
        by_cases hB₁ : BddAbove S₁
        · exfalso
          obtain ⟨B, hB⟩ := hB₁
          let B' : ℝ := max B 0
          let N : ℕ := Nat.ceil (2 * M / h₁) + 1
          have hN_pos : (0 : ℝ) < N := by positivity
          have hNh₁ : 2 * M < (N : ℝ) * h₁ := by
            have hceil : 2 * M / h₁ ≤ Nat.ceil (2 * M / h₁) := Nat.le_ceil _
            have hlt : 2 * M / h₁ < N := by
              push_cast [N]
              linarith
            exact (div_lt_iff₀ hh₁).mp hlt
          have h_chain : ∀ y₁ ∈ Set.Icc (-M) M, ∀ y₂ ∈ Set.Icc (-M) M,
              |f y₁ - f y₂| ≤ (N : ℝ) * B' := by
            intro y₁ hy₁ y₂ hy₂
            let z : ℕ → ℝ := fun i ↦ y₁ + ((i : ℝ) / (N : ℝ)) * (y₂ - y₁)
            have hz_mem : ∀ i ≤ N, z i ∈ Set.Icc (-M) M := by
              intro i hi
              have hi0 : 0 ≤ (i : ℝ) / (N : ℝ) := by positivity
              have hi1 : (i : ℝ) / (N : ℝ) ≤ 1 := (div_le_one hN_pos).mpr (by exact_mod_cast hi)
              constructor <;> dsimp [z] <;> nlinarith [hy₁.1, hy₁.2, hy₂.1, hy₂.2]
            have hz_step : ∀ i < N, |f (z i) - f (z (i + 1))| ≤ B' := by
              intro i hi
              have h_dist : |z i - z (i + 1)| ≤ h₁ := by
                have hdiff : z i - z (i + 1) = -(y₂ - y₁) / (N : ℝ) := by
                  dsimp [z]; push_cast; field_simp; ring
                rw [hdiff, abs_div, abs_neg, abs_of_pos hN_pos, div_le_iff₀ hN_pos]
                have hy_diff : |y₂ - y₁| ≤ 2 * M := by
                  rw [abs_sub_le_iff]
                  constructor <;> linarith [hy₁.1, hy₁.2, hy₂.1, hy₂.2]
                linarith
              exact (hB ⟨z i, hz_mem i hi.le, z (i + 1), hz_mem (i + 1) hi, h_dist, rfl⟩).trans
                (le_max_left _ _)
            have h_ind : ∀ k ≤ N, |f y₁ - f (z k)| ≤ (k : ℝ) * B' := by
              intro k hk
              induction k with
              | zero => simp [z]
              | succ k ih =>
                calc
                  |f y₁ - f (z (k + 1))|
                    ≤ |f y₁ - f (z k)| + |f (z k) - f (z (k + 1))| := abs_sub_le _ _ _
                  _ ≤ (k : ℝ) * B' + B' := add_le_add (ih (Nat.le_of_succ_le hk)) (hz_step k hk)
                  _ = ((k + 1 : ℕ) : ℝ) * B' := by push_cast; ring
            have hzN : z N = y₂ := by dsimp [z]; field_simp; ring
            simpa [hzN] using h_ind N le_rfl
          exact hB₂ ⟨(N : ℝ) * B', by
            rintro d ⟨y₁, hy₁, y₂, hy₂, -, rfl⟩
            exact h_chain y₁ hy₁ y₂ hy₂⟩
        · rw [Real.sSup_of_not_bddAbove hB₁]

/-- When `f` is continuous on `[-M₂, M₂]`, `localModulus f M h` is monotone in `M ≤ M₂`. -/
theorem localModulus_mono_M {f : ℝ → ℝ} {M₁ M₂ : ℝ} (hM : M₁ ≤ M₂) (h : ℝ)
    (hf : ContinuousOn f (Set.Icc (-M₂) M₂)) :
    localModulus f M₁ h ≤ localModulus f M₂ h := by
  rcases lt_or_ge M₁ 0 with hM₁ | hM₁
  · rw [localModulus_empty_of_lt_zero (Or.inl hM₁)]
    exact localModulus_nonneg f M₂ h
  · rcases lt_or_ge h 0 with hh | hh
    · rw [localModulus_empty_of_lt_zero (Or.inr hh)]
      exact localModulus_nonneg f M₂ h
    · refine csSup_le_csSup (bddAbove_localModulusSet_of_continuousOn h hf) ?_ ?_
      · exact ⟨0, 0, ⟨neg_nonpos.mpr hM₁, hM₁⟩, 0, ⟨neg_nonpos.mpr hM₁, hM₁⟩,
          by simpa using hh, by simp⟩
      · rintro d ⟨y₁, hy₁, y₂, hy₂, hy, rfl⟩
        exact ⟨y₁, Set.Icc_subset_Icc (neg_le_neg hM) hM hy₁,
          y₂, Set.Icc_subset_Icc (neg_le_neg hM) hM hy₂, hy, rfl⟩

/-- Pointwise difference bound via `localModulus` for `f` continuous on `[-M, M]`. -/
theorem abs_sub_le_localModulus {f : ℝ → ℝ} {M h : ℝ} (hf : ContinuousOn f (Set.Icc (-M) M))
    {y₁ y₂ : ℝ} (hy₁ : y₁ ∈ Set.Icc (-M) M) (hy₂ : y₂ ∈ Set.Icc (-M) M) (hy : |y₁ - y₂| ≤ h) :
    |f y₁ - f y₂| ≤ localModulus f M h :=
  le_csSup (bddAbove_localModulusSet_of_continuousOn h hf) ⟨y₁, hy₁, y₂, hy₂, hy, rfl⟩

/-- Linear modulus bound for a globally Lipschitz function. -/
theorem localModulus_le_mul_of_lipschitzWith {f : ℝ → ℝ} {L : ℝ≥0} (hf : LipschitzWith L f)
    {M h : ℝ} (hM : 0 ≤ M) (hh : 0 ≤ h) :
    localModulus f M h ≤ (L : ℝ) * h := by
  refine csSup_le ?_ ?_
  · exact ⟨0, 0, ⟨neg_nonpos.mpr hM, hM⟩, 0, ⟨neg_nonpos.mpr hM, hM⟩,
      by simpa using hh, by simp⟩
  · rintro d ⟨y₁, -, y₂, -, hy, rfl⟩
    have hdist : |f y₁ - f y₂| ≤ (L : ℝ) * |y₁ - y₂| := by
      simpa [Real.dist_eq] using hf.dist_le_mul y₁ y₂
    exact hdist.trans (mul_le_mul_of_nonneg_left hy L.coe_nonneg)

/-- For `f` continuous on `[-M, M]`, `localModulus f M h → 0` as `h → 0⁺`. -/
theorem tendsto_localModulus_zero {f : ℝ → ℝ} {M : ℝ}
    (hf : ContinuousOn f (Set.Icc (-M) M)) :
    Tendsto (localModulus f M) (𝓝[≥] 0) (𝓝 0) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  have huc : UniformContinuousOn f (Set.Icc (-M) M) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hf
  obtain ⟨δ, hδ, hδ_unif⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / 2) (half_pos hε)
  refine ⟨δ, hδ, fun h hh_nonneg hh_lt ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (localModulus_nonneg f M h)]
  have h_le : localModulus f M h ≤ ε / 2 := by
    refine Real.sSup_le ?_ (half_pos hε).le
    rintro d ⟨y₁, hy₁, y₂, hy₂, hy, rfl⟩
    have hdist_y : dist y₁ y₂ < δ := by
      rw [Real.dist_eq]
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hh_nonneg] at hh_lt
      exact hy.trans_lt hh_lt
    exact (hδ_unif y₁ hy₁ y₂ hy₂ hdist_y).le
  exact h_le.trans_lt (half_lt_self hε)

/-- Joint **play modulus** of threshold functions `γr, γl : ℝ → ℝ` on `[-M, M]` at step `h`:
`max (localModulus γl M h) (localModulus γr M h)`. -/
noncomputable def playModulus (γr γl : ℝ → ℝ) (M h : ℝ) : ℝ :=
  max (localModulus γl M h) (localModulus γr M h)

/-- Definitional expansion of `PaperLib.Hysteresis.playModulus`. -/
theorem playModulus_def (γr γl : ℝ → ℝ) (M h : ℝ) :
    playModulus γr γl M h = max (localModulus γl M h) (localModulus γr M h) := by
  rfl

/-- `playModulus γr γl M h` is always nonnegative. -/
theorem playModulus_nonneg (γr γl : ℝ → ℝ) (M h : ℝ) : 0 ≤ playModulus γr γl M h :=
  le_max_of_le_left (localModulus_nonneg γl M h)

/-- `playModulus γr γl M` is monotone in the step size `h`. -/
theorem playModulus_mono_h (γr γl : ℝ → ℝ) (M : ℝ) {h₁ h₂ : ℝ} (hh : h₁ ≤ h₂) :
    playModulus γr γl M h₁ ≤ playModulus γr γl M h₂ :=
  max_le_max (localModulus_mono_h γl M hh) (localModulus_mono_h γr M hh)

/-- When `γr` and `γl` are continuous on `[-M₂, M₂]`, `playModulus γr γl M h` is monotone in
`M ≤ M₂`. -/
theorem playModulus_mono_M {γr γl : ℝ → ℝ} {M₁ M₂ : ℝ} (hM : M₁ ≤ M₂) (h : ℝ)
    (hγr : ContinuousOn γr (Set.Icc (-M₂) M₂)) (hγl : ContinuousOn γl (Set.Icc (-M₂) M₂)) :
    playModulus γr γl M₁ h ≤ playModulus γr γl M₂ h :=
  max_le_max (localModulus_mono_M hM h hγl) (localModulus_mono_M hM h hγr)

/-- Bounds `|γl y₁ - γl y₂|` by `playModulus` for continuous thresholds. -/
theorem abs_sub_le_playModulus_left {γr γl : ℝ → ℝ} {M h : ℝ}
    (hγl : ContinuousOn γl (Set.Icc (-M) M))
    {y₁ y₂ : ℝ} (hy₁ : y₁ ∈ Set.Icc (-M) M) (hy₂ : y₂ ∈ Set.Icc (-M) M) (hy : |y₁ - y₂| ≤ h) :
    |γl y₁ - γl y₂| ≤ playModulus γr γl M h :=
  (abs_sub_le_localModulus hγl hy₁ hy₂ hy).trans (le_max_left _ _)

/-- Bounds `|γr y₁ - γr y₂|` by `playModulus` for continuous thresholds. -/
theorem abs_sub_le_playModulus_right {γr γl : ℝ → ℝ} {M h : ℝ}
    (hγr : ContinuousOn γr (Set.Icc (-M) M))
    {y₁ y₂ : ℝ} (hy₁ : y₁ ∈ Set.Icc (-M) M) (hy₂ : y₂ ∈ Set.Icc (-M) M) (hy : |y₁ - y₂| ≤ h) :
    |γr y₁ - γr y₂| ≤ playModulus γr γl M h :=
  (abs_sub_le_localModulus hγr hy₁ hy₂ hy).trans (le_max_right _ _)

/-- Bounds `max |γl y₁ - γl y₂| |γr y₁ - γr y₂|` by `playModulus` for continuous thresholds. -/
theorem max_abs_sub_le_playModulus {γr γl : ℝ → ℝ} {M h : ℝ}
    (hγr : ContinuousOn γr (Set.Icc (-M) M)) (hγl : ContinuousOn γl (Set.Icc (-M) M))
    {y₁ y₂ : ℝ} (hy₁ : y₁ ∈ Set.Icc (-M) M) (hy₂ : y₂ ∈ Set.Icc (-M) M) (hy : |y₁ - y₂| ≤ h) :
    max |γl y₁ - γl y₂| |γr y₁ - γr y₂| ≤ playModulus γr γl M h :=
  max_le (abs_sub_le_playModulus_left hγl hy₁ hy₂ hy)
    (abs_sub_le_playModulus_right hγr hy₁ hy₂ hy)

/-- Linear modulus bound for globally Lipschitz thresholds `γr, γl`. -/
theorem playModulus_le_mul_of_lipschitzWith {γr γl : ℝ → ℝ} {Lr Ll : ℝ≥0}
    (hγr : LipschitzWith Lr γr) (hγl : LipschitzWith Ll γl)
    {M h : ℝ} (hM : 0 ≤ M) (hh : 0 ≤ h) :
    playModulus γr γl M h ≤ ((max Ll Lr : ℝ≥0) : ℝ) * h := by
  refine max_le ?_ ?_
  · exact (localModulus_le_mul_of_lipschitzWith hγl hM hh).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast le_max_left Ll Lr) hh)
  · exact (localModulus_le_mul_of_lipschitzWith hγr hM hh).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast le_max_right Ll Lr) hh)

/-- For `γr, γl` continuous on `[-M, M]`, `playModulus γr γl M h → 0` as `h → 0⁺`. -/
theorem tendsto_playModulus_zero {γr γl : ℝ → ℝ} {M : ℝ}
    (hγr : ContinuousOn γr (Set.Icc (-M) M)) (hγl : ContinuousOn γl (Set.Icc (-M) M)) :
    Tendsto (playModulus γr γl M) (𝓝[≥] 0) (𝓝 0) := by
  change Tendsto (fun h ↦ max (localModulus γl M h) (localModulus γr M h)) (𝓝[≥] 0) (𝓝 0)
  simpa using (tendsto_localModulus_zero hγl).max (tendsto_localModulus_zero hγr)

end Modulus

/-! ### 3. Dyadic grid and piecewise-affine interpolation -/

section DyadicInterp

/-- The dyadic step size `2 ^ (-n : ℤ)` at refinement level `n : ℕ`. -/
noncomputable def dyadicStep (n : ℕ) : ℝ :=
  (2 : ℝ) ^ (-(n : ℤ))

/-- Definitional expansion of `PaperLib.Hysteresis.dyadicStep`. -/
theorem dyadicStep_def (n : ℕ) : dyadicStep n = (2 : ℝ) ^ (-(n : ℤ)) := by
  rfl

/-- `dyadicStep n` is strictly positive. -/
@[simp]
theorem dyadicStep_pos (n : ℕ) : 0 < dyadicStep n := by
  rw [dyadicStep_def]
  exact zpow_pos (by norm_num) _

/-- Multiplying `dyadicStep n` by `2 ^ n` gives `1`. -/
@[simp]
theorem dyadicStep_mul_pow (n : ℕ) : dyadicStep n * (2 : ℝ) ^ n = 1 := by
  rw [dyadicStep_def, zpow_neg, zpow_natCast, inv_mul_cancel₀ (by positivity)]

/-- Multiplying `2 ^ n` by `dyadicStep n` gives `1`. -/
@[simp]
theorem pow_mul_dyadicStep (n : ℕ) : (2 : ℝ) ^ n * dyadicStep n = 1 := by
  rw [mul_comm, dyadicStep_mul_pow]

/-- `dyadicStep n` is at most `1`. -/
theorem dyadicStep_le_one (n : ℕ) : dyadicStep n ≤ 1 := by
  rw [dyadicStep_def, zpow_neg, zpow_natCast]
  exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))

/-- The `k`-th dyadic grid node `k * 2 ^ (-n : ℤ)` at refinement level `n : ℕ`. -/
noncomputable def dyadicNode (n k : ℕ) : ℝ :=
  (k : ℝ) * dyadicStep n

/-- Definitional expansion of `PaperLib.Hysteresis.dyadicNode`. -/
theorem dyadicNode_def (n k : ℕ) : dyadicNode n k = (k : ℝ) * dyadicStep n := by
  rfl

/-- The initial dyadic node is `0`. -/
@[simp, grind =]
theorem dyadicNode_zero (n : ℕ) : dyadicNode n 0 = 0 := by
  simp [dyadicNode_def]

/-- Every dyadic node is nonnegative. -/
theorem dyadicNode_nonneg (n k : ℕ) : 0 ≤ dyadicNode n k :=
  mul_nonneg (Nat.cast_nonneg k) (dyadicStep_pos n).le

/-- Every positive-index dyadic node is strictly positive. -/
theorem dyadicNode_pos {n k : ℕ} (hk : 0 < k) : 0 < dyadicNode n k :=
  mul_pos (Nat.cast_pos.mpr hk) (dyadicStep_pos n)

/-- Stepping to the next dyadic node adds `dyadicStep n`. -/
theorem dyadicNode_add_one (n k : ℕ) : dyadicNode n (k + 1) = dyadicNode n k + dyadicStep n := by
  simp only [dyadicNode_def, Nat.cast_add, Nat.cast_one, add_mul, one_mul]

/-- Scaling the `k`-th dyadic node at level `n` by `2 ^ n` recovers `k`. -/
@[simp]
theorem dyadicNode_mul_pow (n k : ℕ) : dyadicNode n k * (2 : ℝ) ^ n = k := by
  rw [dyadicNode_def, mul_assoc, dyadicStep_mul_pow, mul_one]

/-- `dyadicNode n` is strictly monotone in the node index `k`. -/
theorem dyadicNode_strictMono (n : ℕ) : StrictMono (dyadicNode n) :=
  fun _ _ hjk ↦ mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hjk) (dyadicStep_pos n)

/-- `dyadicNode n` is monotone in the node index `k`. -/
theorem dyadicNode_mono (n : ℕ) : Monotone (dyadicNode n) :=
  (dyadicNode_strictMono n).monotone

/-- Refinement grid embedding: node `k * 2 ^ m` at level `n + m` equals node `k` at level `n`. -/
theorem dyadicNode_add_mul_pow (n m k : ℕ) :
    dyadicNode (n + m) (k * 2 ^ m) = dyadicNode n k := by
  simp only [dyadicNode_def, dyadicStep_def, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
    zpow_neg, zpow_natCast, pow_add]
  field_simp

private lemma dyadicNode_floor_le (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    dyadicNode n ⌊t * (2 : ℝ) ^ n⌋₊ ≤ t := by
  calc
    dyadicNode n ⌊t * (2 : ℝ) ^ n⌋₊ = (⌊t * (2 : ℝ) ^ n⌋₊ : ℝ) * dyadicStep n := rfl
    _ ≤ (t * (2 : ℝ) ^ n) * dyadicStep n :=
      mul_le_mul_of_nonneg_right (Nat.floor_le (mul_nonneg ht (by positivity)))
        (dyadicStep_pos n).le
    _ = t := by rw [mul_assoc, pow_mul_dyadicStep, mul_one]

private lemma lt_dyadicNode_floor_succ (n : ℕ) (t : ℝ) :
    t < dyadicNode n (⌊t * (2 : ℝ) ^ n⌋₊ + 1) := by
  calc
    t = (t * (2 : ℝ) ^ n) * dyadicStep n := by rw [mul_assoc, pow_mul_dyadicStep, mul_one]
    _ < ((⌊t * (2 : ℝ) ^ n⌋₊ + 1 : ℕ) : ℝ) * dyadicStep n :=
      mul_lt_mul_of_pos_right (by push_cast; exact Nat.lt_floor_add_one _) (dyadicStep_pos n)
    _ = dyadicNode n (⌊t * (2 : ℝ) ^ n⌋₊ + 1) := rfl

private lemma dyadicNode_floor_succ_le_of_eq {n k : ℕ} {t : ℝ} (hk : ⌊t * (2 : ℝ) ^ n⌋₊ = k) :
    t ≤ dyadicNode n (k + 1) := by
  simpa [hk] using (lt_dyadicNode_floor_succ n t).le

/-- Piecewise-affine dyadic interpolant of `u : ℝ → ℝ` at refinement level `n`, extended
constantly by `u 0` for `t ≤ 0`. -/
noncomputable def dyadicInterp (u : ℝ → ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  if t ≤ 0 then u 0
  else
    let k := Nat.floor (t * (2 : ℝ) ^ n)
    let θ := t * (2 : ℝ) ^ n - (k : ℝ)
    (1 - θ) * u (dyadicNode n k) + θ * u (dyadicNode n (k + 1))

/-- Definitional expansion of `PaperLib.Hysteresis.dyadicInterp`. -/
theorem dyadicInterp_def (u : ℝ → ℝ) (n : ℕ) (t : ℝ) :
    dyadicInterp u n t =
      if t ≤ 0 then u 0
      else
        let k := Nat.floor (t * (2 : ℝ) ^ n)
        let θ := t * (2 : ℝ) ^ n - (k : ℝ)
        (1 - θ) * u (dyadicNode n k) + θ * u (dyadicNode n (k + 1)) := by
  rfl

/-- For `t ≤ 0`, `dyadicInterp u n t` equals `u 0`. -/
theorem dyadicInterp_of_nonpos (u : ℝ → ℝ) (n : ℕ) {t : ℝ} (ht : t ≤ 0) :
    dyadicInterp u n t = u 0 := by
  simp only [dyadicInterp_def, ht, ↓reduceIte]

private lemma floor_mul_pow_eq_of_mem_Ico {n k : ℕ} {t : ℝ}
    (ht : t ∈ Set.Ico (dyadicNode n k) (dyadicNode n (k + 1))) :
    Nat.floor (t * (2 : ℝ) ^ n) = k := by
  rw [Nat.floor_eq_iff (mul_nonneg ((dyadicNode_nonneg n k).trans ht.1) (by positivity))]
  refine ⟨?_, ?_⟩
  · calc
      (k : ℝ) = dyadicNode n k * (2 : ℝ) ^ n := (dyadicNode_mul_pow n k).symm
      _ ≤ t * (2 : ℝ) ^ n := mul_le_mul_of_nonneg_right ht.1 (by positivity)
  · calc
      t * (2 : ℝ) ^ n < dyadicNode n (k + 1) * (2 : ℝ) ^ n :=
        mul_lt_mul_of_pos_right ht.2 (by positivity)
      _ = (k : ℝ) + 1 := by rw [dyadicNode_mul_pow]; push_cast; rfl

private lemma dyadicInterp_eq_on_Ico (u : ℝ → ℝ) {n k : ℕ} {t : ℝ}
    (ht : t ∈ Set.Ico (dyadicNode n k) (dyadicNode n (k + 1))) :
    dyadicInterp u n t =
      (1 - (t * (2 : ℝ) ^ n - (k : ℝ))) * u (dyadicNode n k) +
        (t * (2 : ℝ) ^ n - (k : ℝ)) * u (dyadicNode n (k + 1)) := by
  rcases eq_or_lt_of_le ((dyadicNode_nonneg n k).trans ht.1) with ht0 | ht0
  · have hk0 : k = 0 := by
      by_contra hne
      exact (ht0 ▸ ht.1).not_gt (dyadicNode_pos (Nat.pos_of_ne_zero hne))
    subst hk0
    rw [← ht0, dyadicInterp_of_nonpos u n le_rfl]
    simp
  · simp only [dyadicInterp_def, not_le.mpr ht0, ↓reduceIte, floor_mul_pow_eq_of_mem_Ico ht]

/-- `dyadicInterp u n` agrees with `u` at every dyadic node. -/
@[simp, grind =]
theorem dyadicInterp_node (u : ℝ → ℝ) (n k : ℕ) :
    dyadicInterp u n (dyadicNode n k) = u (dyadicNode n k) := by
  have ht : dyadicNode n k ∈ Set.Ico (dyadicNode n k) (dyadicNode n (k + 1)) :=
    ⟨le_rfl, dyadicNode_strictMono n (Nat.lt_succ_self k)⟩
  rw [dyadicInterp_eq_on_Ico u ht, dyadicNode_mul_pow]
  ring

private lemma dyadicInterp_eq_on_Ioc (u : ℝ → ℝ) {n k : ℕ} {t : ℝ}
    (ht : t ∈ Set.Ioc (dyadicNode n k) (dyadicNode n (k + 1))) :
    dyadicInterp u n t =
      (1 - (t * (2 : ℝ) ^ n - (k : ℝ))) * u (dyadicNode n k) +
        (t * (2 : ℝ) ^ n - (k : ℝ)) * u (dyadicNode n (k + 1)) := by
  rcases eq_or_lt_of_le ht.2 with rfl | hlt
  · rw [dyadicInterp_node, dyadicNode_mul_pow]
    push_cast
    ring
  · exact dyadicInterp_eq_on_Ico u ⟨ht.1.le, hlt⟩

private lemma dyadicInterp_eq_on_Icc (u : ℝ → ℝ) {n k : ℕ} {t : ℝ}
    (ht : t ∈ Set.Icc (dyadicNode n k) (dyadicNode n (k + 1))) :
    dyadicInterp u n t =
      (1 - (t * (2 : ℝ) ^ n - (k : ℝ))) * u (dyadicNode n k) +
        (t * (2 : ℝ) ^ n - (k : ℝ)) * u (dyadicNode n (k + 1)) := by
  rcases eq_or_lt_of_le ht.1 with rfl | hlt
  · rw [dyadicInterp_node, dyadicNode_mul_pow]
    ring
  · exact dyadicInterp_eq_on_Ioc u ⟨hlt, ht.2⟩

/-- `dyadicInterp u n t` lies in the unordered closed interval between the adjacent node values
`u (dyadicNode n ⌊t * 2^n⌋₊)` and `u (dyadicNode n (⌊t * 2^n⌋₊ + 1))`. -/
theorem dyadicInterp_mem_uIcc (u : ℝ → ℝ) (n : ℕ) (t : ℝ) :
    dyadicInterp u n t ∈
      Set.uIcc (u (dyadicNode n ⌊t * (2 : ℝ) ^ n⌋₊))
        (u (dyadicNode n (⌊t * (2 : ℝ) ^ n⌋₊ + 1))) := by
  rcases le_or_gt t 0 with ht | ht
  · have hfl : ⌊t * (2 : ℝ) ^ n⌋₊ = 0 :=
      Nat.floor_of_nonpos (mul_nonpos_of_nonpos_of_nonneg ht (by positivity))
    rw [dyadicInterp_of_nonpos u n ht, hfl, dyadicNode_zero]
    exact Set.left_mem_uIcc
  · simp only [dyadicInterp_def, not_le.mpr ht, ↓reduceIte]
    set k := ⌊t * (2 : ℝ) ^ n⌋₊
    set θ := t * (2 : ℝ) ^ n - (k : ℝ)
    have ht_nonneg : 0 ≤ t * (2 : ℝ) ^ n := mul_nonneg ht.le (by positivity)
    have hθ0 : 0 ≤ θ := sub_nonneg.mpr (Nat.floor_le ht_nonneg)
    have hθ1 : θ ≤ 1 := by
      have hlt := Nat.lt_floor_add_one (t * (2 : ℝ) ^ n)
      dsimp [θ, k]
      linarith
    have h1θ : 0 ≤ 1 - θ := sub_nonneg.mpr hθ1
    change _ ∈ Set.Icc (min _ _) (max _ _)
    constructor <;> nlinarith [min_le_left (u (dyadicNode n k)) (u (dyadicNode n (k + 1))),
      min_le_right (u (dyadicNode n k)) (u (dyadicNode n (k + 1))),
      le_max_left (u (dyadicNode n k)) (u (dyadicNode n (k + 1))),
      le_max_right (u (dyadicNode n k)) (u (dyadicNode n (k + 1)))]

private lemma continuous_of_dyadic_pieces {n : ℕ} {F : ℝ → ℝ} {c₀ : ℝ} {g : ℕ → ℝ → ℝ}
    (hg : ∀ k, Continuous (g k)) (h_nonpos : ∀ t ≤ 0, F t = c₀)
    (h_Ico : ∀ k, Set.EqOn F (g k) (Set.Ico (dyadicNode n k) (dyadicNode n (k + 1))))
    (h_right : ∀ k, F (dyadicNode n (k + 1)) = g k (dyadicNode n (k + 1))) :
    Continuous F := by
  have h_Ioc : ∀ k, Set.EqOn F (g k) (Set.Ioc (dyadicNode n k) (dyadicNode n (k + 1))) := by
    intro k t ht
    rcases eq_or_lt_of_le ht.2 with rfl | hlt
    · exact h_right k
    · exact h_Ico k ⟨ht.1.le, hlt⟩
  rw [continuous_iff_continuousAt]
  intro t₀
  rcases lt_or_ge t₀ 0 with ht₀ | ht₀
  · have h_ev : F =ᶠ[𝓝 t₀] fun _ ↦ c₀ := by
      filter_upwards [Iio_mem_nhds ht₀] with t ht
      exact h_nonpos t ht.le
    exact continuousAt_const.congr h_ev.symm
  · rw [continuousAt_iff_continuous_left_right]
    constructor
    · rcases eq_or_lt_of_le ht₀ with rfl | ht₀_pos
      · have h_ev : F =ᶠ[𝓝[≤] 0] fun _ ↦ c₀ := by
          filter_upwards [self_mem_nhdsWithin] with t ht
          exact h_nonpos t ht
        exact continuousWithinAt_const.congr_of_eventuallyEq h_ev (h_nonpos 0 le_rfl)
      · set k := Nat.floor (t₀ * (2 : ℝ) ^ n)
        have hk_le : (k : ℝ) ≤ t₀ * (2 : ℝ) ^ n := Nat.floor_le (by positivity)
        rcases eq_or_lt_of_le hk_le with hk_eq | hk_lt
        · have hk_pos : 0 < k := by
            by_contra hk0
            have h0 : k = 0 := Nat.eq_zero_of_not_pos hk0
            have hmul0 : t₀ * (2 : ℝ) ^ n = 0 := by simpa [h0] using hk_eq.symm
            rcases mul_eq_zero.mp hmul0 with rfl | hpow
            · exact ht₀_pos.false
            · exact (by positivity : (0 : ℝ) < (2 : ℝ) ^ n).ne' hpow
          obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hk_pos.ne'
          have ht₀_eq : t₀ = dyadicNode n (m + 1) := by
            have h1 : t₀ * (2 : ℝ) ^ n = ((m + 1 : ℕ) : ℝ) := by simpa [hm] using hk_eq.symm
            calc
              t₀ = (t₀ * (2 : ℝ) ^ n) * dyadicStep n := by
                rw [mul_assoc, pow_mul_dyadicStep, mul_one]
              _ = dyadicNode n (m + 1) := by rw [h1, dyadicNode_def]
          have h_mem : Set.Ioc (dyadicNode n m) (dyadicNode n (m + 1)) ∈ 𝓝[≤] t₀ := by
            rw [ht₀_eq]
            exact Ioc_mem_nhdsLE (dyadicNode_strictMono n (Nat.lt_succ_self m))
          have h_ev : F =ᶠ[𝓝[≤] t₀] g m := by
            filter_upwards [h_mem] with t ht
            exact h_Ioc m ht
          exact (hg m).continuousWithinAt.congr_of_eventuallyEq h_ev
            (h_Ioc m (by rw [ht₀_eq]; exact ⟨dyadicNode_strictMono n (Nat.lt_succ_self m), le_rfl⟩))
        · have h_lo : dyadicNode n k < t₀ := by
            calc
              dyadicNode n k = (k : ℝ) * dyadicStep n := rfl
              _ < (t₀ * (2 : ℝ) ^ n) * dyadicStep n :=
                mul_lt_mul_of_pos_right hk_lt (dyadicStep_pos n)
              _ = t₀ := by rw [mul_assoc, pow_mul_dyadicStep, mul_one]
          have h_hi : t₀ < dyadicNode n (k + 1) := lt_dyadicNode_floor_succ n t₀
          have h_ev : F =ᶠ[𝓝[≤] t₀] g k := by
            filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds h_lo h_hi)] with t ht
            exact h_Ico k ⟨ht.1.le, ht.2⟩
          exact (hg k).continuousWithinAt.congr_of_eventuallyEq h_ev (h_Ico k ⟨h_lo.le, h_hi⟩)
    · set k := Nat.floor (t₀ * (2 : ℝ) ^ n)
      have h_lo : dyadicNode n k ≤ t₀ := dyadicNode_floor_le n ht₀
      have h_hi : t₀ < dyadicNode n (k + 1) := lt_dyadicNode_floor_succ n t₀
      have h_ev : F =ᶠ[𝓝[≥] t₀] g k := by
        filter_upwards [Ico_mem_nhdsGE h_hi] with t ht
        exact h_Ico k ⟨h_lo.trans ht.1, ht.2⟩
      exact (hg k).continuousWithinAt.congr_of_eventuallyEq h_ev (h_Ico k ⟨h_lo, h_hi⟩)

/-- For any input `u : ℝ → ℝ` and refinement level `n`, `dyadicInterp u n` is continuous on `ℝ`. -/
theorem continuous_dyadicInterp (u : ℝ → ℝ) (n : ℕ) : Continuous (dyadicInterp u n) := by
  refine continuous_of_dyadic_pieces (n := n) (c₀ := u 0)
    (g := fun k t ↦ (1 - (t * (2 : ℝ) ^ n - (k : ℝ))) * u (dyadicNode n k) +
      (t * (2 : ℝ) ^ n - (k : ℝ)) * u (dyadicNode n (k + 1)))
    (fun k ↦ by fun_prop) (fun t ht ↦ dyadicInterp_of_nonpos u n ht)
    (fun k t ht ↦ dyadicInterp_eq_on_Ico u ht) (fun k ↦ ?_)
  rw [dyadicInterp_node, dyadicNode_mul_pow]
  push_cast
  ring

/-- Dyadic refinement invariance for `dyadicInterp`: interpolating `dyadicInterp u n` at level
`n + m` reproduces `dyadicInterp u n` identically. -/
theorem dyadicInterp_dyadicInterp (u : ℝ → ℝ) (n m : ℕ) (t : ℝ) :
    dyadicInterp (dyadicInterp u n) (n + m) t = dyadicInterp u n t := by
  rcases le_or_gt t 0 with ht | ht
  · rw [dyadicInterp_of_nonpos _ (n + m) ht, dyadicInterp_of_nonpos u n ht,
      dyadicInterp_of_nonpos u n le_rfl]
  · set k := Nat.floor (t * (2 : ℝ) ^ n)
    set j := Nat.floor (t * (2 : ℝ) ^ (n + m))
    have hkm_le : ((k * 2 ^ m : ℕ) : ℝ) ≤ t * (2 : ℝ) ^ (n + m) := by
      have hk_le : (k : ℝ) ≤ t * (2 : ℝ) ^ n := Nat.floor_le (by positivity)
      push_cast [pow_add]
      nlinarith [show (0 : ℝ) < (2 : ℝ) ^ m by positivity]
    have hkm_lt : t * (2 : ℝ) ^ (n + m) < (((k + 1) * 2 ^ m : ℕ) : ℝ) := by
      have hk_lt : t * (2 : ℝ) ^ n < (k : ℝ) + 1 := Nat.lt_floor_add_one _
      push_cast [pow_add]
      nlinarith [show (0 : ℝ) < (2 : ℝ) ^ m by positivity]
    have hj_ge : k * 2 ^ m ≤ j := Nat.le_floor hkm_le
    have hj_lt : j < (k + 1) * 2 ^ m := (Nat.floor_lt (by positivity)).mpr hkm_lt
    have hx₀_ge : dyadicNode n k ≤ dyadicNode (n + m) j := by
      rw [← dyadicNode_add_mul_pow n m k]
      exact dyadicNode_mono (n + m) hj_ge
    have hx₁_le : dyadicNode (n + m) (j + 1) ≤ dyadicNode n (k + 1) := by
      rw [← dyadicNode_add_mul_pow n m (k + 1)]
      exact dyadicNode_mono (n + m) hj_lt
    have hx₀_lt_hx₁ : dyadicNode (n + m) j < dyadicNode (n + m) (j + 1) :=
      dyadicNode_strictMono (n + m) (Nat.lt_succ_self j)
    have hx₀_mem : dyadicNode (n + m) j ∈ Set.Icc (dyadicNode n k) (dyadicNode n (k + 1)) :=
      ⟨hx₀_ge, hx₀_lt_hx₁.le.trans hx₁_le⟩
    have hx₁_mem : dyadicNode (n + m) (j + 1) ∈
        Set.Icc (dyadicNode n k) (dyadicNode n (k + 1)) :=
      ⟨hx₀_ge.trans hx₀_lt_hx₁.le, hx₁_le⟩
    have ht_mem_j : t ∈ Set.Ico (dyadicNode (n + m) j) (dyadicNode (n + m) (j + 1)) :=
      ⟨dyadicNode_floor_le (n + m) ht.le, lt_dyadicNode_floor_succ (n + m) t⟩
    have ht_mem_k : t ∈ Set.Icc (dyadicNode n k) (dyadicNode n (k + 1)) :=
      ⟨hx₀_ge.trans ht_mem_j.1, ht_mem_j.2.le.trans hx₁_le⟩
    rw [dyadicInterp_eq_on_Ico (dyadicInterp u n) ht_mem_j,
      dyadicInterp_eq_on_Icc u hx₀_mem, dyadicInterp_eq_on_Icc u hx₁_mem,
      dyadicInterp_eq_on_Icc u ht_mem_k]
    generalize u (dyadicNode n k) = a
    generalize u (dyadicNode n (k + 1)) = b
    simp only [dyadicNode_def, dyadicStep_def, zpow_neg, zpow_natCast, pow_add]
    push_cast
    field_simp
    ring

/-- Piecewise-affine dyadic interpolants `dyadicInterp u` converge uniformly on `[0, T]` to `u`
whenever `u` is continuous on `[0, T']` for some `T' > T`. -/
theorem tendstoUniformlyOn_dyadicInterp {u : ℝ → ℝ} {T T' : ℝ} (hTT' : T < T')
    (hu : ContinuousOn u (Set.Icc 0 T')) :
    TendstoUniformlyOn (dyadicInterp u) u atTop (Set.Icc 0 T) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have huc : UniformContinuousOn u (Set.Icc 0 T') :=
    isCompact_Icc.uniformContinuousOn_of_continuous hu
  obtain ⟨δ, hδ, hδ_unif⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / 2) (half_pos hε)
  have hmin_pos : 0 < min δ (T' - T) := lt_min hδ (sub_pos.mpr hTT')
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hmin_pos (by norm_num : (1 / 2 : ℝ) < 1)
  rw [eventually_atTop]
  refine ⟨N, fun n hn t ht ↦ ?_⟩
  have hstep_le : dyadicStep n ≤ dyadicStep N := by
    rw [dyadicStep_def, dyadicStep_def, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
    exact inv_anti₀ (by positivity) (pow_right_mono₀ (by norm_num) hn)
  have hstep_N : dyadicStep N < min δ (T' - T) := by
    simpa [dyadicStep_def, zpow_neg, zpow_natCast, one_div, inv_pow] using hN
  have hstep_lt : dyadicStep n < min δ (T' - T) := hstep_le.trans_lt hstep_N
  have hstep_δ : dyadicStep n < δ := hstep_lt.trans_le (min_le_left _ _)
  have hstep_TT' : dyadicStep n < T' - T := hstep_lt.trans_le (min_le_right _ _)
  set k := Nat.floor (t * (2 : ℝ) ^ n)
  have hk_le : dyadicNode n k ≤ t := dyadicNode_floor_le n ht.1
  have ht_lt : t < dyadicNode n (k + 1) := lt_dyadicNode_floor_succ n t
  have hk_mem : dyadicNode n k ∈ Set.Icc 0 T' :=
    ⟨dyadicNode_nonneg n k, hk_le.trans (ht.2.trans hTT'.le)⟩
  have hk1_mem : dyadicNode n (k + 1) ∈ Set.Icc 0 T' := by
    refine ⟨dyadicNode_nonneg n (k + 1), ?_⟩
    rw [dyadicNode_add_one]
    linarith [ht.2]
  have ht_mem : t ∈ Set.Icc 0 T' := ⟨ht.1, ht.2.trans hTT'.le⟩
  have hdist_k : dist t (dyadicNode n k) < δ := by
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hk_le)]
    exact (by linarith [dyadicNode_add_one n k] : t - dyadicNode n k < dyadicStep n).trans hstep_δ
  have hdist_k1 : dist t (dyadicNode n (k + 1)) < δ := by
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr ht_lt.le)]
    exact (by linarith [dyadicNode_add_one n k] :
      dyadicNode n (k + 1) - t ≤ dyadicStep n).trans_lt hstep_δ
  have hu_k : dist (u t) (u (dyadicNode n k)) < ε / 2 := hδ_unif t ht_mem _ hk_mem hdist_k
  have hu_k1 : dist (u t) (u (dyadicNode n (k + 1))) < ε / 2 :=
    hδ_unif t ht_mem _ hk1_mem hdist_k1
  have hmem := dyadicInterp_mem_uIcc u n t
  change dyadicInterp u n t ∈ Set.Icc (min _ _) (max _ _) at hmem
  rw [Real.dist_eq] at hu_k hu_k1 ⊢
  rw [abs_sub_lt_iff] at hu_k hu_k1 ⊢
  have h_lo : u t - ε / 2 < min (u (dyadicNode n k)) (u (dyadicNode n (k + 1))) :=
    lt_min (by linarith [hu_k.2]) (by linarith [hu_k1.2])
  have h_hi : max (u (dyadicNode n k)) (u (dyadicNode n (k + 1))) < u t + ε / 2 :=
    max_lt (by linarith [hu_k.1]) (by linarith [hu_k1.1])
  constructor <;> linarith [hmem.1, hmem.2]

/-- Variant of `tendstoUniformlyOn_dyadicInterp` when `u` is continuous on `[0, ∞)`. -/
theorem tendstoUniformlyOn_dyadicInterp_of_continuousOn_Ici {u : ℝ → ℝ} (T : ℝ)
    (hu : ContinuousOn u (Set.Ici 0)) :
    TendstoUniformlyOn (dyadicInterp u) u atTop (Set.Icc 0 T) :=
  tendstoUniformlyOn_dyadicInterp (lt_add_one T) (hu.mono Set.Icc_subset_Ici_self)

end DyadicInterp

/-! ### 4. Discrete dyadic play scheme -/

section PlayDyadic

/-- Discrete dyadic play states at grid nodes `dyadicNode n k`, defined recursively by clamping
onto `[γr (u (dyadicNode n k)), γl (u (dyadicNode n k))]`. -/
noncomputable def playDyadicNodes (γr γl u : ℝ → ℝ) (w₀ : ℝ) (n : ℕ) : ℕ → ℝ
  | 0 => playClamp γr γl (u 0) w₀
  | k + 1 => playClamp γr γl (u (dyadicNode n (k + 1))) (playDyadicNodes γr γl u w₀ n k)

/-- Initial discrete dyadic play node state. -/
@[simp, grind =]
theorem playDyadicNodes_zero (γr γl u : ℝ → ℝ) (w₀ : ℝ) (n : ℕ) :
    playDyadicNodes γr γl u w₀ n 0 = playClamp γr γl (u 0) w₀ := by
  rfl

/-- Successor recurrence for discrete dyadic play node states. -/
@[simp, grind =]
theorem playDyadicNodes_succ (γr γl u : ℝ → ℝ) (w₀ : ℝ) (n k : ℕ) :
    playDyadicNodes γr γl u w₀ n (k + 1) =
      playClamp γr γl (u (dyadicNode n (k + 1))) (playDyadicNodes γr γl u w₀ n k) := by
  rfl

/-- When `γr ≤ γl`, every discrete node state `playDyadicNodes γr γl u w₀ n k` lies in
`[γr (u (dyadicNode n k)), γl (u (dyadicNode n k))]`. -/
theorem mem_Icc_playDyadicNodes {γr γl : ℝ → ℝ} (hγ : γr ≤ γl) (u : ℝ → ℝ) (w₀ : ℝ)
    (n k : ℕ) :
    playDyadicNodes γr γl u w₀ n k ∈
      Set.Icc (γr (u (dyadicNode n k))) (γl (u (dyadicNode n k))) := by
  cases k with
  | zero =>
    simpa [dyadicNode_zero] using mem_Icc_playClamp (w := w₀) (hγ (u 0))
  | succ k =>
    exact mem_Icc_playClamp (hγ (u (dyadicNode n (k + 1))))

/-- Discrete dyadic play approximation at refinement level `n`, obtained by clamping along the
piecewise-affine interpolant `dyadicInterp u n` from the node state `playDyadicNodes`. -/
noncomputable def playDyadic (γr γl u : ℝ → ℝ) (w₀ : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  if t ≤ 0 then playDyadicNodes γr γl u w₀ n 0
  else
    playClamp γr γl (dyadicInterp u n t)
      (playDyadicNodes γr γl u w₀ n (Nat.floor (t * (2 : ℝ) ^ n)))

/-- Definitional expansion of `PaperLib.Hysteresis.playDyadic`. -/
theorem playDyadic_def (γr γl u : ℝ → ℝ) (w₀ : ℝ) (n : ℕ) (t : ℝ) :
    playDyadic γr γl u w₀ n t =
      if t ≤ 0 then playDyadicNodes γr γl u w₀ n 0
      else
        playClamp γr γl (dyadicInterp u n t)
          (playDyadicNodes γr γl u w₀ n (Nat.floor (t * (2 : ℝ) ^ n))) := by
  rfl

/-- For `t ≤ 0`, `playDyadic γr γl u w₀ n t` equals the initial node state. -/
theorem playDyadic_of_nonpos (γr γl u : ℝ → ℝ) (w₀ : ℝ) (n : ℕ) {t : ℝ} (ht : t ≤ 0) :
    playDyadic γr γl u w₀ n t = playDyadicNodes γr γl u w₀ n 0 := by
  simp only [playDyadic_def, ht, ↓reduceIte]

private lemma playDyadic_eq_on_Ico (γr γl u : ℝ → ℝ) (w₀ : ℝ) {n k : ℕ} {t : ℝ}
    (ht : t ∈ Set.Ico (dyadicNode n k) (dyadicNode n (k + 1))) :
    playDyadic γr γl u w₀ n t =
      playClamp γr γl (dyadicInterp u n t) (playDyadicNodes γr γl u w₀ n k) := by
  rcases eq_or_lt_of_le ((dyadicNode_nonneg n k).trans ht.1) with ht0 | ht0
  · have hk0 : k = 0 := by
      by_contra hne
      exact (ht0 ▸ ht.1).not_gt (dyadicNode_pos (Nat.pos_of_ne_zero hne))
    subst hk0
    rw [← ht0, playDyadic_of_nonpos γr γl u w₀ n le_rfl, dyadicInterp_of_nonpos u n le_rfl,
      playDyadicNodes_zero, playClamp_idem]
  · simp only [playDyadic_def, not_le.mpr ht0, ↓reduceIte, floor_mul_pow_eq_of_mem_Ico ht]

/-- At every dyadic grid node, `playDyadic` agrees with `playDyadicNodes`. -/
@[simp, grind =]
theorem playDyadic_node (γr γl u : ℝ → ℝ) (w₀ : ℝ) (n k : ℕ) :
    playDyadic γr γl u w₀ n (dyadicNode n k) = playDyadicNodes γr γl u w₀ n k := by
  cases k with
  | zero =>
    rw [dyadicNode_zero, playDyadic_of_nonpos γr γl u w₀ n le_rfl]
  | succ k =>
    have ht : dyadicNode n (k + 1) ∈
        Set.Ico (dyadicNode n (k + 1)) (dyadicNode n (k + 2)) :=
      ⟨le_rfl, dyadicNode_strictMono n (Nat.lt_succ_self (k + 1))⟩
    rw [playDyadic_eq_on_Ico γr γl u w₀ ht, dyadicInterp_node, playDyadicNodes_succ,
      playClamp_idem]

/-- When `γr ≤ γl`, `playDyadic γr γl u w₀ n t` belongs to the threshold interval at
`dyadicInterp u n t`. -/
theorem mem_Icc_playDyadic {γr γl : ℝ → ℝ} (hγ : γr ≤ γl) (u : ℝ → ℝ) (w₀ : ℝ)
    (n : ℕ) (t : ℝ) :
    playDyadic γr γl u w₀ n t ∈
      Set.Icc (γr (dyadicInterp u n t)) (γl (dyadicInterp u n t)) := by
  rcases le_or_gt t 0 with ht | ht
  · rw [playDyadic_of_nonpos γr γl u w₀ n ht, dyadicInterp_of_nonpos u n ht,
      playDyadicNodes_zero]
    exact mem_Icc_playClamp (hγ (u 0))
  · simp only [playDyadic_def, not_le.mpr ht, ↓reduceIte]
    exact mem_Icc_playClamp (hγ (dyadicInterp u n t))

/-- When `γr` and `γl` are continuous, `playDyadic γr γl u w₀ n` is continuous on `ℝ` for every
`u : ℝ → ℝ`, `w₀ : ℝ`, and `n : ℕ`. -/
theorem continuous_playDyadic {γr γl : ℝ → ℝ} (hγr : Continuous γr) (hγl : Continuous γl)
    (u : ℝ → ℝ) (w₀ : ℝ) (n : ℕ) :
    Continuous (playDyadic γr γl u w₀ n) := by
  refine continuous_of_dyadic_pieces (n := n) (c₀ := playDyadicNodes γr γl u w₀ n 0)
    (g := fun k t ↦ playClamp γr γl (dyadicInterp u n t) (playDyadicNodes γr γl u w₀ n k))
    (fun k ↦ by
      simp only [playClamp_apply]
      exact (hγl.comp (continuous_dyadicInterp u n)).min
        ((hγr.comp (continuous_dyadicInterp u n)).max continuous_const))
    (fun t ht ↦ playDyadic_of_nonpos γr γl u w₀ n ht)
    (fun k t ht ↦ playDyadic_eq_on_Ico γr γl u w₀ ht) (fun k ↦ ?_)
  rw [playDyadic_node, dyadicInterp_node, playDyadicNodes_succ]

private lemma dyadicInterp_mono_on_segment (u : ℝ → ℝ) {n k : ℕ} {x y : ℝ}
    (hx : x ∈ Set.Icc (dyadicNode n k) (dyadicNode n (k + 1)))
    (hy : y ∈ Set.Icc (dyadicNode n k) (dyadicNode n (k + 1))) (hxy : x ≤ y) :
    (u (dyadicNode n k) ≤ u (dyadicNode n (k + 1)) →
      dyadicInterp u n x ≤ dyadicInterp u n y) ∧
    (u (dyadicNode n (k + 1)) ≤ u (dyadicNode n k) →
      dyadicInterp u n y ≤ dyadicInterp u n x) := by
  rw [dyadicInterp_eq_on_Icc u hx, dyadicInterp_eq_on_Icc u hy]
  have hdiff :
      ((1 - (y * (2 : ℝ) ^ n - (k : ℝ))) * u (dyadicNode n k) +
          (y * (2 : ℝ) ^ n - (k : ℝ)) * u (dyadicNode n (k + 1))) -
        ((1 - (x * (2 : ℝ) ^ n - (k : ℝ))) * u (dyadicNode n k) +
          (x * (2 : ℝ) ^ n - (k : ℝ)) * u (dyadicNode n (k + 1))) =
        (y - x) * (2 : ℝ) ^ n * (u (dyadicNode n (k + 1)) - u (dyadicNode n k)) := by
    ring
  have hnonneg : 0 ≤ (y - x) * (2 : ℝ) ^ n := mul_nonneg (sub_nonneg.mpr hxy) (by positivity)
  exact ⟨fun hab ↦ by linarith [mul_nonneg hnonneg (sub_nonneg.mpr hab)],
    fun hba ↦ by linarith [mul_nonpos_of_nonneg_of_nonpos hnonneg (sub_nonpos.mpr hba)]⟩

private lemma playClamp_comp_on_dyadic_segment {γr γl : ℝ → ℝ} (hγr : Monotone γr)
    (hγl : Monotone γl) (hγ : γr ≤ γl) (u : ℝ → ℝ) {n k : ℕ} {z₁ z₂ z₃ w : ℝ}
    (hz₁ : z₁ ∈ Set.Icc (dyadicNode n k) (dyadicNode n (k + 1)))
    (hz₂ : z₂ ∈ Set.Icc (dyadicNode n k) (dyadicNode n (k + 1)))
    (hz₃ : z₃ ∈ Set.Icc (dyadicNode n k) (dyadicNode n (k + 1)))
    (hz₁₂ : z₁ ≤ z₂) (hz₂₃ : z₂ ≤ z₃)
    (hw : w ∈ Set.Icc (γr (dyadicInterp u n z₁)) (γl (dyadicInterp u n z₁))) :
    playClamp γr γl (dyadicInterp u n z₃) (playClamp γr γl (dyadicInterp u n z₂) w) =
      playClamp γr γl (dyadicInterp u n z₃) w := by
  rcases le_total (u (dyadicNode n k)) (u (dyadicNode n (k + 1))) with hab | hba
  · exact playClamp_comp_of_le hγr hγl hγ
      ((dyadicInterp_mono_on_segment u hz₁ hz₂ hz₁₂).1 hab)
      ((dyadicInterp_mono_on_segment u hz₂ hz₃ hz₂₃).1 hab) hw
  · exact playClamp_comp_of_ge hγr hγl hγ
      ((dyadicInterp_mono_on_segment u hz₂ hz₃ hz₂₃).2 hba)
      ((dyadicInterp_mono_on_segment u hz₁ hz₂ hz₁₂).2 hba) hw

private lemma playDyadicNodes_refinement_step {γr γl : ℝ → ℝ} (hγr : Monotone γr)
    (hγl : Monotone γl) (hγ : γr ≤ γl) (u : ℝ → ℝ) (w₀ : ℝ) (n m : ℕ) :
    ∀ k : ℕ, ∀ r ≤ 2 ^ m,
      playDyadicNodes γr γl (dyadicInterp u n) w₀ (n + m) (k * 2 ^ m + r) =
        playClamp γr γl (dyadicInterp u n (dyadicNode (n + m) (k * 2 ^ m + r)))
          (playDyadicNodes γr γl u w₀ n k) := by
  intro k
  induction k with
  | zero =>
    intro r hr
    induction r with
    | zero =>
      simp only [zero_mul, zero_add, dyadicNode_zero, playDyadicNodes_zero,
        dyadicInterp_of_nonpos u n le_rfl]
      exact (playClamp_idem γr γl (u 0) w₀).symm
    | succ r ih =>
      have hr' : r ≤ 2 ^ m := Nat.le_of_succ_le hr
      have h_ih := ih hr'
      simp only [zero_mul, zero_add] at h_ih ⊢
      rw [playDyadicNodes_succ, h_ih]
      have hz₁ : dyadicNode n 0 ∈ Set.Icc (dyadicNode n 0) (dyadicNode n 1) :=
        ⟨le_rfl, dyadicNode_mono n (Nat.zero_le 1)⟩
      have hz₂ : dyadicNode (n + m) r ∈ Set.Icc (dyadicNode n 0) (dyadicNode n 1) := by
        refine ⟨by rw [dyadicNode_zero]; exact dyadicNode_nonneg _ _, ?_⟩
        rw [← dyadicNode_add_mul_pow n m 1, one_mul]
        exact dyadicNode_mono (n + m) hr'
      have hz₃ : dyadicNode (n + m) (r + 1) ∈ Set.Icc (dyadicNode n 0) (dyadicNode n 1) := by
        refine ⟨by rw [dyadicNode_zero]; exact dyadicNode_nonneg _ _, ?_⟩
        rw [← dyadicNode_add_mul_pow n m 1, one_mul]
        exact dyadicNode_mono (n + m) hr
      have hw : playDyadicNodes γr γl u w₀ n 0 ∈
          Set.Icc (γr (dyadicInterp u n (dyadicNode n 0)))
            (γl (dyadicInterp u n (dyadicNode n 0))) := by
        simpa [dyadicNode_zero, dyadicInterp_of_nonpos u n le_rfl] using
          mem_Icc_playDyadicNodes hγ u w₀ n 0
      exact playClamp_comp_on_dyadic_segment hγr hγl hγ u hz₁ hz₂ hz₃
        (by rw [dyadicNode_zero]; exact dyadicNode_nonneg _ _)
        (dyadicNode_mono (n + m) (Nat.le_succ r)) hw
  | succ k ihk =>
    intro r hr
    induction r with
    | zero =>
      have h_prev := ihk (2 ^ m) le_rfl
      have h_idx : k * 2 ^ m + 2 ^ m = (k + 1) * 2 ^ m := by ring
      rw [h_idx, dyadicNode_add_mul_pow, dyadicInterp_node] at h_prev
      rw [add_zero, h_prev, dyadicNode_add_mul_pow, dyadicInterp_node, ← playDyadicNodes_succ,
        playClamp_eq_self (mem_Icc_playDyadicNodes hγ u w₀ n (k + 1))]
    | succ r ihr =>
      have hr' : r ≤ 2 ^ m := Nat.le_of_succ_le hr
      have h_prev := ihr hr'
      rw [← add_assoc, playDyadicNodes_succ, h_prev]
      have hz₁ : dyadicNode n (k + 1) ∈ Set.Icc (dyadicNode n (k + 1)) (dyadicNode n (k + 2)) :=
        ⟨le_rfl, dyadicNode_mono n (Nat.le_succ (k + 1))⟩
      have h_le_top : (k + 1) * 2 ^ m + r + 1 ≤ (k + 2) * 2 ^ m := by
        rw [show (k + 2) * 2 ^ m = (k + 1) * 2 ^ m + 2 ^ m by ring, add_assoc]
        exact Nat.add_le_add_left hr ((k + 1) * 2 ^ m)
      have hz₂ : dyadicNode (n + m) ((k + 1) * 2 ^ m + r) ∈
          Set.Icc (dyadicNode n (k + 1)) (dyadicNode n (k + 2)) := by
        refine ⟨?_, ?_⟩
        · rw [← dyadicNode_add_mul_pow n m (k + 1)]
          exact dyadicNode_mono (n + m) (Nat.le_add_right _ _)
        · rw [← dyadicNode_add_mul_pow n m (k + 2)]
          exact dyadicNode_mono (n + m) (Nat.le_of_succ_le h_le_top)
      have hz₃ : dyadicNode (n + m) ((k + 1) * 2 ^ m + r + 1) ∈
          Set.Icc (dyadicNode n (k + 1)) (dyadicNode n (k + 2)) := by
        refine ⟨?_, ?_⟩
        · rw [← dyadicNode_add_mul_pow n m (k + 1)]
          rw [add_assoc]
          exact dyadicNode_mono (n + m) (Nat.le_add_right _ _)
        · rw [← dyadicNode_add_mul_pow n m (k + 2)]
          exact dyadicNode_mono (n + m) h_le_top
      have hw : playDyadicNodes γr γl u w₀ n (k + 1) ∈
          Set.Icc (γr (dyadicInterp u n (dyadicNode n (k + 1))))
            (γl (dyadicInterp u n (dyadicNode n (k + 1)))) := by
        simpa [dyadicInterp_node] using mem_Icc_playDyadicNodes hγ u w₀ n (k + 1)
      exact playClamp_comp_on_dyadic_segment hγr hγl hγ u hz₁ hz₂ hz₃ hz₂.1
        (dyadicNode_mono (n + m) (Nat.le_succ _)) hw

/-- Exact dyadic refinement invariance for `playDyadic`: for monotone thresholds `γr ≤ γl`,
evaluating `playDyadic` at refinement level `n + m` on the interpolant `dyadicInterp u n`
reproduces `playDyadic` at level `n` identically on `ℝ`. -/
theorem playDyadic_refinement_eq {γr γl : ℝ → ℝ} (hγr : Monotone γr) (hγl : Monotone γl)
    (hγ : γr ≤ γl) (u : ℝ → ℝ) (w₀ : ℝ) (n m : ℕ) (t : ℝ) :
    playDyadic γr γl (dyadicInterp u n) w₀ (n + m) t = playDyadic γr γl u w₀ n t := by
  rcases le_or_gt t 0 with ht | ht
  · rw [playDyadic_of_nonpos _ _ _ _ (n + m) ht, playDyadic_of_nonpos _ _ _ _ n ht,
      playDyadicNodes_zero, playDyadicNodes_zero, dyadicInterp_of_nonpos u n le_rfl]
  · simp only [playDyadic_def, not_le.mpr ht, ↓reduceIte, dyadicInterp_dyadicInterp]
    set k := Nat.floor (t * (2 : ℝ) ^ n)
    set j := Nat.floor (t * (2 : ℝ) ^ (n + m))
    have hkm_le : ((k * 2 ^ m : ℕ) : ℝ) ≤ t * (2 : ℝ) ^ (n + m) := by
      have hk_le : (k : ℝ) ≤ t * (2 : ℝ) ^ n := Nat.floor_le (by positivity)
      push_cast [pow_add]
      nlinarith [show (0 : ℝ) < (2 : ℝ) ^ m by positivity]
    have hkm_lt : t * (2 : ℝ) ^ (n + m) < (((k + 1) * 2 ^ m : ℕ) : ℝ) := by
      have hk_lt : t * (2 : ℝ) ^ n < (k : ℝ) + 1 := Nat.lt_floor_add_one _
      push_cast [pow_add]
      nlinarith [show (0 : ℝ) < (2 : ℝ) ^ m by positivity]
    have hj_ge : k * 2 ^ m ≤ j := Nat.le_floor hkm_le
    have hj_lt : j < (k + 1) * 2 ^ m := (Nat.floor_lt (by positivity)).mpr hkm_lt
    have hj_eq : j = k * 2 ^ m + (j - k * 2 ^ m) := (Nat.add_sub_cancel' hj_ge).symm
    have hr_le : j - k * 2 ^ m ≤ 2 ^ m := by
      rw [Nat.sub_le_iff_le_add]
      calc
        j ≤ (k + 1) * 2 ^ m := hj_lt.le
        _ = 2 ^ m + k * 2 ^ m := by ring
    rw [hj_eq, playDyadicNodes_refinement_step hγr hγl hγ u w₀ n m k (j - k * 2 ^ m) hr_le,
      ← hj_eq]
    have hz₁ : dyadicNode n k ∈ Set.Icc (dyadicNode n k) (dyadicNode n (k + 1)) :=
      ⟨le_rfl, dyadicNode_mono n (Nat.le_succ k)⟩
    have hz₂ : dyadicNode (n + m) j ∈ Set.Icc (dyadicNode n k) (dyadicNode n (k + 1)) := by
      refine ⟨?_, ?_⟩
      · rw [← dyadicNode_add_mul_pow n m k]
        exact dyadicNode_mono (n + m) hj_ge
      · rw [← dyadicNode_add_mul_pow n m (k + 1)]
        exact dyadicNode_mono (n + m) hj_lt.le
    have hz₃ : t ∈ Set.Icc (dyadicNode n k) (dyadicNode n (k + 1)) :=
      ⟨dyadicNode_floor_le n ht.le, (lt_dyadicNode_floor_succ n t).le⟩
    have hw : playDyadicNodes γr γl u w₀ n k ∈
        Set.Icc (γr (dyadicInterp u n (dyadicNode n k)))
          (γl (dyadicInterp u n (dyadicNode n k))) := by
      simpa [dyadicInterp_node] using mem_Icc_playDyadicNodes hγ u w₀ n k
    exact playClamp_comp_on_dyadic_segment hγr hγl hγ u hz₁ hz₂ hz₃ hz₂.1
      (dyadicNode_floor_le (n + m) ht.le) hw

private lemma playDyadicNodes_next_eq_of_le {γr γl : ℝ → ℝ} (hγr : Monotone γr)
    (hγl : Monotone γl) (hγ : γr ≤ γl) (u : ℝ → ℝ) (w₀ : ℝ) {n : ℕ} {t₁ : ℝ}
    (ht₁ : 0 ≤ t₁) :
    playDyadicNodes γr γl u w₀ n (Nat.floor (t₁ * (2 : ℝ) ^ n) + 1) =
      playClamp γr γl (u (dyadicNode n (Nat.floor (t₁ * (2 : ℝ) ^ n) + 1)))
        (playDyadic γr γl u w₀ n t₁) := by
  set k₁ := Nat.floor (t₁ * (2 : ℝ) ^ n)
  rcases eq_or_lt_of_le ht₁ with rfl | ht₁_pos
  · have hk₁ : k₁ = 0 := by simp [k₁]
    rw [hk₁, zero_add, playDyadicNodes_succ, playDyadic_of_nonpos γr γl u w₀ n le_rfl]
  · simp only [playDyadic_def, not_le.mpr ht₁_pos, ↓reduceIte, playDyadicNodes_succ]
    have hz₁ : dyadicNode n k₁ ∈ Set.Icc (dyadicNode n k₁) (dyadicNode n (k₁ + 1)) :=
      ⟨le_rfl, dyadicNode_mono n (Nat.le_succ k₁)⟩
    have hz₂ : t₁ ∈ Set.Icc (dyadicNode n k₁) (dyadicNode n (k₁ + 1)) :=
      ⟨dyadicNode_floor_le n ht₁, (lt_dyadicNode_floor_succ n t₁).le⟩
    have hz₃ : dyadicNode n (k₁ + 1) ∈ Set.Icc (dyadicNode n k₁) (dyadicNode n (k₁ + 1)) :=
      ⟨dyadicNode_mono n (Nat.le_succ k₁), le_rfl⟩
    have hw : playDyadicNodes γr γl u w₀ n k₁ ∈
        Set.Icc (γr (dyadicInterp u n (dyadicNode n k₁)))
          (γl (dyadicInterp u n (dyadicNode n k₁))) := by
      simpa [dyadicInterp_node] using mem_Icc_playDyadicNodes hγ u w₀ n k₁
    simpa [dyadicInterp_node] using
      (playClamp_comp_on_dyadic_segment hγr hγl hγ u hz₁ hz₂ hz₃ hz₂.1 hz₂.2 hw).symm

private lemma playDyadic_same_cell_eq {γr γl : ℝ → ℝ} (hγr : Monotone γr)
    (hγl : Monotone γl) (hγ : γr ≤ γl) (u : ℝ → ℝ) (w₀ : ℝ) {n : ℕ} {t₁ t : ℝ}
    (ht₁ : 0 ≤ t₁) (htt₁ : t₁ ≤ t)
    (hfloor : Nat.floor (t * (2 : ℝ) ^ n) = Nat.floor (t₁ * (2 : ℝ) ^ n)) :
    playDyadic γr γl u w₀ n t =
      playClamp γr γl (dyadicInterp u n t) (playDyadic γr γl u w₀ n t₁) := by
  rcases eq_or_lt_of_le (ht₁.trans htt₁) with rfl | ht_pos
  · have ht₁0 : t₁ = 0 := le_antisymm htt₁ ht₁
    subst ht₁0
    rw [playDyadic_of_nonpos γr γl u w₀ n le_rfl, dyadicInterp_of_nonpos u n le_rfl,
      playDyadicNodes_zero, playClamp_idem]
  · have h_lhs : playDyadic γr γl u w₀ n t =
        playClamp γr γl (dyadicInterp u n t)
          (playDyadicNodes γr γl u w₀ n (Nat.floor (t₁ * (2 : ℝ) ^ n))) := by
      simp only [playDyadic_def, not_le.mpr ht_pos, ↓reduceIte, hfloor]
    rw [h_lhs]
    rcases eq_or_lt_of_le ht₁ with rfl | ht₁_pos
    · have hk0 : Nat.floor ((0 : ℝ) * (2 : ℝ) ^ n) = 0 := by simp
      rw [hk0, playDyadic_of_nonpos γr γl u w₀ n le_rfl]
    · simp only [playDyadic_def, not_le.mpr ht₁_pos, ↓reduceIte]
      set k := Nat.floor (t₁ * (2 : ℝ) ^ n)
      have hz₁ : dyadicNode n k ∈ Set.Icc (dyadicNode n k) (dyadicNode n (k + 1)) :=
        ⟨le_rfl, dyadicNode_mono n (Nat.le_succ k)⟩
      have hz₂ : t₁ ∈ Set.Icc (dyadicNode n k) (dyadicNode n (k + 1)) :=
        ⟨dyadicNode_floor_le n ht₁, (lt_dyadicNode_floor_succ n t₁).le⟩
      have hz₃ : t ∈ Set.Icc (dyadicNode n k) (dyadicNode n (k + 1)) :=
        ⟨hz₂.1.trans htt₁, dyadicNode_floor_succ_le_of_eq hfloor⟩
      have hw : playDyadicNodes γr γl u w₀ n k ∈
          Set.Icc (γr (dyadicInterp u n (dyadicNode n k)))
            (γl (dyadicInterp u n (dyadicNode n k))) := by
        simpa [dyadicInterp_node] using mem_Icc_playDyadicNodes hγ u w₀ n k
      exact (playClamp_comp_on_dyadic_segment hγr hγl hγ u hz₁ hz₂ hz₃ hz₂.1 htt₁ hw).symm

/-- Visintin's discrete stability bound on `[t₁, t₂] ⊆ [0, ∞)` for two dyadic play trajectories
at the same refinement level `n`. -/
theorem playDyadic_visintin_bound_of_mem_Icc {γr γl : ℝ → ℝ} (hγr : Monotone γr)
    (hγl : Monotone γl) (hγ : γr ≤ γl) {M δ : ℝ}
    (hγr_cont : ContinuousOn γr (Set.Icc (-M) M))
    (hγl_cont : ContinuousOn γl (Set.Icc (-M) M))
    {u₁ u₂ : ℝ → ℝ} {w₀₁ w₀₂ : ℝ} {n : ℕ} {t₁ t₂ t : ℝ} (ht₁ : 0 ≤ t₁)
    (ht : t ∈ Set.Icc t₁ t₂)
    (hu₁ : ∀ s ∈ Set.Icc t₁ t₂, dyadicInterp u₁ n s ∈ Set.Icc (-M) M)
    (hu₂ : ∀ s ∈ Set.Icc t₁ t₂, dyadicInterp u₂ n s ∈ Set.Icc (-M) M)
    (hδ : ∀ s ∈ Set.Icc t₁ t₂, |dyadicInterp u₁ n s - dyadicInterp u₂ n s| ≤ δ) :
    |playDyadic γr γl u₁ w₀₁ n t - playDyadic γr γl u₂ w₀₂ n t| ≤
      max |playDyadic γr γl u₁ w₀₁ n t₁ - playDyadic γr γl u₂ w₀₂ n t₁|
        (playModulus γr γl M δ) := by
  set D := max |playDyadic γr γl u₁ w₀₁ n t₁ - playDyadic γr γl u₂ w₀₂ n t₁|
    (playModulus γr γl M δ)
  have step_bound : ∀ {s w₁ w₂ : ℝ}, s ∈ Set.Icc t₁ t₂ → |w₁ - w₂| ≤ D →
      |playClamp γr γl (dyadicInterp u₁ n s) w₁ -
        playClamp γr γl (dyadicInterp u₂ n s) w₂| ≤ D := by
    intro s w₁ w₂ hs hw
    calc
      |playClamp γr γl (dyadicInterp u₁ n s) w₁ -
          playClamp γr γl (dyadicInterp u₂ n s) w₂|
        ≤ max |w₁ - w₂|
            (max |γl (dyadicInterp u₁ n s) - γl (dyadicInterp u₂ n s)|
              |γr (dyadicInterp u₁ n s) - γr (dyadicInterp u₂ n s)|) :=
          abs_playClamp_sub_le γr γl _ _ w₁ w₂
      _ ≤ max D (playModulus γr γl M δ) :=
          max_le_max hw (max_abs_sub_le_playModulus hγr_cont hγl_cont (hu₁ s hs) (hu₂ s hs)
            (hδ s hs))
      _ = D := max_eq_left (le_max_right _ _)
  set k₁ := Nat.floor (t₁ * (2 : ℝ) ^ n)
  set k := Nat.floor (t * (2 : ℝ) ^ n)
  have hk_ge : k₁ ≤ k := Nat.floor_mono (mul_le_mul_of_nonneg_right ht.1 (by positivity))
  rcases eq_or_lt_of_le hk_ge with h_eq | h_lt
  · rw [playDyadic_same_cell_eq hγr hγl hγ u₁ w₀₁ ht₁ ht.1 h_eq.symm,
      playDyadic_same_cell_eq hγr hγl hγ u₂ w₀₂ ht₁ ht.1 h_eq.symm]
    exact step_bound ht (le_max_left _ _)
  · have h_node_lt : t₁ < dyadicNode n (k₁ + 1) := lt_dyadicNode_floor_succ n t₁
    have hk_le_t : dyadicNode n k ≤ t := dyadicNode_floor_le n (ht₁.trans ht.1)
    have h_ind : ∀ m : ℕ, dyadicNode n (k₁ + 1 + m) ≤ t₂ →
        |playDyadicNodes γr γl u₁ w₀₁ n (k₁ + 1 + m) -
          playDyadicNodes γr γl u₂ w₀₂ n (k₁ + 1 + m)| ≤ D := by
      intro m hm
      induction m with
      | zero =>
        have hs : dyadicNode n (k₁ + 1) ∈ Set.Icc t₁ t₂ := ⟨h_node_lt.le, hm⟩
        rw [add_zero, playDyadicNodes_next_eq_of_le hγr hγl hγ u₁ w₀₁ ht₁,
          playDyadicNodes_next_eq_of_le hγr hγl hγ u₂ w₀₂ ht₁,
          ← dyadicInterp_node u₁ n (k₁ + 1), ← dyadicInterp_node u₂ n (k₁ + 1)]
        exact step_bound hs (le_max_left _ _)
      | succ m ih =>
        have h_prev_le : dyadicNode n (k₁ + 1 + m) ≤ t₂ :=
          (dyadicNode_mono n (Nat.le_succ _)).trans hm
        have hs : dyadicNode n (k₁ + 1 + (m + 1)) ∈ Set.Icc t₁ t₂ :=
          ⟨(h_node_lt.trans_le (dyadicNode_mono n (Nat.le_add_right _ _))).le, hm⟩
        rw [show k₁ + 1 + (m + 1) = (k₁ + 1 + m) + 1 by omega,
          playDyadicNodes_succ, playDyadicNodes_succ,
          ← dyadicInterp_node u₁ n ((k₁ + 1 + m) + 1),
          ← dyadicInterp_node u₂ n ((k₁ + 1 + m) + 1)]
        exact step_bound hs (ih h_prev_le)
    have ht_pos : 0 < t := ht₁.trans_lt (h_node_lt.trans_le
      ((dyadicNode_mono n h_lt).trans hk_le_t))
    have hk_eq : k = k₁ + 1 + (k - (k₁ + 1)) := (Nat.add_sub_cancel' h_lt).symm
    have hk_bound : |playDyadicNodes γr γl u₁ w₀₁ n k - playDyadicNodes γr γl u₂ w₀₂ n k| ≤ D := by
      rw [hk_eq]
      exact h_ind (k - (k₁ + 1)) (by rw [← hk_eq]; exact hk_le_t.trans ht.2)
    simp only [playDyadic_def, not_le.mpr ht_pos, ↓reduceIte]
    exact step_bound ht hk_bound

/-- For monotone continuous thresholds `γr ≤ γl` and `u` continuous on `[0, T']` (`T < T'`),
the discrete dyadic play approximations `playDyadic γr γl u w₀ n` are uniformly Cauchy on
`[0, T]`. -/
theorem uniformCauchySeqOn_playDyadic {γr γl : ℝ → ℝ} (hγr : Monotone γr) (hγl : Monotone γl)
    (hγ : γr ≤ γl) (hγr_cont : Continuous γr) (hγl_cont : Continuous γl)
    {u : ℝ → ℝ} (w₀ : ℝ) {T T' : ℝ} (hTT' : T < T')
    (hu : ContinuousOn u (Set.Icc 0 T')) :
    UniformCauchySeqOn (playDyadic γr γl u w₀) atTop (Set.Icc 0 T) := by
  rw [Metric.uniformCauchySeqOn_iff]
  intro ε hε
  obtain ⟨C, hC⟩ := isCompact_Icc.bddAbove_image (continuousOn_abs_comp hu)
  let M : ℝ := max C 0
  have hu_bound : ∀ y ∈ Set.Icc 0 T', u y ∈ Set.Icc (-M) M := fun y hy ↦
    abs_le.mp ((hC ⟨y, hy, rfl⟩).trans (le_max_left C 0))
  have hmod : Tendsto (playModulus γr γl M) (𝓝[≥] 0) (𝓝 0) :=
    tendsto_playModulus_zero hγr_cont.continuousOn hγl_cont.continuousOn
  rw [Metric.tendsto_nhdsWithin_nhds] at hmod
  obtain ⟨δ, hδ, hδ_mod⟩ := hmod (ε / 2) (half_pos hε)
  have hδ2_pos : 0 < δ / 2 := half_pos hδ
  have h_unif := Metric.tendstoUniformlyOn_iff.mp
    (tendstoUniformlyOn_dyadicInterp hTT' hu) (δ / 4) (by linarith)
  rw [eventually_atTop] at h_unif
  obtain ⟨N₀, hN₀⟩ := h_unif
  obtain ⟨N₁, hN₁⟩ := exists_pow_lt_of_lt_one (sub_pos.mpr hTT') (by norm_num : (1 / 2 : ℝ) < 1)
  let N : ℕ := max N₀ N₁
  refine ⟨N, fun m hm n hn t ht ↦ ?_⟩
  have hstep_le : ∀ k ≥ N, dyadicStep k < T' - T := by
    intro k hk
    have hk_le : dyadicStep k ≤ dyadicStep N₁ := by
      rw [dyadicStep_def, dyadicStep_def, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
      exact inv_anti₀ (by positivity)
        (pow_right_mono₀ (by norm_num) ((le_max_right N₀ N₁).trans hk))
    have hN₁' : dyadicStep N₁ < T' - T := by
      simpa [dyadicStep_def, zpow_neg, zpow_natCast, one_div, inv_pow] using hN₁
    exact hk_le.trans_lt hN₁'
  have hinterp_mem : ∀ k ≥ N, ∀ s ∈ Set.Icc 0 T, dyadicInterp u k s ∈ Set.Icc (-M) M := by
    intro k hk s hs
    set j := Nat.floor (s * (2 : ℝ) ^ k)
    have hj_le : dyadicNode k j ≤ s := dyadicNode_floor_le k hs.1
    have hj1_le : dyadicNode k (j + 1) ≤ T' := by
      have hs_lt : s < dyadicNode k (j + 1) := lt_dyadicNode_floor_succ k s
      linarith [dyadicNode_add_one k j, hstep_le k hk, hs.2]
    have hj_mem : u (dyadicNode k j) ∈ Set.Icc (-M) M :=
      hu_bound _ ⟨dyadicNode_nonneg k j, hj_le.trans (hs.2.trans hTT'.le)⟩
    have hj1_mem : u (dyadicNode k (j + 1)) ∈ Set.Icc (-M) M :=
      hu_bound _ ⟨dyadicNode_nonneg k (j + 1), hj1_le⟩
    have hmem := dyadicInterp_mem_uIcc u k s
    change dyadicInterp u k s ∈ Set.Icc (min _ _) (max _ _) at hmem
    exact ⟨(le_min hj_mem.1 hj1_mem.1).trans hmem.1, hmem.2.trans (max_le hj_mem.2 hj1_mem.2)⟩
  have h_close_N : ∀ k ≥ N,
      |playDyadic γr γl u w₀ k t - playDyadic γr γl u w₀ N t| < ε / 2 := by
    intro k hk
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [← playDyadic_refinement_eq hγr hγl hγ u w₀ N d t]
    have hbd := playDyadic_visintin_bound_of_mem_Icc hγr hγl hγ hγr_cont.continuousOn
      hγl_cont.continuousOn (w₀₁ := w₀) (w₀₂ := w₀) (M := M) (δ := δ / 2) le_rfl ht
      (fun s hs ↦ hinterp_mem (N + d) hk s hs)
      (fun s hs ↦ by
        rw [dyadicInterp_dyadicInterp]
        exact hinterp_mem N le_rfl s hs)
      (fun s hs ↦ by
        rw [dyadicInterp_dyadicInterp]
        have h1 : |u s - dyadicInterp u (N + d) s| < δ / 4 := by
          simpa [Real.dist_eq] using hN₀ (N + d) ((le_max_left N₀ N₁).trans hk) s hs
        have h2 : |u s - dyadicInterp u N s| < δ / 4 := by
          simpa [Real.dist_eq] using hN₀ N (le_max_left N₀ N₁) s hs
        have h3 : |dyadicInterp u (N + d) s - dyadicInterp u N s| ≤
            |dyadicInterp u (N + d) s - u s| + |u s - dyadicInterp u N s| :=
          abs_sub_le _ _ _
        rw [abs_sub_comm (dyadicInterp u (N + d) s) (u s)] at h3
        linarith)
    have h0 : playDyadic γr γl u w₀ (N + d) 0 =
        playDyadic γr γl (dyadicInterp u N) w₀ (N + d) 0 := by
      rw [playDyadic_of_nonpos _ _ _ _ (N + d) le_rfl,
        playDyadic_of_nonpos _ _ _ _ (N + d) le_rfl,
        playDyadicNodes_zero, playDyadicNodes_zero, dyadicInterp_of_nonpos u N le_rfl]
    rw [h0, sub_self, abs_zero, max_eq_right (playModulus_nonneg γr γl M (δ / 2))] at hbd
    have hmod_lt : playModulus γr γl M (δ / 2) < ε / 2 := by
      have hdist : dist (δ / 2) 0 < δ := by
        rw [Real.dist_eq, sub_zero, abs_of_pos hδ2_pos]
        exact half_lt_self hδ
      have hres := hδ_mod hδ2_pos.le hdist
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (playModulus_nonneg _ _ _ _)] at hres
    exact hbd.trans_lt hmod_lt
  rw [Real.dist_eq]
  calc
    |playDyadic γr γl u w₀ m t - playDyadic γr γl u w₀ n t|
      ≤ |playDyadic γr γl u w₀ m t - playDyadic γr γl u w₀ N t| +
          |playDyadic γr γl u w₀ N t - playDyadic γr γl u w₀ n t| := abs_sub_le _ _ _
    _ = |playDyadic γr γl u w₀ m t - playDyadic γr γl u w₀ N t| +
          |playDyadic γr γl u w₀ n t - playDyadic γr γl u w₀ N t| := by
        rw [abs_sub_comm (playDyadic γr γl u w₀ N t)]
    _ < ε / 2 + ε / 2 := add_lt_add (h_close_N m hm) (h_close_N n hn)
    _ = ε := add_halves ε

/-- Variant of `uniformCauchySeqOn_playDyadic` when `u` is continuous on `[0, ∞)`. -/
theorem uniformCauchySeqOn_playDyadic_of_continuousOn_Ici {γr γl : ℝ → ℝ} (hγr : Monotone γr)
    (hγl : Monotone γl) (hγ : γr ≤ γl) (hγr_cont : Continuous γr) (hγl_cont : Continuous γl)
    {u : ℝ → ℝ} (w₀ T : ℝ) (hu : ContinuousOn u (Set.Ici 0)) :
    UniformCauchySeqOn (playDyadic γr γl u w₀) atTop (Set.Icc 0 T) :=
  uniformCauchySeqOn_playDyadic hγr hγl hγ hγr_cont hγl_cont w₀ (lt_add_one T)
    (hu.mono Set.Icc_subset_Ici_self)

end PlayDyadic

/-! ### 5. Canonical generalized play operator -/

section GeneralizedPlay

/-- The canonical **generalized play operator** `generalizedPlay γr γl u w₀`, defined pointwise as
the limit of the dyadic approximations `playDyadic γr γl u w₀ n t` as `n → ∞`. -/
noncomputable def generalizedPlay (γr γl u : ℝ → ℝ) (w₀ t : ℝ) : ℝ :=
  Filter.limUnder Filter.atTop (fun n ↦ playDyadic γr γl u w₀ n t)

/-- Definitional expansion of `PaperLib.Hysteresis.generalizedPlay`. -/
theorem generalizedPlay_def (γr γl u : ℝ → ℝ) (w₀ t : ℝ) :
    generalizedPlay γr γl u w₀ t =
      Filter.limUnder Filter.atTop (fun n ↦ playDyadic γr γl u w₀ n t) := by
  rfl

/-- For `t ≤ 0`, `generalizedPlay γr γl u w₀ t` equals the initial clamped state
`playClamp γr γl (u 0) w₀`. -/
theorem generalizedPlay_of_nonpos (γr γl u : ℝ → ℝ) (w₀ : ℝ) {t : ℝ} (ht : t ≤ 0) :
    generalizedPlay γr γl u w₀ t = playClamp γr γl (u 0) w₀ := by
  rw [generalizedPlay_def]
  have hconst : (fun n ↦ playDyadic γr γl u w₀ n t) = fun _ ↦ playClamp γr γl (u 0) w₀ := by
    ext n
    rw [playDyadic_of_nonpos γr γl u w₀ n ht, playDyadicNodes_zero]
  rw [hconst]
  exact tendsto_const_nhds.limUnder_eq

/-- For monotone continuous thresholds `γr ≤ γl` and `u` continuous on `[0, T']` (`T < T'`),
the discrete dyadic play approximations `playDyadic γr γl u w₀` converge uniformly on `[0, T]`
to `generalizedPlay γr γl u w₀`. -/
theorem tendstoUniformlyOn_playDyadic {γr γl : ℝ → ℝ} (hγr : Monotone γr) (hγl : Monotone γl)
    (hγ : γr ≤ γl) (hγr_cont : Continuous γr) (hγl_cont : Continuous γl)
    {u : ℝ → ℝ} (w₀ : ℝ) {T T' : ℝ} (hTT' : T < T')
    (hu : ContinuousOn u (Set.Icc 0 T')) :
    TendstoUniformlyOn (playDyadic γr γl u w₀) (generalizedPlay γr γl u w₀) atTop
      (Set.Icc 0 T) := by
  have hcauchy := uniformCauchySeqOn_playDyadic hγr hγl hγ hγr_cont hγl_cont w₀ hTT' hu
  refine hcauchy.tendstoUniformlyOn_of_tendsto fun t ht ↦ ?_
  exact tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete (hcauchy.cauchySeq ht))

/-- Variant of `tendstoUniformlyOn_playDyadic` when `u` is continuous on `[0, ∞)`. -/
theorem tendstoUniformlyOn_playDyadic_of_continuousOn_Ici {γr γl : ℝ → ℝ} (hγr : Monotone γr)
    (hγl : Monotone γl) (hγ : γr ≤ γl) (hγr_cont : Continuous γr) (hγl_cont : Continuous γl)
    {u : ℝ → ℝ} (w₀ T : ℝ) (hu : ContinuousOn u (Set.Ici 0)) :
    TendstoUniformlyOn (playDyadic γr γl u w₀) (generalizedPlay γr γl u w₀) atTop
      (Set.Icc 0 T) :=
  tendstoUniformlyOn_playDyadic hγr hγl hγ hγr_cont hγl_cont w₀ (lt_add_one T)
    (hu.mono Set.Icc_subset_Ici_self)

/-- When `γr, γl` are monotone and continuous with `γr ≤ γl`, and `u` is continuous on `[0, ∞)`,
`generalizedPlay γr γl u w₀` is continuous on `[0, ∞)`. -/
theorem continuousOn_generalizedPlay {γr γl : ℝ → ℝ} (hγr : Monotone γr) (hγl : Monotone γl)
    (hγ : γr ≤ γl) (hγr_cont : Continuous γr) (hγl_cont : Continuous γl)
    {u : ℝ → ℝ} (hu : ContinuousOn u (Set.Ici 0)) (w₀ : ℝ) :
    ContinuousOn (generalizedPlay γr γl u w₀) (Set.Ici 0) := by
  intro t ht
  have hunif : TendstoUniformlyOn (playDyadic γr γl u w₀) (generalizedPlay γr γl u w₀) atTop
      (Set.Icc 0 (t + 1)) :=
    tendstoUniformlyOn_playDyadic_of_continuousOn_Ici hγr hγl hγ hγr_cont hγl_cont w₀ (t + 1) hu
  have hcont : ContinuousOn (generalizedPlay γr γl u w₀) (Set.Icc 0 (t + 1)) :=
    hunif.continuousOn (Eventually.of_forall fun n ↦
      (continuous_playDyadic hγr_cont hγl_cont u w₀ n).continuousOn).frequently
  have hnhds : Set.Icc 0 (t + 1) ∈ 𝓝[Set.Ici 0] t := by
    refine mem_nhdsWithin.mpr ⟨Set.Iio (t + 1), isOpen_Iio, lt_add_one t, ?_⟩
    intro s hs
    exact ⟨hs.2, hs.1.le⟩
  exact (hcont t ⟨ht, (lt_add_one t).le⟩).mono_of_mem_nhdsWithin hnhds

/-- When `γr, γl` are monotone and continuous with `γr ≤ γl`, and `u` is continuous on `[0, ∞)`,
`generalizedPlay γr γl u w₀` is continuous on all of `ℝ`. -/
theorem continuous_generalizedPlay {γr γl : ℝ → ℝ} (hγr : Monotone γr) (hγl : Monotone γl)
    (hγ : γr ≤ γl) (hγr_cont : Continuous γr) (hγl_cont : Continuous γl)
    {u : ℝ → ℝ} (hu : ContinuousOn u (Set.Ici 0)) (w₀ : ℝ) :
    Continuous (generalizedPlay γr γl u w₀) := by
  rw [← continuousOn_univ, ← Set.Iic_union_Ici (a := (0 : ℝ))]
  refine ContinuousOn.union_of_isClosed ?_
    (continuousOn_generalizedPlay hγr hγl hγ hγr_cont hγl_cont hu w₀) isClosed_Iic isClosed_Ici
  have hconst : Set.EqOn (generalizedPlay γr γl u w₀) (fun _ ↦ playClamp γr γl (u 0) w₀)
      (Set.Iic 0) :=
    fun t ht ↦ generalizedPlay_of_nonpos γr γl u w₀ ht
  exact continuousOn_const.congr hconst

end GeneralizedPlay

end PaperLib.Hysteresis
