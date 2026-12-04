/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.HighOrder.InexactExtragradient.Method

/-!
# AINE Epoch-Doubling Invariants and Step-Level Estimates

Rate constant `Optimization.aineRateConst`, epoch-start tracker `Optimization.aineEpochAnchor`,
and step-level lower/upper estimates used in the epoch-doubling analysis of the $p = 2$ Accelerated
Inexact Newton Extragradient (AINE) algorithm.

## Main declarations

* Rate constant: `Optimization.aineRateConst`, `Optimization.aineRateConst_def`,
  `Optimization.aineRateConst_pos`.
* Epoch-anchor tracker and invariants: `Optimization.aineEpochAnchor`,
  `Optimization.aineEpochAnchor_zero`, `Optimization.aineEpochAnchor_succ`,
  `Optimization.aineEpochAnchor_mono`, `Optimization.aineEpochAnchor_invariants`,
  `Optimization.aineEpochAnchor_strict_double`.
* Initial, large-step, small-step, and doubling-product estimates:
  `Optimization.aine_one_le_init_bound`, `Optimization.rpow_lam_eff_mul_A_sqrt`,
  `Optimization.small_step_lyapunov_lower`, `Optimization.aine_filter_double_prod`,
  `Optimization.aine_filter_injOn`, `Optimization.aine_filter_card_lt`,
  `Optimization.aine_single_double_prod`.
-/

@[expose] public section

open Filter Finset Set
open scoped InnerProductSpace

namespace Optimization

/-! ### Rate constant -/

section AineRateConst

/-- Explicit computable rate constant in the Chen–Liu–Luo–Lui–Zhang AINE suboptimality bound. -/
noncomputable def aineRateConst (c : ℝ) : ℝ :=
  max (4 * (17 * Real.sqrt c) ^ 2)
    ((2 * (8 * c ^ ((2 : ℝ) / 7) + 12 * Real.sqrt c + 6 / c)) ^ ((7 : ℝ) / 2))

/-- Definitional formula for `Optimization.aineRateConst`. -/
theorem aineRateConst_def (c : ℝ) :
    aineRateConst c =
      max (4 * (17 * Real.sqrt c) ^ 2)
        ((2 * (8 * c ^ ((2 : ℝ) / 7) + 12 * Real.sqrt c + 6 / c)) ^ ((7 : ℝ) / 2)) := rfl

/-- Positivity of `Optimization.aineRateConst c` for every `c > 0`. -/
theorem aineRateConst_pos {c : ℝ} (hc : 0 < c) : 0 < aineRateConst c := by
  rw [aineRateConst_def]
  exact lt_max_of_lt_left (by positivity)

end AineRateConst

/-! ### Epoch tracker and step-level estimates -/

section AineEpochBound

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Epoch-start iteration index `s_m ≤ j` active at iteration `j` of `aineRun`. -/
noncomputable def aineEpochAnchor (F : E → ℝ) (oracle : E → E × ℝ) (D₀ β L c : ℝ)
    (x₀ : E) : ℕ → ℕ
  | 0 => 0
  | j + 1 =>
    let s := aineRun F oracle D₀ β L c x₀ (j + 1)
    if j + 1 = 1 ∨ s.A > 2 * s.AAnchor then j + 1 else aineEpochAnchor F oracle D₀ β L c x₀ j

@[simp, grind =]
theorem aineEpochAnchor_zero (F : E → ℝ) (oracle : E → E × ℝ) (D₀ β L c : ℝ) (x₀ : E) :
    aineEpochAnchor F oracle D₀ β L c x₀ 0 = 0 := rfl

@[simp, grind =]
theorem aineEpochAnchor_succ (F : E → ℝ) (oracle : E → E × ℝ) (D₀ β L c : ℝ) (x₀ : E)
    (j : ℕ) :
    aineEpochAnchor F oracle D₀ β L c x₀ (j + 1) =
      let s := aineRun F oracle D₀ β L c x₀ (j + 1)
      if j + 1 = 1 ∨ s.A > 2 * s.AAnchor then j + 1 else aineEpochAnchor F oracle D₀ β L c x₀ j :=
  rfl

/-- Monotonicity and upper bound `aineEpochAnchor ... a ≤ aineEpochAnchor ... b ≤ b` for
`1 ≤ a ≤ b`. -/
theorem aineEpochAnchor_mono (F : E → ℝ) (oracle : E → E × ℝ) (D₀ β L c : ℝ) (x₀ : E) :
    ∀ {a b : ℕ}, 1 ≤ a → a ≤ b →
      aineEpochAnchor F oracle D₀ β L c x₀ a ≤ aineEpochAnchor F oracle D₀ β L c x₀ b ∧
        aineEpochAnchor F oracle D₀ β L c x₀ b ≤ b := by
  have hle_self : ∀ m : ℕ, aineEpochAnchor F oracle D₀ β L c x₀ m ≤ m := by
    intro m
    induction m with
    | zero => simp
    | succ k ih =>
      simp only [aineEpochAnchor_succ]
      split_ifs <;> omega
  intro a b ha hab
  refine ⟨?_, hle_self b⟩
  induction b with
  | zero => omega
  | succ p ih =>
    rcases eq_or_lt_of_le hab with rfl | hap
    · rfl
    · have hle_p := ih (Nat.lt_succ_iff.mp hap)
      simp only [aineEpochAnchor_succ]
      split_ifs
      · exact (hle_self a).trans (by omega)
      · exact hle_p

/-- Anchor invariants along `aineRun`: constant anchored guess within each epoch and `A ≤ 2 * A_s`
before any refresh. -/
theorem aineEpochAnchor_invariants {F : E → ℝ} {oracle : E → E × ℝ} {D₀ β L c : ℝ}
    (x₀ : E) :
    ∀ j : ℕ, 1 ≤ j →
      let e := aineEpochAnchor F oracle D₀ β L c x₀ j
      1 ≤ e ∧ e ≤ j ∧
      (aineRun F oracle D₀ β L c x₀ (j + 1)).AAnchor = (aineRun F oracle D₀ β L c x₀ e).A ∧
      (aineRun F oracle D₀ β L c x₀ (j + 1)).lamAnchor =
        2 * c * β + c * (D₀ * L ^ 2 / (aineRun F oracle D₀ β L c x₀ e).A ^ ((3 : ℝ) / 2)) ^
          ((2 : ℝ) / 7) ∧
      aineGuess D₀ β L c (aineRun F oracle D₀ β L c x₀ j) =
        2 * c * β + c * (D₀ * L ^ 2 / (aineRun F oracle D₀ β L c x₀ e).A ^ ((3 : ℝ) / 2)) ^
          ((2 : ℝ) / 7) ∧
      (j ≥ 2 → e < j →
        (aineRun F oracle D₀ β L c x₀ j).A ≤ 2 * (aineRun F oracle D₀ β L c x₀ e).A) := by
  intro j hj
  induction j, hj using Nat.le_induction with
  | base =>
    have he1 : aineEpochAnchor F oracle D₀ β L c x₀ 1 = 1 := by simp
    have hstep1 : (aineRun F oracle D₀ β L c x₀ 1).step = 1 :=
      aineRun_step_eq F oracle D₀ β L c x₀ 1
    have hf1 := aineNextStep_fields_of_ne_zero (F := F) (oracle := oracle) (D₀ := D₀) (β := β)
      (L := L) (c := c) (s := aineRun F oracle D₀ β L c x₀ 1) (by rw [hstep1]; omega)
    rw [he1]
    refine ⟨le_rfl, le_rfl, ?_, ?_, ?_, fun h ↦ by omega⟩
    · rw [aineRun_succ]
      simpa [hstep1] using hf1.2.2.2.1
    · rw [aineRun_succ]
      simpa [hstep1, aineGuess_def] using hf1.2.2.2.2
    · rw [aineGuess_def, hstep1]
      simp
  | succ k hk ih =>
    rcases ih with ⟨he_ge, he_le, hAAnc, hlamAnc, _, _⟩
    have hstep_k1 : (aineRun F oracle D₀ β L c x₀ (k + 1)).step = k + 1 :=
      aineRun_step_eq F oracle D₀ β L c x₀ (k + 1)
    have hf_k1 := aineNextStep_fields_of_ne_zero (F := F) (oracle := oracle) (D₀ := D₀) (β := β)
      (L := L) (c := c) (s := aineRun F oracle D₀ β L c x₀ (k + 1)) (by rw [hstep_k1]; omega)
    have hk1_ne1 : k + 1 ≠ 1 := by omega
    by_cases htrig : (aineRun F oracle D₀ β L c x₀ (k + 1)).A >
        2 * (aineRun F oracle D₀ β L c x₀ (k + 1)).AAnchor
    · have he_eq : aineEpochAnchor F oracle D₀ β L c x₀ (k + 1) = k + 1 := by
        rw [aineEpochAnchor_succ]
        dsimp only
        split_ifs with h
        · rfl
        · exact absurd (Or.inr htrig) h
      rw [he_eq]
      refine ⟨by omega, le_rfl, ?_, ?_, ?_, fun _ hlt ↦ by omega⟩
      · rw [aineRun_succ]
        convert hf_k1.2.2.2.1 using 1
        simp only [hstep_k1, hk1_ne1, false_or, htrig, ↓reduceIte]
      · rw [aineRun_succ]
        convert hf_k1.2.2.2.2 using 1
        simp only [hstep_k1, hk1_ne1, false_or, htrig, ↓reduceIte, aineGuess_def]
      · rw [aineGuess_def, hstep_k1]
        simp only [hk1_ne1, false_or, htrig, ↓reduceIte]
    · have he_eq : aineEpochAnchor F oracle D₀ β L c x₀ (k + 1) =
          aineEpochAnchor F oracle D₀ β L c x₀ k := by
        rw [aineEpochAnchor_succ]
        dsimp only
        split_ifs with h
        · exfalso; rcases h with h1 | h2 <;> [exact hk1_ne1 h1; exact htrig h2]
        · rfl
      rw [he_eq]
      have hle_anc : (aineRun F oracle D₀ β L c x₀ (k + 1)).A ≤
          2 * (aineRun F oracle D₀ β L c x₀ (aineEpochAnchor F oracle D₀ β L c x₀ k)).A := by
        rw [← hAAnc]
        exact le_of_not_gt htrig
      have hnot_trig : ¬ (k + 1 = 1 ∨
          (aineRun F oracle D₀ β L c x₀ (k + 1)).A >
            2 * (aineRun F oracle D₀ β L c x₀ (k + 1)).AAnchor) := by
        rintro (h1 | h2) <;> [exact hk1_ne1 h1; exact htrig h2]
      refine ⟨he_ge, Nat.le_succ_of_le he_le, ?_, ?_, ?_, fun _ _ ↦ hle_anc⟩
      · rw [aineRun_succ]
        refine hf_k1.2.2.2.1.trans ?_
        rw [hstep_k1]
        split_ifs
        exact hAAnc
      · rw [aineRun_succ]
        refine hf_k1.2.2.2.2.trans ?_
        rw [hstep_k1]
        split_ifs
        exact hlamAnc
      · rw [aineGuess_def, hstep_k1]
        split_ifs
        exact hlamAnc

/-- Weight doubling across distinct epochs: if `anchor j < anchor k` (`1 ≤ j < k`), then
`2 * A (anchor j) < A (anchor k)`. -/
theorem aineEpochAnchor_strict_double {F : E → ℝ} {oracle : E → E × ℝ} {D₀ β L c : ℝ}
    (hD₀ : 0 < D₀) (hβ : 0 ≤ β) (hL : 0 ≤ L) (hc : 0 < c)
    (horacle : ∀ z : E, let (y, lam) := oracle z; IsInexactMSOracle F β L c z y lam)
    (x₀ : E) :
    ∀ {j k : ℕ}, 1 ≤ j → j < k →
      aineEpochAnchor F oracle D₀ β L c x₀ j < aineEpochAnchor F oracle D₀ β L c x₀ k →
      2 * (aineRun F oracle D₀ β L c x₀ (aineEpochAnchor F oracle D₀ β L c x₀ j)).A <
        (aineRun F oracle D₀ β L c x₀ (aineEpochAnchor F oracle D₀ β L c x₀ k)).A := by
  intro j k hj hjk
  induction k with
  | zero => omega
  | succ m ih =>
    intro hlt
    have hm1 : 1 ≤ m := by omega
    have hinv_m := aineEpochAnchor_invariants (F := F) (oracle := oracle) (D₀ := D₀) (β := β)
      (L := L) (c := c) x₀ m hm1
    have hj_ge1 : 1 ≤ aineEpochAnchor F oracle D₀ β L c x₀ j :=
      (aineEpochAnchor_invariants x₀ j hj).1
    by_cases htrig : m + 1 = 1 ∨
        (aineRun F oracle D₀ β L c x₀ (m + 1)).A >
          2 * (aineRun F oracle D₀ β L c x₀ (m + 1)).AAnchor
    · have hm1_ne1 : m + 1 ≠ 1 := by omega
      have hgt : 2 * (aineRun F oracle D₀ β L c x₀ (m + 1)).AAnchor <
          (aineRun F oracle D₀ β L c x₀ (m + 1)).A := htrig.resolve_left hm1_ne1
      have he_m1 : aineEpochAnchor F oracle D₀ β L c x₀ (m + 1) = m + 1 := by
        rw [aineEpochAnchor_succ]
        dsimp only
        split_ifs
        rfl
      rw [he_m1]
      rw [hinv_m.2.2.1] at hgt
      have hanchor_le : aineEpochAnchor F oracle D₀ β L c x₀ j ≤
          aineEpochAnchor F oracle D₀ β L c x₀ m :=
        (aineEpochAnchor_mono F oracle D₀ β L c x₀ hj (by omega)).1
      have hA_le := aineRun_A_mono hD₀ hβ hL hc horacle x₀ hanchor_le
      linarith
    · have he_m1 : aineEpochAnchor F oracle D₀ β L c x₀ (m + 1) =
          aineEpochAnchor F oracle D₀ β L c x₀ m := by
        rw [aineEpochAnchor_succ]
        dsimp only
        split_ifs
        rfl
      rw [he_m1] at hlt
      have hm_lt : j < m := by
        by_contra hnot
        have : j = m := by omega
        subst this
        omega
      rw [he_m1]
      exact ih hm_lt hlt

end AineEpochBound

section AineStepEstimates

/-- Initial step-0 weight lower bound: `1` is bounded by the weighted sum of `√(β A₁)` and
`(D₀ L ^ 2 A₁ ^ 2) ^ (1 / 7)`. -/
theorem aine_one_le_init_bound {c β L D₀ A₁ : ℝ} (hc : 0 < c) (hβ : 0 ≤ β) (hL : 0 ≤ L)
    (hD₀ : 0 < D₀) (hA₁ : 0 < A₁)
    (hlam₀ : 1 / A₁ ≤ c * (β + L * Real.sqrt ((8 / 3) * D₀))) :
    1 ≤ Real.sqrt (2 * c) * Real.sqrt (β * A₁) +
      2 * c ^ ((2 : ℝ) / 7) * (D₀ * L ^ 2 * A₁ ^ 2) ^ ((1 : ℝ) / 7) := by
  have hsqrt83 : Real.sqrt ((8 / 3 : ℝ) * D₀) ≤ 2 * Real.sqrt D₀ := by
    have h2 : Real.sqrt ((8 / 3 : ℝ) * D₀) ≤ Real.sqrt (4 * D₀) :=
      Real.sqrt_le_sqrt (by linarith)
    have h3 : Real.sqrt (4 * D₀) = 2 * Real.sqrt D₀ := by
      rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    linarith
  have h1 : 1 ≤ c * (β * A₁ + 2 * L * Real.sqrt D₀ * A₁) := by
    have hmul := mul_le_mul_of_nonneg_right hlam₀ hA₁.le
    rw [one_div_mul_cancel hA₁.ne'] at hmul
    have h2 : c * (β + L * Real.sqrt ((8 / 3) * D₀)) * A₁ ≤
        c * (β * A₁ + 2 * L * Real.sqrt D₀ * A₁) := by
      have hinner : β + L * Real.sqrt ((8 / 3) * D₀) ≤ β + L * (2 * Real.sqrt D₀) := by gcongr
      calc c * (β + L * Real.sqrt ((8 / 3) * D₀)) * A₁
          ≤ c * (β + L * (2 * Real.sqrt D₀)) * A₁ := by gcongr
        _ = c * (β * A₁ + 2 * L * Real.sqrt D₀ * A₁) := by ring
    exact hmul.trans h2
  have hX_nn : 0 ≤ Real.sqrt (2 * c) * Real.sqrt (β * A₁) := by positivity
  have hY_nn : 0 ≤ 2 * c ^ ((2 : ℝ) / 7) * (D₀ * L ^ 2 * A₁ ^ 2) ^ ((1 : ℝ) / 7) := by positivity
  by_cases hcase : (1 / 2 : ℝ) ≤ c * (β * A₁)
  · have hsq : 1 ≤ (Real.sqrt (2 * c) * Real.sqrt (β * A₁)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      linarith
    have hrt : 1 ≤ Real.sqrt (2 * c) * Real.sqrt (β * A₁) :=
      (pow_le_pow_iff_left₀ (by norm_num) (by positivity) (by norm_num : 2 ≠ 0)).mp
        (by simpa using hsq)
    linarith
  · have hcase2 : (1 / 2 : ℝ) ≤ c * (2 * L * Real.sqrt D₀ * A₁) := by linarith
    have h4 : 1 ≤ 4 * c * L * Real.sqrt D₀ * A₁ := by linarith
    have h16 : 1 ≤ (16 * c ^ 2) * (D₀ * L ^ 2 * A₁ ^ 2) := by
      have hsq : 1 ^ 2 ≤ (4 * c * L * Real.sqrt D₀ * A₁) ^ 2 :=
        sq_le_sq₀ (by norm_num) (by positivity) |>.mpr h4
      have heq : (4 * c * L * Real.sqrt D₀ * A₁) ^ 2 = (16 * c ^ 2) * (D₀ * L ^ 2 * A₁ ^ 2) := by
        have : Real.sqrt D₀ ^ 2 = D₀ := Real.sq_sqrt hD₀.le
        calc (4 * c * L * Real.sqrt D₀ * A₁) ^ 2
            = 16 * c ^ 2 * L ^ 2 * (Real.sqrt D₀ ^ 2) * A₁ ^ 2 := by ring
          _ = (16 * c ^ 2) * (D₀ * L ^ 2 * A₁ ^ 2) := by rw [this]; ring
      linarith
    have hpow : 1 ≤ ((16 * c ^ 2) * (D₀ * L ^ 2 * A₁ ^ 2)) ^ ((1 : ℝ) / 7) := by
      simpa using Real.rpow_le_rpow (by norm_num) h16 (by norm_num : (0 : ℝ) ≤ 1 / 7)
    rw [Real.mul_rpow (by positivity) (by positivity)] at hpow
    have h16_le : (16 * c ^ 2) ^ ((1 : ℝ) / 7) ≤ 2 * c ^ ((2 : ℝ) / 7) := by
      rw [Real.mul_rpow (by norm_num) (by positivity)]
      have hc2 : (c ^ 2) ^ ((1 : ℝ) / 7) = c ^ ((2 : ℝ) / 7) := by
        rw [← Real.rpow_natCast c 2, ← Real.rpow_mul hc.le]
        norm_num
      have h16_2 : (16 : ℝ) ^ ((1 : ℝ) / 7) ≤ 2 := by
        have hle : (16 : ℝ) ≤ (2 : ℝ) ^ (7 : ℕ) := by norm_num
        have hr := Real.rpow_le_rpow (by norm_num) hle (by norm_num : (0 : ℝ) ≤ 1 / 7)
        rw [← Real.rpow_natCast (2 : ℝ) 7, ← Real.rpow_mul (by norm_num)] at hr
        simpa using hr
      rw [hc2]
      exact mul_le_mul_of_nonneg_right h16_2 (Real.rpow_nonneg hc.le _)
    have hY_le : 1 ≤ 2 * c ^ ((2 : ℝ) / 7) * (D₀ * L ^ 2 * A₁ ^ 2) ^ ((1 : ℝ) / 7) :=
      hpow.trans (mul_le_mul_of_nonneg_right h16_le (Real.rpow_nonneg (by positivity) _))
    linarith

/-- Square-root decoupling of `λ_eff(A) * A` into `√(β A)` and `(D₀ L ^ 2 A ^ 2) ^ (1 / 7)`. -/
theorem rpow_lam_eff_mul_A_sqrt {c β D₀ L A : ℝ} (hc : 0 < c) (hβ : 0 ≤ β)
    (hD₀ : 0 < D₀) (hA : 0 < A) :
    Real.sqrt ((2 * c * β + c * (D₀ * L ^ 2 / A ^ ((3 : ℝ) / 2)) ^ ((2 : ℝ) / 7)) * A) ≤
      Real.sqrt (2 * c) * Real.sqrt (β * A) +
        Real.sqrt c * (D₀ * L ^ 2 * A ^ 2) ^ ((1 : ℝ) / 7) := by
  have hA_term : (D₀ * L ^ 2 / A ^ ((3 : ℝ) / 2)) ^ ((2 : ℝ) / 7) * A =
      (D₀ * L ^ 2 * A ^ 2) ^ ((2 : ℝ) / 7) := by
    rw [Real.div_rpow (by positivity) (by positivity),
      ← Real.rpow_mul hA.le, show ((3 : ℝ) / 2) * ((2 : ℝ) / 7) = (3 : ℝ) / 7 by norm_num,
      div_mul_eq_mul_div, div_eq_iff (Real.rpow_pos_of_pos hA _).ne',
      Real.mul_rpow (by positivity) (sq_nonneg A)]
    have hA_pow : A ^ ((2 : ℝ) * ((2 : ℝ) / 7)) * A ^ ((3 : ℝ) / 7) = A := by
      rw [← Real.rpow_add hA]; norm_num
    have hA2 : (A ^ 2) ^ ((2 : ℝ) / 7) = A ^ ((2 : ℝ) * ((2 : ℝ) / 7)) := by
      rw [← Real.rpow_natCast A 2, ← Real.rpow_mul hA.le]; norm_num
    rw [hA2, mul_assoc, hA_pow]
  have heq : (2 * c * β + c * (D₀ * L ^ 2 / A ^ ((3 : ℝ) / 2)) ^ ((2 : ℝ) / 7)) * A =
      (2 * c) * (β * A) + c * (D₀ * L ^ 2 * A ^ 2) ^ ((2 : ℝ) / 7) := by
    rw [add_mul, mul_assoc c _ A, hA_term]; ring
  rw [heq]
  have hadd_sqrt : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → Real.sqrt (u + v) ≤ Real.sqrt u + Real.sqrt v := by
    intro u v hu hv
    refine (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp ?_
    rw [Real.sq_sqrt (by positivity), add_sq, Real.sq_sqrt hu, Real.sq_sqrt hv]
    linarith [mul_nonneg (by norm_num : (0 : ℝ) ≤ 2)
      (mul_nonneg (Real.sqrt_nonneg u) (Real.sqrt_nonneg v))]
  have h1 := hadd_sqrt ((2 * c) * (β * A)) (c * (D₀ * L ^ 2 * A ^ 2) ^ ((2 : ℝ) / 7))
    (by positivity) (by positivity)
  rw [Real.sqrt_mul (by positivity), Real.sqrt_mul hc.le] at h1
  have h2 : Real.sqrt ((D₀ * L ^ 2 * A ^ 2) ^ ((2 : ℝ) / 7)) =
      (D₀ * L ^ 2 * A ^ 2) ^ ((1 : ℝ) / 7) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]
    norm_num
  rwa [h2] at h1

/-- Small-step (`lam' < lam`) Lyapunov energy lower bound: forces `0 < L` and contributes at least
`(3 / 8) * c * D₀ / (D₀ * L ^ 2 * A_s ^ 2) ^ (1 / 7)`. -/
theorem small_step_lyapunov_lower {D₀ β L c A_s A' yz lam' lam : ℝ}
    (hD₀ : 0 < D₀) (hβ : 0 ≤ β) (hL : 0 ≤ L) (hc : 0 < c) (hA_s : 0 < A_s) (hA' : A_s ≤ A')
    (hyz : 0 ≤ yz)
    (hlam' : lam' = 2 * c * β + c * (D₀ * L ^ 2 / A_s ^ ((3 : ℝ) / 2)) ^ ((2 : ℝ) / 7))
    (hlt : lam' < lam) (hlam_le : lam ≤ c * (β + L * yz)) :
    0 < L ∧
      (3 / 8 : ℝ) * c * D₀ / (D₀ * L ^ 2 * A_s ^ 2) ^ ((1 : ℝ) / 7) ≤
        (3 / 8 : ℝ) * A' * min lam lam' * yz ^ 2 := by
  have h1 : 2 * c * β + c * (D₀ * L ^ 2 / A_s ^ ((3 : ℝ) / 2)) ^ ((2 : ℝ) / 7) <
      c * β + c * L * yz := by linarith
  have h2 : c * (D₀ * L ^ 2 / A_s ^ ((3 : ℝ) / 2)) ^ ((2 : ℝ) / 7) < c * (L * yz) := by
    nlinarith [mul_nonneg hc.le hβ]
  have h3 : (D₀ * L ^ 2 / A_s ^ ((3 : ℝ) / 2)) ^ ((2 : ℝ) / 7) < L * yz :=
    lt_of_mul_lt_mul_left h2 hc.le
  have hL_pos : 0 < L := by
    by_contra hL0
    have : L = 0 := le_antisymm (not_lt.mp hL0) hL
    subst this
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_div] at h3
    have hr_nn : 0 ≤ (0 : ℝ) ^ ((2 : ℝ) / 7) := Real.rpow_nonneg le_rfl _
    linarith
  refine ⟨hL_pos, ?_⟩
  have hyz_lb : (D₀ * L ^ 2 / A_s ^ ((3 : ℝ) / 2)) ^ ((2 : ℝ) / 7) / L < yz :=
    (div_lt_iff₀ hL_pos).mpr (by simpa [mul_comm] using h3)
  have hyz_sq_lb : ((D₀ * L ^ 2 / A_s ^ ((3 : ℝ) / 2)) ^ ((2 : ℝ) / 7)) ^ 2 / L ^ 2 ≤ yz ^ 2 := by
    have hsq := sq_le_sq₀ (div_nonneg (Real.rpow_nonneg (by positivity) _) hL_pos.le) hyz |>.mpr
      hyz_lb.le
    simpa [div_pow] using hsq
  have hlam'_lb : c * (D₀ * L ^ 2 / A_s ^ ((3 : ℝ) / 2)) ^ ((2 : ℝ) / 7) ≤ lam' := by
    rw [hlam']; linarith [mul_nonneg hc.le hβ]
  have hmin : min lam lam' = lam' := min_eq_right hlt.le
  have h_prod : A_s * (c * (D₀ * L ^ 2 / A_s ^ ((3 : ℝ) / 2)) ^ ((2 : ℝ) / 7)) *
      (((D₀ * L ^ 2 / A_s ^ ((3 : ℝ) / 2)) ^ ((2 : ℝ) / 7)) ^ 2 / L ^ 2) =
      c * D₀ / (D₀ * L ^ 2 * A_s ^ 2) ^ ((1 : ℝ) / 7) := by
    set X := D₀ * L ^ 2 / A_s ^ ((3 : ℝ) / 2)
    have hX_pos : 0 < X :=
      div_pos (mul_pos hD₀ (sq_pos_of_pos hL_pos)) (Real.rpow_pos_of_pos hA_s _)
    have hpow3 : X ^ ((2 : ℝ) / 7) * (X ^ ((2 : ℝ) / 7)) ^ 2 = X ^ ((6 : ℝ) / 7) := by
      rw [← Real.rpow_natCast (X ^ ((2 : ℝ) / 7)) 2, ← Real.rpow_mul hX_pos.le,
        ← Real.rpow_add hX_pos]
      norm_num
    have hlhs : A_s * (c * X ^ ((2 : ℝ) / 7)) * ((X ^ ((2 : ℝ) / 7)) ^ 2 / L ^ 2) =
        c * (A_s / L ^ 2) * X ^ ((6 : ℝ) / 7) := by
      calc A_s * (c * X ^ ((2 : ℝ) / 7)) * ((X ^ ((2 : ℝ) / 7)) ^ 2 / L ^ 2)
          = c * (A_s / L ^ 2) * (X ^ ((2 : ℝ) / 7) * (X ^ ((2 : ℝ) / 7)) ^ 2) := by ring
        _ = c * (A_s / L ^ 2) * X ^ ((6 : ℝ) / 7) := by rw [hpow3]
    rw [hlhs]
    have hbase_pos : 0 < D₀ * L ^ 2 * A_s ^ 2 := by positivity
    rw [eq_div_iff (Real.rpow_pos_of_pos hbase_pos _).ne']
    have hX_split : X ^ ((6 : ℝ) / 7) =
        D₀ ^ ((6 : ℝ) / 7) * L ^ ((12 : ℝ) / 7) / A_s ^ ((9 : ℝ) / 7) := by
      dsimp [X]
      rw [Real.div_rpow (by positivity) (by positivity),
        Real.mul_rpow hD₀.le (sq_nonneg L),
        ← Real.rpow_natCast L 2, ← Real.rpow_mul hL_pos.le, ← Real.rpow_mul hA_s.le]
      norm_num
    have hbase_split : (D₀ * L ^ 2 * A_s ^ 2) ^ ((1 : ℝ) / 7) =
        D₀ ^ ((1 : ℝ) / 7) * L ^ ((2 : ℝ) / 7) * A_s ^ ((2 : ℝ) / 7) := by
      rw [Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow hD₀.le (sq_nonneg L),
        ← Real.rpow_natCast L 2, ← Real.rpow_mul hL_pos.le,
        ← Real.rpow_natCast A_s 2, ← Real.rpow_mul hA_s.le]
      norm_num
    rw [hX_split, hbase_split]
    have hD : D₀ ^ ((6 : ℝ) / 7) * D₀ ^ ((1 : ℝ) / 7) = D₀ := by
      rw [← Real.rpow_add hD₀]; norm_num
    have hL2 : L ^ ((12 : ℝ) / 7) * L ^ ((2 : ℝ) / 7) = L ^ 2 := by
      rw [← Real.rpow_add hL_pos]
      norm_num
    have hA1 : A_s ^ ((2 : ℝ) / 7) * A_s = A_s ^ ((9 : ℝ) / 7) := by
      conv_rhs => rw [show (9 : ℝ) / 7 = (2 : ℝ) / 7 + 1 by norm_num]
      rw [Real.rpow_add hA_s, Real.rpow_one]
    calc c * (A_s / L ^ 2) * (D₀ ^ ((6 : ℝ) / 7) * L ^ ((12 : ℝ) / 7) / A_s ^ ((9 : ℝ) / 7)) *
          (D₀ ^ ((1 : ℝ) / 7) * L ^ ((2 : ℝ) / 7) * A_s ^ ((2 : ℝ) / 7))
        = c * (D₀ ^ ((6 : ℝ) / 7) * D₀ ^ ((1 : ℝ) / 7)) *
            ((L ^ ((12 : ℝ) / 7) * L ^ ((2 : ℝ) / 7)) / L ^ 2) *
            ((A_s ^ ((2 : ℝ) / 7) * A_s) / A_s ^ ((9 : ℝ) / 7)) := by ring
      _ = c * D₀ * (L ^ 2 / L ^ 2) * (A_s ^ ((9 : ℝ) / 7) / A_s ^ ((9 : ℝ) / 7)) := by
            rw [hD, hL2, hA1]
      _ = c * D₀ := by
            rw [div_self (sq_pos_of_pos hL_pos).ne',
              div_self (Real.rpow_pos_of_pos hA_s _).ne', mul_one, mul_one]
  rw [hmin]
  have h1_le : (3 / 8 : ℝ) * c * D₀ / (D₀ * L ^ 2 * A_s ^ 2) ^ ((1 : ℝ) / 7) =
      (3 / 8 : ℝ) * (A_s * (c * (D₀ * L ^ 2 / A_s ^ ((3 : ℝ) / 2)) ^ ((2 : ℝ) / 7)) *
        (((D₀ * L ^ 2 / A_s ^ ((3 : ℝ) / 2)) ^ ((2 : ℝ) / 7)) ^ 2 / L ^ 2)) := by
    rw [h_prod]; ring
  rw [h1_le]
  have h2_le : (3 / 8 : ℝ) * (A_s * (c * (D₀ * L ^ 2 / A_s ^ ((3 : ℝ) / 2)) ^ ((2 : ℝ) / 7)) *
      (((D₀ * L ^ 2 / A_s ^ ((3 : ℝ) / 2)) ^ ((2 : ℝ) / 7)) ^ 2 / L ^ 2)) ≤
      (3 / 8 : ℝ) * (A' * lam' * yz ^ 2) := by
    have hlam'_nn : 0 ≤ lam' :=
      (mul_nonneg hc.le (Real.rpow_nonneg
        (div_nonneg (mul_nonneg hD₀.le (sq_nonneg L)) (Real.rpow_nonneg hA_s.le _)) _)).trans
        hlam'_lb
    have hnn_term : 0 ≤ A' * lam' := mul_nonneg (le_trans hA_s.le hA') hlam'_nn
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    refine mul_le_mul ?_ hyz_sq_lb (div_nonneg (sq_nonneg _) (sq_nonneg L)) hnn_term
    exact mul_le_mul hA' hlam'_lb (mul_nonneg hc.le (Real.rpow_nonneg (by positivity) _))
      (le_trans hA_s.le hA')
  linarith

/-- Geometric doubling bound across the finite set `S` of epoch starts. -/
theorem aine_filter_double_prod {S : Finset ℕ} {A : ℕ → ℝ}
    (hA_double : ∀ s₁ ∈ S, ∀ s₂ ∈ S, s₁ < s₂ → 2 * A s₁ < A s₂) {A_top : ℝ}
    (hA_top : ∀ s ∈ S, A s ≤ A_top) :
    ∀ s ∈ S, 2 ^ (S.filter (fun s' ↦ s < s')).card * A s ≤ A_top := by
  have hstrong : ∀ k : ℕ, ∀ s ∈ S, (S.filter (fun s' ↦ s < s')).card = k →
      2 ^ k * A s ≤ A_top := by
    intro k
    induction k with
    | zero =>
      intro s hs _
      simpa using hA_top s hs
    | succ m ih =>
      intro s hs hcard
      have hne : (S.filter (fun s' ↦ s < s')).Nonempty := by
        rw [← Finset.card_pos, hcard]; omega
      let s_min := (S.filter (fun s' ↦ s < s')).min' hne
      have hs_min_mem : s_min ∈ S.filter (fun s' ↦ s < s') := Finset.min'_mem _ hne
      have hs_min_S : s_min ∈ S := (Finset.mem_filter.mp hs_min_mem).1
      have hs_lt : s < s_min := (Finset.mem_filter.mp hs_min_mem).2
      have hsub : S.filter (fun s' ↦ s_min < s') = (S.filter (fun s' ↦ s < s')).erase s_min := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_erase]
        constructor
        · rintro ⟨hxS, hxs⟩
          exact ⟨hxs.ne', hxS, hs_lt.trans hxs⟩
        · rintro ⟨hxne, hxS, hxs⟩
          have hle : s_min ≤ x := Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨hxS, hxs⟩)
          exact ⟨hxS, lt_of_le_of_ne hle hxne.symm⟩
      have hcard_min : (S.filter (fun s' ↦ s_min < s')).card = m := by
        rw [hsub, Finset.card_erase_of_mem hs_min_mem, hcard]; simp
      have hih := ih s_min hs_min_S hcard_min
      have hdoub := hA_double s hs s_min hs_min_S hs_lt
      calc 2 ^ (m + 1) * A s = 2 ^ m * (2 * A s) := by ring
        _ ≤ 2 ^ m * A s_min := mul_le_mul_of_nonneg_left hdoub.le (by positivity)
        _ ≤ A_top := hih
  intro s hs
  exact hstrong _ s hs rfl

/-- Injectivity of the reverse rank map `s ↦ #{s' ∈ S | s < s'}` on `S`. -/
theorem aine_filter_injOn {S : Finset ℕ} :
    Set.InjOn (fun s ↦ (S.filter (fun s' ↦ s < s')).card) (S : Set ℕ) := by
  intro s₁ hs₁ s₂ hs₂ heq
  rcases lt_trichotomy s₁ s₂ with hlt | rfl | hgt
  · have hssub : S.filter (fun s' ↦ s₂ < s') ⊂ S.filter (fun s' ↦ s₁ < s') := by
      rw [Finset.ssubset_iff_of_subset]
      · exact ⟨s₂, Finset.mem_filter.mpr ⟨hs₂, hlt⟩, fun h ↦ (Finset.mem_filter.mp h).2.false⟩
      · intro x hx
        rw [Finset.mem_filter] at hx ⊢
        exact ⟨hx.1, hlt.trans hx.2⟩
    exact absurd heq (Finset.card_lt_card hssub).ne'
  · rfl
  · have hssub : S.filter (fun s' ↦ s₁ < s') ⊂ S.filter (fun s' ↦ s₂ < s') := by
      rw [Finset.ssubset_iff_of_subset]
      · exact ⟨s₁, Finset.mem_filter.mpr ⟨hs₁, hgt⟩, fun h ↦ (Finset.mem_filter.mp h).2.false⟩
      · intro x hx
        rw [Finset.mem_filter] at hx ⊢
        exact ⟨hx.1, hgt.trans hx.2⟩
    exact absurd heq (Finset.card_lt_card hssub).ne

/-- Strict upper bound `#{s' ∈ S | s < s'} < S.card` for `s ∈ S`. -/
theorem aine_filter_card_lt {S : Finset ℕ} {s : ℕ} (hs : s ∈ S) :
    (S.filter (fun s' ↦ s < s')).card < S.card := by
  have hssub : S.filter (fun s' ↦ s < s') ⊂ S := by
    rw [Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)]
    exact ⟨s, hs, fun h ↦ (Finset.mem_filter.mp h).2.false⟩
  exact Finset.card_lt_card hssub

/-- Geometric doubling bound `2 ^ R.card * A 1 ≤ A t` across singleton doubling epochs `R`. -/
theorem aine_single_double_prod {R : Finset ℕ} {A : ℕ → ℝ}
    (hA_mono : ∀ {j k}, j ≤ k → A j ≤ A k)
    (hR_double : ∀ s ∈ R, 2 * A s < A (s + 1)) {t : ℕ} (ht : 1 ≤ t)
    (hR_lt : ∀ s ∈ R, s + 1 ≤ t) (hR_ge : ∀ s ∈ R, 1 ≤ s) :
    2 ^ R.card * A 1 ≤ A t := by
  have hgen : ∀ (k : ℕ) (R' : Finset ℕ) (lo : ℕ), R'.card = k → lo ≤ t →
      (∀ s ∈ R', lo ≤ s) → (∀ s ∈ R', 2 * A s < A (s + 1)) →
      (∀ s ∈ R', s + 1 ≤ t) → 2 ^ k * A lo ≤ A t := by
    intro k
    induction k with
    | zero =>
      intro R' lo _ hlot _ _ _
      simpa using hA_mono hlot
    | succ m ih =>
      intro R' lo hcard hlot hlo hdoub hlt
      have hne : R'.Nonempty := by rw [← Finset.card_pos, hcard]; omega
      let s_min := R'.min' hne
      have hs_mem : s_min ∈ R' := Finset.min'_mem R' hne
      have hcard' : (R'.erase s_min).card = m := by
        rw [Finset.card_erase_of_mem hs_mem, hcard]; simp
      have hih := ih (R'.erase s_min) (s_min + 1) hcard' (hlt s_min hs_mem)
        (fun s hs ↦ by
          have hs' := Finset.mem_erase.mp hs
          have hle := Finset.min'_le R' s hs'.2
          omega)
        (fun s hs ↦ hdoub s (Finset.mem_erase.mp hs).2)
        (fun s hs ↦ hlt s (Finset.mem_erase.mp hs).2)
      have hA_lo : A lo ≤ A s_min := hA_mono (hlo s_min hs_mem)
      calc 2 ^ (m + 1) * A lo = 2 ^ m * (2 * A lo) := by ring
        _ ≤ 2 ^ m * (2 * A s_min) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ ≤ 2 ^ m * A (s_min + 1) :=
            mul_le_mul_of_nonneg_left (hdoub s_min hs_mem).le (by positivity)
        _ ≤ A t := hih
  exact hgen R.card R 1 rfl ht hR_ge hR_double hR_lt

end AineStepEstimates

end Optimization
