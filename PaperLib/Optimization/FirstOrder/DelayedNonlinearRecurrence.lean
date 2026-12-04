/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Delayed Nonlinear Geometric Recurrences in Optimization

General theory of scalar delayed nonlinear geometric recurrences of the form
\[
  R(k + 1) \le p\, R(k) + \sum_{j = 0}^{J - 1} q_j m_{1, j}(k)
    \sup_{\ell \in W(k, m_{2, j}(k))} R(\ell)^{\eta_j},
\]
with $0 < p < \delta < 1$, $\eta_j \ge \eta > 1$, $\log m_{1,j}(k) \le c_0 + c_1 \log k$
($k \ge 1$), and $m_{2,j}(k) \le m_0 + \bigl(\frac{\eta - 1}{\eta} - \beta\bigr) k$ ($\beta > 0$).

## Main declarations

- **Delay window**: `PaperLib.Optimization.delayWindow`, `_def`, `self_mem_delayWindow`,
  `delayWindow_nonempty`, `le_of_mem_delayWindow`, `mem_delayWindow_iff`,
  `max_sub_le_of_mem_delayWindow`, `delayWindow_zero_right`.
- **Majorant recurrence**: `PaperLib.Optimization.delayedRecurrenceMajorant`, `_zero`, `_succ`,
  `_def`, `_nonneg`, `_pos`, `mul_le_delayedRecurrenceMajorant_succ`,
  `pow_mul_le_delayedRecurrenceMajorant`, `le_delayedRecurrenceMajorant`, `_eq_zero_of_zero`.
- **Threshold exponent**: `PaperLib.Optimization.delayedRecurrenceThreshold`, `_def`,
  `bddBelow_delayedRecurrenceThreshold`, `_le`, `_nonpos`.
- **Convergence and rate**: `PaperLib.Optimization.delayed_nonlinear_pow_le`,
  `PaperLib.Optimization.delayedRecurrenceMajorant_tendsto_ratio`,
  `PaperLib.Optimization.exists_delayed_nonlinear_majorant_tendsto`.
- **Calculus lower bound**:
  `PaperLib.Optimization.delayedRecurrenceThreshold_term_ge_calculus_of_pos`,
  `PaperLib.Optimization.min_exp_calculus_le_rpow_neg_delayedRecurrenceThreshold`,
  `PaperLib.Optimization.delayedRecurrenceThreshold_ge_calculus`, `_beta`.
- **Sharpness counterexamples**:
  `PaperLib.Optimization.delayedRecurrenceMajorant_zero_init_ratio_ne`,
  `PaperLib.Optimization.exists_delayedRecurrenceThreshold_calculus_k_zero_counterexample`.
-/

public section

open Filter Finset
open scoped Topology

namespace PaperLib.Optimization

/-! ### Delay index window -/

section DelayWindow

/-- Finite index window `[min k ⌈max 0 (k - d)⌉₊, k]` of historical iterates within delay `d`
of step `k`. Guarded by `min k ...` so `k` belongs to the window unconditionally. -/
noncomputable def delayWindow (k : ℕ) (d : ℝ) : Finset ℕ :=
  Finset.Icc (min k (Nat.ceil (max (0 : ℝ) ((k : ℝ) - d)))) k

/-- Definitional equality unfolding `PaperLib.Optimization.delayWindow`. -/
lemma delayWindow_def (k : ℕ) (d : ℝ) :
    delayWindow k d = Finset.Icc (min k (Nat.ceil (max (0 : ℝ) ((k : ℝ) - d)))) k := by rfl

/-- The current index `k` unconditionally belongs to `delayWindow k d`. -/
@[simp] lemma self_mem_delayWindow (k : ℕ) (d : ℝ) : k ∈ delayWindow k d :=
  Finset.mem_Icc.mpr ⟨min_le_left _ _, le_rfl⟩

/-- The delay window `delayWindow k d` is unconditionally nonempty (containing `k`). -/
lemma delayWindow_nonempty (k : ℕ) (d : ℝ) : (delayWindow k d).Nonempty :=
  ⟨k, self_mem_delayWindow k d⟩

/-- Every index `ℓ` in `delayWindow k d` satisfies `ℓ ≤ k`. -/
lemma le_of_mem_delayWindow {k ℓ : ℕ} {d : ℝ} (hℓ : ℓ ∈ delayWindow k d) : ℓ ≤ k :=
  (Finset.mem_Icc.mp hℓ).2

/-- Membership characterization of `delayWindow k d` when the delay `d` is nonnegative. -/
lemma mem_delayWindow_iff {k ℓ : ℕ} {d : ℝ} (hd : 0 ≤ d) :
    ℓ ∈ delayWindow k d ↔ ℓ ≤ k ∧ max (0 : ℝ) ((k : ℝ) - d) ≤ (ℓ : ℝ) := by
  have hceil := Nat.ceil_le.mpr (max_le (Nat.cast_nonneg k) (sub_le_self (k : ℝ) hd))
  rw [delayWindow_def, min_eq_right hceil, Finset.mem_Icc, Nat.ceil_le, and_comm]

/-- Any index `ℓ ∈ delayWindow k d` with `0 ≤ d` satisfies `max 0 (k - d) ≤ ℓ`. -/
lemma max_sub_le_of_mem_delayWindow {k ℓ : ℕ} {d : ℝ} (hd : 0 ≤ d)
    (hℓ : ℓ ∈ delayWindow k d) : max (0 : ℝ) ((k : ℝ) - d) ≤ (ℓ : ℝ) :=
  ((mem_delayWindow_iff hd).mp hℓ).2

/-- At zero delay, `delayWindow k 0` collapses to the singleton `{k}`. -/
@[simp] lemma delayWindow_zero_right (k : ℕ) : delayWindow k 0 = {k} := by
  have hceil : Nat.ceil (max (0 : ℝ) ((k : ℝ) - 0)) = k := by
    rw [sub_zero, max_eq_right (Nat.cast_nonneg k), Nat.ceil_natCast]
  rw [delayWindow_def, hceil, min_self, Finset.Icc_self]

end DelayWindow

/-! ### Delayed nonlinear majorant recurrence -/

section DelayedMajorant

private lemma finset_attach_sup'_eq {α β : Type*} [LinearOrder β] (s : Finset α)
    (hs : s.Nonempty) (f : α → β) :
    s.attach.sup' (Finset.attach_nonempty_iff.mpr hs) (fun a ↦ f a.1) = s.sup' hs f :=
  le_antisymm (Finset.sup'_le _ _ fun a _ ↦ Finset.le_sup' f a.2)
    (Finset.sup'_le _ _ fun a ha ↦ Finset.le_sup' (fun x : {x // x ∈ s} ↦ f x.1)
      (Finset.mem_attach s ⟨a, ha⟩))

/-- Exact majorant recurrence sequence `Rbar` initialized at `R₀` with linear contraction factor
`p`, channel weights `q`, exponents `η`, polynomial weights `m₁`, and delays `m₂`. -/
noncomputable def delayedRecurrenceMajorant (R₀ p : ℝ) {J : ℕ} (q η : Fin J → ℝ)
    (m₁ m₂ : Fin J → ℕ → ℝ) : ℕ → ℝ
  | 0 => R₀
  | k + 1 => p * delayedRecurrenceMajorant R₀ p q η m₁ m₂ k +
      ∑ j : Fin J, q j * m₁ j k * (delayWindow k (m₂ j k)).attach.sup'
        (Finset.attach_nonempty_iff.mpr (delayWindow_nonempty k (m₂ j k)))
        (fun ℓ ↦ (delayedRecurrenceMajorant R₀ p q η m₁ m₂ ℓ.1) ^ (η j))
termination_by k => k
decreasing_by · exact Nat.lt_succ_self k
              · exact Nat.lt_succ_of_le (le_of_mem_delayWindow ℓ.2)

/-- Initial value of `PaperLib.Optimization.delayedRecurrenceMajorant` at step `0`. -/
@[simp, grind =] lemma delayedRecurrenceMajorant_zero (R₀ p : ℝ) {J : ℕ} (q η : Fin J → ℝ)
    (m₁ m₂ : Fin J → ℕ → ℝ) : delayedRecurrenceMajorant R₀ p q η m₁ m₂ 0 = R₀ := by
  rw [delayedRecurrenceMajorant]

/-- Step relation of `PaperLib.Optimization.delayedRecurrenceMajorant` at step `k + 1`. -/
@[simp, grind =] lemma delayedRecurrenceMajorant_succ (R₀ p : ℝ) {J : ℕ} (q η : Fin J → ℝ)
    (m₁ m₂ : Fin J → ℕ → ℝ) (k : ℕ) :
    delayedRecurrenceMajorant R₀ p q η m₁ m₂ (k + 1) =
      p * delayedRecurrenceMajorant R₀ p q η m₁ m₂ k +
        ∑ j : Fin J, q j * m₁ j k *
          (delayWindow k (m₂ j k)).sup' (delayWindow_nonempty k (m₂ j k))
            (fun ℓ ↦ (delayedRecurrenceMajorant R₀ p q η m₁ m₂ ℓ) ^ (η j)) := by
  rw [delayedRecurrenceMajorant]; congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_; congr 1
  exact finset_attach_sup'_eq _ _ (fun ℓ ↦ (delayedRecurrenceMajorant R₀ p q η m₁ m₂ ℓ) ^ (η j))

/-- Piecewise unfolding equation for `PaperLib.Optimization.delayedRecurrenceMajorant`. -/
lemma delayedRecurrenceMajorant_def (R₀ p : ℝ) {J : ℕ} (q η : Fin J → ℝ)
    (m₁ m₂ : Fin J → ℕ → ℝ) (k : ℕ) :
    delayedRecurrenceMajorant R₀ p q η m₁ m₂ k = match k with
      | 0 => R₀
      | n + 1 => p * delayedRecurrenceMajorant R₀ p q η m₁ m₂ n +
          ∑ j : Fin J, q j * m₁ j n * (delayWindow n (m₂ j n)).sup'
            (delayWindow_nonempty n (m₂ j n))
            (fun ℓ ↦ (delayedRecurrenceMajorant R₀ p q η m₁ m₂ ℓ) ^ (η j)) := by
  cases k with | zero => simp | succ n => simp

private lemma delayedSum_nonneg {J : ℕ} {q η : Fin J → ℝ} {m₁ : Fin J → ℝ} {m₂ : Fin J → ℕ → ℝ}
    {f : ℕ → ℝ} {k : ℕ} (hq : ∀ j, 0 ≤ q j) (hm₁ : ∀ j, 0 ≤ m₁ j) (hf : 0 ≤ f k) :
    0 ≤ ∑ j : Fin J, q j * m₁ j * (delayWindow k (m₂ j k)).sup' (delayWindow_nonempty k (m₂ j k))
      (fun ℓ ↦ f ℓ ^ η j) :=
  Finset.sum_nonneg fun j _ ↦ mul_nonneg (mul_nonneg (hq j) (hm₁ j))
    ((Real.rpow_nonneg hf (η j)).trans (Finset.le_sup' (fun ℓ ↦ f ℓ ^ η j)
      (self_mem_delayWindow k (m₂ j k))))

/-- Nonnegativity of `delayedRecurrenceMajorant` from nonnegative parameters and initial value. -/
theorem delayedRecurrenceMajorant_nonneg {R₀ p : ℝ} {J : ℕ} {q η : Fin J → ℝ}
    {m₁ m₂ : Fin J → ℕ → ℝ} (hR₀ : 0 ≤ R₀) (hp : 0 ≤ p) (hq : ∀ j, 0 ≤ q j)
    (hm₁ : ∀ j k, 0 ≤ m₁ j k) : ∀ k : ℕ, 0 ≤ delayedRecurrenceMajorant R₀ p q η m₁ m₂ k := by
  intro k; induction k with | zero => simpa using hR₀ | succ k ih =>
    rw [delayedRecurrenceMajorant_succ]
    exact add_nonneg (mul_nonneg hp ih) (delayedSum_nonneg hq (fun j ↦ hm₁ j k) ih)

/-- Strict positivity of `delayedRecurrenceMajorant` from `0 < R₀`, `0 < p`, and nonnegative
nonlinear channel coefficients. -/
theorem delayedRecurrenceMajorant_pos {R₀ p : ℝ} {J : ℕ} {q η : Fin J → ℝ}
    {m₁ m₂ : Fin J → ℕ → ℝ} (hR₀ : 0 < R₀) (hp : 0 < p) (hq : ∀ j, 0 ≤ q j)
    (hm₁ : ∀ j k, 0 ≤ m₁ j k) : ∀ k : ℕ, 0 < delayedRecurrenceMajorant R₀ p q η m₁ m₂ k := by
  intro k; induction k with | zero => simpa using hR₀ | succ k ih =>
    rw [delayedRecurrenceMajorant_succ]
    linarith [mul_pos hp ih, delayedSum_nonneg (η := η) (m₂ := m₂) hq (fun j ↦ hm₁ j k) ih.le]

/-- One-step linear lower bound `p * Rbar k ≤ Rbar (k + 1)`. -/
theorem mul_le_delayedRecurrenceMajorant_succ {R₀ p : ℝ} {J : ℕ} {q η : Fin J → ℝ}
    {m₁ m₂ : Fin J → ℕ → ℝ} (hR₀ : 0 ≤ R₀) (hp : 0 ≤ p) (hq : ∀ j, 0 ≤ q j)
    (hm₁ : ∀ j k, 0 ≤ m₁ j k) (k : ℕ) :
    p * delayedRecurrenceMajorant R₀ p q η m₁ m₂ k ≤
      delayedRecurrenceMajorant R₀ p q η m₁ m₂ (k + 1) := by
  rw [delayedRecurrenceMajorant_succ]
  exact le_add_of_nonneg_right (delayedSum_nonneg hq (fun j ↦ hm₁ j k)
    (delayedRecurrenceMajorant_nonneg (η := η) (m₂ := m₂) hR₀ hp hq hm₁ k))

/-- Geometric lower bound `p ^ k * R₀ ≤ delayedRecurrenceMajorant R₀ p q η m₁ m₂ k`. -/
theorem pow_mul_le_delayedRecurrenceMajorant {R₀ p : ℝ} {J : ℕ} {q η : Fin J → ℝ}
    {m₁ m₂ : Fin J → ℕ → ℝ} (hR₀ : 0 ≤ R₀) (hp : 0 ≤ p) (hq : ∀ j, 0 ≤ q j)
    (hm₁ : ∀ j k, 0 ≤ m₁ j k) :
    ∀ k : ℕ, p ^ k * R₀ ≤ delayedRecurrenceMajorant R₀ p q η m₁ m₂ k := by
  intro k; induction k with | zero => simp | succ k ih =>
    exact ((mul_le_mul_of_nonneg_left ih hp).trans_eq' (by ring)).trans
      (mul_le_delayedRecurrenceMajorant_succ hR₀ hp hq hm₁ k)

/-- Any nonnegative sequence satisfying the delayed nonlinear recurrence inequality with `R 0 ≤ R₀`
and nonnegative exponents `η j ≥ 0` is bounded pointwise by `delayedRecurrenceMajorant`. -/
theorem le_delayedRecurrenceMajorant {R₀ p : ℝ} {J : ℕ} {q η : Fin J → ℝ}
    {m₁ m₂ : Fin J → ℕ → ℝ} {R : ℕ → ℝ} (hR0 : R 0 ≤ R₀) (hR_nn : ∀ k, 0 ≤ R k)
    (hp : 0 ≤ p) (hq : ∀ j, 0 ≤ q j) (hη : ∀ j, 0 ≤ η j) (hm₁ : ∀ j k, 0 ≤ m₁ j k)
    (hrec : ∀ k, R (k + 1) ≤ p * R k + ∑ j : Fin J, q j * m₁ j k *
      (delayWindow k (m₂ j k)).sup' (delayWindow_nonempty k (m₂ j k)) (fun ℓ ↦ R ℓ ^ η j)) :
    ∀ k : ℕ, R k ≤ delayedRecurrenceMajorant R₀ p q η m₁ m₂ k := by
  intro k; induction k using Nat.strong_induction_on with
  | ind k ih => cases k with | zero => simpa using hR0 | succ k =>
      rw [delayedRecurrenceMajorant_succ]
      refine (hrec k).trans (add_le_add (mul_le_mul_of_nonneg_left (ih k (Nat.lt_succ_self k)) hp)
        (Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (Finset.sup'_le _ _ fun ℓ hℓ ↦
          (Real.rpow_le_rpow (hR_nn ℓ) (ih ℓ (Nat.lt_succ_of_le (le_of_mem_delayWindow hℓ)))
            (hη j)).trans (Finset.le_sup' (fun m ↦ delayedRecurrenceMajorant R₀ p q η m₁ m₂ m ^ η j)
            hℓ)) (mul_nonneg (hq j) (hm₁ j k))))

/-- When initialized at `R₀ = 0` with nonzero exponents `η j ≠ 0`, the majorant sequence
vanishes identically. -/
theorem delayedRecurrenceMajorant_eq_zero_of_zero (p : ℝ) {J : ℕ} (q η : Fin J → ℝ)
    (m₁ m₂ : Fin J → ℕ → ℝ) (hη : ∀ j, η j ≠ 0) :
    ∀ k : ℕ, delayedRecurrenceMajorant 0 p q η m₁ m₂ k = 0 := by
  intro k; induction k using Nat.strong_induction_on with
  | ind k ih => cases k with | zero => simp | succ k =>
      rw [delayedRecurrenceMajorant_succ, ih k (Nat.lt_succ_self k), mul_zero, zero_add]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hsup : (delayWindow k (m₂ j k)).sup' (delayWindow_nonempty k (m₂ j k))
          (fun ℓ ↦ (delayedRecurrenceMajorant 0 p q η m₁ m₂ ℓ) ^ (η j)) = 0 := by
        refine le_antisymm (Finset.sup'_le _ _ fun ℓ hℓ ↦ ?_) ?_
        · rw [ih ℓ (Nat.lt_succ_of_le (le_of_mem_delayWindow hℓ)), Real.zero_rpow (hη j)]
        · have h0 := Finset.le_sup' (fun ℓ ↦ (delayedRecurrenceMajorant 0 p q η m₁ m₂ ℓ) ^ (η j))
            (self_mem_delayWindow k (m₂ j k))
          rwa [ih k (Nat.lt_succ_self k), Real.zero_rpow (hη j)] at h0
      rw [hsup, mul_zero]

end DelayedMajorant

/-! ### Threshold exponent -/

section DelayedThreshold

/-- Threshold exponent `ξ_j⋆(δ)` governing the admissible channel coefficient `q_j`. -/
noncomputable def delayedRecurrenceThreshold (δ ηj : ℝ) (m1j m2j : ℕ → ℝ) : ℝ :=
  sInf { r : ℝ |
    ∃ k : ℕ, r = Real.log (m1j k) / Real.log δ + ηj * max 0 ((k : ℝ) - m2j k) - (k : ℝ) }

/-- Definitional equality unfolding `PaperLib.Optimization.delayedRecurrenceThreshold`. -/
lemma delayedRecurrenceThreshold_def (δ ηj : ℝ) (m1j m2j : ℕ → ℝ) :
    delayedRecurrenceThreshold δ ηj m1j m2j = sInf { r : ℝ |
      ∃ k : ℕ, r = Real.log (m1j k) / Real.log δ + ηj * max 0 ((k : ℝ) - m2j k) - (k : ℝ) } := by
  rfl

private lemma linear_sub_log_ge_const {A B x : ℝ} (hA : 0 < A) (hB : 0 < B) (hx : 0 < x) :
    A * (1 + Real.log (B / A)) ≤ B * x - A * Real.log x := by
  have hlog := Real.log_le_sub_one_of_pos (mul_pos (div_pos hB hA) hx)
  rw [Real.log_mul (div_pos hB hA).ne' hx.ne'] at hlog
  have hmul := mul_le_mul_of_nonneg_left hlog hA.le
  have hcancel : A * ((B / A) * x - 1) = B * x - A := by field_simp [hA.ne']
  linarith

private lemma delay_slope_linear_le {η β m₀ d k : ℝ} (hη : 0 < η)
    (hm : d ≤ m₀ + ((η - 1) / η - β) * k) :
    (1 + η * β) * k - η * m₀ ≤ η * (k - d) := by
  have hm2k := mul_le_mul_of_nonneg_left hm hη.le
  have hlin : η * (k - (m₀ + ((η - 1) / η - β) * k)) = (1 + η * β) * k - η * m₀ := by
    field_simp [hη.ne']; ring
  linarith

private lemma threshold_term_ge_of_pos {δ η ηj β c₀ c₁ m₀ : ℝ} {m1j m2j : ℕ → ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hη : 1 < η) (hηj : η ≤ ηj) (hβ : 0 < β) (hc₁ : 0 < c₁)
    (hlog : ∀ k ≥ 1, Real.log (m1j k) ≤ c₀ + c₁ * Real.log k)
    (hm₂ : ∀ k : ℕ, m2j k ≤ m₀ + ((η - 1) / η - β) * k) {k : ℕ} (hk : 1 ≤ k) :
    c₀ / Real.log δ - η * m₀ + (-c₁ / Real.log δ) * (1 + Real.log ((η * β) / (-c₁ / Real.log δ))) ≤
      Real.log (m1j k) / Real.log δ + ηj * max 0 ((k : ℝ) - m2j k) - (k : ℝ) := by
  have hlogδ := Real.log_neg hδ0 hδ1; have hη0 := zero_lt_one.trans hη
  have h1 : (c₀ + c₁ * Real.log k) / Real.log δ ≤ Real.log (m1j k) / Real.log δ := by
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul_of_nonpos_right (hlog k hk) (inv_nonpos.mpr hlogδ.le)
  have h2 : η * ((k : ℝ) - m2j k) ≤ ηj * max 0 ((k : ℝ) - m2j k) :=
    (mul_le_mul_of_nonneg_left (le_max_right _ _) hη0.le).trans
      (mul_le_mul_of_nonneg_right hηj (le_max_left _ _))
  have hslope := delay_slope_linear_le hη0 (hm₂ k)
  have hA : 0 < -c₁ / Real.log δ :=
    (show -c₁ / Real.log δ = c₁ / (-Real.log δ) by ring) ▸ div_pos hc₁ (neg_pos.mpr hlogδ)
  have hcalc := linear_sub_log_ge_const hA (mul_pos hη0 hβ) (Nat.cast_pos.mpr hk)
  have hdiv : (c₀ + c₁ * Real.log k) / Real.log δ =
      c₀ / Real.log δ - (-c₁ / Real.log δ) * Real.log k := by ring
  linarith

/-- Lower boundedness of the set defining `delayedRecurrenceThreshold`. -/
theorem bddBelow_delayedRecurrenceThreshold {δ η ηj β c₀ c₁ m₀ : ℝ} {m1j m2j : ℕ → ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hη : 1 < η) (hηj : η ≤ ηj) (hβ : 0 < β) (hc₁ : 0 < c₁)
    (hlog : ∀ k ≥ 1, Real.log (m1j k) ≤ c₀ + c₁ * Real.log k)
    (hm₂ : ∀ k : ℕ, m2j k ≤ m₀ + ((η - 1) / η - β) * k) :
    BddBelow { r : ℝ |
      ∃ k : ℕ, r = Real.log (m1j k) / Real.log δ + ηj * max 0 ((k : ℝ) - m2j k) - (k : ℝ) } := by
  let L₁ := c₀ / Real.log δ - η * m₀ +
    (-c₁ / Real.log δ) * (1 + Real.log ((η * β) / (-c₁ / Real.log δ)))
  let L₀ := Real.log (m1j 0) / Real.log δ + ηj * max 0 ((0 : ℝ) - m2j 0) - (0 : ℝ)
  refine ⟨min L₀ L₁, ?_⟩; rintro r ⟨k, rfl⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [L₀]
  · exact (min_le_right L₀ L₁).trans (threshold_term_ge_of_pos hδ0 hδ1 hη hηj hβ hc₁ hlog hm₂ hk)

/-- Any `k : ℕ` yields an upper bound on `delayedRecurrenceThreshold` when bounded below. -/
lemma delayedRecurrenceThreshold_le {δ ηj : ℝ} {m1j m2j : ℕ → ℝ}
    (hbdd : BddBelow { r : ℝ |
      ∃ k : ℕ, r = Real.log (m1j k) / Real.log δ + ηj * max 0 ((k : ℝ) - m2j k) - (k : ℝ) })
    (k : ℕ) :
    delayedRecurrenceThreshold δ ηj m1j m2j ≤
      Real.log (m1j k) / Real.log δ + ηj * max 0 ((k : ℝ) - m2j k) - (k : ℝ) :=
  csInf_le hbdd ⟨k, rfl⟩

/-- Nonpositivity of `delayedRecurrenceThreshold` under `1 ≤ m1j 0`, `0 < δ < 1`, `0 ≤ m2j 0`,
and lower boundedness. -/
theorem delayedRecurrenceThreshold_nonpos {δ ηj : ℝ} {m1j m2j : ℕ → ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hm₁0 : 1 ≤ m1j 0) (hm₂0 : 0 ≤ m2j 0)
    (hbdd : BddBelow { r : ℝ |
      ∃ k : ℕ, r = Real.log (m1j k) / Real.log δ + ηj * max 0 ((k : ℝ) - m2j k) - (k : ℝ) }) :
    delayedRecurrenceThreshold δ ηj m1j m2j ≤ 0 := by
  have h0 := delayedRecurrenceThreshold_le hbdd 0
  have hmax : max (0 : ℝ) ((0 : ℝ) - m2j 0) = 0 := max_eq_left (by linarith)
  rw [Nat.cast_zero, hmax, mul_zero, add_zero, sub_zero] at h0
  exact h0.trans (div_nonpos_of_nonneg_of_nonpos (Real.log_nonneg hm₁0) (Real.log_neg hδ0 hδ1).le)

end DelayedThreshold

/-! ### Main convergence and asymptotic rate theorem -/

section MainConvergence

private lemma rpow_log_div_log {δ x : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≠ 1) (hx : 0 < x) :
    δ ^ (Real.log x / Real.log δ) = x := by
  rw [Real.rpow_def_of_pos hδ0, mul_div_cancel₀ _ (Real.log_ne_zero_of_pos_of_ne_one hδ0 hδ1),
    Real.exp_log hx]

/-- Geometric upper bound `R k ≤ δ ^ k * R 0` for delayed nonlinear recurrences. -/
theorem delayed_nonlinear_pow_le {J : ℕ} {R : ℕ → ℝ} {p δ η β c₀ c₁ m₀ : ℝ}
    {q ηj : Fin J → ℝ} {m₁ m₂ : Fin J → ℕ → ℝ}
    (hJ : 0 < J) (hR0 : 0 < R 0) (hR_nn : ∀ k, 0 ≤ R k)
    (hp0 : 0 ≤ p) (hpδ : p ≤ δ) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hη : 1 < η) (hηj : ∀ j, η ≤ ηj j) (hβ : 0 < β) (hc₁ : 0 < c₁)
    (hm₁ : ∀ j k, 1 ≤ m₁ j k) (hm₂ : ∀ j k, 0 ≤ m₂ j k)
    (hlog : ∀ j, ∀ k ≥ 1, Real.log (m₁ j k) ≤ c₀ + c₁ * Real.log k)
    (hm₂_le : ∀ j k, m₂ j k ≤ m₀ + ((η - 1) / η - β) * k)
    (hrec : ∀ k, R (k + 1) ≤ p * R k + ∑ j : Fin J, q j * m₁ j k *
      (delayWindow k (m₂ j k)).sup' (delayWindow_nonempty k (m₂ j k)) (fun ℓ ↦ R ℓ ^ ηj j))
    (hq_le : ∀ j, q j ≤ (R 0 ^ (ηj j - 1))⁻¹ *
      δ ^ (-delayedRecurrenceThreshold δ (ηj j) (m₁ j) (m₂ j)) * (δ - p) / J) :
    ∀ k : ℕ, R k ≤ δ ^ k * R 0 := by
  intro k; induction k using Nat.strong_induction_on with
  | ind k ih => cases k with | zero => simp | succ k =>
      have hJ_pos : (0 : ℝ) < J := Nat.cast_pos.mpr hJ
      have hη_pos : ∀ j, 0 ≤ ηj j := fun j ↦ (zero_le_one.trans hη.le).trans (hηj j)
      have hterm : ∀ j : Fin J, q j * m₁ j k * (delayWindow k (m₂ j k)).sup'
          (delayWindow_nonempty k (m₂ j k)) (fun ℓ ↦ R ℓ ^ ηj j) ≤ δ ^ k * R 0 * ((δ - p) / J) := by
        intro j; set ξj := delayedRecurrenceThreshold δ (ηj j) (m₁ j) (m₂ j)
        have hξ_le := delayedRecurrenceThreshold_le
          (bddBelow_delayedRecurrenceThreshold hδ0 hδ1 hη (hηj j) hβ hc₁ (hlog j) (hm₂_le j)) k
        have hm₁_pos : 0 < m₁ j k := lt_of_lt_of_le zero_lt_one (hm₁ j k)
        have hpow_le : (delayWindow k (m₂ j k)).sup' (delayWindow_nonempty k (m₂ j k))
            (fun ℓ ↦ R ℓ ^ ηj j) ≤ δ ^ (ηj j * max 0 ((k : ℝ) - m₂ j k)) * R 0 ^ ηj j := by
          refine Finset.sup'_le _ _ fun ℓ hℓ ↦ ?_
          have hpow1 := Real.rpow_le_rpow (hR_nn ℓ)
            (ih ℓ (Nat.lt_succ_of_le (le_of_mem_delayWindow hℓ))) (hη_pos j)
          have hpow2 : (δ ^ ℓ * R 0) ^ ηj j = (δ ^ (ℓ : ℝ)) ^ ηj j * R 0 ^ ηj j := by
            rw [Real.mul_rpow (pow_nonneg hδ0.le ℓ) hR0.le, Real.rpow_natCast]
          have hδ_eta : (δ ^ (ℓ : ℝ)) ^ ηj j ≤ δ ^ (ηj j * max 0 ((k : ℝ) - m₂ j k)) := by
            refine (Real.rpow_le_rpow (Real.rpow_nonneg hδ0.le _)
              (Real.rpow_le_rpow_of_exponent_ge hδ0 hδ1.le
                (max_sub_le_of_mem_delayWindow (hm₂ j k) hℓ)) (hη_pos j)).trans_eq ?_
            rw [← Real.rpow_mul hδ0.le, mul_comm]
          exact hpow1.trans (hpow2 ▸ mul_le_mul_of_nonneg_right hδ_eta (Real.rpow_nonneg hR0.le _))
        have hsup_nn : 0 ≤ (delayWindow k (m₂ j k)).sup' (delayWindow_nonempty k (m₂ j k))
            (fun ℓ ↦ R ℓ ^ ηj j) := (Real.rpow_nonneg (hR_nn k) (ηj j)).trans
          (Finset.le_sup' (fun ℓ ↦ R ℓ ^ ηj j) (self_mem_delayWindow k (m₂ j k)))
        have hB : m₁ j k * (δ ^ (ηj j * max 0 ((k : ℝ) - m₂ j k)) * R 0 ^ ηj j) ≤
            δ ^ k * R 0 * (R 0 ^ (ηj j - 1) * δ ^ ξj) := by
          have hR0_split : R 0 ^ ηj j = R 0 ^ (ηj j - 1) * R 0 := by
            conv_rhs => rhs; rw [← Real.rpow_one (R 0)]
            rw [← Real.rpow_add hR0, sub_add_cancel]
          have hδ_exp := Real.rpow_le_rpow_of_exponent_ge hδ0 hδ1.le (show (k : ℝ) + ξj ≤
            Real.log (m₁ j k) / Real.log δ + ηj j * max 0 ((k : ℝ) - m₂ j k) by linarith)
          calc m₁ j k * (δ ^ (ηj j * max 0 ((k : ℝ) - m₂ j k)) * R 0 ^ ηj j)
              = δ ^ (Real.log (m₁ j k) / Real.log δ + ηj j * max 0 ((k : ℝ) - m₂ j k)) *
                (R 0 ^ (ηj j - 1) * R 0) := by
                nth_rw 1 [(rpow_log_div_log hδ0 hδ1.ne hm₁_pos).symm]
                rw [hR0_split, Real.rpow_add hδ0]; ring
            _ ≤ δ ^ ((k : ℝ) + ξj) * (R 0 ^ (ηj j - 1) * R 0) :=
              mul_le_mul_of_nonneg_right hδ_exp (mul_nonneg (Real.rpow_nonneg hR0.le _) hR0.le)
            _ = δ ^ k * R 0 * (R 0 ^ (ηj j - 1) * δ ^ ξj) := by
              rw [Real.rpow_add hδ0, Real.rpow_natCast]; ring
        have h1 := mul_le_mul_of_nonneg_right (hq_le j) (mul_nonneg hm₁_pos.le hsup_nn)
        have h2 := mul_le_mul_of_nonneg_left
          ((mul_le_mul_of_nonneg_left hpow_le hm₁_pos.le).trans hB) (by positivity :
            0 ≤ (R 0 ^ (ηj j - 1))⁻¹ * δ ^ (-ξj) * (δ - p) / J)
        refine ((mul_assoc (q j) (m₁ j k) _).symm ▸ (h1.trans h2)).trans_eq ?_
        have hδ_mul : δ ^ (-ξj) * δ ^ ξj = 1 := by
          rw [← Real.rpow_add hδ0, neg_add_cancel, Real.rpow_zero]
        rw [show ((R 0 ^ (ηj j - 1))⁻¹ * δ ^ (-ξj) * (δ - p) / J) *
              (δ ^ k * R 0 * (R 0 ^ (ηj j - 1) * δ ^ ξj)) =
            ((R 0 ^ (ηj j - 1))⁻¹ * R 0 ^ (ηj j - 1)) * (δ ^ (-ξj) * δ ^ ξj) *
              (δ ^ k * R 0 * ((δ - p) / J)) by ring,
          inv_mul_cancel₀ (Real.rpow_pos_of_pos hR0 _).ne', hδ_mul, one_mul, one_mul]
      have hsum_le : ∑ j : Fin J, q j * m₁ j k * (delayWindow k (m₂ j k)).sup'
          (delayWindow_nonempty k (m₂ j k)) (fun ℓ ↦ R ℓ ^ ηj j) ≤ δ ^ k * R 0 * (δ - p) := by
        refine (Finset.sum_le_sum fun j _ ↦ hterm j).trans ?_
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hJ_pos.ne']; rfl
      exact (hrec k).trans ((add_le_add (mul_le_mul_of_nonneg_left (ih k (Nat.lt_succ_self k)) hp0)
        hsum_le).trans_eq (by rw [pow_succ']; ring))

private lemma tendsto_rpow_mul_pow_nhds_zero {c r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    Tendsto (fun k : ℕ ↦ (k : ℝ) ^ c * r ^ k) atTop (𝓝 0) := by
  obtain ⟨m, hm⟩ := exists_nat_ge c
  let a := -Real.log r; have ha : 0 < a := neg_pos.mpr (Real.log_neg hr0 hr1)
  have hcomp := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero m).comp
    (Tendsto.const_mul_atTop ha tendsto_natCast_atTop_atTop)
  have hdom : Tendsto (fun k : ℕ ↦ (k : ℝ) ^ m * r ^ k) atTop (𝓝 0) := by
    refine (by simpa using hcomp.const_mul (a⁻¹ ^ m) : Tendsto (fun k : ℕ ↦
      a⁻¹ ^ m * ((a * (k : ℝ)) ^ m * Real.exp (-(a * (k : ℝ))))) atTop (𝓝 0)).congr'
      ((eventually_ge_atTop 1).mono fun k _ ↦ ?_)
    have hexp : Real.exp (-(a * (k : ℝ))) = r ^ k := by
      rw [show -(a * (k : ℝ)) = Real.log r * (k : ℝ) by simp only [a]; ring,
        ← Real.rpow_def_of_pos hr0, Real.rpow_natCast]
    rw [← mul_assoc, ← mul_pow, ← mul_assoc, inv_mul_cancel₀ ha.ne', one_mul, hexp]
  refine squeeze_zero' ((eventually_ge_atTop 1).mono fun k _ ↦ by positivity)
    ((eventually_ge_atTop 1).mono fun k hk ↦ mul_le_mul_of_nonneg_right ?_ (pow_nonneg hr0.le k))
    hdom
  simpa [Real.rpow_natCast] using Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hk) hm

private lemma delayed_sum_le_mul_rpow_pow {J : ℕ} {R₀ p η β c₀ c₁ m₀ C lmd : ℝ}
    {q ηj : Fin J → ℝ} {m₁ m₂ : Fin J → ℕ → ℝ}
    (hRbar_nn : ∀ ℓ, 0 ≤ delayedRecurrenceMajorant R₀ p q ηj m₁ m₂ ℓ)
    (hq : ∀ j, 0 ≤ q j) (hη : 1 < η) (hηj : ∀ j, η ≤ ηj j)
    (hm₁ : ∀ j k, 1 ≤ m₁ j k) (hm₂ : ∀ j k, 0 ≤ m₂ j k)
    (hlog : ∀ j, ∀ k ≥ 1, Real.log (m₁ j k) ≤ c₀ + c₁ * Real.log k)
    (hm₂_le : ∀ j k, m₂ j k ≤ m₀ + ((η - 1) / η - β) * k)
    (hC : 0 < C) (hlmd0 : 0 < lmd) (hlmd1 : lmd < 1)
    (hbound : ∀ k, delayedRecurrenceMajorant R₀ p q ηj m₁ m₂ k ≤ C * lmd ^ k) :
    ∀ k ≥ 1, ∑ j : Fin J, q j * m₁ j k * (delayWindow k (m₂ j k)).sup'
        (delayWindow_nonempty k (m₂ j k))
        (fun ℓ ↦ (delayedRecurrenceMajorant R₀ p q ηj m₁ m₂ ℓ) ^ (ηj j)) ≤
      (∑ j : Fin J, q j * Real.exp c₀ * C ^ ηj j * lmd ^ (-η * m₀)) *
        (k : ℝ) ^ c₁ * (lmd ^ (1 + η * β)) ^ k := by
  intro k hk
  have hη0 := zero_lt_one.trans hη
  have hterm : ∀ j : Fin J, q j * m₁ j k * (delayWindow k (m₂ j k)).sup'
      (delayWindow_nonempty k (m₂ j k))
      (fun ℓ ↦ (delayedRecurrenceMajorant R₀ p q ηj m₁ m₂ ℓ) ^ (ηj j)) ≤
      (q j * Real.exp c₀ * C ^ ηj j * lmd ^ (-η * m₀)) *
        (k : ℝ) ^ c₁ * (lmd ^ (1 + η * β)) ^ k := by
    intro j
    have hm₁_le : m₁ j k ≤ Real.exp c₀ * (k : ℝ) ^ c₁ := by
      have hexp := Real.exp_le_exp.mpr (hlog j k hk)
      rwa [Real.exp_log (lt_of_lt_of_le zero_lt_one (hm₁ j k)), Real.exp_add,
        mul_comm c₁ (Real.log k), ← Real.rpow_def_of_pos (Nat.cast_pos.mpr hk)] at hexp
    have hsup_le : (delayWindow k (m₂ j k)).sup' (delayWindow_nonempty k (m₂ j k))
        (fun ℓ ↦ (delayedRecurrenceMajorant R₀ p q ηj m₁ m₂ ℓ) ^ (ηj j)) ≤
        C ^ ηj j * lmd ^ (-η * m₀) * (lmd ^ (1 + η * β)) ^ k := by
      refine Finset.sup'_le _ _ fun ℓ hℓ ↦ ?_
      have hpow2 : (C * lmd ^ ℓ) ^ ηj j = C ^ ηj j * lmd ^ ((ℓ : ℝ) * ηj j) := by
        rw [Real.mul_rpow hC.le (pow_nonneg hlmd0.le ℓ), ← Real.rpow_natCast lmd ℓ,
          ← Real.rpow_mul hlmd0.le]
      have hmax := (le_max_right _ _).trans (max_sub_le_of_mem_delayWindow (hm₂ j k) hℓ)
      have hηℓ : (1 + η * β) * (k : ℝ) - η * m₀ ≤ (ℓ : ℝ) * ηj j :=
        ((delay_slope_linear_le hη0 (hm₂_le j k)).trans (mul_le_mul_of_nonneg_left
          (by linarith : (k : ℝ) - m₂ j k ≤ ℓ) hη0.le)).trans
          ((mul_comm η (ℓ : ℝ)) ▸ mul_le_mul_of_nonneg_left (hηj j) (Nat.cast_nonneg ℓ))
      have hlmd_le := Real.rpow_le_rpow_of_exponent_ge hlmd0 hlmd1.le hηℓ
      have hlmd_eq : lmd ^ ((1 + η * β) * (k : ℝ) - η * m₀) =
          lmd ^ (-η * m₀) * (lmd ^ (1 + η * β)) ^ k := by
        rw [show (1 + η * β) * (k : ℝ) - η * m₀ = (-η * m₀) + (1 + η * β) * (k : ℝ) by ring,
          Real.rpow_add hlmd0]; congr 1; rw [Real.rpow_mul hlmd0.le, Real.rpow_natCast]
      rw [hlmd_eq] at hlmd_le
      exact (Real.rpow_le_rpow (hRbar_nn ℓ) (hbound ℓ) (hη0.le.trans (hηj j))).trans
        (hpow2 ▸ (mul_le_mul_of_nonneg_left hlmd_le (Real.rpow_nonneg hC.le _)).trans_eq (by ring))
    have hsup_nn : 0 ≤ (delayWindow k (m₂ j k)).sup' (delayWindow_nonempty k (m₂ j k))
        (fun ℓ ↦ (delayedRecurrenceMajorant R₀ p q ηj m₁ m₂ ℓ) ^ (ηj j)) :=
      (Real.rpow_nonneg (hRbar_nn k) (ηj j)).trans (Finset.le_sup'
        (fun ℓ ↦ delayedRecurrenceMajorant R₀ p q ηj m₁ m₂ ℓ ^ ηj j)
        (self_mem_delayWindow k (m₂ j k)))
    refine (mul_assoc (q j) (m₁ j k) _ ▸ mul_le_mul_of_nonneg_left
      (mul_le_mul hm₁_le hsup_le hsup_nn (by positivity)) (hq j)).trans_eq (by ring)
  exact (Finset.sum_le_sum fun j _ ↦ hterm j).trans_eq (by simp only [← Finset.sum_mul])

private lemma bootstrap_geom_bound_step {J : ℕ} {R₀ p η β c₀ c₁ m₀ C lmd : ℝ}
    {q ηj : Fin J → ℝ} {m₁ m₂ : Fin J → ℕ → ℝ}
    (hp0 : 0 < p) (hq : ∀ j, 0 ≤ q j) (hη : 1 < η) (hηj : ∀ j, η ≤ ηj j) (hβ : 0 < β)
    (hm₁ : ∀ j k, 1 ≤ m₁ j k) (hm₂ : ∀ j k, 0 ≤ m₂ j k)
    (hlog : ∀ j, ∀ k ≥ 1, Real.log (m₁ j k) ≤ c₀ + c₁ * Real.log k)
    (hm₂_le : ∀ j k, m₂ j k ≤ m₀ + ((η - 1) / η - β) * k)
    (hRbar_nn : ∀ ℓ, 0 ≤ delayedRecurrenceMajorant R₀ p q ηj m₁ m₂ ℓ)
    (hC : 0 < C) (hlmd0 : 0 < lmd) (hlmd1 : lmd < 1) (hp_le : p ≤ lmd ^ (1 + η * β))
    (hbound : ∀ k, delayedRecurrenceMajorant R₀ p q ηj m₁ m₂ k ≤ C * lmd ^ k) :
    ∃ C' > 0, ∀ k, delayedRecurrenceMajorant R₀ p q ηj m₁ m₂ k ≤
      C' * (lmd ^ (1 + η * β / 2)) ^ k := by
  have hηβ : 0 < η * β := mul_pos (zero_lt_one.trans hη) hβ
  let θ := 1 + η * β; let θ' := 1 + η * β / 2
  have hlmd'_pos := Real.rpow_pos_of_pos hlmd0 θ'
  have hgap : 0 < lmd ^ θ' - p := sub_pos.mpr (lt_of_le_of_lt hp_le
    (Real.rpow_lt_rpow_of_exponent_gt hlmd0 hlmd1 (by dsimp [θ, θ']; linarith)))
  let K₁ := ∑ j : Fin J, q j * Real.exp c₀ * C ^ ηj j * lmd ^ (-η * m₀)
  let r := lmd ^ (η * β / 2)
  have htend : Tendsto (fun k : ℕ ↦ K₁ * ((k : ℝ) ^ c₁ * r ^ k)) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_mul_pow_nhds_zero (c := c₁) (Real.rpow_pos_of_pos hlmd0 _)
      (Real.rpow_lt_one hlmd0.le hlmd1 (by positivity))).const_mul K₁
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp ((tendsto_order.mp htend).2 (lmd ^ θ' - p) hgap)
  let K := max K₀ 1
  have hsum_step : ∀ k ≥ K, K₁ * (k : ℝ) ^ c₁ * (lmd ^ θ) ^ k ≤ (lmd ^ θ' - p) * (lmd ^ θ') ^ k :=
    fun k hk ↦ by
      have hlmd_split : (lmd ^ θ) ^ k = r ^ k * (lmd ^ θ') ^ k := by
        rw [← mul_pow]; congr 1; dsimp [r, θ, θ']; rw [← Real.rpow_add hlmd0]; congr 1; ring
      rw [hlmd_split]
      exact (by ring : K₁ * (k : ℝ) ^ c₁ * (r ^ k * (lmd ^ θ') ^ k) =
        (K₁ * ((k : ℝ) ^ c₁ * r ^ k)) * (lmd ^ θ') ^ k) ▸ mul_le_mul_of_nonneg_right
        (hK₀ k ((le_max_left _ _).trans hk)).le (pow_nonneg hlmd'_pos.le k)
  let M := (Finset.range (K + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos K)⟩
    (fun k ↦ delayedRecurrenceMajorant R₀ p q ηj m₁ m₂ k / (lmd ^ θ') ^ k)
  let C' := max 1 M; have hC'_ge1 : 1 ≤ C' := le_max_left 1 M
  refine ⟨C', lt_of_lt_of_le zero_lt_one hC'_ge1, fun k ↦ ?_⟩
  induction k with
  | zero => simpa only [delayedRecurrenceMajorant_zero, pow_zero, div_one, mul_one] using
    (Finset.le_sup' (fun m ↦ delayedRecurrenceMajorant R₀ p q ηj m₁ m₂ m / (lmd ^ θ') ^ m)
      (Finset.mem_range.mpr (Nat.succ_pos K))).trans (le_max_right 1 M)
  | succ k ih =>
    by_cases hk : k + 1 ≤ K
    · exact (div_le_iff₀ (pow_pos hlmd'_pos (k + 1))).mp ((Finset.le_sup'
        (fun m ↦ delayedRecurrenceMajorant R₀ p q ηj m₁ m₂ m / (lmd ^ θ') ^ m)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))).trans (le_max_right 1 M))
    · have hkK : K ≤ k := Nat.le_of_lt_succ (Nat.lt_of_not_ge hk)
      have hsum := (delayed_sum_le_mul_rpow_pow hRbar_nn hq hη hηj hm₁ hm₂ hlog hm₂_le hC hlmd0
        hlmd1 hbound k ((le_max_right K₀ 1).trans hkK)).trans (hsum_step k hkK)
      rw [delayedRecurrenceMajorant_succ]
      exact (add_le_add (mul_le_mul_of_nonneg_left ih hp0.le) hsum).trans
        ((add_le_add_right (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left
          (pow_nonneg hlmd'_pos.le k) hC'_ge1) hgap.le) _).trans_eq (by rw [pow_succ']; ring))

/-- Asymptotic ratio convergence `Rbar (k + 1) / Rbar k → p` for `delayedRecurrenceMajorant`. -/
theorem delayedRecurrenceMajorant_tendsto_ratio {J : ℕ} {R₀ p δ η β c₀ c₁ m₀ : ℝ}
    {q ηj : Fin J → ℝ} {m₁ m₂ : Fin J → ℕ → ℝ}
    (hJ : 0 < J) (hR0 : 0 < R₀) (hp0 : 0 < p) (hpδ : p < δ) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hq : ∀ j, 0 ≤ q j) (hη : 1 < η) (hηj : ∀ j, η ≤ ηj j) (hβ : 0 < β) (hc₁ : 0 < c₁)
    (hm₁ : ∀ j k, 1 ≤ m₁ j k) (hm₂ : ∀ j k, 0 ≤ m₂ j k)
    (hlog : ∀ j, ∀ k ≥ 1, Real.log (m₁ j k) ≤ c₀ + c₁ * Real.log k)
    (hm₂_le : ∀ j k, m₂ j k ≤ m₀ + ((η - 1) / η - β) * k)
    (hq_le : ∀ j, q j ≤ (R₀ ^ (ηj j - 1))⁻¹ *
      δ ^ (-delayedRecurrenceThreshold δ (ηj j) (m₁ j) (m₂ j)) * (δ - p) / J) :
    Tendsto (fun k ↦ delayedRecurrenceMajorant R₀ p q ηj m₁ m₂ (k + 1) /
      delayedRecurrenceMajorant R₀ p q ηj m₁ m₂ k) atTop (𝓝 p) := by
  let Rbar := delayedRecurrenceMajorant R₀ p q ηj m₁ m₂
  have hm₁_nn : ∀ j k, 0 ≤ m₁ j k := fun j k ↦ zero_le_one.trans (hm₁ j k)
  have hRbar_nn := delayedRecurrenceMajorant_nonneg (η := ηj) (m₂ := m₂) hR0.le hp0.le hq hm₁_nn
  have hRbar_pos := delayedRecurrenceMajorant_pos (η := ηj) (m₂ := m₂) hR0 hp0 hq hm₁_nn
  have hRbar_δ : ∀ k, Rbar k ≤ δ ^ k * R₀ := by
    have h0 : Rbar 0 = R₀ := delayedRecurrenceMajorant_zero R₀ p q ηj m₁ m₂
    simpa [h0] using delayed_nonlinear_pow_le (R := Rbar) hJ (by simpa [h0] using hR0) hRbar_nn
      hp0.le hpδ.le hδ0 hδ1 hη hηj hβ hc₁ hm₁ hm₂ hlog hm₂_le
      (fun k ↦ le_of_eq (delayedRecurrenceMajorant_succ _ _ _ _ _ _ k)) (by simpa [h0] using hq_le)
  have hηβ : 0 < η * β := mul_pos (zero_lt_one.trans hη) hβ
  let θ := 1 + η * β; let θ' := 1 + η * β / 2
  have hθ1 : 1 < θ := by dsimp [θ]; linarith
  have hθ'_gt1 : 1 < θ' := by dsimp [θ']; linarith
  have hiter : ∀ n : ℕ,
      (∃ C > 0, ∃ lmd ∈ Set.Ioo (0 : ℝ) 1, lmd ^ θ < p ∧ ∀ k, Rbar k ≤ C * lmd ^ k) ∨
      (∃ C > 0, (p ≤ (δ ^ (θ' ^ n)) ^ θ) ∧ ∀ k, Rbar k ≤ C * (δ ^ (θ' ^ n)) ^ k) := by
    intro n; induction n with
    | zero =>
      rw [pow_zero, Real.rpow_one]; by_cases hlt : δ ^ θ < p
      · exact Or.inl ⟨R₀, hR0, δ, ⟨hδ0, hδ1⟩, hlt, fun k ↦ by simpa [mul_comm] using hRbar_δ k⟩
      · exact Or.inr ⟨R₀, hR0, not_lt.mp hlt, fun k ↦ by simpa [mul_comm] using hRbar_δ k⟩
    | succ n ih =>
      rcases ih with hdone | ⟨C, hC, hp_le, hbound⟩
      · exact Or.inl hdone
      · obtain ⟨C', hC', hbound'⟩ := bootstrap_geom_bound_step hp0 hq hη hηj hβ hm₁ hm₂
          hlog hm₂_le hRbar_nn hC (Real.rpow_pos_of_pos hδ0 _)
          (Real.rpow_lt_one hδ0.le hδ1 (pow_pos (zero_lt_one.trans hθ'_gt1) n)) hp_le hbound
        rw [show (δ ^ (θ' ^ n)) ^ θ' = δ ^ (θ' ^ (n + 1))
          by rw [← Real.rpow_mul hδ0.le, pow_succ]] at hbound'
        by_cases hlt : (δ ^ (θ' ^ (n + 1))) ^ θ < p
        · exact Or.inl ⟨C', hC', δ ^ (θ' ^ (n + 1)), ⟨Real.rpow_pos_of_pos hδ0 _,
            Real.rpow_lt_one hδ0.le hδ1 (pow_pos (zero_lt_one.trans hθ'_gt1) (n + 1))⟩,
            hlt, hbound'⟩
        · exact Or.inr ⟨C', hC', not_lt.mp hlt, hbound'⟩
  have htend_exp : Tendsto (fun n : ℕ ↦ δ ^ (θ' ^ n)) atTop (𝓝 0) :=
    (Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg (Real.log_neg hδ0 hδ1)
      (tendsto_pow_atTop_atTop_of_one_lt hθ'_gt1))).congr
      fun n ↦ (Real.rpow_def_of_pos hδ0 (θ' ^ n)).symm
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_order.mp htend_exp).2 p hp0)
  have hgood : ∃ C > 0, ∃ lmd ∈ Set.Ioo (0 : ℝ) 1, lmd ^ θ < p ∧ ∀ k, Rbar k ≤ C * lmd ^ k := by
    rcases hiter N with hdone | ⟨_, _, hp_le, _⟩
    · exact hdone
    · have hpow_lt : (δ ^ (θ' ^ N)) ^ θ < δ ^ (θ' ^ N) := by
        simpa using Real.rpow_lt_rpow_of_exponent_gt (Real.rpow_pos_of_pos hδ0 _)
          (Real.rpow_lt_one hδ0.le hδ1 (pow_pos (zero_lt_one.trans hθ'_gt1) N)) hθ1
      exact False.elim (by linarith [hN N le_rfl])
  rcases hgood with ⟨C, hC, lmd, ⟨hlmd0, hlmd1⟩, hlmdθ_lt, hbound⟩
  let K₁ := ∑ j : Fin J, q j * Real.exp c₀ * C ^ ηj j * lmd ^ (-η * m₀)
  have htend_tail : Tendsto (fun k : ℕ ↦ p + (K₁ / R₀) * ((k : ℝ) ^ c₁ * (lmd ^ θ / p) ^ k))
      atTop (𝓝 p) := by
    simpa using tendsto_const_nhds.add ((tendsto_rpow_mul_pow_nhds_zero (c := c₁)
      (div_pos (Real.rpow_pos_of_pos hlmd0 θ) hp0) ((div_lt_one hp0).mpr hlmdθ_lt)).const_mul
      (K₁ / R₀))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend_tail
    (Eventually.of_forall fun k ↦ (le_div_iff₀ (hRbar_pos k)).mpr
      (mul_le_delayedRecurrenceMajorant_succ hR0.le hp0.le hq hm₁_nn k))
    ((eventually_ge_atTop 1).mono fun k hk ↦ ?_)
  rw [show Rbar (k + 1) / Rbar k = p + (∑ j : Fin J, q j * m₁ j k *
      (delayWindow k (m₂ j k)).sup' (delayWindow_nonempty k (m₂ j k))
        (fun ℓ ↦ Rbar ℓ ^ ηj j)) / Rbar k by
    rw [show Rbar (k + 1) = p * Rbar k + ∑ j : Fin J, q j * m₁ j k * (delayWindow k (m₂ j k)).sup'
      (delayWindow_nonempty k (m₂ j k)) (fun ℓ ↦ Rbar ℓ ^ ηj j) from
      delayedRecurrenceMajorant_succ _ _ _ _ _ _ k, add_div, mul_div_cancel_right₀ _
      (hRbar_pos k).ne']]
  refine add_le_add_right ?_ p
  have hK₁_nn : 0 ≤ K₁ := Finset.sum_nonneg fun j _ ↦ mul_nonneg (mul_nonneg (mul_nonneg (hq j)
    (Real.exp_pos c₀).le) (Real.rpow_nonneg hC.le _)) (Real.rpow_nonneg hlmd0.le _)
  have hlow : p ^ k * R₀ ≤ Rbar k := pow_mul_le_delayedRecurrenceMajorant hR0.le hp0.le hq hm₁_nn k
  have h1 := div_le_div_of_nonneg_right (delayed_sum_le_mul_rpow_pow hRbar_nn hq hη hηj hm₁ hm₂ hlog
    hm₂_le hC hlmd0 hlmd1 hbound k hk) (hRbar_pos k).le
  have h2 := div_le_div_of_nonneg_left (mul_nonneg (mul_nonneg hK₁_nn
    (Real.rpow_nonneg (Nat.cast_nonneg k) c₁)) (pow_nonneg (Real.rpow_nonneg hlmd0.le θ) k))
    (mul_pos (pow_pos hp0 k) hR0) hlow
  refine (h1.trans h2).trans_eq ?_; rw [div_pow]; field_simp [hR0.ne', (pow_pos hp0 k).ne']

/-- Existence of a strictly positive majorant sequence `Rbar ≥ R` whose step ratios
`Rbar (k + 1) / Rbar k` converge to the linear contraction rate `p`. -/
theorem exists_delayed_nonlinear_majorant_tendsto {J : ℕ} {R : ℕ → ℝ} {p δ η β c₀ c₁ m₀ : ℝ}
    {q ηj : Fin J → ℝ} {m₁ m₂ : Fin J → ℕ → ℝ}
    (hJ : 0 < J) (hR0 : 0 < R 0) (hR_nn : ∀ k, 0 ≤ R k)
    (hp0 : 0 < p) (hpδ : p < δ) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hq : ∀ j, 0 ≤ q j) (hη : 1 < η) (hηj : ∀ j, η ≤ ηj j) (hβ : 0 < β) (hc₁ : 0 < c₁)
    (hm₁ : ∀ j k, 1 ≤ m₁ j k) (hm₂ : ∀ j k, 0 ≤ m₂ j k)
    (hlog : ∀ j, ∀ k ≥ 1, Real.log (m₁ j k) ≤ c₀ + c₁ * Real.log k)
    (hm₂_le : ∀ j k, m₂ j k ≤ m₀ + ((η - 1) / η - β) * k)
    (hrec : ∀ k, R (k + 1) ≤ p * R k + ∑ j : Fin J, q j * m₁ j k *
      (delayWindow k (m₂ j k)).sup' (delayWindow_nonempty k (m₂ j k)) (fun ℓ ↦ R ℓ ^ ηj j))
    (hq_le : ∀ j, q j ≤ (R 0 ^ (ηj j - 1))⁻¹ *
      δ ^ (-delayedRecurrenceThreshold δ (ηj j) (m₁ j) (m₂ j)) * (δ - p) / J) :
    ∃ Rbar : ℕ → ℝ, (∀ k, R k ≤ Rbar k) ∧ (∀ k, 0 < Rbar k) ∧
      Tendsto (fun k ↦ Rbar (k + 1) / Rbar k) atTop (𝓝 p) :=
  ⟨delayedRecurrenceMajorant (R 0) p q ηj m₁ m₂,
    le_delayedRecurrenceMajorant le_rfl hR_nn hp0.le hq
      (fun j ↦ (zero_le_one.trans hη.le).trans (hηj j)) (fun j k ↦ zero_le_one.trans (hm₁ j k))
      hrec,
    delayedRecurrenceMajorant_pos hR0 hp0 hq (fun j k ↦ zero_le_one.trans (hm₁ j k)),
    delayedRecurrenceMajorant_tendsto_ratio hJ hR0 hp0 hpδ hδ0 hδ1 hq hη hηj hβ hc₁
      hm₁ hm₂ hlog hm₂_le hq_le⟩

end MainConvergence

/-! ### Calculus lower bound on `δ ^ (-delayedRecurrenceThreshold ...)` -/

section CalculusLowerBound

private lemma rpow_neg_mono_of_lt_one {δ x y : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hxy : x ≤ y) :
    δ ^ (-x) ≤ δ ^ (-y) := by
  have hlogδ := Real.log_neg hδ0 hδ1
  rw [Real.rpow_def_of_pos hδ0, Real.rpow_def_of_pos hδ0]; exact Real.exp_le_exp.mpr (by nlinarith)

private lemma rpow_neg_calculus_bound {δ η β c₀ m₀ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hη : 1 < η) (hβ : 0 < β) :
    Real.exp (1 - c₀) * δ ^ (η * m₀) * (η * β) * (1 - δ) ≤
      δ ^ (-(c₀ / Real.log δ - η * m₀ +
        (-1 / Real.log δ) * (1 + Real.log ((η * β) / (-1 / Real.log δ))))) := by
  have hlogδ := Real.log_neg hδ0 hδ1; have hηβ := mul_pos (zero_lt_one.trans hη) hβ
  have hexp_eval : δ ^ (-(c₀ / Real.log δ - η * m₀ +
      (-1 / Real.log δ) * (1 + Real.log ((η * β) / (-1 / Real.log δ))))) =
      Real.exp (1 - c₀) * δ ^ (η * m₀) * (η * β) * (-Real.log δ) := by
    rw [Real.rpow_def_of_pos hδ0, Real.rpow_def_of_pos hδ0, show Real.log δ * -(c₀ / Real.log δ -
      η * m₀ + (-1 / Real.log δ) * (1 + Real.log ((η * β) / (-1 / Real.log δ)))) =
      (1 - c₀) + Real.log δ * (η * m₀) + Real.log ((η * β) * (-Real.log δ)) by
        rw [show (η * β) / (-1 / Real.log δ) = (η * β) * (-Real.log δ) by field_simp [hlogδ.ne]]
        field_simp [hlogδ.ne]; ring,
      Real.exp_add, Real.exp_add, Real.exp_log (mul_pos hηβ (neg_pos.mpr hlogδ))]; ring
  rw [hexp_eval]
  exact mul_le_mul_of_nonneg_left (by linarith [Real.log_le_sub_one_of_pos hδ0])
    (mul_nonneg (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hδ0.le _)) hηβ.le)

private lemma exp_sub_mul_le_exp_neg {c₀ x : ℝ} (hx : Real.exp 1 * x ≤ 1) :
    Real.exp (1 - c₀) * x ≤ Real.exp (-c₀) := by
  rw [show (1 : ℝ) - c₀ = -c₀ + 1 by ring, Real.exp_add, mul_assoc]
  exact (mul_le_mul_of_nonneg_left hx (Real.exp_pos _).le).trans_eq (mul_one _)

/-- Calculus lower bound on `δ ^ (-r_k)` for every index `k ≥ 1` when `c₁ = 1`. -/
theorem delayedRecurrenceThreshold_term_ge_calculus_of_pos {δ η ηj β c₀ m₀ : ℝ}
    {m1j m2j : ℕ → ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hη : 1 < η) (hηj : η ≤ ηj) (hβ : 0 < β)
    (hlog : ∀ k ≥ 1, Real.log (m1j k) ≤ c₀ + Real.log k)
    (hm₂ : ∀ k : ℕ, m2j k ≤ m₀ + ((η - 1) / η - β) * k) {k : ℕ} (hk : 1 ≤ k) :
    Real.exp (1 - c₀) * δ ^ (η * m₀) * (η * β) * (1 - δ) ≤
      δ ^ (-(Real.log (m1j k) / Real.log δ + ηj * max 0 ((k : ℝ) - m2j k) - (k : ℝ))) :=
  (rpow_neg_calculus_bound hδ0 hδ1 hη hβ).trans (rpow_neg_mono_of_lt_one hδ0 hδ1
    (threshold_term_ge_of_pos (c₁ := 1) hδ0 hδ1 hη hηj hβ zero_lt_one
      (fun m hm ↦ by simpa using hlog m hm) hm₂ hk))

/-- Unconditional calculus lower bound on `δ ^ (-delayedRecurrenceThreshold ...)` over all
`k : ℕ` (including `k = 0`), combining the `k = 0` ceiling `exp (-c₀)` with the `k ≥ 1`
calculus minimum. -/
theorem min_exp_calculus_le_rpow_neg_delayedRecurrenceThreshold {δ η ηj β c₀ m₀ : ℝ}
    {m1j m2j : ℕ → ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hη : 1 < η) (hηj : η ≤ ηj) (hβ : 0 < β)
    (hm₁0 : 1 ≤ m1j 0) (hm₁0_exp : m1j 0 ≤ Real.exp c₀)
    (hlog : ∀ k ≥ 1, Real.log (m1j k) ≤ c₀ + Real.log k)
    (hm₂0 : 0 ≤ m2j 0) (hm₂ : ∀ k : ℕ, m2j k ≤ m₀ + ((η - 1) / η - β) * k) :
    min (Real.exp (-c₀)) (Real.exp (1 - c₀) * δ ^ (η * m₀) * (η * β) * (1 - δ)) ≤
      δ ^ (-delayedRecurrenceThreshold δ ηj m1j m2j) := by
  have hlogδ := Real.log_neg hδ0 hδ1
  let L₁ := c₀ / Real.log δ - η * m₀ + (-1 / Real.log δ) *
    (1 + Real.log ((η * β) / (-1 / Real.log δ)))
  let L₀ := c₀ / Real.log δ
  have hr₀ : L₀ ≤ Real.log (m1j 0) / Real.log δ + ηj * max 0 ((0 : ℝ) - m2j 0) - (0 : ℝ) := by
    have hlogm0 := Real.log_le_log (lt_of_lt_of_le zero_lt_one hm₁0) hm₁0_exp
    rw [Real.log_exp] at hlogm0
    have hmax : max (0 : ℝ) ((0 : ℝ) - m2j 0) = 0 := max_eq_left (by linarith)
    dsimp [L₀]; rw [hmax, mul_zero, add_zero, sub_zero, div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul_of_nonpos_right hlogm0 (inv_nonpos.mpr hlogδ.le)
  have hmin_le : min L₀ L₁ ≤ delayedRecurrenceThreshold δ ηj m1j m2j := by
    refine le_csInf ⟨_, ⟨0, rfl⟩⟩ ?_; rintro r ⟨k, rfl⟩
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simpa using (min_le_left L₀ L₁).trans hr₀
    · exact (min_le_right L₀ L₁).trans (threshold_term_ge_of_pos (c₁ := 1) hδ0 hδ1 hη hηj hβ
        zero_lt_one (fun m hm ↦ by simpa using hlog m hm) hm₂ hk)
  have hδ_L0 : δ ^ (-L₀) = Real.exp (-c₀) := by
    rw [Real.rpow_def_of_pos hδ0]; dsimp [L₀]
    rw [show Real.log δ * -(c₀ / Real.log δ) = -c₀ by field_simp [hlogδ.ne]]
  have hrpow_min : min (δ ^ (-L₀)) (δ ^ (-L₁)) ≤
      δ ^ (-delayedRecurrenceThreshold δ ηj m1j m2j) := by
    rcases le_total L₀ L₁ with h | h
    · exact (min_le_left _ _).trans (rpow_neg_mono_of_lt_one hδ0 hδ1 (min_eq_left h ▸ hmin_le))
    · exact (min_le_right _ _).trans (rpow_neg_mono_of_lt_one hδ0 hδ1 (min_eq_right h ▸ hmin_le))
  exact (min_le_min (le_of_eq hδ_L0.symm) (rpow_neg_calculus_bound hδ0 hδ1 hη hβ)).trans hrpow_min

/-- Calculus lower bound on `δ ^ (-delayedRecurrenceThreshold ...)` in the regime
`exp 1 * δ ^ (η * m₀) * (η * β) * (1 - δ) ≤ 1`. -/
theorem delayedRecurrenceThreshold_ge_calculus {δ η ηj β c₀ m₀ : ℝ}
    {m1j m2j : ℕ → ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hη : 1 < η) (hηj : η ≤ ηj) (hβ : 0 < β)
    (hm₁0 : 1 ≤ m1j 0) (hm₁0_exp : m1j 0 ≤ Real.exp c₀)
    (hlog : ∀ k ≥ 1, Real.log (m1j k) ≤ c₀ + Real.log k)
    (hm₂0 : 0 ≤ m2j 0) (hm₂ : ∀ k : ℕ, m2j k ≤ m₀ + ((η - 1) / η - β) * k)
    (hsmall : Real.exp 1 * δ ^ (η * m₀) * (η * β) * (1 - δ) ≤ 1) :
    Real.exp (1 - c₀) * δ ^ (η * m₀) * (η * β) * (1 - δ) ≤
      δ ^ (-delayedRecurrenceThreshold δ ηj m1j m2j) := by
  have hle_exp : Real.exp (1 - c₀) * δ ^ (η * m₀) * (η * β) * (1 - δ) ≤ Real.exp (-c₀) := by
    simpa only [mul_assoc] using exp_sub_mul_le_exp_neg (by simpa only [mul_assoc] using hsmall)
  exact (le_min hle_exp le_rfl).trans (min_exp_calculus_le_rpow_neg_delayedRecurrenceThreshold
    hδ0 hδ1 hη hηj hβ hm₁0 hm₁0_exp hlog hm₂0 hm₂)

/-- Weakened `β`-form of `delayedRecurrenceThreshold_ge_calculus` using `1 < η`. -/
theorem delayedRecurrenceThreshold_ge_calculus_beta {δ η ηj β c₀ m₀ : ℝ}
    {m1j m2j : ℕ → ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hη : 1 < η) (hηj : η ≤ ηj) (hβ : 0 < β)
    (hm₁0 : 1 ≤ m1j 0) (hm₁0_exp : m1j 0 ≤ Real.exp c₀)
    (hlog : ∀ k ≥ 1, Real.log (m1j k) ≤ c₀ + Real.log k)
    (hm₂0 : 0 ≤ m2j 0) (hm₂ : ∀ k : ℕ, m2j k ≤ m₀ + ((η - 1) / η - β) * k)
    (hsmall : Real.exp 1 * δ ^ (η * m₀) * β * (1 - δ) ≤ 1) :
    Real.exp (1 - c₀) * δ ^ (η * m₀) * β * (1 - δ) ≤
      δ ^ (-delayedRecurrenceThreshold δ ηj m1j m2j) := by
  have hle_exp : Real.exp (1 - c₀) * δ ^ (η * m₀) * β * (1 - δ) ≤ Real.exp (-c₀) := by
    simpa only [mul_assoc] using exp_sub_mul_le_exp_neg (by simpa only [mul_assoc] using hsmall)
  have h1 := mul_nonneg (Real.exp_pos (1 - c₀)).le (Real.rpow_nonneg hδ0.le (η * m₀))
  have h3 := mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hβ.le hη.le) h1
  have hle_eta : Real.exp (1 - c₀) * δ ^ (η * m₀) * β * (1 - δ) ≤
      Real.exp (1 - c₀) * δ ^ (η * m₀) * (η * β) * (1 - δ) := by
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right h3 (sub_nonneg.mpr hδ1.le)
  exact (le_min hle_exp hle_eta).trans (min_exp_calculus_le_rpow_neg_delayedRecurrenceThreshold
    hδ0 hδ1 hη hηj hβ hm₁0 hm₁0_exp hlog hm₂0 hm₂)

end CalculusLowerBound

/-! ### Positive and sharpness witnesses -/

section Witnesses

private lemma exp_one_lt_four : Real.exp 1 < 4 := by
  have hhalf : (1 / 2 : ℝ) < Real.exp (-1 / 2) := by
    linarith [Real.add_one_lt_exp (by norm_num : (-1 / 2 : ℝ) ≠ 0)]
  rw [show (-1 / 2 : ℝ) = -(1 / 2) by ring, Real.exp_neg] at hhalf
  have hexp_half : Real.exp (1 / 2) < 2 := by
    nlinarith [Real.exp_pos (1 / 2 : ℝ), inv_mul_cancel₀ (Real.exp_pos (1 / 2 : ℝ)).ne']
  rw [show (1 : ℝ) = 1 / 2 + 1 / 2 by norm_num, Real.exp_add]; nlinarith [Real.exp_pos (1 / 2 : ℝ)]

/-- Non-vacuity positive witness: with `J = 1`, `p = 1/2`, `δ = 3/4`, `η = 2`, `q = 1/32`,
`m₁ 0 k = k + 1`, and growing delay `m₂ 0 k = k / 4`, the majorant sequence `Rbar` initialized
at `1` satisfies `Rbar k ≤ (3 / 4) ^ k`, `0 < Rbar k`, `(1 / 2) ^ 1 < Rbar 1`, and
`Rbar (k + 1) / Rbar k → 1 / 2`. -/
private theorem exists_delayed_nonlinear_recurrence_witness :
    let q : Fin 1 → ℝ := fun _ ↦ 1 / 32; let ηj : Fin 1 → ℝ := fun _ ↦ 2
    let m₁ : Fin 1 → ℕ → ℝ := fun _ k ↦ (k : ℝ) + 1; let m₂ : Fin 1 → ℕ → ℝ := fun _ k ↦ (k : ℝ) / 4
    let Rbar := delayedRecurrenceMajorant 1 (1 / 2) q ηj m₁ m₂
    (∀ k, Rbar k ≤ (3 / 4 : ℝ) ^ k * 1) ∧ (∀ k, 0 < Rbar k) ∧ ((1 / 2 : ℝ) < Rbar 1) ∧
      Tendsto (fun k ↦ Rbar (k + 1) / Rbar k) atTop (𝓝 (1 / 2 : ℝ)) := by
  intro q ηj m₁ m₂ Rbar
  have hlog : ∀ j : Fin 1, ∀ k ≥ 1, Real.log (m₁ j k) ≤ 1 + 1 * Real.log k := fun _ k hk ↦ by
    have hexp2 : (2 : ℝ) ≤ Real.exp 1 := by
      linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
    have hle := Real.log_le_log (by linarith)
      (by nlinarith [(Nat.one_le_cast.mpr hk : (1 : ℝ) ≤ k)] : (k : ℝ) + 1 ≤ Real.exp 1 * k)
    rw [Real.log_mul (Real.exp_pos 1).ne' (Nat.cast_pos.mpr hk).ne', Real.log_exp] at hle; linarith
  have hm₂_le : ∀ j : Fin 1, ∀ k : ℕ, m₂ j k ≤ (0 : ℝ) + (((2 : ℝ) - 1) / 2 - 1 / 4) * k :=
    fun _ k ↦ by dsimp [m₂]; linarith
  have hcalc : (1 / 8 : ℝ) ≤
      (3 / 4 : ℝ) ^ (-delayedRecurrenceThreshold (3 / 4) 2 (m₁ 0) (m₂ 0)) := by
    have hsmall :
        Real.exp 1 * (3 / 4 : ℝ) ^ ((2 : ℝ) * 0) * ((2 : ℝ) * (1 / 4)) * (1 - 3 / 4) ≤ 1 := by
      have := exp_one_lt_four; norm_num at *; linarith
    have hlb := delayedRecurrenceThreshold_ge_calculus (δ := 3 / 4) (η := 2) (ηj := 2) (β := 1 / 4)
      (c₀ := 1) (m₀ := 0) (m1j := m₁ 0) (m2j := m₂ 0) (by norm_num) (by norm_num) (by norm_num)
      le_rfl (by norm_num) (by simp [m₁]) (by simp [m₁]) (fun k hk ↦ by simpa using hlog 0 k hk)
      (by norm_num [m₂]) (fun k ↦ by simpa using hm₂_le 0 k) hsmall
    norm_num at hlb; exact hlb
  have hq_le : ∀ j : Fin 1, q j ≤ ((1 : ℝ) ^ (ηj j - 1))⁻¹ * (3 / 4 : ℝ) ^
      (-delayedRecurrenceThreshold (3 / 4) (ηj j) (m₁ j) (m₂ j)) * (3 / 4 - 1 / 2) / 1 :=
    fun j ↦ by fin_cases j; dsimp [q, ηj]; norm_num; linarith
  have hm₁_ge1 : ∀ (j : Fin 1) (k : ℕ), 1 ≤ m₁ j k := fun _ k ↦ by dsimp [m₁]; linarith
  have hm₁_nn : ∀ (j : Fin 1) (k : ℕ), 0 ≤ m₁ j k := fun j k ↦ zero_le_one.trans (hm₁_ge1 j k)
  have hm₂_nn : ∀ (j : Fin 1) (k : ℕ), 0 ≤ m₂ j k := fun _ k ↦ by dsimp [m₂]; positivity
  have hq_nn : ∀ j : Fin 1, 0 ≤ q j := fun _ ↦ by norm_num [q]
  have hRbar0 : Rbar 0 = 1 := delayedRecurrenceMajorant_zero 1 (1 / 2) q ηj m₁ m₂
  have hpow := delayed_nonlinear_pow_le (R := Rbar) (J := 1) (p := 1 / 2) (δ := 3 / 4) (η := 2)
    (β := 1 / 4) (c₀ := 1) (c₁ := 1) (m₀ := 0) (q := q) (ηj := ηj) (m₁ := m₁) (m₂ := m₂)
    zero_lt_one (by norm_num [hRbar0]) (delayedRecurrenceMajorant_nonneg zero_le_one (by norm_num)
      hq_nn hm₁_nn) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun _ ↦ le_rfl) (by norm_num) (by norm_num) hm₁_ge1 hm₂_nn hlog hm₂_le
    (fun k ↦ (delayedRecurrenceMajorant_succ _ _ _ _ _ _ k).le) (by simpa [hRbar0] using hq_le)
  have hR1 : (1 / 2 : ℝ) < Rbar 1 := by
    dsimp [Rbar]; rw [delayedRecurrenceMajorant_succ, delayedRecurrenceMajorant_zero]
    simp only [Fin.sum_univ_one, show m₂ 0 0 = 0 by simp [m₂], delayWindow_zero_right,
      Finset.sup'_singleton, Real.rpow_two, q, ηj, m₁]; norm_num
  exact ⟨fun k ↦ by simpa [hRbar0] using hpow k, delayedRecurrenceMajorant_pos zero_lt_one
    (by norm_num) hq_nn hm₁_nn, hR1, delayedRecurrenceMajorant_tendsto_ratio (J := 1) (R₀ := 1)
      (p := 1 / 2) (δ := 3 / 4) (η := 2) (β := 1 / 4) (c₀ := 1) (c₁ := 1) (m₀ := 0) (q := q)
      (ηj := ηj) (m₁ := m₁) (m₂ := m₂) zero_lt_one zero_lt_one (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) hq_nn (by norm_num) (fun _ ↦ le_rfl) (by norm_num) (by norm_num)
      hm₁_ge1 hm₂_nn hlog hm₂_le (by simpa using hq_le)⟩

/-- Sharpness witness for `1 < η`: when `η = 1`, `R 0 = 1`, `p = 1/2`, `q = 1/4`, `m₁ k = k + 1`,
and `R (k + 1) = (1/2) * R k + (1/4) * (k + 1) * R k`, the sequence diverges to `+∞`. -/
private theorem exists_delayed_linear_divergence_witness :
    let q : Fin 1 → ℝ := fun _ ↦ 1 / 4; let ηj : Fin 1 → ℝ := fun _ ↦ 1
    let m₁ : Fin 1 → ℕ → ℝ := fun _ k ↦ (k : ℝ) + 1; let m₂ : Fin 1 → ℕ → ℝ := fun _ _ ↦ 0
    let R := delayedRecurrenceMajorant 1 (1 / 2) q ηj m₁ m₂
    (∀ k, R (k + 1) = (1 / 2 : ℝ) * R k + (1 / 4 : ℝ) * ((k : ℝ) + 1) * R k) ∧
      (∀ k, 0 < R k) ∧ Tendsto R atTop atTop := by
  intro q ηj m₁ m₂ R
  have hrec : ∀ k, R (k + 1) = (1 / 2 : ℝ) * R k + (1 / 4 : ℝ) * ((k : ℝ) + 1) * R k := fun k ↦ by
    dsimp [R]; rw [delayedRecurrenceMajorant_succ]
    simp only [Fin.sum_univ_one, delayWindow_zero_right, Finset.sup'_singleton, Real.rpow_one,
      q, ηj, m₁, m₂]
  have hpos : ∀ k, 0 < R k := delayedRecurrenceMajorant_pos zero_lt_one (by norm_num)
    (fun _ ↦ by norm_num [q]) (fun _ k ↦ by dsimp [m₁]; positivity)
  have hgeom : ∀ n : ℕ, (5 / 4 : ℝ) ^ n * R 2 ≤ R (n + 2) := fun n ↦ by
    induction n with | zero => simp | succ n ih =>
      have hk_cast : (2 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ n + 2)
      have hstep : (5 / 4 : ℝ) * R (n + 2) ≤ R (n + 2 + 1) := by
        rw [hrec (n + 2)]; nlinarith [(hpos (n + 2)).le]
      calc (5 / 4 : ℝ) ^ (n + 1) * R 2 = (5 / 4 : ℝ) * ((5 / 4 : ℝ) ^ n * R 2) := by ring
        _ ≤ (5 / 4 : ℝ) * R (n + 2) := mul_le_mul_of_nonneg_left ih (by norm_num)
        _ ≤ R (n + 1 + 2) := by simpa only [add_right_comm] using hstep
  exact ⟨hrec, hpos, (tendsto_add_atTop_iff_nat 2).mp (tendsto_atTop_mono hgeom
    ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 5 / 4)).atTop_mul_const (hpos 2)))⟩

/-- Sharpness witness for `0 < R 0`: when `R₀ = 0`, `p ≠ 0`, and `∀ j, η j ≠ 0`, the majorant
sequence vanishes identically, so `Rbar (k + 1) / Rbar k = 0 ≠ p`. -/
theorem delayedRecurrenceMajorant_zero_init_ratio_ne {p : ℝ} (hp : p ≠ 0) {J : ℕ}
    (q η : Fin J → ℝ) (m₁ m₂ : Fin J → ℕ → ℝ) (hη : ∀ j, η j ≠ 0) :
    let Rbar := delayedRecurrenceMajorant 0 p q η m₁ m₂
    (∀ k, Rbar k = 0) ∧ (∀ k, Rbar (k + 1) / Rbar k = 0) ∧
      ¬ Tendsto (fun k ↦ Rbar (k + 1) / Rbar k) atTop (𝓝 p) := by
  intro Rbar
  have hzero : ∀ k, Rbar k = 0 := delayedRecurrenceMajorant_eq_zero_of_zero p q η m₁ m₂ hη
  have hratio : ∀ k, Rbar (k + 1) / Rbar k = 0 := fun k ↦ by rw [hzero (k + 1), hzero k, zero_div]
  refine ⟨hzero, hratio, fun htend ↦ hp (tendsto_nhds_unique htend
    (tendsto_const_nhds.congr fun k ↦ (hratio k).symm))⟩

/-- Sharpness witness for the `k = 0` guard in `delayedRecurrenceThreshold_ge_calculus`:
with `c₀ = 0`, `η = 10`, `β = 4/5`, `δ = 1/4`, `m₀ = 0`, `m1j = 1`, `m2j = 0`, all standing
hypotheses hold, yet `δ ^ (-delayedRecurrenceThreshold δ η m1j m2j) = 1`, which is strictly
smaller than both `exp (1 - c₀) * δ ^ (η * m₀) * (η * β) * (1 - δ)` and the `β`-form
`exp (1 - c₀) * δ ^ (η * m₀) * β * (1 - δ)`. -/
theorem exists_delayedRecurrenceThreshold_calculus_k_zero_counterexample :
    let δ : ℝ := 1 / 4; let η : ℝ := 10; let β : ℝ := 4 / 5; let c₀ : ℝ := 0; let m₀ : ℝ := 0
    let m1j : ℕ → ℝ := fun _ ↦ 1; let m2j : ℕ → ℝ := fun _ ↦ 0
    δ ^ (-delayedRecurrenceThreshold δ η m1j m2j) <
        Real.exp (1 - c₀) * δ ^ (η * m₀) * β * (1 - δ) ∧
      δ ^ (-delayedRecurrenceThreshold δ η m1j m2j) <
        Real.exp (1 - c₀) * δ ^ (η * m₀) * (η * β) * (1 - δ) := by
  intro δ η β c₀ m₀ m1j m2j
  have hset : { r : ℝ | ∃ k : ℕ, r = Real.log (m1j k) / Real.log δ +
      η * max 0 ((k : ℝ) - m2j k) - (k : ℝ) } = { r : ℝ | ∃ k : ℕ, r = 9 * (k : ℝ) } := by
    ext r; simp only [Set.mem_ofPred_eq, m1j, m2j, Real.log_one, zero_div, zero_add, sub_zero]
    constructor <;> rintro ⟨k, rfl⟩ <;> refine ⟨k, ?_⟩ <;>
      rw [max_eq_right (Nat.cast_nonneg k)] <;> dsimp [η] <;> ring
  have hξ0 : delayedRecurrenceThreshold δ η m1j m2j = 0 := by
    rw [delayedRecurrenceThreshold_def, hset]
    exact le_antisymm (csInf_le ⟨0, fun _ ⟨_, h⟩ ↦ h ▸ by positivity⟩ ⟨0, by norm_num⟩)
      (le_csInf ⟨0, ⟨0, by norm_num⟩⟩ fun _ ⟨_, h⟩ ↦ h ▸ by positivity)
  have hexp1 : (2 : ℝ) < Real.exp 1 := by
    linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
  rw [hξ0, neg_zero, Real.rpow_zero]
  refine ⟨?_, ?_⟩ <;> dsimp [δ, η, β, c₀, m₀] <;> norm_num <;> linarith

end Witnesses

end PaperLib.Optimization
