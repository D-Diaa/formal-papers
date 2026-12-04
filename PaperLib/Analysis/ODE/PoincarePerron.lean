module

public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.ComplexTransform
public import PaperLib.Analysis.SpecificLimits.ContractiveRecurrence
public import PaperLib.Analysis.SpecificLimits.KummerRaabe

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Second-Order Poincaré–Perron Theorem, Boundary Raabe Bridge, and Binomial Cauchy Product

1. **Second-order Poincaré–Perron theorem (`ODE`)**: for `p n → -(t₁ + t₂)` and `q n → t₁ * t₂`
   with `‖t₁‖ < ‖t₂‖` (allowing `t₁ = 0`), any frequently nonzero solution of
   `b (n + 2) + p n * b (n + 1) + q n * b n = 0` is eventually nonzero with
   `b (n + 1) / b n → t₁` or `t₂`. Dominant solutions (via forward cones and
   `Filter.tendsto_of_contractive_recurrence_one`) and minimal solutions (via finite-horizon cones
   and unit-sphere compactness in `ℂ × ℂ`) exist; minimal-over-dominant ratios tend to `0`, minimal
   solutions are unique up to scalar, and `ODE.IsThreeTermRecurrenceSol` lifts by dividing by `α`.
2. **Power-series ratio convergence and boundary Raabe bridge (`Complex`)**: convergence/divergence
   for `∑' n, b n * x ^ n` when `b (n + 1) / b n → t`, and a sharp circle criterion on
   `‖x‖ * ‖t‖ = 1` via `Real.summable_iff_one_lt_of_gauss_ratio`
   (`Complex.summable_norm_pow_on_circle_of_ratio_expansion` for real `c`).
3. **Binomial Cauchy-product convolution (`Complex.hasSum_cpow_one_sub_mul_powerSeries`)**: Cauchy
   product of `(1 - c * z) ^ (-κ)` with `∑' n, b n * z ^ n` on `‖c * z‖ < 1`.
4. **Sharpness and boundary witnesses**: `ODE.exists_distinct_roots_equal_norm_divergent_ratio`
   (`t₁ = I`, `t₂ = -I`) and `Complex.summable_norm_pow_on_circle_witness` (`c = -2` vs `c = -1`).
-/

public section

open Filter Finset
open scoped Nat Topology

/-! ### 1. Recurrence Predicates and Recursive Solution Constructors -/

namespace ODE

section RecurrencePredicates

/-- A sequence `b : ℕ → ℂ` solves the monic two-step linear recurrence `(p, q)` from `N₀` if
`b (n + 2) + p n * b (n + 1) + q n * b n = 0` for all `n ≥ N₀`. -/
def IsTwoStepRecurrenceSol (p q b : ℕ → ℂ) (N₀ : ℕ) : Prop :=
  ∀ n ≥ N₀, b (n + 2) + p n * b (n + 1) + q n * b n = 0

/-- Function-level defining identity for `ODE.IsTwoStepRecurrenceSol`. -/
theorem isTwoStepRecurrenceSol_def (p q b : ℕ → ℂ) (N₀ : ℕ) :
    IsTwoStepRecurrenceSol p q b N₀ =
      (∀ n ≥ N₀, b (n + 2) + p n * b (n + 1) + q n * b n = 0) := by rfl

/-- Equational characterization of `ODE.IsTwoStepRecurrenceSol`. -/
@[simp, grind =]
theorem isTwoStepRecurrenceSol_iff {p q b : ℕ → ℂ} {N₀ : ℕ} :
    IsTwoStepRecurrenceSol p q b N₀ ↔
      ∀ n ≥ N₀, b (n + 2) + p n * b (n + 1) + q n * b n = 0 := by rfl

/-- Monotonicity of `ODE.IsTwoStepRecurrenceSol` under increasing the starting threshold. -/
theorem IsTwoStepRecurrenceSol.mono {p q b : ℕ → ℂ} {N₀ N₁ : ℕ}
    (hb : IsTwoStepRecurrenceSol p q b N₀) (hN : N₀ ≤ N₁) : IsTwoStepRecurrenceSol p q b N₁ :=
  fun n hn ↦ hb n (hN.trans hn)

/-- Scaling a solution of `ODE.IsTwoStepRecurrenceSol` by a complex constant preserves it. -/
theorem IsTwoStepRecurrenceSol.smul {p q b : ℕ → ℂ} {N₀ : ℕ} (c : ℂ)
    (hb : IsTwoStepRecurrenceSol p q b N₀) : IsTwoStepRecurrenceSol p q (fun n ↦ c * b n) N₀ :=
  fun n hn ↦ by linear_combination c * hb n hn

/-- The pointwise sum of two solutions of `ODE.IsTwoStepRecurrenceSol` solves it. -/
theorem IsTwoStepRecurrenceSol.add {p q b₁ b₂ : ℕ → ℂ} {N₀ : ℕ}
    (hb₁ : IsTwoStepRecurrenceSol p q b₁ N₀) (hb₂ : IsTwoStepRecurrenceSol p q b₂ N₀) :
    IsTwoStepRecurrenceSol p q (fun n ↦ b₁ n + b₂ n) N₀ :=
  fun n hn ↦ by linear_combination hb₁ n hn + hb₂ n hn

/-- Two solutions of `ODE.IsTwoStepRecurrenceSol p q _ N₀` agreeing at `N₀` and `N₀ + 1` agree
for all `n ≥ N₀`. -/
theorem IsTwoStepRecurrenceSol.eqOn_of_eq {p q b₁ b₂ : ℕ → ℂ} {N₀ : ℕ}
    (hb₁ : IsTwoStepRecurrenceSol p q b₁ N₀) (hb₂ : IsTwoStepRecurrenceSol p q b₂ N₀)
    (h0 : b₁ N₀ = b₂ N₀) (h1 : b₁ (N₀ + 1) = b₂ (N₀ + 1)) : ∀ n ≥ N₀, b₁ n = b₂ n := by
  have hshift : ∀ k : ℕ, b₁ (N₀ + k) = b₂ (N₀ + k) := fun k ↦ by
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      rcases k with _ | _ | k
      · simpa using h0
      · simpa using h1
      · have ih0 := ih k (by omega); have ih1 := ih (k + 1) (by omega)
        rw [show N₀ + (k + 1) = N₀ + k + 1 by omega] at ih1
        rw [show N₀ + (k + 1 + 1) = N₀ + k + 2 by omega]
        linear_combination hb₁ (N₀ + k) (Nat.le_add_right N₀ k) -
          hb₂ (N₀ + k) (Nat.le_add_right N₀ k) - p (N₀ + k) * ih1 - q (N₀ + k) * ih0
  intro n hn; simpa [Nat.add_sub_of_le hn] using hshift (n - N₀)

/-- A sequence `b : ℕ → ℂ` solves the three-term linear recurrence `(α, β, γ)` from `N₀` if
`α (n + 1) * b (n + 2) + β (n + 1) * b (n + 1) + γ (n + 1) * b n = 0` for all `n ≥ N₀`. -/
def IsThreeTermRecurrenceSol (α β γ b : ℕ → ℂ) (N₀ : ℕ) : Prop :=
  ∀ n ≥ N₀, α (n + 1) * b (n + 2) + β (n + 1) * b (n + 1) + γ (n + 1) * b n = 0

/-- Function-level defining identity for `ODE.IsThreeTermRecurrenceSol`. -/
theorem isThreeTermRecurrenceSol_def (α β γ b : ℕ → ℂ) (N₀ : ℕ) :
    IsThreeTermRecurrenceSol α β γ b N₀ =
      (∀ n ≥ N₀, α (n + 1) * b (n + 2) + β (n + 1) * b (n + 1) + γ (n + 1) * b n = 0) := by rfl

/-- Equational characterization of `ODE.IsThreeTermRecurrenceSol`. -/
@[simp, grind =]
theorem isThreeTermRecurrenceSol_iff {α β γ b : ℕ → ℂ} {N₀ : ℕ} :
    IsThreeTermRecurrenceSol α β γ b N₀ ↔
      ∀ n ≥ N₀, α (n + 1) * b (n + 2) + β (n + 1) * b (n + 1) + γ (n + 1) * b n = 0 := by rfl

/-- When `α (n + 1) ≠ 0` for `n ≥ N₀`, `ODE.IsThreeTermRecurrenceSol` is equivalent to
`ODE.IsTwoStepRecurrenceSol` with coefficients `(β (n + 1) / α (n + 1), γ (n + 1) / α (n + 1))`. -/
theorem isThreeTermRecurrenceSol_iff_isTwoStepRecurrenceSol
    {α β γ b : ℕ → ℂ} {N₀ : ℕ} (hα : ∀ n ≥ N₀, α (n + 1) ≠ 0) :
    IsThreeTermRecurrenceSol α β γ b N₀ ↔
      IsTwoStepRecurrenceSol (fun n ↦ β (n + 1) / α (n + 1))
        (fun n ↦ γ (n + 1) / α (n + 1)) b N₀ := by
  rw [isThreeTermRecurrenceSol_iff, isTwoStepRecurrenceSol_iff]
  refine forall₂_congr fun n hn ↦ ?_; have hne := hα n hn
  have hmul : α (n + 1) * (b (n + 2) + β (n + 1) / α (n + 1) * b (n + 1) +
      γ (n + 1) / α (n + 1) * b n) =
      α (n + 1) * b (n + 2) + β (n + 1) * b (n + 1) + γ (n + 1) * b n := by field_simp [hne]
  rw [← hmul, mul_eq_zero]; simp [hne]

end RecurrencePredicates

/-! ### 2. Diagonalized Coordinates, Cone Invariance, and Poincaré–Perron Theorem -/

section PoincarePerron

private lemma isSol_zero (p q : ℕ → ℂ) (N₀ : ℕ) : IsTwoStepRecurrenceSol p q (fun _ ↦ 0) N₀ :=
  fun _ _ ↦ by ring

private noncomputable def forwardPair (p q : ℕ → ℂ) (N₀ : ℕ) (u v : ℂ) : ℕ → ℂ × ℂ
  | 0 => (u, v)
  | k + 1 =>
    let prev := forwardPair p q N₀ u v k
    (prev.2, -p (N₀ + k) * prev.2 - q (N₀ + k) * prev.1)

private noncomputable def forwardSol (p q : ℕ → ℂ) (N₀ : ℕ) (u v : ℂ) (n : ℕ) : ℂ :=
  if n < N₀ then 0 else (forwardPair p q N₀ u v (n - N₀)).1

private lemma forwardSol_base0 (p q : ℕ → ℂ) (N₀ : ℕ) (u v : ℂ) :
    forwardSol p q N₀ u v N₀ = u := by simp [forwardSol, forwardPair]

private lemma forwardSol_base1 (p q : ℕ → ℂ) (N₀ : ℕ) (u v : ℂ) :
    forwardSol p q N₀ u v (N₀ + 1) = v := by simp [forwardSol, forwardPair]

private lemma forwardSol_isSol (p q : ℕ → ℂ) (N₀ : ℕ) (u v : ℂ) :
    IsTwoStepRecurrenceSol p q (forwardSol p q N₀ u v) N₀ := by
  rw [isTwoStepRecurrenceSol_iff]; intro n hn
  simp only [forwardSol, not_lt.mpr hn, not_lt.mpr (by omega : N₀ ≤ n + 1),
    not_lt.mpr (by omega : N₀ ≤ n + 2), ↓reduceIte, show n + 1 - N₀ = (n - N₀) + 1 by omega,
    show n + 2 - N₀ = (n - N₀) + 2 by omega, forwardPair, Nat.add_sub_of_le hn]; ring

private lemma continuous_forwardSol (p q : ℕ → ℂ) (N₀ n : ℕ) :
    Continuous (fun w : ℂ × ℂ ↦ forwardSol p q N₀ w.1 w.2 n) := by
  have hpair (k : ℕ) : Continuous (fun w : ℂ × ℂ ↦ forwardPair p q N₀ w.1 w.2 k) := by
    induction k with
    | zero => exact continuous_id
    | succ k ih =>
      exact ih.snd.prodMk ((continuous_const.mul ih.snd).sub (continuous_const.mul ih.fst))
  by_cases hn : n < N₀
  · simp [forwardSol, hn, continuous_const]
  · simp only [forwardSol, hn, ↓reduceIte]; exact continuous_fst.comp (hpair (n - N₀))

private noncomputable def backwardPair (p q : ℕ → ℂ) (M : ℕ) (u v : ℂ) : ℕ → ℂ × ℂ
  | 0 => (u, v)
  | k + 1 =>
    let nxt := backwardPair p q M u v k
    (-(nxt.2 + p (M - (k + 1)) * nxt.1) / q (M - (k + 1)), nxt.1)

private lemma exists_sol_matching_at {p q : ℕ → ℂ} {N₀ M : ℕ} (hNM : N₀ ≤ M)
    (hq : ∀ n ≥ N₀, q n ≠ 0) (u v : ℂ) :
    ∃ b : ℕ → ℂ, IsTwoStepRecurrenceSol p q b N₀ ∧ b M = u ∧ b (M + 1) = v := by
  have hback : ∀ j ≤ M - N₀, forwardPair p q N₀ (backwardPair p q M u v (M - N₀)).1
      (backwardPair p q M u v (M - N₀)).2 j = backwardPair p q M u v (M - N₀ - j) := by
    intro j hj; induction j with
    | zero => simp [forwardPair]
    | succ j ih =>
      set k := M - N₀ - (j + 1); have ihj := ih (Nat.le_of_succ_le hj)
      rw [show M - N₀ - j = k + 1 by omega] at ihj
      have hfp : forwardPair p q N₀ (backwardPair p q M u v (M - N₀)).1
          (backwardPair p q M u v (M - N₀)).2 (j + 1) =
          let prev := backwardPair p q M u v (k + 1)
          (prev.2, -p (N₀ + j) * prev.2 - q (N₀ + j) * prev.1) := by
        simp only [forwardPair]; rw [ihj]
      rw [hfp, show N₀ + j = M - (k + 1) by omega]; simp only [backwardPair]
      have hq_ne : q (M - (k + 1)) ≠ 0 := hq _ (by omega)
      ext <;> [rfl; (simp only; field_simp [hq_ne]; ring)]
  let w := backwardPair p q M u v (M - N₀)
  have hfp := hback (M - N₀) le_rfl; rw [Nat.sub_self] at hfp
  refine ⟨forwardSol p q N₀ w.1 w.2, forwardSol_isSol p q N₀ w.1 w.2, ?_, ?_⟩
  · simp only [forwardSol, not_lt.mpr hNM, ↓reduceIte]; exact congrArg Prod.fst hfp
  · simp only [forwardSol, not_lt.mpr (by omega : N₀ ≤ M + 1), ↓reduceIte,
      show M + 1 - N₀ = (M - N₀) + 1 by omega, forwardPair]
    exact congrArg Prod.snd hfp

private lemma pair_ne_zero_of_frequently_ne_zero {p q b : ℕ → ℂ} {N₀ : ℕ}
    (hb : IsTwoStepRecurrenceSol p q b N₀) (hfreq : ∀ N, ∃ n ≥ N, b n ≠ 0) :
    ∀ n ≥ N₀, b n ≠ 0 ∨ b (n + 1) ≠ 0 := by
  intro n hn; by_contra hzero; push Not at hzero
  have hcollapse : ∀ k : ℕ, b (n + k) = 0 := fun k ↦ by
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      rcases k with _ | _ | k
      · simpa using hzero.1
      · simpa using hzero.2
      · have ih0 := ih k (by omega); have ih1 := ih (k + 1) (by omega)
        rw [show n + (k + 1) = n + k + 1 by omega] at ih1
        rw [show n + (k + 1 + 1) = n + k + 2 by omega]
        linear_combination hb (n + k) (by omega) - p (n + k) * ih1 - q (n + k) * ih0
  rcases hfreq n with ⟨m, hnm, hm⟩
  exact hm (by simpa [Nat.add_sub_of_le hnm] using hcollapse (m - n))

private lemma frequently_ne_zero_of_pair_ne_zero {p q b : ℕ → ℂ} {N₀ : ℕ}
    (hb : IsTwoStepRecurrenceSol p q b N₀) (hq : ∀ n ≥ N₀, q n ≠ 0)
    (hinit : (b N₀, b (N₀ + 1)) ≠ (0, 0)) : ∀ N, ∃ n ≥ N, b n ≠ 0 := by
  have hpair : ∀ k : ℕ, b (N₀ + k) ≠ 0 ∨ b (N₀ + k + 1) ≠ 0 := fun k ↦ by
    induction k with
    | zero => by_contra h; push Not at h; exact hinit (Prod.ext h.1 h.2)
    | succ k ih =>
      by_contra h; push Not at h
      have h1 : b (N₀ + k + 1) = 0 := by simpa [Nat.add_assoc] using h.1
      have h2 : b (N₀ + k + 2) = 0 := by simpa [Nat.add_assoc] using h.2
      have hq0 : q (N₀ + k) * b (N₀ + k) = 0 := by
        linear_combination hb (N₀ + k) (Nat.le_add_right N₀ k) - h2 - p (N₀ + k) * h1
      exact ih.elim (· ((mul_eq_zero.mp hq0).resolve_left (hq _ (Nat.le_add_right _ _)))) (· h1)
  intro N; rcases hpair (max N N₀ - N₀) with h0 | h1
  · exact ⟨N₀ + (max N N₀ - N₀), by omega, h0⟩
  · exact ⟨N₀ + (max N N₀ - N₀) + 1, by omega, h1⟩

private noncomputable def diagX (t₁ t₂ : ℂ) (b : ℕ → ℂ) (n : ℕ) : ℂ :=
  (t₂ * b n - b (n + 1)) / (t₂ - t₁)

private noncomputable def diagY (t₁ t₂ : ℂ) (b : ℕ → ℂ) (n : ℕ) : ℂ :=
  (b (n + 1) - t₁ * b n) / (t₂ - t₁)

private noncomputable def diagErr (p q : ℕ → ℂ) (t₁ t₂ : ℂ) (b : ℕ → ℂ) (n : ℕ) : ℂ :=
  ((p n + (t₁ + t₂)) * b (n + 1) + (q n - t₁ * t₂) * b n) / (t₂ - t₁)

private noncomputable def diagDelta (p q : ℕ → ℂ) (t₁ t₂ : ℂ) (n : ℕ) : ℝ :=
  (‖p n + (t₁ + t₂)‖ * ‖t₂‖ + ‖q n - t₁ * t₂‖) / ‖t₂ - t₁‖

private lemma diag_add_eq {t₁ t₂ : ℂ} (hdiff : t₂ - t₁ ≠ 0) (b : ℕ → ℂ) (n : ℕ) :
    diagX t₁ t₂ b n + diagY t₁ t₂ b n = b n := by simp only [diagX, diagY]; field_simp [hdiff]; ring

private lemma diag_step_eq {t₁ t₂ : ℂ} (hdiff : t₂ - t₁ ≠ 0) (b : ℕ → ℂ) (n : ℕ) :
    t₁ * diagX t₁ t₂ b n + t₂ * diagY t₁ t₂ b n = b (n + 1) := by
  simp only [diagX, diagY]; field_simp [hdiff]; ring

private lemma diagX_succ {p q b : ℕ → ℂ} {t₁ t₂ : ℂ} {N₀ : ℕ}
    (hdiff : t₂ - t₁ ≠ 0) (hb : IsTwoStepRecurrenceSol p q b N₀) {n : ℕ} (hn : N₀ ≤ n) :
    diagX t₁ t₂ b (n + 1) = t₁ * diagX t₁ t₂ b n + diagErr p q t₁ t₂ b n := by
  have hrec := hb n hn; simp only [diagX, diagErr]; field_simp [hdiff]; linear_combination -hrec

private lemma diagY_succ {p q b : ℕ → ℂ} {t₁ t₂ : ℂ} {N₀ : ℕ}
    (hdiff : t₂ - t₁ ≠ 0) (hb : IsTwoStepRecurrenceSol p q b N₀) {n : ℕ} (hn : N₀ ≤ n) :
    diagY t₁ t₂ b (n + 1) = t₂ * diagY t₁ t₂ b n - diagErr p q t₁ t₂ b n := by
  have hsum : diagX t₁ t₂ b (n + 1) + diagY t₁ t₂ b (n + 1) =
      t₁ * diagX t₁ t₂ b n + t₂ * diagY t₁ t₂ b n := by rw [diag_add_eq hdiff, diag_step_eq hdiff]
  rw [diagX_succ hdiff hb hn] at hsum; linear_combination hsum

private lemma norm_diagErr_le {p q : ℕ → ℂ} {t₁ t₂ : ℂ} (hmod : ‖t₁‖ < ‖t₂‖)
    (b : ℕ → ℂ) (n : ℕ) :
    ‖diagErr p q t₁ t₂ b n‖ ≤ diagDelta p q t₁ t₂ n * (‖diagX t₁ t₂ b n‖ + ‖diagY t₁ t₂ b n‖) := by
  have hdiff : t₂ - t₁ ≠ 0 := sub_ne_zero.mpr (fun h ↦ by rw [h] at hmod; exact lt_irrefl _ hmod)
  have hb0 : ‖b n‖ ≤ ‖diagX t₁ t₂ b n‖ + ‖diagY t₁ t₂ b n‖ := by
    rw [← diag_add_eq hdiff b n]; exact norm_add_le _ _
  have hb1 : ‖b (n + 1)‖ ≤ ‖t₂‖ * (‖diagX t₁ t₂ b n‖ + ‖diagY t₁ t₂ b n‖) := by
    rw [← diag_step_eq hdiff b n]
    calc ‖t₁ * diagX t₁ t₂ b n + t₂ * diagY t₁ t₂ b n‖
        ≤ ‖t₁‖ * ‖diagX t₁ t₂ b n‖ + ‖t₂‖ * ‖diagY t₁ t₂ b n‖ := by
          simpa [norm_mul] using norm_add_le (t₁ * diagX t₁ t₂ b n) (t₂ * diagY t₁ t₂ b n)
      _ ≤ ‖t₂‖ * ‖diagX t₁ t₂ b n‖ + ‖t₂‖ * ‖diagY t₁ t₂ b n‖ := by gcongr
      _ = ‖t₂‖ * (‖diagX t₁ t₂ b n‖ + ‖diagY t₁ t₂ b n‖) := by ring
  simp only [diagErr, diagDelta, norm_div]; rw [div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_right ?_ (norm_nonneg _)
  calc ‖(p n + (t₁ + t₂)) * b (n + 1) + (q n - t₁ * t₂) * b n‖
      ≤ ‖p n + (t₁ + t₂)‖ * ‖b (n + 1)‖ + ‖q n - t₁ * t₂‖ * ‖b n‖ := by
        simpa [norm_mul] using norm_add_le ((p n + (t₁ + t₂)) * b (n + 1)) ((q n - t₁ * t₂) * b n)
    _ ≤ ‖p n + (t₁ + t₂)‖ * (‖t₂‖ * (‖diagX t₁ t₂ b n‖ + ‖diagY t₁ t₂ b n‖)) +
          ‖q n - t₁ * t₂‖ * (‖diagX t₁ t₂ b n‖ + ‖diagY t₁ t₂ b n‖) := by gcongr
    _ = (‖p n + (t₁ + t₂)‖ * ‖t₂‖ + ‖q n - t₁ * t₂‖) * (‖diagX t₁ t₂ b n‖ + ‖diagY t₁ t₂ b n‖) := by
        ring

private lemma diagDelta_nonneg (p q : ℕ → ℂ) (t₁ t₂ : ℂ) (n : ℕ) : 0 ≤ diagDelta p q t₁ t₂ n := by
  simp only [diagDelta]; positivity

private lemma tendsto_diagDelta_zero {p q : ℕ → ℂ} {t₁ t₂ : ℂ}
    (hp : Tendsto p atTop (𝓝 (-(t₁ + t₂)))) (hq : Tendsto q atTop (𝓝 (t₁ * t₂))) :
    Tendsto (diagDelta p q t₁ t₂) atTop (𝓝 0) := by
  have hu : Tendsto (fun n ↦ ‖p n + (t₁ + t₂)‖) atTop (𝓝 0) := by
    simpa using (hp.add (tendsto_const_nhds (x := t₁ + t₂))).norm
  have hv : Tendsto (fun n ↦ ‖q n - t₁ * t₂‖) atTop (𝓝 0) := by
    simpa using (hq.sub (tendsto_const_nhds (x := t₁ * t₂))).norm
  change Tendsto (fun n ↦ (‖p n + (t₁ + t₂)‖ * ‖t₂‖ + ‖q n - t₁ * t₂‖) / ‖t₂ - t₁‖) atTop (𝓝 0)
  simpa using (((hu.mul_const ‖t₂‖).add hv).div_const ‖t₂ - t₁‖)

private lemma diagDelta_eventually_lt {p q : ℕ → ℂ} {t₁ t₂ : ℂ}
    (hp : Tendsto p atTop (𝓝 (-(t₁ + t₂)))) (hq : Tendsto q atTop (𝓝 (t₁ * t₂)))
    (hmod : ‖t₁‖ < ‖t₂‖) : ∃ N, ∀ n ≥ N, diagDelta p q t₁ t₂ n < (‖t₂‖ - ‖t₁‖) / 8 :=
  eventually_atTop.mp ((tendsto_diagDelta_zero hp hq).eventually (gt_mem_nhds (by linarith :
    (0 : ℝ) < (‖t₂‖ - ‖t₁‖) / 8)))

private lemma diag_cone_forward_step {p q b : ℕ → ℂ} {t₁ t₂ : ℂ} {N₀ n : ℕ}
    (hmod : ‖t₁‖ < ‖t₂‖) (hb : IsTwoStepRecurrenceSol p q b N₀) (hn : N₀ ≤ n)
    (hδ : diagDelta p q t₁ t₂ n ≤ (‖t₂‖ - ‖t₁‖) / 8)
    (hxy : ‖diagX t₁ t₂ b n‖ ≤ ‖diagY t₁ t₂ b n‖) (hy : 0 < ‖diagY t₁ t₂ b n‖) :
    ‖diagX t₁ t₂ b (n + 1)‖ < ‖diagY t₁ t₂ b (n + 1)‖ ∧
      (‖t₂‖ - 2 * diagDelta p q t₁ t₂ n) * ‖diagY t₁ t₂ b n‖ ≤ ‖diagY t₁ t₂ b (n + 1)‖ := by
  have hdiff : t₂ - t₁ ≠ 0 := sub_ne_zero.mpr (fun h ↦ by rw [h] at hmod; exact lt_irrefl _ hmod)
  have herr_y : ‖diagErr p q t₁ t₂ b n‖ ≤ 2 * diagDelta p q t₁ t₂ n * ‖diagY t₁ t₂ b n‖ := by
    have := norm_diagErr_le (p := p) (q := q) hmod b n
    have := diagDelta_nonneg p q t₁ t₂ n; nlinarith
  have hx1 : ‖diagX t₁ t₂ b (n + 1)‖ ≤ (‖t₁‖ + 2 * diagDelta p q t₁ t₂ n) * ‖diagY t₁ t₂ b n‖ := by
    rw [diagX_succ hdiff hb hn]
    have htri : ‖t₁ * diagX t₁ t₂ b n + diagErr p q t₁ t₂ b n‖ ≤
        ‖t₁‖ * ‖diagX t₁ t₂ b n‖ + ‖diagErr p q t₁ t₂ b n‖ := by
      simpa [norm_mul] using norm_add_le (t₁ * diagX t₁ t₂ b n) (diagErr p q t₁ t₂ b n)
    nlinarith [norm_nonneg t₁]
  have hy1 : (‖t₂‖ - 2 * diagDelta p q t₁ t₂ n) * ‖diagY t₁ t₂ b n‖ ≤ ‖diagY t₁ t₂ b (n + 1)‖ := by
    rw [diagY_succ hdiff hb hn]
    have hsub := norm_sub_norm_le (t₂ * diagY t₁ t₂ b n) (diagErr p q t₁ t₂ b n)
    rw [norm_mul] at hsub; linarith
  exact ⟨lt_of_le_of_lt hx1 (lt_of_lt_of_le (by nlinarith) hy1), hy1⟩

private lemma diag_cone_backward_step {p q b : ℕ → ℂ} {t₁ t₂ : ℂ} {N₀ n : ℕ}
    (hmod : ‖t₁‖ < ‖t₂‖) (hb : IsTwoStepRecurrenceSol p q b N₀) (hn : N₀ ≤ n)
    (hδ : diagDelta p q t₁ t₂ n ≤ (‖t₂‖ - ‖t₁‖) / 8)
    (hxy : ‖diagY t₁ t₂ b (n + 1)‖ ≤ ‖diagX t₁ t₂ b (n + 1)‖) :
    ‖diagY t₁ t₂ b n‖ ≤ ‖diagX t₁ t₂ b n‖ := by
  by_contra hlt; push Not at hlt
  exact not_lt.mpr hxy
    (diag_cone_forward_step hmod hb hn hδ hlt.le (lt_of_le_of_lt (norm_nonneg _) hlt)).1

private lemma tendsto_dominant_of_cone {p q b : ℕ → ℂ} {t₁ t₂ : ℂ} {N₀ N : ℕ}
    (hp : Tendsto p atTop (𝓝 (-(t₁ + t₂)))) (hq : Tendsto q atTop (𝓝 (t₁ * t₂)))
    (hmod : ‖t₁‖ < ‖t₂‖) (hb : IsTwoStepRecurrenceSol p q b N₀) (hN₀ : N₀ ≤ N)
    (hδ : ∀ n ≥ N, diagDelta p q t₁ t₂ n ≤ (‖t₂‖ - ‖t₁‖) / 8)
    (hxyN : ‖diagX t₁ t₂ b N‖ ≤ ‖diagY t₁ t₂ b N‖) (hyN : 0 < ‖diagY t₁ t₂ b N‖) :
    (∀ n ≥ N + 1, b n ≠ 0) ∧ Tendsto (fun n ↦ b (n + 1) / b n) atTop (𝓝 t₂) := by
  have hdiff : t₂ - t₁ ≠ 0 := sub_ne_zero.mpr (fun h ↦ by rw [h] at hmod; exact lt_irrefl _ hmod)
  have hinv : ∀ n ≥ N, ‖diagX t₁ t₂ b n‖ ≤ ‖diagY t₁ t₂ b n‖ ∧ 0 < ‖diagY t₁ t₂ b n‖ :=
    fun n hn ↦ by
    induction n, hn using Nat.le_induction with
    | base => exact ⟨hxyN, hyN⟩
    | succ n hn ih =>
      have hstep := diag_cone_forward_step hmod hb (hN₀.trans hn) (hδ n hn) ih.1 ih.2
      have hpos : 0 < ‖t₂‖ - 2 * diagDelta p q t₁ t₂ n := by
        have := hδ n hn; have := norm_nonneg t₁; linarith
      exact ⟨hstep.1.le, lt_of_lt_of_le (mul_pos hpos ih.2) hstep.2⟩
  have hne : ∀ n ≥ N + 1, b n ≠ 0 := fun n hn hbn ↦ by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hlt := (diag_cone_forward_step hmod hb (hN₀.trans (by omega)) (hδ m (by omega))
      (hinv m (by omega)).1 (hinv m (by omega)).2).1
    have hsum : diagX t₁ t₂ b (m + 1) + diagY t₁ t₂ b (m + 1) = 0 := by rw [diag_add_eq hdiff, hbn]
    rw [eq_neg_of_add_eq_zero_left hsum, norm_neg] at hlt; exact lt_irrefl _ hlt
  let r : ℕ → ℝ := fun n ↦ ‖diagX t₁ t₂ b n‖ / ‖diagY t₁ t₂ b n‖
  let a : ℕ → ℝ := fun n ↦ (‖t₁‖ + diagDelta p q t₁ t₂ n) / (‖t₂‖ - 2 * diagDelta p q t₁ t₂ n)
  let c : ℕ → ℝ := fun n ↦ diagDelta p q t₁ t₂ n / (‖t₂‖ - 2 * diagDelta p q t₁ t₂ n)
  let M : ℕ → ℝ := Nat.rec 1 fun n prev ↦ if n < N then 1 else a n * prev + c n
  have hM_one : ∀ n ≤ N, M n = 1 := fun n hn ↦ by
    induction n with | zero => rfl | succ n _ => dsimp only [M]; split_ifs <;> [rfl; omega]
  have hδ_tend := tendsto_diagDelta_zero hp hq
  have ht₂_ne : ‖t₂‖ ≠ 0 := (lt_of_le_of_lt (norm_nonneg t₁) hmod).ne'
  have hden_tend : Tendsto (fun n ↦ ‖t₂‖ - 2 * diagDelta p q t₁ t₂ n) atTop (𝓝 ‖t₂‖) := by
    simpa using (tendsto_const_nhds (x := ‖t₂‖)).sub (hδ_tend.const_mul 2)
  have hM_tend : Tendsto M atTop (𝓝 0) := by
    have hnorm : |‖t₁‖ / ‖t₂‖| < 1 := by
      rw [abs_of_nonneg (by positivity), div_lt_one (lt_of_le_of_lt (norm_nonneg t₁) hmod)]
      exact hmod
    have ha_t : Tendsto a atTop (𝓝 (‖t₁‖ / ‖t₂‖)) := by
      simpa [a, Pi.div_def] using
        ((tendsto_const_nhds (x := ‖t₁‖)).add hδ_tend).div hden_tend ht₂_ne
    have hc_t : Tendsto c atTop (𝓝 0) := by
      simpa [c, Pi.div_def] using hδ_tend.div hden_tend ht₂_ne
    have hrec : ∀ᶠ n in atTop, M (n + 1) = a n * M n + c n := by
      filter_upwards [eventually_ge_atTop N] with n hn; simp [M, not_lt.mpr hn]
    simpa using tendsto_of_contractive_recurrence_one ha_t hc_t hnorm hrec
  have hr_le_M : ∀ n ≥ N, r n ≤ M n := fun n hn ↦ by
    induction n, hn using Nat.le_induction with
    | base => rw [hM_one N le_rfl]; exact (div_le_one (hinv N le_rfl).2).mpr (hinv N le_rfl).1
    | succ n hn ih =>
      have hy_pos := (hinv n hn).2; have hy1_pos := (hinv (n + 1) (Nat.le_succ_of_le hn)).2
      have hstep := diag_cone_forward_step hmod hb (hN₀.trans hn) (hδ n hn) (hinv n hn).1 hy_pos
      have := hδ n hn; have hδ0 := diagDelta_nonneg p q t₁ t₂ n; have := norm_nonneg t₁
      have hden_pos : 0 < ‖t₂‖ - 2 * diagDelta p q t₁ t₂ n := by linarith
      have hrx : ‖diagX t₁ t₂ b n‖ = r n * ‖diagY t₁ t₂ b n‖ := by
        simp [r, div_mul_cancel₀ _ hy_pos.ne']
      have hx1 : ‖diagX t₁ t₂ b (n + 1)‖ ≤
          ((‖t₁‖ + diagDelta p q t₁ t₂ n) * r n + diagDelta p q t₁ t₂ n) * ‖diagY t₁ t₂ b n‖ := by
        rw [diagX_succ hdiff hb (hN₀.trans hn)]
        have htri : ‖t₁ * diagX t₁ t₂ b n + diagErr p q t₁ t₂ b n‖ ≤
            ‖t₁‖ * ‖diagX t₁ t₂ b n‖ + ‖diagErr p q t₁ t₂ b n‖ := by
          simpa [norm_mul] using norm_add_le (t₁ * diagX t₁ t₂ b n) (diagErr p q t₁ t₂ b n)
        have herr := norm_diagErr_le (p := p) (q := q) hmod b n; rw [hrx] at htri herr; linarith
      have hlin : a n * r n + c n = ((‖t₁‖ + diagDelta p q t₁ t₂ n) * r n +
          diagDelta p q t₁ t₂ n) / (‖t₂‖ - 2 * diagDelta p q t₁ t₂ n) := by dsimp only [a, c]; ring
      have hr1 : r (n + 1) ≤ a n * r n + c n := by
        rw [show r (n + 1) = ‖diagX t₁ t₂ b (n + 1)‖ / ‖diagY t₁ t₂ b (n + 1)‖ from rfl,
          div_le_iff₀ hy1_pos]
        calc ‖diagX t₁ t₂ b (n + 1)‖ ≤ ((‖t₁‖ + diagDelta p q t₁ t₂ n) * r n +
              diagDelta p q t₁ t₂ n) * ‖diagY t₁ t₂ b n‖ := hx1
          _ = (a n * r n + c n) * ((‖t₂‖ - 2 * diagDelta p q t₁ t₂ n) * ‖diagY t₁ t₂ b n‖) := by
              rw [hlin, ← mul_assoc, div_mul_cancel₀ _ hden_pos.ne']
          _ ≤ (a n * r n + c n) * ‖diagY t₁ t₂ b (n + 1)‖ :=
              mul_le_mul_of_nonneg_left hstep.2 (by dsimp only [a, c, r]; positivity)
      rw [show M (n + 1) = a n * M n + c n by simp [M, not_lt.mpr hn]]
      exact hr1.trans (by have : 0 ≤ a n := div_nonneg (by positivity) hden_pos.le; gcongr)
  have hxy_tend : Tendsto (fun n ↦ diagX t₁ t₂ b n / diagY t₁ t₂ b n) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simpa [r, norm_div] using tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hM_tend
      (Eventually.of_forall fun _ ↦ div_nonneg (norm_nonneg _) (norm_nonneg _))
      (eventually_atTop.mpr ⟨N, hr_le_M⟩)
  refine ⟨hne, ?_⟩
  have hratio : Tendsto (fun n ↦ (t₁ * (diagX t₁ t₂ b n / diagY t₁ t₂ b n) + t₂) /
      (diagX t₁ t₂ b n / diagY t₁ t₂ b n + 1)) atTop (𝓝 t₂) := by
    simpa [Pi.div_def] using
      ((tendsto_const_nhds.mul hxy_tend).add (tendsto_const_nhds (x := t₂))).div
        (hxy_tend.add (tendsto_const_nhds (x := (1 : ℂ)))) (by norm_num)
  refine hratio.congr' ?_; filter_upwards [eventually_ge_atTop (N + 1)] with n hn
  have hyn : diagY t₁ t₂ b n ≠ 0 := norm_ne_zero_iff.mp (hinv n (by omega)).2.ne'
  rw [← diag_step_eq hdiff b n, ← diag_add_eq hdiff b n]; field_simp [hyn]

private lemma tendsto_minimal_of_cone {p q b : ℕ → ℂ} {t₁ t₂ : ℂ} {N₀ N : ℕ}
    (hp : Tendsto p atTop (𝓝 (-(t₁ + t₂)))) (hq : Tendsto q atTop (𝓝 (t₁ * t₂)))
    (hmod : ‖t₁‖ < ‖t₂‖) (hb : IsTwoStepRecurrenceSol p q b N₀)
    (hfreq : ∀ N', ∃ n ≥ N', b n ≠ 0) (hN₀ : N₀ ≤ N)
    (hcone : ∀ n ≥ N, ‖diagY t₁ t₂ b n‖ ≤ ‖diagX t₁ t₂ b n‖) :
    (∀ᶠ n in atTop, b n ≠ 0) ∧ Tendsto (fun n ↦ b (n + 1) / b n) atTop (𝓝 t₁) := by
  have hdiff : t₂ - t₁ ≠ 0 := sub_ne_zero.mpr (fun h ↦ by rw [h] at hmod; exact lt_irrefl _ hmod)
  have hpair := pair_ne_zero_of_frequently_ne_zero hb hfreq
  have hx_ne : ∀ n ≥ N, diagX t₁ t₂ b n ≠ 0 := fun n hn hx0 ↦ by
    have hy0 : diagY t₁ t₂ b n = 0 :=
      norm_eq_zero.mp (le_antisymm (by simpa [hx0] using hcone n hn) (norm_nonneg _))
    exact (hpair n (hN₀.trans hn)).elim (· (by rw [← diag_add_eq hdiff b n, hx0, hy0, add_zero]))
      (· (by simp [← diag_step_eq hdiff b n, hx0, hy0]))
  let s : ℕ → ℝ := fun n ↦ ‖diagY t₁ t₂ b n‖ / ‖diagX t₁ t₂ b n‖
  have hs_le_one : ∀ n ≥ N, s n ≤ 1 := fun n hn ↦
    (div_le_one (norm_pos_iff.mpr (hx_ne n hn))).mpr (hcone n hn)
  have hs_tend : Tendsto s atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    let θ₀ : ℝ := ε / 2; have hθ₀ : 0 < θ₀ := half_pos hε
    let η : ℝ := (‖t₂‖ - ‖t₁‖) / (8 * (1 + 1 / θ₀)); have hη : 0 < η := by positivity
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp ((tendsto_diagDelta_zero hp hq).eventually
      (gt_mem_nhds hη))
    refine ⟨max N N₁, fun m hm ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (norm_nonneg _) (norm_nonneg _))]
    suffices hs_le : s m ≤ θ₀ by dsimp only [s, θ₀] at hs_le; linarith
    by_contra hgt; push Not at hgt
    let A : ℝ := (3 * ‖t₂‖ + ‖t₁‖) / 4; let B : ℝ := (‖t₂‖ + 3 * ‖t₁‖) / 4
    have hB_pos : 0 < B := by dsimp only [B]; linarith [norm_nonneg t₁]
    have hAB_gt : 1 < A / B := (one_lt_div hB_pos).mpr (by dsimp only [A, B]; linarith)
    have hstep_grow : ∀ n ≥ max N N₁, θ₀ < s n → (A / B) * s n ≤ s (n + 1) := by
      intro n hn hsn; have hnN : N ≤ n := (le_max_left N N₁).trans hn
      have hδn : diagDelta p q t₁ t₂ n < η := hN₁ n ((le_max_right N N₁).trans hn)
      have hx_pos : 0 < ‖diagX t₁ t₂ b n‖ := norm_pos_iff.mpr (hx_ne n hnN)
      have hx1_pos : 0 < ‖diagX t₁ t₂ b (n + 1)‖ :=
        norm_pos_iff.mpr (hx_ne (n + 1) (Nat.le_succ_of_le hnN))
      have hsum_y : ‖diagX t₁ t₂ b n‖ + ‖diagY t₁ t₂ b n‖ ≤ (1 + 1 / θ₀) * ‖diagY t₁ t₂ b n‖ := by
        have hxy_θ : θ₀ * ‖diagX t₁ t₂ b n‖ < ‖diagY t₁ t₂ b n‖ := by
          simpa [s, lt_div_iff₀ hx_pos] using hsn
        have hx_le : ‖diagX t₁ t₂ b n‖ ≤ (1 / θ₀) * ‖diagY t₁ t₂ b n‖ := by
          rw [one_div, inv_mul_eq_div, le_div_iff₀ hθ₀, mul_comm]; exact hxy_θ.le
        linarith
      have hδ_1 : diagDelta p q t₁ t₂ n * (1 + 1 / θ₀) ≤ (‖t₂‖ - ‖t₁‖) / 8 := by
        have h1 : η * (1 + 1 / θ₀) = (‖t₂‖ - ‖t₁‖) / 8 := by
          dsimp only [η]; field_simp [(by positivity : 0 < 1 + 1 / θ₀)]
        nlinarith [hδn.le]
      have herr_y : ‖diagErr p q t₁ t₂ b n‖ ≤ (‖t₂‖ - ‖t₁‖) / 8 * ‖diagY t₁ t₂ b n‖ :=
        calc ‖diagErr p q t₁ t₂ b n‖
            ≤ diagDelta p q t₁ t₂ n * (‖diagX t₁ t₂ b n‖ + ‖diagY t₁ t₂ b n‖) :=
              norm_diagErr_le (p := p) (q := q) hmod b n
          _ ≤ diagDelta p q t₁ t₂ n * ((1 + 1 / θ₀) * ‖diagY t₁ t₂ b n‖) :=
              mul_le_mul_of_nonneg_left hsum_y (diagDelta_nonneg _ _ _ _ _)
          _ = (diagDelta p q t₁ t₂ n * (1 + 1 / θ₀)) * ‖diagY t₁ t₂ b n‖ := (mul_assoc _ _ _).symm
          _ ≤ (‖t₂‖ - ‖t₁‖) / 8 * ‖diagY t₁ t₂ b n‖ :=
              mul_le_mul_of_nonneg_right hδ_1 (norm_nonneg _)
      have hδ_2 : 2 * diagDelta p q t₁ t₂ n ≤ (‖t₂‖ - ‖t₁‖) / 4 := by
        have hprod : 0 ≤ diagDelta p q t₁ t₂ n * (1 / θ₀) :=
          mul_nonneg (diagDelta_nonneg _ _ _ _ _) (by positivity)
        linarith [show diagDelta p q t₁ t₂ n * (1 + 1 / θ₀) =
          diagDelta p q t₁ t₂ n + diagDelta p q t₁ t₂ n * (1 / θ₀) by ring]
      have hy1_lb : A * ‖diagY t₁ t₂ b n‖ ≤ ‖diagY t₁ t₂ b (n + 1)‖ := by
        rw [diagY_succ hdiff hb (hN₀.trans hnN)]
        have hsub := norm_sub_norm_le (t₂ * diagY t₁ t₂ b n) (diagErr p q t₁ t₂ b n)
        rw [norm_mul] at hsub
        have hdiff_nn : 0 ≤ (‖t₂‖ - ‖t₁‖) * ‖diagY t₁ t₂ b n‖ :=
          mul_nonneg (sub_nonneg.mpr hmod.le) (norm_nonneg _)
        dsimp only [A]; linarith
      have hx1_ub : ‖diagX t₁ t₂ b (n + 1)‖ ≤ B * ‖diagX t₁ t₂ b n‖ := by
        rw [diagX_succ hdiff hb (hN₀.trans hnN)]
        have htri : ‖t₁ * diagX t₁ t₂ b n + diagErr p q t₁ t₂ b n‖ ≤
            ‖t₁‖ * ‖diagX t₁ t₂ b n‖ + ‖diagErr p q t₁ t₂ b n‖ := by
          simpa [norm_mul] using norm_add_le (t₁ * diagX t₁ t₂ b n) (diagErr p q t₁ t₂ b n)
        have herr : ‖diagErr p q t₁ t₂ b n‖ ≤ 2 * diagDelta p q t₁ t₂ n * ‖diagX t₁ t₂ b n‖ := by
          have := norm_diagErr_le (p := p) (q := q) hmod b n
          have := diagDelta_nonneg p q t₁ t₂ n; nlinarith [hcone n hnN]
        have h2 := mul_le_mul_of_nonneg_right hδ_2 (norm_nonneg (diagX t₁ t₂ b n))
        dsimp only [B]; linarith
      rw [show s (n + 1) = ‖diagY t₁ t₂ b (n + 1)‖ / ‖diagX t₁ t₂ b (n + 1)‖ from rfl,
        le_div_iff₀ hx1_pos]
      calc (A / B) * s n * ‖diagX t₁ t₂ b (n + 1)‖ ≤ (A / B) * s n * (B * ‖diagX t₁ t₂ b n‖) :=
          mul_le_mul_of_nonneg_left hx1_ub (by dsimp only [s]; positivity)
        _ = A * ‖diagY t₁ t₂ b n‖ := by dsimp only [s]; field_simp [hB_pos.ne', hx_pos.ne']
        _ ≤ ‖diagY t₁ t₂ b (n + 1)‖ := hy1_lb
    have hpow_grow : ∀ k : ℕ, (A / B) ^ k * θ₀ < s (m + k) := fun k ↦ by
      induction k with
      | zero => simpa using hgt
      | succ k ih =>
        have hθ_lt : θ₀ < s (m + k) := by nlinarith [one_le_pow₀ (n := k) hAB_gt.le]
        calc (A / B) ^ (k + 1) * θ₀ = (A / B) * ((A / B) ^ k * θ₀) := by rw [pow_succ']; ring
          _ < (A / B) * s (m + k) := mul_lt_mul_of_pos_left ih (by positivity)
          _ ≤ s (m + k + 1) := hstep_grow (m + k) (hm.trans (Nat.le_add_right m k)) hθ_lt
    obtain ⟨k, hk⟩ := (((tendsto_pow_atTop_atTop_of_one_lt hAB_gt).atTop_mul_const hθ₀).eventually
      (eventually_gt_atTop 1)).exists
    exact absurd (hk.trans (hpow_grow k))
      (not_lt.mpr (hs_le_one (m + k) ((le_max_left N N₁).trans (hm.trans (Nat.le_add_right m k)))))
  have hyx_tend : Tendsto (fun n ↦ diagY t₁ t₂ b n / diagX t₁ t₂ b n) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]; simpa [s, norm_div] using hs_tend
  have hbn_ne : ∀ᶠ n in atTop, b n ≠ 0 := by
    have hsmall : ∀ᶠ n in atTop, ‖diagY t₁ t₂ b n / diagX t₁ t₂ b n‖ < 1 / 2 :=
      (tendsto_zero_iff_norm_tendsto_zero.mp hyx_tend).eventually (gt_mem_nhds (by norm_num))
    filter_upwards [eventually_ge_atTop N, hsmall] with n hn hlt hbn
    have h1y : 1 + diagY t₁ t₂ b n / diagX t₁ t₂ b n ≠ 0 := fun h0 ↦ by
      rw [show diagY t₁ t₂ b n / diagX t₁ t₂ b n = -1 by linear_combination h0, norm_neg,
        norm_one] at hlt; linarith
    have hprod : diagX t₁ t₂ b n * (1 + diagY t₁ t₂ b n / diagX t₁ t₂ b n) = b n := by
      rw [← diag_add_eq hdiff b n]; field_simp [hx_ne n hn]
    exact (mul_eq_zero.mp (hprod.trans hbn)).elim (hx_ne n hn) h1y
  refine ⟨hbn_ne, ?_⟩
  have hratio : Tendsto (fun n ↦ (t₁ + t₂ * (diagY t₁ t₂ b n / diagX t₁ t₂ b n)) /
      (1 + diagY t₁ t₂ b n / diagX t₁ t₂ b n)) atTop (𝓝 t₁) := by
    simpa [Pi.div_def] using (tendsto_const_nhds.add (tendsto_const_nhds.mul hyx_tend)).div
      ((tendsto_const_nhds (x := (1 : ℂ))).add hyx_tend) (by norm_num)
  refine hratio.congr' ?_; filter_upwards [eventually_ge_atTop N] with n hn
  have hxn := hx_ne n hn; rw [← diag_step_eq hdiff b n, ← diag_add_eq hdiff b n]; field_simp [hxn]

/-- **Second-Order Poincaré–Perron Dichotomy (monic form)**:
for `p n → -(t₁ + t₂)` and `q n → t₁ * t₂` with `‖t₁‖ < ‖t₂‖` (allowing `t₁ = 0`), every
frequently nonzero solution `b` of `b (n + 2) + p n * b (n + 1) + q n * b n = 0` (`n ≥ N₀`) is
eventually nonzero and has consecutive ratio `b (n + 1) / b n` converging to `t₁` or `t₂`. -/
theorem poincarePerron_dichotomy {p q b : ℕ → ℂ} {t₁ t₂ : ℂ} {N₀ : ℕ}
    (hp : Tendsto p atTop (𝓝 (-(t₁ + t₂)))) (hq : Tendsto q atTop (𝓝 (t₁ * t₂)))
    (hmod : ‖t₁‖ < ‖t₂‖) (hb : IsTwoStepRecurrenceSol p q b N₀)
    (hfreq : ∀ N, ∃ n ≥ N, b n ≠ 0) :
    (∀ᶠ n in atTop, b n ≠ 0) ∧
      (Tendsto (fun n ↦ b (n + 1) / b n) atTop (𝓝 t₁) ∨
        Tendsto (fun n ↦ b (n + 1) / b n) atTop (𝓝 t₂)) := by
  obtain ⟨N₁, hN₁⟩ := diagDelta_eventually_lt hp hq hmod
  by_cases hdom : ∃ n ≥ max N₀ N₁, ‖diagX t₁ t₂ b n‖ < ‖diagY t₁ t₂ b n‖
  · rcases hdom with ⟨M, hNM, hlt⟩
    have hres := tendsto_dominant_of_cone hp hq hmod hb ((le_max_left N₀ N₁).trans hNM)
      (fun n hn ↦ (hN₁ n ((le_max_right N₀ N₁).trans (hNM.trans hn))).le) hlt.le
      (lt_of_le_of_lt (norm_nonneg _) hlt)
    exact ⟨eventually_atTop.mpr ⟨M + 1, hres.1⟩, Or.inr hres.2⟩
  · push Not at hdom
    have hres := tendsto_minimal_of_cone hp hq hmod hb hfreq (le_max_left N₀ N₁) hdom
    exact ⟨hres.1, Or.inl hres.2⟩

/-- **Second-Order Poincaré–Perron Dichotomy (non-vanishing pair form)**:
when `q n ≠ 0` for `n ≥ N₀` and `(b N₀, b (N₀ + 1)) ≠ (0, 0)`, every solution `b` satisfies the
Poincaré–Perron dichotomy. -/
theorem poincarePerron_dichotomy_of_pair_ne_zero {p q b : ℕ → ℂ} {t₁ t₂ : ℂ} {N₀ : ℕ}
    (hp : Tendsto p atTop (𝓝 (-(t₁ + t₂)))) (hq : Tendsto q atTop (𝓝 (t₁ * t₂)))
    (hmod : ‖t₁‖ < ‖t₂‖) (hq_ne : ∀ n ≥ N₀, q n ≠ 0)
    (hb : IsTwoStepRecurrenceSol p q b N₀) (hinit : (b N₀, b (N₀ + 1)) ≠ (0, 0)) :
    (∀ᶠ n in atTop, b n ≠ 0) ∧
      (Tendsto (fun n ↦ b (n + 1) / b n) atTop (𝓝 t₁) ∨
        Tendsto (fun n ↦ b (n + 1) / b n) atTop (𝓝 t₂)) :=
  poincarePerron_dichotomy hp hq hmod hb (frequently_ne_zero_of_pair_ne_zero hb hq_ne hinit)

private lemma tendsto_dominant_at {p q g : ℕ → ℂ} {t₁ t₂ : ℂ} {N₀ N₁ : ℕ}
    (hp : Tendsto p atTop (𝓝 (-(t₁ + t₂)))) (hq : Tendsto q atTop (𝓝 (t₁ * t₂)))
    (hmod : ‖t₁‖ < ‖t₂‖) (hg : IsTwoStepRecurrenceSol p q g N₀) (hN₀ : N₀ ≤ N₁)
    (hN : ∀ n ≥ N₁, diagDelta p q t₁ t₂ n < (‖t₂‖ - ‖t₁‖) / 8)
    (hg0 : g N₁ = 1) (hg1 : g (N₁ + 1) = t₂) :
    (∀ n ≥ N₁ + 1, g n ≠ 0) ∧ Tendsto (fun n ↦ g (n + 1) / g n) atTop (𝓝 t₂) := by
  have hdiff : t₂ - t₁ ≠ 0 := sub_ne_zero.mpr (fun h ↦ by rw [h] at hmod; exact lt_irrefl _ hmod)
  have hx0 : diagX t₁ t₂ g N₁ = 0 := by dsimp only [diagX]; rw [hg0, hg1]; field_simp [hdiff]; ring
  have hy1 : diagY t₁ t₂ g N₁ = 1 := by dsimp only [diagY]; rw [hg0, hg1]; field_simp [hdiff]
  exact tendsto_dominant_of_cone hp hq hmod hg hN₀ (fun n hn ↦ (hN n hn).le)
    (by rw [hx0, hy1, norm_zero, norm_one]; exact zero_le_one)
    (by rw [hy1, norm_one]; exact zero_lt_one)

/-- **Existence of a dominant Poincaré–Perron solution (tail form, without `q n ≠ 0`)**. -/
theorem exists_dominant_poincarePerron_from {p q : ℕ → ℂ} {t₁ t₂ : ℂ}
    (hp : Tendsto p atTop (𝓝 (-(t₁ + t₂)))) (hq : Tendsto q atTop (𝓝 (t₁ * t₂)))
    (hmod : ‖t₁‖ < ‖t₂‖) (N₀ : ℕ) :
    ∃ N₁ ≥ N₀, ∃ g : ℕ → ℂ, IsTwoStepRecurrenceSol p q g N₁ ∧ (∀ n ≥ N₁, g n ≠ 0) ∧
      Tendsto (fun n ↦ g (n + 1) / g n) atTop (𝓝 t₂) := by
  obtain ⟨N, hN⟩ := diagDelta_eventually_lt hp hq hmod
  let N₁ := max N₀ N; let g := forwardSol p q N₁ 1 t₂
  have hdom := tendsto_dominant_at hp hq hmod (forwardSol_isSol p q N₁ 1 t₂) le_rfl
    (fun n hn ↦ hN n ((le_max_right N₀ N).trans hn)) (forwardSol_base0 p q N₁ 1 t₂)
    (forwardSol_base1 p q N₁ 1 t₂)
  refine ⟨N₁, le_max_left N₀ N, g, forwardSol_isSol p q N₁ 1 t₂, fun n hn ↦ ?_, hdom.2⟩
  rcases eq_or_lt_of_le hn with rfl | hgt
  · simp [g, forwardSol_base0]
  · exact hdom.1 n hgt

/-- **Existence of a dominant Poincaré–Perron solution from `N₀`** assuming `∀ n ≥ N₀, q n ≠ 0`. -/
theorem exists_dominant_poincarePerron_of_ne_zero {p q : ℕ → ℂ} {t₁ t₂ : ℂ} {N₀ : ℕ}
    (hp : Tendsto p atTop (𝓝 (-(t₁ + t₂)))) (hq : Tendsto q atTop (𝓝 (t₁ * t₂)))
    (hmod : ‖t₁‖ < ‖t₂‖) (hq_ne : ∀ n ≥ N₀, q n ≠ 0) :
    ∃ g : ℕ → ℂ, IsTwoStepRecurrenceSol p q g N₀ ∧ (g N₀, g (N₀ + 1)) ≠ (0, 0) ∧
      (∀ᶠ n in atTop, g n ≠ 0) ∧ Tendsto (fun n ↦ g (n + 1) / g n) atTop (𝓝 t₂) := by
  obtain ⟨N, hN⟩ := diagDelta_eventually_lt hp hq hmod; let N₁ := max N₀ N
  obtain ⟨g, hg_sol, hg0, hg1⟩ := exists_sol_matching_at (p := p) (le_max_left N₀ N) hq_ne 1 t₂
  have hdom := tendsto_dominant_at hp hq hmod hg_sol (le_max_left N₀ N)
    (fun n hn ↦ hN n ((le_max_right N₀ N).trans hn)) hg0 hg1
  have hinit : (g N₀, g (N₀ + 1)) ≠ (0, 0) := fun h0 ↦ by
    have heq := hg_sol.eqOn_of_eq (isSol_zero p q N₀) (congrArg Prod.fst h0)
      (congrArg Prod.snd h0) N₁ (le_max_left N₀ N)
    rw [show g N₁ = 1 from hg0] at heq; exact one_ne_zero heq
  exact ⟨g, hg_sol, hinit, eventually_atTop.mpr ⟨N₁ + 1, hdom.1⟩, hdom.2⟩

/-- **Existence of a dominant Poincaré–Perron solution on `ℕ`** assuming `∀ n, q n ≠ 0`. -/
theorem exists_dominant_poincarePerron {p q : ℕ → ℂ} {t₁ t₂ : ℂ}
    (hp : Tendsto p atTop (𝓝 (-(t₁ + t₂)))) (hq : Tendsto q atTop (𝓝 (t₁ * t₂)))
    (hmod : ‖t₁‖ < ‖t₂‖) (hq_ne : ∀ n, q n ≠ 0) :
    ∃ g : ℕ → ℂ, IsTwoStepRecurrenceSol p q g 0 ∧ (g 0, g 1) ≠ (0, 0) ∧
      (∀ᶠ n in atTop, g n ≠ 0) ∧ Tendsto (fun n ↦ g (n + 1) / g n) atTop (𝓝 t₂) :=
  exists_dominant_poincarePerron_of_ne_zero hp hq hmod (fun n _ ↦ hq_ne n)

/-- **Existence of a minimal Poincaré–Perron solution from `N₀`** assuming `∀ n ≥ N₀, q n ≠ 0`. -/
theorem exists_minimal_poincarePerron_from {p q : ℕ → ℂ} {t₁ t₂ : ℂ} {N₀ : ℕ}
    (hp : Tendsto p atTop (𝓝 (-(t₁ + t₂)))) (hq : Tendsto q atTop (𝓝 (t₁ * t₂)))
    (hmod : ‖t₁‖ < ‖t₂‖) (hq_ne : ∀ n ≥ N₀, q n ≠ 0) :
    ∃ f : ℕ → ℂ, IsTwoStepRecurrenceSol p q f N₀ ∧ (f N₀, f (N₀ + 1)) ≠ (0, 0) ∧
      (∀ᶠ n in atTop, f n ≠ 0) ∧ Tendsto (fun n ↦ f (n + 1) / f n) atTop (𝓝 t₁) := by
  obtain ⟨N₁, hN₁⟩ := diagDelta_eventually_lt hp hq hmod
  let N := max N₀ N₁; have hN₀N : N₀ ≤ N := le_max_left N₀ N₁
  have hfin : ∀ k : ℕ, ∃ u : ℂ × ℂ, u ∈ Metric.sphere (0 : ℂ × ℂ) 1 ∧ ∀ m, N ≤ m → m ≤ N + k →
      ‖diagY t₁ t₂ (forwardSol p q N₀ u.1 u.2) m‖ ≤
        ‖diagX t₁ t₂ (forwardSol p q N₀ u.1 u.2) m‖ := fun k ↦ by
    let M := N + k
    obtain ⟨g, hg_sol, hg0, hg1⟩ :=
      exists_sol_matching_at (p := p) (hN₀N.trans (Nat.le_add_right N k)) hq_ne 1 t₁
    let w : ℂ × ℂ := (g N₀, g (N₀ + 1))
    have hw_ne : w ≠ 0 := fun hw0 ↦ by
      have heq := hg_sol.eqOn_of_eq (isSol_zero p q N₀) (congrArg Prod.fst hw0)
        (congrArg Prod.snd hw0) M (hN₀N.trans (Nat.le_add_right N k))
      rw [show g M = 1 from hg0] at heq; exact one_ne_zero heq
    let r : ℝ := ‖w‖; have hr_pos : 0 < r := norm_pos_iff.mpr hw_ne
    let c : ℂ := (r : ℂ)⁻¹; let u : ℂ × ℂ := c • w
    have hu_sphere : u ∈ Metric.sphere (0 : ℂ × ℂ) 1 := by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul,
        show ‖c‖ = r⁻¹ by simp [c, abs_of_pos hr_pos], inv_mul_cancel₀ hr_pos.ne']
    let f : ℕ → ℂ := fun n ↦ c * g n; have hf_sol := hg_sol.smul c
    have hf_eq : ∀ n ≥ N₀, f n = forwardSol p q N₀ u.1 u.2 n :=
      hf_sol.eqOn_of_eq (forwardSol_isSol p q N₀ u.1 u.2)
        (by simp [u, c, w, forwardSol_base0, Algebra.smul_def])
        (by simp [u, c, w, forwardSol_base1, Algebra.smul_def])
    have hdown : ∀ j ≤ k, ‖diagY t₁ t₂ f (M - j)‖ ≤ ‖diagX t₁ t₂ f (M - j)‖ := fun j hj ↦ by
      induction j with
      | zero =>
        have hyM : diagY t₁ t₂ f M = 0 := by simp [diagY, f, M, hg0, hg1, mul_comm]
        rw [Nat.sub_zero, hyM, norm_zero]; exact norm_nonneg _
      | succ j ih =>
        have hm_ge_N : N ≤ M - (j + 1) := by dsimp [M]; omega
        refine diag_cone_backward_step hmod hf_sol (hN₀N.trans hm_ge_N)
          (hN₁ _ ((le_max_right N₀ N₁).trans hm_ge_N)).le ?_
        rw [show M - (j + 1) + 1 = M - j by dsimp [M]; omega]; exact ih (Nat.le_of_succ_le hj)
    refine ⟨u, hu_sphere, fun m hmN hmM ↦ ?_⟩
    have hm0 : N₀ ≤ m := hN₀N.trans hmN
    have hdownm := hdown (M - m) (by dsimp [M]; omega)
    rw [show M - (M - m) = m by dsimp [M]; omega] at hdownm
    simpa only [diagX, diagY, hf_eq m hm0, hf_eq (m + 1) (Nat.le_succ_of_le hm0)] using hdownm
  choose u hu_sphere hu_cone using hfin
  obtain ⟨ulim, hulim_mem, ψ, hψ_mono, hψ_tend⟩ :=
    (isCompact_sphere (0 : ℂ × ℂ) 1).tendsto_subseq hu_sphere
  let f := forwardSol p q N₀ ulim.1 ulim.2; have hf_sol := forwardSol_isSol p q N₀ ulim.1 ulim.2
  have hf_init : (f N₀, f (N₀ + 1)) ≠ (0, 0) := fun h0 ↦ by
    have hnorm1 : ‖(f N₀, f (N₀ + 1))‖ = 1 := by
      simpa [f, forwardSol_base0, forwardSol_base1, Metric.mem_sphere, dist_zero_right] using
        hulim_mem
    rw [h0] at hnorm1; simp at hnorm1
  have hf_cone : ∀ m ≥ N, ‖diagY t₁ t₂ f m‖ ≤ ‖diagX t₁ t₂ f m‖ := fun m hmN ↦ by
    have h0 := ((continuous_forwardSol p q N₀ m).tendsto ulim).comp hψ_tend
    have h1 := ((continuous_forwardSol p q N₀ (m + 1)).tendsto ulim).comp hψ_tend
    refine le_of_tendsto_of_tendsto ((h1.sub (tendsto_const_nhds.mul h0)).div_const (t₂ - t₁)).norm
      (((tendsto_const_nhds.mul h0).sub h1).div_const (t₂ - t₁)).norm ?_
    filter_upwards [eventually_ge_atTop (m - N)] with j hj
    exact hu_cone (ψ j) m hmN ((Nat.sub_le_iff_le_add'.mp hj).trans
      (Nat.add_le_add_left (hψ_mono.id_le j) N))
  have hmin := tendsto_minimal_of_cone hp hq hmod hf_sol
    (frequently_ne_zero_of_pair_ne_zero hf_sol hq_ne hf_init) hN₀N hf_cone
  exact ⟨f, hf_sol, hf_init, hmin.1, hmin.2⟩

/-- **Existence of a minimal Poincaré–Perron solution on `ℕ`** assuming `∀ n, q n ≠ 0`. -/
theorem exists_minimal_poincarePerron {p q : ℕ → ℂ} {t₁ t₂ : ℂ}
    (hp : Tendsto p atTop (𝓝 (-(t₁ + t₂)))) (hq : Tendsto q atTop (𝓝 (t₁ * t₂)))
    (hmod : ‖t₁‖ < ‖t₂‖) (hq_ne : ∀ n, q n ≠ 0) :
    ∃ f : ℕ → ℂ, IsTwoStepRecurrenceSol p q f 0 ∧ (f 0, f 1) ≠ (0, 0) ∧
      (∀ᶠ n in atTop, f n ≠ 0) ∧ Tendsto (fun n ↦ f (n + 1) / f n) atTop (𝓝 t₁) :=
  exists_minimal_poincarePerron_from hp hq hmod (fun n _ ↦ hq_ne n)

/-- **Existence of a minimal Poincaré–Perron solution (eventual `q n ≠ 0` form)**. -/
theorem exists_minimal_poincarePerron_eventually {p q : ℕ → ℂ} {t₁ t₂ : ℂ}
    (hp : Tendsto p atTop (𝓝 (-(t₁ + t₂)))) (hq : Tendsto q atTop (𝓝 (t₁ * t₂)))
    (hmod : ‖t₁‖ < ‖t₂‖) (hq_ne : ∀ᶠ n in atTop, q n ≠ 0) (N₀ : ℕ) :
    ∃ N₁ ≥ N₀, ∃ f : ℕ → ℂ, IsTwoStepRecurrenceSol p q f N₁ ∧ (f N₁, f (N₁ + 1)) ≠ (0, 0) ∧
      (∀ᶠ n in atTop, f n ≠ 0) ∧ Tendsto (fun n ↦ f (n + 1) / f n) atTop (𝓝 t₁) := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp hq_ne
  obtain ⟨f, hf_sol, hf_init, hf_ne, hf_lim⟩ := exists_minimal_poincarePerron_from (N₀ := max N₀ N)
    hp hq hmod (fun n hn ↦ hN n ((le_max_right N₀ N).trans hn))
  exact ⟨max N₀ N, le_max_left N₀ N, f, hf_sol, hf_init, hf_ne, hf_lim⟩

/-- For any two sequences `f, g : ℕ → ℂ` whose consecutive ratios tend to `t₁` and `t₂` with
`‖t₁‖ < ‖t₂‖` and `∀ᶠ n in atTop, f n ≠ 0`, the quotient `f n / g n` tends to `0`. -/
theorem tendsto_div_eq_zero_of_ratio_tendsto {f g : ℕ → ℂ} {t₁ t₂ : ℂ}
    (hmod : ‖t₁‖ < ‖t₂‖) (hf : Tendsto (fun n ↦ f (n + 1) / f n) atTop (𝓝 t₁))
    (hg : Tendsto (fun n ↦ g (n + 1) / g n) atTop (𝓝 t₂)) (hf_ne : ∀ᶠ n in atTop, f n ≠ 0) :
    Tendsto (fun n ↦ f n / g n) atTop (𝓝 0) := by
  have ht₂_pos : 0 < ‖t₂‖ := lt_of_le_of_lt (norm_nonneg t₁) hmod
  let r₁ : ℝ := (2 * ‖t₁‖ + ‖t₂‖) / 3; let r₂ : ℝ := (‖t₁‖ + 2 * ‖t₂‖) / 3
  have hr₂_pos : 0 < r₂ := by have := norm_nonneg t₁; dsimp only [r₂]; linarith
  have hρ_lt : r₁ / r₂ < 1 := (div_lt_one hr₂_pos).mpr (by dsimp only [r₁, r₂]; linarith)
  have hρ_nn : 0 ≤ r₁ / r₂ := div_nonneg (by have := norm_nonneg t₁; dsimp only [r₁]; linarith)
    hr₂_pos.le
  have hg_ne : ∀ᶠ n in atTop, g n ≠ 0 := by
    filter_upwards [hg.norm.eventually (lt_mem_nhds ht₂_pos)] with n hn hgn
    rw [hgn, div_zero, norm_zero] at hn; exact lt_irrefl 0 hn
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hf_ne.and (hg_ne.and
    (((hf.norm.eventually (gt_mem_nhds (by dsimp only [r₁]; linarith : ‖t₁‖ < r₁))).mono
      fun _ h ↦ h.le).and ((hg.norm.eventually (lt_mem_nhds
        (by dsimp only [r₂]; linarith : r₂ < ‖t₂‖))).mono fun _ h ↦ h.le))))
  have hstep : ∀ n ≥ N, ‖f (n + 1) / g (n + 1)‖ ≤ (r₁ / r₂) * ‖f n / g n‖ := fun n hn ↦ by
    rcases hN n hn with ⟨hfn, hgn, hfu, hgl⟩
    have hfs : ‖f (n + 1)‖ ≤ r₁ * ‖f n‖ := by
      have := mul_le_mul_of_nonneg_right hfu (norm_nonneg (f n))
      rwa [norm_div, div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hfn)] at this
    have hgs : r₂ * ‖g n‖ ≤ ‖g (n + 1)‖ := by
      have := mul_le_mul_of_nonneg_right hgl (norm_nonneg (g n))
      rwa [norm_div, div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hgn)] at this
    have hg1 : 0 < ‖g (n + 1)‖ := lt_of_lt_of_le (mul_pos hr₂_pos (norm_pos_iff.mpr hgn)) hgs
    rw [norm_div, norm_div, div_mul_div_comm,
      div_le_div_iff₀ hg1 (mul_pos hr₂_pos (norm_pos_iff.mpr hgn))]
    exact (mul_le_mul hfs hgs (by positivity) (by positivity)).trans_eq (by ring)
  have hbound : ∀ k : ℕ, ‖f (N + k) / g (N + k)‖ ≤ (r₁ / r₂) ^ k * ‖f N / g N‖ := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [← Nat.add_assoc]; exact (hstep (N + k) (Nat.le_add_right N k)).trans
        ((mul_le_mul_of_nonneg_left ih hρ_nn).trans_eq (by rw [pow_succ']; ring))
  have hpow : Tendsto (fun k : ℕ ↦ (r₁ / r₂) ^ k * ‖f N / g N‖) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ_nn hρ_lt).mul_const ‖f N / g N‖
  rw [tendsto_zero_iff_norm_tendsto_zero, ← tendsto_add_atTop_iff_nat N]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hpow
    (fun _ ↦ norm_nonneg _) (fun k ↦ by simpa [Nat.add_comm N k] using hbound k)

/-- If `f` and `g` solve `IsTwoStepRecurrenceSol p q _ N₀` with `‖t₁‖ < ‖t₂‖`,
`f (n + 1) / f n → t₁`, and `g (n + 1) / g n → t₂`, then `f n / g n → 0`. -/
theorem poincarePerron_minimal_div_dominant_tendsto_zero {p q f g : ℕ → ℂ} {t₁ t₂ : ℂ} {N₀ : ℕ}
    (hp : Tendsto p atTop (𝓝 (-(t₁ + t₂)))) (hq : Tendsto q atTop (𝓝 (t₁ * t₂)))
    (hmod : ‖t₁‖ < ‖t₂‖) (hf_sol : IsTwoStepRecurrenceSol p q f N₀)
    (hf : Tendsto (fun n ↦ f (n + 1) / f n) atTop (𝓝 t₁))
    (hg : Tendsto (fun n ↦ g (n + 1) / g n) atTop (𝓝 t₂)) :
    Tendsto (fun n ↦ f n / g n) atTop (𝓝 0) := by
  by_cases hfreq : ∀ N, ∃ n ≥ N, f n ≠ 0
  · exact tendsto_div_eq_zero_of_ratio_tendsto hmod hf hg
      (poincarePerron_dichotomy hp hq hmod hf_sol hfreq).1
  · push Not at hfreq; rcases hfreq with ⟨N, hN⟩
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop N] with n hn; simp [hN n hn]

/-- **Uniqueness of minimal Poincaré–Perron solutions up to scalar multiplication** (tail form
for `∀ n ≥ N₀, q n ≠ 0`). -/
theorem poincarePerron_minimal_unique_up_to_smul_from {p q f f' : ℕ → ℂ} {t₁ t₂ : ℂ} {N₀ : ℕ}
    (hp : Tendsto p atTop (𝓝 (-(t₁ + t₂)))) (hq : Tendsto q atTop (𝓝 (t₁ * t₂)))
    (hmod : ‖t₁‖ < ‖t₂‖) (hq_ne : ∀ n ≥ N₀, q n ≠ 0)
    (hf_sol : IsTwoStepRecurrenceSol p q f N₀) (hf'_sol : IsTwoStepRecurrenceSol p q f' N₀)
    (hf_init : (f N₀, f (N₀ + 1)) ≠ (0, 0))
    (hf_lim : Tendsto (fun n ↦ f (n + 1) / f n) atTop (𝓝 t₁))
    (hf'_lim : Tendsto (fun n ↦ f' (n + 1) / f' n) atTop (𝓝 t₁)) :
    ∃ c : ℂ, ∀ n ≥ N₀, f' n = c * f n := by
  let det := f N₀ * f' (N₀ + 1) - f' N₀ * f (N₀ + 1)
  by_cases hdet : det = 0
  · by_cases hf0 : f N₀ = 0
    · have hf1 : f (N₀ + 1) ≠ 0 := fun h1 ↦ hf_init (Prod.ext hf0 h1)
      have hf'0 : f' N₀ = 0 :=
        (mul_eq_zero.mp (by linear_combination -hdet + hf0 * f' (N₀ + 1))).resolve_right hf1
      exact ⟨f' (N₀ + 1) / f (N₀ + 1), hf'_sol.eqOn_of_eq (hf_sol.smul _) (by simp [hf0, hf'0])
        (by simp [div_mul_cancel₀ _ hf1])⟩
    · let c := f' N₀ / f N₀
      refine ⟨c, hf'_sol.eqOn_of_eq (hf_sol.smul c) (by simp [c, div_mul_cancel₀ _ hf0]) ?_⟩
      have h1 : f N₀ * (f' (N₀ + 1) - c * f (N₀ + 1)) = 0 := by
        dsimp only [c]; field_simp [hf0]; exact hdet
      exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left hf0)
  · exfalso
    obtain ⟨g, hg_sol, _, _, hg_lim⟩ := exists_dominant_poincarePerron_of_ne_zero hp hq hmod hq_ne
    let α := (g N₀ * f' (N₀ + 1) - f' N₀ * g (N₀ + 1)) / det
    let β := (f N₀ * g (N₀ + 1) - g N₀ * f (N₀ + 1)) / det
    have h0 : g N₀ = α * f N₀ + β * f' N₀ := by
      dsimp only [α, β]; field_simp [hdet]; dsimp only [det]; ring
    have h1 : g (N₀ + 1) = α * f (N₀ + 1) + β * f' (N₀ + 1) := by
      dsimp only [α, β]; field_simp [hdet]; dsimp only [det]; ring
    have hg_eq := hg_sol.eqOn_of_eq ((hf_sol.smul α).add (hf'_sol.smul β)) h0 h1
    have hg_ne : ∀ᶠ n in atTop, g n ≠ 0 := by
      filter_upwards [hg_lim.norm.eventually (lt_mem_nhds (lt_of_le_of_lt (norm_nonneg t₁) hmod))]
        with n hn hgn
      rw [hgn, div_zero, norm_zero] at hn; exact lt_irrefl 0 hn
    have hcomb : Tendsto (fun n ↦ α * (f n / g n) + β * (f' n / g n)) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds.mul
        (poincarePerron_minimal_div_dominant_tendsto_zero hp hq hmod hf_sol hf_lim hg_lim)).add
        (tendsto_const_nhds.mul
          (poincarePerron_minimal_div_dominant_tendsto_zero hp hq hmod hf'_sol hf'_lim hg_lim))
    have hone : Tendsto (fun n ↦ α * (f n / g n) + β * (f' n / g n)) atTop (𝓝 1) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop N₀, hg_ne] with n hn hgn
      rw [← div_self hgn, hg_eq n hn]; ring
    exact one_ne_zero (tendsto_nhds_unique hone hcomb)

/-- **Uniqueness of minimal Poincaré–Perron solutions on `ℕ` up to scalar multiplication**. -/
theorem poincarePerron_minimal_unique_up_to_smul {p q f f' : ℕ → ℂ} {t₁ t₂ : ℂ}
    (hp : Tendsto p atTop (𝓝 (-(t₁ + t₂)))) (hq : Tendsto q atTop (𝓝 (t₁ * t₂)))
    (hmod : ‖t₁‖ < ‖t₂‖) (hq_ne : ∀ n, q n ≠ 0)
    (hf_sol : IsTwoStepRecurrenceSol p q f 0) (hf'_sol : IsTwoStepRecurrenceSol p q f' 0)
    (hf_ne : f ≠ 0) (hf_lim : Tendsto (fun n ↦ f (n + 1) / f n) atTop (𝓝 t₁))
    (hf'_lim : Tendsto (fun n ↦ f' (n + 1) / f' n) atTop (𝓝 t₁)) :
    ∃ c : ℂ, f' = fun n ↦ c * f n := by
  have hf_init : (f 0, f 1) ≠ (0, 0) := fun h0 ↦ hf_ne (funext fun n ↦
    hf_sol.eqOn_of_eq (isSol_zero p q 0) (congrArg Prod.fst h0) (congrArg Prod.snd h0) n
      (Nat.zero_le n))
  obtain ⟨c, hc⟩ := poincarePerron_minimal_unique_up_to_smul_from hp hq hmod (fun n _ ↦ hq_ne n)
    hf_sol hf'_sol hf_init hf_lim hf'_lim
  exact ⟨c, funext fun n ↦ hc n (Nat.zero_le n)⟩

/-- **Three-term Poincaré–Perron dichotomy**: lift of `ODE.poincarePerron_dichotomy` to
`α (n + 1) * b (n + 2) + β (n + 1) * b (n + 1) + γ (n + 1) * b n = 0`. -/
theorem poincarePerron_dichotomy_threeTerm {α β γ b : ℕ → ℂ} {t₁ t₂ : ℂ} {N₀ : ℕ}
    (hα : ∀ n ≥ N₀, α (n + 1) ≠ 0)
    (hβ : Tendsto (fun n ↦ β (n + 1) / α (n + 1)) atTop (𝓝 (-(t₁ + t₂))))
    (hγ : Tendsto (fun n ↦ γ (n + 1) / α (n + 1)) atTop (𝓝 (t₁ * t₂)))
    (hmod : ‖t₁‖ < ‖t₂‖) (hb : IsThreeTermRecurrenceSol α β γ b N₀)
    (hfreq : ∀ N, ∃ n ≥ N, b n ≠ 0) :
    (∀ᶠ n in atTop, b n ≠ 0) ∧
      (Tendsto (fun n ↦ b (n + 1) / b n) atTop (𝓝 t₁) ∨
        Tendsto (fun n ↦ b (n + 1) / b n) atTop (𝓝 t₂)) :=
  poincarePerron_dichotomy hβ hγ hmod
    ((isThreeTermRecurrenceSol_iff_isTwoStepRecurrenceSol hα).mp hb) hfreq

/-- **Existence of a dominant solution for a three-term recurrence** on `ℕ`. -/
theorem exists_dominant_poincarePerron_threeTerm {α β γ : ℕ → ℂ} {t₁ t₂ : ℂ}
    (hα : ∀ n, α (n + 1) ≠ 0) (hγ_ne : ∀ n, γ (n + 1) ≠ 0)
    (hβ : Tendsto (fun n ↦ β (n + 1) / α (n + 1)) atTop (𝓝 (-(t₁ + t₂))))
    (hγ : Tendsto (fun n ↦ γ (n + 1) / α (n + 1)) atTop (𝓝 (t₁ * t₂)))
    (hmod : ‖t₁‖ < ‖t₂‖) :
    ∃ g : ℕ → ℂ, IsThreeTermRecurrenceSol α β γ g 0 ∧ (g 0, g 1) ≠ (0, 0) ∧
      (∀ᶠ n in atTop, g n ≠ 0) ∧ Tendsto (fun n ↦ g (n + 1) / g n) atTop (𝓝 t₂) := by
  obtain ⟨g, hg_sol, hg_init, hg_ne, hg_lim⟩ :=
    exists_dominant_poincarePerron hβ hγ hmod (fun n ↦ div_ne_zero (hγ_ne n) (hα n))
  exact ⟨g, (isThreeTermRecurrenceSol_iff_isTwoStepRecurrenceSol (fun n _ ↦ hα n)).mpr hg_sol,
    hg_init, hg_ne, hg_lim⟩

/-- **Existence of a minimal solution for a three-term recurrence** on `ℕ`. -/
theorem exists_minimal_poincarePerron_threeTerm {α β γ : ℕ → ℂ} {t₁ t₂ : ℂ}
    (hα : ∀ n, α (n + 1) ≠ 0) (hγ_ne : ∀ n, γ (n + 1) ≠ 0)
    (hβ : Tendsto (fun n ↦ β (n + 1) / α (n + 1)) atTop (𝓝 (-(t₁ + t₂))))
    (hγ : Tendsto (fun n ↦ γ (n + 1) / α (n + 1)) atTop (𝓝 (t₁ * t₂)))
    (hmod : ‖t₁‖ < ‖t₂‖) :
    ∃ f : ℕ → ℂ, IsThreeTermRecurrenceSol α β γ f 0 ∧ (f 0, f 1) ≠ (0, 0) ∧
      (∀ᶠ n in atTop, f n ≠ 0) ∧ Tendsto (fun n ↦ f (n + 1) / f n) atTop (𝓝 t₁) := by
  obtain ⟨f, hf_sol, hf_init, hf_ne, hf_lim⟩ :=
    exists_minimal_poincarePerron hβ hγ hmod (fun n ↦ div_ne_zero (hγ_ne n) (hα n))
  exact ⟨f, (isThreeTermRecurrenceSol_iff_isTwoStepRecurrenceSol (fun n _ ↦ hα n)).mpr hf_sol,
    hf_init, hf_ne, hf_lim⟩

/-- **Uniqueness up to scalar multiplication of minimal three-term recurrence solutions** on `ℕ`. -/
theorem poincarePerron_minimal_unique_up_to_smul_threeTerm {α β γ f f' : ℕ → ℂ} {t₁ t₂ : ℂ}
    (hα : ∀ n, α (n + 1) ≠ 0) (hγ_ne : ∀ n, γ (n + 1) ≠ 0)
    (hβ : Tendsto (fun n ↦ β (n + 1) / α (n + 1)) atTop (𝓝 (-(t₁ + t₂))))
    (hγ : Tendsto (fun n ↦ γ (n + 1) / α (n + 1)) atTop (𝓝 (t₁ * t₂)))
    (hmod : ‖t₁‖ < ‖t₂‖) (hf_sol : IsThreeTermRecurrenceSol α β γ f 0)
    (hf'_sol : IsThreeTermRecurrenceSol α β γ f' 0) (hf_ne : f ≠ 0)
    (hf_lim : Tendsto (fun n ↦ f (n + 1) / f n) atTop (𝓝 t₁))
    (hf'_lim : Tendsto (fun n ↦ f' (n + 1) / f' n) atTop (𝓝 t₁)) :
    ∃ c : ℂ, f' = fun n ↦ c * f n :=
  poincarePerron_minimal_unique_up_to_smul hβ hγ hmod (fun n ↦ div_ne_zero (hγ_ne n) (hα n))
    ((isThreeTermRecurrenceSol_iff_isTwoStepRecurrenceSol (fun n _ ↦ hα n)).mp hf_sol)
    ((isThreeTermRecurrenceSol_iff_isTwoStepRecurrenceSol (fun n _ ↦ hα n)).mp hf'_sol)
    hf_ne hf_lim hf'_lim

end PoincarePerron

end ODE

/-! ### 3. Power-Series Ratio Convergence and Boundary Raabe Bridge -/

namespace Complex

section RatioConvergenceAndRaabe

/-- **Interior d'Alembert convergence from ratio limit**: if `b n ≠ 0` eventually and
`b (n + 1) / b n → t`, then `∑' n, ‖b n * x ^ n‖` converges whenever `‖x‖ * ‖t‖ < 1`. -/
theorem summable_norm_pow_of_ratio_tendsto {b : ℕ → ℂ} {t x : ℂ}
    (hb : ∀ᶠ n in atTop, b n ≠ 0) (hr : Tendsto (fun n ↦ b (n + 1) / b n) atTop (𝓝 t))
    (hx : ‖x‖ * ‖t‖ < 1) : Summable (fun n : ℕ ↦ ‖b n * x ^ n‖) := by
  let r : ℝ := (‖x‖ * ‖t‖ + 1) / 2
  have hev : ∀ᶠ n in atTop, ‖b (n + 1) / b n‖ * ‖x‖ < r :=
    (hr.norm.mul_const ‖x‖).eventually (gt_mem_nhds (by dsimp only [r]; linarith))
  refine summable_of_ratio_norm_eventually_le (r := r) (by dsimp only [r]; linarith) ?_
  filter_upwards [hb, hev] with n hbn hlt
  rw [norm_div] at hlt; rw [norm_norm, norm_norm, pow_succ', norm_mul, norm_mul, norm_mul]
  rw [show ‖b (n + 1)‖ * (‖x‖ * ‖x ^ n‖) = (‖b (n + 1)‖ / ‖b n‖ * ‖x‖) * (‖b n‖ * ‖x ^ n‖) by
    field_simp [norm_ne_zero_iff.mpr hbn]]
  exact mul_le_mul_of_nonneg_right hlt.le (by positivity)

/-- **Interior power-series convergence from ratio limit**: if `b n ≠ 0` eventually and
`b (n + 1) / b n → t`, then `∑' n, b n * x ^ n` is summable whenever `‖x‖ * ‖t‖ < 1`. -/
theorem summable_pow_of_ratio_tendsto {b : ℕ → ℂ} {t x : ℂ}
    (hb : ∀ᶠ n in atTop, b n ≠ 0) (hr : Tendsto (fun n ↦ b (n + 1) / b n) atTop (𝓝 t))
    (hx : ‖x‖ * ‖t‖ < 1) : Summable (fun n : ℕ ↦ b n * x ^ n) :=
  (summable_norm_pow_of_ratio_tendsto hb hr hx).of_norm

/-- **Exterior divergence from ratio limit**: if `b n ≠ 0` eventually and `b (n + 1) / b n → t`,
then `∑' n, b n * x ^ n` diverges whenever `1 < ‖x‖ * ‖t‖`. -/
theorem not_summable_pow_of_ratio_tendsto {b : ℕ → ℂ} {t x : ℂ}
    (hb : ∀ᶠ n in atTop, b n ≠ 0) (hr : Tendsto (fun n ↦ b (n + 1) / b n) atTop (𝓝 t))
    (hx : 1 < ‖x‖ * ‖t‖) : ¬ Summable (fun n : ℕ ↦ b n * x ^ n) := by
  intro hs
  have htend0 : Tendsto (fun n : ℕ ↦ ‖b n * x ^ n‖) atTop (𝓝 0) := by
    simpa [Nat.cofinite_eq_atTop] using hs.tendsto_cofinite_zero.norm
  have hev : ∀ᶠ n in atTop, 1 ≤ ‖b (n + 1) / b n‖ * ‖x‖ :=
    ((hr.norm.mul_const ‖x‖).eventually (lt_mem_nhds (by linarith))).mono fun _ h ↦ h.le
  have hx_ne : x ≠ 0 := fun h0 ↦ by rw [h0, norm_zero, zero_mul] at hx; linarith
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hb.and hev)
  have hmono : ∀ n ≥ N, ‖b N * x ^ N‖ ≤ ‖b n * x ^ n‖ := fun n hn ↦ by
    induction n, hn using Nat.le_induction with
    | base => exact le_rfl
    | succ n hn ih =>
      rcases hN n hn with ⟨hbn, h1⟩
      refine ih.trans ((le_mul_of_one_le_left (norm_nonneg _) h1).trans_eq ?_)
      rw [pow_succ', norm_mul, norm_mul, norm_mul, norm_div]
      field_simp [norm_ne_zero_iff.mpr hbn]
  have hpos : 0 < ‖b N * x ^ N‖ :=
    norm_pos_iff.mpr (mul_ne_zero (hN N le_rfl).1 (pow_ne_zero N hx_ne))
  linarith [le_of_tendsto_of_tendsto tendsto_const_nhds htend0 (eventually_atTop.mpr ⟨N, hmono⟩)]

private lemma norm_one_add_complex_div_sub_le (c : ℂ) {k n : ℕ} (hk : k ≤ n)
    (hu : 1 / 2 ≤ 1 + c.re / (n + 1 : ℝ)) {q : ℝ} (hq2 : q ≤ 2) :
    |‖1 + c / ((n + 1 : ℝ) : ℂ)‖ - (1 + c.re / (n + 1 : ℝ))| ≤
      c.im ^ 2 / (k + 1 : ℝ) ^ q := by
  let u : ℝ := 1 + c.re / (n + 1 : ℝ); let v : ℝ := c.im / (n + 1 : ℝ)
  have hnorm_eq : ‖1 + c / ((n + 1 : ℝ) : ℂ)‖ = Real.sqrt (u ^ 2 + v ^ 2) := by
    rw [Complex.norm_def, Complex.normSq_apply,
      show (1 + c / ((n + 1 : ℝ) : ℂ)).re = u by
        rw [Complex.add_re, Complex.one_re, Complex.div_ofReal_re],
      show (1 + c / ((n + 1 : ℝ) : ℂ)).im = v by
        rw [Complex.add_im, Complex.one_im, Complex.div_ofReal_im, zero_add], sq, sq]
  have hsqrt_ge : u ≤ Real.sqrt (u ^ 2 + v ^ 2) :=
    (Real.sqrt_sq (by linarith)).symm.trans_le (Real.sqrt_le_sqrt (by linarith [sq_nonneg v]))
  have hdiff_eq : Real.sqrt (u ^ 2 + v ^ 2) - u = v ^ 2 / (Real.sqrt (u ^ 2 + v ^ 2) + u) := by
    rw [eq_div_iff (by linarith)]; ring_nf; rw [Real.sq_sqrt (by positivity)]; ring
  rw [hnorm_eq, abs_of_nonneg (sub_nonneg.mpr hsqrt_ge), hdiff_eq]
  have hk1_ge1 : (1 : ℝ) ≤ k + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hkn1 : (k + 1 : ℝ) ≤ n + 1 := by exact_mod_cast Nat.succ_le_succ hk
  have hpow_q : (k + 1 : ℝ) ^ q ≤ (n + 1 : ℝ) ^ 2 := by
    have h1 := Real.rpow_le_rpow_of_exponent_le hk1_ge1 hq2
    rw [Real.rpow_ofNat] at h1; exact h1.trans (by nlinarith)
  calc v ^ 2 / (Real.sqrt (u ^ 2 + v ^ 2) + u) ≤ v ^ 2 := div_le_self (sq_nonneg v) (by linarith)
    _ = c.im ^ 2 / (n + 1 : ℝ) ^ 2 := by dsimp only [v]; rw [div_pow]
    _ ≤ c.im ^ 2 / (k + 1 : ℝ) ^ q :=
      div_le_div_of_nonneg_left (sq_nonneg _) (Real.rpow_pos_of_pos (by positivity) q) hpow_q

/-- **Boundary circle Raabe bridge (complex expansion coefficient)**:
on the critical circle `‖x‖ * ‖t‖ = 1` with eventually nonzero `b n`, if
`‖b (n + 1) / (t * b n) - (1 + c / (n + 1 : ℝ))‖ ≤ C / (n + 1 : ℝ) ^ p` eventually with `p > 1`
and `C ≥ 0`, then `∑' n, ‖b n * x ^ n‖` converges if and only if `c.re < -1`. -/
theorem summable_norm_pow_on_circle_of_complex_ratio_expansion {b : ℕ → ℂ} {t x c : ℂ}
    {C p : ℝ} (hx : ‖x‖ * ‖t‖ = 1) (hb : ∀ᶠ n in atTop, b n ≠ 0)
    (hC : 0 ≤ C) (hp : 1 < p)
    (hr : ∀ᶠ n in atTop,
      ‖b (n + 1) / (t * b n) - (1 + c / (n + 1 : ℝ))‖ ≤ C / (n + 1 : ℝ) ^ p) :
    Summable (fun n : ℕ ↦ ‖b n * x ^ n‖) ↔ c.re < -1 := by
  have hx_ne : x ≠ 0 := fun h0 ↦ by rw [h0, norm_zero, zero_mul] at hx; norm_num at hx
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx_ne
  let w : ℕ → ℂ := fun n ↦ b (n + 1) / (t * b n)
  have hnat : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have hw_tend : Tendsto w atTop (𝓝 1) := by
    have hdiv : Tendsto (fun n : ℕ ↦ c / ((n + 1 : ℝ) : ℂ)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine ((tendsto_const_nhds (x := ‖c‖)).div_atTop hnat).congr fun n ↦ ?_
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hr_tend : Tendsto (fun n ↦ w n - (1 + c / ((n + 1 : ℝ) : ℂ))) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        ((tendsto_const_nhds (x := C)).div_atTop
          ((tendsto_rpow_atTop (zero_lt_one.trans hp)).comp hnat))
        (Eventually.of_forall fun _ ↦ norm_nonneg _) hr
    simpa using hr_tend.add ((tendsto_const_nhds (x := (1 : ℂ))).add hdiv)
  have hw_lb : ∀ᶠ n in atTop, 1 / 2 ≤ ‖w n‖ :=
    (hw_tend.norm.eventually (lt_mem_nhds (by rw [norm_one]; norm_num :
      (1 / 2 : ℝ) < ‖(1 : ℂ)‖))).mono fun _ h ↦ h.le
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hb.and (hr.and hw_lb))
  let a' : ℕ → ℝ := fun k ↦ ‖b (k + N) * x ^ (k + N)‖
  have ha'_pos : ∀ k : ℕ, 0 < a' k := fun k ↦
    norm_pos_iff.mpr (mul_ne_zero (hN (k + N) (Nat.le_add_left N k)).1 (pow_ne_zero _ hx_ne))
  rw [← _root_.summable_nat_add_iff N]; change Summable a' ↔ c.re < -1
  let q : ℝ := min p 2; have hq_gt : 1 < q := lt_min hp one_lt_two
  let C' : ℝ := 4 * (C + c.im ^ 2 + |c.re| * (N : ℝ)) + 2 * c.re ^ 2
  have hcre_lb : ∀ᶠ (k : ℕ) in atTop, 1 / 2 ≤ 1 + c.re / ((k : ℝ) + 1) :=
    (((tendsto_const_nhds (x := (1 : ℝ))).add
      ((tendsto_const_nhds (x := c.re)).div_atTop hnat)).congr fun _ ↦ rfl).eventually
      (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1 + 0)) |>.mono fun _ h ↦ h.le
  have hgauss : ∀ᶠ k in atTop,
      |a' k / a' (k + 1) - (1 + (-c.re) / (k + 1 : ℝ))| ≤ C' / (k + 1 : ℝ) ^ q := by
    filter_upwards [hcre_lb] with k hk_cre
    let n : ℕ := k + N; rcases hN n (Nat.le_add_left N k) with ⟨_, hrn, hwn⟩
    have hn1_pos : (0 : ℝ) < n + 1 := by positivity
    have hk1_pos : (0 : ℝ) < k + 1 := by positivity
    have hk1_ge1 : (1 : ℝ) ≤ k + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hkn1 : (k + 1 : ℝ) ≤ n + 1 := by exact_mod_cast Nat.succ_le_succ (Nat.le_add_right k N)
    have ha_ratio : a' k / a' (k + 1) = ‖w n‖⁻¹ := by
      dsimp only [a', w]
      rw [show k + 1 + N = n + 1 by omega, norm_mul, norm_mul, norm_pow, norm_pow, pow_succ',
        norm_div, norm_mul, inv_div]
      have hb1_norm : ‖b (n + 1)‖ ≠ 0 :=
        norm_ne_zero_iff.mpr (hN (n + 1) (Nat.le_succ_of_le (Nat.le_add_left N k))).1
      rw [show ‖b n‖ * ‖x‖ ^ n / (‖b (n + 1)‖ * (‖x‖ * ‖x‖ ^ n)) = ‖b n‖ / (‖b (n + 1)‖ * ‖x‖) by
        field_simp [pow_ne_zero n hx_pos.ne'],
        div_eq_div_iff (mul_ne_zero hb1_norm hx_pos.ne') hb1_norm]
      calc ‖b n‖ * ‖b (n + 1)‖ = ((‖x‖ * ‖t‖) * ‖b n‖) * ‖b (n + 1)‖ := by rw [hx, one_mul]
        _ = ‖t‖ * ‖b n‖ * (‖b (n + 1)‖ * ‖x‖) := by ring
    have hu_ge : 1 / 2 ≤ 1 + c.re / (n + 1 : ℝ) := by
      have hdiff : |c.re / (n + 1 : ℝ)| ≤ |c.re / (k + 1 : ℝ)| := by
        rw [abs_div, abs_div, abs_of_pos hn1_pos, abs_of_pos hk1_pos]
        exact div_le_div_of_nonneg_left (abs_nonneg _) hk1_pos hkn1
      rcases le_or_gt 0 c.re with hc_nn | hc_neg
      · linarith [div_nonneg hc_nn hn1_pos.le]
      · rw [abs_of_neg (div_neg_of_neg_of_pos hc_neg hn1_pos),
          abs_of_neg (div_neg_of_neg_of_pos hc_neg hk1_pos)] at hdiff; linarith
    have hpow_q2 : (k + 1 : ℝ) ^ q ≤ (k + 1 : ℝ) ^ 2 := by
      simpa [Real.rpow_ofNat] using Real.rpow_le_rpow_of_exponent_le hk1_ge1 (min_le_right p 2)
    have hwn_diff1 : |‖w n‖ - (1 + c.re / (n + 1 : ℝ))| ≤ (C + c.im ^ 2) / (k + 1 : ℝ) ^ q := by
      have hpow_qp : (k + 1 : ℝ) ^ q ≤ (n + 1 : ℝ) ^ p :=
        (Real.rpow_le_rpow_of_exponent_le hk1_ge1 (min_le_left p 2)).trans
          (Real.rpow_le_rpow hk1_pos.le hkn1 (zero_le_one.trans hp.le))
      have h1 : |‖w n‖ - ‖1 + c / ((n + 1 : ℝ) : ℂ)‖| ≤ C / (k + 1 : ℝ) ^ q :=
        (abs_norm_sub_norm_le _ _).trans (hrn.trans (div_le_div_of_nonneg_left hC
          (Real.rpow_pos_of_pos hk1_pos q) hpow_qp))
      have h2 := norm_one_add_complex_div_sub_le c (Nat.le_add_right k N) hu_ge (min_le_right p 2)
      exact (abs_sub_le _ _ _).trans ((add_le_add h1 h2).trans_eq (by ring))
    have hshift_diff : |(1 + c.re / (n + 1 : ℝ)) - (1 + c.re / (k + 1 : ℝ))| ≤
        |c.re| * (N : ℝ) / (k + 1 : ℝ) ^ q := by
      have hid : (1 + c.re / (n + 1 : ℝ)) - (1 + c.re / (k + 1 : ℝ)) =
          -(c.re * (N : ℝ)) / ((n + 1 : ℝ) * (k + 1 : ℝ)) := by
        rw [show (n : ℝ) = (k : ℝ) + (N : ℝ) by exact_mod_cast (rfl : n = k + N)]
        field_simp [hn1_pos.ne', hk1_pos.ne']; ring
      rw [hid, abs_div, abs_neg, abs_mul, abs_of_nonneg (Nat.cast_nonneg N : (0 : ℝ) ≤ (N : ℝ)),
        abs_of_pos (mul_pos hn1_pos hk1_pos)]
      exact div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hk1_pos q)
        (hpow_q2.trans (by nlinarith))
    have hwn_diff2 : |‖w n‖ - (1 + c.re / (k + 1 : ℝ))| ≤
        (C + c.im ^ 2 + |c.re| * (N : ℝ)) / (k + 1 : ℝ) ^ q :=
      (abs_sub_le _ _ _).trans ((add_le_add hwn_diff1 hshift_diff).trans_eq (by ring))
    let α : ℝ := c.re / (k + 1 : ℝ)
    have hwn_pos : 0 < ‖w n‖ := by linarith
    have h1α_pos : 0 < 1 + α := by dsimp only [α]; linarith
    have hid_inv : ‖w n‖⁻¹ - (1 - α) =
        ((1 + α) - ‖w n‖) / (‖w n‖ * (1 + α)) + α ^ 2 / (1 + α) := by
      field_simp [hwn_pos.ne', h1α_pos.ne']; ring
    have hterm1 : |((1 + α) - ‖w n‖) / (‖w n‖ * (1 + α))| ≤
        4 * ((C + c.im ^ 2 + |c.re| * (N : ℝ)) / (k + 1 : ℝ) ^ q) := by
      rw [abs_div, abs_of_pos (mul_pos hwn_pos h1α_pos), abs_sub_comm]
      have hden_ge : (1 / 4 : ℝ) ≤ ‖w n‖ * (1 + α) := by dsimp only [α]; nlinarith
      exact (div_le_div_of_nonneg_left (abs_nonneg _) (by norm_num) hden_ge).trans
        (by rw [div_div_eq_mul_div, div_one, mul_comm 4]; gcongr)
    have hterm2 : |α ^ 2 / (1 + α)| ≤ 2 * (c.re ^ 2 / (k + 1 : ℝ) ^ q) := by
      rw [abs_div, abs_of_pos h1α_pos, abs_of_nonneg (sq_nonneg α)]
      refine (div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num) hk_cre).trans ?_
      rw [div_div_eq_mul_div, div_one, mul_comm 2]; gcongr; dsimp only [α]; rw [div_pow]
      exact div_le_div_of_nonneg_left (sq_nonneg _) (Real.rpow_pos_of_pos hk1_pos q) hpow_q2
    rw [ha_ratio, show 1 + (-c.re) / (k + 1 : ℝ) = 1 - α by dsimp only [α]; ring, hid_inv]
    exact (abs_add_le _ _).trans ((add_le_add hterm1 hterm2).trans_eq (by dsimp only [C']; ring))
  rw [Real.summable_iff_one_lt_of_gauss_ratio ha'_pos (by positivity : 0 ≤ C') hq_gt hgauss]
  constructor <;> intro h <;> linarith

/-- **Boundary circle Raabe bridge (real expansion coefficient)**:
on the critical circle `‖x‖ * ‖t‖ = 1` with eventually nonzero `b n`, if
`‖b (n + 1) / (t * b n) - (1 + (c : ℂ) / (n + 1 : ℝ))‖ ≤ C / (n + 1 : ℝ) ^ p` eventually with
`p > 1` and `C ≥ 0`, then `∑' n, ‖b n * x ^ n‖` converges if and only if `c < -1`. -/
theorem summable_norm_pow_on_circle_of_ratio_expansion {b : ℕ → ℂ} {t x : ℂ} {c C p : ℝ}
    (hx : ‖x‖ * ‖t‖ = 1) (hb : ∀ᶠ n in atTop, b n ≠ 0) (hC : 0 ≤ C) (hp : 1 < p)
    (hr : ∀ᶠ n in atTop,
      ‖b (n + 1) / (t * b n) - (1 + (c : ℂ) / (n + 1 : ℝ))‖ ≤ C / (n + 1 : ℝ) ^ p) :
    Summable (fun n : ℕ ↦ ‖b n * x ^ n‖) ↔ c < -1 := by
  simpa using summable_norm_pow_on_circle_of_complex_ratio_expansion hx hb hC hp hr

end RatioConvergenceAndRaabe

/-! ### 4. Binomial Cauchy-Product Convolution Theorem -/

section BinomialCauchyProduct

private lemma summable_norm_ascPochhammer_div_factorial_mul_pow (κ : ℂ) {w : ℂ} (hw : ‖w‖ < 1) :
    Summable (fun k : ℕ ↦ ‖(ascPochhammer ℂ k).eval κ / (k ! : ℂ) * w ^ k‖) := by
  let u : ℕ → ℂ := fun k ↦ (ascPochhammer ℂ k).eval κ / (k ! : ℂ)
  by_cases hneg : ∃ m : ℕ, κ = -(m : ℂ)
  · rcases hneg with ⟨m, rfl⟩
    refine summable_of_ne_finset_zero (s := range (m + 1)) fun k hk ↦ ?_
    simp [ascPochhammer_eval_neg_natCast_of_lt
      (Nat.lt_of_not_ge fun hle ↦ hk (mem_range.mpr (Nat.lt_succ_of_le hle)))]
  · push Not at hneg
    have hu_ne : ∀ k : ℕ, u k ≠ 0 := fun k ↦ div_ne_zero (by
      rw [Ne, ascPochhammer_eval_eq_zero_iff]; rintro ⟨m, _, hm⟩
      exact hneg m (by linear_combination hm)) (Nat.cast_ne_zero.mpr k.factorial_ne_zero)
    have hsub : Tendsto (fun k : ℕ ↦ (κ - 1) / ((k : ℂ) + 1)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hnat : Tendsto (fun k : ℕ ↦ (k : ℝ) + 1) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      refine ((tendsto_const_nhds (x := ‖κ - 1‖)).div_atTop hnat).congr fun k ↦ ?_
      rw [norm_div, show ((k : ℂ) + 1) = (((k : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hratio : Tendsto (fun k : ℕ ↦ u (k + 1) / u k) atTop (𝓝 (1 : ℂ)) := by
      have hadd := (tendsto_const_nhds (x := (1 : ℂ))).add hsub; rw [add_zero] at hadd
      refine hadd.congr fun k ↦ ?_
      dsimp only [u]; rw [ascPochhammer_succ_eval, Nat.factorial_succ]; push_cast
      have hk1 : (k : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
      have hkfac : (k ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
      have hpoch : (ascPochhammer ℂ k).eval κ ≠ 0 := fun h0 ↦ hu_ne k (by simp [u, h0])
      field_simp [hk1, hkfac, hpoch]; ring
    exact summable_norm_pow_of_ratio_tendsto (Eventually.of_forall hu_ne) hratio (by simpa using hw)

/-- **Binomial Cauchy-product convolution theorem (`HasSum` form)**:
for `c, κ, z : ℂ` with `‖c * z‖ < 1` and `Summable (fun n ↦ ‖b n * z ^ n‖)`, the Cauchy product
of `(1 - c * z) ^ (-κ)` and `∑' n, b n * z ^ n` equals `((1 - c * z) ^ (-κ)) * ∑' n, b n * z ^ n`.
-/
theorem hasSum_cpow_one_sub_mul_powerSeries {c κ z : ℂ} {b : ℕ → ℂ}
    (hcz : ‖c * z‖ < 1) (hb : Summable (fun n : ℕ ↦ ‖b n * z ^ n‖)) :
    HasSum
      (fun j : ℕ ↦
        (∑ l ∈ range (j + 1),
          c ^ (j - l) * ((ascPochhammer ℂ (j - l)).eval κ / ((j - l)! : ℂ)) * b l) * z ^ j)
      ((1 - c * z) ^ (-κ) * ∑' n : ℕ, b n * z ^ n) := by
  let f : ℕ → ℂ := fun k ↦ c ^ k * ((ascPochhammer ℂ k).eval κ / (k ! : ℂ)) * z ^ k
  let g : ℕ → ℂ := fun l ↦ b l * z ^ l
  have hf_hasSum : HasSum f ((1 - c * z) ^ (-κ)) :=
    (hasSum_one_sub_cpow_neg κ hcz).congr_fun fun k ↦ by dsimp only [f]; rw [mul_pow]; ring
  have hf_norm : Summable (fun k ↦ ‖f k‖) :=
    (summable_norm_ascPochhammer_div_factorial_mul_pow κ hcz).congr fun k ↦ by
      dsimp only [f]; rw [mul_pow]; ring_nf
  have hprod := hasSum_sum_range_mul_of_summable_norm hf_norm hb
  rw [hf_hasSum.tsum_eq] at hprod; refine hprod.congr_fun fun j ↦ ?_
  rw [← sum_range_reflect (fun k ↦ f k * g (j - k)) (j + 1), sum_mul]
  refine sum_congr rfl fun l hl ↦ ?_
  have hlj : l ≤ j := Nat.lt_succ_iff.mp (mem_range.mp hl)
  rw [show j + 1 - 1 - l = j - l by omega, Nat.sub_sub_self hlj]; dsimp only [f, g]
  rw [← show z ^ (j - l) * z ^ l = z ^ j by rw [← pow_add, Nat.sub_add_cancel hlj]]; ring

/-- **Binomial Cauchy-product convolution theorem (`tsum` form)**:
`((1 - c * z) ^ (-κ)) * ∑' n, b n * z ^ n` equals the Cauchy-product series whenever `‖c * z‖ < 1`
and `Summable (fun n ↦ ‖b n * z ^ n‖)`. -/
theorem tsum_cpow_one_sub_mul_powerSeries {c κ z : ℂ} {b : ℕ → ℂ}
    (hcz : ‖c * z‖ < 1) (hb : Summable (fun n : ℕ ↦ ‖b n * z ^ n‖)) :
    (1 - c * z) ^ (-κ) * ∑' n : ℕ, b n * z ^ n =
      ∑' j : ℕ,
        (∑ l ∈ range (j + 1),
          c ^ (j - l) * ((ascPochhammer ℂ (j - l)).eval κ / ((j - l)! : ℂ)) * b l) * z ^ j :=
  (hasSum_cpow_one_sub_mul_powerSeries hcz hb).tsum_eq.symm

end BinomialCauchyProduct

/-! ### 5. Boundary Witness -/

section BoundaryWitness

/-- Boundary Raabe witness for `Complex.summable_norm_pow_on_circle_of_ratio_expansion`:
for `b n = ((n + 1 : ℂ) ^ (-2 : ℤ))` at `t = 1, x = 1` (`c = -2 < -1`), the series is summable,
whereas for `b n = ((n + 1 : ℂ) ^ (-1 : ℤ))` (`c = -1`), it is not summable. -/
theorem summable_norm_pow_on_circle_witness :
    Summable (fun n : ℕ ↦ ‖((n + 1 : ℂ) ^ (-2 : ℤ)) * (1 : ℂ) ^ n‖) ∧
      ¬ Summable (fun n : ℕ ↦ ‖((n + 1 : ℂ) ^ (-1 : ℤ)) * (1 : ℂ) ^ n‖) := by
  have hcast : ∀ n : ℕ, ((n + 1 : ℕ) + 1 : ℂ) = ((n + 2 : ℕ) : ℂ) ∧
      ((n + 1 : ℝ) : ℂ) = ((n + 1 : ℕ) : ℂ) := fun n ↦ ⟨by push_cast; ring, by push_cast; rfl⟩
  refine ⟨?_, ?_⟩
  · refine (summable_norm_pow_on_circle_of_ratio_expansion
      (b := fun n ↦ (n + 1 : ℂ) ^ (-2 : ℤ)) (t := 1) (x := 1) (c := -2) (C := 3) (p := 2)
      (by simp) (Eventually.of_forall fun n ↦ zpow_ne_zero _ (by
        exact_mod_cast Nat.succ_ne_zero n)) (by norm_num) one_lt_two ?_).mpr (by norm_num)
    refine Eventually.of_forall fun n ↦ ?_
    have hn1 : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    have hn2 : ((n + 2 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hdiff : ((n + 1 : ℕ) + 1 : ℂ) ^ (-2 : ℤ) / (1 * ((n : ℂ) + 1) ^ (-2 : ℤ)) -
        (1 + ((-2 : ℝ) : ℂ) / ((n + 1 : ℝ) : ℂ)) =
        (3 * (n : ℂ) + 5) / (((n + 2 : ℕ) : ℂ) ^ 2 * ((n + 1 : ℕ) : ℂ)) := by
      rw [(hcast n).1, (hcast n).2, show (n : ℂ) + 1 = ((n + 1 : ℕ) : ℂ) by push_cast; rfl,
        show ((-2 : ℝ) : ℂ) = -2 by norm_num, zpow_neg, zpow_neg,
        show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast, zpow_natCast]
      field_simp [hn1, hn2]; push_cast; ring
    rw [hdiff, norm_div, norm_mul, norm_pow, Complex.norm_natCast, Complex.norm_natCast,
      Real.rpow_two]
    have hnum : ‖3 * (n : ℂ) + 5‖ ≤ 3 * ((n + 2 : ℕ) : ℝ) :=
      (norm_add_le _ _).trans (by simp; linarith)
    calc ‖3 * (n : ℂ) + 5‖ / (((n + 2 : ℕ) : ℝ) ^ 2 * ((n + 1 : ℕ) : ℝ))
        ≤ (3 * ((n + 2 : ℕ) : ℝ)) / (((n + 2 : ℕ) : ℝ) ^ 2 * ((n + 1 : ℕ) : ℝ)) := by gcongr
      _ = 3 / (((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ)) := by
          field_simp [(by positivity : ((n + 2 : ℕ) : ℝ) ≠ 0)]
      _ ≤ 3 / ((n : ℝ) + 1) ^ 2 := by gcongr; push_cast; linarith
  · intro hs
    have hlt := (summable_norm_pow_on_circle_of_ratio_expansion
      (b := fun n ↦ (n + 1 : ℂ) ^ (-1 : ℤ)) (t := 1) (x := 1) (c := -1) (C := 1) (p := 2)
      (by simp) (Eventually.of_forall fun n ↦ zpow_ne_zero _ (by
        exact_mod_cast Nat.succ_ne_zero n)) (by norm_num) one_lt_two ?_).mp hs
    · norm_num at hlt
    · refine Eventually.of_forall fun n ↦ ?_
      have hn1 : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
      have hn2 : ((n + 2 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hdiff : ((n + 1 : ℕ) + 1 : ℂ) ^ (-1 : ℤ) / (1 * ((n : ℂ) + 1) ^ (-1 : ℤ)) -
          (1 + ((-1 : ℝ) : ℂ) / ((n + 1 : ℝ) : ℂ)) =
          1 / (((n + 2 : ℕ) : ℂ) * ((n + 1 : ℕ) : ℂ)) := by
        rw [(hcast n).1, (hcast n).2, show (n : ℂ) + 1 = ((n + 1 : ℕ) : ℂ) by push_cast; rfl,
          show ((-1 : ℝ) : ℂ) = -1 by norm_num, zpow_neg_one, zpow_neg_one]
        field_simp [hn1, hn2]; push_cast; ring
      rw [hdiff, norm_div, norm_one, norm_mul, Complex.norm_natCast, Complex.norm_natCast,
        Real.rpow_two]
      exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by push_cast; nlinarith)

end BoundaryWitness

end Complex

/-! ### 6. Sharpness Witness for Equal-Modulus Characteristic Roots -/

namespace ODE

/-- **Sharpness witness for equal-modulus roots**: the recurrence `b (n + 2) + b n = 0`
(`p n = 0`, `q n = 1`) has distinct characteristic roots `t₁ = Complex.I` and `t₂ = -Complex.I`
of equal modulus `‖t₁‖ = ‖t₂‖ = 1`, and its nowhere-vanishing solution `b n = (-1 : ℂ) ^ (n / 2)`
has no limit for `b (n + 1) / b n`. -/
theorem exists_distinct_roots_equal_norm_divergent_ratio :
    ∃ (p q b : ℕ → ℂ) (t₁ t₂ : ℂ),
      t₁ ≠ t₂ ∧ ‖t₁‖ = ‖t₂‖ ∧
        Tendsto p atTop (𝓝 (-(t₁ + t₂))) ∧ Tendsto q atTop (𝓝 (t₁ * t₂)) ∧
        IsTwoStepRecurrenceSol p q b 0 ∧ (∀ n, b n ≠ 0) ∧
        ¬ ∃ L : ℂ, Tendsto (fun n ↦ b (n + 1) / b n) atTop (𝓝 L) := by
  let p : ℕ → ℂ := fun _ ↦ 0; let q : ℕ → ℂ := fun _ ↦ 1
  let b : ℕ → ℂ := fun n ↦ (-1 : ℂ) ^ (n / 2)
  refine ⟨p, q, b, Complex.I, -Complex.I, ?_, by simp, by simp [p, add_neg_cancel],
    by simp [q, Complex.I_mul_I], ?_, fun n ↦ pow_ne_zero _ (by norm_num), ?_⟩
  · intro h; have him := congrArg Complex.im h; norm_num at him
  · intro n _; simp only [p, q, b, zero_mul, add_zero, one_mul,
      show (n + 2) / 2 = n / 2 + 1 by omega, pow_succ]; ring
  · rintro ⟨L, hL⟩
    have heven : Tendsto (fun k : ℕ ↦ b (2 * k + 1) / b (2 * k)) atTop (𝓝 L) :=
      hL.comp (tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun k hk ↦ by omega⟩)
    have heven1 : Tendsto (fun k : ℕ ↦ b (2 * k + 1) / b (2 * k)) atTop (𝓝 1) :=
      tendsto_const_nhds.congr fun k ↦ by
        simp only [b, show (2 * k + 1) / 2 = k by omega, show (2 * k) / 2 = k by omega]
        exact (div_self (pow_ne_zero k (by norm_num))).symm
    have hodd : Tendsto (fun k : ℕ ↦ b (2 * k + 2) / b (2 * k + 1)) atTop (𝓝 L) :=
      hL.comp (tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun k hk ↦ by omega⟩)
    have hodd1 : Tendsto (fun k : ℕ ↦ b (2 * k + 2) / b (2 * k + 1)) atTop (𝓝 (-1)) :=
      tendsto_const_nhds.congr fun k ↦ by
        simp only [b, show (2 * k + 2) / 2 = k + 1 by omega,
          show (2 * k + 1) / 2 = k by omega, pow_succ]
        have hne : (-1 : ℂ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
        field_simp [hne]
    have hcontra : (1 : ℂ) = -1 :=
      (tendsto_nhds_unique heven1 heven).trans (tendsto_nhds_unique hodd hodd1)
    norm_num at hcontra

end ODE
