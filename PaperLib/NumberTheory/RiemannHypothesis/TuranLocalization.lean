module

public import PaperLib.NumberTheory.Analytic.ChebyshevDyadic
public import Mathlib.NumberTheory.LSeries.RiemannZeta

import Mathlib.NumberTheory.LSeries.Nonvanishing

/-!
# Turán's Localization Criterion for Zero-Free Regions of the Riemann Zeta Function

This module formalizes Turán's semi-global zero-free localization criterion relating local upper
bounds on prime Dirichlet exponential sums to local zero-free half-strips of the Riemann zeta
function, together with monotonicity properties, unconditional $\mathrm{Re}(s) \ge 1$ base cases,
positive and negative non-vacuity witnesses, and (under standard Lean axioms) conditional
eliminators:

1. **Canonical predicates**: `TuranPrimeSumBound D E c T β`, `TuranZeroFreeRegion E T β`,
   `TuranLocalizationCriterionAt D E c T β`, and `TuranLocalizationCriterion`, with `_def` and
   `_iff` unfolding APIs and conjugate symmetry.
2. **Monotonicity**: monotonicity of `TuranPrimeSumBound` in the constant `c`, logarithmic/power
   exponents, vertical exponent `E`, and radial parameter `β`, and of `TuranZeroFreeRegion` in
   `β ^ 2` and `E`.
3. **Unconditional base cases and witnesses**: unconditional validity when `1 - β ^ 2 ≥ 1`
   (including `β = 0`), non-vacuous positive and negative witnesses for `TuranPrimeSumBound`, a
   negative witness for `TuranZeroFreeRegion` via `ζ(-2) = 0`, and a small-`T` negative witness
   for `TuranLocalizationCriterionAt`.
4. **Conditional consequences**: direct, coordinate, negative-imaginary, and `|s.im|` eliminators
   for `TuranZeroFreeRegion`, `TuranLocalizationCriterionAt`, and `TuranLocalizationCriterion`
   (including its `E = 1 / 2` specialization).

All theorems in this file are proved unconditionally under standard Lean axioms.

## Main declarations

- `TuranPrimeSumBound`, `turanPrimeSumBound_def`, `turanPrimeSumBound_iff`,
  `TuranZeroFreeRegion`, `turanZeroFreeRegion_def`, `turanZeroFreeRegion_iff`,
  `turanZeroFreeRegion_iff_re_im`, `turanZeroFreeRegion_iff_neg_im`,
  `TuranLocalizationCriterionAt`, `turanLocalizationCriterionAt_def`,
  `turanLocalizationCriterionAt_iff`, `TuranLocalizationCriterion`,
  `turanLocalizationCriterion_def`, `turanLocalizationCriterion_iff`.
- `turanPrimeSumBound_of_le`, `turanPrimeSumBound_of_exponent_le`, `turanPrimeSumBound_of_E_le`,
  `turanPrimeSumBound_of_beta_le`, `turanZeroFreeRegion_of_sq_le`, `turanZeroFreeRegion_of_E_le`,
  `turanZeroFreeRegion_mono`.
- `turanZeroFreeRegion_of_one_le_sub_sq`, `turanZeroFreeRegion_zero`,
  `turanLocalizationCriterionAt_of_one_le_sub_sq`, `turanLocalizationCriterionAt_zero`,
  `turanPrimeSumBound_witness`, `not_turanPrimeSumBound_witness`,
  `not_turanZeroFreeRegion_half_one_two`, `not_turanLocalizationCriterionAt_one_half_one_one_two`.
- `TuranZeroFreeRegion.riemannZeta_ne_zero`, `TuranZeroFreeRegion.riemannZeta_ne_zero_re_im`,
  `TuranZeroFreeRegion.riemannZeta_ne_zero_of_neg_im`,
  `TuranZeroFreeRegion.riemannZeta_ne_zero_of_abs_im`,
  `TuranLocalizationCriterionAt.riemannZeta_ne_zero`,
  `TuranLocalizationCriterionAt.riemannZeta_ne_zero_of_abs_im`,
  `TuranLocalizationCriterion.exists_threshold`,
  `TuranLocalizationCriterion.exists_threshold_half`,
  `TuranLocalizationCriterion.exists_threshold_zeta_ne_zero`.
-/

@[expose] public section

open Complex Set
open scoped ComplexConjugate

/-! ### 1. Canonical Definitions and Unfolding API -/

/-- Turán's local prime Dirichlet polynomial bound with parameters `D`, `E`, `c`, `T`, and `β`:
for every `τ ∈ [T - T ^ E, T + T ^ E]` and natural numbers `N, N₁, N₂` with
`T ^ (D * (1 - β ^ (1 / 6))) ≤ N ≤ N₁ < N₂ ≤ 2 * N ≤ T ^ (D * (1 + β ^ (1 / 6)))`,
one has `‖∑_{N₁ ≤ p ≤ N₂} p ^ (-i τ)‖ ≤ c * (N * (log N) ^ 10 / τ ^ β)`. -/
def TuranPrimeSumBound (D E c T β : ℝ) : Prop :=
  ∀ τ ∈ Icc (T - T ^ E) (T + T ^ E),
    ∀ N N₁ N₂ : ℕ,
      T ^ (D * (1 - β ^ (1 / 6 : ℝ))) ≤ (N : ℝ) → N ≤ N₁ → N₁ < N₂ → N₂ ≤ 2 * N →
      2 * (N : ℝ) ≤ T ^ (D * (1 + β ^ (1 / 6 : ℝ))) →
      ‖AnalyticNumberTheory.primeDirichletSum N₁ N₂ τ‖ ≤
        c * ((N : ℝ) * (Real.log (N : ℝ)) ^ (10 : ℕ) / τ ^ β)

lemma turanPrimeSumBound_def (D E c T β : ℝ) :
    TuranPrimeSumBound D E c T β =
      ∀ τ ∈ Icc (T - T ^ E) (T + T ^ E),
        ∀ N N₁ N₂ : ℕ,
          T ^ (D * (1 - β ^ (1 / 6 : ℝ))) ≤ (N : ℝ) → N ≤ N₁ → N₁ < N₂ → N₂ ≤ 2 * N →
          2 * (N : ℝ) ≤ T ^ (D * (1 + β ^ (1 / 6 : ℝ))) →
          ‖AnalyticNumberTheory.primeDirichletSum N₁ N₂ τ‖ ≤
            c * ((N : ℝ) * (Real.log (N : ℝ)) ^ (10 : ℕ) / τ ^ β) :=
  rfl

theorem turanPrimeSumBound_iff (D E c T β : ℝ) :
    TuranPrimeSumBound D E c T β ↔
      ∀ τ ∈ Icc (T - T ^ E) (T + T ^ E),
        ∀ N N₁ N₂ : ℕ,
          T ^ (D * (1 - β ^ (1 / 6 : ℝ))) ≤ (N : ℝ) → N ≤ N₁ → N₁ < N₂ → N₂ ≤ 2 * N →
          2 * (N : ℝ) ≤ T ^ (D * (1 + β ^ (1 / 6 : ℝ))) →
          ‖AnalyticNumberTheory.primeDirichletSum N₁ N₂ τ‖ ≤
            c * ((N : ℝ) * (Real.log (N : ℝ)) ^ (10 : ℕ) / τ ^ β) :=
  Iff.rfl

/-- Localized zero-free half-strip for `ζ`: `ζ(s) ≠ 0` whenever `1 - β ^ 2 < s.re` and
`s.im ∈ [T - T ^ E, T + T ^ E]`. -/
def TuranZeroFreeRegion (E T β : ℝ) : Prop :=
  ∀ s : ℂ, 1 - β ^ 2 < s.re → s.im ∈ Icc (T - T ^ E) (T + T ^ E) → riemannZeta s ≠ 0

lemma turanZeroFreeRegion_def (E T β : ℝ) :
    TuranZeroFreeRegion E T β =
      ∀ s : ℂ, 1 - β ^ 2 < s.re → s.im ∈ Icc (T - T ^ E) (T + T ^ E) → riemannZeta s ≠ 0 :=
  rfl

theorem turanZeroFreeRegion_iff (E T β : ℝ) :
    TuranZeroFreeRegion E T β ↔
      ∀ s : ℂ, 1 - β ^ 2 < s.re → s.im ∈ Icc (T - T ^ E) (T + T ^ E) → riemannZeta s ≠ 0 :=
  Iff.rfl

/-- Coordinate characterization of `TuranZeroFreeRegion` in terms of `σ + t * I`. -/
theorem turanZeroFreeRegion_iff_re_im (E T β : ℝ) :
    TuranZeroFreeRegion E T β ↔
      ∀ σ : ℝ, 1 - β ^ 2 < σ →
        ∀ t ∈ Icc (T - T ^ E) (T + T ^ E), riemannZeta ((σ : ℂ) + (t : ℂ) * I) ≠ 0 := by
  refine ⟨fun h σ hσ t ht ↦ h _ (by simpa using hσ) (by simpa using ht), fun h s hre him ↦ ?_⟩
  rw [← Complex.re_add_im s]
  exact h s.re hre s.im him

/-- Conjugate symmetry of `TuranZeroFreeRegion`: nonvanishing on `s.im ∈ [T - T ^ E, T + T ^ E]`
is equivalent to nonvanishing on `s.im ∈ [-(T + T ^ E), -(T - T ^ E)]`. -/
theorem turanZeroFreeRegion_iff_neg_im (E T β : ℝ) :
    TuranZeroFreeRegion E T β ↔
      ∀ s : ℂ, 1 - β ^ 2 < s.re →
        s.im ∈ Icc (-(T + T ^ E)) (-(T - T ^ E)) → riemannZeta s ≠ 0 := by
  have step : ∀ {a b : ℝ} {s : ℂ}, s.im ∈ Icc (-b) (-a) → (conj s).im ∈ Icc a b := by
    intro a b s h
    simp only [conj_im, mem_Icc] at h ⊢
    exact ⟨by linarith [h.2], by linarith [h.1]⟩
  refine ⟨fun h s hre him hζ ↦ h (conj s) (by simpa using hre) (step him)
      (by rw [riemannZeta_conj, hζ, map_zero]),
    fun h s hre him hζ ↦ h (conj s) (by simpa using hre)
      (by simpa [neg_neg] using step (a := -(T + T ^ E)) (b := -(T - T ^ E)) (by simpa using him))
      (by rw [riemannZeta_conj, hζ, map_zero])⟩

/-- Pointwise Turán localization implication: `TuranPrimeSumBound` implies
`TuranZeroFreeRegion`. -/
def TuranLocalizationCriterionAt (D E c T β : ℝ) : Prop :=
  TuranPrimeSumBound D E c T β → TuranZeroFreeRegion E T β

lemma turanLocalizationCriterionAt_def (D E c T β : ℝ) :
    TuranLocalizationCriterionAt D E c T β =
      (TuranPrimeSumBound D E c T β → TuranZeroFreeRegion E T β) :=
  rfl

theorem turanLocalizationCriterionAt_iff (D E c T β : ℝ) :
    TuranLocalizationCriterionAt D E c T β ↔
      (TuranPrimeSumBound D E c T β → TuranZeroFreeRegion E T β) :=
  Iff.rfl

/-- Turán's asymptotic localization criterion: for all `D > 0`, `0 < E ≤ 9 / 10`, `0 < β < 1`, and
`c > 0`, there exists `T₀ > 0` such that `TuranLocalizationCriterionAt D E c T β` holds for all
`T ≥ T₀`. -/
def TuranLocalizationCriterion : Prop :=
  ∀ D : ℝ, 0 < D → ∀ E : ℝ, 0 < E → E ≤ 9 / 10 → ∀ β : ℝ, 0 < β → β < 1 → ∀ c : ℝ, 0 < c →
    ∃ T₀ : ℝ, 0 < T₀ ∧ ∀ T : ℝ, T₀ ≤ T → TuranLocalizationCriterionAt D E c T β

lemma turanLocalizationCriterion_def :
    TuranLocalizationCriterion =
      ∀ D : ℝ, 0 < D → ∀ E : ℝ, 0 < E → E ≤ 9 / 10 → ∀ β : ℝ, 0 < β → β < 1 → ∀ c : ℝ, 0 < c →
        ∃ T₀ : ℝ, 0 < T₀ ∧ ∀ T : ℝ, T₀ ≤ T → TuranLocalizationCriterionAt D E c T β :=
  rfl

theorem turanLocalizationCriterion_iff :
    TuranLocalizationCriterion ↔
      ∀ D : ℝ, 0 < D → ∀ E : ℝ, 0 < E → E ≤ 9 / 10 → ∀ β : ℝ, 0 < β → β < 1 → ∀ c : ℝ, 0 < c →
        ∃ T₀ : ℝ, 0 < T₀ ∧ ∀ T : ℝ, T₀ ≤ T → TuranLocalizationCriterionAt D E c T β :=
  Iff.rfl

/-! ### 2. Monotonicity and Subinterval Narrowing -/

private lemma one_le_log_of_three_le {x : ℝ} (hx : 3 ≤ x) : 1 ≤ Real.log x := by
  have he : Real.exp 1 ≤ x := le_trans (le_of_lt (lt_trans Real.exp_one_lt_d9 (by norm_num))) hx
  simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) he

/-- Monotonicity of `TuranPrimeSumBound` in the multiplicative constant `c` when `T - T ^ E ≥ 0`. -/
theorem turanPrimeSumBound_of_le {D E c₁ c₂ T β : ℝ}
    (hc : c₁ ≤ c₂) (hT : 0 ≤ T - T ^ E) (h : TuranPrimeSumBound D E c₁ T β) :
    TuranPrimeSumBound D E c₂ T β := by
  intro τ hτ N N₁ N₂ hN_low hNN₁ hN₁₂ hN₂ h2N_high
  have hlog : 0 ≤ (Real.log (N : ℝ)) ^ (10 : ℕ) := Even.pow_nonneg (by decide : Even (10 : ℕ)) _
  have hrpow : 0 ≤ τ ^ β := Real.rpow_nonneg (hT.trans hτ.1) β
  exact (h τ hτ N N₁ N₂ hN_low hNN₁ hN₁₂ hN₂ h2N_high).trans
    (mul_le_mul_of_nonneg_right hc (by positivity))

/-- Upgrading a prime Dirichlet polynomial bound with logarithmic exponent `γ ≤ 10` and power
decay exponent `b ≥ β` to `TuranPrimeSumBound D E c T β`, assuming `c ≥ 0`, `T - T ^ E ≥ 1`, and
`T ^ (D * (1 - β ^ (1 / 6))) ≥ 3`. -/
theorem turanPrimeSumBound_of_exponent_le {D E c T β γ b : ℝ}
    (hc : 0 ≤ c) (hγ : γ ≤ 10) (hβb : β ≤ b)
    (hT_tau : 1 ≤ T - T ^ E) (hT_N : 3 ≤ T ^ (D * (1 - β ^ (1 / 6 : ℝ))))
    (h :
      ∀ τ ∈ Icc (T - T ^ E) (T + T ^ E),
        ∀ N N₁ N₂ : ℕ,
          T ^ (D * (1 - β ^ (1 / 6 : ℝ))) ≤ (N : ℝ) → N ≤ N₁ → N₁ < N₂ → N₂ ≤ 2 * N →
          2 * (N : ℝ) ≤ T ^ (D * (1 + β ^ (1 / 6 : ℝ))) →
          ‖AnalyticNumberTheory.primeDirichletSum N₁ N₂ τ‖ ≤
            c * ((N : ℝ) * (Real.log (N : ℝ)) ^ γ / τ ^ b)) :
    TuranPrimeSumBound D E c T β := by
  intro τ hτ N N₁ N₂ hN_low hNN₁ hN₁₂ hN₂ h2N_high
  have hτ1 : 1 ≤ τ := hT_tau.trans hτ.1
  have hlog1 : 1 ≤ Real.log (N : ℝ) := one_le_log_of_three_le (hT_N.trans hN_low)
  have hlog_pow : (Real.log (N : ℝ)) ^ γ ≤ (Real.log (N : ℝ)) ^ (10 : ℕ) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hlog1 (by simpa using hγ)
  have hfrac :
      (N : ℝ) * (Real.log (N : ℝ)) ^ γ / τ ^ b ≤
        (N : ℝ) * (Real.log (N : ℝ)) ^ (10 : ℕ) / τ ^ β :=
    div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hlog_pow (Nat.cast_nonneg N))
      (Real.rpow_pos_of_pos (by linarith) β) (Real.rpow_le_rpow_of_exponent_le hτ1 hβb)
  exact (h τ hτ N N₁ N₂ hN_low hNN₁ hN₁₂ hN₂ h2N_high).trans
    (mul_le_mul_of_nonneg_left hfrac hc)

/-- Vertical subinterval narrowing for `TuranPrimeSumBound` when `1 ≤ T`. -/
theorem turanPrimeSumBound_of_E_le {D E₁ E₂ c T β : ℝ}
    (hT : 1 ≤ T) (hE : E₁ ≤ E₂) (h : TuranPrimeSumBound D E₂ c T β) :
    TuranPrimeSumBound D E₁ c T β := by
  intro τ hτ N N₁ N₂ hN_low hNN₁ hN₁₂ hN₂ h2N_high
  have hpow : T ^ E₁ ≤ T ^ E₂ := Real.rpow_le_rpow_of_exponent_le hT hE
  exact h τ ⟨by linarith [hτ.1], by linarith [hτ.2]⟩ N N₁ N₂ hN_low hNN₁ hN₁₂ hN₂ h2N_high

/-- Monotonicity of `TuranPrimeSumBound` in `β`: for `0 ≤ c`, `0 ≤ D`, `1 ≤ T`, `1 ≤ T - T ^ E`,
and `0 ≤ β₁ ≤ β₂`, `TuranPrimeSumBound D E c T β₂` implies `TuranPrimeSumBound D E c T β₁`. -/
theorem turanPrimeSumBound_of_beta_le {D E c T β₁ β₂ : ℝ}
    (hc : 0 ≤ c) (hD : 0 ≤ D) (hT : 1 ≤ T) (hT_tau : 1 ≤ T - T ^ E)
    (hβ₁ : 0 ≤ β₁) (hβ : β₁ ≤ β₂) (h : TuranPrimeSumBound D E c T β₂) :
    TuranPrimeSumBound D E c T β₁ := by
  intro τ hτ N N₁ N₂ hN_low hNN₁ hN₁₂ hN₂ h2N_high
  have hroot : β₁ ^ (1 / 6 : ℝ) ≤ β₂ ^ (1 / 6 : ℝ) := Real.rpow_le_rpow hβ₁ hβ (by norm_num)
  have hN_low' : T ^ (D * (1 - β₂ ^ (1 / 6 : ℝ))) ≤ (N : ℝ) :=
    (Real.rpow_le_rpow_of_exponent_le hT (mul_le_mul_of_nonneg_left (by linarith) hD)).trans hN_low
  have h2N_high' : 2 * (N : ℝ) ≤ T ^ (D * (1 + β₂ ^ (1 / 6 : ℝ))) :=
    h2N_high.trans
      (Real.rpow_le_rpow_of_exponent_le hT (mul_le_mul_of_nonneg_left (by linarith) hD))
  have hτ1 : 1 ≤ τ := hT_tau.trans hτ.1
  have hlog : 0 ≤ (Real.log (N : ℝ)) ^ (10 : ℕ) := Even.pow_nonneg (by decide : Even (10 : ℕ)) _
  have hfrac :
      (N : ℝ) * (Real.log (N : ℝ)) ^ (10 : ℕ) / τ ^ β₂ ≤
        (N : ℝ) * (Real.log (N : ℝ)) ^ (10 : ℕ) / τ ^ β₁ :=
    div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos (by linarith) β₁)
      (Real.rpow_le_rpow_of_exponent_le hτ1 hβ)
  exact (h τ hτ N N₁ N₂ hN_low' hNN₁ hN₁₂ hN₂ h2N_high').trans
    (mul_le_mul_of_nonneg_left hfrac hc)

/-- Shrinking `β ^ 2` preserves `TuranZeroFreeRegion`. -/
theorem turanZeroFreeRegion_of_sq_le {E T β₁ β₂ : ℝ}
    (hβ : β₁ ^ 2 ≤ β₂ ^ 2) (h : TuranZeroFreeRegion E T β₂) : TuranZeroFreeRegion E T β₁ :=
  fun s hre him ↦ h s (by linarith) him

/-- Vertical subinterval narrowing for `TuranZeroFreeRegion` when `1 ≤ T`. -/
theorem turanZeroFreeRegion_of_E_le {E₁ E₂ T β : ℝ}
    (hT : 1 ≤ T) (hE : E₁ ≤ E₂) (h : TuranZeroFreeRegion E₂ T β) : TuranZeroFreeRegion E₁ T β := by
  intro s hre him
  have hpow : T ^ E₁ ≤ T ^ E₂ := Real.rpow_le_rpow_of_exponent_le hT hE
  exact h s hre ⟨by linarith [him.1], by linarith [him.2]⟩

/-- Combined monotonicity of `TuranZeroFreeRegion` in both `E` and `β ^ 2`. -/
theorem turanZeroFreeRegion_mono {E₁ E₂ T β₁ β₂ : ℝ}
    (hT : 1 ≤ T) (hE : E₁ ≤ E₂) (hβ : β₁ ^ 2 ≤ β₂ ^ 2) (h : TuranZeroFreeRegion E₂ T β₂) :
    TuranZeroFreeRegion E₁ T β₁ :=
  turanZeroFreeRegion_of_sq_le hβ (turanZeroFreeRegion_of_E_le hT hE h)

/-! ### 3. Unconditional Base Cases and Non-Vacuity Witnesses -/

/-- Unconditional `Re(s) ≥ 1` base case: `TuranZeroFreeRegion E T β` holds whenever
`1 ≤ 1 - β ^ 2`. -/
theorem turanZeroFreeRegion_of_one_le_sub_sq {E T β : ℝ} (hβ : 1 ≤ 1 - β ^ 2) :
    TuranZeroFreeRegion E T β :=
  fun _ hre _ ↦ riemannZeta_ne_zero_of_one_le_re (le_of_lt (lt_of_le_of_lt hβ hre))

/-- Unconditional base case at `β = 0`: `TuranZeroFreeRegion E T 0` holds for all `E` and `T`. -/
@[simp]
theorem turanZeroFreeRegion_zero (E T : ℝ) : TuranZeroFreeRegion E T 0 :=
  turanZeroFreeRegion_of_one_le_sub_sq (by norm_num)

/-- Unconditional base case for `TuranLocalizationCriterionAt` whenever `1 ≤ 1 - β ^ 2`. -/
theorem turanLocalizationCriterionAt_of_one_le_sub_sq {D E c T β : ℝ} (hβ : 1 ≤ 1 - β ^ 2) :
    TuranLocalizationCriterionAt D E c T β :=
  fun _ ↦ turanZeroFreeRegion_of_one_le_sub_sq hβ

/-- Unconditional base case at `β = 0`: `TuranLocalizationCriterionAt D E c T 0` holds for all
parameters `D`, `E`, `c`, and `T`. -/
@[simp]
theorem turanLocalizationCriterionAt_zero (D E c T : ℝ) :
    TuranLocalizationCriterionAt D E c T 0 :=
  turanLocalizationCriterionAt_of_one_le_sub_sq (by norm_num)

private lemma half_pow_six_rpow_sixth : (((1 / 2 : ℝ) ^ (6 : ℕ)) ^ (1 / 6 : ℝ)) = 1 / 2 := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), Nat.cast_ofNat,
    show (6 : ℝ) * (1 / 6 : ℝ) = 1 by norm_num, Real.rpow_one]

/-- Concrete positive non-vacuous witness for `TuranPrimeSumBound` on the nonempty dyadic range
`[4, 64]` at `D = 2`, `E = 1 / 2`, `c = 12`, `T = 4`, and `β = (1 / 2) ^ 6`. -/
theorem turanPrimeSumBound_witness :
    TuranPrimeSumBound 2 (1 / 2) 12 4 ((1 / 2 : ℝ) ^ (6 : ℕ)) := by
  have h4half : (4 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
    rw [← Real.sqrt_eq_rpow, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hlow : (4 : ℝ) ^ (2 * (1 - ((1 / 2 : ℝ) ^ (6 : ℕ)) ^ (1 / 6 : ℝ))) = 4 := by
    rw [half_pow_six_rpow_sixth]; norm_num
  intro τ hτ N N₁ N₂ hN_low _ _ hN₂ _
  rw [hlow] at hN_low
  rw [h4half] at hτ
  have hlog_pow : (1 : ℝ) ≤ (Real.log (N : ℝ)) ^ (10 : ℕ) :=
    one_le_pow₀ (one_le_log_of_three_le (by linarith))
  have hτ_pos : 0 < τ := by linarith [hτ.1]
  have hτ_le : τ ^ ((1 / 2 : ℝ) ^ (6 : ℕ)) ≤ 6 := calc
    τ ^ ((1 / 2 : ℝ) ^ (6 : ℕ))
        ≤ 6 ^ ((1 / 2 : ℝ) ^ (6 : ℕ)) :=
          Real.rpow_le_rpow hτ_pos.le (by linarith [hτ.2]) (by positivity)
    _ ≤ 6 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    _ = 6 := Real.rpow_one 6
  have hcard : ((Nat.primesInIcc N₁ N₂).card : ℝ) ≤ 2 * (N : ℝ) := by
    have hsub : Nat.primesInIcc N₁ N₂ ⊆ Finset.Icc 1 (2 * N) := fun p hp ↦ by
      obtain ⟨_, hp_le, hp_prime⟩ := Nat.mem_primesInIcc.mp hp
      exact Finset.mem_Icc.mpr ⟨hp_prime.one_le, hp_le.trans hN₂⟩
    exact_mod_cast (by simpa using Finset.card_le_card hsub : (Nat.primesInIcc N₁ N₂).card ≤ 2 * N)
  calc ‖AnalyticNumberTheory.primeDirichletSum N₁ N₂ τ‖
      ≤ ((Nat.primesInIcc N₁ N₂).card : ℝ) :=
        AnalyticNumberTheory.norm_primeDirichletSum_le_card N₁ N₂ τ
    _ ≤ 2 * (N : ℝ) := hcard
    _ = 12 * ((N : ℝ) * 1 / 6) := by ring
    _ ≤ 12 * ((N : ℝ) * (Real.log (N : ℝ)) ^ (10 : ℕ) / τ ^ ((1 / 2 : ℝ) ^ (6 : ℕ))) :=
        mul_le_mul_of_nonneg_left (div_le_div₀ (by positivity)
          (mul_le_mul_of_nonneg_left hlog_pow (Nat.cast_nonneg N))
          (Real.rpow_pos_of_pos hτ_pos _) hτ_le) (by norm_num)

/-- Concrete domain-authentic negative witness for `TuranPrimeSumBound`: at `D = 1 / 2`,
`E = 1 / 2` (in `(0, 9 / 10]`), `c = 1 / 1000 > 0`, `T = 16`, and `β = (1 / 2) ^ 6`, evaluating
at `τ = 12 ∈ [12, 20]` and `(N, N₁, N₂) = (3, 3, 4)` gives `‖primeDirichletSum 3 4 12‖ = 1`
while `(1 / 1000) * (3 * (Real.log 3) ^ 10 / 12 ^ β) < 1`. -/
theorem not_turanPrimeSumBound_witness :
    ¬ TuranPrimeSumBound (1 / 2) (1 / 2) (1 / 1000) 16 ((1 / 2 : ℝ) ^ (6 : ℕ)) := by
  intro h
  have h16 : (16 : ℝ) = (2 : ℝ) ^ (4 : ℝ) := by norm_num
  have h16half : (16 : ℝ) ^ (1 / 2 : ℝ) = 4 := by
    rw [h16, ← Real.rpow_mul (by norm_num)]; norm_num
  have hlow : (16 : ℝ) ^ ((1 / 2 : ℝ) * (1 - ((1 / 2 : ℝ) ^ (6 : ℕ)) ^ (1 / 6 : ℝ))) = 2 := by
    rw [half_pow_six_rpow_sixth, h16, ← Real.rpow_mul (by norm_num)]; norm_num
  have hhigh : (16 : ℝ) ^ ((1 / 2 : ℝ) * (1 + ((1 / 2 : ℝ) ^ (6 : ℕ)) ^ (1 / 6 : ℝ))) = 8 := by
    rw [half_pow_six_rpow_sixth, h16, ← Real.rpow_mul (by norm_num)]; norm_num
  have h12 : (12 : ℝ) ∈ Icc ((16 : ℝ) - (16 : ℝ) ^ (1 / 2 : ℝ))
      ((16 : ℝ) + (16 : ℝ) ^ (1 / 2 : ℝ)) := by
    rw [h16half]; constructor <;> norm_num
  have hbound := h 12 h12 3 3 4 (by rw [hlow]; norm_num) le_rfl (by omega) (by omega)
    (by rw [hhigh]; norm_num)
  have hprimes : Nat.primesInIcc 3 4 = {3} := by decide
  have hlhs : ‖AnalyticNumberTheory.primeDirichletSum 3 4 12‖ = 1 := by
    rw [AnalyticNumberTheory.primeDirichletSum_eq_sum_exp, hprimes, Finset.sum_singleton]
    have hnorm : Complex.exp (-Complex.I * ((12 : ℝ) : ℂ) * (Real.log (3 : ℝ) : ℂ)) =
        Complex.exp (((-(12 * Real.log 3) : ℝ) : ℂ) * Complex.I) := by
      congr 1; push_cast; ring
    rw [Nat.cast_ofNat, hnorm, Complex.norm_exp_ofReal_mul_I]
  have hlog3_le : Real.log (3 : ℝ) ≤ 3 / 2 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3 / 2)
    have hsq : Real.log (3 : ℝ) = Real.log (3 / 2) + Real.log 2 := by
      rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
    have hlog2 : Real.log 2 < 1 := by
      rw [Real.log_lt_iff_lt_exp (by norm_num)]
      exact (by norm_num : (2 : ℝ) < 2.7182818283).trans Real.exp_one_gt_d9
    linarith
  have hlog_pow : (Real.log (3 : ℝ)) ^ (10 : ℕ) ≤ (3 / 2 : ℝ) ^ (10 : ℕ) :=
    pow_le_pow_left₀ (Real.log_nonneg (by norm_num)) hlog3_le 10
  have h12_ge_one : (1 : ℝ) ≤ (12 : ℝ) ^ ((1 / 2 : ℝ) ^ (6 : ℕ)) :=
    Real.one_le_rpow (by norm_num) (by positivity)
  have hdiv_le :
      (3 : ℝ) * (Real.log (3 : ℝ)) ^ (10 : ℕ) / (12 : ℝ) ^ ((1 / 2 : ℝ) ^ (6 : ℕ)) ≤
        3 * (3 / 2 : ℝ) ^ (10 : ℕ) := by
    calc (3 : ℝ) * (Real.log (3 : ℝ)) ^ (10 : ℕ) / (12 : ℝ) ^ ((1 / 2 : ℝ) ^ (6 : ℕ))
        ≤ (3 : ℝ) * (Real.log (3 : ℝ)) ^ (10 : ℕ) / 1 :=
          div_le_div_of_nonneg_left (by positivity) zero_lt_one h12_ge_one
      _ = 3 * (Real.log (3 : ℝ)) ^ (10 : ℕ) := div_one _
      _ ≤ 3 * (3 / 2 : ℝ) ^ (10 : ℕ) := by linarith
  rw [hlhs, Nat.cast_ofNat] at hbound
  have hnum : (1 / 1000 : ℝ) * (3 * (3 / 2 : ℝ) ^ (10 : ℕ)) < 1 := by norm_num
  linarith

/-- Concrete negative witness for `TuranZeroFreeRegion` via the trivial zero `ζ(-2) = 0`. -/
theorem not_turanZeroFreeRegion_half_one_two : ¬ TuranZeroFreeRegion (1 / 2) 1 2 := by
  intro h
  have him : (-2 : ℂ).im ∈ Icc ((1 : ℝ) - (1 : ℝ) ^ (1 / 2 : ℝ))
      ((1 : ℝ) + (1 : ℝ) ^ (1 / 2 : ℝ)) := by
    simp only [neg_im, im_ofNat, neg_zero, Real.one_rpow, sub_self, mem_Icc]; norm_num
  exact h (-2 : ℂ) (by norm_num) him (by simpa using riemannZeta_neg_two_mul_nat_add_one 0)

/-- Concrete small-`T` negative witness for `TuranLocalizationCriterionAt`: at `T = 1`, the dyadic
range is empty so `TuranPrimeSumBound` holds vacuously while `ζ(-2) = 0` refutes
`TuranZeroFreeRegion (1 / 2) 1 2`. -/
theorem not_turanLocalizationCriterionAt_one_half_one_one_two :
    ¬ TuranLocalizationCriterionAt 1 (1 / 2) 1 1 2 := by
  intro h
  refine not_turanZeroFreeRegion_half_one_two (h fun _ _ _ _ _ hN_low _ _ _ h2N_high ↦ ?_)
  rw [Real.one_rpow] at hN_low h2N_high
  linarith

/-! ### 4. standard Lean axioms Conditional Eliminators and Symmetry Consequences -/

namespace TuranZeroFreeRegion

/-- Direct eliminator for `TuranZeroFreeRegion`. -/
theorem riemannZeta_ne_zero {E T β : ℝ} (h : TuranZeroFreeRegion E T β) {s : ℂ}
    (hre : 1 - β ^ 2 < s.re) (him : s.im ∈ Icc (T - T ^ E) (T + T ^ E)) : riemannZeta s ≠ 0 :=
  h s hre him

/-- Coordinate eliminator for `TuranZeroFreeRegion`. -/
theorem riemannZeta_ne_zero_re_im {E T β : ℝ} (h : TuranZeroFreeRegion E T β)
    {σ t : ℝ} (hσ : 1 - β ^ 2 < σ) (ht : t ∈ Icc (T - T ^ E) (T + T ^ E)) :
    riemannZeta ((σ : ℂ) + (t : ℂ) * I) ≠ 0 :=
  (turanZeroFreeRegion_iff_re_im E T β).mp h σ hσ t ht

/-- Conjugate-strip eliminator for `TuranZeroFreeRegion` on `[-(T + T ^ E), -(T - T ^ E)]`. -/
theorem riemannZeta_ne_zero_of_neg_im {E T β : ℝ} (h : TuranZeroFreeRegion E T β) {s : ℂ}
    (hre : 1 - β ^ 2 < s.re) (him : s.im ∈ Icc (-(T + T ^ E)) (-(T - T ^ E))) :
    riemannZeta s ≠ 0 :=
  (turanZeroFreeRegion_iff_neg_im E T β).mp h s hre him

/-- Two-sided eliminator for `TuranZeroFreeRegion` on `|s.im| ∈ [T - T ^ E, T + T ^ E]`. -/
theorem riemannZeta_ne_zero_of_abs_im {E T β : ℝ} (h : TuranZeroFreeRegion E T β) {s : ℂ}
    (hre : 1 - β ^ 2 < s.re) (him : |s.im| ∈ Icc (T - T ^ E) (T + T ^ E)) :
    riemannZeta s ≠ 0 := by
  rcases le_total 0 s.im with hpos | hneg
  · rw [abs_of_nonneg hpos] at him
    exact h.riemannZeta_ne_zero hre him
  · rw [abs_of_nonpos hneg] at him
    exact h.riemannZeta_ne_zero_of_neg_im hre ⟨by linarith [him.2], by linarith [him.1]⟩

end TuranZeroFreeRegion

namespace TuranLocalizationCriterionAt

/-- Pointwise eliminator from `TuranLocalizationCriterionAt` and `TuranPrimeSumBound`. -/
theorem riemannZeta_ne_zero {D E c T β : ℝ}
    (hturan : TuranLocalizationCriterionAt D E c T β) (hbound : TuranPrimeSumBound D E c T β)
    {s : ℂ} (hre : 1 - β ^ 2 < s.re) (him : s.im ∈ Icc (T - T ^ E) (T + T ^ E)) :
    riemannZeta s ≠ 0 :=
  (hturan hbound).riemannZeta_ne_zero hre him

/-- Two-sided pointwise eliminator from `TuranLocalizationCriterionAt` and
`TuranPrimeSumBound` on `|s.im| ∈ [T - T ^ E, T + T ^ E]`. -/
theorem riemannZeta_ne_zero_of_abs_im {D E c T β : ℝ}
    (hturan : TuranLocalizationCriterionAt D E c T β) (hbound : TuranPrimeSumBound D E c T β)
    {s : ℂ} (hre : 1 - β ^ 2 < s.re) (him : |s.im| ∈ Icc (T - T ^ E) (T + T ^ E)) :
    riemannZeta s ≠ 0 :=
  (hturan hbound).riemannZeta_ne_zero_of_abs_im hre him

end TuranLocalizationCriterionAt

namespace TuranLocalizationCriterion

/-- Threshold extraction from `TuranLocalizationCriterion`. -/
theorem exists_threshold (hturan : TuranLocalizationCriterion)
    {D E β c : ℝ} (hD : 0 < D) (hE0 : 0 < E) (hE9 : E ≤ 9 / 10)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hc : 0 < c) :
    ∃ T₀ : ℝ, 0 < T₀ ∧ ∀ T : ℝ, T₀ ≤ T → TuranLocalizationCriterionAt D E c T β :=
  hturan D hD E hE0 hE9 β hβ0 hβ1 c hc

/-- Specialization of `TuranLocalizationCriterion` to `E = 1 / 2`. -/
theorem exists_threshold_half (hturan : TuranLocalizationCriterion)
    {D β c : ℝ} (hD : 0 < D) (hβ0 : 0 < β) (hβ1 : β < 1) (hc : 0 < c) :
    ∃ T₀ : ℝ, 0 < T₀ ∧ ∀ T : ℝ, T₀ ≤ T → TuranLocalizationCriterionAt D (1 / 2) c T β :=
  hturan.exists_threshold hD (by norm_num) (by norm_num) hβ0 hβ1 hc

/-- Asymptotic two-sided nonvanishing consequence of `TuranLocalizationCriterion`. -/
theorem exists_threshold_zeta_ne_zero (hturan : TuranLocalizationCriterion)
    {D E β c : ℝ} (hD : 0 < D) (hE0 : 0 < E) (hE9 : E ≤ 9 / 10)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hc : 0 < c) :
    ∃ T₀ : ℝ, 0 < T₀ ∧ ∀ T : ℝ, T₀ ≤ T → TuranPrimeSumBound D E c T β →
      ∀ s : ℂ, 1 - β ^ 2 < s.re → |s.im| ∈ Icc (T - T ^ E) (T + T ^ E) →
        riemannZeta s ≠ 0 := by
  obtain ⟨T₀, hT₀_pos, hT₀⟩ := hturan.exists_threshold hD hE0 hE9 hβ0 hβ1 hc
  exact ⟨T₀, hT₀_pos, fun T hT hbound s hre him ↦
    (hT₀ T hT).riemannZeta_ne_zero_of_abs_im hbound hre him⟩

end TuranLocalizationCriterion
