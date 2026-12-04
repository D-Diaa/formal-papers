module

public import PaperLib.Dynamics.Billiard.ExpansionEstimate

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Chernov–Markarian Growth Lemma Envelope and One-Step Expansion Recurrence

This module formalizes the Chernov–Markarian Growth Lemma upper envelope
`Dynamics.growthLemmaEnvelope` for contracting affine distortion-expansion recurrences, its finite
geometric-sum iteration bound, asymptotic convergence to the steady-state truncation floor
$C_{\mathrm{cut}} \delta_0 / (1 - \vartheta_1)$, and the bridge from the short-curve expansion
estimate `Dynamics.SatisfiesExpansionEstimate` to uniform Growth Lemma bounds across all iterates,
following.

## Main declarations

- `Dynamics.growthLemmaEnvelope`, `Dynamics.antitone_growthLemmaEnvelope`,
  `Dynamics.monotone_growthLemmaEnvelope_of_nonpos`, `Dynamics.growthLemmaEnvelope_mono_rate`:
  the Growth Lemma upper envelope
  $\mathcal{G}(\vartheta_1, C_{\mathrm{cut}}, \delta_0, M_0, n) =
    \vartheta_1^n M_0 + C_{\mathrm{cut}} \delta_0 / (1 - \vartheta_1)$
  and its step-difference and monotonicity properties.
- `Dynamics.le_pow_mul_add_geom_sum_of_one_step`, `Dynamics.le_growthLemmaEnvelope_of_one_step`,
  `Dynamics.tendsto_pow_mul_atTop_nhds_zero`, `Dynamics.tendsto_growthLemmaEnvelope_atTop`,
  `Dynamics.exists_growthLemmaEnvelope_le_add`: finite geometric-sum iteration, contracting Growth
  Lemma domination, and asymptotic decay of the initial-condition transient.
- `Dynamics.exists_growthLemmaEnvelope_bound_of_satisfiesExpansionEstimate`,
  `Dynamics.exists_active_growthLemmaEnvelope_witness`,
  `Dynamics.not_exists_growthLemmaEnvelope_bound_pow_two`: bridge from
  `Dynamics.SatisfiesExpansionEstimate` to a uniform Growth Lemma envelope, together with active
  contracting and non-contracting witnesses on `ℝ`.
-/

@[expose] public section

namespace Dynamics

section GrowthLemmaEnvelope

/-- The Chernov–Markarian Growth Lemma upper envelope
$\mathcal{G}(\vartheta_1, C_{\mathrm{cut}}, \delta_0, M_0, n) =
  \vartheta_1^n M_0 + C_{\mathrm{cut}} \delta_0 / (1 - \vartheta_1)$
at step $n \in \mathbb{N}$ for contraction factor $\vartheta_1$, truncation constant
$C_{\mathrm{cut}}$, scale $\delta_0$, and initial value $M_0$. -/
noncomputable def growthLemmaEnvelope (ϑ₁ Ccut δ₀ M₀ : ℝ) (n : ℕ) : ℝ :=
  ϑ₁ ^ n * M₀ + Ccut * δ₀ / (1 - ϑ₁)

/-- Evaluation formula for `Dynamics.growthLemmaEnvelope`. -/
@[simp, grind =]
lemma growthLemmaEnvelope_apply (ϑ₁ Ccut δ₀ M₀ : ℝ) (n : ℕ) :
    growthLemmaEnvelope ϑ₁ Ccut δ₀ M₀ n = ϑ₁ ^ n * M₀ + Ccut * δ₀ / (1 - ϑ₁) :=
  rfl

/-- Evaluation of `Dynamics.growthLemmaEnvelope` at step $n = 0$:
$\mathcal{G}(\vartheta_1, C_{\mathrm{cut}}, \delta_0, M_0, 0) =
  M_0 + C_{\mathrm{cut}} \delta_0 / (1 - \vartheta_1)$. -/
@[grind =]
lemma growthLemmaEnvelope_zero (ϑ₁ Ccut δ₀ M₀ : ℝ) :
    growthLemmaEnvelope ϑ₁ Ccut δ₀ M₀ 0 = M₀ + Ccut * δ₀ / (1 - ϑ₁) := by
  simp

/-- One-step difference identity for `Dynamics.growthLemmaEnvelope`:
$\mathcal{G}(\vartheta_1, C_{\mathrm{cut}}, \delta_0, M_0, n + 1) -
  \mathcal{G}(\vartheta_1, C_{\mathrm{cut}}, \delta_0, M_0, n) =
  (\vartheta_1 - 1) \vartheta_1^n M_0$. -/
lemma growthLemmaEnvelope_succ_sub (ϑ₁ Ccut δ₀ M₀ : ℝ) (n : ℕ) :
    growthLemmaEnvelope ϑ₁ Ccut δ₀ M₀ (n + 1) - growthLemmaEnvelope ϑ₁ Ccut δ₀ M₀ n =
      (ϑ₁ - 1) * ϑ₁ ^ n * M₀ := by
  simp only [growthLemmaEnvelope_apply, pow_succ']
  ring

/-- Non-negativity of `Dynamics.growthLemmaEnvelope` when $\vartheta_1 \in [0, 1)$ and
$C_{\mathrm{cut}}, \delta_0, M_0 \ge 0$. -/
lemma growthLemmaEnvelope_nonneg {ϑ₁ Ccut δ₀ M₀ : ℝ} (hϑ0 : 0 ≤ ϑ₁) (hϑ1 : ϑ₁ < 1)
    (hC : 0 ≤ Ccut) (hδ : 0 ≤ δ₀) (hM : 0 ≤ M₀) (n : ℕ) :
    0 ≤ growthLemmaEnvelope ϑ₁ Ccut δ₀ M₀ n := by
  rw [growthLemmaEnvelope_apply]
  have h1 : 0 < 1 - ϑ₁ := sub_pos.mpr hϑ1
  positivity

/-- For $\vartheta_1 \in [0, 1]$ and $M_0 \ge 0$, the sequence
$n \mapsto \mathcal{G}(\vartheta_1, C_{\mathrm{cut}}, \delta_0, M_0, n)$ is antitone. -/
theorem antitone_growthLemmaEnvelope {ϑ₁ : ℝ} (hϑ0 : 0 ≤ ϑ₁) (hϑ1 : ϑ₁ ≤ 1) (Ccut δ₀ : ℝ)
    {M₀ : ℝ} (hM : 0 ≤ M₀) :
    Antitone (growthLemmaEnvelope ϑ₁ Ccut δ₀ M₀) := by
  refine antitone_nat_of_succ_le fun n ↦ ?_
  have hdiff := growthLemmaEnvelope_succ_sub ϑ₁ Ccut δ₀ M₀ n
  have hle : (ϑ₁ - 1) * ϑ₁ ^ n * M₀ ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hϑ1) (pow_nonneg hϑ0 n)) hM
  linarith

/-- For $\vartheta_1 \in [0, 1]$ and $M_0 \le 0$, the sequence
$n \mapsto \mathcal{G}(\vartheta_1, C_{\mathrm{cut}}, \delta_0, M_0, n)$ is monotone. -/
theorem monotone_growthLemmaEnvelope_of_nonpos {ϑ₁ : ℝ} (hϑ0 : 0 ≤ ϑ₁) (hϑ1 : ϑ₁ ≤ 1)
    (Ccut δ₀ : ℝ) {M₀ : ℝ} (hM : M₀ ≤ 0) :
    Monotone (growthLemmaEnvelope ϑ₁ Ccut δ₀ M₀) := by
  refine monotone_nat_of_le_succ fun n ↦ ?_
  have hdiff := growthLemmaEnvelope_succ_sub ϑ₁ Ccut δ₀ M₀ n
  have hge : 0 ≤ (ϑ₁ - 1) * ϑ₁ ^ n * M₀ :=
    mul_nonneg_of_nonpos_of_nonpos
      (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hϑ1) (pow_nonneg hϑ0 n)) hM
  linarith

/-- Monotonicity of `Dynamics.growthLemmaEnvelope` in the contraction rate
$0 \le \theta \le \vartheta_1 < 1$ when $C_{\mathrm{cut}}, \delta_0, M_0 \ge 0$. -/
theorem growthLemmaEnvelope_mono_rate {θ ϑ₁ Ccut δ₀ M₀ : ℝ} (hθ0 : 0 ≤ θ) (hθϑ : θ ≤ ϑ₁)
    (hϑ1 : ϑ₁ < 1) (hC : 0 ≤ Ccut) (hδ : 0 ≤ δ₀) (hM : 0 ≤ M₀) (n : ℕ) :
    growthLemmaEnvelope θ Ccut δ₀ M₀ n ≤ growthLemmaEnvelope ϑ₁ Ccut δ₀ M₀ n := by
  rw [growthLemmaEnvelope_apply, growthLemmaEnvelope_apply]
  have hpow : θ ^ n * M₀ ≤ ϑ₁ ^ n * M₀ :=
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hθ0 hθϑ n) hM
  have hdiv : Ccut * δ₀ / (1 - θ) ≤ Ccut * δ₀ / (1 - ϑ₁) :=
    div_le_div_of_nonneg_left (mul_nonneg hC hδ) (sub_pos.mpr hϑ1) (by linarith)
  linarith

end GrowthLemmaEnvelope

section OneStepRecurrenceAndAsymptotics

open Filter
open scoped Topology

/-- Finite geometric-sum iteration of the one-step Growth Lemma recurrence: if $D \theta \ge 0$ and
$M(k + 1) \le (D \theta) M(k) + C_{\mathrm{cut}} \delta_0$ for all $k \in \mathbb{N}$, then
$M(n) \le (D \theta)^n M(0) + C_{\mathrm{cut}} \delta_0 \sum_{k=0}^{n-1} (D \theta)^k$ for all
$n \in \mathbb{N}$. -/
theorem le_pow_mul_add_geom_sum_of_one_step {D θ Ccut δ₀ : ℝ} {M : ℕ → ℝ} (hDθ : 0 ≤ D * θ)
    (hstep : ∀ k : ℕ, M (k + 1) ≤ (D * θ) * M k + Ccut * δ₀) (n : ℕ) :
    M n ≤ (D * θ) ^ n * M 0 + Ccut * δ₀ * ∑ k ∈ Finset.range n, (D * θ) ^ k := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hmul : (D * θ) * M n ≤
        (D * θ) * ((D * θ) ^ n * M 0 + Ccut * δ₀ * ∑ k ∈ Finset.range n, (D * θ) ^ k) :=
      mul_le_mul_of_nonneg_left ih hDθ
    have hsum : ∑ k ∈ Finset.range (n + 1), (D * θ) ^ k =
        (D * θ) * (∑ k ∈ Finset.range n, (D * θ) ^ k) + 1 := by
      rw [Finset.sum_range_succ', Finset.mul_sum, pow_zero]
      refine congrArg (· + 1) (Finset.sum_congr rfl fun k _ ↦ ?_)
      rw [pow_succ']
    have hpow : (D * θ) ^ (n + 1) * M 0 = (D * θ) * ((D * θ) ^ n * M 0) := by
      rw [pow_succ', mul_assoc]
    calc
      M (n + 1) ≤ (D * θ) * M n + Ccut * δ₀ := hstep n
      _ ≤ (D * θ) * ((D * θ) ^ n * M 0 + Ccut * δ₀ * ∑ k ∈ Finset.range n, (D * θ) ^ k) +
            Ccut * δ₀ := by linarith
      _ = (D * θ) ^ (n + 1) * M 0 + Ccut * δ₀ * ∑ k ∈ Finset.range (n + 1), (D * θ) ^ k := by
        rw [hsum, hpow]
        ring

/-- Contracting Growth Lemma envelope bound: if $0 \le D \theta < 1$,
$C_{\mathrm{cut}} \ge 0$, $\delta_0 \ge 0$, and
$M(k + 1) \le (D \theta) M(k) + C_{\mathrm{cut}} \delta_0$ for all $k \in \mathbb{N}$, then
$M(n) \le \mathcal{G}(D \theta, C_{\mathrm{cut}}, \delta_0, M(0), n)$ for all
$n \in \mathbb{N}$. -/
theorem le_growthLemmaEnvelope_of_one_step {D θ Ccut δ₀ : ℝ} {M : ℕ → ℝ} (hDθ0 : 0 ≤ D * θ)
    (hDθ1 : D * θ < 1) (hC : 0 ≤ Ccut) (hδ : 0 ≤ δ₀)
    (hstep : ∀ k : ℕ, M (k + 1) ≤ (D * θ) * M k + Ccut * δ₀) (n : ℕ) :
    M n ≤ growthLemmaEnvelope (D * θ) Ccut δ₀ (M 0) n := by
  rw [growthLemmaEnvelope_apply]
  have hgeom : ∑ k ∈ Finset.range n, (D * θ) ^ k ≤ 1 / (1 - D * θ) := by
    rw [geom_sum_eq (ne_of_lt hDθ1) n, ← neg_div_neg_eq, neg_sub, neg_sub]
    have hpow : 0 ≤ (D * θ) ^ n := pow_nonneg hDθ0 n
    exact div_le_div_of_nonneg_right (by linarith) (le_of_lt (sub_pos.mpr hDθ1))
  have hcut : Ccut * δ₀ * ∑ k ∈ Finset.range n, (D * θ) ^ k ≤ Ccut * δ₀ / (1 - D * θ) := by
    calc
      Ccut * δ₀ * ∑ k ∈ Finset.range n, (D * θ) ^ k ≤ Ccut * δ₀ * (1 / (1 - D * θ)) :=
        mul_le_mul_of_nonneg_left hgeom (mul_nonneg hC hδ)
      _ = Ccut * δ₀ / (1 - D * θ) := mul_one_div (Ccut * δ₀) (1 - D * θ)
  linarith [le_pow_mul_add_geom_sum_of_one_step hDθ0 hstep n]

/-- Exponential decay of the initial-condition transient: for $\vartheta_1 \in [0, 1)$ and any
$M_0 \in \mathbb{R}$, $\lim_{n \to \infty} \vartheta_1^n M_0 = 0$. -/
theorem tendsto_pow_mul_atTop_nhds_zero {ϑ₁ : ℝ} (hϑ0 : 0 ≤ ϑ₁) (hϑ1 : ϑ₁ < 1) (M₀ : ℝ) :
    Tendsto (fun n : ℕ ↦ ϑ₁ ^ n * M₀) atTop (𝓝 0) := by
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hϑ0 hϑ1).mul_const M₀

/-- Asymptotic convergence of `Dynamics.growthLemmaEnvelope` for $\vartheta_1 \in [0, 1)$ to the
truncation floor $C_{\mathrm{cut}} \delta_0 / (1 - \vartheta_1)$ as $n \to \infty$. -/
theorem tendsto_growthLemmaEnvelope_atTop {ϑ₁ : ℝ} (hϑ0 : 0 ≤ ϑ₁) (hϑ1 : ϑ₁ < 1)
    (Ccut δ₀ M₀ : ℝ) :
    Tendsto (growthLemmaEnvelope ϑ₁ Ccut δ₀ M₀) atTop (𝓝 (Ccut * δ₀ / (1 - ϑ₁))) := by
  rw [funext (growthLemmaEnvelope_apply ϑ₁ Ccut δ₀ M₀)]
  simpa using (tendsto_pow_mul_atTop_nhds_zero hϑ0 hϑ1 M₀).add_const (Ccut * δ₀ / (1 - ϑ₁))

/-- Eventual $\varepsilon$-neighborhood entry for `Dynamics.growthLemmaEnvelope`: for
$\vartheta_1 \in [0, 1)$ and every $\varepsilon > 0$, some iterate $n \in \mathbb{N}$ satisfies
$\mathcal{G}(\vartheta_1, C_{\mathrm{cut}}, \delta_0, M_0, n) \le
  \varepsilon + C_{\mathrm{cut}} \delta_0 / (1 - \vartheta_1)$. -/
theorem exists_growthLemmaEnvelope_le_add {ϑ₁ : ℝ} (hϑ0 : 0 ≤ ϑ₁) (hϑ1 : ϑ₁ < 1)
    (Ccut δ₀ M₀ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, growthLemmaEnvelope ϑ₁ Ccut δ₀ M₀ n ≤ ε + Ccut * δ₀ / (1 - ϑ₁) := by
  have htend := tendsto_growthLemmaEnvelope_atTop hϑ0 hϑ1 Ccut δ₀ M₀
  have hmem : Set.Iio (ε + Ccut * δ₀ / (1 - ϑ₁)) ∈ 𝓝 (Ccut * δ₀ / (1 - ϑ₁)) :=
    Iio_mem_nhds (by linarith)
  obtain ⟨n, hn⟩ := (htend.eventually hmem).exists
  exact ⟨n, le_of_lt hn⟩

/-- Short-curve expansion bridge to the Growth Lemma: if $D \ge 0$, $L_{\mathrm{sc}}(\delta) \ge 0$
for all $\delta > 0$, and $\delta \mapsto D \, L_{\mathrm{sc}}(\delta)$ satisfies
`Dynamics.SatisfiesExpansionEstimate`, then for every $\varepsilon > 0$ there exist
$\vartheta_1 \in [0, 1)$ and $\delta_0 \in (0, \varepsilon)$ with
$D \, L_{\mathrm{sc}}(\delta_0) \le \vartheta_1$ such that every non-negative sequence
$M : \mathbb{N} \to \mathbb{R}$ satisfying
$M(k + 1) \le D \, L_{\mathrm{sc}}(\delta_0) M(k) + C_{\mathrm{cut}} \delta_0$
($C_{\mathrm{cut}} \ge 0$) obeys
$M(n) \le \mathcal{G}(\vartheta_1, C_{\mathrm{cut}}, \delta_0, M(0), n)$ for all
$n \in \mathbb{N}$. -/
theorem exists_growthLemmaEnvelope_bound_of_satisfiesExpansionEstimate {D : ℝ} {Lsc : ℝ → ℝ}
    (hD : 0 ≤ D) (hLsc : ∀ δ > 0, 0 ≤ Lsc δ)
    (hexp : SatisfiesExpansionEstimate (fun δ ↦ D * Lsc δ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ ϑ₁ : ℝ, (0 ≤ ϑ₁ ∧ ϑ₁ < 1) ∧
      ∃ δ₀ : ℝ, (0 < δ₀ ∧ δ₀ < ε) ∧ D * Lsc δ₀ ≤ ϑ₁ ∧
        ∀ (M : ℕ → ℝ) (Ccut : ℝ),
          (∀ k : ℕ, 0 ≤ M k) → 0 ≤ Ccut →
          (∀ k : ℕ, M (k + 1) ≤ D * Lsc δ₀ * M k + Ccut * δ₀) →
          ∀ n : ℕ, M n ≤ growthLemmaEnvelope ϑ₁ Ccut δ₀ (M 0) n := by
  have hbdd : IsBoundedUnder (· ≥ ·) (𝓝[>] 0) (fun δ ↦ D * Lsc δ) :=
    isBoundedUnder_ge_of_nonneg fun δ hδ ↦ mul_nonneg hD (hLsc δ hδ)
  rw [satisfiesExpansionEstimate_iff_exists_lt_one hbdd] at hexp
  obtain ⟨ϑ, hϑ1, hδ_ex⟩ := hexp
  obtain ⟨δ₀, hδ0_pos, hδ0_lt, hDL⟩ := hδ_ex ε hε
  refine ⟨max 0 ϑ, ⟨le_max_left 0 ϑ, max_lt zero_lt_one hϑ1⟩, δ₀, ⟨hδ0_pos, hδ0_lt⟩,
    le_trans hDL (le_max_right 0 ϑ), fun M Ccut hM hC hstep n ↦ ?_⟩
  have hstep' : ∀ k : ℕ, M (k + 1) ≤ (1 * max 0 ϑ) * M k + Ccut * δ₀ := fun k ↦ by
    have hmul : (D * Lsc δ₀) * M k ≤ max 0 ϑ * M k :=
      mul_le_mul_of_nonneg_right (le_trans hDL (le_max_right 0 ϑ)) (hM k)
    linarith [hstep k]
  simpa only [one_mul] using
    le_growthLemmaEnvelope_of_one_step
      (D := 1) (θ := max 0 ϑ)
      (by rw [one_mul]; exact le_max_left 0 ϑ)
      (by rw [one_mul]; exact max_lt zero_lt_one hϑ1)
      hC (le_of_lt hδ0_pos) hstep' n

/-- Non-vacuity witness: there exist a short-curve supremum scale functional satisfying
`Dynamics.SatisfiesExpansionEstimate`, a contraction rate $\vartheta_1 \in [0, 1)$, a positive
scale $\delta_0 \in (0, 1)$, and a strictly positive non-constant sequence
$M : \mathbb{N} \to \mathbb{R}$ satisfying the one-step recurrence and bounded above by
`Dynamics.growthLemmaEnvelope`. -/
theorem exists_active_growthLemmaEnvelope_witness :
    ∃ (Lsc : ℝ → ℝ) (ϑ₁ δ₀ : ℝ) (M : ℕ → ℝ),
      SatisfiesExpansionEstimate Lsc ∧
      (0 ≤ ϑ₁ ∧ ϑ₁ < 1) ∧ (0 < δ₀ ∧ δ₀ < 1) ∧ Lsc δ₀ ≤ ϑ₁ ∧
      (∃ m n : ℕ, M m ≠ M n) ∧ (∀ k : ℕ, 0 < M k) ∧
      (∀ k : ℕ, M (k + 1) ≤ Lsc δ₀ * M k + δ₀) ∧
      ∀ n : ℕ, M n ≤ growthLemmaEnvelope ϑ₁ 1 δ₀ (M 0) n := by
  let Lsc : ℝ → ℝ := supOverShortCurves (fun w : ℝ ↦ |w|) (fun w : ℝ ↦ (1 + |w|) / 3)
  have hexp : SatisfiesExpansionEstimate (fun δ ↦ 1 * Lsc δ) := by
    simpa only [one_mul] using satisfiesExpansionEstimate_supOverShortCurves_abs
  have hLsc_nonneg : ∀ δ > 0, 0 ≤ Lsc δ := fun δ hδ ↦ by
    have hne : (shortCurveSet (fun w : ℝ ↦ |w|) δ).Nonempty := ⟨0, by simp [le_of_lt hδ]⟩
    have hbdd : BddAbove ((fun w : ℝ ↦ (1 + |w|) / 3) '' shortCurveSet (fun w : ℝ ↦ |w|) δ) :=
      bddAbove_image_shortCurveSet_of_le (B := (1 + δ) / 3) fun w hw ↦ by linarith
    exact supOverShortCurves_nonneg hne hbdd fun _ _ ↦ by positivity
  obtain ⟨ϑ₁, hϑ₁, δ₀, hδ₀, hDL, hbound⟩ :=
    exists_growthLemmaEnvelope_bound_of_satisfiesExpansionEstimate
      (D := 1) zero_le_one hLsc_nonneg hexp zero_lt_one
  let M : ℕ → ℝ := fun n ↦ (Lsc δ₀) ^ n + δ₀
  have hL0 : 0 ≤ Lsc δ₀ := hLsc_nonneg δ₀ hδ₀.1
  have hM_pos : ∀ k : ℕ, 0 < M k := fun k ↦ add_pos_of_nonneg_of_pos (pow_nonneg hL0 k) hδ₀.1
  have hM_step : ∀ k : ℕ, M (k + 1) ≤ 1 * Lsc δ₀ * M k + 1 * δ₀ := fun k ↦ by
    dsimp [M]
    have hterm : 0 ≤ Lsc δ₀ * δ₀ := mul_nonneg hL0 (le_of_lt hδ₀.1)
    rw [pow_succ']
    linarith
  refine ⟨Lsc, ϑ₁, δ₀, M, satisfiesExpansionEstimate_supOverShortCurves_abs, hϑ₁, hδ₀,
    by linarith, ⟨0, 1, ?_⟩, hM_pos, fun k ↦ by linarith [hM_step k],
    hbound M 1 (fun k ↦ le_of_lt (hM_pos k)) zero_le_one hM_step⟩
  dsimp [M]
  have hlt1 : Lsc δ₀ < 1 := lt_of_le_of_lt (by linarith : Lsc δ₀ ≤ ϑ₁) hϑ₁.2
  linarith [pow_zero (Lsc δ₀), pow_one (Lsc δ₀)]

/-- Non-tautology witness: the expanding geometric sequence $M(n) = 2^n$ satisfies the
non-contracting one-step recurrence $M(k + 1) \le 2 M(k)$ ($D \theta = 2 \ge 1$), yet admits no
`Dynamics.growthLemmaEnvelope` upper bound at any contracting rate $\vartheta_1 \in [0, 1)$. -/
theorem not_exists_growthLemmaEnvelope_bound_pow_two :
    (∀ k : ℕ, (2 : ℝ) ^ (k + 1) ≤ 2 * (2 : ℝ) ^ k + 0 * 1) ∧
      ¬ ∃ ϑ₁ : ℝ, 0 ≤ ϑ₁ ∧ ϑ₁ < 1 ∧
          ∀ n : ℕ, (2 : ℝ) ^ n ≤ growthLemmaEnvelope ϑ₁ 0 1 ((2 : ℝ) ^ 0) n := by
  refine ⟨fun k ↦ by rw [pow_succ']; linarith, ?_⟩
  rintro ⟨ϑ₁, _, hϑ1, hbound⟩
  have h1 := hbound 1
  simp only [growthLemmaEnvelope_apply, pow_zero, pow_one, mul_one, zero_div, add_zero] at h1
  linarith

end OneStepRecurrenceAndAsymptotics

end Dynamics
